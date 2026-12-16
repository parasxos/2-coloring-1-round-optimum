"""Build the project and compare the standalone statements with the proved ones.

Run from Formal/ after `lake exe cache get`:

    python3 ComparatorChallenges/check.py --jobs 4

The script copies the sources needed by Solution/ExactOptimum.lean and by
ComparatorChallenges/ExactOptimum.lean to a fresh directory, compiles them with
the pinned toolchain, and runs ComparatorChallenges/compare.lean. It ends with
PASS when the three statements agree and the proofs use only the standard
axioms. It does not replay the proofs. Use recheck.py for that.
"""
import argparse
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile
from concurrent.futures import ThreadPoolExecutor, FIRST_COMPLETED, wait

root = Path(__file__).resolve().parent.parent
parser = argparse.ArgumentParser()
parser.add_argument("--packages", type=Path, default=root / ".lake/packages")
parser.add_argument("--jobs", type=int, default=4, help="parallel compilations; each needs a few GB of memory")
args = parser.parse_args()
env = dict(os.environ, LEAN_NUM_THREADS="1")
SOLUTION = "Solution.ExactOptimum"
CHALLENGE = "ComparatorChallenges.ExactOptimum"
FORBIDDEN = r'\b(sorry|admit|native_decide|axiom|unsafe|implemented_by)\b'


def run(*cmd, cwd):
    p = subprocess.run(cmd, env=env, cwd=cwd, text=True, stdout=subprocess.PIPE,
                       stderr=subprocess.STDOUT)
    return p.returncode, p.stdout


code, version = run("lean", "--version", cwd=root)
print(version.strip(), flush=True)
if "version " + (root / "lean-toolchain").read_text().strip().split(":v")[-1] + "," not in version:
    raise SystemExit("Wrong toolchain")
paths = []
for dep in json.loads((root / "lake-manifest.json").read_text())["packages"]:
    p = args.packages.resolve() / dep["name"]
    if run("git", "rev-parse", "HEAD", cwd=p)[1].strip() != dep["rev"]:
        raise SystemExit("Unexpected dependency " + str(p))
    paths.append(str(p / ".lake/build/lib/lean"))

sys.setrecursionlimit(10000)
with tempfile.TemporaryDirectory() as td:
    dest = Path(td)
    shutil.copyfile(root / "lean-toolchain", dest / "lean-toolchain")
    env["LEAN_PATH"] = os.pathsep.join([td] + paths)
    deps = {}

    def visit(mod, strict):
        if mod in deps or mod.startswith("Mathlib"):
            return
        path = Path(*mod.split(".")).with_suffix(".lean")
        source = (root / path).read_text()
        if strict and re.search(FORBIDDEN, source):
            raise SystemExit("Review forbidden construct in " + str(path))
        (dest / path).parent.mkdir(exist_ok=True, parents=True)
        (dest / path).write_text(source)
        deps[mod] = [d for d in re.findall(r"^import ([\w.]+)", source, re.M)
                     if not d.startswith("Mathlib")]
        for d in deps[mod]:
            visit(d, strict)

    visit(SOLUTION, True)
    solution_modules = len(deps)
    # The challenge leaves its proofs out on purpose. Its imports are checked above
    # when the solution also uses them, and here otherwise.
    challenge_source = (root / Path(*CHALLENGE.split(".")).with_suffix(".lean")).read_text()
    for d in re.findall(r"^import ([\w.]+)", challenge_source, re.M):
        visit(d, True)
    visit(CHALLENGE, False)
    print(f"{solution_modules} modules for the solution, {len(deps)} in all", flush=True)

    def compile_one(mod):
        path = Path(*mod.split("."))
        return run("lean", "-o", str(path) + ".olean", str(path) + ".lean", cwd=dest)

    done, remaining, running = set(), list(deps), {}
    with ThreadPoolExecutor(args.jobs) as pool:
        while remaining or running:
            for mod in [m for m in remaining if all(d in done for d in deps[m])]:
                if len(running) >= args.jobs:
                    break
                remaining.remove(mod)
                running[pool.submit(compile_one, mod)] = mod
            if not running:
                raise SystemExit("Import cycle")
            finished, _ = wait(running, return_when=FIRST_COMPLETED)
            for f in finished:
                mod = running.pop(f)
                code, log = f.result()
                if code or (mod != CHALLENGE and "uses `sorry`" in log):
                    print(log, flush=True)
                    raise SystemExit("Build failed at " + mod)
                done.add(mod)
                if len(done) % 100 == 0:
                    print(f"built {len(done)} of {len(deps)}", flush=True)
    print(f"Build passed {len(done)} modules", flush=True)
    (dest / "ComparatorChallenges").mkdir(exist_ok=True)
    shutil.copyfile(root / "ComparatorChallenges/compare.lean", dest / "ComparatorChallenges/compare.lean")
    code, log = run("lean", "--run", "ComparatorChallenges/compare.lean", cwd=dest)
    print(log, flush=True)
    raise SystemExit(code)
