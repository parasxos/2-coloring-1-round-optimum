"""Clean compilation of Results, transitive axiom audit and separate kernel replay."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile

root = Path(__file__).resolve().parent
parser = argparse.ArgumentParser()
parser.add_argument("--packages", type=Path, default=root / ".lake/packages")
parser.add_argument("--fresh", action="store_true", help="also replay imported Mathlib and core from scratch")
parser.add_argument("--only-fresh", action="store_true", help="use only the full replay from an empty environment")
args = parser.parse_args()
env = dict(os.environ, LEAN_NUM_THREADS="2")

def run(*cmd, cwd=root):
    p = subprocess.run(cmd, env=env, cwd=cwd, text=True, stdout=subprocess.PIPE,
                       stderr=subprocess.STDOUT)
    if p.returncode:
        print(p.stdout, flush=True)
        p.check_returncode()
    return p.stdout

for line in (root / "SHA256SUMS").read_text().splitlines():
    digest, filename = line.split("  ", 1)
    if hashlib.sha256((root / filename).read_bytes()).hexdigest() != digest:
        raise SystemExit("Digest mismatch " + filename)
version = run("lean", "--version")
print(version, flush=True)
if "version " + (root / "lean-toolchain").read_text().strip().split(":v")[-1] + "," not in version:
    raise SystemExit("Wrong toolchain")
paths = []
for dep in json.loads((root / "lake-manifest.json").read_text())["packages"]:
    p = args.packages.resolve() / dep["name"]
    if run("git", "rev-parse", "HEAD", cwd=p).strip() != dep["rev"]:
        raise SystemExit("Unexpected dependency " + str(p))
    paths.append(str(p / ".lake/build/lib/lean"))

with tempfile.TemporaryDirectory() as td:
    dest = Path(td)
    shutil.copyfile(root / "lean-toolchain", dest / "lean-toolchain")
    env["LEAN_PATH"] = os.pathsep.join([td] + paths)
    order = []
    def visit(mod):
        if mod in order or mod.startswith("Mathlib"):
            return
        path = Path(*mod.split(".")).with_suffix(".lean")
        source = (root / path).read_text()
        if re.search(r'\b(sorry|admit|native_decide|axiom|unsafe|implemented_by)\b', source):
            raise SystemExit("Review forbidden construct in " + str(path))
        (dest / path).parent.mkdir(exist_ok=True, parents=True)
        (dest / path).write_text(source)
        for dep in re.findall(r"^import ([\w.]+)", source, re.M):
            visit(dep)
        order.append(mod)
    visit("Results")
    audit = (root / "Audit.lean").read_text()
    (dest / "Audit.lean").write_text(audit)
    digest = hashlib.sha256()
    for path in sorted(dest.rglob("*.lean")):
        digest.update(path.relative_to(dest).as_posix().encode() + b"\0")
        digest.update(hashlib.sha256(path.read_bytes()).digest())
    print("Source snapshot", digest.hexdigest(), len(order), "modules", flush=True)
    for mod in order:
        path = Path(*mod.split("."))
        print("Build", mod, flush=True)
        log = run("lean", "-j2", "-o", str(path)+".olean", str(path)+".lean", cwd=dest)
        if "uses `sorry`" in log:
            raise SystemExit(log)
    log = run("lean", "-j2", "Audit.lean", cwd=dest)
    print(log, flush=True)
    found = dict(re.findall(r"'([\w.]+)' depends on axioms: \[([^\]]*)\]", log))
    for name in re.findall(r"^'([\w.]+)' does not depend on any axioms$", log, re.M):
        if name in found:
            raise SystemExit("Conflicting axiom reports for " + name)
        found[name] = ""
    targets = set(re.findall(r"^#print axioms ([\w.]+)", audit, re.M))
    if not targets or set(found) != targets or any(
        s and not set(s.split(", ")).issubset({"propext", "Classical.choice", "Quot.sound"})
        for s in found.values()):
        raise SystemExit("Unexpected axiom report")
    # LeanChecker is a separate application of the kernel to compiled terms.
    print("Clean build passed", len(order), "modules,", len(targets), "audits", flush=True)
    if not args.only_fresh:
        driver = "import LeanChecker\n#eval do\n" + "".join(
            f"  replayFromImports `{mod}\n" for mod in order)
        (dest / "Replay.lean").write_text(driver)
        print("Replaying project modules", flush=True)
        print(run("lean", "-j2", "Replay.lean", cwd=dest), flush=True)
        print("Project replay passed", len(order), "modules,", len(targets), "audits", flush=True)
    if args.fresh or args.only_fresh:
        print("Replaying from empty environment", flush=True)
        print(run("leanchecker", "--fresh", "-v", "Results", cwd=dest), flush=True)
        print("Fresh replay passed", flush=True)
