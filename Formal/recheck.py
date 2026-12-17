"""Clean build of the whole development, scan for forbidden constructs and axiom audit.

Run from Formal/ after `lake exe cache get`:

    python3 recheck.py

The kernel replay is done by Comparator, see ComparatorChallenges/README.md.
"""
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
args = parser.parse_args()
env = dict(os.environ)

# The statement file states the result without proofs. It is the only source allowed to use `sorry`.
CHALLENGE = "ComparatorChallenges/ExactOptimum.lean"
ROOTS = ["Results", "Audit", "AxiomAudit", "Colouring", "Solution.ExactOptimum",
         "ComparatorChallenges.ExactOptimum"]
FORBIDDEN = re.compile(r'\b(sorry|admit|native_decide|axiom|unsafe|implemented_by)\b')
IMPORT = re.compile(r"^(?:public\s+)?(?:meta\s+)?import\s+(?:all\s+)?([\w.]+)", re.M)
STANDARD = {"propext", "Classical.choice", "Quot.sound"}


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
for dep in json.loads((root / "lake-manifest.json").read_text())["packages"]:
    p = args.packages.resolve() / dep["name"]
    if run("git", "rev-parse", "HEAD", cwd=p).strip() != dep["rev"]:
        raise SystemExit("Unexpected dependency " + str(p))

with tempfile.TemporaryDirectory() as td:
    dest = Path(td)
    for name in ("lean-toolchain", "lakefile.toml", "lake-manifest.json"):
        shutil.copyfile(root / name, dest / name)
    (dest / ".lake").mkdir()
    os.symlink(args.packages.resolve(), dest / ".lake/packages")
    order = []

    def visit(mod):
        path = Path(*mod.split(".")).with_suffix(".lean")
        if mod in order or not (root / path).exists():
            return
        order.append(mod)
        source = (root / path).read_text()
        scanned = source.replace("sorry", "") if path.as_posix() == CHALLENGE else source
        if FORBIDDEN.search(scanned):
            raise SystemExit("Review forbidden construct in " + str(path))
        (dest / path).parent.mkdir(exist_ok=True, parents=True)
        (dest / path).write_text(source)
        for dep in IMPORT.findall(source):
            visit(dep)

    lakefile = (root / "lakefile.toml").read_text()
    targets = [m for block in re.findall(r"^roots\s*=\s*\[(.*?)\]", lakefile, re.S | re.M)
               for m in re.findall(r'"([\w.]+)"', block)]
    for mod in ROOTS + targets:
        visit(mod)
    digest = hashlib.sha256()
    for path in sorted(dest.rglob("*.lean")):
        if ".lake" in path.parts:
            continue
        digest.update(path.relative_to(dest).as_posix().encode() + b"\0")
        digest.update(hashlib.sha256(path.read_bytes()).digest())
    print("Source snapshot", digest.hexdigest(), len(order), "modules", flush=True)
    log = run("lake", "build", "Proof", "Colouring", "Checks", "--no-ansi", cwd=dest)
    for line in log.splitlines():
        if "declaration uses `sorry`" in line and not line.startswith("warning: " + CHALLENGE + ":"):
            raise SystemExit(line)
    audit = (root / "Audit.lean").read_text()
    found = dict(re.findall(
        r"^info: Audit\.lean:\d+:\d+: '([\w.]+)' depends on axioms: \[([^\]]*)\]", log, re.M))
    for name in re.findall(
            r"^info: Audit\.lean:\d+:\d+: '([\w.]+)' does not depend on any axioms$", log, re.M):
        if name in found:
            raise SystemExit("Conflicting axiom reports for " + name)
        found[name] = ""
    audited = set(re.findall(r"^#print axioms ([\w.]+)", audit, re.M))
    if not audited or set(found) != audited or any(
            s and not set(s.split(", ")).issubset(STANDARD) for s in found.values()):
        raise SystemExit("Unexpected axiom report")
    print("Clean build passed", len(order), "modules,", len(audited), "audits", flush=True)
