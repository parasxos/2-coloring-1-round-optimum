"""Build the publication proof, check the axiom lists and replay the compiled declarations."""
from hashlib import sha256
import json
import os
from pathlib import Path
import re
import subprocess
import sys

ROOT = Path(__file__).resolve().parent
EXPECTED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
THEOREMS = {"finite_bound", "iid_lower_bound", "universal_lower_bound",
            "optimum_lower_bound", "borel_optimum_lower_bound"}


def run(args, capture=False):
    return subprocess.run(args, cwd=ROOT, check=True, text=True,
                          stdout=subprocess.PIPE if capture else None).stdout


def main():
    for line in (ROOT / "SHA256SUMS").read_text().splitlines():
        expected, name = line.split("  ", 1)
        if sha256((ROOT / name).read_bytes()).hexdigest() != expected:
            sys.exit(f"Source digest mismatch: {name}")
    manifest = json.loads((ROOT / "lake-manifest.json").read_text())
    toolchain = (ROOT / "lean-toolchain").read_text().strip().split(":v")[-1]
    version = run(["lake", "env", "lean", "--version"], capture=True)
    if f"version {toolchain}," not in version:
        sys.exit(f"Unexpected Lean version: {version}")
    print(version.strip(), flush=True)
    for dep in manifest["packages"]:
        path = ROOT / ".lake/packages" / dep["name"]
        revision = run(["git", "-C", str(path), "rev-parse", "HEAD"], capture=True).strip()
        if revision != dep["rev"]:
            sys.exit(f"Dependency revision mismatch: {dep['name']}")
    run(["lake", "build", "Colouring"])
    log = run(["lake", "env", "lean", "AxiomAudit.lean"], capture=True)
    print(log, end="", flush=True)
    audited = {}
    for theorem, axioms in re.findall(r"'Colouring\.(\w+)' depends on axioms: \[([^\]]*)\]", log):
        audited[theorem] = {a.strip() for a in axioms.split(",") if a.strip()}
    if set(audited) != THEOREMS or any(v != EXPECTED_AXIOMS for v in audited.values()):
        sys.exit("Unexpected theorem coverage or axioms")
    run(["lake", "env", "lean", "KernelReplay.lean"])


if __name__ == "__main__":
    main()
