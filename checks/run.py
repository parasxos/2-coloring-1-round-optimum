"""Run every companion check from any working directory with Python 3.9+."""
from pathlib import Path
import subprocess
import sys

if not __debug__:
    sys.exit("Run without -O")
root = Path(__file__).resolve().parent
for filename in ("constants", "identities", "first", "scalar", "long_band", "counts", "transport", "geometry", "area", "high"):
    print("\n" + filename + ".py", flush=True)
    subprocess.run([sys.executable, "-B", str(root / (filename + ".py"))], cwd=root, check=True)
print("\nAll checks passed.")
