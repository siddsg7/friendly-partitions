"""Run this file with unoptimized Python 3.10+ and a C++17 compiler."""
import subprocess
import sys
from pathlib import Path

if not __debug__:
    raise SystemExit("Please remove -O and PYTHONOPTIMIZE. Assertions are part of verification.")
here=Path(__file__).resolve().parent
for args in [('density.py',),('tables.py','--check'),('certificate.py',)]:
    print('Running',*args,flush=True)
    subprocess.run([sys.executable,*args],cwd=here,check=True)
print('All numerical certificates passed. The mathematical argument is in degree-seven-proof.pdf.')

