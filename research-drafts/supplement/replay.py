"""Rebuild and replay the selected formal fragments in an empty temporary directory.

Run within the dependency environment given in README.md. Mathlib is
sufficient for C and E. D needs three additional compiled public imports.
"""
from pathlib import Path
import os
import subprocess
import sys
import shutil
import tempfile
import hashlib

ROOT = Path(__file__).resolve().parent
ORDER = {'C': ['BlueChar3CubicGoldbachSecondaryTerm',
       'FqtCovariance',
       'FqtTrace',
       'FqtIntegerLaw',
       'FqtGoldbachCovariance',
       'FqtQuadraticKernel',
       'FqtTranslations',
       'FqtThird',
       'FqtSupport',
       'FqtMultiplicities'],
 'D': ['R5CircleDense',
       'R5CircleDensity',
       'CheckR5',
       'RadiusExceptions',
       'RadiusLoss',
       'RadiusAsymptotic',
       'RadiusMirror',
       'RadiusShift',
       'RadiusUniform'],
 'E': ['R6WalshVerified',
       'ExactShell',
       'ShortMiddle',
       'LongMiddle',
       'SpectralCutoff',
       'FourthShell']}


def check(code):
    lean = shutil.which('lean')
    checker = shutil.which('leanchecker')
    if lean is None or checker is None:
        raise RuntimeError('Please put the pinned Lean bin directory on PATH.')
    paths = [str(Path(p).resolve()) for p in os.environ.get('LEAN_PATH','').split(os.pathsep) if p]
    with tempfile.TemporaryDirectory(prefix='paper-'+code+'-') as folder:
        env = dict(os.environ, LEAN_PATH=os.pathsep.join([folder]+paths), LEAN_NUM_THREADS='2')
        def execute(args):
            subprocess.run(args, check=True, cwd=folder, env=env)
        for stem in ORDER[code]:
            source = ROOT/code/'lean'/(stem+'.lean')
            shutil.copyfile(source,Path(folder)/source.name)
            print(stem, hashlib.sha256(source.read_bytes()).hexdigest(),flush=True)
            execute([lean,'--root=.','-j2','--tstack=131072','-DautoImplicit=false',
                     '-DrelaxedAutoImplicit=false','-o',stem+'.olean',source.name])
            execute([checker,'-v',stem])


if __name__ == '__main__':
    if not sys.argv[1:] or not set(sys.argv[1:]) <= set(ORDER):
        raise SystemExit('Usage: python replay.py C E    or    python replay.py D')
    for group in sys.argv[1:]:
        check(group)
