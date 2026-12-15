"""Reproduce finite checks and compare the archived outputs. No network access."""
from pathlib import Path
import csv
import subprocess
import sys

here = Path(__file__).resolve().parent
jobs = [
    ('D', 'residue_check.py', 'residue_check.csv'),
    ('E', 'weighted_check.py', 'weighted_check.csv'),

    ('C', 'verify_slice_spectrum.py', 'slices.txt'),
    ('C', 'char3-twingold-covariance-check.js', 'translations.txt'),
    ('C', 'check_class_and_triples.py', 'triples.txt'),
    ('D', 'radii.py', 'radii.csv'),
    ('D', 'r5-verify-circle-spectrum.py', 'predecessors.txt'),
    ('E', 'odd_moduli.py', 'odd_moduli.csv'),
    ('E', 'local_class.py', 'local_class.csv'),
    ('E', 'hamming.py', 'counts.csv'),
]


def verify(letter, program, output):
    wd = here/letter
    cmd = ['node'] if program.endswith('.js') else [sys.executable, '-B']
    result = subprocess.run(cmd+[program], check=True, cwd=wd, text=True, stdout=subprocess.PIPE)
    lines = result.stdout.splitlines()
    expected = (wd/output).read_text(encoding='utf8').splitlines()
    ok = lines == expected
    if program=='weighted_check.py' and not ok and len(lines)==len(expected):
        def weighted_equal(a,b):
            return len(a)==len(b)==7 and a[:3]==b[:3] and all(abs(float(x)-float(y))<=1.01e-7 for x,y in zip(a[3:],b[3:]))
        ok = lines[0]==expected[0] and all(weighted_equal(a,b) for a,b in zip(csv.reader(lines[1:]),csv.reader(expected[1:])))
    if program=='hamming.py' and not ok and len(lines) == len(expected):
        # Integers are exact. The last column is rounded to eight decimals.
        def matches(a, b):
            return a[:3] == b[:3] and (a[3] == b[3] or abs(float(a[3])-float(b[3])) <= 1.1e-8)
        ok = all(matches(a,b) for a,b in zip(csv.reader(lines), csv.reader(expected)))
    if not ok:
        raise ValueError('Output differs for '+program)
    print(letter, program, len(lines), 'lines OK', flush=True)


if __name__ == '__main__':
    selected = sys.argv[1:] or ['C','D','E']
    if not set(selected) <= set('CDE'):
        raise SystemExit('Usage: python verify.py [C] [D] [E]')
    for job in jobs:
        if job[0] in selected:
            verify(*job)
