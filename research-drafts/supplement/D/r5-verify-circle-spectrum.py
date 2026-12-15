"""Small-scale checks for the predecessor circle-spectrum problem.

These tests cannot decide the eventually-for-every-even-N statement.
"""
from math import isqrt
from random import Random

nmax = 30_000
prime = bytearray(b'\1') * (nmax + 1)
prime[:2] = b'\0\0'
for p in range(2, isqrt(nmax) + 1):
    if prime[p]:
        prime[p*p::p] = b'\0' * ((nmax-p*p)//p+1)
primes = [p for p in range(nmax + 1) if prime[p]]
test = list(range(4, 3001, 2)) + sorted(
    Random(20261213).sample(range(3002, nmax+1, 2), 200)
)
minimum = None
for n in test:
    a = [(p-1)**2 for p in primes if p < n and prime[n-p]]
    m = len(a)
    r = set()
    for i, x in enumerate(a):
        r.update(x + a[j] for j in range(i, m))
    assert m*m <= 3*len(r), (n,m,len(r))
    if m and (minimum is None or len(r)*minimum[1]**2 < minimum[2]*m**2):
        minimum = n, m, len(r)
print(len(test), 'values checked; lowest ratio at (N,M,|R|) =', minimum)
m = 263
r = {a*a+b*b for a in range(1,m+1) for b in range(a,m+1)}
assert len(r)==23045 and 3*len(r)<m*m
print('Symmetric toy set (not actual prime pairs): M=',m,'and |R|=',len(r))
