"""Direct checks of the loss/energy identities for translated Goldbach sets."""
from collections import Counter
from itertools import combinations_with_replacement
from math import isqrt


def primes(n):
    a = bytearray(b'\x01') * (n+1)
    a[:2] = bytes(2)
    for p in range(2, isqrt(n)+1):
        if a[p]:
            a[p*p::p] = bytes(1+(n-p*p)//p)
    return a


def check(N, h, gold):
    A = sorted({abs(p-h) for p in gold})
    K = len(A)
    if h == 1:
        assert K == len(gold)
    if 2*h == N:
        assert K == (len(gold)+1)//2
    squares = [a*a for a in A]
    multiplicity = Counter(i+j for i,j in combinations_with_replacement(squares, 2))
    diagonal = {2*i for i in squares}
    D = len(multiplicity)
    loss = K*(K+1)//2-D
    energy = 4*sum((m-1)*(m-int(s in diagonal)) for s,m in multiplicity.items())
    ordered = Counter(i+j for i in squares for j in squares)
    assert D == len(ordered)
    assert energy == sum(t*t for t in ordered.values())-2*K*K+K
    assert 4*loss <= energy and 8*loss <= energy+4*K
    return N,h,len(gold),K,D,loss,energy


if __name__ == '__main__':
    prime = primes(10000)
    print("N,h,M,K,D,loss,off_diagonal_energy")
    for N in [*range(4, 2002, 2),3000,5000,7500,10000]:
        gold = [p for p in range(2,N) if prime[p] and prime[N-p]]
        centres = range(N+1) if N <= 120 else sorted({1, N//3, N//2})
        for h in centres:
            print(*check(N,h,gold),sep=',')
