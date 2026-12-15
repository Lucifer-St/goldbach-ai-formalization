"""Exact ordered prime-pair counts by XOR masks, Python 3.10+ and NumPy."""
from math import comb, log, isqrt
import numpy as np


def walsh(a):
    y = a.copy()
    gap = 1
    while gap < y.size:
        block = y.reshape(-1, gap * 2)
        left = block[:, :gap].copy()
        right = block[:, gap:]
        block[:, :gap] = left + right
        right[:] = left - right
        gap *= 2
    return y


def count(k):
    assert 3 <= k <= 22
    M = 1 << k
    prime = np.ones(2*M, dtype=bool)
    prime[:2] = False
    for p in range(2, isqrt(2*M)+1):
        if prime[p]:
            prime[p*p::p] = False
    f = prime[1::2].astype(np.int64)
    # Intermediate second-transform sums bounded by M sum f^2 by Parseval.
    raw = walsh(walsh(f)**2)
    assert np.all(raw % M == 0)
    masks = raw // M
    assert np.all(masks >= 0)
    hist = [0]*(k+1)
    for mask, number in enumerate(masks):
        hist[mask.bit_count()] += int(number)
    assert hist[0] == int(f.sum()) and sum(hist) == hist[0]**2
    assert hist[k] == int(f @ f[::-1])
    if k <= 12:
        words = np.flatnonzero(f).tolist()
        direct = [0]*(k+1)
        for x in words:
            for y in words:
                direct[(x ^ y).bit_count()] += 1
        assert direct == hist
    return hist


if __name__ == '__main__':
    print('k,j,ordered_pairs,B')
    for k in [*range(3, 13), 14, 16, 18, 20, 22]:
        for j, pairs in enumerate(count(k)):
            B = pairs*log(2 << k)**2 / (4*(1 << k)*comb(k,j))
            print(f'{k},{j},{pairs},{B:.8f}')
