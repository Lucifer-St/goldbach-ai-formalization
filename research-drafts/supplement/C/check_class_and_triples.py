"""Check class-number frequencies and third moments, with exact integer arithmetic."""
from collections import Counter
from math import isqrt
import numpy as np
from verify_slice_spectrum import field


def kronecker(D):
    # All positive reduced forms, imprimitive included. D == 1 (mod 3),
    # so Q(i) and Q(sqrt(-3)) never enter for these discriminants.
    assert D < 0 and D % 4 in (0, 1) and D % 3 == 1
    total = 0
    for a in range(1, isqrt(-D // 3) + 1):
        for b in range(-a, a + 1):
            c, rem = divmod(b*b-D, 4*a)
            if not rem and a <= c and (b >= 0 or (abs(b) < a and a < c)):
                total += 1
    return total


def check(m):
    q, e, add, neg, mul, _ = field(m)
    sq = mul[e, e]
    cube = mul[e, sq]
    tr, z = e*0, e
    for _ in range(m):
        tr, z = add[tr, z], cube[z]
    inv = (mul == 1).argmax(axis=1)
    psi = np.where(tr == 0, 2, -1)
    K = psi[add[e[1:], mul[:, inv[1:]]]].sum(axis=1)//2
    H = ((sq == e[:, None])*psi).sum(axis=1)//2
    types = Counter(zip(K[1:], H[1:]))
    assert (K[0], H[0]) == (-1, 1)
    expected = Counter()
    bound = isqrt(4*q-1)
    for k in range(-bound, bound+1):
        if k % 3 != 2:
            continue
        D = k*k-4*q
        M = kronecker(D)
        if k % 2:
            expected[k, -1] += M
        else:
            L = kronecker(D//4) if (q+1+k) % 4 == 0 else 0
            expected[k, 2] += L
            expected[k, 0] += M-L
    assert types == +expected
    if q>=9:
        pairs=set(types) | {(-1,1)}
        for rho in (-1,3):
            if q==9 and rho==3:
                continue
            e0=(-1)**m
            assert len({(1+e0*q*rho)*k+(q*q+e0*q*rho)*h for k,h in pairs})==len(pairs)
    U = K+q*H
    if q >= 27:
        assert len(set(U)) == len(types)+1
    # Every triple with one shift at the origin, modulo translation.
    ap = triples = 0
    if q <= 81:
        root = np.argsort(cube)
        values = U[add[root[add[sq[:, None], neg[e]]], neg[e][:, None]]]
        chi = np.where(e == 0, 0, np.where(np.isin(e, sq), 1, -1))
        eps = chi[neg[1]]
        def predicted(a, b, c, d):
            z = add[root[add[sq[a], neg[b]]], neg[a]]
            w = add[root[add[sq[c], neg[d]]], neg[c]]
            if add[a,c] == 0:
                D = add[z,w]
                return (1+3*eps*q)*(q*int(D == 0)-1) + q*(3+eps*q)*chi[D]
            i, j = root[neg[a]], root[neg[c]]
            l1, l2, l3 = add[i,neg[j]], j, neg[i]
            D = add[mul[l2,z], mul[l3,w]]
            phi = add[add[inv[l1],inv[l2]],inv[l3]]
            rho = chi[mul[l1,l2]] + chi[mul[l2,l3]] + chi[mul[l3,l1]]
            y = mul[phi,D]
            return (1+eps*q*rho)*K[y] + (q*q+eps*q*rho)*H[y]
        def shift(a, b):
            return values[add[a, e][:, None], add[b, e]]
        for a in e[1:]:
            for b in e:
                second = shift(a, b)
                product = values*second
                assert product.sum() == 0
                assert (product*shift(neg[a], neg[b])).sum() == q*q*(q*q-1)
                ap += 1
                if q <= 9 or (q == 27 and b == 0):
                    for c in e[1:]:
                        if c == a:
                            continue
                        for d in e:
                            t, rem = divmod(int((product*shift(c,d)).sum()), q*q)
                            assert not rem and t % 3 == 2
                            assert predicted(a,b,c,d) == t, (m,a,b,c,d,t,predicted(a,b,c,d))
                            triples += 1
    print(f'q={q} class_counts=OK AP={ap} transverse_triples={triples}')


if __name__ == '__main__':
    for degree in range(1, 7):
        check(degree)
