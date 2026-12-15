"""Exact shell counts for A = {x < 2^k : 3 does not divide 2x+1}.

Rows of the automaton are (x mod 3, y mod 3, number of unequal bits).
This is a check of the sharpness example, not a primality test.
"""
from collections import defaultdict, Counter
from fractions import Fraction
from math import comb

states = {(0, 0, 0): 1}
print("k,j,size,pairs,observed_ratio,limit")
for k in range(1, 129):
    update = defaultdict(int)
    for (a,b,d),n in states.items():
        for i in (0,1):
            for h in (0,1):
                update[(2*a+i)%3,(2*b+h)%3,d+(i!=h)] += n
    states = update
    m = 2**k
    assert sum(states.values())==m*m
    count = Counter()
    for (a,b,d),n in states.items():
        if a!=1 and b!=1:
            count[d] += n
    size = m-(m+1)//3
    assert count[0]==size and sum(count.values())==size*size
    if k<=8:
        A = [x for x in range(m) if (2*x+1)%3]
        assert Counter((x^y).bit_count() for x in A for y in A)==count
    for j in range(4,min(k,12)+1,2):
        observed=Fraction(m*count[j],size*size*comb(k,j))
        limit=1+Fraction(1,2**(j+1))
        # For each mask use the pair of Fourier characters on Z/3.
        # Equal / opposite nonzero frequencies give (-1/2)^(k-j) / (-1/2)^j.
        # The equal-frequency contribution includes the phase from the constant terms.
        z=Fraction(-1,2)
        predicted=(1-2*z**(k+1)+(z**j+z**(k-j+1))/2)/(1-z**(k+1))**2
        assert observed==predicted,(k,j,observed,predicted)
        print(f'{k},{j},{size},{count[j]},{float(observed):.12f},{float(limit):.12f}')
