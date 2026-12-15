"""Exact finite truncations of the positive series b_4. No floating point in the sums."""
from collections import Counter
from fractions import Fraction
from math import gcd
from decimal import Decimal,localcontext,ROUND_FLOOR

def mobius(d):
    m=1
    p=3
    while p*p<=d:
        if d%p==0:
            d//=p
            if d%p==0:
                return 0
            m=-m
        p+=2
    return -m if d>1 else m

def block(r):
    if r==1:
        return Fraction(1)
    if not mobius(r):
        return Fraction(0)
    orbit=[1]
    while (2*orbit[-1])%r!=1:
        orbit.append(2*orbit[-1]%r)
    y=orbit+[r-x for x in orbit]
    w=Counter((x+t)%r for x in y for t in y)
    # Sum of exp(2*pi*i*a*v/r) over unit a is sum_{d|(v,r)} d*mu(r/d).
    divs=[(d,d*mobius(r//d)) for d in range(1,r+1) if r%d==0]
    phi=sum(b for d,b in divs)
    assert phi==sum(gcd(x,r)==1 for x in range(r))
    value=0
    for d,b in divs:
        c=Counter()
        for x,n in w.items():
            c[x%d]+=n
        value+=b*sum(n*c[-x%d] for x,n in c.items())
    assert value>=0
    return Fraction(value,phi**2*len(y)**4)

def down(x):
    with localcontext() as c:
        c.prec=14
        c.rounding=ROUND_FLOOR
        return Decimal(x.numerator)/Decimal(x.denominator)

assert block(3)==Fraction(1,32) and block(5)==Fraction(1,1024)
assert block(7)==Fraction(1,6**5) and block(15)==Fraction(1,32768)
assert sum(map(block,[1,3,5,15]))==Fraction(33825,32768)
print("D,b4_partial_rounded_down,four_times_partial_rounded_down")
total=Fraction(0)
for r in range(1,512,2):
    total+=block(r)
    if r in (1,3,5,7,15,31,63,127,255,511):
        print(f'{r},{down(total)},{down(4*total)}')
