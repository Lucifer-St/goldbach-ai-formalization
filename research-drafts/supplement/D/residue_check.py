"""Check the residue obstruction on individual coordinates and on distinct radii."""
from math import isqrt
from itertools import combinations_with_replacement

def primes(n):
    p=bytearray([1])*(n+1)
    p[:2]=b'\x00\x00'
    for i in range(2,isqrt(n)+1):
        if p[i]:
            p[i*i::i]=bytes(len(p[i*i::i]))
    return p

def loss(s):
    radii={a*a+b*b for a,b in combinations_with_replacement(s,2)}
    return len(s)*(len(s)+1)//2-len(radii)

print("N,mod3,M,removed,J1,J1_regular")
p=primes(20000)
for n in (8,14,20,48,2000,5000,10000,16384,20000):
    full=[x for x in range(2,n-1) if p[x] and p[n-x]]
    regular=[x-1 for x in full if x!=3 and n-x!=3]
    if n%3==2:
        assert all(a%6==0 for a in regular)
        assert loss(regular)==loss([a//6 for a in regular])
    if n%3==1:
        assert all(a%6==4 for a in regular)
        assert all((a*a+b*b)%12==8 for a,b in combinations_with_replacement(regular,2))
    j=loss([x-1 for x in full])
    j0=loss(regular)
    assert 0<=j-j0<=2*len(full)
    if n%3==2:
        overlap=len({4+a*a for a in regular} & {(n-4)**2+a*a for a in regular})
        assert j-j0==(overlap if 3 in full else 0)
    print(n,n%3,len(full),len(full)-len(regular),j,j0,sep=',')
