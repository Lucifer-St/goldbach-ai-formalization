"""Independent integer-only root sieve for the characteristic-three slice spectrum.
Python >=3.9, NumPy. No root test uses the trace-slice identity or discriminants.
"""
from collections import Counter
from math import isqrt
import numpy as np

def field(m):
    q=3**m
    e=np.arange(q,dtype=np.int32)
    p3=3**np.arange(m)
    digits=e[:,None]//p3%3
    add=((digits[:,None]+digits[None,:])%3 @ p3).astype(np.int32)
    neg=np.argmax(add==0,axis=1)
    # Find the first monic irreducible modulus X^m + f(X) by testing
    # invertibility of every nonzero element. f is base-3 encoded.
    for f in range(1,q):
        if f%3==0: continue
        xmul=add[e*3%q,np.where(e<q//3,0,np.where(e<2*q//3,neg[f],f))]
        mul=np.zeros_like(add)
        terms=np.array([e*0,e,neg])
        for j in reversed(range(m)):
            mul=add[xmul[mul],terms[digits[:,j]]]
        if np.all(mul[1:,1:]):
            assert np.all(np.any(mul[1:,1:]==1,axis=1))
            break
    else: raise AssertionError('no modulus')
    return q,e,add,neg,mul,f

def spectrum(q,m,K,H):
    out=Counter({0:(q+1)//2})
    N=q-1
    def row(six,n,d):
        assert six%6==0 and n>=0 and n%d==0,(q,K,H,six,n,d)
        if n: out[six//6]+=n//d
    if m%2:
        row(2*q,N+2*K,6)
        for y in (-isqrt(3*q),isqrt(3*q)):
            row(2*q-3+y,N-K+y*H,6)
    else:
        for y in (-isqrt(q),isqrt(q)):
            row(2*q+2*y,N+2*K+2*y*H,12)
            row(2*q-3-y,N-K-y*H,6)
    assert sum(out.values())==q
    return out

def verify(m):
    q,E,A,N,M,f=field(m)
    sq=M[E,E];cube=M[E,sq];inv=np.argmax(M==1,axis=1)
    tr=0;term=E
    for _ in range(m):
        tr=A[tr,term];term=cube[term]
    assert tr.max()<=2 and tr.max()==2
    chi=np.where(E==0,0,np.where(np.isin(E,sq),1,-1))
    # For g=X^2+uX+v, exclude v=-x^2-ux for each x.
    Q=np.ones((q,q),dtype=bool)
    Q[E[:,None],N[A[sq,M]]]=False
    # For h=X^3-(u-c)X-(v-d), exclude v-d=x^3-(u-c)x.
    C=np.ones((q,q),dtype=bool)
    C[E[:,None],A[cube,N[M]]]=False
    # Integer character sums by 2*Re(psi(x)) in {2,-1}.
    r=np.where(tr==0,2,-1)
    K2=r[A[E[1:],M[:,inv[1:]]]].sum(axis=1)
    H2=(np.equal(sq,E[:,None])*r).sum(axis=1)
    assert np.all(K2%2==0) and np.all(H2%2==0)
    K=K2//2; H=H2//2
    spectra=[spectrum(q,m,k,h) for k,h in zip(K,H)]
    g=isqrt(q) * (-1)**(m//2+1) if m%2==0 else isqrt(3*q)*(-1)**((m-1)//2)
    cr=np.argsort(cube)
    cs=E if m<=4 else [0,1] if m==5 else [0]
    totals=np.zeros((len(cs),q),dtype=np.int64)
    for i,c in enumerate(cs):
        for d in E:
            V=A[cr[A[sq[c],N[d]]],N[c]]
            S=(Q & C[A[E,N[c]][:,None],A[E,N[d]]]).sum(axis=1)
            assert Counter(S.tolist())==spectra[V],(q,c,d,V)
            assert 6*S.sum()==(q-1)**2+K[V]+q*H[V]
            assert not S[c]
            a=E[1:]; t=A[a,M[V,inv[a]]]
            correction=g*chi[a]*(np.where(tr[t]==2,-1,tr[t]) if m%2 else r[t])
            assert np.all(6*S[A[c,sq[a]]]==2*(q-1)+r[t]+correction)
            totals[i,d]=S.sum()
    if len(cs)==q:
        assert np.all(6*totals.sum(axis=0)==q*(q*q-2*q+chi+q*(E==0)))
        assert np.all(6*totals.sum(axis=1)==q*(q-1)**2)
    print(f'q={q} modulus=X^{m}+[{f}]_3 targets={len(cs)*q} slices={len(cs)*q*q} OK')
    return len(cs)*q,len(cs)*q*q

if __name__=='__main__':
    results=[verify(i) for i in range(1,7)]
    print('Total targets:',sum(a for a,b in results),'total slices:',sum(b for a,b in results))
