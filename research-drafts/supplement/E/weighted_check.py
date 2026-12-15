"""Weighted XOR autocorrelations and Fourier evaluation of finite odd-denominator sums.
The output contains rounded floating point data. It does not estimate an infinite tail.
"""
from math import comb,gcd,isqrt,log,cos,pi,fsum
import numpy as np
from hamming import walsh

def shell(k):
    m=2**k
    p=np.ones(2*m,dtype=bool)
    p[:2]=False
    for i in range(2,isqrt(2*m)+1):
        if p[i]: p[i*i::i]=False
    x=np.flatnonzero(p[1::2])
    f=np.zeros(m)
    f[x]=np.log(2*x+1)/2
    values=walsh(walsh(f)**2)/m
    orders=np.fromiter((i.bit_count() for i in range(m)),np.int8,count=m)
    masses=np.bincount(orders,weights=values,minlength=k+1)
    assert np.isclose(masses.sum(),f.sum()**2,rtol=1e-12)
    assert np.isclose(masses[-1],(f*f[::-1]).sum(),rtol=1e-11)
    if k<=10:
        direct=np.zeros(k+1)
        for a in x.tolist():
            for b in x.tolist():
                direct[(a^b).bit_count()]+=f[a]*f[b]
        assert np.allclose(masses,direct,rtol=1e-10,atol=1e-7)
    return [z/(m*comb(k,j)) for j,z in enumerate(masses)]

def comparison():
    # Fourier transform of the uniform doubling orbit of 1, then keep unit frequencies.
    blocks=[[1.0] for j in range(8)]
    for r in range(3,4002,2):
        if not any(r%(d*d)==0 for d in range(3,isqrt(r)+1,2)):
            x=1
            mass=np.zeros(r)
            while mass[x]==0:
                mass[x]=1
                x=2*x%r
            v=np.fft.rfft(mass/mass.sum()).real
            a=np.arange(1,len(v))
            c=v[1:][np.gcd(a,r)==1]
            phi=2*len(c)
            for j in range(1,8):
                blocks[j].append(float(np.sum(c**j))*2/phi**2)
        if r in (511,1001,4001):
            b=[fsum(row) for row in blocks]
            if r==511:
                assert abs(b[4]-1.0348074006431)<2e-13
            if r>=1001: yield r,b

if __name__=='__main__':
    print('k,j,D,u_j,partial_j,u_complement,partial_next')
    sums=list(comparison())
    for k in (6,8,10,16,20,22):
        u=shell(k)
        if k<16:continue
        for j in range(3,7):
            for d,b in sums:
                print(f'{k},{j},{d},{u[j]:.7f},{b[j]:.7f},{u[k-j]:.7f},{b[j+1]:.7f}')
