"""Certified residual Gaussian tails and conditional hinge tables.

The labels R_i are centered normals of variance 1 and common correlation
-1/(d-1). Q_grid(d,k) approximates P[#(R_i<=x)>=k], L_grid(d,h)
approximates E[(h+1-#(R_i<=x))_+]/d. Values are nearest integers in
units 10^-8, ordered from x=-8 to x=8 with spacing 1/8192. Piecewise
linear interpolation and clipping x to this range incur total error
less than 5 units, excluding integer rounding in the interpolation.
The table calculation uses only standard-library integer arithmetic.
"""
from array import array
from fractions import Fraction as F
from functools import lru_cache
from math import comb, factorial, isqrt

G = 10**8
H = 8192
M = 8*H
S = 10**24
_A = 10**42
cache = lru_cache(None)

def _atan(r):
    return sum(F((-1)**j, (2*j+1)*r**(2*j+1)) for j in range(40))

def _exp(x):
    return sum((-x)**j / factorial(j) for j in range(10))

def _phi_table():
    # Machin's identity and alternating series. The error for pi is
    # at most 20/5^81 < 10^-54. Each exp argument is below 10^-8.
    pi = 16*_atan(5)-4*_atan(239)
    assert 20*10**54 < 5**81
    assert F(1,4*H*H) < F(1,10**8)
    v = isqrt((_A*_A*pi.denominator)//(2*pi.numerator))
    u = int(_A*_exp(F(1,8*H*H)))
    w = int(_A*_exp(F(1,4*H*H)))
    # Initial errors <2/_A. Both recurrences use factors in [0,1].
    # Multiplier error grows by <=3/_A at each step. The density
    # error stays below 4(2M+1)^2/_A < 10^-29.
    assert 4*(2*M+1)**2*10**29 < _A
    ans = []
    for j in range(2*M+1):
        ans.append(v//(_A//S))
        v,u = v*u//_A,u*w//_A
    # Each entry in units S is within 2/S of phi(j/(2H)).
    return ans

def _tail(values):
    # Given values in units S*S, integrate by Simpson on every full
    # mesh cell. Accumulate integers before the single division.
    den = S*6*H
    ans = [S]*(M+1)
    sm = 0
    for j in range(M-1,-1,-1):
        i = 2*j
        sm += values[i]+4*values[i+1]+values[i+2]
        ans[j] = S-sm//den
    return ans

def _cubic(d):
    # Four-point Lagrange interpolation on the right half-line.
    # j is in half-steps. The multiplier sqrt(d/(d-2)) is rounded down.
    r = isqrt(S*S*d//(4*(d-2)))
    for j in range(2*M+1):
        v = j*r
        if v>=M*S:
            break
        i = max(0,min(M-3,v//S-1))
        u = v-i*S
        a,b,c,e = u,u-S,u-2*S,u-3*S
        yield i,-b*c*e,3*a*c*e,-3*a*b*e,a*b*c

def _eval(q, coeff):
    den = 6*S**3
    a = [(v*q[i]+w*q[i+1]+y*q[i+2]+z*q[i+3])//den
         for i,v,w,y,z in coeff]
    a.extend([S]*(2*M+1-len(a)))
    return a

def _check():
    # For x>=0, Q_2,1=1 and Q_2,2=2 Phi(x)-1. For d>=3,
    # Q'_{d,k}=d phi(x)(Q_{d-1,k-1}(a x)-Q_{d-1,k}(a x)),
    # a=sqrt(d/(d-2))<=7/4. This comes from conditioning on R_i=x.
    # On [0,inf) all derivatives from the right exist, and Cauchy's
    # estimate on a radius-1 disk gives |phi^(j)| < .7 j!.
    # The union bound yields 1-Q_{d,k}(8)<=7 phi(8)/8<7e-15.
    assert sum(F(32**j,factorial(j)) for j in range(100))>5*10**13
    f = F(7,10)
    b = [1,2,2,3,9,34]
    e = F(4,10**15)
    assert 2*F(1,10**15)+F(8*b[5],2880*H**4)+F(100,S) < e
    for d in range(3,8):
        c = [1] + [d*sum(comb(s-1,j)*f*factorial(j)*F(7,4)**(s-1-j)*
                       (1 if s-1==j else 2*b[s-1-j])
                       for j in range(s)) for s in range(1,6)]
        # On [0,3] the four Lagrange coefficients have total absolute
        # sum <=2. The product of distances from the four nodes is <=9.
        # The error in the input argument from the square root is
        # <=16/S. Values at x>=8 are replaced by 1.
        previous = max(F(7,10**15), 2*e+F(9,24)*b[4]/H**4+F(100,S))
        # Simpson's positive weights applied to phi total below .51,
        # by the same fourth-derivative estimate (true integral <=.5).
        assert F(1,2)+8*f*factorial(4)/(2880*H**4)<F(51,100)
        # Difference of two tails costs twice the individual error.
        # 10^-14 absorbs the 8-tail, density error and final truncation.
        assert F(7,10**15)+F(1000,S)<F(1,10**14)
        e = F(1,10**14)+8*c[5]/(2880*H**4)+F(102,100)*d*previous
        assert e < F(2,10**9)
        b = c
    # |Q''| <= d(.3+.4*(7/4)*.4*(d-1)) <=14 on either half:
    # 0<=Q'<=.4d, |phi'|<=.3, phi<=.4. The origin is a grid node.
    # L is a sum of at most d complementary tails divided by d.
    assert (F(2,10**9)+F(14,8*H**2))*G+F(1,2)<5

@cache
def _tables():
    _check()
    phi = _phi_table()
    raw = {}
    raw[2,1] = [S]*(M+1)
    raw[2,2] = _tail([2*S*p for p in phi])
    for d in range(3,8):
        coeff = list(_cubic(d))
        prev = [S]*(2*M+1)
        for k in range(1,d+1):
            nxt = _eval(raw[d-1,k],coeff) if k<d else [0]*(2*M+1)
            raw[d,k] = _tail([d*p*(a-b) for p,a,b in zip(phi,prev,nxt)])
            prev = nxt
    return raw

@cache
def cdf_grid():
    # On x>=0 the CDF is (1+Q_{2,2}(x))/2. Reflect across x=0.
    row=_tables()[2,2]
    den=2*S
    return array('q',((v*G+den//2)//den for v in
                     [S-x for x in row[:0:-1]]+[S+x for x in row]))

@cache
def pdf_grid():
    # Error beyond 8 is <=phi(8). |phi''|<1.4 by Cauchy's estimate.
    row=_phi_table()[::2]
    return array('q',((v*G+S//2)//S for v in row[:0:-1]+row))

def _raw(d,k):
    assert 2<=d<=7 and 1<=k<=d
    q=_tables()
    return [S-v for v in q[d,d-k+1][:0:-1]]+q[d,k]

@cache
def Q_grid(d,k):
    if k<=0:return array('q',[G])*(2*M+1)
    if k>d:return array('q',[0])*(2*M+1)
    return array('q',((v*G+S//2)//S for v in _raw(d,k)))

@cache
def L_grid(d,h):
    assert 2<=d<=7 and -1<=h<d
    if h<0:return array('q',[0])*(2*M+1)
    rows=[_raw(d,k) for k in range(1,h+2)]
    den=S*d
    return array('q',((((h+1)*S-sum(vals))*G+den//2)//den for vals in zip(*rows)))

if __name__=='__main__':
    _check()
    for d in range(2,8):
        q=[Q_grid(d,k) for k in range(1,d+1)]
        assert all(len(v)==2*M+1 for v in q)
        assert all(min(v)>=-1 and max(v)<=G+1 for v in q)
        assert all(abs(q[k][M]+q[d-1-k][M]-G)<=2 for k in range(d))
        print(d,[v[M] for v in q])

