"""Rational verification of the 1.056 prefix bound. No dependencies."""
from fractions import Fraction as F
from math import factorial
pi=F('3.14159')
K=F('.3546')
r=F(1,5)
assert 16*sum((-1)**k*r**(2*k+1)/(2*k+1) for k in range(6))-4*F(1,239)>pi
assert K*F('2.82')<1
s=F(5,7)*K*pi
assert 0<s<1
u=sum((-1)**k*s**(2*k)/factorial(2*k) for k in range(5))
assert 0<u and 49*u*u<24

def gain(h):
    # Upper bound on sup_p [k(p)-h*p].
    assert 0<=h<=2
    t=h*h/(4*pi*K*K)
    assert t<3
    return K*(1+sum((-1)**(j+1)*t**j/((2*j-1)*factorial(j))
                    for j in range(1,22)))-h/2

rows=[(540,748),(690,585),(790,528),(860,486),(910,454),
      (945,430),(970,412),(990,399),(1005,388),(1016,380),
      (1026,374),(1033,369),(1039,365),(1044,361),(1047,358),
      (1050,357),(1052,355),(1053,354),(1054,353),(1055,352)]
rows=[(u*10,v) for u,v in rows]+[(10555,351),(10558,351),(10560,351)]
def test(m,M,h):
    d=5-2*m
    assert 0<=m<M<2 and d-1-2*h>0 and 0<h*M<1
    X=(1-h*M)/(d*d+d-1-2*h)
    Z=(1-h*M)/(d-2*h)
    assert 0<X<Z<F('.3')
    sl=[]
    for x in [X,Z]:
        E=M-2*x
        y=(1-(d-1)*x-h*E)/d
        assert E>F('.18') and y>0
        for r in [0,2]:
            g=(E+r)*gain((h*E+2*r)/(E+r))
            sl.append(y-g)
    print(m,M,h,*[v*10**9//1 for v in sl])
    assert min(sl)>F('.000016'),min(sl)
    return min(sl)

if __name__=='__main__':
    m=F(0);best=1
    for M,h in rows:
        M,h=F(M,10000),F(h,1000)
        best=min(best,test(m,M,h))
        m=M
    assert m==F('1.056')
    print('Minimum slack in billionths',best*10**9//1)
