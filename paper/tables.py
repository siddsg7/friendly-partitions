"""Prepare the integer star integrals. Only a C++17 compiler and Python 3 are needed."""
from array import array
from fractions import Fraction as F
from math import isqrt
from pathlib import Path
from subprocess import run
import sys
import mono_res as res

G=res.G
TYPES=[(d,h) for d in range(2,8) for h in range(max(0,d-4),d//2+1)]
TYPES += [(d,-1) for d in range(2,7)]
SHIFT={(2,0):140,(3,0):50,(4,0):50,(4,1):40,(5,1):40,(6,2):30}
GRID=list(range(200,280))+list(range(280,681,2))

def offsets(p):
    s=max(0,min(160,2*(p-200),680-p))
    return [SHIFT.get(pair,0)*s*(G//160000) for pair in TYPES]

def sroot(x):
    m=10**20
    return F(isqrt(x*m*m),m)
def ab(d,j):
    if d==2 and j==2:return 0,0
    u=sroot((d-1)*(j-1))-1;v=sroot(d*j)
    w=sroot(d-1)+sroot(j-1)
    e=F(1,10**20)
    a=int(G*v/u);b=int(G*w/u)
    for n,t in [(a,v),(b,w)]:
        assert 0<n<6*G and n-2<=G*t/(u+e) and G*(t+2*e)/u<=n+2
    return a,b
def inv(d):
    if d==2:return 0
    return isqrt(G*G//(d*(d-2)))
def data():
    def arr(seq):
        a=array('q',seq)
        assert a.itemsize==8
        return a.tobytes()
    yield arr([G,res.M,res.H,len(TYPES),len(GRID)])
    for d,h in TYPES:
        yield arr([d,max(h,d-4),inv(d)])
        for j in range(2,8): yield arr(ab(d,j))
    yield arr(res.cdf_grid())
    yield arr(res.pdf_grid())
    for d,h in TYPES:
        h=max(h,d-4)
        if d>=3 and h>=1:
            yield arr(res.L_grid(d,h))
            yield arr(res.Q_grid(d-1,h+1))
    for p in GRID: yield arr([p]+offsets(p))

if __name__=='__main__':
    import tempfile
    here=Path(__file__).resolve().parent
    with tempfile.TemporaryDirectory() as tmp:
        exe=Path(tmp)/'integrals'
        run(['c++','-std=c++17','-O3','-fno-strict-overflow',str(here/'integrals.cpp'),'-o',str(exe)],check=True)
        result=run([str(exe)],input=b''.join(data()),capture_output=False,stdout=-1,check=True)
        out=here/'edges.txt'
        if '--check' in sys.argv:
            assert out.read_bytes()==result.stdout
            print('Recomputed all star bounds and matched edges.txt')
        else:
            out.write_bytes(result.stdout)
            print('Recomputed all star bounds in edges.txt')

