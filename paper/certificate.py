"""Rational verification of the 56 final steps. See verify.py for all tests."""
from tables import TYPES, offsets, GRID, G
from pathlib import Path
from fractions import Fraction as F
from itertools import combinations_with_replacement
import density

here=Path(__file__).resolve().parent
pairs=list(combinations_with_replacement(range(len(TYPES)),2))
def read(name):
    return [list(map(int,line.split())) for line in (here/name).read_text().splitlines()]

def coefficients(i,j):
    d,h=TYPES[i];e,g=TYPES[j]
    # Columns are E, f and Z_6.
    a=1-F(1,d)-F(1,e)
    b=F(h<0,d)+F(g<0,e)
    z=int(d>=6 and e>=6)-F(7,2)*(F(d>=6,d)+F(e>=6,e))
    if d<6 and e<6:z-=F(69,100)*a
    return a,b,z

def multipliers():
    cs=[coefficients(i,j) for i,j in pairs]
    integrals=read('edges.txt');coeffs=read('multipliers.txt')
    assert len(integrals)==len(coeffs)==len(GRID)==281
    assert len(pairs)==153
    worst=F(0)
    rows=[]
    for idx,(p,(p1,*edge),(p2,a,b,z)) in enumerate(zip(GRID,integrals,coeffs)):
        assert p==p1==p2 and len(edge)==len(pairs)
        A,B,Z=[F(x,10**7) for x in [a,b,z]]
        assert min(A,B,Z)>=0 and A<=F(2*p,1000)
        shifts=[F((2*h+1-d)*v,d*G) if d>2 else F(0)
                for (d,h),v in zip(TYPES,offsets(p))]
        for (i,j),s,(u,v,w) in zip(pairs,edge,cs):
            charge=F(s,G)+shifts[i]+shifts[j]
            error=charge-A*u-B*v-Z*w
            if error>worst:worst=error
        rows.append((F(p,1000),A,B,Z))
    assert worst<F(1,10**6),worst
    print('Edge comparisons',len(pairs)*len(rows),'max excess in billionths at most',1+worst*10**9//1)
    return rows

def run():
    rows=multipliers()
    assert F('.3546')*(3-F('1.056'))<F('.69')
    # Enough to allow for star chords, midpoint quadrature, tails and multipliers.
    assert F('.000060')+7*F('.000004')+F(7,2)*F('.000001')<F('.000100')
    assert density.gain(F('.8'))+F('.16')<F('.250')
    assert density.gain(F(2))<F('.004')
    assert density.gain(F('.4'))+F('.4')*F('.32')<F('.319')
    m=F('1.056')
    steps=read('steps.txt')
    low,high,grid=1,1,1
    for val,cut in steps:
        M=F(val,10000);h=F(cut,1000)
        d=5-2*m
        assert m<M<2 and 0<h<=F('.8') and d-1-2*h>0 and 1-h*M>0
        l=(1-h*M)/(d*d+d-1-2*h)
        r=(1-h*M)/(d-2*h)
        assert 0<l<r<F('.5')
        for x in [l,r]:
            E=M-2*x
            J=(1-(d-1)*x-h*E)/d
            assert E>F('.4') and J>0
            B=(2-m)*x
            low=min(low,J-(F('.250')-h/5)*E-F('.008'))
            high=min(high,J-(F('.319')-F('.68')*h)*E)
            Z=B-(1-x)/2
            for p,a,b,z in rows:
                grid=min(grid,J+p*h*E-a*E-b*B-z*Z)
        m=M
    print('Steps',len(steps),'final weight',m)
    print('Lower bounds on slack in millionths for left tail, right tail and grid',
          [v*10**6//1 for v in (low,high,grid)])
    assert min(low,high,grid)>F('.00049')
    assert m>F('1.5')
    print('Slack after all fixed errors exceeds 0.00039.')
if __name__=='__main__':
    run()

