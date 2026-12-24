"""Independent exact reference arithmetic and checks of both finite searches."""
import csv
from fractions import Fraction as Q
from pathlib import Path
import sys
from tails import tails


def peak(p):
    if p == 3:
        return Q(23616,10609)
    u = Q(1,2**p)
    return (5-12*u+3*u*u)/((1+3*u-3*u*u)*(1+3*u-u*u))


def example(p):
    if p == 3:
        return (Q(3,2), Q(7,64))*2
    u = Q(1,2**p)
    return 1+2*u, u-3*u*u, 1+2*u, u-u*u


def evaluate(p, data):
    u = Q(1,2**p)

    def rn(t):
        if not t:
            return Q(0)
        t = Q(t)
        e = abs(t.numerator).bit_length()-t.denominator.bit_length()
        if abs(t) < Q(2)**e:
            e -= 1
        step = 2*u*Q(2)**e
        return round(t/step)*step

    x,a,y,b = data
    assert all(t == rn(t) for t in data)
    assert rn(x+a)==x and rn(y+b)==y
    P = (x+a)*(y+b)
    h = rn(x*y)
    e = rn(x*y-h)
    q = rn(x*b)
    j = rn(a*y+q)
    w = rn(e+j)
    z = rn(h+w)
    f = rn(w-rn(z-h))
    assert h+e==x*y and z+f==h+w and abs(h)>=abs(w)
    assert z+f-P == (q-x*b)+(j-a*y-q)+(w-e-j)-a*b
    t = abs((z+f-P)/P)/(u*u)
    assert t<=peak(p)
    return (z,f), t, (h,e,q,j,w)


def native(path):
    lines = Path(path).read_text().splitlines()
    counts = (10000,270400,6635776,39436,160780,649228)
    assert len(lines)==8
    for p, count, line in zip(range(3,9),counts,lines):
        precision,total,hits,d,P,U,*v = map(int,line.split())
        assert (precision,total,hits)==(p,count,1)
        assert tuple(Q(x,U) for x in v)==example(p)
        assert Q(d*4**p,P)==peak(p)
        print("grid",p,total,"unique")
    old = (Q(4515802244422058),-Q(2189678420952711,2**52),
           Q(4503988428047019),-Q(2248477851812015,2**52))
    with Path(__file__).with_name("vectors.csv").open() as f:
        rows = list(csv.reader(f))
    assert len(rows)==2
    for row,line,v in zip(rows,lines[6:],(old,example(53))):
        tag,*vals = line.split()
        *args,z,f = [Q(float.fromhex(t)) for t in vals]
        assert tag=="pair" and tuple(args)==v
        assert args==[Q(float.fromhex(t)) for t in row]
        out, t, _ = evaluate(53,v)
        assert out==(z,f)
        print("binary64", t, float(t))


def main():
    if not __debug__:
        raise SystemExit("Enable assertions")
    for p in range(3,201):
        u = Q(1,2**p)
        x,a,y,b = example(p)
        out,t,trace = evaluate(p,(x,a,y,b))
        assert t==peak(p)
        assert evaluate(p,(-8*x,-8*a,y/4,b/4))[1]==t
        if p>3:
            assert trace==(1+4*u,4*u*u,u,2*u-2*u*u,2*u)
            assert out==(1+6*u,0)
            assert evaluate(p,(y,b,x,a))[1]<t
            for v in ((x,-a,y,-b),(x,a,y,-b),(x,a+u*u,y,b),(x,a,y,b-u*u)):
                assert evaluate(p,v)[1]<t
        if p in (3,4,5,6,8,11,24,53):
            print("p",p,"peak",float(t),"out",out)
        if p<=5:
            stats = tails(p,t)
            assert stats=={3:(864,2),4:(8289,2),5:(82179,1)}[p]
            print("tails",p,*stats)
    if len(sys.argv)==2:
        native(sys.argv[1])
    print("All requested checks passed.")


if __name__=="__main__":
    main()
