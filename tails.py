"""Exact interval certificate for omitted small low words in the finite checks."""
from fractions import Fraction as Q


def tails(p, target):
    n = 1 << p
    U = n**2 * 2**16
    # All box endpoints are multiples of 1/U. Products have units of 1/U^2.
    def r(x):
        if x < 0:
            return -r(-x)
        k = max(0, x.bit_length()-p)
        m = 1 << k
        q, t = divmod(x, m)
        return m*(q + (2*t > m or (2*t == m and q%2)))

    g = U//(n*n)
    cells = {}
    for h in range(U, 2*U, 2*U//n):
        a = [-g, g]
        v = g
        while v <= U//n:
            for b in (-v, v):
                if r(h+b)==h:
                    a.append(b)
            v += 1 << (v.bit_length()-p)
        cells[h] = a[2:]

    num, den = target.numerator, target.denominator*n*n
    count, depth = 0, 0
    for x, ax in cells.items():
        for y, by in cells.items():
            h = r(x*y)
            e = x*y-h

            def result(a, b):
                return h+r(e+r(r(x*b)+a*y))

            def visit(a, A, b, B, level):
                nonlocal count, depth
                lo, hi = (x+a)*(y+b), (x+A)*(y+B)
                zlo, zhi = result(a, b), result(A, B)
                if (zhi-lo)*den < num*lo and (hi-zlo)*den < num*hi:
                    count += 1
                    depth = max(depth, level)
                    return
                assert max(A-a, B-b)>1, (p,x,y,a,A,b,B)
                if A-a > B-b:
                    m = (a+A)//2
                    visit(a,m,b,B,level+1)
                    visit(m,A,b,B,level+1)
                else:
                    m = (b+B)//2
                    visit(a,A,b,m,level+1)
                    visit(a,A,m,B,level+1)

            visit(-g,g,-g,g,0)
            for a in ax:
                visit(a,a,-g,g,0)
            for b in by:
                visit(-g,g,b,b,0)
    return count, depth


if __name__=="__main__":
    if not __debug__:
        raise SystemExit("Enable assertions")
    for p in (3,4,5):
        u = Q(1,1<<p)
        t = Q(64*5904,169744) if p==3 else (5-12*u+3*u*u)/((1+3*u-3*u*u)*(1+3*u-u*u))
        print(p, t, float(t), tails(p,t), flush=True)
