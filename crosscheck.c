/* Independent small-precision verification. Dyadics are exact in binary64
   here. Round via frexp, nearbyint and ldexp. Check a uniform partition
   of the entire small-low interval instead of splitting it adaptively. */
#include <assert.h>
#include <fenv.h>
#include <float.h>
#include <math.h>
#include <stdio.h>

typedef struct { double x,L,R; } Box;
static int p;
static double rnd(double v) {
    int k;
    double m=frexp(v,&k);
    return ldexp(nearbyint(ldexp(m,p)),k-p);
}
static double endpoint(double x,double a,double y,double b,double h,double e) {
    double t=rnd(x*b);
    return h+rnd(e+rnd(t+a*y));
}

static void check(int bits, long num, long den) {
    p=bits;
    int n=1<<p;
    double u=1.0/n,g=u*u;
    Box boxes[3000];
    int count=0;
    for(int i=n/2;i<n;i++) {
        double x=2*i*u;
        /* These four closed subintervals also take care of zero and +/-g. */
        for(int k=-2;k<2;k++)
            boxes[count++]=(Box){x,k*g/2,(k+1)*g/2};
        for(int j=n/2;j<n;j++)
            for(int k=-2*p;k<=-p;k++) {
                double t=ldexp(2*j*u,k);
                if(t<=g || t>u) continue;
                for(int s=-1;s<=1;s+=2) {
                    double a=s*t;
                    if(rnd(x+a)==x) {
                        assert(count<3000);
                        boxes[count++]=(Box){x,a,a};
                    }
                }
            }
    }
    int hits=0;
    for(int i=0;i<count;i++) for(int j=0;j<count;j++) {
        Box a=boxes[i],b=boxes[j];
        double x=a.x,y=b.x;
        double h=rnd(x*y),e=x*y-h;
        double L=(x+a.L)*(y+b.L), R=(x+a.R)*(y+b.R);
        double lo=endpoint(x,a.L,y,b.L,h,e);
        double hi=(L==R)?lo:endpoint(x,a.R,y,b.R,h,e);
        /* |hi-L| and |R-lo| <= 10g by the error budget and the box widths.
           After scaling by U^2 <= 2^28 the following comparisons require
           at most 53 significant bits. */
        double up=(hi-L)*den*n*n,down=(R-lo)*den*n*n;
        assert(up<=num*L && down<=num*R);
        if(up==num*L || down==num*R) {
            assert(L==R);
            assert(x==y && x==(p==3?1.5:1+2*u));
            assert(a.L==(p==3?7.0/64:u-3*g));
            assert(b.L==(p==3?7.0/64:u-g));
            hits++;
        }
    }
    assert(hits==1);
    printf("uniform cover %d %d unique\n",p,count*count);
}
int main(void) {
    _Static_assert(FLT_RADIX==2 && DBL_MANT_DIG==53,"need binary64");
    assert(fegetround()==FE_TONEAREST);
    check(3,23616,10609);
    check(4,279296,91203);
    check(5,4852736,1249923);
}
