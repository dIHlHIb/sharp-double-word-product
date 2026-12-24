/* C11. Scaled integers for the small domains. IEEE binary64 for the examples. */
#include <assert.h>
#include <fenv.h>
#include <float.h>
#include <math.h>
#include <stdio.h>
#include <stdint.h>
#include <stdlib.h>

typedef int64_t I;
typedef struct { I h,l; } Pair;
typedef struct { I dn,dd,count,hits; Pair a,b; } Best;
static I N,U;
static I rn(I x) {
    if (x<0) return -rn(-x);
    I g=1;
    while (x>=N*g) g*=2;
    I q=x/g,r=x%g;
    return g*(q+(2*r>g || (2*r==g && (q&1))));
}
static I next(I x) {
    I g=1;
    while (x>=N*g) g*=2;
    return x+g;
}
static void inspect(Pair x,Pair y,Best *max) {
    /* Inputs in units 1/U. All products in units 1/U^2. */
    I h=rn(x.h*y.h), e=x.h*y.h-h;
    I q=rn(x.h*y.l), j=rn(q+x.l*y.h);
    I w=rn(e+j), z=rn(h+w), f=rn(w-rn(z-h));
    assert(z+f==h+w && rn(e)==e);
    I P=(x.h+x.l)*(y.h+y.l), E=llabs(z+f-P);
    max->count++;
    /* At p<=5, P<4U^2<=2^30. At p<=8 in the restricted region,
       P<2^33, and E <= 8 U^2/N^2 <= 2^19. */
    if (E*max->dd > P*max->dn) {
        max->dn=E;max->dd=P;max->a=x;max->b=y;max->hits=1;
    } else if (E*max->dd==P*max->dn) max->hits++;
}
static void report(int p,Best b) {
    printf("%d %lld %lld %lld %lld %lld %lld %lld %lld %lld\n",p,
      (long long)b.count,(long long)b.hits,(long long)b.dn,(long long)b.dd,
      (long long)U,(long long)b.a.h,(long long)b.a.l,(long long)b.b.h,(long long)b.b.l);
}
static void grid(int p) {
    N=1LL<<p;
    Best best={.dd=1};
    if (p<=5) {
        U=N*N*N/2;
        Pair v[3000];int n=0;
        for (I x=U;x<2*U;x=next(x)) {
            v[n++]=(Pair){x,0};
            for (I a=U/N/N;a<=U/N;a=next(a))
                for (int s=-1;s<=1;s+=2) if (rn(x+s*a)==x) {
                    assert(n<3000);
                    v[n++]=(Pair){x,s*a};
                }
        }
        for (int i=0;i<n;i++) for (int j=0;j<n;j++) inspect(v[i],v[j],&best);
    } else {
        U=N*N;
        for (int i=1;i<=4;i++) for (int k=1;k<=5-i;k++) {
            I x=U+2*i*N,y=U+2*k*N;
            for (I a=-N;a<=N;a++) if (2*llabs(a)>N && rn(x+a)==x)
            for (I b=-N;b<=N;b++) if (2*llabs(b)>N && rn(y+b)==y)
                inspect((Pair){x,a},(Pair){y,b},&best);
        }
    }
    report(p,best);
}
int main(void) {
    _Static_assert(FLT_RADIX==2 && DBL_MANT_DIG==53,"need binary64");
    assert(fegetround()==FE_TONEAREST);
    for(int p=3;p<=8;p++) grid(p);
    double x,a,y,b;
    while(scanf("%la,%la,%la,%la",&x,&a,&y,&b)==4) {
        double h=x*y,e=fma(x,y,-h);
        double q=x*b,j=fma(a,y,q);
        double w=e+j,z=h+w,f=w-(z-h);
        printf("pair %a %a %a %a %a %a\n",x,a,y,b,z,f);
    }
}
