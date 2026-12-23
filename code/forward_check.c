/* Independent implementation of the forward test.
   Standard input is unused. Coordinates, residues, anchors, jumps and every
   output value here are computed without loading the other native run.
   Compile with -O3 -std=c17 -fopenmp -lgmp. */
#include <stdio.h>
#include <stdint.h>
#include <stdlib.h>
#include <inttypes.h>
#include <limits.h>
#include <string.h>
#include <gmp.h>
#include <omp.h>

typedef __uint128_t nat;
typedef uint64_t word;
#define Q UINT64_C(2605281674813)
#define H UINT64_C(1643749725074)
#define N UINT64_C(3798934114911)
#define A UINT64_C(2396860564955)
#define WIDTH (UINT64_C(1)<<41)
#define D ((nat)1<<71)
#define YMAX ((nat)1<<119)
enum { PIECES=8192, S=1<<28, U=32768, LEVELS=7, STOP=65536, BITS=12 };
static const unsigned int trit[LEVELS]={1,3,9,27,81,243,729};

_Static_assert(CHAR_BIT==8 && sizeof(unsigned long)==8 && sizeof(nat)==16, "ABI");
_Static_assert((word)PIECES*S==WIDTH && WIDTH<Q, "arc size");
_Static_assert((nat)Q*A==(nat)H*N+1, "projection");
_Static_assert((nat)3*D*U*729 < ((nat)1<<98), "launch width");
_Static_assert(((YMAX>>BITS)+1)*531441 < ((nat)1<<127), "last jump");

static _Noreturn void fail(const char *msg, word i) {
    fprintf(stderr, "ERROR %s at %" PRIu64 "\n",msg,i);
    fflush(stderr);
    _Exit(2);
}

static unsigned getnum(const char *s, unsigned maxval) {
    if (!*s || *s=='-' || strspn(s,"0123456789")!=strlen(s)) fail("bad argument",0);
    const unsigned long v=strtoul(s,NULL,10);
    if (v>maxval) fail("range",v);
    return (unsigned)v;
}

static nat narrow(const mpz_t x) {
    if (mpz_sgn(x)<0 || mpz_sizeinbase(x,2)>128) fail("width",0);
    nat result=0;
    mpz_export(&result,NULL,1,sizeof result,0,0,x);
    return result;
}

static char *decimal(nat x, char s[41]) {
    char *p=s+40;
    *p=0;
    do { *--p=(char)('0'+x%10); } while ((x/=10));
    return p;
}

/* The four rounded Newton coefficients are computed from the 42-bit
   truncated product. In particular bits are visited low to high. */
static void printed_cut(mpz_t out, word index) {
    if (index>=Q) fail("printed index",index);
    const unsigned t=index%8192;
    const word d=index-t;
    mpz_t seed,unit,bump,acc,square,choose,term;
    mpz_inits(seed,unit,bump,acc,square,choose,term,NULL);
    if (mpz_set_str(seed,"1766847064779129385258593127786162938468751752412763220316174582181123168",10))
        fail("bad seed",index);
    mpz_setbit(unit,240);
    mpz_sub(bump,seed,unit);
    mpz_set(acc,unit);
    mpz_set(square,seed);
    for (unsigned r=0;r!=42;r++) {
        if ((d>>r)&1) {
            mpz_mul(acc,acc,square);
            mpz_fdiv_q_2exp(acc,acc,240);
        }
        mpz_mul(square,square,square);
        mpz_fdiv_q_2exp(square,square,240);
    }
    mpz_set_ui(out,0);
    for (unsigned r=0;r!=4;r++) {
        mpz_bin_uiui(choose,t,r);
        mpz_fdiv_q_2exp(term,acc,115);
        mpz_addmul(out,choose,term);
        mpz_mul(acc,acc,bump);
        mpz_fdiv_q_2exp(acc,acc,240);
    }
    mpz_clears(seed,unit,bump,acc,square,choose,term,NULL);
}

static nat starts[PIECES+1];
static word phase(word i) { return ((nat)i*A+N-1)%N; }

static void anchors(void) {
    mpz_t sum,ten,scale;
    mpz_inits(sum,ten,scale,NULL);
    mpz_ui_pow_ui(ten,10,27);
    for (unsigned piece=0;piece<=PIECES;piece++) {
        word i=(word)piece*S;
        nat turn=((nat)i*A+N-1)/N;
        nat j=turn*Q-(nat)i*H;
        if (j>=Q || (i && j==0)) fail("projection",i);
        printed_cut(sum,(word)j);
        mpz_sub_ui(scale,ten,194*i);
        mpz_mul(sum,sum,scale);
        /* U/(4W)=2^-39. */
        mpz_fdiv_q(sum,sum,ten);
        mpz_fdiv_q_2exp(sum,sum,39);
        starts[piece]=narrow(sum);
        if (!starts[piece] || starts[piece]>=3*D*U) fail("anchor band",i);
    }
    if (starts[0]!=D*U) fail("first",0);
    if (starts[PIECES]!=(nat)161985419971789598ULL*1000000000+399608302)
        fail("last",WIDTH);
    mpz_clears(sum,ten,scale,NULL);
}

/* Invert 3 modulo 2U. For an odd quotient the residual t obeys
   3^ell c = U+t mod 2U. At positive levels the quotient is divisible
   by three precisely when t is. Level zero keeps every odd quotient. */
static unsigned char picks[2*U];
static void inverse_masks(void) {
    for (unsigned l=0;l<LEVELS;l++) {
        for (unsigned t=0;3*(t+5*trit[l])<U;t++) {
            if (l && t%3==0) continue;
            unsigned v=U+t;
            for (unsigned j=0;j<l;j++) v=(v+(3-v%3)%3*(2*U))/3;
            if (v>=2*U || ((picks[v]>>l)&1)) fail("duplicate slot",v);
            picks[v]|=(unsigned char)(1u<<l);
        }
    }
}

/* y=x+1. A bit 0 means y becomes 3(y/2), a bit 1 means ceil(y/2).
   lift[h](z) = mult * floor(z/2^h) + offset, keyed by z mod 2^h.
   Build the table by PREPENDING one operation to the shorter table. */
typedef struct { uint32_t mult,offset; } Linear;
static Linear lift[1<<BITS];
static void make_lifts(void) {
    Linear next[1<<BITS];
    lift[0]=(Linear){1,0};
    for (unsigned h=0;h<BITS;h++) {
        const unsigned block=1u<<h;
        for (unsigned r=0;r<2*block;r++) {
            unsigned a=(r&1)?1:3;
            unsigned y=a*(r>>1)+(r&1);
            Linear child=lift[y%block];
            next[r]=(Linear){a*child.mult,child.offset+(y/block)*child.mult};
        }
        memcpy(lift,next,2*block*sizeof(Linear));
    }
    for (unsigned r=0;r<(1<<BITS);r++)
        if (!lift[r].mult || lift[r].mult>531441 || lift[r].offset>531441)
            fail("jump table width",r);
}

/* Restart from the initial y if the next 12-step point would exceed
   the time budget, or the input to the next jump could be too large. */
static __attribute__((noinline)) unsigned precise(nat start, word i) {
    mpz_t y,bound;
    mpz_inits(y,bound,NULL);
    mpz_setbit(bound,71);
    mpz_import(y,1,1,sizeof start,0,0,&start);
    for (unsigned step=1;step<=STOP;step++) {
        if (mpz_even_p(y))
            mpz_mul_ui(y,y,3);
        else
            mpz_add_ui(y,y,1);
        mpz_fdiv_q_2exp(y,y,1);
        if (mpz_cmp(y,bound)<=0) {
            mpz_clears(y,bound,NULL);
            return step;
        }
    }
    fail("no drop",i);
}

typedef struct {
    word hits[LEVELS],ticks,slow,sum_inputs;
    unsigned latest;
} Observed;

static inline unsigned until(nat first,word i,Observed *out) {
    nat y=first;
    for (unsigned j=BITS;j<=STOP;j+=BITS) {
        Linear l=lift[(unsigned)y % (1<<BITS)];
        y=l.offset+l.mult*(y>>BITS);
        if (y<=D) return j;
        if (y>YMAX) break;
    }
    out->slow++;
    return precise(first,i);
}

static inline void emit(unsigned m,nat c,word i,Observed *out) {
    while (m) {
        unsigned l=(unsigned)__builtin_ctz(m);
        m^=1u<<l;
        nat x=trit[l]*c/U;
        if (x>=D) {
            unsigned steps=until(x+1,i,out);
            out->ticks+=steps;
            out->sum_inputs+=(word)x;
            out->hits[l]++;
            out->latest=out->latest>steps ? out->latest : steps;
        }
    }
}

/* The circulating remainder is (i*A+N-1) mod N. Hence the coefficient
   is 3 exactly when ceil((i+1)*A/N) exceeds ceil(i*A/N). */
static void check_piece(unsigned piece) {
    const word base=(word)piece*S;
    const word top=base+S;
    word r=phase(base);
    nat c=starts[piece];
    Observed out={0};
    for (word i=base;i<top;i++) {
        if (c>=3*D*U) fail("band",i);
        unsigned flags=picks[(unsigned)c % (2*U)];
        nat prior=c;
        r+=A;
        word carry=(r>=N);
        r-=N*carry;
        c=((1+2*carry)*(c+5)+1)/2;
        if (flags) emit(flags,prior,i,&out);
    }
    if (r!=phase(top)) fail("angle",top);
    if (c>starts[piece+1]) fail("seam",top);
    char lo[41],actual[41],hi[41];
    #pragma omp critical(record)
    {
        printf("piece %u %s %s %s %" PRIu64 " %u %" PRIu64 " %016" PRIx64,
            piece,decimal(starts[piece],lo),decimal(c,actual),
            decimal(starts[piece+1],hi),out.ticks,out.latest,out.slow,out.sum_inputs);
        for (unsigned l=0;l<LEVELS;l++) printf(" %" PRIu64,out.hits[l]);
        putchar('\n');
        if (fflush(stdout)!=0 || ferror(stdout)) fail("output",piece);
    }
}

/* Sanity check the tables against the literal definitions, independently
   of the residue inversion and the jump construction. */
static void table_check(void) {
    for (unsigned s=0;s<2*U;s++) {
        unsigned w=s, m=0, p=1;
        for (unsigned l=0;l<LEVELS;l++) {
            if (trit[l]!=p) fail("power",l);
            unsigned x=w/U;
            if (x%2==1 && (l==0 || x%3!=0) && 3*(w%U+5*p)<U) m+=1u<<l;
            w*=3;
            p*=3;
        }
        if (picks[s]!=m) fail("mask",s);
    }
    for (unsigned r=0;r<(1<<BITS);r++) {
        nat x=(((nat)1<<BITS)+r)-1;
        unsigned p=1;
        for (unsigned j=0;j<BITS;j++) {
            if (x%2) {
                p*=3;
                x=3*x+1;
            }
            x/=2;
        }
        if (lift[r].mult!=p || lift[r].offset+p!=x+1) fail("lift",r);
    }
    /* One actual checkpoint and one fallback from x=D must see a drop.
       From y=2D+1 it takes two steps. The first step lands at D+1. */
    Observed obs={0};
    if (until(D+1,0,&obs)!=BITS || obs.slow || precise(D+1,0)!=1)
        fail("fast or exact",0);
    if (precise(2*D+1,1)!=2 || precise(2*D-1,2)!=1) fail("inclusive test",1);
}

int main(int argc, char **argv) {
    if (argc!=4) fail("first past workers",0);
    const unsigned lo=getnum(argv[1],PIECES), hi=getnum(argv[2],PIECES);
    const unsigned workers=getnum(argv[3],6);
    if (lo>=hi || !workers) fail("bounds",lo);
    anchors();
    inverse_masks();
    make_lifts();
    table_check();
    double start=omp_get_wtime();
    printf("open check D=71 span=%u pieces=%u start=%u stop=%u workers=%u masks=%u jumps=%u\n",
        S,PIECES,lo,hi,workers,2*U,1<<BITS);
    fflush(stdout);
    #pragma omp parallel for schedule(dynamic,1) num_threads(workers)
    for (unsigned j=lo;j<hi;j++) check_piece(j);
    printf("close check start=%u stop=%u wall=%.6f\n",lo,hi,omp_get_wtime()-start);
    if (fflush(stdout)!=0 || ferror(stdout)) fail("trailer",hi);
    return 0;
}
