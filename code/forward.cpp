// Forward segment of the composite rotating grid.
// A failed guard, lack of reach or any unresolved label fails the test.
// No input or orbit is read from the paper code. C++20 with GMP and OpenMP.
#include <algorithm>
#include <array>
#include <bit>
#include <cerrno>
#include <chrono>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <gmpxx.h>
#include <limits>
#include <omp.h>
#include <string>

using u64 = std::uint64_t;
using wide = __uint128_t;
using Z = mpz_class;
constexpr u64 q=2605281674813UL, h=1643749725074UL;
constexpr u64 L=1UL<<41, span=1UL<<28, npieces=L/span;
constexpr u64 U=1UL<<15, W=1UL<<52, margin=5;
constexpr unsigned K=7, J=12, deadline=65536;
constexpr wide D=wide(1)<<71;
constexpr unsigned powers[K]={1,3,9,27,81,243,729};
static_assert(sizeof(unsigned long)==8 && sizeof(wide)==16);
static_assert(3*2187*margin>=U && L<q && L==span*npieces && J==12);
static_assert(U*2==65536 && K<=8);

[[noreturn]] void stop(const char *msg,u64 i=0,wide x=0) {
  std::fprintf(stderr,"FAIL %s i=%lu value=%lx:%016lx\n",msg,i,u64(x>>64),u64(x));
  std::fflush(stderr); std::exit(1);
}
u64 parse(const char *s) {
  char *end=nullptr;
  errno=0;
  auto n=std::strtoul(s,&end,10);
  if (!s[0] || *end || errno || s[0]=='-') stop("argument");
  return n;
}
Z big(wide x) { return (Z(u64(x>>64))<<64)+u64(x); }
wide small(const Z &x) {
  if (x<0 || x>=(Z(1)<<128)) stop("narrowing");
  Z high=x>>64;
  return (wide(high.get_ui())<<64) | x.get_ui();
}
u64 angle(u64 i) {
  u64 t=static_cast<u64>((wide(i)*h)%q);
  return t?q-t:0;
}
struct Endpoints {
  const Z P=Z(1)<<240, f=Z(1)<<125;
  const Z R=Z("1000000000000000000000000000");
  std::array<Z,44> p;
  Endpoints() {
    p[0]=Z("1766847064779129385258593127786162938468751752412763220316174582181123168");
    for (unsigned j=1; j<p.size(); ++j) p[j]=(p[j-1]*p[j-1])>>240;
  }
  // Old entry exactly as specified in the paper. Only endpoints use it.
  Z old(u64 j) const {
    if(j>=q) stop("old index",j);
    const u64 r=j%8192;
    Z m=P;
    unsigned n=0;
    for(u64 d=j-r; d; d>>=1,++n) if (d&1) m=(m*p[n])>>240;
    Z c=0;
    u64 choose=1;
    for(unsigned a=0; a<4; ++a) {
      c+=((f*m)>>240)*choose;
      m=(m*(p[0]-P))>>240;
      choose=a<r ? choose*(r-a)/(a+1) : 0;
    }
    return c;
  }
  // Internal anchors are freely chosen. Every join is checked below.
  wide seed(u64 i) const {
    Z c=old(angle(i))*U*(R-194UL*i)/(4UL*W*R);
    if(c<=0 || c>=3*big(D)*U) stop("anchor band",i);
    return small(c);
  }
  void verify() const {
    const u64 j=angle(L);
    if(seed(0)!=D*U || j==0 || old(0)!=f) stop("initial or terminal angle");
    Z gap=U*old(j-1)-4*Z(W)*big(seed(L))-Z(W)*U;
    if (gap<0) stop("terminal reach",L);
    std::printf("ARC q=%lu h=%lu L=%lu U=%lu m=%lu K=%u span=%lu jL=%lu gap=%s\n",
                q,h,L,U,margin,K,span,j,gap.get_str().c_str());
  }
};

struct Jump { std::uint32_t a,b; };
alignas(64) Jump jump[1<<J];
alignas(64) unsigned char slots[2*U];
void prepare() {
  for(unsigned s=0; s<(1u<<J); ++s) {
    u64 a=1,x=s;
    for(unsigned i=0;i<J;++i) {
      if(x&1) { a*=3; x=3*x+1; }
      x>>=1;
    }
    if(a>531441 || x>531441) stop("jump width",s);
    jump[s]={std::uint32_t(a),std::uint32_t(x)};
  }
  for(unsigned s=0;s<2*U;++s) {
    unsigned mask=0;
    for(unsigned l=0;l<K;++l) {
      u64 v=s*powers[l], x=v/U, f=v%U;
      // Level zero includes the extra odd multiples of 3.
      if ((x&1) && (!l || x%3!=0) && 3*(f+powers[l]*margin)<U) mask|=1u<<l;
    }
    slots[s]=static_cast<unsigned char>(mask);
  }
}
struct Stats {
  u64 count[K]{}, mass=0, large=0, checksum=0;
  unsigned latest=0;
};
[[gnu::noinline]] unsigned retry(wide x,u64 i,Stats &s) {
  ++s.large;
  Z u=big(x), bound=big(D);
  for(unsigned j=1; j<=deadline; ++j) {
    if(mpz_odd_p(u.get_mpz_t())) u=3*u+1;
    u >>= 1;
    if(u<bound) return j;
  }
  stop("descent",i,x);
}
[[gnu::always_inline]] inline unsigned witness(wide x,u64 i,Stats &s) {
  wide y=x;
  unsigned t=0;
  // y < 2^119 on entry. (y >> 12)*3^12+3^12 < 2^127.
  do {
    const Jump z=jump[unsigned(y)&((1u<<J)-1)];
    y=(y>>J)*z.a+z.b;
    t+=J;
    if (y<D) return t;
    if (y>=(wide(1)<<119) || t+J>deadline) return retry(x,i,s);
  } while(true);
}
void show(wide x) { std::printf("%lx:%016lx",u64(x>>64),u64(x)); }
void part(const Endpoints &ep, u64 b, u64 length, bool detail) {
  const u64 base=b*span, end=base+length;
  const wide start=ep.seed(base), next=ep.seed(end);
  wide c=start;
  u64 j=angle(base);
  Stats s{};
  for(u64 i=base; i<end; ++i) {
    // Negative levels cannot contain a cycle state.
    if(c>=3*D*U || !c) stop("interior band",i,c);
    unsigned bits=slots[std::uint16_t(c)];
    if(detail) {
      std::printf("D %lu %lu ",i,j); show(c); std::printf(" %u\n",bits);
    }
    while(bits) {
      const auto l=std::countr_zero(bits);
      bits &= bits-1;
      const wide x=(c*powers[l])>>15;
      if(x<D) continue;
      const unsigned t=witness(x,i,s);
      if(detail) {
        std::printf("X %lu %u ",i,unsigned(l)); show(x); std::printf(" %u\n",t);
      }
      ++s.count[l];
      s.mass+=t;
      s.checksum+=u64(x)+u64(t);
      s.latest=std::max(s.latest,t);
    }
    const bool wrap=j<h;
    j=j+(wrap?q:0)-h;
    const wide z=c+margin;
    c=((z+1)>>1)+(wrap?z:0);  // ceil(g*(c_old+m)/2)
  }
  if(j!=angle(end)) stop("terminal index",end);
  if(length==span && c>next) stop("join",end,c-next);
  #pragma omp critical(write_piece)
  {
    std::printf("%s %lu %lu %lu ",length==span?"S":"P",b,base,end);
    show(start); std::printf(" "); show(c); std::printf(" "); show(next);
    for(unsigned l=0;l<K;++l) std::printf(" %lu",s.count[l]);
    std::printf(" %lu %u %lu %016lx\n",s.mass,s.latest,s.large,s.checksum);
    std::fflush(stdout);
  }
}
int main(int argc,char **argv) {
  if(argc!=5) stop("usage: forward first_piece past_piece length threads");
  const u64 lo=parse(argv[1]), hi=parse(argv[2]), n=parse(argv[3]), threads=parse(argv[4]);
  if(lo>=hi || hi>npieces || !n || n>span || !threads || threads>8) stop("range");
  const bool detail=n<=4096;
  if(detail && threads!=1) stop("one thread for detail");
  const double tic=omp_get_wtime();
  Endpoints ep;
  ep.verify();
  std::printf("begin pieces=[%lu,%lu) length=%lu threads=%lu\n",lo,hi,n,threads);
  prepare(); std::fflush(stdout);
  #pragma omp parallel for num_threads(threads) schedule(dynamic,1)
  for(u64 i=lo; i<hi; ++i) part(ep,i,n,detail);
  std::printf("done pieces=[%lu,%lu) length=%lu wall=%.3f\n",lo,hi,n,omp_get_wtime()-tic);
}
