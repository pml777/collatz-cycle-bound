// Single constant descent. Build with -O3 -std=c++17 -lgmpxx -lgmp
#include <gmpxx.h>
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <vector>
#include <string>
using namespace std;
using U=uint64_t;
using W=__uint128_t;
static_assert(GMP_NUMB_BITS==64);
void require(bool ok){ if (!ok) { cerr<<"check failed"<<endl; exit(1); } }

// All offsets are multiples of 64. Extra bits on the left are harmless.
static mpz_class slice(const mpz_class& z,int skip,int bits){
    require(skip>=0 && skip%64==0 && bits>=0);
    int size=mpz_size(z.get_mpz_t()), begin=skip/64;
    int count=min(size-begin,(bits+63)/64);
    mpz_class out;
    if(count>0) mpz_import(out.get_mpz_t(),count,-1,8,0,0,
                          mpz_limbs_read(z.get_mpz_t())+begin);
    return out;
}
static inline W word(const mpz_class& z,int h){
    if(h<=0) return 0;
    int i=(h-1)/64,n=mpz_size(z.get_mpz_t());
    auto limbs=mpz_limbs_read(z.get_mpz_t());
    auto digit=[&](int k)->U {return k>=0 && k<n ? limbs[k] : 0;};
    W w=(W(digit(i))<<64)|digit(i-1);
    int s=(-h)&63;
    return s ? (w<<s)|(digit(i-2)>>(64-s)) : w;
}
struct Checker{
    static constexpr int unit=40;
    array<U,unit+1> p{1};
    vector<mpz_class> power;
    vector<U> sums;
    U visits=0,best=~U(0);
    int m=0,ba=0,bu=0;
    bool simple=false, narrow=false;
    Checker(){
        for(int i=1;i<=unit;i++) p[i]=3*p[i-1];
        require(W(3)*p[unit-1]==p[unit] && p[unit-1]<(U(1)<<62));
        power.push_back(p[unit]);
    }
    void term(const mpz_class& z,int off,int a,int d,U f,U& total){
        int h=m-a*d;
        U r=U(((word(z,h-off)-word(z,h-a+1-off))*f)>>64);
        U s=(total+=r);
        U v=s+2*U(m);
        if(narrow){
            U dist=min(s,U(0)-s),err=2*U(d+1);
            v=dist>err ? dist-err : 0;
        }
        if(v<best || !ba) {best=v; ba=a; bu=d+1;}
        ++visits;
    }
    // A block starts with 3^(-b-hi). Its children need the same power
    // and that power multiplied by 3^(hi-mid). On a fixed exponent path
    // omit bits below m-a*hi-192. One omission costs <2^-192 in a term.
    void local(const mpz_class& z,int off,int a,int lo,int hi,int level){
        if(level==0){
            for(int d=lo;d<hi && a*d<m;++d) term(z,off,a,d,p[hi-1-d],sums[a]);
            return;
        }
        int mid=(lo+hi)/2;
        int next=max(0,m-a*mid-192)/64*64;
        mpz_class t=z*power[level-1];
        local(slice(t,next-off,m-a*lo-next),next,a,lo,mid,level-1);
        if(a*mid<m)
            local(slice(z,0,m-a*mid-off),off,a,mid,hi,level-1);
    }
    void full(const mpz_class& z,int lo,int hi,int level){
        if(2*lo>=m) return;
        if(level==0){
            // Exponents above keep have their entire sum in this one leaf.
            int keep=max(1,(m-1)/unit);
            if(!lo && !simple) for(int a=keep+1;a<=m+1;++a){
                U total=0;
                for(int d=0;d<hi && a*d<m;++d) term(z,0,a,d,p[hi-1-d],total);
            }
            for(int d=lo;d<hi;++d){
                int last=d?(m-1)/d:m+1;
                if(!simple) last=min(last,keep);
                U f=p[hi-1-d];
                for(int a=2;a<=last;++a) term(z,0,a,d,f,sums[a]);
            }
            return;
        }
        if(!simple && lo && 2LL*lo*lo>=1LL*m*(hi-lo)){
            for(int a=2;a<=(m-1)/lo;++a){
                int off=max(0,m-a*hi-192)/64*64;
                local(slice(z,off,m-a*lo-off),off,a,lo,hi,level);
            }
            return;
        }
        int mid=(lo+hi)/2;
        mpz_class t=z*power[level-1];
        mpz_fdiv_r_2exp(t.get_mpz_t(),t.get_mpz_t(),m-2*lo);
        full(t,lo,mid,level-1);
        if(2*mid<m) full(slice(z,0,m-2*mid),mid,hi,level-1);
    }
    void check(int n,int e,int b,int last){
        require(0<e && e<n && n<=450000000 && b>=1 && last>=b && last<=n);
        narrow=n>180000000;
        m=n+e-last+3;
        int P=n-b+int((585LL*(last-b)+999)/1000)+1;
        int w=min(m-P+1,60);
        require(2<=w && m<=450000000);
        sums.assign(simple ? m+2 : (m-1)/unit+2,0);
        visits=0; best=~U(0); ba=bu=0;
        int hi=unit,level=0;
        while(2*hi<m){hi*=2;++level;}
        while(int(power.size())<level) power.push_back(power.back()*power.back());
        mpz_class z,mod=mpz_class(1)<<m;
        mpz_ui_pow_ui(z.get_mpz_t(),3,b+hi);
        require(mpz_invert(z.get_mpz_t(),z.get_mpz_t(),mod.get_mpz_t())!=0);
        full(z,0,hi,level);
        require(ba>=2 && bu>=1);
        cout<<n<<" "<<e<<" "<<b<<" "<<last<<" "<<m<<" "<<P<<" "
            <<visits<<" "<<best<<" "<<ba<<" "<<bu<<endl;
        require(best>(U(1)<<(64-w))+(narrow ? 0 : 4*U(m)));
    }
};
int main(int argc,char** argv){
    Checker c;
    c.simple=argc==2 && string(argv[1])=="--full";
    require(argc==1 || c.simple);
    int n,e,b,last,count=0;
    while(cin>>ws && cin.peek()!=EOF){
        require(bool(cin>>n>>e>>b>>last));
        c.check(n,e,b,last);
        ++count;
    }
    require(cin.eof() && count && cout.good());
}

