#include <gmpxx.h>
#include <algorithm>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <vector>
#include <string>
using namespace std;
using U = uint64_t;
static_assert(GMP_NUMB_BITS==64);
static long blocks=0;

static unsigned bits(int x){return 32-__builtin_clz(x);}
// High fixed-point fraction of (z mod 2^end)/2^end. Error less than 2^-64.
inline U top(const mpz_class& z, int end){
    if(end<=0) return 0;
    int i=(end-1)>>6;
    unsigned s=(-unsigned(end))&63;
    mpz_srcptr p=z.get_mpz_t();
    int n=p->_mp_size;
    U v=(i<n?p->_mp_d[i]:0);
    if(!s) return v;
    return (v<<s) | ((i && i<=n?p->_mp_d[i-1]:0)>>(64-s));
}
void third(mpz_class& x, int prec){
    int a=mpz_fdiv_ui(x.get_mpz_t(),3);
    int d=(prec&1)?a:(3-a)%3;
    if(d) mpz_setbit(x.get_mpz_t(),prec+d-1);
    mpz_divexact_ui(x.get_mpz_t(),x.get_mpz_t(),3);
}
// All arithmetic modulo 2^64. Invalid certificate if any collision remains.
struct Index {
    // upper 53 bits of each fractional part, one flag for a=2 only
    vector<U> cells;
    U mask, tol;
    int shift;
    Index(size_t n,int w):cells(size_t(1)<<bits(2*n),~U(0)),mask(cells.size()-1),
        tol(U(1)<<(64-w)),shift(64-w){assert(n<1u<<29 && w<=53);}
    U &at(U y) {
        U key=y>>shift, p=((key^(key>>19))*0xd1342543de82ef95ULL)&mask;
        while(cells[p]!=~U(0) && (cells[p]>>1)!=key) p=(p+1)&mask;
        return cells[p];
    }
    void add(U x,int a) {
        U &c=at(x);
        c=min(c,((x>>shift)<<1)+U(a==2));
    }
    bool hit(U y,int a){
        U c=at(y);
        return c!=~U(0) && !(a==2 && (c&1));
    }
    bool collision(U y,int a) {
        U t=0-y-tol/4;
        return hit(t,a) || hit(t+tol,a);
    }
};
static long long lefts,rights;
static int maxm;
struct Read {
    int m;
    vector<mpz_class> down,up;
    Read(int m,int b):m(m),down(m+1),up(m+1){
        mpz_class mod=mpz_class(1)<<(2*m);
        mpz_ui_pow_ui(up[0].get_mpz_t(),3,b);
        int ok=mpz_invert(up[0].get_mpz_t(),up[0].get_mpz_t(),mod.get_mpz_t());
        assert(ok);
        
        mpz_fdiv_r_2exp(up[0].get_mpz_t(),up[0].get_mpz_t(),2*m);
        mpz_fdiv_r_2exp(down[0].get_mpz_t(),up[0].get_mpz_t(),m);
        for(int i=1;i<=m;i++){
            down[i]=down[i-1];third(down[i],m);
            up[i]=up[i-1]*3;
            mpz_fdiv_r_2exp(up[i].get_mpz_t(),up[i].get_mpz_t(),2*m);
        }
    }
    // Append a group on the right, with q previous odd steps and s previous shifts.
    template<class Func> bool forward(int q,int s,U base,int last,Func f) {
        for(int a=2;a<=m-s+1;a++) if(a!=last){
            int d=q,j=m-s; U value=base;
            while(j>0){
                auto &z=down[++d];
                value+=top(z,j)-top(z,j-a+1);
                j-=a;
                if(!f(d,m-j,value,a)) return false;
            }
        }
        return true;
    }
    // Prepend a group on the left, with q later odd steps and s later shifts.
    template<class Func> void reverse(int q,int s,U base,int last,Func f){
        for(int a=2;a+s<m;a++) if(a!=last){
            int d=q; U value=base;
            for(int j=m+s+a;j<2*m;j+=a){
                auto &z=up[d++];
                value+=top(z,j)-top(z,j-a+1);
                f(d,j-m,value,a);
            }
        }
    }
};
long long countone(int m){
    long long n=0;
    for(int a=2;a<m;a++) n+=(m-1)/a;
    return n;
}

// Four intervening groups FFFF, FRFF or FFRF. Direct checks on shorter tails included.
bool window(int N,int E,int b,int J,int w){
    int p=N-b+(585*J+999)/1000+1;
    int m=p+w;
    assert(m<=N+E+1-b-J && 4*m<(1<<(64-w)) && m<12000);
    ++blocks;maxm=max(maxm,m);
    Index idx(1+countone(m),w);
    Read z(m,b);
    auto test=[&](U u,int a){++rights;return !idx.collision(u,a);};
    idx.add(0,0);
    z.reverse(0,0,0,0,[&](int,int,U v,int a){idx.add(v,a);++lefts;});
    // Remaining groups are F[FF], RF[F] or FRF. Shorter or truncated
    // tails are checked at the preceding fall. Empty left includes long I.
    for(int f=1;f<m;f++){
        if(!z.forward(f,f,0,0,[&](int q,int s,U y,int a){
            if(!test(y,1))return false;
            return s>=m || z.forward(q,s,y,a,[&](int,int,U u,int){return test(u,1);});
        }))return false;
    }
    return z.forward(0,0,0,0,[&](int q,int s,U y,int a){
        if(!test(y,a))return false;
        if(s>=m)return true;
        for(int f=1;s+f<m;f++){
            if(!z.forward(q+f,s+f,y,0,[&](int,int,U u,int){return test(u,a);}))return false;
        }
        return z.forward(q,s,y,a,[&](int q2,int s2,U u,int a2){
            if(!test(u,a))return false;
            return s2>=m || z.forward(q2,s2,u,a2,[&](int,int,U x,int){return test(x,a);});
        });
    });
}
int main(){
    int N,E,w,first;
    while(cin>>N>>E>>w>>first){
        assert(0<N && N<=6000 && w>=35 && w<=50 && E>=w && E<=6000 && 1<=first && first<=N);
        int span=(E-w)*1000/1585;
        blocks=lefts=rights=maxm=0;
        for(int b=first;b<=N;b+=span+1){
            int J=min(N-b,span);
            if(!window(N,E,b,J,w)){
                cerr<<"collision "<<N<<" "<<E<<" b="<<b<<" J="<<J<<endl;
                return 1;
            }
        }
        cout<< "QUAD "<<N<<" "<<E<<" "<<w<<" "<<first<<" "<<blocks<<" "<<maxm<<" "<<lefts<<" "<<rights<<endl;
    }
}

