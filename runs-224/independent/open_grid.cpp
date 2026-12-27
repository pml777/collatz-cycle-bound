// U4 independent implementation of (3). GNU C++17, GMP, LP64.
// Inputs on stdin: c, type, N, E. Type 6 denotes a further type-1 row
// with group width chosen for the later BLOCKS transcript.
#include <gmpxx.h>
#include <algorithm>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <vector>
#include <utility>
#include <stdexcept>
using namespace std;
using U = uint64_t;
using Wide = __uint128_t;
using Words = vector<U>;
static_assert(sizeof(U)==sizeof(mp_limb_t) && GMP_NUMB_BITS==64);

static mpz_class lo(const mpz_class &x,int n) {
    mpz_class r;
    mpz_fdiv_r_2exp(r.get_mpz_t(),x.get_mpz_t(),n);
    return r;
}
// Hensel inversion. c * 3^(-p) mod 2^A.
static Words invpow(int c,int p,int A) {
    mpz_class f, y=1;
    mpz_ui_pow_ui(f.get_mpz_t(),3,p);
    for(int u=1; u<A; u*=2) {
        const int stop=min(A,u*2);
        y=lo(y*(2-lo(f,stop)*y),stop);
    }
    assert(lo(f*y,A)==1);
    y=lo(c*y,A);
    Words out((A+63)/64,0);
    size_t count;
    mpz_export(out.data(),&count,-1,8,0,0,y.get_mpz_t());
    return out;
}
// floor(2^64 {z / 2^l}). l<=0 is exactly zero.
static inline U take(const Words &z,int l) {
    if(l<=0) return 0;
    int pos=(l-1)>>6;
    int shift=63-((l-1)&63);
    U top=z[pos]<<shift;
    return (pos && shift) ? top|(z[pos-1]>>(64-shift)) : top;
}
static U recip(U d) {
    assert(d&1);
    U x=1;
    for(int j=0;j<6;++j) x*=2-x*d;
    assert(x*d==1);
    return x;
}
// Exact low limbs of z / d, d odd, working from the low end.
// Before processing the limb i the low part of d * quotient equals
// the low part of z, and carry is the contribution above that cut.
static void divide(Words &z, int bits, U d) {
    U id=recip(d),carry=0;
    for(int i=0;i<((bits+63)>>6);++i){
        U old=z[i],q=(old-carry)*id;
        Wide prod=Wide(q)*d+carry;
        assert(U(prod)==old);
        z[i]=q;
        carry=U(prod>>64);
    }
}
static inline U scaled(const Words &z,int l,U multiplier){
    // Top 128 bits times multiplier < 2^64 gives top 64 with
    // less than 2 ulps error modulo 2^64, from below.
    return take(z,l)*multiplier + U((Wide(take(z,l-64))*multiplier)>>64);
}
struct Stats { long blocks=0,splits=0,divs=0; long long windows=0; int maxA=0; };
struct Test {
    int c,b,A,w;
    Stats &st;
    U bound;
    Test(int c_,int b_,int A_,int w_,Stats &s):c(c_),b(b_),A(A_),w(min(w_,60)),st(s) {
        assert(w>0 && w<A);
        bound=U(1)<<(64-w);
        ++st.blocks;
        st.maxA=max(st.maxA,A);
    }
    inline bool near(U x,U err) const {
        return x+err<=bound+2*err;
    }
    // Types 1,2. Compress 40 inverse powers into a single residue.
    // Residue for i at the lower end of each batch needs A-2i bits.
    bool constant(bool single) {
        U pow3[41]={1};
        for(int i=1;i<=40;i++) pow3[i]=pow3[i-1]*3;
        if(single){
            auto z=invpow(c,b+1,A);
            for(int t=1;t<=A;++t) if(near(take(z,A)-take(z,A-t),1)) return true;
            return false;
        }
        Words z=invpow(c,b+40,A), sum(A+2,0);
        for(int i=0;2*i<A;++i){
            if(i && i%40==0) {
                divide(z,A-2*i,pow3[40]);
                ++st.divs;
            }
            U g=pow3[39-(i%40)];
            int last=i ? (A-1)/i : A+1;
            st.windows+=last-1;
            int bits=A-2*i;
            for(int a=2;a<=last;++a,bits-=i){
                sum[a]+=scaled(z,bits,g)-scaled(z,bits-a+1,g);
                if(near(sum[a],2*U(i+1))) return true;
            }
        }
        return false;
    }
    // Type 4. In row i store each needed shift separately.
    // The second constant string starts immediately after a^n.
    bool two(){
        Words z=invpow(c,b+1,A);
        vector<Words> rows;
        for(int i=0;2*i<A;++i){
            int L=A-2*i;
            if(i) divide(z,L,3);
            rows.emplace_back(L+1);
            for(int r=0;r<=L;++r) rows.back()[r]=take(z,L-r);
        }
        Words first(A+2),second(A+2);
        for(int n=0;2*n<A;++n) {
            int stop=n?(A-1)/n:A+1;
            auto &m=rows[n];
            for(int a=2;a<=stop;++a) {
                int r=n*(a-2);
                first[a]+=m[r]-m[min(A-2*n,r+a-1)];
                if(near(first[a],n+1)) return true;
                int s=(n+1)*a;
                if(s>=A) continue;
                // q is the number of completed copies of exponent e.
                // Each new copy extends the same sum stored at e.
                for(int q=0;2*q+s<A;++q) {
                    int i=n+1+q,L=A-2*i;
                    int last=q?(A-1-s)/q:A-s+1;
                    const auto *v=rows[i].data();
                    const int both=(A-s)/(q+1);
                    int off=s-2*(n+1);
                    if(!q){
                        U base=first[a]+v[off];
                        for(int e=2;e<=last;++e){
                            second[e]=base-v[off+e-1];
                            if(near(second[e],i+1)) return true;
                        }
                    } else {
                        int e=2;
                        for(;e<=both;++e,off+=q) {
                            second[e]+=v[off]-v[off+e-1];
                            if(near(second[e],i+1)) return true;
                        }
                        for(;e<=last;++e,off+=q) {
                            second[e]+=v[off];
                            if(near(second[e],i+1)) return true;
                        }
                        assert(off-q<L);
                    }
                }
            }
        }
        return false;
    }
    // Types 3,5. Bucket by the low part of the high w bits. An exact
    // bin hit is needed in addition to the bucket test. Zero shift-term
    // at A includes the arbitrarily long final fall.
    struct Filter {
        int bits;
        static constexpr int SZ=1<<16;
        vector<int> head,prev;
        Words val;
        U mask;
        Filter(int w):bits(64-w),head(SZ,-1),mask((U(1)<<w)-1){}
        void prepare(const Words &v,int from,int end) {
            fill(head.begin(),head.end(),-1);
            val.clear();prev.clear();
            for(int i=from;i<=end;++i){
                U x=v[i]>>bits;
                for(int j=-1;j<=2;++j){
                    U k=(x+j)&mask;
                    auto &p=head[k&(SZ-1)];
                    prev.push_back(p); p=(int)val.size(); val.push_back(k);
                }
            }
        }
        inline bool hit(U t) const {
            U key=t>>bits;
            for(int i=head[key&(SZ-1)];i!=-1;i=prev[i]) if(val[i]==key) return true;
            return false;
        }
    };
    bool multiple(bool third) {
        Words z=invpow(c,b+1,A),first(A+2);
        for(int a=2;a<=A+1;++a) {
            first[a]=take(z,A)-take(z,A-a+1);
            if(near(first[a],1)) return true;
        }
        vector<Words> saved;
        Filter F(w);
        Words row(A+1);
        for(int h=0;h+3<=A;++h){
            divide(z,A,3);
            for(int i=0;i<=A;++i) row[i]=take(z,A-i);
            F.prepare(row,h+3,A);
            for(int a=2;a+h<A;++a)
                if(F.hit(first[a]+row[a+h])) return true;
            if(third) saved.push_back(row);
        }
        if(!third) return false;
        for(int p=0;p+5<=A;++p){
            const auto &last=saved[p+1];
            F.prepare(last,p+5,A);
            for(int h=0;h<=p;++h) {
                const auto &mid=saved[h];
                for(int a=2;a+p+2<A;++a){
                    U base=first[a]+mid[a+h];
                    for(int e=2;e+a+p<A;++e){
                        if(F.hit(base-mid[a+h+e-1]+last[a+p+e])) return true;
                    }
                }
            }
        }
        return false;
    }
};
static void prove(int c,int kind,int N,int E,Stats &st) {
    int start;
    if(kind==3 || kind==5){
        int u=E/(kind==3?5:7), m=N+(117*u+199)/200;
        prove(c,kind==3?2:3,m,N+E-u-m,st);
        start=u+1;
    } else start=(E*200)/317+1;
    int bits=32-__builtin_clz(unsigned(N));
    int need=kind==6?66:kind==5?4*bits+5:(kind==3||kind==4)?2*bits+11:bits+13;
    int width=1+max(0,(E+2-need)*200/317);
    for(int a=start;a<=N;a+=width) {
        vector<pair<int,int>>todo{{a,min(N,a+width-1)}};
        while(!todo.empty()){
            auto [b,end]=todo.back(); todo.pop_back();
            int J=end-b,A=N+E-end+3,P=N-b+(117*J+199)/200+1;
            Test test(c,b,A,A-P,st);
            bool fail=kind==4 ? test.two() : (kind==3||kind==5)? test.multiple(kind==5):test.constant(kind==2);
            if(fail){
                cerr<<"refine "<<kind<<" N "<<N<<" E "<<E<<" ["<<b<<","<<end<<"]"<<endl;
                if(!J) throw runtime_error("unresolved singleton b="+to_string(b));
                ++st.splits;
                todo.emplace_back(b,b+J/2);
                todo.emplace_back(b+J/2+1,end);
            }
        }
    }
}
int main(){
    int c,t,n,e;
    while(cin>>c>>t>>n>>e){
        Stats s;
        cerr<<"begin "<<c<<" "<<t<<" "<<n<<" "<<e<<endl;
        prove(c,t,n,e,s);
        cout<<c<<" "<<t<<" "<<n<<" "<<n+e<<" "<<s.blocks<<" "<<s.splits<<" "<<s.maxA<<" "<<s.divs<<" "<<s.windows<<endl;
    }
    return cin.eof()?0:1;
}
