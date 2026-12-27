// U4. Q301, XF3 section 11. Reuse my own low-limb arithmetic for (3).
// GNU C++17, GMP, LP64. Feed the three integer fields from the new CHECK lines.
#define main previous_grid_driver
#include "open_grid.cpp"
#undef main
#include <array>
#include <chrono>

namespace split_check {
using Clock=chrono::steady_clock;
const auto began=Clock::now();
static long seconds(){return chrono::duration_cast<chrono::seconds>(Clock::now()-began).count();}
const array<U,41> power=[](){
    array<U,41> v{1};
    for(int i=1;i<=40;i++)v[i]=v[i-1]*3;
    return v;
}();

// Exact low 128 bits of floor(p floor(2^192 z / 2^h)/2^64).
// Omitting the high limbs of the two wide products is intentional.
inline Wide topfrac(const Words &z,int h,U p){
    Wide v=(Wide(take(z,h))<<64)|take(z,h-64);
    return p*v + ((Wide(take(z,h-128))*p)>>64);
}
struct Record {
    U right=0,left=0,wraps=0,ignored=0;
    int blocks=0,maxm=0;
};

// Small-case oracle. Evaluate the geometric quotient as an integer, divide
// by an odd power with GMP's extended gcd and compare on the 128-bit circle.
static void oracle(int c,int b,int m,int a,int n,bool left,Wide got){
    int h=m+(left?a*n:0);
    mpz_class p,den,inv,mod=mpz_class(1)<<h;
    mpz_ui_pow_ui(p.get_mpz_t(),3,n);
    mpz_ui_pow_ui(den.get_mpz_t(),3,left?b:b+n);
    int ok=mpz_invert(inv.get_mpz_t(),den.get_mpz_t(),mod.get_mpz_t());
    assert(ok);
    mpz_class num=(mpz_class(1)<<(a*n))-p;
    mpz_class div=(mpz_class(1)<<a)-3;
    assert(num%div==0);
    mpz_class z=c*inv*(1-(mpz_class(1)<<(a-1)))*(num/div);
    z=lo(z,h)<<128;
    z>>=h;
    mpz_class cmp=(mpz_class(U(got>>64))<<64)+U(got);
    mpz_class diff=lo(cmp-z,128);
    assert(diff<=2*n || (mpz_class(1)<<128)-diff<=2*n);
}

// Separate chains by a mixed subset of the key bits. Retain all w bits
// in each chain record. The bottom three bits encode the exponent set.
struct Index {
    vector<int> first,link;
    vector<U> entry;
    int shift;
    explicit Index(size_t size){
        size_t buckets=2;
        shift=63;
        while(buckets<size){buckets*=2;--shift;}
        first.assign(buckets,-1); link.reserve(size);entry.reserve(size);
    }
    inline unsigned index(U key) const {return unsigned((key*0x9e3779b97f4a7c15ULL)>>shift);}
    inline void put(U key,int e){
        int &node=first[index(key)];
        U mark=e==2?1:e==3?2:4;
        for(int i=node;i!=-1;i=link[i]){
            if(entry[i]>>3==key){entry[i]|=mark;return;}
        }
        link.push_back(node);
        node=int(entry.size());
        entry.push_back(key*8+mark);
    }
    inline int get(U key) const {
        for(int i=first[index(key)];i!=-1;i=link[i])
            if(entry[i]>>3==key)return int(entry[i]&7);
        return 0;
    }
    // Query BOTH endpoint bins using wraparound addition in Z/(2^64).
    inline bool clash(U l,int a,int cut,Record &st) const {
        U lower=U(0)-l-2,upper=lower+(U(1)<<cut);
        st.wraps+=upper<lower;
        int seen=get(lower>>cut)|get(upper>>cut);
        if(!seen)return false;
        int joined=a==2?1:a==3?2:0;
        if(seen!=joined)return true;
        ++st.ignored;
        return false;
    }
};
static void endpoints(){
    for(int w=1;w<=60;w++){
        int cut=64-w;
        Record s;
        Index x(4);
        x.put((U(1)<<w)-1,2);
        assert(x.clash(0,3,cut,s));
        assert(!x.clash(0,2,cut,s));
        x.put(0,3);
        assert(x.clash(0,2,cut,s));
        assert(s.wraps==3);
        Index y(2);
        y.put(0,4);
        assert(y.clash((U(1)<<cut)-2,4,cut,s));
        assert(y.clash(U(-2),4,cut,s));
        y.put(0,3);y.put(0,2);
        assert(y.get(0)==7);
        if(w>=2)assert(!y.clash(U(-2)-(U(1)<<cut),2,cut,s));
    }
}

// If genuine, run the oracle on every generated prefix.
template<bool two,bool genuine>
bool certify(int c,int b,int m,int P,Record &st){
    int w=min(m-P,60),cut=64-w;
    assert(0<w && P>=1 && m<=2000000);
    const U tau=U(1)<<cut;
    st.maxm=max(m,st.maxm);++st.blocks;
    // Number of noninitial right entries = size of left list.
    U pairs=0;
    for(int a=2;a<m;a++)pairs+=(m-1)/a;
    Index I(two?pairs+m:0);
    vector<Wide> partial(m+2,0);
    Words z=invpow(c,b+40,m);
    U r0=st.right,l0=st.left;
    for(int d=0;d<=(m-1)/2;d++){
        if(d && d%40==0)divide(z,m-2*d,power[40]);
        int last=d?(m-1)/d:m+1;
        U p=power[39-d%40];
        for(int e=2;e<=last;e++){
            int h=m-d*e;
            Wide &v=partial[e];
            v+=topfrac(z,h,p)-topfrac(z,h-e+1,p);
            if constexpr(genuine)oracle(c,b,m,e,d+1,false,v);
            U r=U(v>>64);
            ++st.right;
            if(r+2<=tau)return false;
            if constexpr(two)I.put(r>>cut,e);
        }
    }
    assert(st.right-r0==pairs+U(m));
    if constexpr(two){
        z=invpow(c,b,2*m);
        fill(partial.begin(),partial.end(),0);
        for(int j=1;j<=(m-1)/2;j++){
            if(j>1 && j%40==1){
                mpn_mul_1(z.data(),z.data(),z.size(),power[40]);
            }
            U p=power[(j-1)%40];
            int last=(m-1)/j;
            for(int a=2;a<=last;a++){
                int h=m+j*a;
                Wide &u=partial[a];
                u+=topfrac(z,h,p)-topfrac(z,h-a+1,p);
                if constexpr(genuine)oracle(c,b,m,a,j,true,u);
                ++st.left;
                if(I.clash(U(u>>64),a,cut,st))return false;
            }
        }
        assert(st.left-l0==pairs);
    }
    return true;
}
template<bool two,bool check>
bool row(int c,int N,int E,Record &st){
    int w=1+max(0,(E-64)*200/317);
    for(int b=1+200*E/317;b<=N;b+=w){
        int J=min(N-b,w-1);
        int P=N-b+1+(117*J+199)/200,m=N+E-b-J+3;
        bool pass=certify<two,check>(c,b,m,P,st);
        if constexpr(check){
            // Contrast the split with my previous nested enumeration (3).
            Stats old;
            Test test(c,b,m,m-P,old);
            bool original=test.two();
            assert(pass==!original);
        }
        if(!pass){
            cerr<<"possible match c="<<c<<" N="<<N<<" E="<<E<<" b="<<b<<" m="<<m<<endl;
            return false;
        }
    }
    return true;
}

void controls(){
    endpoints();
    U compared=0;
    for(int c:{1,5,-1}){
        Record s;
        for(auto p:{pair{8,12},pair{192,97},pair{512,165},pair{80,4}}){
            bool pass=row<true,true>(c,p.first,p.second,s);
            assert(pass==(p.first!=80));
        }
        compared+=s.right+s.left;
        cout<<"COMPARE "<<c<<" cumulative "<<compared<<" PASS"<<endl;
    }
}
} // namespace split_check
int main(){
    using namespace split_check;
    controls();
    int t,n,e;
    U wraps=0,ignored=0;
    while(cin>>t>>n>>e){
        assert(t==1 || t==4);
        Record s;
        cerr<<seconds()<<"s begin "<<t<<" N="<<n<<" E="<<e<<endl;
        bool ok=t==4?row<true,false>(1,n,e,s):row<false,false>(1,n,e,s);
        if(!ok)return 1;
        cout<<"BOUND "<<t<<" "<<n<<" "<<n+e<<" "<<s.blocks<<" "<<s.maxm<<" "<<s.right<<" "<<s.left<<endl;
        wraps+=s.wraps;ignored+=s.ignored;
        if(t==4)cerr<<seconds()<<"s wrap="<<s.wraps<<" joined="<<s.ignored<<endl;
    }
    cerr<<seconds()<<"s complete, production wrap="<<wraps<<" joined="<<ignored<<endl;
    return cin.eof()?0:2;
}
