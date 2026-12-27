// Standalone integer certificate checker for Q298 sections 9 and 11.
// No driver, hash table, saved grid, floating point or subprocess.
// Build with g++ -O3 -std=c++17 Q301_COVER_XF3.cpp -lgmpxx -lgmp
// Default: read a certificate on stdin. --make reads type N E length.
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <string>
#include <vector>
#include <gmpxx.h>
using namespace std;
using U=uint64_t;
using W=__uint128_t;
static_assert(GMP_NUMB_BITS==64);
static void require(bool test){
    if(!test){cerr<<"invalid certificate or input"<<endl; exit(1);}
}

// Each term uses floor(2^128 * frac(z / 2^h)).
static inline W truncation(const mpz_class& z,int h){
    if(h<=0) return 0;
    auto digits=mpz_limbs_read(z.get_mpz_t());
    int len=mpz_size(z.get_mpz_t()), i=(h-1)/64;
    auto limb=[&](int j)->U{return j>=0 && j<len ? digits[j] : 0;};
    W t=(W(limb(i))<<64)|limb(i-1);
    int shift=(-h)&63;
    return shift ? (t<<shift)|(limb(i-2)>>(64-shift)) : t;
}

// Low digits of z / f modulo 2^h. The discarded final carry is above h.
static void divide(mpz_class& z,int h,U f,U inv){
    int n=(h+63)/64, old=mpz_size(z.get_mpz_t());
    auto a=mpz_limbs_modify(z.get_mpz_t(),n);
    if(old<n) fill(a+old,a+n,0);
    U c=0;
    for(int j=0;j<n;++j){
        U q=(a[j]-c)*inv;
        W t=W(f)*q+c;
        require(U(t)==a[j]);
        a[j]=q;
        c=U(t>>64);
    }
    mpz_limbs_finish(z.get_mpz_t(),n);
}

// In each batch the power of 3 multiplying z is at most 3^23.
// Positive powers enumerate (17), negative powers enumerate (13).
template<class Visit>
void list(int b,int m,bool left,Visit visit){
    array<U,25> p{1};
    for(int i=1;i<=24;++i) p[i]=3*p[i-1];
    U inv=1;
    for(int i=0;i<6;++i) inv*=2-p[24]*inv;
    require(inv*p[24]==1 && W(8)*m*p[23]<(W(1)<<64));
    mpz_class z,mod=mpz_class(1)<<(left?2*m:m);
    mpz_ui_pow_ui(z.get_mpz_t(),3,b+(left?0:24));
    require(mpz_invert(z.get_mpz_t(),z.get_mpz_t(),mod.get_mpz_t())!=0);
    vector<W> s(m+2);
    for(int q=0;2*(q+int(left))<m;q+=24){
        if(q && !left) divide(z,m-2*q,p[24],inv);
        if(q && left){
            z*=p[24];
            mpz_fdiv_r_2exp(z.get_mpz_t(),z.get_mpz_t(),2*m);
        }
        for(int d=q;d<q+24;++d){
            int j=d+int(left), last=j ? (m-1)/j : m+1;
            U factor=p[left?d-q:q+23-d];
            for(int a=2;a<=last;++a){
                int h=m+(left?a*j:-a*j);
                s[a]+=factor*(truncation(z,h)-truncation(z,h-a+1));
                visit(U(s[a]>>64),a,d+1);
            }
        }
    }
}

struct Entry{ U word; int e,v; };
struct Minimum{
    U val=~U(0);
    int a=0,u=0,e=0,v=0;
    void take(U score,int l,int i,int r,int j){
        if(score<val || !e) *this={score,l,i,r,j};
    }
};

// One witness for the minimum of the union of single and double tests.
Minimum exclude(int type,int b,int m){
    vector<Entry> right;
    Minimum best;
    list(b,m,false,[&](U x,int e,int v){
        best.take(x+3,0,0,e,v);
        if(type==4) right.push_back({x,e,v});
    });
    if(type==4){
        sort(right.begin(),right.end(),[](Entry x,Entry y){
            return x.word!=y.word ? x.word<y.word : x.e!=y.e ? x.e<y.e : x.v<y.v;
        });
        list(b,m,true,[&](U x,int a,int u){
            // Cyclic successor of -3-x. Equal exponents concatenate.
            auto it=lower_bound(right.begin(),right.end(),U(-3)-x,
                                [](Entry t,U key){return t.word<key;});
            if(it==right.end()) it=right.begin();
            while(it->e==a) if(++it==right.end()) it=right.begin();
            best.take(x+it->word+3,a,u,it->e,it->v);
        });
    }
    require(best.e>0);
    return best;
}

static void block(int type,int n,int excess,int b,int t,bool make){
    int m=n+excess-t+3, P=n-b+int((585LL*(t-b)+999)/1000)+1;
    int w=min(60,m-P+1);
    require(w>=2 && m<=5000000);
    Minimum r=exclude(type,b,m);
    if(make && r.val<=(U(1)<<(64-w))+4 && t>b){
        int c=(t+b)/2;
        block(type,n,excess,b,c,true);
        block(type,n,excess,c+1,t,true);
        return;
    }
    require(r.val>(U(1)<<(64-w))+4);
    if(make)
        cout<<"I "<<b<<" "<<t<<" "<<m<<" "<<P<<" "<<r.val<<" "
            <<r.a<<" "<<r.u<<" "<<r.e<<" "<<r.v<<"\n";
    else{
        int mm,pp,a,u,e,v;
        U d;
        require(bool(cin>>mm>>pp>>d>>a>>u>>e>>v));
        require(mm==m && pp==P && d==r.val && a==r.a && u==r.u && e==r.e && v==r.v);
    }
}

int main(int argc,char** argv){
    bool make=argc==2 && string(argv[1])=="--make";
    require(make || argc==1);
    int type,n,excess,len,count=0;
    string tag;
    while(cin>>ws && cin.peek()!=EOF){
        if(!make) require(bool(cin>>tag) && tag=="R");
        require(bool(cin>>type>>n>>excess>>len));
        require((type==1 || type==4) && 0<excess && excess<n && n<=5000000);
        int first=int(1000LL*excess/1585)+1;
        cerr<<"ROW "<<++count<<" "<<type<<" "<<n<<" "<<excess<<endl;
        if(make){
            require(len>=1 && len<=n);
            cout<<"R "<<type<<" "<<n<<" "<<excess<<" "<<first<<"\n";
        }else require(len==first);
        for(int b=first;b<=n;){
            int end=min(n,b+len-1);
            if(!make){
                int start;
                require(bool(cin>>tag>>start>>end) && tag=="I" && start==b && b<=end && end<=n);
            }
            block(type,n,excess,b,end,make);
            b=end+1;
        }
        if(make) cout.flush();
    }
    require(cin.eof() && count>0 && cout.good());
    cerr<<(make?"CREATED ":"VERIFIED ")<<count<<" rows"<<endl;
}
