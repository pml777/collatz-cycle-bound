// Q303. Reuse the two independently replayable word generators of Q301.
// Build with g++ -O3 -std=c++17 Q303_CEILING_XF3.cpp -lgmpxx -lgmp
// Feed rows "type N E width" or such a row with an inclusive block range.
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

#include <sstream>

// Store all keys together with the set of exponent classes 2, 3, >=4.
// The two ends of a short closed cyclic interval meet at most two bins.
struct Bins{
    static constexpr U empty=~U(0), mask=(U(1)<<60)-1;
    vector<U> cells;
    int shift;
    explicit Bins(int m,int w):shift(65-w){
        U entries=m;
        for(int i=1;2*i<m;++i) entries+=(m-1)/i-1;
        size_t size=1;
        while(3*size<5*entries) size*=2;
        cells.assign(size,empty);
    }
    U& find(U key){
        U end=cells.size()-1;
        U i=((key^(key>>27))*0x9e3779b97f4a7c15ULL)&end;
        while(cells[i]!=empty && (cells[i]&mask)!=key) i=(i+1)&end;
        return cells[i];
    }
    void add(U x,int e){
        U key=x>>shift;
        U& c=find(key);
        if(c==empty) c=key;
        c|=U(1)<<(60+min(2,e-2));
    }
    bool clear(U k,int a){
        U c=find(k);
        return c==empty || (a<=3 && (c>>60)==(U(1)<<(a-2)));
    }
    bool miss(U lo,U hi,int a){
        U x=lo>>shift, y=hi>>shift;
        return clear(x,a) && (x==y || clear(y,a));
    }
};

struct Totals{
    U blocks=0,right=0,left=0;
    int largest=0;
    void verify(int type,int n,int e,int b,int t){
        int m=n+e-t+3, P=n-b+int((585LL*(t-b)+999)/1000)+1;
        int w=min(m-P+1,60);
        require(w>=2 && 2<=m && m<=5000000);
        U limit=(U(1)<<(64-w))+4;
        Bins table(type==4?m:0,w);
        bool good=true;
        list(b,m,false,[&](U x,int a,int){
            ++right;
            if(x+3<=limit) good=false;
            if(type==4) table.add(x,a);
        });
        if(type==4) list(b,m,true,[&](U x,int a,int){
            ++left;
            U lo=U(-3)-x;
            if(!table.miss(lo,lo+limit,a)) good=false;
        });
        if(!good) cerr<<"HIT "<<type<<" "<<n<<" "<<e<<" "<<b<<" "<<t<<endl;
        require(good);
        ++blocks;
        largest=max(largest,m);
    }
};
int main(){
    string line;
    int count=0;
    while(getline(cin,line)){
        istringstream row(line);
        int type,n,e,width;
        require(bool(row>>type>>n>>e>>width));
        require((type==1 || type==4) && e>0 && n>e && n<=5000000 && 1<=width && width<=n);
        int first=int(1000LL*e/1585)+1;
        int all=(n-first)/width+1;
        int from=1,to=all;
        if(row>>ws && !row.eof()) require(bool(row>>from>>to));
        require(row.eof() && 1<=from && from<=to && to<=all);
        Totals totals;
        for(int i=from;i<=to;++i){
            int b=first+(i-1)*width;
            totals.verify(type,n,e,b,min(n,b+width-1));
        }
        cout<<"PASS "<<type<<" "<<n<<" "<<e<<" "<<width<<" "<<from<<" "<<to<<" "<<all
            <<" "<<totals.right<<" "<<totals.left<<" "<<totals.largest<<endl;
        ++count;
    }
    require(cin.eof() && count && cout.good());
    return 0;
}
