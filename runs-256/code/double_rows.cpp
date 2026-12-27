// Type 4 uses the same two fractional lists as the base rows at greater heights.
// Use powers of 3 on a binary tree, with local low bits trimmed for fixed a.
#include <gmpxx.h>
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <sstream>
#include <string>
#include <vector>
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
template<class Visit>
struct List{
    static constexpr int unit=24;
    int m;
    bool left;
    Visit visit;
    array<U,unit+1> p{1};
    vector<mpz_class> power;
    vector<W> sums;
    void term(const mpz_class& z,int off,int a,int d,U f,W& total){
        int h=(left ? m+a*(d+1) : m-a*d)-off;
        total+=(word(z,h)-word(z,h-a+1))*f;
        visit(U(total>>64),a,d+1);
    }
    void local(const mpz_class& z,int off,int a,int lo,int hi,int level){
        if(level==0){
            for(int d=lo;d<hi && a*(d+int(left))<m;++d)
                term(z,off,a,d,p[left?d-lo:hi-1-d],sums[a]);
            return;
        }
        int mid=(lo+hi)/2;
        mpz_class t=z*power[level-1];
        if(left){
            local(slice(z,0,m+a*mid-off),off,a,lo,mid,level-1);
            if(a*(mid+1)<m){
                int next=max(0,m+a*mid-192)/64*64;
                local(slice(t,next-off,m+a*hi-next),next,a,mid,hi,level-1);
            }
        }else{
            int next=max(0,m-a*mid-192)/64*64;
            local(slice(t,next-off,m-a*lo-next),next,a,lo,mid,level-1);
            if(a*mid<m) local(slice(z,0,m-a*mid-off),off,a,mid,hi,level-1);
        }
    }
    void full(const mpz_class& z,int lo,int hi,int level){
        if(2*(lo+int(left))>=m) return;
        if(level==0){
            int keep=max(1,(m-1)/unit);
            if(!lo) for(int a=keep+1;a<=(left?m-1:m+1);++a){
                W total=0;
                for(int d=0;d<hi && a*(d+int(left))<m;++d)
                    term(z,0,a,d,p[left?d:hi-1-d],total);
            }
            for(int d=lo;d<hi;++d){
                int j=d+int(left),last=j?min(keep,(m-1)/j):keep;
                for(int a=2;a<=last;++a)
                    term(z,0,a,d,p[left?d-lo:hi-1-d],sums[a]);
            }
            return;
        }
        if(lo && 2LL*lo*lo>=1LL*m*(hi-lo)){
            for(int a=2;a<=(m-1)/(lo+int(left));++a){
                int off=max(0,(left?m+a*lo:m-a*hi)-192)/64*64;
                int top=left?m+a*hi:m-a*lo;
                local(slice(z,off,top-off),off,a,lo,hi,level);
            }
            return;
        }
        int mid=(lo+hi)/2;
        mpz_class t=z*power[level-1];
        mpz_fdiv_r_2exp(t.get_mpz_t(),t.get_mpz_t(),left?2*m:m-2*lo);
        if(left){
            full(z,lo,mid,level-1);
            full(t,mid,hi,level-1);
        }else{
            full(t,lo,mid,level-1);
            if(2*mid<m) full(slice(z,0,m-2*mid),mid,hi,level-1);
        }
    }
    List(int b,int v,bool l,Visit f):m(v),left(l),visit(f),sums((m-1)/unit+2){
        for(int i=1;i<=unit;++i) p[i]=3*p[i-1];
        require(W(8)*m*p[23]<(W(1)<<64));
        int hi=unit,level=0;
        while(2*hi<m){hi*=2;++level;}
        power.push_back(p[unit]);
        while(int(power.size())<level) power.push_back(power.back()*power.back());
        mpz_class z,mod=mpz_class(1)<<(left?2*m:m);
        mpz_ui_pow_ui(z.get_mpz_t(),3,b+(left?0:hi));
        require(mpz_invert(z.get_mpz_t(),z.get_mpz_t(),mod.get_mpz_t())!=0);
        full(z,0,hi,level);
    }
};
template<class Visit>
void list(int b,int m,bool left,Visit visit){
    List<decltype(visit)> generate(b,m,left,visit);
}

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
        while(7*size<10*entries) size*=2;
        cells.assign(size,empty);
    }
    void hint(U key){
        U i=((key^(key>>27))*0x9e3779b97f4a7c15ULL)&(cells.size()-1);
        __builtin_prefetch(cells.data()+i,0,1);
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
    bool verify(int type,int n,int e,int b,int t){
        int m=n+e-t+3, P=n-b+int((585LL*(t-b)+999)/1000)+1;
        int w=min(m-P+1,60);
        require(w>=2 && 2<=m && m<=24000000);
#ifdef EXTENDED_HEIGHT
        // Fit the right list in at most 2^29 cells.
        require(m<=22025908);
#endif
        U limit=(U(1)<<(64-w))+4;
        Bins table(type==4?m:0,w);
        bool good=true;
        constexpr unsigned lag=128;
        U values[lag];
        int exps[lag];
        for(int side=0;side<=(type==4);++side){
            unsigned head=0,len=0;
            auto consume=[&](){
                U x=values[head];
                int a=exps[head];
                head=(head+1)%lag;
                --len;
                if(side){
                    ++left;
                    U lo=U(-3)-x;
                    if(!table.miss(lo,lo+limit,a)) good=false;
                }else{
                    ++right;
                    if(x+3<=limit) good=false;
                    if(type==4) table.add(x,a);
                }
            };
            list(b,m,side,[&](U x,int a,int){
                if(type==4){
                    U k=side?U(-3)-x:x;
                    table.hint(k>>table.shift);
                    if(side && ((k+limit)>>table.shift)!=(k>>table.shift))
                        table.hint((k+limit)>>table.shift);
                }
                if(len==lag) consume();
                values[(head+len)%lag]=x;
                exps[(head+len)%lag]=a;
                ++len;
            });
            while(len) consume();
        }
        if(!good) cerr<<"HIT "<<type<<" "<<n<<" "<<e<<" "<<b<<" "<<t<<endl;
        if(!good) return false;
        ++blocks;
        largest=max(largest,m);
        return true;
    }
};
int main(){
    string line;
    int count=0;
    bool failed=false;
#ifdef EXTENDED_HEIGHT
    constexpr int top=28000000;
#else
    constexpr int top=24000000;
#endif
    while(getline(cin,line)){
        istringstream row(line);
        int type,n,e,width;
        require(bool(row>>type>>n>>e>>width));
        require((type==1 || type==4) && e>0 && n>e && n<=top && 1<=width && width<=n);
        int first=int(1000LL*e/1585)+1;
        int all=(n-first)/width+1;
        int from=1,to=all;
        if(row>>ws && !row.eof()) require(bool(row>>from>>to));
        require(row.eof() && 1<=from && from<=to && to<=all);
        Totals totals;
        for(int i=from;i<=to;++i){
            int b=first+(i-1)*width;
            if(!totals.verify(type,n,e,b,min(n,b+width-1))){
#ifdef EXTENDED_HEIGHT
                // Do not lose independent blocks later in a batch.
                failed=true;
                break;
#else
                require(false);
#endif
            }
        }
        ++count;
        if(totals.blocks!=U(to-from+1)) continue;
        cout<<"PASS "<<type<<" "<<n<<" "<<e<<" "<<width<<" "<<from<<" "<<to<<" "<<all
            <<" "<<totals.right<<" "<<totals.left<<" "<<totals.largest<<endl;
    }
    require(cin.eof() && count && cout.good());
    return failed?1:0;
}
