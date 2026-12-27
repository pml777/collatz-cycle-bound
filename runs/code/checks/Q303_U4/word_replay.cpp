// U4. Q303, full independent certificate check. GNU C++17, GMP/LP64.
// From Q298 section 13 and Q303 sections 1--4. Reuse my own inverse,
// exact division and limb extraction from the first U4 replay.
#define main archived_grid_main
#include "../Q298_U4/open_grid.cpp"
#undef main
#include <array>
#include <atomic>
#include <chrono>
#include <fstream>
#include <map>
#include <mutex>
#include <sstream>
#include <thread>
#include <tuple>
#include <numeric>
#ifdef NDEBUG
#error keep assertions on
#endif
namespace replay {
using Clock=chrono::steady_clock;
const auto t0=Clock::now();
long elapsed(){return chrono::duration_cast<chrono::seconds>(Clock::now()-t0).count();}
mutex log_mutex;
template<class... Ts> void progress(Ts... xs){
    lock_guard<mutex> lk(log_mutex);
    cerr<<elapsed()<<"s"; ((cerr<<" "<<xs),...); cerr<<endl;
}
const array<U,25> p3=[]{
    array<U,25> a{1};
    for(int i=1;i<=24;++i)a[i]=a[i-1]*3;
    return a;
}();
inline Wide slice(const Words& z,int h){
    return (Wide(take(z,h))<<64)|take(z,h-64);
}
struct Block{
    int b,end,m,P; U score=0; int a=0,u=0,e=0,v=0;
};
struct Result{
    U ny=0,nx=0,joined=0,wraps=0,minmargin=~U(0);
    int maxm=0,at=0;
};
struct Job{
    int row=0,type=0,N=0,E=0,width=0,first=0,last=0,k=0;
    U ny=0,nx=0; int peak=0;
    vector<Block> list;
    Result got;
};
void legal(const Block& x,int N,int E){
    assert(x.b>0 && x.b<=x.end && x.end<=N);
    assert(x.m==N+E-x.end+3);
    assert(x.P==N-x.b+(117*(x.end-x.b)+199)/200+1);
    assert(x.P>0 && x.P+1<=x.m && x.m<=5000000);
    assert(Wide(x.m)*8*p3[23]<(Wide(1)<<64));
}
// Reconstruct the complete partition from the three numeric inputs.
vector<Job> parse(const char *small,const char *large,const char *plans){
    ifstream s(small),l(large),p(plans);
    assert(s && l && p);
    vector<Job> jobs;
    int expected=0,si=0;
    string line,extra;
    while(getline(s,line)){
        istringstream f(line);
        char tag; f>>tag;
        if(tag=='R'){
            if(!jobs.empty())assert(expected==jobs.back().N+1);
            Job job;
            f>>job.type>>job.N>>job.E>>expected;
            assert(job.type==1||job.type==4);
            assert(job.E>0 && job.N>0 && expected==1+200*job.E/317);
            job.row=int(jobs.size())+1;
            jobs.push_back(job);
        }else{
            assert(tag=='I' && !jobs.empty());
            Block x;
            f>>x.b>>x.end>>x.m>>x.P>>x.score>>x.a>>x.u>>x.e>>x.v;
            auto& job=jobs.back();
            assert(x.b==expected);
            legal(x,job.N,job.E);
            assert(x.e>=2 && x.e<=x.m+1 && x.v>=1 && U(x.e)*(x.v-1)<U(x.m));
            assert((x.a==0 && x.u==0) ||
                   (job.type==4 && x.a>=2 && x.a!=x.e && x.u>=1 && U(x.a)*x.u<U(x.m)));
            job.list.push_back(x);
            expected=x.end+1; ++si;
        }
        assert(f && !(f>>extra));
    }
    assert(s.eof() && jobs.size()==46 && expected==jobs.back().N+1 && si==7989);
    using Id=array<int,4>;
    map<Id,pair<int,int>> remaining;
    int nr=0;
    while(getline(l,line)){
        istringstream f(line);
        int t,n,e,w;
        f>>t>>n>>e>>w;
        assert(f && !(f>>extra) && (t==1||t==4) && e>0 && w>0 && n>e*200/317);
        bool newkey=remaining.emplace(Id{t,n,e,w},pair{++nr,1}).second;
        assert(newkey);
    }
    assert(l.eof() && nr==34);
    int np=0,nb=0;
    while(getline(p,line)){
        Job j;
        istringstream f(line);
        string tag;
        f>>tag>>j.type>>j.N>>j.E>>j.width>>j.first>>j.last>>j.k>>j.ny>>j.nx>>j.peak;
        assert(f && !(f>>extra) && tag=="PASS");
        auto &rec=remaining.at({j.type,j.N,j.E,j.width});
        j.row=rec.first;
        const int base=1+200*j.E/317;
        assert(j.first==rec.second && j.first<=j.last && j.last<=j.k);
        assert(j.k==(j.N-base+j.width)/j.width);
        int next=base+(j.first-1)*j.width;
        for(int i=j.first;i<=j.last;++i){
            int end=min(next+j.width-1,j.N);
            Block x{next,end,j.N+j.E-end+3,j.N-next+1+(585*(end-next)+999)/1000};
            legal(x,j.N,j.E);
            j.list.push_back(x); next=end+1; ++nb;
        }
        assert((next==j.N+1)==(j.last==j.k));
        rec.second=j.last+1;
        jobs.push_back(move(j)); ++np;
    }
    for(auto& [key,v]:remaining){
        auto [t,n,e,w]=key;
        assert(1+(e*200/317)+(v.second-1)*w>n);
    }
    assert(p.eof() && np==107 && nb==6216);
    progress("partition verified",si,"small intervals",nb,"large blocks",np,"parts");
    return jobs;
}

// Exact 128-bit circle words of Q298 section 13. Use a single 3^-b
// for both sides, then go down on the right, up on the left.
// d indexes the term, not the group exponent.
template<bool left,class Emit>
void words(int m,Words &z,vector<Wide> &sums,Emit emit){
    fill(sums.begin(),sums.end(),Wide(0));
    const int stop=(m-1)/2;
    for(int d=0;d+int(left)<=stop;d++){
        if(d%24==0){
            if constexpr(left){
                if(d)mpn_mul_1(z.data(),z.data(),z.size(),p3[24]);
            }else{
                divide(z,m-2*d,p3[24]);
            }
        }
        const int count=d+int(left);
        const int last=count?(m-1)/count:m+1;
        const U power=p3[left?d%24:23-d%24];
        int h=left?m+2*count:m-2*count;
        for(int a=2;a<=last;++a,h+=left?count:-count){
            Wide term=slice(z,h)-slice(z,h-a+1);
            auto &acc=sums[a];
            acc+=term*power;
            emit(U(acc>>64),a,d+1);
        }
    }
}

U listlength(int m){
    U n=0;
    for(int a=m-1;a>=2;a--)n+=(m-1)/a;
    return n;
}
// All scores in the right list and all cross scores must reach or
// exceed the claimed minimum. Separately check the proposed witness.
void smallblock(const Block& b,bool two,Result& stats){
    const U tau=U(1)<<(64-min(60,b.m-b.P+1));
    assert(b.score>tau+4);
    vector<pair<U,int>> right;
    auto z=invpow(1,b.b,two?2*b.m:b.m);
    auto y=z;
    vector<Wide> sums(b.m+2);
    U Y=0,X=0,least=~U(0),lefts=0;
    bool yfound=false,xfound=b.a==0;
    words<false>(b.m,y,sums,[&](U r,int e,int v){
        if(two)right.emplace_back(r,e);
        least=min(least,r+3);
        if(b.e==e && b.v==v){Y=r;yfound=true;}
        ++stats.ny;
    });
    if(two){
        sort(right.begin(),right.end());
        words<true>(b.m,z,sums,[&](U x,int a,int u){
            if(a==b.a && u==b.u){X=x;xfound=true;}
            U begin=-x-3;
            auto pos=lower_bound(right.begin(),right.end(),pair<U,int>{begin,0});
            for(;;){
                if(pos==right.end())pos=right.begin();
                if(pos->second!=a)break;
                ++pos;
            }
            least=min(least,pos->first-begin);
            ++lefts;
        });
        assert(lefts+b.m==right.size());
        stats.nx+=lefts;
    }
    assert(xfound && yfound && X+Y+3==b.score && least==b.score);
    U spare=least-tau-4;
    if(spare<stats.minmargin){stats.at=b.b;stats.minmargin=spare;}
}

// Separate chains. Store every right entry, never discard an occupied
// bin on account of a collision. A short bit mask per chain only skips
// chains that cannot contain the queried bits. Check the whole key.
struct Buckets{
    vector<U> head;
    vector<uint32_t> next;
    vector<U> values;
    int indexShift,cut;
    U last=0;
    Buckets(U count,int w):next(count),values(count),cut(65-w){
        assert(w>=2 && w<=60 && count<(U(1)<<32));
        unsigned n=1;
        while(2*U(n)<count)n*=2;
        head.assign(n,0);
        indexShift=__builtin_ctz(n);
    }
    inline unsigned position(U bin) const {
        return unsigned((bin*0x9e3779b97f4a7c15ULL)>>(64-indexShift));
    }
    static inline U hint(U bin){return U(1)<<(32+((bin^(bin>>19))&31));}
    inline void put(U word,int exponent){
        U bin=word>>cut;
        U &chain=head[position(bin)];
        next[last]=uint32_t(chain);
        values[last]=(bin<<2)|min(exponent-2,2);
        ++last;
        chain=(chain&0xffffffff00000000ULL)|hint(bin)|last;
    }
    inline unsigned get(U bin)const{
        U h=head[position(bin)];
        if(!(h&hint(bin)))return 0;
        unsigned flags=0;
        for(uint32_t j=uint32_t(h);j;j=next[j-1]){
            U v=values[j-1];
            if((v>>2)==bin)flags|=1U<<(v&3);
        }
        return flags;
    }
};
// Buffer queries to prefetch the heads at both ends of a wrapped interval.
struct Requests {
    const Buckets &b;
    Result &stats;
    struct Query{U first,second;unsigned allowed;};
    array<Query,128> q;
    unsigned size=0;
    void flush(){
        for(unsigned j=0;j<size;++j){
            auto a=q[j];
            unsigned hits=b.get(a.first);
            if(a.first!=a.second)hits|=b.get(a.second);
            if(hits){
                if(hits!=a.allowed){
                    progress("clash in bins",a.first,a.second,"mask",hits,a.allowed);
                    abort();
                }
                ++stats.joined;
            }
        }
        size=0;
    }
    inline void add(U x,int a,U tau){
        U lower=-x-3,upper=lower+tau+4;
        stats.wraps+=upper<lower;
        U i=lower>>b.cut,j=upper>>b.cut;
        __builtin_prefetch(&b.head[b.position(i)]);
        if(i!=j)__builtin_prefetch(&b.head[b.position(j)]);
        q[size++]={i,j,unsigned(a==2?1:a==3?2:0)};
        if(size==q.size())flush();
    }
};
void largeblock(const Block& b,bool two,Result& stats){
    int w=min(60,b.m-b.P+1);
    assert(w>=2 && w<=60);
    U tau=U(1)<<(64-w),pairs=listlength(b.m);
    U nright=b.m+pairs;
    assert(nright>4 && nright<64000000+U(!two)*10000000);
    vector<Wide> sums(b.m+2);
    auto z=invpow(1,b.b,two?2*b.m:b.m);
    auto y=z;
    if(two){
        Buckets tab(nright,w);
        words<false>(b.m,y,sums,[&](U r,int e,int){
            assert(r+3>tau+4 && tab.last<nright);
            tab.put(r,e);
        });
        assert(tab.last==nright);
        Requests req{tab,stats,{},0};
        U nx=0;
        words<true>(b.m,z,sums,[&](U x,int a,int){
            req.add(x,a,tau);
            ++nx;
        });
        req.flush();
        assert(nx==pairs);
        stats.nx+=nx;
    }else{
        U seen=0;
        words<false>(b.m,y,sums,[&](U r,int,int){
            assert(r+3>tau+4); ++seen;
        });
        assert(seen==nright);
    }
    stats.ny+=nright;
}
void run(Job &j,int id){
    auto &r=j.got;
    for(unsigned i=0;i<j.list.size();i++){
        const auto &b=j.list[i];
        r.maxm=max(r.maxm,b.m);
        if(j.width)largeblock(b,j.type==4,r);
        else smallblock(b,j.type==4,r);
        if(b.m>1200000)
            progress("complete worker",id,"N",j.N,"block",j.first+i,"m",b.m);
    }
    if(j.width)assert(r.nx==j.nx && r.ny==j.ny && r.maxm==j.peak);
    progress("ok worker",id,j.width?"large":"small",j.type,j.N,
             j.first,j.last,"blocks",j.list.size(),"words",r.ny,r.nx);
}
void selftest(){
    // Exercise a query wrapping from the final bin to bin 0, and a
    // forbidden nonmatching exponent appearing in the second bin.
    for(int w=2;w<=60;w++){
        Buckets b(16,w);
        U tau=U(1)<<(64-w);
        b.put(~U(0),2);
        Result st;
        Requests req{b,st,{},0};
        req.add(0,2,tau);req.flush();
        assert(st.wraps==1 && st.joined==1);
        b.put(0,3);
        assert((b.get((-U(3))>>b.cut)|b.get((tau+1)>>b.cut))==3);
        b.put(0,9);assert(b.get(0)==6);
    }
}
} // namespace replay
int main(int argc,char **argv){
    using namespace replay;
    assert(argc==4);
    auto jobs=parse(argv[1],argv[2],argv[3]);
    selftest();
    vector<size_t> order(jobs.size());
    iota(order.begin(),order.end(),0);
    auto work=[&](size_t i){
        const auto &j=jobs[i];
        U v=0;
        for(auto &b:j.list)v+=U(b.m)*b.m*(j.type==4?3:1)/5000;
        return v+4*j.nx+j.ny;
    };
    stable_sort(order.begin()+46,order.end(),[&](size_t a,size_t b){return work(a)>work(b);});
    atomic<unsigned> pos{0};
    auto next=[&](int tid){
        for(;;){
            size_t k=pos++;
            if(k>=order.size())break;
            run(jobs[order[k]],tid);
        }
    };
    thread a(next,1),b(next,2); next(0); a.join(); b.join();
    U sr=0,sl=0,ny=0,nx=0,joined=0,wraps=0;
    for(auto &j:jobs){
        auto &r=j.got;
        if(!j.width){
            sr+=r.ny;sl+=r.nx;
            cout<<"SMALL "<<j.type<<" "<<j.N<<" "<<j.E<<" "<<j.list.size()<<" "
                <<r.ny<<" "<<r.nx<<" "<<r.at<<" "<<r.minmargin<<"\n";
        }else{
            ny+=r.ny;nx+=r.nx;joined+=r.joined;wraps+=r.wraps;
            cout<<"PASS "<<j.type<<" "<<j.N<<" "<<j.E<<" "<<j.width<<" "
                <<j.first<<" "<<j.last<<" "<<j.k<<" "<<r.ny<<" "<<r.nx<<" "<<r.maxm<<"\n";
        }
    }
    assert(ny==4101033748ULL && nx==2628498912ULL);
    cout<<"TOTAL small "<<sr<<" "<<sl<<" large "<<ny<<" "<<nx
        <<" equal-only "<<joined<<" wraps "<<wraps<<endl;
    progress("complete all rows");
}
