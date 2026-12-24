// Grouped lookup for the shift by two on the rotating cubic grid after
// S. R. Bonam's variable cut. Conditional on the analytic cubic and high tests.
// All products used for quotient lifting are full width. Only the index into
// a 256-residue lookup and the printed checksum intentionally use low bits.
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <string>
#include <gmpxx.h>
using U=uint64_t;
using W=unsigned __int128;
using I=int64_t;
constexpr U scale=U(1)<<54, mask=scale-1, span=8192, unit=scale*256;
constexpr W D=W(1)<<71;
constexpr U pow3[]={1,3,9,27,81,243,729,2187,6561,19683,59049,177147};
struct Row { U q; unsigned levels; const char *seed; };
constexpr Row rows[]={
 {2605281674813,6,"1766847064779129385258593127786162938468751752412763220316174582181123168"},
 {18340740190704,11,"1766847064778490163910450044275982397557511151937206175850598025870558188"}
};
void check(bool ok){ if (!ok) {std::cerr<<"invariant failure\n"; std::exit(2);} }
std::string str(W n){
    if(n<10)return std::to_string(U(n));
    return str(n/10)+std::to_string(U(n%10));
}
// Prefix test for x=a+2, fractional part f over denominator d. At zero
// margin a stop is possible when C_s*d <= 3^c*f. Return the strict limit.
U threshold(unsigned x,unsigned len,U d){
    I p=1,e=0;
    U limit=d;
    for(unsigned t=1;t<=len;t++){
        if(x&1){ p*=3; e=3*e+(I(1)<<(t-1)); x=3*x+1;}
        x>>=1;
        I c=e+2*(p-(I(1)<<t));
        if(c<=0)return 0;
        if(c<p)limit=std::min(limit,U((W(c)*d+p-1)/p));
    }
    return limit;
}
uint8_t flags[81*256];
U exact[1<<16];
uint16_t top[1<<16];
struct Ticket { unsigned n; uint8_t level[12]; };
Ticket lists[2048];
struct Jump { unsigned p,y; };
Jump tab[4096];
void prepare(){
    for(unsigned i=0;i<81*256;i++)
        for(unsigned k=0;k<=4;k++){
            unsigned d=pow3[4-k],x=i/d+2;
            if((x&1) && (k==0 || x%3!=0) && i%d<threshold(x,8,d))
                flags[i]|=1u<<k;
        }
    for(unsigned x=0;x<65536;x++) exact[x]=threshold(x,16,scale);
    for(unsigned x=0;x<65536;x++)top[x]=uint16_t(std::min(scale-1,exact[x])>>38);
    for(unsigned x=0;x<2048;x++) {
        unsigned z=x;
        auto& ticket=lists[x];
        while(z) {
            ticket.level[ticket.n++]=std::countr_zero(z);
            z&=z-1;
        }
    }
    for(unsigned a=0;a<4096;a++){
        unsigned y=a,p=1;
        for(int i=0;i<12;i++){
            if(y&1){y=3*y+1;p*=3;}
            y/=2;
        }
        check(p<=531441 && y<(1u<<20));
        tab[a]={p,y};
    }
}
struct Cubic {
    mpz_class pow[46],diff;
    explicit Cubic(Row row){
        pow[0]=mpz_class(row.seed);
        diff=pow[0]-(mpz_class(1)<<240);
        check(diff>0);
        for(unsigned i=1;i<46;i++)pow[i]=pow[i-1]*pow[i-1]>>240;
    }
    std::array<W,4> coeff(U j) const {
        mpz_class v=mpz_class(1)<<240;
        while(j){
            v=v*pow[std::countr_zero(j)]>>240;
            j&=j-1;
        }
        std::array<W,4> a{};
        for(int s=0;s<4;s++){
            mpz_class c=v>>115;
            check(c>=0 && mpz_sizeinbase(c.get_mpz_t(),2)<=128);
            mpz_export(&a[s],nullptr,1,sizeof(W),0,0,c.get_mpz_t());
            v=v*diff>>240;
        }
        W f=W(1)<<125;
        check(a[0]>=f && a[0]<3*f && a[1]<(W(1)<<94) && a[2]<(W(1)<<59) && a[3]<(W(1)<<23) && a[0]+span*(a[1]+span*(a[2]+span*a[3]))<4*f);
        return a;
    }
};
struct Stats {
    U count[11]{},n=0,calls=0,maxd=0,large=0,sum=0,ends=0,issued=0;
    void print(U start,U end) const{
        std::cout<<"chunk "<<start<<" "<<end<<" "<<issued<<" "<<n;
        for(auto c:count) std::cout<<" "<<c;
        std::cout<<" "<<calls<<" "<<maxd<<" "<<large<<" "<<sum<<" "<<ends<<"\n";
    }
};
W big_step(W x,unsigned &t){
    mpz_class v;
    mpz_import(v.get_mpz_t(),1,1,sizeof(W),0,0,&x);
    while(mpz_sizeinbase(v.get_mpz_t(),2)>71){
        check(t<65536);
        if(mpz_odd_p(v.get_mpz_t()))v=3*v+1;
        v>>=1;
        t++;
    }
    W y=0;
    mpz_export(&y,nullptr,1,sizeof(W),0,0,v.get_mpz_t());
    return y;
}
template<bool detail> inline void descent(U j,unsigned k,W x,Stats& s){
    unsigned t=0;
    W y=x;
    while(y>=D){
        if(y>=(W(1)<<120) || t>65536-12){
            s.large++;
            y=big_step(y,t);
            break;
        }
        auto a=tab[U(y)&4095];
        y=(y>>12)*a.p+a.y;
        t+=12;
    }
    s.n++;s.count[k]++;s.calls+=t;s.maxd=std::max<U>(s.maxd,t);
    s.sum+=U(x);s.ends+=U(y);
    if constexpr(detail)std::cout<<j<<" "<<k<<" "<<str(x)<<" "<<t<<" "<<str(y)<<"\n";
}
template<unsigned K,bool detail,bool packed> void work(const Cubic& cubic,U start,U end){
    Stats s{};
    struct Candidate { W v; U j; unsigned k; };
    alignas(64) Candidate entries[1024+16];
    unsigned count=0;
    auto flush=[&](){
        for(unsigned t=0;t<count;t++){
            auto [v,j,k]=entries[t];
            U p=pow3[k];
            W low=W(U(v)&mask)*p;
            U rem=U(low)&mask;
            uint16_t n=uint16_t((U(v>>54)*p)+U(low>>54)+2);
            if((rem>>38)>top[n] || ((rem>>38)==top[n] && rem>=exact[n]))continue;
            W x=(v>>54)*p+(low>>54)+2;
            if(k==0 && x%3==0)continue;
            descent<detail>(j,k,x,s);
        }
        count=0;
    };
    for(U first=start;first<end;first+=span){
        auto a=cubic.coeff(first);
        const U last=std::min(first+span,end);
        for(U j=first;j<last;j++){
            W v=a[0];
            a[0]+=a[1]; a[1]+=a[2]; a[2]+=a[3];
            U z=U(v)&(unit-1);
            unsigned i=U((W(z)*81)>>54);
            unsigned bits=flags[i];
            z=z*81&(unit-1);
            bits|=(flags[U((W(z)*81)>>54)]&30u)<<4;
            if constexpr(K>9){
                z=z*81&(unit-1);
                bits|=(flags[U((W(z)*81)>>54)]&30u)<<8;
            }
            bits&=(1u<<K)-1;
            if constexpr(packed){
                auto& ticket=lists[bits];
                auto* out=entries+count;
                out[0]={v,j,ticket.level[0]};
                out[1]={v,j,ticket.level[1]};
                for(unsigned i=2;i<ticket.n;i++)out[i]={v,j,ticket.level[i]};
                s.issued+=ticket.n;
                count+=ticket.n;
                if(count>=1024)flush();
                continue;
            }
            s.issued+=std::popcount(bits);
            while(bits){
                unsigned k=std::countr_zero(bits);
                bits&=bits-1;
                U p=pow3[k];
                W low=W(U(v)&mask)*p;
                W x=(v>>54)*p+(low>>54)+2;
                if((U(low)&mask)>=exact[U(x)&65535]) continue;
                if(k==0 && x%3==0)continue;
                descent<detail>(j,k,x,s);
            }
        }
    }
    if constexpr(packed)flush();
    s.print(start,end);
}
int main(int argc,char **argv){
    check(argc==5);
    int id=std::stoi(argv[1]);
    check(id==2||id==8);
    Row row=rows[id==8];
    U start=std::stoull(argv[2]),end=std::stoull(argv[3]);
    check(start<end && start%span==0 && end<=row.q);
    std::string mode(argv[4]);
    check(mode=="detail" || mode=="count");
    prepare();
    Cubic cubic(row);
#ifdef BASELINE
    constexpr bool fast=false;
#else
    constexpr bool fast=true;
#endif
    if(mode=="detail"){
        if(id==2)work<6,true,fast>(cubic,start,end);
        else work<11,true,fast>(cubic,start,end);
    }else{
        if(id==2)work<6,false,fast>(cubic,start,end);
        else work<11,false,fast>(cubic,start,end);
    }
}
