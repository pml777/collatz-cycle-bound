// Independent reconstruction of the four leading row 8 chunks and first wide path.
// The variable stopping rule is due to S. R. Bonam.
#include <cstdint>
#include <fstream>
#include <iostream>
#include <sstream>
#include <array>
#include <cassert>
#include <stdexcept>
#include <gmpxx.h>
#ifdef NDEBUG
#error Enable assertions
#endif
using Z=unsigned __int128;
using I=__int128;
using u=uint64_t;
constexpr u q=18340740190704, U=18014398509481984ULL, width=268435456;
constexpr Z D=Z(1)<<71;
const mpz_class base("1766847064778490163910450044275982397557511151937206175850598025870558188");
const mpz_class M=mpz_class(1)<<240;
const mpz_class divc=mpz_class(1)<<115;
std::array<mpz_class,45> fac;
Z cutcoef(const mpz_class& v){
    mpz_class cut=v/divc;
    assert(cut>=0 && cut<(mpz_class(1)<<127));
    mpz_class high=cut>>64;
    return (Z(high.get_ui())<<64)|cut.get_ui();
}
std::array<Z,4> make(u j){
    mpz_class b=M;
    for(int i=0;j;i++,j/=2)if(j%2)b=(b*fac.at(i))/M;
    std::array<Z,4> a;
    for(auto& c:a){
        c=cutcoef(b);
        b=b*(base-M)/M;
    }
    assert(a[0]>=D*U && a[0]<3*D*U && a[1]<(Z(1)<<90)
           && a[2]<(Z(1)<<52) && a[3]<(Z(1)<<15));
    return a;
}
u bound[65536],shorter[5][256];
int order[]={4,3,2,1,0,3,2,1,0,3,2}, powers[]={1,3,9,27,81};
std::array<u,64> mult,intercept;
void tables(){
    fac[0]=base;
    for(unsigned i=1;i<fac.size();++i)fac[i]=fac[i-1]*fac[i-1]/M;
    for(int r=0;r<65536;r++){
        int64_t p=1,x=r;
        I num=1,den=1;
        for(int i=1;i<=16;i++){
            if(x%2){p*=3;x=x*3+1;}
            x/=2;
            if(r<64 && i==6)mult[r]=p,intercept[r]=x;
            I extra=(I(1)<<i)*(x-2)-I(p)*(r-2);
            if(extra*den<num*p){num=extra;den=p;}
            if(i==8 && r<256){
                for(int l=0;l<=4;l++)
                    shorter[l][r]=num<=0?0:u(((num*powers[l]-1)/den+1)*U+powers[l]-1)/powers[l];
            }
        }
        bound[r]=num>0?u((num*U-1)/den+1):0;
    }
}
Z checked_end(Z v,u &n){
    mpz_class x(u(v>>64));
    x<<=64;x+=u(v);
    mpz_class b=mpz_class(1)<<71;
    while(x>=b){
        assert(n<65536);
        if(mpz_odd_p(x.get_mpz_t()))x+=x*2+1;
        x/=2;++n;
    }
    mpz_class h=x>>64;
    return (Z(h.get_ui())<<64)+x.get_ui();
}
std::string decimal(Z v){
    if(v<10)return std::to_string(u(v));
    return decimal(v/10)+std::to_string(u(v%10));
}
void replay(u a,const std::string& reference){
    const u b=std::min(q,a+width);
    u issued=0,total=0,n[11]{},work=0,high=0,big=0,inputs=0,outputs=0;
    for(u j=a;j<b;j+=8192){
        auto v=make(j);
        for(u i=j;i<std::min(b,j+8192);i++){
            Z x=v[0]/U+2;
            u f=u(v[0]%U);
            v[0]+=v[1];v[1]+=v[2];v[2]+=v[3];
            bool unit=x%3!=0;
            for(int k=0;k<=10;k++){
                if((x%2) && (unit||!k)){
                    bool sent=f<shorter[order[k]][u(x)%256];
                    issued+=sent;
                    if(unit && f<bound[u(x)%65536]){
                        assert(sent);
                        ++total;++n[k];inputs+=u(x);
                        Z y=x;u t=0;
                        while(y>=D){
                            if(y>=(Z(1)<<120)||t>65524){
                                ++big;
                                std::cerr<<"trace "<<i<<" "<<k<<" "<<decimal(x)<<" "<<t<<" "<<decimal(y);
                                y=checked_end(y,t);
                                std::cerr<<" "<<t<<" "<<decimal(y)<<"\n";
                                break;
                            }
                            for(int s=0;s<2;s++){
                                auto h=y%64;
                                y=mult[h]*(y/64)+intercept[h];
                            }
                            t+=12;
                        }
                        assert(t<=65536 && y<D);
                        outputs+=u(y);work+=t;high=std::max(high,t);
                    }
                }
                f*=3;
                unit=(f/U)!=1;
                x=3*x-4+f/U;
                f%=U;
            }
        }
    }
    std::ostringstream s;
    s<<"chunk "<<a<<" "<<b<<" "<<issued<<" "<<total;
    for(auto c:n)s<<" "<<c;
    s<<" "<<work<<" "<<high<<" "<<big<<" "<<inputs<<" "<<outputs;
    std::cout<<s.str()<<std::endl;
    if(s.str()!=reference)throw std::runtime_error("independent record disagrees");
}
int main(int argc,char **argv){
    assert(argc==2 || (argc==3 && std::string(argv[2])=="--first-large"));
    std::ifstream input(argv[1]);
    tables();
    if(argc==3){
        std::string row;
        while(std::getline(input,row)){
            std::istringstream s(row);
            std::string label;
            s>>label;
            std::array<u,20> data{};
            for(auto& d:data)s>>d;
            assert(s && label=="chunk");
            if(data[17]){
                replay(data[0],row);
                std::cout<<"First large record agrees."<<std::endl;
                return 0;
            }
        }
        throw std::runtime_error("no large path");
    }
    u len=(q+width-1)/width;
    for(u i:std::array<u,4>{0,len-1,len/3,len/2}){
        std::string row;
        assert(std::getline(input,row));
        replay(i*width,row);
    }
    std::cout<<"Four independent records agree."<<std::endl;
}
