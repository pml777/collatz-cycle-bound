// Q298 XF3. Certify upper bounds on sums of rises. No path generation.
// Build with g++ -O3 -std=c++17 ... -lgmpxx -lgmp. Invoked by the .py file.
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
static long blocks=0, splits=0;
static long addition=1;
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
bool cert(int type,int N,int E,int b,int j){
    ++blocks;
    int p=N-b+(585LL*j+999)/1000+1;
    int m=N+E-b-j+3;
    int w=min(m-p,60);
    assert(w>=2);
    U tol=U(1)<<(64-w);
    mpz_class v,mod=mpz_class(1)<<m;
    mpz_ui_pow_ui(v.get_mpz_t(),3,b+1);
    int inv=mpz_invert(v.get_mpz_t(),v.get_mpz_t(),mod.get_mpz_t());
    assert(inv);
    if(addition!=1){
        v*=addition;
        mpz_fdiv_r_2exp(v.get_mpz_t(),v.get_mpz_t(),m);
    }
    U v0=top(v,m);
    if(type==2){ // two consecutive shortcut minima
        // a-1>=m gives zero in the second term.
        for(int d=1;d<=m;d++)
            if(v0-top(v,m-d)+1<=tol+2) return false;
        return true;
    }
    if(type==1 || type==4){ // one constant descent, also two for type 4
        if(v0<=tol) return false; // a>m
        vector<mpz_class> powers;
        if(type==4){
            mpz_class t=v;
            for(int i=0;2*i<m;i++){
                powers.push_back(t);
                third(t,m);
            }
        }
        vector<U> sum(m+1,0);
        for(int d=0;2*d<m;d++){
            int last=d?(m-1)/d:m;
            for(int a=2;a<=last;a++){
                int k=m-a*d;
                sum[a]+=top(v,k)-top(v,k-a+1);
                U err=d+1;
                if(sum[a]+err<=tol+2*err) return false;
                if(type==4 && k>a){
                    // The next constant descent starts after u=d+1 falls.
                    const int u=d+1, rest=k-a;
                    if(sum[a]+top(powers[u],rest)+err+1<=tol+2*(err+1)) return false;
                    for(int e=2;e<=rest;e++){
                        U z=sum[a];
                        for(int i=0,pos=rest;pos>0;i++,pos-=e){
                            z+=top(powers[u+i],pos)-top(powers[u+i],pos-e+1);
                            U error=err+i+1;
                            if(z+error<=tol+2*error) return false;
                        }
                    }
                }
            }
            third(v,m);
        }
        return true;
    }
    assert(type==3 || type==5); // three or four consecutive shortcut minima
    // First check the case a+h>=m. V_h denotes 3^(-b-h-2).
    vector<U> left(m+2);
    for(int a=2;a<=m+1;a++){
        left[a]=v0-top(v,m-a+1);
        if(left[a]+1<=tol+2) return false;
    }
    // Store all the high words, resolving hash collisions by linear probing.
    int nbits=bits(m)+3;
    vector<int> seen(size_t(1)<<nbits,-1);
    vector<U> keys(seen.size());
    int sh=64-w;
    auto place=[&](U x,int h){
        x>>=sh;
        size_t i=(x*U(0x9e3779b97f4a7c15ULL))>>(64-nbits);
        while(seen[i]==h && keys[i]!=x) i=(i+1)&(seen.size()-1);
        keys[i]=x;
        return i;
    };
    vector<mpz_class> powers;
    for(int h=0;h+2<m;h++){
        third(v,m);
        if(type==5) powers.push_back(v);
        for(int d=h+3;d<=m;d++){
            U z=top(v,m-d);
            seen[place(z-tol,h)]=h; seen[place(z,h)]=h; seen[place(z+tol,h)]=h;
            seen[place(z+2*tol,h)]=h;
        }
        for(int a=2;a+h<m;a++){
            U z=left[a]+top(v,m-a-h);
            if(seen[place(z,h)]==h) return false;
        }
    }
    if(type==5){
        // The third shift vanishes outside a+h+e+l<m. Group h+l by p2.
        fill(seen.begin(),seen.end(),-1);
        for(int p2=0;p2+4<m;p2++){
            const auto& W=powers[p2+1];
            for(int d=p2+5;d<=m;d++){
                U z=top(W,m-d);
                seen[place(z-tol,p2)]=p2; seen[place(z,p2)]=p2;
                seen[place(z+tol,p2)]=p2; seen[place(z+2*tol,p2)]=p2;
            }
            for(int h=0;h<=p2;h++){
                const auto& V=powers[h];
                for(int a=2;a+p2+2<m;a++){
                    U base=left[a]+top(V,m-a-h);
                    for(int e=2;a+p2+e<m;e++){
                        U z=base-top(V,m-a-h-e+1)+top(W,m-a-p2-e);
                        if(seen[place(z,p2)]==p2) return false;
                    }
                }
            }
        }
    }
    return true;
}
bool piece(int type,int N,int E,int lo,int hi){
    if(cert(type,N,E,lo,hi-lo)) return true;
    if(lo==hi) return false;
    ++splits;
    int mid=(lo+hi)/2;
    return piece(type,N,E,lo,mid)&&piece(type,N,E,mid+1,hi);
}
bool row(int type,int N,int E){
    int width=type==5?4*bits(N)+4:(type>=3?2*bits(N)+10:bits(N)+12);
    int len=1+max(0LL,(E+1-width)*1000LL/1585);
    int first=E*1000LL/1585+1;
    if(type==3){
        first=E/5+1;
        // For r<first use r plus the two-rise bound at the next height.
        if(!row(2,N+(585*(first-1)+999)/1000,E-(first-1)-(585*(first-1)+999)/1000)) return false;
    }
    if(type==5){
        first=E/7+1;
        if(!row(3,N+(585*(first-1)+999)/1000,E-(first-1)-(585*(first-1)+999)/1000)) return false;
    }
    for(int lo=first;lo<=N;lo+=len)
        if(!piece(type,N,E,lo,min(lo+len-1,N))) return false;
    return true;
}
int main(int argc,char** argv){
    assert(argc==5);
    int type=stoi(argv[1]), N=stoi(argv[2]), E=stoi(argv[3]);
    addition=stol(argv[4]);
    assert(addition==1 || addition==5 || addition==-1);
    assert(type>=1 && type<=5 && 0<N && N<=17000000 && 0<E && E<=4000000);
    if(!row(type,N,E)){
        cerr<<"no certificate for "<<type<<" "<<N<<" "<<E<<endl;
        return 1;
    }
    cout<<"GRID "<<addition<<" "<<type<<" "<<N<<" "<<N+E<<" "<<blocks<<" "<<splits<<endl;
}
