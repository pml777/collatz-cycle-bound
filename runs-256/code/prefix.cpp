// Shift X=(x+1)/2.
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <cassert>
#include <algorithm>
#include <gmpxx.h>
using namespace std;
using U = __uint128_t;
struct Test {
    int B,end,cut[260]{},maxk=0;
    U pw[90],inv[90];
    uint64_t nodes=0,singles=0,stops[260]{},survive=0,limit;
    int v2(U v){
        assert(v);
        return (uint64_t)v ? __builtin_ctzll((uint64_t)v) : 64+__builtin_ctzll((uint64_t)(v>>64));
    }
    void hit(int k,int p){
        if(!survive) cerr<<"HIT k="<<k<<" p="<<p<<endl;
        ++survive;
    }
    void exact(U y,int k,int last,int p) {
        ++singles;
        for(;;){
            maxk=max(maxk,k);
            assert(k<1000 && p<=end+1 && y>0);
            if(last>1){
                if(cut[p]>=128 || y<=(U(1)<<cut[p])){++stops[p];return;}
                if(p>=end){hit(k,p);return;}
            }
            if(y>>126){
                mpz_class z=(uint64_t)(y>>64);
                z=(z<<64)+(uint64_t)y;
                for(;;){
                    z=3*z-1;
                    int a=1+mpz_scan1(z.get_mpz_t(),0);
                    z=(z+(mpz_class(1)<<(a-1)))>>a;
                    ++k;p+=a!=last;last=a;
                    maxk=max(maxk,k);
                    assert(k<1000 && p<=end+1);
                    if(a>1){
                        if(z<=(mpz_class(1)<<cut[p])){++stops[p];return;}
                        if(p>=end){hit(k,p);return;}
                    }
                }
            }
            U w=3*y-1;
            int a=1+v2(w);
            y=((w>>(a-1))+1)>>1;
            p+=a!=last;last=a;++k;
        }
    }
    void visit(U y,int k,int R,int last,int p){
        if(++nodes>limit){cout<<"LIMIT "<<nodes<<endl;exit(2);}
        assert(R>0 && k+R<=B && p<=end && y>0);
        // d is the unknown coefficient in X=y+3^k d, 0<=d<2^R.
        U w=3*y-1, v=(-w)*inv[k+1];
        int H=1000*R+1585*(k+1);
        int q0=p+(last!=1);
        // Any branch beginning with a rise must complete enough rises to
        // clear the compulsory height even after the first following fall.
        int need=1000*cut[q0+1]+415-1000*R-1585*k;
        int s=min(R,max(1,need/585+1));
        U low=(-y*inv[k])&((U(1)<<s)-1);
        U after=((y+pw[k]*low)>>s)*pw[s];
        if(s==R) exact(after,k+s,1,q0);
        else visit(after,k+s,R-s,1,q0);
        if(k==0)return;
        for(int a=2;a<=R;++a){
            int q=p+(last!=a);
            if(a>1 && H-1000*a<=1000*cut[q]){
                ++stops[q];
                if(a>=last)return; // larger exponents lose more and cannot cost less
                continue;
            }
            U bit=U(1)<<(a-1);
            U d=(v&(bit-1))|(bit&~v);
            U next=(w+pw[k+1]*d+bit)>>a;
            if(a==R) exact(next,k+1,a,q);
            else visit(next,k+1,R-a,a,q);

        }
        // Exactly one d has a>R. Recover the actual a and loss, without truncating.
        U t=w+pw[k+1]*(v&((U(1)<<R)-1));
        int a=1+v2(t);
        assert(a>R);
        exact(((t>>(a-1))+1)>>1,k+1,a,p+(a!=last));
    }
    void run(){
        assert(4<=B && B<=77 && end>=3 && end<255 && 1000*cut[end]>1585*B);
        for(int p=0;p<=end;p++)assert(p==0 || cut[p]>=cut[p-1]);
        cut[end+1]=cut[end];
        U v=1;for(int i=0;i<7;++i)v*=2-3*v;
        pw[0]=inv[0]=1;
        for(int i=1;i<=B;++i){
            pw[i]=3*pw[i-1];inv[i]=v*inv[i-1];assert(pw[i]*inv[i]==1);
        }
        visit(1,0,B,0,0);
        cout<<"B "<<B<<" cuts";
        for(int i=2;i<=end;i++)cout<<" "<<cut[i];
        cout<<" nodes "<<nodes<<" exact "<<singles<<" max_k "<<maxk<<" stops";
        for(int i=2;i<=end+1;i++)cout<<" "<<stops[i];
        cout<<" survived "<<survive<<endl;
    }
};
int main(){
    Test t;
    if(!(cin>>t.B>>t.end>>t.limit))return 1;
    for(int p=2;p<=t.end;p++)if(!(cin>>t.cut[p]))return 1;
    t.run();
}

