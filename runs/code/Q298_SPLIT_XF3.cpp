// Section 11. The Python driver prepends both earlier sources up to main.
// The low limb omitted before multiplication costs <1 unit of the last place.
inline W high128(const mpz_class& v,int h,U p){
    W t=(W(top(v,h))<<64)+top(v,h-64);
    return t*p+U((W(top(v,h-128))*p)>>64);
}
struct Table {
    static constexpr U low=(U(1)<<60)-1;
    vector<U> cells;
    U mask;
    int shift;
    Table(int m,int w):cells(size_t(1)<<bits(2*m*bits(m)),~U(0)),
                       mask(cells.size()-1),shift(64-w){}
    U index(U key) const {
        U i=((key^(key>>29))*0xd1342543de82ef95ULL)&mask;
        while(cells[i]!=~U(0) && (cells[i]&low)!=key) i=(i+1)&mask;
        return i;
    }
    void add(U x,int a){
        U key=x>>shift;
        U &slot=cells[index(key)];
        if(slot==~U(0)) slot=key;
        slot|=U(1)<<(60+min(a-2,2));
    }
    bool has(U x,int a) const {
        U key=x>>shift;
        U slot=cells[index(key)];
        if(slot==~U(0)) return false;
        // A second run of the same exponent is covered by the one-run test.
        return a>3 || (slot>>60)!=(U(1)<<(a-2));
    }
};
static long long lookups, exact_sums;

// Independently evaluate both run polynomials for the small controls.
void compare_sum(W trial,int a,int u,int m,int b,bool left){
    int l=left?a*u:0;
    mpz_class mod=mpz_class(1)<<(m+l),three,inv;
    mpz_ui_pow_ui(three.get_mpz_t(),3,b+(left?0:u));
    int ok=mpz_invert(inv.get_mpz_t(),three.get_mpz_t(),mod.get_mpz_t());
    assert(ok);
    mpz_class numerator=(mpz_class(1)<<(a*u));
    mpz_ui_pow_ui(three.get_mpz_t(),3,u);
    numerator=(numerator-three)/((mpz_class(1)<<a)-3);
    mpz_class y=addition*inv*numerator*(1-(mpz_class(1)<<(a-1)));
    mpz_fdiv_r_2exp(y.get_mpz_t(),y.get_mpz_t(),m+l);
    W good=(W(top(y,m+l))<<64)+top(y,m+l-64);
    assert(good-trial<=2*W(u) || trial-good<=2*W(u));
    ++exact_sums;
}

bool meet(int N,int E,int b,int J,bool verify){
    ++blocks;
    const int p=N-b+(585LL*J+999)/1000+1, m=N+E-b-J+3;
    const int w=min(m-p,60);
    assert(w>=2 && m<=2000000);
    const U tol=U(1)<<(64-w);
    max_precision=max(max_precision,m);
    Table right(m,w);
    vector<W> sums(m+2,0);
    mpz_class v,mod=mpz_class(1)<<m;
    mpz_ui_pow_ui(v.get_mpz_t(),3,b+40);
    int ok=mpz_invert(v.get_mpz_t(),v.get_mpz_t(),mod.get_mpz_t());
    assert(ok);
    v*=addition;
    mpz_fdiv_r_2exp(v.get_mpz_t(),v.get_mpz_t(),m);
    for(int q=0;2*q<m;q+=40){
        if(q) jump(v,m-2*q);
        for(int d=q;d<q+40 && 2*d<m;++d){
            int last=d?(m-1)/d:m+1;
            U mul=powers3[q+39-d];
            windows+=last-1;
            for(int a=2;a<=last;++a){
                int h=m-a*d;
                sums[a]+=high128(v,h,mul)-high128(v,h-a+1,mul);
                if(verify) compare_sum(sums[a],a,d+1,m,b,false);
                U r=U(sums[a]>>64);
                if(r+2<=tol) return false; // also covers a single long run
                right.add(r,a);
            }
        }
    }
    // At the junction, multiply by 3^u and shift the denominator by a*u.
    // Left powers now ascend, independent of the second run.
    fill(sums.begin(),sums.end(),0);
    mod<<=m;
    mpz_ui_pow_ui(v.get_mpz_t(),3,b);
    ok=mpz_invert(v.get_mpz_t(),v.get_mpz_t(),mod.get_mpz_t());
    assert(ok);
    v*=addition;
    mpz_fdiv_r_2exp(v.get_mpz_t(),v.get_mpz_t(),2*m);
    for(int q=0;2*(q+1)<m;q+=40){
        if(q){
            v*=powers3[40];
            mpz_fdiv_r_2exp(v.get_mpz_t(),v.get_mpz_t(),2*m);
        }
        for(int u=q+1;u<=q+40 && 2*u<m;++u){
            U mul=powers3[u-1-q];
            int last=(m-1)/u;
            lookups+=last-1;
            for(int a=2;a<=last;++a){
                int h=m+a*u;
                sums[a]+=high128(v,h,mul)-high128(v,h-a+1,mul);
                if(verify) compare_sum(sums[a],a,u,m,b,true);
                U start=0-U(sums[a]>>64)-2;
                if(right.has(start,a) || right.has(start+tol,a)) return false;
            }
        }
    }
    return true;
}
bool cover(int N,int E,bool verify){
    int len=1+max(0LL,(E-64)*1000LL/1585);
    for(int lo=E*1000LL/1585+1;lo<=N;lo+=len)
        if(!meet(N,E,lo,min(len-1,N-lo),verify)) return false;
    return true;
}

int main(){
    powers3[0]=1;
    for(int i=1;i<=40;i++) powers3[i]=powers3[i-1]*3;
    assert(W(powers3[39])*3==powers3[40]);
    for(int i=0;i<6;++i) reciprocal*=2-reciprocal*powers3[40];
    assert(reciprocal*powers3[40]==1);
    for(long c:{1,5,-1}){
        addition=c;
        for(auto pair: {make_pair(8,12),make_pair(192,97),make_pair(512,165)}){
            assert(cover(pair.first,pair.second,true));
            assert(row(4,pair.first,pair.second));
        }
        assert(!cover(80,4,true) && !row(4,80,4));
        cout<<"COMPARE "<<c<<" cumulative "<<exact_sums<<" PASS"<<endl;
    }
    addition=1;
    int i,N,E;
    while(cin>>i>>N>>E){
        assert((i==1 || i==4) && 0<N && N<=1000000 && 0<E && E<N);
        divisions=windows=lookups=0;
        blocks=max_precision=0;
        cout<<"CHECK "<<i<<" "<<N<<" "<<E<<endl;
        if(!(i==1?series(N,E,false):cover(N,E,false))) return 1;
        cout<<"BOUND "<<i<<" "<<N<<" "<<N+E<<" "<<blocks<<" "<<max_precision
            <<" "<<windows<<" "<<lookups<<endl;
    }
}
