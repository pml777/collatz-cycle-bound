// Q298 section 10. Type 1 of (3) with batched division by 3.
// The driver prepends the functions above main from Q298_RUN_BOUND_XF3.cpp.
using W = __uint128_t;
static_assert(sizeof(unsigned long)==8 && sizeof(mp_limb_t)==8);
static U powers3[41];
static U reciprocal=1;
static long long divisions, windows, exact_words;
static int max_precision;

// Floor the top 128 bits before multiplying, then take the upper word.
// Compared with the exact top word the integer loss is 0 or 1 modulo 2^64.
inline U high_product(const mpz_class& v,int h,U p){
    if(h<=0) return 0;
    return top(v,h)*p+U((W(top(v,h-64))*p)>>64);
}

// Recover the quotient one low limb at a time, keeping at least h bits.
void jump(mpz_class& v,int h){
    const U f=powers3[40];
    int n=(h+63)/64, old=mpz_size(v.get_mpz_t());
    mp_limb_t* p=mpz_limbs_modify(v.get_mpz_t(),n);
    if(old<n) fill(p+old,p+n,0);
    U carry=0;
    for(int i=0;i<n;++i){
        U digit=(p[i]-carry)*reciprocal;
        W z=W(digit)*f+carry;
        assert(U(z)==p[i]);
        carry=U(z>>64);
        p[i]=digit;
    }
    mpz_limbs_finish(v.get_mpz_t(),n);
    ++divisions;
}
bool fast(int N,int E,int b,int J,bool verify){
    ++blocks;
    int p=N-b+(585LL*J+999)/1000+1;
    int m=N+E-b-J+3;
    int w=min(m-p,60);
    assert(w>=2);
    U tol=U(1)<<(64-w);
    max_precision=max(max_precision,m);
    mpz_class v,mod=mpz_class(1)<<m;
    mpz_ui_pow_ui(v.get_mpz_t(),3,b+40);
    int ok=mpz_invert(v.get_mpz_t(),v.get_mpz_t(),mod.get_mpz_t());
    assert(ok);
    v*=addition;
    mpz_fdiv_r_2exp(v.get_mpz_t(),v.get_mpz_t(),m);
    vector<U> sum(m+1,0);
    for(int q=0;2*q<m;q+=40){
        if(q) jump(v,m-2*q);
        for(int d=q;d<q+40 && 2*d<m;++d){
            U mul=powers3[q+39-d];
            mpz_class check;
            if(verify){
                mpz_ui_pow_ui(check.get_mpz_t(),3,b+1+d);
                ok=mpz_invert(check.get_mpz_t(),check.get_mpz_t(),mod.get_mpz_t());
                assert(ok);
                check*=addition;
                mpz_fdiv_r_2exp(check.get_mpz_t(),check.get_mpz_t(),m);
                mpz_class diff=v*mul-check;
                assert(mpz_divisible_2exp_p(diff.get_mpz_t(),m-2*q));
            }
            // For a>m at d=0 the second word and all subsequent terms vanish.
            int last=d?(m-1)/d:m+1;
            windows+=last-1;
            const U err=2*U(d+1);
            for(int a=2;a<=last;++a){
                int h=m-a*d;
                U pos=high_product(v,h,mul);
                U neg=high_product(v,h-a+1,mul);
                if(verify){
                    assert(top(check,h)-pos<=1);
                    assert(top(check,h-a+1)-neg<=1);
                    exact_words+=2;
                }
                U value=d?(sum[a]+=pos-neg):pos-neg;
                if(!d && a<=m) sum[a]=value;
                if(value+err<=tol+2*err) return false;
            }
        }
    }
    return true;
}
bool series(int N,int E,bool verify){
    int len=1+max(0LL,(E-64)*1000LL/1585);
    int first=E*1000LL/1585+1;
    for(int lo=first;lo<=N;lo+=len){
        int J=min(len-1,N-lo);
        if(!fast(N,E,lo,J,verify)) return false;
    }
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
        assert(series(8,8,true));
        assert(series(1024,180,true));
        assert(row(1,1024,180));
        assert(!series(80,4,true));
        assert(!row(1,80,4));
        cout<<"WORD CHECK "<<c<<" cumulative "<<exact_words<<" hit and miss PASS"<<endl;
    }
    addition=1;
    int N,E;
    while(cin>>N>>E){
        assert(N>=100 && N<=5000000 && 100<E && E<N);
        divisions=windows=0;
        blocks=max_precision=0;
        cout<<"CHECK "<<N<<" "<<E<<endl;
        if(!series(N,E,false)) return 1;
        cout<<"BOUND "<<N<<" "<<N+E<<" "<<blocks<<" "<<max_precision<<" "<<divisions<<" "<<windows<<endl;
    }
}
