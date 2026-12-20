// An integer certificate for the rotating-cut inequality.
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <string_view>
#include <gmpxx.h>

using U = std::uint64_t;
using Wide = unsigned __int128;
using Z = __int128;
constexpr Wide D = Wide(1) << 71, F = Wide(1) << 125;
constexpr U W = U(1) << 52, block = 8192, span = U(1) << 29;
constexpr unsigned limit = 65536, jump = 12;
constexpr U power[] = {1, 3, 9, 27, 81, 243, 729};
struct Row { U q, h; unsigned K; const char *seed; };
constexpr Row rows[] = {
    {217976794617, 137528045312, 3,
     "1766847064787289313716944447676628225080522413450415828570008717337444372"},
    {1411629234715, 890638885193, 5,
     "1766847064779759393126774879283610802103658955537308274307072049129123079"},
    {2605281674813, 1643749725074, 6,
     "1766847064779129385258593127786162938468751752412763220316174582181123168"}
};

void check(bool ok, const char *what) {
    if (!ok) {
        std::cerr << "Failed: " << what << '\n';
        std::exit(EXIT_FAILURE);
    }
}

struct Stats {
    U count[6]{}, calls = 0, longest = 0, large = 0;
    U margin = 16*W, pieces = 0, sum = 0;
    void print(U begin, U end) const {
        std::cout << begin << ' ' << end;
        for (auto n : count) std::cout << ' ' << n;
        std::cout << ' ' << calls << ' ' << longest << ' ' << large
                  << ' ' << margin << ' ' << pieces << ' ' << sum << std::endl;
    }
};

// For n = 4096 y + a the image after 12 steps is mul[a] y + add[a].
struct Entry { unsigned mul, add; };
std::array<Entry, 1 << jump> table;
void prepare() {
    for (unsigned a = 0; a < table.size(); ++a) {
        unsigned n = a, p = 1;
        for (unsigned i = 0; i < jump; ++i) {
            if (n % 2) { p *= 3; n = 3*n+1; }
            n /= 2;
        }
        check(p < (1<<20) && n < (1<<20), "jump coefficients");
        table[a] = {p, n};
    }
}

unsigned finish(Wide n, unsigned t) {
    mpz_class v;
    mpz_import(v.get_mpz_t(), 1, 1, sizeof n, 0, 0, &n);
    while (mpz_sizeinbase(v.get_mpz_t(), 2) > 71) {
        check(t < limit, "descent deadline");
        if (mpz_odd_p(v.get_mpz_t())) v = 3*v+1;
        v >>= 1;
        ++t;
    }
    return t;
}

inline void descend(Wide n, Stats &s) {
    unsigned t = 0;
    while (n >= D) {
        if (n >= (Wide(1)<<120) || t > limit-jump) {
            s.large += n >= (Wide(1)<<120);
            t = finish(n, t);
            break;
        }
        const Entry e = table[U(n) % table.size()];
        n = (n >> jump)*e.mul + e.add;
        t += jump;
    }
    s.calls += t;
    s.longest = std::max<U>(s.longest, t);
}

// The four forward differences of a cut at a specified position.
using Poly = std::array<Wide, 4>;
U choose2(U n) { return n < 2 ? 0 : n*(n-1)/2; }
U choose3(U n) { return n < 3 ? 0 : n*(n-1)*(n-2)/6; }
Poly shift(Poly a, U n) {
    return {a[0]+n*a[1]+choose2(n)*a[2]+choose3(n)*a[3],
            a[1]+n*a[2]+choose2(n)*a[3], a[2]+n*a[3], a[3]};
}

struct Powers {
    std::array<mpz_class, 42> p;
    mpz_class diff;
    explicit Powers(const Row &r) {
        p[0] = r.seed;
        diff = p[0] - (mpz_class(1)<<240);
        check(diff > 0 && r.q < (U(1)<<p.size()), "seed or exponent");
        for (unsigned i = 1; i < p.size(); ++i)
            p[i] = p[i-1]*p[i-1] >> 240;
    }
    Poly coefficients(U d) const {
        mpz_class v = mpz_class(1)<<240;
        while (d) {
            v = v*p[std::countr_zero(d)] >> 240;
            d &= d-1;
        }
        Poly result{};
        for (unsigned i = 0; i < 4; ++i) {
            mpz_class c = v >> 115;
            check(mpz_sizeinbase(c.get_mpz_t(), 2) <= 128, "coefficient size");
            mpz_export(&result[i], nullptr, 1, sizeof(Wide), 0, 0, c.get_mpz_t());
            if (i < 3) v = v*diff >> 240;
        }
        check(result[0] >= F && result[0] < 3*F && result[1] > 0 &&
              result[1] < (Wide(1)<<92) && result[2] < (Wide(1)<<57) &&
              result[3] < (Wide(1)<<21), "coefficient bounds");
        return result;
    }
};

struct Cache {
    U base = block;
    Poly poly{};
    bool filled = false;
    Poly at(const Powers &powers, U j) {
        U d = j - j%block;
        if (!filled || d != base) {
            base = d;
            poly = powers.coefficients(d);
            filled = true;
        }
        return shift(poly, j-d);
    }
};

// Bound every gap in the common piece by taking all negative increments
// at its last position, all positive increments at its first.
U lower(const Poly &a, const Poly &b, U g, U last, unsigned K) {
    check(shift(a,last)[0] < 3*F && shift(b,last)[0] < 3*F, "cut band");
    check(a[0] <= ~Wide(0)/g && 2*b[0] >= g*a[0], "gap sign");
    Wide gap = 2*b[0]-g*a[0];
    check(gap < 16*W, "gap size");
    const U weight[] = {1, last, choose2(last), choose3(last)};
    Z G = Z(gap);
    for (unsigned i = 1; i < 4; ++i)
        G += std::min<Z>(0, 2*Z(b[i])-g*Z(a[i]))*weight[i];
    check(G*power[K] >= Z(g*W), "high lifts");
    return U(G)/g;
}

template<unsigned K>
void low_lifts(Poly a, U length, U m, Stats &s) {
    for (U j = 0; j < length; ++j) {
        const U f = U(a[0]) % (4*W);
        for (unsigned k = 0; k < K; ++k) {
            const U r = power[k], rf = r*f, z = rf % (4*W);
            if (z >= W && z+r*m <= 2*W) {
                Wide x = r*(a[0] >> 54) + (rf >> 54);
                check(x >= D && x < power[K]*D, "label range");
                ++s.count[k];
                s.sum += U(x); // modulo 2^64
                descend(x, s);
            }
        }
        for (unsigned i = 0; i < 3; ++i) a[i] += a[i+1];
    }
}

Stats scan(const Row &r, const Powers &p, U first, U end) {
    Stats s;
    Cache source, target;
    for (U j = first; j < end;) {
        const U g = j < r.h ? 3 : 1;
        const U other = (j+r.q-r.h) % r.q;
        const U length = std::min({end-j, r.q-other, block-j%block, block-other%block});
        const Poly a = source.at(p,j), b = target.at(p,other);
        const U m = lower(a,b,g,length-1,r.K);
        ++s.pieces;
        s.margin = std::min(s.margin,m);
        if (r.K == 3) low_lifts<3>(a,length,m,s);
        else if (r.K == 5) low_lifts<5>(a,length,m,s);
        else low_lifts<6>(a,length,m,s);
        j += length;
    }
    return s;
}

int main(int argc, char **argv) {
    check(argc == 2 && (std::string_view(argv[1]) == "0" ||
                        std::string_view(argv[1]) == "1" ||
                        std::string_view(argv[1]) == "2"), "usage: sweep 0|1|2");
    const Row &r = rows[argv[1][0]-'0'];
    const Powers p(r);
    prepare();
    #pragma omp parallel for schedule(dynamic,1) ordered
    for (U lo = 0; lo < r.q; lo += span) {
        const U hi = std::min(lo+span,r.q);
        Stats s = scan(r,p,lo,hi);
        #pragma omp ordered
        s.print(lo,hi);
    }
    check(bool(std::cout), "output");
}
