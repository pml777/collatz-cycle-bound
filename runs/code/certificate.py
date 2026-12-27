"""Extract the six determinant witnesses and five arc lines used in Runs.lean."""
from fractions import Fraction
from pathlib import Path
import Q301_COVER_XF3 as grid
import Q303_CEILING_XF3 as full

FLOOR = 229
G = FLOOR - 1
STARTS = G // 2

if not __debug__:
    raise RuntimeError("Enable assertions")


def log_bounds(q, y, lo, hi):
    # log((1+y)/(1-y)) by its positive series and a geometric remainder
    s = sum(2 * y**(2*i+1) / (2*i+1) for i in range(270))
    rem = 2 * y**541 / (541 * (1-y*y))
    assert lo < q*s and q*(s+rem) < hi


def arc_bounds(b, rows):
    """Integer implementation of the displayed formulas, with outward rounding."""
    D = 2**96
    ceil = lambda x, y: -(-x//y)
    alpha = ceil(D * grid.h3, grid.l2)
    delta = 2*D - alpha - 2**31
    step = D//8
    Z = b*D
    H, P = [], []
    def up(z):
        return ceil(z*alpha, D)
    for i in range(G+1):
        H.append(max(Z, P[i-2]-step) if i >= 2 else Z)
        choices = [up(Z)]
        for d in (1, 2, 3):
            a = i-d-1
            if a < 0:
                continue
            bound = up(P[a]-d*step)
            if d <= 2:
                for n, s in rows[1 if d == 1 else 4]:
                    if D*n >= H[a]:
                        bound = min(bound, H[a] + (alpha-D)*s - d*step)
            choices.append(bound)
        P.append(max(P[-1] if P else 0, min(up(H[i]), max(choices))))
    A = [0, D//2**32]
    V = A.copy()
    B = []
    def total(p):
        return sum(H[p-2*i] for i in range(1, p//2+1))
    T = [total(p) for p in range(G+1)]
    for j in range(2, G+1):
        V.append(A[-1] + ceil(max(0, D**2-delta*A[-1]), 2*D))
        A.append(max(V[-1], D+up(V[-2])))
        start = Z + 2*j*D
        def split(p):
            l = j-p
            if not p:
                estimate = A[j]*start//D**2
            else:
                def part(T0, coeff, height):
                    prod = max(0, coeff*delta-D**2)*(height+2*l*D)
                    return ((start+T0)*D**2 + prod)//(delta*D**2)
                estimate = max(part(T[p], A[l], H[p]), part(T[p+1], V[l], P[p-1]))
            return estimate + 2*l + b + 2**32 + 2
        u = min(split(p) for p in [0, *range(64, min(j, 97))])
        B.append(max(u, B[-1] if B else 0))
    return B


def lean_table(b, values):
    print(f'def caps{b} : List Nat := [')
    for i in range(0, len(values), 6):
        print('  ' + ', '.join(map(str, values[i:i+6])) + (',' if i+6 < len(values) else ']'))


def certificate():
    log_bounds(grid.Q, Fraction(1, 3), grid.l2, grid.h2)
    log_bounds(grid.Q, Fraction(1, 2), grid.l3, grid.h3)
    for name,value in zip(('L','U','L3','U3'),(grid.l2,grid.h2,grid.l3,grid.h3)):
        print(name, value)
    small = [tuple(map(int,r.split()[1:4])) for r in
             full.BASE.with_suffix('.cert').read_text().splitlines() if r.startswith('R ')]
    large = [tuple(map(int,r.split()[:3])) for r in
             full.BASE.with_suffix('.rows').read_text().splitlines()]
    assert len(small)==46 and len(large)==34
    rows = {1:[], 4:[]}
    for t,n,e in small+large:
        assert t in (1,4) and 0<e<n
        rows[1].append((n,n+e))
        if t==4:
            rows[4].append((n,n+e))
    print("Applicable rows for one and two constant descents",len(rows[1]),len(rows[4]))
    heights = (70,81,81,81,81,200)
    tables = {b:arc_bounds(b,rows) for b in sorted(set(heights[1:]))}
    cuts = [4640282259296926456, 27444133206411171953, 77692117359936589403,
            205632218873398596256, 7941964418702608664581, 2**160]
    p, q, a, d = 1, 1, 2, 1
    for i, (cut, b, m) in enumerate(zip(cuts, heights, (1, 10, 6, 4, 1, 1))):
        while q+d < cut:
            lo, hi = grid.gap(q+d,p+a), full.upper_gap(q+d,p+a)
            if lo > 0:
                a, d = p+a, q+d
            else:
                assert hi < 0
                p, q = p+a, q+d
        assert a*q == p*d+1 and p*grid.h2 < q*grid.l3
        price = (2*(m-1)*2**(b-70) + 2*STARTS-2*(m-1)) * 2**(511-b)
        assert grid.gap(d, a) >= price
        print("cut p q a d", cut, p, q, a, d)
        if i:
            B = tables[b]
            base = B[0]
            slope = max((B[u]-base+u-1)//u for u in range(1,G+1-2*m))
            cap = m*base+(G-2*m)*slope
            expanded = [(kind,n,s-n) for kind in (1,4) for n,s in rows[kind]]
            assert cap == grid.capacity(expanded,G,b,m) < cuts[i-1]
            print("b marks base slope cap margin", b, m, base, slope, cap, cuts[i-1]-cap)

    for b, B in tables.items():
        lean_table(b, B)


if __name__ == '__main__':
    certificate()
