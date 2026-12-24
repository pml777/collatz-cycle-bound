"""Small exact checks for P. Levchenko's rotating grid after S. R. Bonam."""
from fractions import Fraction as F
from math import comb

Q, H = 18340740190704, 11571718688839
P, A = 9767196315401, 6162414764360
D, U, C = 2**71, 2**54, 2**240
SEED = 1766847064778490163910450044275982397557511151937206175850598025870558188


def require(ok, message):
    if not ok:
        raise ValueError(message)


def logarithm(z, terms=100):
    end = 2*terms+1
    lo = 2*sum(z**i/i for i in range(1, end, 2))
    return lo, lo + 2*z**end/(end*(1-z*z))


def high():
    # Keep the largest unshifted additive numerator for each odd count
    # among paths whose every nonempty prefix so far fails the shifted test.
    current = {0: 0}
    for s in range(1,92):
        new = {}
        for c, e in current.items():
            for j, b in ((c,e), (c+1, 3*e+2**(s-1))):
                p = 3**j
                if 129*(b+2*(p-2**s)) > 20*s*p:
                    new[j] = max(new.get(j, -1), b)
        if not new:
            return s
        current = new
    raise ValueError("uncovered word")


def check():
    require(Q*A-H*P == 1 and Q+H == 29912458879543, "row")
    lo2, hi2 = logarithm(F(1,3))
    lo3, hi3 = logarithm(F(1,2))
    require(P*hi2 < A*lo3, "upper neighbour")
    for offset in (0,1):
        a = SEED+offset
        low, high_log = logarithm(F(a-C,a+C), 6)
        require(Q*high_log < lo3 if not offset else Q*low > hi3, "seed")
    f = D*U
    w = hi3/(Q-hi3)
    eta = F(6*Q+1, C)
    t = 8191
    error = 0
    for i in range(4):
        error += comb(t,i)*min(1+f*eta, 3*f*w**i)
        eta = w*eta + F(4,C)
    error += 3*f*(t*w)**4/(24*(1-t*w))
    require(error < 3000000000, "cubic error")
    require(f*(lo2-F(H,Q)*hi3) > 26000000000, "grid margin")
    require(D > 2*(Q+2) and f*lo3/Q > error, "band")
    require(129*3**11*20000000000 >= 20*U, "high margin")
    require(high() == 91, "stopping horizon")
    print("Row 8 arithmetic, cubic error, neighbour and 91-step stopping rule verified.")


if __name__ == "__main__":
    check()
