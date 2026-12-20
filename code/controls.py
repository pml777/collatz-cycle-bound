"""Small cycles for the sign and offset checks in the paper."""
q, h, K, W = 13, 8, 2, 32


def cut(D, j):
    F = 4*D*W
    lo, hi = F, 3*F
    target = F**q * 3**j
    while lo + 1 < hi:
        mid = (lo + hi)//2
        if mid**q <= target:
            lo = mid
        else:
            hi = mid
    return lo


def control(d, cycle):
    D, t = min(cycle), len(cycle)
    k = sum(x % 2 for x in cycle)
    for x, y in zip(cycle, cycle[1:] + cycle[:1]):
        if 2*y != (3*x+d if x % 2 else x):
            raise ValueError("not a cycle")
    b = [cut(D, j) for j in range(q)]
    gaps = []
    crossings = []
    for j in range(q):
        r, g = (j-h) % q, 3 if j < h else 1
        gap = 2*b[r] - g*b[j]
        m = gap//g
        gaps.append(3**K * gap - g*W*d)
        if m < 0:
            raise ValueError("negative margin")
        for level in range(K):
            R = 3**level
            for x in cycle:
                if W*(4*x+d) <= R*b[j] and R*b[r] < g*W*(2*x+d):
                    delta = R*b[j] - 4*W*x
                    if not (d*W <= delta < 2*d*W - R*m and
                            delta % (4*W) == R*b[j] % (4*W)):
                        raise ValueError("residue implication failed")
                    crossings.append((j, level, x, m, delta))
    # Every on-cycle crossing survives forever at or above D.
    if min(gaps) >= 0 and not crossings and t*h > q*k:
        raise ValueError("false exclusion")
    if d == -1:
        if crossings or not (t*h <= q*k and 2**t < 3**k):
            raise ValueError("sign control")
    elif d != 2**t-3**k or (1, 0, 19, 46, 214) not in crossings:
        raise ValueError("offset control")
    print("offset", d, "minimum", D, "period", t, "odd", k,
          "least high slack", min(gaps), "on-cycle crossings", len(crossings))


if __name__ == "__main__":
    control(-1, [5, 7, 10])
    control(-1, [17, 25, 37, 55, 82, 41, 61, 91, 136, 68, 34])
    control(5, [19, 31, 49, 76, 38])
