"""Check a complete ordered transcript and the small rational calculations."""
from fractions import Fraction as Q
from hashlib import sha256
from pathlib import Path
import sys

ROWS = [
    (217976794617, 137528045312, 3,
     "08da97909a107a231301085b830a59a3b8c51de8d62b41f14fbd65449dd39032"),
    (1411629234715, 890638885193, 5,
     "8805e85639941affb1f5faf6faf15d2b67da8e3c99a03e6c0a3a0cd8d98e69f1"),
    (2605281674813, 1643749725074, 6,
     "176e4247768d02f9fe41d4dce003a80a5cdc471e0f05511be917d86bcc1b8544"),
]


def require(test, message):
    if not test:
        raise SystemExit(message)


def logarithm(t):
    s = 2 * sum(t**i / i for i in range(1, 200, 2))
    return s, s + 2 * t**201 / (201 * (1 - t*t))


def arithmetic():
    a, b = logarithm(Q(1, 3))
    c, d = logarithm(Q(1, 2))

    def bracket(pair, lower, upper):
        t, k = pair
        require(lower < t*a/k-d and t*b/k-c < upper, f"log bounds at {pair}")

    P, H = 1193652440098, 753110839881
    bracket((P, H), Q("-1.59e-25"), Q("-1.57e-25"))
    for q, h, _, _ in ROWS:
        require(q*H - h*P == 1, "determinant")
        bracket((q, h), 0, Q("6.54e-24"))
    require((ROWS[0][0]+P, ROWS[0][1]+H) == ROWS[1][:2], "ladder step")
    # Invert the positive bounds on 1/(3 E) for the classical comparison.
    bracket(ROWS[0][:2], 1/(3*Q("5.10126e22")), 1/(3*Q("5.10125e22")))
    bracket(ROWS[1][:2], 1/(3*Q("3.80765e23")), 1/(3*Q("3.80764e23")))
    bracket(ROWS[2][:2], 1/(3*Q("8.29256e23")), 1/(3*Q("8.29255e23")))
    require((ROWS[1][0]+P, ROWS[1][1]+H) == ROWS[2][:2], "next mediant")
    A = 114208327604, 72057431991
    B = 103768467013, 65470613321
    C = 10439860591, 6586818670
    require(C[0]*B[1] - B[0]*C[1] == 1, "comparison determinant")
    require(tuple(x+y for x, y in zip(B, C)) == A, "first mediant")
    require(tuple(x+y for x, y in zip(A, B)) == ROWS[0][:2], "second mediant")
    bracket(B, Q("-7.05e-23"), 0)
    bracket(C, Q(1, 3*2**68), Q("1.54e-21"))
    bracket(A, 0, Q(1, 3*2**71))
    bracket(tuple(x+y for x, y in zip(A, C)), Q(1, 3*2**71), Q("1.99e-22"))


def audit(row, path):
    q, h, K, digest = ROWS[row]
    data = path.read_bytes()
    records = [list(map(int, line.split())) for line in data.splitlines()]
    width = 2**29
    require(len(records) == (q+width-1)//width, "incomplete transcript")
    for i, record in enumerate(records):
        require(len(record) == 14 and min(record) >= 0, f"invalid chunk {i}")
        lo, hi = record[:2]
        require((lo, hi) == (i*width, min((i+1)*width, q)), f"coverage at {i}")
        require(not any(record[2+K:8]) and max(record[2:8]) <= hi-lo,
                f"counts at {i}")
        steps, longest, large, m, _, checksum = record[8:]
        count = sum(record[2:8])
        require(0 < longest <= 65536 and 0 < steps <= longest*count, f"deadline at {i}")
        require(large <= count and checksum < 2**64, f"diagnostics at {i}")
        require(0 < m < 16*2**52 and (m+1)*3**K >= 2**52, f"margin at {i}")
    # Rows 0 and 1 originally had five counts. Only a zero padding
    # field is omitted for comparison to their independent digests.
    def encode(lines):
        return b"".join((" ".join(map(str, r))+"\n").encode() for r in lines)
    require(encode(records) == data, "noncanonical transcript")
    canonical = encode(r[:7] + r[8:] for r in records) if K < 6 else data
    actual = sha256(canonical).hexdigest()
    require(actual == digest, "ordered digest mismatch")
    columns = list(zip(*records))
    # Each partition has ceil(q/8192) starts. The target starts include
    # the wrap at h. Neither h nor h-q is divisible by 8192 on these rows.
    require(h % 8192 and (h-q) % 8192 and
            sum(columns[12]) == 2*((q+8191)//8192), "piece count")
    counts = [sum(col) for col in columns[2:2+K]]
    print("row", row, "sha256", actual)
    print("positions", q, "chunks", len(records), "pieces", sum(columns[12]))
    print("by lift", *counts, "total", sum(counts))
    print("steps", sum(columns[8]), "maximum", max(columns[9]),
          "large", sum(columns[10]))
    print("least margin", min(columns[11]), "sum mod 2^64", sum(columns[13]) % 2**64)


if __name__ == "__main__":
    require(len(sys.argv) == 3 and sys.argv[1] in ("0", "1", "2"),
            "usage: python3 verify.py 0|1|2 transcript")
    arithmetic()
    audit(int(sys.argv[1]), Path(sys.argv[2]))
