#!/usr/bin/env python3
"""Exact-integer evaluation of the finite converse (Theorem "Finite converse").

For h active identities, k mismatches, error exponent lam, statement bits m and a tag
alphabet of size R = 2^r, the theorem states that every scheme satisfies

    2^m <= h*(sum_{j<=b} C(R,j) + 16*sqrt(R))
           + 4 * sum_{d=1..k} B(h,d) * [ R * c^(1/s) * p_{d-1}^(1+1/s) ]^d

for all integers b, s >= 1 with b <= R and every rational c >= 1 with 31*c*b^s >= 32*sqrt(R),
where p_j is any number in (0,1] with Pr[Bin(h-j, p_j) >= k-j] >= 2^(1-lam) and B(h,d) is
the number of windows:  B(h,h) = 1,  B(h,d) = 1 + B(h-d,d) if 2d <= h,  B(h,d) = B(h,h-d)
otherwise.  If the right-hand side is below 2^m, tags of r bits are impossible.  Every
rounding below is upward, i.e. against the conclusion.  The right-hand side is computed
and compared with integers only; values printed with "~" are floating-point
approximations for display, and the closed form proposes its candidate in floating point
but excludes r with exact rational arithmetic.

The active identities are all identities except the L-1 endorsers: h = n - L + 1, because
corruptions may be decided after the tags are seen.  The script also evaluates the bound
for an adversary that fixes its f corruptions in advance, h = n - q + k, and, as a
regression test, the two integers of an earlier draft of the paper (cyclic windows,
h/gcd(h,d) of them).
Python 3 standard library only.
"""
from math import comb, gcd, isqrt, log2, sqrt
from fractions import Fraction
from functools import lru_cache

Q = 40                      # thresholds are multiples of 2^-Q
U = 1 << Q

def thresholds(h, k, lam):
    """p_j = v_j / U, the smallest multiple of 1/U with Pr[Bin(h-j, p) >= k-j] >= 2^(1-lam)."""
    out = []
    for j in range(k):
        n, t = h - j, k - j
        coef = [comb(n, i) for i in range(t, n + 1)]
        def ok(v):
            tail = sum(c * v**i * (U - v)**(n - i) for c, i in zip(coef, range(t, n + 1)))
            return (tail << (lam - 1)) >= U**n
        lo, hi = 0, U                      # ok(U) is true, ok(0) is false
        while hi - lo > 1:
            mid = (lo + hi) // 2
            if ok(mid): hi = mid
            else: lo = mid
        assert ok(hi) and not ok(hi - 1)
        out.append(hi)
    return out

def ceil_root(A, B, s):
    """Smallest integer z with z^s * B >= A (integers only)."""
    z = 1
    while z**s * B < A: z *= 2
    lo, hi = 0, z
    while hi - lo > 1:
        mid = (lo + hi) // 2
        if mid**s * B >= A: hi = mid
        else: lo = mid
    return hi

@lru_cache(maxsize=None)
def B(h, d):
    """Number of weighted windows of size d on h identities (see the counting lemma)."""
    assert 1 <= d <= h
    if d == h: return 1
    if 2 * d <= h: return 1 + B(h - d, d)
    return B(h, h - d)

def cyclic(h, d):
    return h // gcd(h, d)

def cap(h, k, m, r, b, s, cn, cd, vs, windows=B):
    """Right-hand side of the finite converse for r-bit tags and c = cn/cd, rounded up."""
    R = 1 << r
    assert 1 <= b <= R and cn >= cd >= 1
    assert (31 * cn * b**s)**2 >= (32 * cd)**2 * R            # 31 c b^s >= 32 sqrt(R)
    sqrtR = isqrt(R) + (0 if isqrt(R)**2 == R else 1)          # ceil(sqrt(R))
    total = h * (sum(comb(R, j) for j in range(1, b + 1)) + 16 * sqrtR)
    for d in range(1, k + 1):
        v = vs[d - 1]
        # [R c^(1/s) (v/U)^(1+1/s)]^d = ( R^(sd) cn^d v^((s+1)d) / (cd^d U^((s+1)d)) )^(1/s)
        num = R**(s * d) * cn**d * v**((s + 1) * d)
        den = cd**d * U**((s + 1) * d)
        total += 4 * windows(h, d) * ceil_root(num, den, s)
    return total

def log2_upper(x, q=1000):
    """A rational P/q with log2(x) <= P/q, from x^q <= 2^P (exact)."""
    P = (x**q).bit_length()
    if x**q == 1 << (P - 1): P -= 1
    return Fraction(P, q)

def closed_form_excludes(m, lam, k, r):
    """True if the first bound of the closed form rules out r-bit tags, checked exactly:
       its hypotheses N >= 2k(R + sqrt R) and m' > 0 hold, and (k+1) r < (sqrt(m') +
       sqrt(lam-1))^2, where m' = m - log2(8k^2) is replaced by a rational lower bound."""
    R = 1 << r
    sqrtR = isqrt(R) + (0 if isqrt(R)**2 == R else 1)
    if (1 << m) < 2 * k * (R + sqrtR): return False
    mlo = m - log2_upper(8 * k * k)
    if mlo <= 0: return False
    lp = Fraction(lam - 1)
    T = (k + 1) * r - mlo - lp            # need 2 sqrt(mlo * lp) > T
    return T < 0 or 4 * mlo * lp > T * T

def closed_form(m, lam, k):
    """Smallest integer r allowed by the closed form:  (k+1) r >= (sqrt(m') + sqrt(lam-1))^2
       with m' = m - log2(8k^2), and (k+1)(r+2) >= 2(m' + lam - 1) if lam - 1 >= m'."""
    a, bb = m - log2(8 * k * k), lam - 1
    need = (sqrt(a) + sqrt(bb))**2 / (k + 1)
    if bb >= a: need = max(need, 2 * (a + bb) / (k + 1) - 2)
    return int(need) + (0 if need == int(need) else 1), (sqrt(a) + sqrt(bb))**2

DRAFT3 = {  # right-hand sides of the earlier form (cyclic windows, c = 32/31, h = n - q + k)
 "A": 74287914100544262974020786340522166318376907068024634579169273308746188984596,
 "B": 66168515297442694710079795306580121305795843495714273268469483631835475166756,
}
if __name__ == "__main__":
    assert all(B(h, d) <= cyclic(h, d) for h in range(1, 201) for d in range(1, h + 1))
    print("B(h,d) <= h/gcd(h,d) for all 1 <= d <= h <= 200: True;  B(94,17) = %d, B(79,10) = %d" % (B(94, 17), B(79, 10)))
    for name, n, f, q, L, m, lam, r, b, s in (("A", 125, 31, 94, 32, 256, 167, 31, 8, 5),
                                              ("B", 94, 31, 63, 16, 256, 129, 47, 5, 10)):
        k = q - f - L + 1
        print(f"Example {name}: n={n} f={f} q={q} L={L}, k={k}, m={m}, lam={lam}")
        h = n - L + 1; vs = thresholds(h, k, lam)
        c = cap(h, k, m, r, b, s, 3, 2, vs)
        quoted = {"A": 528, "B": 567}[name]
        print(f"   adaptive corruptions, h={h}: r={r}, b={b}, s={s}, c=3/2:"
              f" right-hand side ~ {c / 2**m:.10f} * 2^{m}  -> r={r} excluded: {c < 2**m}  =>  r* >= {r + 1};"
              f" below 0.{quoted} * 2^{m} exactly: {1000 * c < quoted * 2**m}")
        h0 = n - q + k; vs0 = thresholds(h0, k, lam)
        c0 = cap(h0, k, m, r - 1, b, s, 32, 31, vs0)
        quoted0 = {"A": 133, "B": 208}[name]
        print(f"   corruptions fixed in advance, h={h0}: r={r - 1}, b={b}, s={s}, c=32/31:"
              f" right-hand side ~ {c0 / 2**m:.6f} * 2^{m}  -> r={r - 1} excluded: {c0 < 2**m}  =>  r* >= {r};"
              f" below 0.{quoted0} * 2^{m} exactly: {1000 * c0 < quoted0 * 2**m}")
        legacy = cap(h0, k, m, r - 1, b, s, 32, 31, vs0, windows=cyclic)
        print(f"   regression, cyclic windows: ~ {legacy / 2**m:.6f} * 2^{m};"
              f" equals the integer of the earlier draft: {legacy == DRAFT3[name]}")
        rc, phi = closed_form(m, lam, k)
        print(f"   closed form: (sqrt(m') + sqrt(lam-1))^2 ~ {phi:.1f}; r = {rc - 1} excluded exactly:"
              f" {closed_form_excludes(m, lam, k, rc - 1)}, hence r >= {rc}")
        assert c < 2**m and c0 < 2**m and 1000 * c < quoted * 2**m and 1000 * c0 < quoted0 * 2**m
        assert closed_form_excludes(m, lam, k, rc - 1)
