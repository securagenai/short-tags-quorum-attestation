#!/usr/bin/env python3
"""Numbers quoted in the paper (except the finite converse, which is in finite_converse.py).
Results are referred to by name, not by number.  Exponents printed with "~" are floating-
point approximations for information only; every inequality that the paper quotes is
verified at the end of the output with exact integer or rational arithmetic.
Python 3 standard library only."""
from math import comb, log2
from fractions import Fraction

def upper_bits(n, k, D, s):
    """-log2 of the soundness bound  C(n,k) * ((D-1)/2^s)^(k-D)  of the Reed-Solomon scheme.
       With n replaced by n-L+1 this is the sharper count."""
    return s*(k-D) - log2(comb(n, k)) - (k-D)*log2(D-1)

def binom_tail(N, p, t):
    """Pr[Bin(N,p) >= t] exactly (Fraction)."""
    return sum(Fraction(comb(N, j)) * p**j * (1-p)**(N-j) for j in range(t, N+1))

def attack_bits(n, L, k, D, s, free):
    """-log2 of the success probability of the interpolation attack. All identities except
       the L-1 endorsers may draw (corruptions are decided afterwards); `free` prefix draws
       are free and k - free of the remaining ones must hit."""
    N = n - L + 1 - free
    return N, k - free, -log2(binom_tail(N, Fraction(D-1, 2**s), k - free))

def min_tag_rs(n, k, m, lam, h=None):
    """Smallest r = s + w for which the bound C(h,k)((D-1)/2^s)^(k-D) certifies error <= 2^-lam,
       over all integers D, s, w with 2 <= D < k, D*w >= m, n*2^s <= 2^w.  h = n is the
       machine-checked corollary, h = n-L+1 the sharper count.  Integers only: for each D
       the least admissible s is found (it exists because k - D >= 1), w is the least width
       with D*w >= m and n*2^s <= 2^w, and ceil(log2 n) = (n-1).bit_length()."""
    best = None; h = n if h is None else h
    for D in range(2, k):
        s = 1
        while comb(h, k) * (D-1)**(k-D) * 2**lam > 2**(s*(k-D)): s += 1
        w = max(-(-m // D), s + (n - 1).bit_length())
        assert n * 2**s <= 2**w and D*w >= m
        if best is None or s + w < best[0]: best = (s + w, D, s, w)
    return best

EXAMPLES = (("A", 125, 31, 94, 32, 256, 11, 16, 24, 167, 10),     # last entry: free draws of the attack
            ("B",  94, 31, 63, 16, 256,  8, 24, 32, 129,  8))

for name, n, f, q, L, m, D, s, w, lam, free in EXAMPLES:
    k = q - f - L + 1
    print(f"== Example {name}: n={n} f={f} q={q} L={L} m={m}; D={D} s={s} w={w}")
    print(f" k = {k}, tag bits r = {s+w}, D*w = {D*w} (statements {'padded' if D*w > m else 'not padded'}),"
          f" n*2^s <= 2^w: {n * 2**s <= 2**w}")
    print(f" C({n},{k}) = {comb(n, k)}")
    print(" soundness bound, machine-checked form with C(n,k): error ~ 2^-%.4f  (target 2^-%d)" % (upper_bits(n, k, D, s), lam))
    print(" sharper count with C(n-L+1,k) = C(%d,%d): error ~ 2^-%.4f" % (n-L+1, k, upper_bits(n-L+1, k, D, s)))
    N, need, bits = attack_bits(n, L, k, D, s, free)
    print(f" interpolation attack: {free} free draws, {need} of the remaining {N} must hit:"
          f" error ~ 2^-{bits:.2f}")
    print(" deterministic tags: r >= m - log2(n/(n-k+1)) ~ %.3f; r = %d excluded exactly (n < 2(n-k+1)): %s, hence r >= %d"
          % (m + log2((n-k+1)/n), m - 1, n < 2*(n-k+1), m))
    t = 2*q - n - f
    print(f" honest intersection t = 2q-n-f = {t}; D = ceil(m/w): {D == -(-m // w)};"
          f" unique claim: {'yes (t >= D)' if t >= D else 'no (t*w < m)'};"
          f" any scheme: conflicts unavoidable unless r*t >= m, i.e. r >= {-(-m // t) if t > 0 else 'inf'}")

print("== smallest tag length certified for the Reed-Solomon scheme (r, D, s, w)")
for name, n, f, q, L, m, D, s, w, lam, free in EXAMPLES:
    k = q - f - L + 1
    a = min_tag_rs(n, k, m, lam); b = min_tag_rs(n, k, m, lam, n - L + 1)
    print(f"  Example {name} (lam={lam}): with C(n,k): {a};  with the sharper count: {b},"
          f" error ~ 2^-{upper_bits(n-L+1, k, b[1], b[2]):.4f}, unique claim: {2*q-n-f >= b[1]}")

print("== n = 3f+1 with a quorum larger than n-f: n=94 f=31 q=67 L=20, code of Example B")
n, f, q, L, D, s, w = 94, 31, 67, 20, 8, 24, 32
k = q - f - L + 1
print(f"  n = 3f+1: {n == 3*f+1}; k = {k}; 2q-n-f = {2*q-n-f} >= D = {D}: {2*q-n-f >= D};"
      f" q > n-f: {q} > {n-f}; soundness bound ~ 2^-{upper_bits(n, k, D, s):.4f}")

print("== Winternitz chain counts (base 16, 32-byte chain values) and per-signer bytes")
for bits, coin in ((256, 0), (56, 3), (40, 2), (39, 2)):
    a = -(-bits // 4); cs = ((15*a).bit_length() - 1) // 4 + 1      # floor(log16(15a)) + 1
    print("  %3d-bit input: %d+%d=%d chains, %d bytes of chain values; with a 20-node path and a %d-byte coin: %d bytes"
          % (bits, a, cs, a+cs, 32*(a+cs), coin, 32*(a+cs) + 640 + coin))

print("== random-code variant (s=w=20, D=13, a=123, J=83, n=125, k=32, m=256)")
N = 2**256
A = 125*comb(N, 2)*comb(2**20, 124); B = comb(125, 13)*comb(N, 84)*2**520; C = comb(125, 32)*83*123**19
print("  delta_pair < 2^-170:", (A << 170) < 2**2480, "| delta_list < 2^-179:", (B << 179) < 2**21840,
      "| conditional < 2^-142:", (C << 142) < 2**380)
E = 21840; total = (A << (E-2480)) + B + (C << (E-380)); print("  total < 2^-142:", (total << 142) < 2**E)

print("== exact checks of the inequalities quoted in the paper (tenths of an exponent: 10th powers)")
def below(num, den, t10):
    """num/den < 2^(-t10/10), exactly."""
    return num**10 * 2**t10 < den**10
def above(num, den, t10):
    """num/den > 2^(-t10/10), exactly."""
    return num**10 * 2**t10 > den**10
def rs_bound(h, k, D, s):
    """C(h,k) ((D-1)/2^s)^(k-D) as numerator and denominator."""
    return comb(h, k) * (D-1)**(k-D), 2**(s*(k-D))
checks = []
for name, n, f, q, L, m, D, s, w, lam, free in EXAMPLES:
    k = q - f - L + 1
    t_cor = {"A": 1672, "B": 1298}[name]; t_sharp = {"A": 1827, "B": 1345}[name]
    t_att = {"A": 2130, "B": 1550}[name]
    checks.append((f"Example {name}, soundness bound (C(n,k)) < 2^-{lam}", below(*rs_bound(n, k, D, s), 10*lam)))
    checks.append((f"Example {name}, soundness bound (C(n,k)) < 2^-{t_cor/10}", below(*rs_bound(n, k, D, s), t_cor)))
    checks.append((f"Example {name}, sharper count < 2^-{t_sharp/10}", below(*rs_bound(n-L+1, k, D, s), t_sharp)))
    tail = binom_tail(n - L + 1 - free, Fraction(D-1, 2**s), k - free)
    checks.append((f"Example {name}, interpolation attack > 2^-{t_att//10}", above(tail.numerator, tail.denominator, t_att)))
checks.append(("Example A with 39-bit tags (D=12, s=16, w=23), sharper count < 2^-167.3",
               below(*rs_bound(94, 32, 12, 16), 1673)))
for label, ok in checks:
    print(f"  {label}: {ok}")
assert all(ok for _, ok in checks)
