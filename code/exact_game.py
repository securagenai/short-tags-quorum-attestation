#!/usr/bin/env python3
"""Exact value of the adaptive tag game on tiny instances (optimal adversary, by dynamic programming).
   Lines over GF(p) (D = 2, a = 1); identity i owns the S points iS .. iS+S-1; q = n, f = 0.

   Part 1 (solve): L = 1, hence k = n: every draw must be a compatible mismatch of one claim.
   State: set of identities still to draw, set W of claims still compatible with all tags and
   different from all inputs so far.  The soundness theorem gives  C(n,n) * (1/2)^(n-2).

   Part 2 (floor_game): a support floor L >= 1, hence k = n - L + 1.  All n identities are in
   the certificate, every tag must be compatible with the claim y, and fewer than L
   identities may have drawn on y itself.  The sharper count gives
   C(n-L+1, k) * (1/S)^(k-2) = (1/S)^(k-2), while the bound with C(n,k) exceeds one."""
from functools import lru_cache
import sys
sys.setrecursionlimit(100000)

def solve(p, n):
    N = p*p
    ev = lambda x, a: (x % p + (x // p) * a) % p
    # mask[a][v] = bitmask of claims y with y(a) = v
    mask = [[sum(1 << y for y in range(N) if ev(y, a) == v) for v in range(p)] for a in range(2*n)]
    @lru_cache(maxsize=None)
    def value(I, W):
        if W == 0: return 0
        if I == 0: return 1
        best = 0
        for i in range(n):
            if not (I >> i) & 1: continue
            for x in range(N):
                V = W & ~(1 << x)
                s = sum(value(I ^ (1 << i), V & mask[a][ev(x, a)]) for a in (2*i, 2*i+1))
                if s > best: best = s
        return best
    return value((1 << n) - 1, (1 << N) - 1), 2**n

def floor_game(p, n, S, L):
    """Number of winning coin sequences (out of S^n) of an optimal adversary."""
    assert n * S <= p
    stm = [(c0, c1) for c0 in range(p) for c1 in range(p)]
    val = [[(c0 + c1 * a) % p for a in range(n * S)] for (c0, c1) in stm]
    @lru_cache(maxsize=None)
    def f(rem, alive):                 # alive: claims compatible so far, with their endorsers
        if not alive: return 0
        if not rem: return 1
        best = 0
        for i in rem:
            rest = rem - {i}
            for x in range(len(stm)):
                tot = 0
                for u in range(S):
                    a = i * S + u; v = val[x][a]; new = []
                    for (y, e) in alive:
                        if val[y][a] != v: continue
                        e2 = e + (1 if y == x else 0)
                        if e2 < L: new.append((y, e2))
                    tot += f(rest, frozenset(new))
                if tot > best: best = tot
        return best
    ids = frozenset(range(n)); best = 0
    for i in ids:                      # first statement: the zero polynomial, by translation symmetry
        tot = 0
        for u in range(S):
            a = i * S + u
            new = frozenset((y, 1 if y == 0 else 0) for y in range(len(stm))
                            if val[y][a] == 0 and (y != 0 or L > 1))
            tot += f(ids - {i}, new)
        best = max(best, tot)
    return best

for p, n in ((7, 3), (11, 4)):
    win, total = solve(p, n)
    print(f"GF({p}), n=k={n}: optimal adversary wins {win}/{total} coin sequences;"
          f" soundness bound = {total // 2**(n-2)}/{total}")

from math import comb
for (p, n, S, L) in ((11, 4, 2, 1), (11, 4, 2, 2), (11, 4, 2, 3), (13, 4, 3, 2), (11, 5, 2, 2), (11, 5, 2, 3)):
    k = n - L + 1; total = S**n
    print(f"GF({p}), n={n}, S={S}, L={L}, k={k}: optimal adversary wins {floor_game(p, n, S, L)}/{total};"
          f" sharper count = {comb(n - L + 1, k) * S**(n - (k - 2))}/{total};"
          f" count with C(n,k) = {comb(n, k) * S**(n - (k - 2))}/{total}")
