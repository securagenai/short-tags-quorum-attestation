#!/usr/bin/env python3
"""Monte-Carlo check of the interpolation attack (Proposition "Interpolation attack") over a prime field.
   All identities except L-1 endorsers draw; corruptions are decided after the tags are seen.
   Degree-<D polynomials over GF(P); identity i owns the S points i*S .. i*S+S-1.
   The simulated verifier accepts a claim y iff all included tags equal y's evaluations."""
import random
from fractions import Fraction
from math import comb

P = 101
def ev(coef, a):
    r = 0
    for c in reversed(coef): r = (r*a + c) % P
    return r
def interp(pts):               # Lagrange interpolation, returns coefficient list (low first)
    D = len(pts); res = [0]*D
    for j,(aj,vj) in enumerate(pts):
        num = [1]; den = 1
        for t,(at,_) in enumerate(pts):
            if t == j: continue
            num = [((num[i-1] if i>0 else 0) - at*(num[i] if i < len(num) else 0)) % P for i in range(len(num)+1)]
            den = den*(aj-at) % P
        s = vj*pow(den, P-2, P) % P
        for i,c in enumerate(num): res[i] = (res[i] + s*c) % P
    return res
def mul_lin(poly, a):          # poly * (X - a)
    return [((poly[i-1] if i>0 else 0) - a*(poly[i] if i < len(poly) else 0)) % P for i in range(len(poly)+1)]

def trial(n, f, q, L, D, S, rng):
    k = q - f - L + 1
    honest_mis = list(range(n - (L-1)))              # identities used for mismatching draws
    tags = []                                         # (identity, coin, value, input)
    for j in range(D):                                # free prefix: distinct constants
        i = honest_mis[j]; x = [j] + [0]*(D-1); u = rng.randrange(S)
        tags.append((i, u, ev(x, i*S+u), x))
    y = interp([(i*S+u, v) for (i,u,v,_) in tags])
    assert all(y != x for (_,_,_,x) in tags)
    hits = D
    for i in honest_mis[D:]:                          # paying draws: agree with y on D-1 block points
        g = [1]
        for t in range(D-1): g = mul_lin(g, i*S+t)
        x = [(y[e] + (g[e] if e < len(g) else 0)) % P for e in range(D)]
        assert x != y
        u = rng.randrange(S)
        if ev(x, i*S+u) == ev(y, i*S+u): hits += 1
    return hits >= k                                  # then L-1 endorsers draw on y and f of the others are corrupted

def exact(n, f, q, L, D, S):
    k = q - f - L + 1; N = n - L + 1 - D; p = Fraction(D-1, S)
    return sum(comb(N,j)*p**j*(1-p)**(N-j) for j in range(k-D, N+1))

rng = random.Random(2026)
for (n,f,q,L,D,S) in [(7,1,6,2,2,4), (9,2,7,2,3,8), (10,2,8,2,3,4)]:
    T = 200000
    w = sum(trial(n,f,q,L,D,S,rng) for _ in range(T))
    e = exact(n,f,q,L,D,S)
    print(f"n={n} f={f} q={q} L={L} D={D} S={S}: k={q-f-L+1}  simulated {w/T:.5f}  predicted {float(e):.5f}")
