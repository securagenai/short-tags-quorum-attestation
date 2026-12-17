#!/usr/bin/env python3
"""Randomised attempts to falsify three ingredients of the finite converse on small channels.
   (1) Bernoulli comparison: heterogeneous trials dominate Bin(u, geometric mean) in every tail.
   (2) Collision bound: for a statement x that is not a marked maximiser,
       C(x) <= max(g(x)^2, g(x)/b), where g(x) = max_{y != x} P(S(x) | y).
   (3) Few statements have small g: at most theta/(1-theta^2)*sqrt(R) unmarked x with
       g(x) < theta/sqrt(R).  Random channels rarely have small g, so (3) is also run on
       the lines of the projective planes PG(2,q): one statement per line, uniform on its
       q+1 points, any two lines meeting in one point.  There g = 1/(q+1) for all
       q^2+q+1 statements and the bound is nearly attained.
   Arithmetic: in (1) the heterogeneous tail is exact (rationals) and the binomial tail with
   the geometric-mean parameter is floating point, compared with tolerance 1e-12; (2) and the
   projective planes are exact (rationals); (3) on random channels compares in floating
   point."""
import random, itertools
from fractions import Fraction as Fr
from math import comb, sqrt, prod

rng = random.Random(14122026)

def tail_het(a, t):
    dist = [Fr(1)]
    for x in a:
        new = [Fr(0)] * (len(dist) + 1)
        for j, pj in enumerate(dist):
            new[j] += pj * (1 - x); new[j + 1] += pj * x
        dist = new
    return sum(dist[t:])

def test_bernoulli(trials=3000):
    worst = 0.0
    for _ in range(trials):
        u = rng.randint(2, 7)
        a = [Fr(rng.randint(1, 40), 40) for _ in range(u)]
        g = float(prod(a)) ** (1.0 / u)
        for t in range(0, u + 1):
            lhs = float(tail_het(a, t))
            rhs = sum(comb(u, j) * g**j * (1 - g)**(u - j) for j in range(t, u + 1))
            worst = max(worst, rhs - lhs)
    return worst            # should be <= ~1e-12 (floating point only on the binomial side)

def random_channel(N, R):
    ch = []
    for _ in range(N):
        supp = rng.sample(range(R), rng.randint(1, R))
        w = [rng.choice([1, 1, 2, 3, 5, 9, 20]) for _ in supp]
        row = [Fr(0)] * R
        for t, x in zip(supp, w): row[t] = Fr(x, sum(w))
        ch.append(row)
    return ch

def test_collision(trials=400):
    checked = 0
    for _ in range(trials):
        R = rng.randint(2, 6); N = rng.randint(2, 14); b = rng.randint(1, R)
        ch = random_channel(N, R)
        marked = set()
        for size in range(1, b + 1):
            for T in itertools.combinations(range(R), size):
                marked.add(max(range(N), key=lambda x: sum(ch[x][t] for t in T)))
        for x in range(N):
            if x in marked: continue
            S = [t for t in range(R) if ch[x][t] > 0]
            g = max(sum(ch[y][t] for t in S) for y in range(N) if y != x)
            C = sum(p * p for p in ch[x])
            assert C <= max(g * g, g / b), ("collision bound violated", R, N, b, x)
            assert max(ch[x]) <= g
            checked += 1
    return checked

def test_small_g(trials=300):
    worst = 0.0
    for _ in range(trials):
        R = rng.randint(2, 9); N = rng.randint(2, 60)
        ch = random_channel(N, R)
        marked = {max(range(N), key=lambda x: ch[x][t]) for t in range(R)}      # b = 1
        beta = 31 / (32 * sqrt(R)); cnt = 0
        for x in range(N):
            if x in marked: continue
            S = [t for t in range(R) if ch[x][t] > 0]
            g = max(sum(ch[y][t] for t in S) for y in range(N) if y != x)
            cnt += float(g) < beta
        worst = max(worst, cnt / ((992 / 63) * sqrt(R)))
    return worst            # should be <= 1

def projective_plane(q):
    """Lines of PG(2,q), q prime, as lists of point indices."""
    pts = [(1, y, z) for y in range(q) for z in range(q)] + [(0, 1, z) for z in range(q)] + [(0, 0, 1)]
    return [[i for i, p in enumerate(pts) if (l[0]*p[0] + l[1]*p[1] + l[2]*p[2]) % q == 0] for l in pts]

def test_planes(primes=(2, 3, 5, 7, 11, 13)):
    """Returns the largest ratio count/bound for theta just above the threshold and for theta = 31/32."""
    worst_tight = worst_3132 = 0.0
    for q in primes:
        lines = projective_plane(q); R = v = q*q + q + 1
        assert len(lines) == v and all(len(l) == q + 1 for l in lines)
        sets = [set(l) for l in lines]
        assert all(len(sets[i] & sets[j]) == 1 for i in range(v) for j in range(i))
        g = Fr(1, q + 1)                     # = max tag probability = P(S(x) | y) for all y != x
        # premises used in the proof: pairwise overlap g^2, collision probability g
        for t2 in (g*g*R + Fr(1, 10**6), Fr(31, 32)**2):         # t2 = theta^2
            if not (g*g*R < t2 < 1): continue                    # then g < theta/sqrt(R)
            assert v*v * (1 - t2)**2 <= t2 * R, ("small-g bound violated", q)
            ratio = v * (1 - float(t2)) / sqrt(float(t2) * R)
            if t2 == Fr(31, 32)**2: worst_3132 = max(worst_3132, ratio)
            else: worst_tight = max(worst_tight, ratio)
    return worst_tight, worst_3132

if __name__ == "__main__":
    worst = test_bernoulli()
    assert worst < 1e-12, ("Bernoulli comparison violated", worst)
    print("Bernoulli comparison: no violation beyond floating-point rounding (all differences < 1e-12)")
    print("collision bound: unmarked statements checked without violation:", test_collision())
    print("small-g count / bound on random channels, largest ratio (should be <= 1):", f"{test_small_g():.3f}")
    a, b = test_planes()
    print("small-g count / bound on projective planes PG(2,q), q <= 13 (should be <= 1):",
          f"{a:.3f} at the threshold, {b:.3f} for theta = 31/32")
