#!/usr/bin/env python3
"""Brute-force check of the zero count of Semaev's third summation polynomial.

For each nonsingular curve E: y^2 = x^3 + a x + b over a finite field F_q of odd
characteristic, count by direct evaluation

  N = #{(x1, x2, x3) in F_q^3 : S3(x1, x2, x3) = 0}
  n = #E(F_q) = #{(x, y) : y^2 = x^3 + a x + b} + 1

and check N == q (q - 1) + (q + 1 - n)^2. Nothing here uses characters or the proof; it
only evaluates polynomials. Singular curves (excluded by the theorem) are also counted, as
a control showing that the check can fail.

Usage: python3 check/brute_force.py [--full] [--seed N]
Exit status is 0 if every nonsingular curve matches, 1 otherwise.
"""

import argparse
import itertools
import random
import sys


def find_irreducible(p, k):
    """Return the coefficients (low to high, monic) of an irreducible degree-k poly over F_p."""
    if k == 1:
        return [0, 1]
    for coeffs in itertools.product(range(p), repeat=k):
        poly = list(coeffs) + [1]
        if coeffs[0] == 0:
            continue
        # degree <= 3 here: irreducible iff no root in F_p
        if k <= 3 and all(sum(c * pow(x, i, p) for i, c in enumerate(poly)) % p for x in range(p)):
            return poly
    raise ValueError("only extension degrees 1..3 are supported")


class Field:
    """F_q for q = p^k (k <= 3), elements encoded as integers 0..q-1 (base-p digits)."""

    def __init__(self, p, k=1):
        self.p, self.k, self.q = p, k, p ** k
        q = self.q
        mod = find_irreducible(p, k)
        digits = [[(e // p ** i) % p for i in range(k)] for e in range(q)]

        def encode(v):
            return sum(c * p ** i for i, c in enumerate(v))

        def polymul(u, v):
            prod = [0] * (2 * k - 1)
            for i, ui in enumerate(u):
                for j, vj in enumerate(v):
                    prod[i + j] += ui * vj
            for d in range(2 * k - 2, k - 1, -1):  # reduce by the monic modulus
                c = prod[d] % p
                if c:
                    for i in range(k + 1):
                        prod[d - k + i] -= c * mod[i]
            return [c % p for c in prod[:k]]

        self.add = [[encode([(x + y) % p for x, y in zip(digits[u], digits[v])]) for v in range(q)]
                    for u in range(q)]
        self.mul = [[encode(polymul(digits[u], digits[v])) for v in range(q)] for u in range(q)]
        self.neg = [encode([(-x) % p for x in digits[u]]) for u in range(q)]

    def const(self, m):
        """Image of the integer m in F_q."""
        return m % self.p

    def sub(self, u, v):
        return self.add[u][self.neg[v]]


def count_curve(F, a, b):
    """Return (N, n) for y^2 = x^3 + a x + b over F by brute force."""
    q, add, mul, sub = F.q, F.add, F.mul, F.sub
    four = F.const(4)
    # n: number of (x, y) with y^2 = f(x), plus the point at infinity
    sq_count = [0] * q
    for y in range(q):
        sq_count[mul[y][y]] += 1
    f = [add[add[mul[mul[x][x]][x]][mul[a][x]]][b] for x in range(q)]
    n = 1 + sum(sq_count[fx] for fx in f)
    # N: number of (x1, x2, x3) with S3 = (s2 - a)^2 - 4 s1 (s3 + b) = 0
    N = 0
    for x1 in range(q):
        for x2 in range(q):
            s1p, s2p = add[x1][x2], mul[x1][x2]
            row_s1p, row_s2p = mul[s1p], mul[s2p]
            for x3 in range(q):
                s1 = add[s1p][x3]
                s2 = add[s2p][row_s1p[x3]]
                s3 = row_s2p[x3]
                t = sub(s2, a)
                if mul[t][t] == mul[mul[four][s1]][add[s3][b]]:
                    N += 1
    return N, n


def is_singular(F, a, b):
    """True iff 4 a^3 + 27 b^2 = 0 in F."""
    mul, add = F.mul, F.add
    a3 = mul[mul[a][a]][a]
    b2 = mul[b][b]
    return add[mul[F.const(4)][a3]][mul[F.const(27)][b2]] == 0


def run(fields, sample, seed):
    rng = random.Random(seed)
    ok = True
    print(f"{'q':>4} {'curves':>7} {'mismatch':>8} {'2-torsion sizes':>16} {'singular fail':>14}")
    for (p, k) in fields:
        F = Field(p, k)
        q = F.q
        pairs = [(a, b) for a in range(q) for b in range(q)]
        good = [ab for ab in pairs if not is_singular(F, *ab)]
        bad = [ab for ab in pairs if is_singular(F, *ab)]
        limit = sample.get(q)
        if limit is not None and limit < len(good):
            good = rng.sample(good, limit)
        mismatches, tors = 0, set()
        for a, b in good:
            N, n = count_curve(F, a, b)
            roots = sum(1 for x in range(q)
                        if F.add[F.add[F.mul[F.mul[x][x]][x]][F.mul[a][x]]][b] == 0)
            tors.add(roots + 1)
            if N != q * (q - 1) + (q + 1 - n) ** 2:
                mismatches += 1
                print(f"  MISMATCH q={q} a={a} b={b} n={n} N={N}")
        sing_fail = sum(1 for a, b in bad
                        if (lambda N, n: N != q * (q - 1) + (q + 1 - n) ** 2)(*count_curve(F, a, b)))
        ok &= mismatches == 0
        print(f"{q:>4} {len(good):>7} {mismatches:>8} {str(sorted(tors)):>16} "
              f"{f'{sing_fail}/{len(bad)}':>14}")
    return ok


def main():
    ap = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    ap.add_argument("--full", action="store_true", help="more and larger fields (under a minute)")
    ap.add_argument("--seed", type=int, default=1, help="seed for sampling curves")
    args = ap.parse_args()
    if args.full:
        fields = [(3, 1), (5, 1), (7, 1), (3, 2), (11, 1), (13, 1), (17, 1), (19, 1),
                  (23, 1), (5, 2), (3, 3), (29, 1), (31, 1), (37, 1), (7, 2)]
        sample = {37: 60, 49: 30}
    else:
        fields = [(3, 1), (5, 1), (7, 1), (3, 2), (11, 1), (13, 1), (17, 1), (5, 2), (3, 3)]
        sample = {17: 40, 25: 25, 27: 20}
    ok = run(fields, sample, args.seed)
    print("all nonsingular curves match" if ok else "FAILURES FOUND")
    sys.exit(0 if ok else 1)


if __name__ == "__main__":
    main()
