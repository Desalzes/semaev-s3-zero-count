# Zeros of Semaev's third summation polynomial

An exact formula for the number of zeros of Semaev's third summation polynomial $S_3$ over a
finite field, with a complete Lean 4 proof and a brute-force check.

## The result

Let $E: y^2 = x^3 + ax + b$ be an elliptic curve over a finite field $\mathbb{F}_q$ of odd
characteristic, with $n = |E(\mathbb{F}_q)|$ points and trace of Frobenius $t = q + 1 - n$.
Semaev's third summation polynomial is

```math
S_3(x_1, x_2, x_3) = (x_1x_2 + x_1x_3 + x_2x_3 - a)^2 - 4(x_1 + x_2 + x_3)(x_1x_2x_3 + b),
```

whose zeros are the $x$-coordinates of point triples $P_1 + P_2 + P_3 = O$. Then

```math
\#\{(x_1, x_2, x_3) \in \mathbb{F}_q^3 : S_3(x_1, x_2, x_3) = 0\} \;=\; q(q - 1) + t^2 .
```

So the count depends on the curve only through $t^2$. It is the same for a curve and its
quadratic twist, it does not depend on the 2-torsion, and by Hasse's bound it lies between
$q^2 - q$ and $q^2 + 3q$.

**Scope in characteristic 3.** There every nonsingular curve $y^2 = x^3 + ax + b$ has
$j$-invariant $0$ and is supersingular, so in characteristic 3 the theorem covers only those
curves. Ordinary curves in characteristic 3 (and all curves in characteristic 2) need the general
Weierstrass form and its own summation polynomial, which this repository does not treat.

**Why.** For $x_1 \ne x_2$, $S_3$ is a quadratic in $x_3$ whose discriminant is
$16 f(x_1) f(x_2)$, where $f(x) = x^3 + ax + b$. So it has $1 + \chi(f(x_1))\chi(f(x_2))$ roots,
where $\chi$ is the quadratic character. On the diagonal $x_1 = x_2$ it has degree at most one in $x_3$ and
$\chi(f(x_1))^2$ roots. Summing gives $q(q-1) + \big(\sum_x \chi(f(x))\big)^2$, and
$\sum_x \chi(f(x)) = -t$. The full write-up, including a second proof that explains which
zeros come from points on $E$ and which from its twist, is in [docs/proof.md](docs/proof.md).

## What is checked, and how

| Claim | How it is checked |
| --- | --- |
| The formula, for every finite field of odd characteristic and every $a, b$ with $4a^3 + 27b^2 \ne 0$ | Lean 4 + Mathlib, [`SemaevS3/Count.lean`](SemaevS3/Count.lean), theorem `SemaevS3.card_zeros_eq`. No `sorry`; depends only on the standard axioms `propext`, `Classical.choice`, `Quot.sound`. |
| The same formula, numerically | [`check/brute_force.py`](check/brute_force.py) evaluates $S_3$ on every triple and counts points directly, with no character sums. `--full` covers all 4,570 nonsingular curves over $\mathbb{F}_q$ for $q \le 31$ (including $q = 9, 25, 27$) plus 90 sampled at $q = 37, 49$: no mismatches. Every singular curve fails the formula, so the check is not vacuous. |
| The curve-plus-twist explanation (second proof) | On paper in [docs/proof.md](docs/proof.md). Lean ([`SemaevS3/Triples.lean`](SemaevS3/Triples.lean)) checks only the triple count and the final arithmetic; the twist order, the halving and the overlap are taken as hypotheses there. |

The Lean statement of the main theorem:

```lean
theorem card_zeros_eq (hF : ringChar F ≠ 2) (hdisc : 4 * a ^ 3 + 27 * b ^ 2 ≠ 0) :
    let q : ℤ := Fintype.card F
    let n : ℤ := #{p : F × F | p.2 ^ 2 = rhs a b p.1} + 1
    (#{v : F × F × F | S3 a b v.1 v.2.1 v.2.2 = 0} : ℤ) = q * (q - 1) + (q + 1 - n) ^ 2
```

Here `F` is any `Field` with `Fintype` and `DecidableEq`, and `n` is the number of affine
solutions of $y^2 = x^3 + ax + b$ plus the point at infinity.

## Running the checks

Lean (needs [elan](https://github.com/leanprover/elan); the toolchain and Mathlib version are
pinned in `lean-toolchain` and `lake-manifest.json`):

```bash
lake exe cache get
lake build
lake env lean AxiomCheck.lean
```

Brute force (plain Python 3, no dependencies; the default run takes under a second, `--full`
under a minute):

```bash
python3 check/brute_force.py --full
```

## Prior work

The count is not new in substance. Rybakov ([arXiv:1006.5959](https://arxiv.org/abs/1006.5959),
Section 7, Theorem 7.1 and its proof) counts the points of the Kummer quotient
$X = A/\lbrace \pm 1 \rbrace$ of any abelian surface $A$ over $\mathbb{F}_q$ with $q$ odd:
$|X(\mathbb{F}_q)| = (f_A(1) + f_A(-1))/2$, where $f_A$ is the Weil polynomial of $A$. For
$A = E \times E$ this is $(n^2 + n'^2)/2 = (q + 1)^2 + t^2$, where $n' = 2(q + 1) - n$ is the
order of the quadratic twist. The zeros of $S_3$ in $(\mathbb{P}^1)^3$ are the image of
$(E \times E)/\lbrace \pm 1 \rbrace$ under $(P, Q) \mapsto (x(P), x(Q), x(P + Q))$, and removing the
$3q + 1$ zeros with a coordinate at infinity leaves $q(q - 1) + t^2$ (this identification is
sketched in the remark at the end of [docs/proof.md](docs/proof.md)).

We have not found the affine statement for $S_3$ written out in the summation-polynomial
literature (Semaev 2004 and the index-calculus work that builds on it), but it is a direct
specialization of Rybakov's count. What this repository adds is an elementary proof by a
character sum that uses nothing beyond the curve's equation, a complete Lean 4 formalization
of that proof, and an independent brute-force check. Pointers to an earlier explicit statement
are welcome, and we will cite it.

## Layout

```text
SemaevS3/Count.lean     main theorem and the polynomial identities it uses
SemaevS3/Triples.lean   group counts for the curve-plus-twist explanation
AxiomCheck.lean         prints the axioms each main theorem depends on
check/brute_force.py    independent numerical check over F_q, q = p^k
docs/proof.md           both proofs, with references
```

## Authors

Gabriel Bland and Claude.

## License

Apache License 2.0, the same as Mathlib. See [LICENSE](LICENSE).
