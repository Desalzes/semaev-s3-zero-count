# The zeros of Semaev's third summation polynomial

## Setting

Let $\mathbb{F}_q$ be a finite field of odd characteristic and let

```math
E:\; y^2 = f(x) = x^3 + ax + b, \qquad 4a^3 + 27b^2 \neq 0,
```

be an elliptic curve over $\mathbb{F}_q$. Write $n = |E(\mathbb{F}_q)|$ (including the point at
infinity) and $t = q + 1 - n$ for the trace of Frobenius. In characteristic 3 this short form
covers only curves with $j$-invariant $0$, which are supersingular. Semaev's third summation
polynomial is

```math
S_3(x_1, x_2, x_3) = (x_1x_2 + x_1x_3 + x_2x_3 - a)^2 - 4(x_1 + x_2 + x_3)(x_1x_2x_3 + b).
```

Over the algebraic closure, $S_3(x_1, x_2, x_3) = 0$ exactly when there are points
$P_1, P_2, P_3$ on $E$ with $x(P_i) = x_i$ and $P_1 + P_2 + P_3 = O$ (Semaev 2004, Section 2).
This is what makes $S_3$ useful in index-calculus attacks on the elliptic-curve discrete
logarithm.

**Theorem.** The number of zeros of $S_3$ in $\mathbb{F}_q^3$ is

```math
N = \#\{(x_1, x_2, x_3) \in \mathbb{F}_q^3 : S_3(x_1, x_2, x_3) = 0\} = q(q - 1) + t^2 = q(q-1) + (q + 1 - n)^2 .
```

Consequences:

- $N$ depends on the curve only through $t^2$. A curve and its quadratic twist (trace $-t$)
  have the same count, and the structure of the 2-torsion plays no role.
- By Hasse's bound $t^2 \le 4q$, so $q^2 - q \le N \le q^2 + 3q$. A uniformly random triple
  is a zero with probability $1/q + O(q^{-2})$.
- Conversely $N$ determines $|t|$, so it determines $n$ up to replacing the curve by its twist.

## First proof: a character sum

Let $\chi$ be the quadratic character of $\mathbb{F}_q$ ($\chi(0) = 0$). The Lean names of the
steps are in brackets; all of them live in `SemaevS3/Count.lean`.

**Step 1 (a quadratic in $x_3$).** Expanding gives Semaev's displayed form
[`S3_eq_quadratic`]

```math
S_3 = A x_3^2 + B x_3 + C, \quad A = (x_1 - x_2)^2, \quad B = -2(x_1 + x_2)(x_1x_2 + a) - 4b, \quad C = (x_1x_2 - a)^2 - 4b(x_1 + x_2),
```

and the discriminant factors [`discrim_eq`]:

```math
B^2 - 4AC = 16\, f(x_1)\, f(x_2).
```

**Step 2 (off the diagonal).** If $x_1 \ne x_2$ then $A \ne 0$. Since $q$ is odd, a quadratic
with nonzero leading coefficient has $1 + \chi(\text{discriminant})$ roots in $\mathbb{F}_q$
[`card_roots_quadratic`]. As $16$ is a nonzero square, the number of $x_3$ is

```math
1 + \chi\big(f(x_1)\big)\,\chi\big(f(x_2)\big).
```

**Step 3 (on the diagonal).** If $x_1 = x_2$ then $A = 0$, and
[`coeffB_diag`, `coeffC_diag`]

```math
B = -4 f(x_1), \qquad C = f'(x_1)^2 - 8x_1 f(x_1), \qquad f'(x) = 3x^2 + a.
```

If $f(x_1) \neq 0$ the polynomial is linear with one root. If $f(x_1) = 0$ then $B = 0$ and
$C = f'(x_1)^2$, which is nonzero because $f$ has no repeated root
[`deriv_ne_zero_of_rhs_eq_zero`], so there is no root. In both cases the number of $x_3$ is
$\chi(f(x_1))^2$, which is the off-diagonal expression minus $1$ [`card_fiber`].

**Step 4 (sum).** Writing $\Sigma = \sum_{x \in \mathbb{F}_q} \chi(f(x))$,

```math
N = \sum_{x_1, x_2} \Big(1 + \chi\big(f(x_1)\big)\chi\big(f(x_2)\big)\Big) - \sum_{x_1} 1 = q^2 + \Sigma^2 - q
```

[`card_zeros_eq_charSum`].

**Step 5 (point count).** Each $x$ gives $1 + \chi(f(x))$ affine points, so
$n = 1 + q + \Sigma$ [`card_affine_points`]. Hence $\Sigma = -t$ and $N = q(q-1) + t^2$
[`card_zeros_eq`]. $\blacksquare$

The Lean development proves every step, including the final statement, over an arbitrary
finite field with $\mathrm{char} \ne 2$ and $4a^3 + 27b^2 \ne 0$. It uses Mathlib's quadratic
character and quadratic formula, and nothing about elliptic curves beyond the equation itself.

## Second proof: where the zeros come from

This argument explains the formula in terms of points on $E$ and its twist. It relies on
Semaev's description of the zeros, which he states for $\mathrm{char} > 3$; the formula itself
holds for every odd $q$ (first proof). Most of this argument is on paper. Lean
(`SemaevS3/Triples.lean`) checks only two pieces: the triple count
[`ordered_affine_triple_count`] and the final arithmetic [`curve_plus_twist_count`], which
takes the twist order, the halving and the overlap below as hypotheses.

Fix a zero $(x_1, x_2, x_3) \in \mathbb{F}_q^3$ and lifts $P_i$ with $P_1 + P_2 + P_3 = O$.
All $P_i$ are affine. Let $\varphi$ be the $q$-power Frobenius.

**Signs.** Since $x_i \in \mathbb{F}_q$, $\varphi(P_i) = \varepsilon_i P_i$ with
$\varepsilon_i = \pm 1$. If the signs are not all equal, one point (say $P_3$) has the minority
sign $-\varepsilon$, and applying $\varphi$ to the relation gives
$\varepsilon(P_1 + P_2 - P_3) = O$. Together with $P_1 + P_2 + P_3 = O$ this gives $2P_3 = O$,
so $P_3 = -P_3$ and its sign can be flipped. Hence all three lifts lie in $E(\mathbb{F}_q)$
($\varepsilon = +1$) or all lie in $V^- = \lbrace P : \varphi(P) = -P \rbrace$ ($\varepsilon = -1$).

**Twist.** For a nonsquare $d$, the map $(x, y) \mapsto (dx, d^{3/2} y)$ is a group isomorphism
from $V^-$ onto $E^d(\mathbb{F}_q)$, where $E^d: y^2 = x^3 + d^2 a x + d^3 b$ is the quadratic
twist. Its order is $n' = 2(q + 1) - n$, because for each $x$ the equations $y^2 = f(x)$ and
$y^2 = d^3 f(x)$ together have exactly two solutions.

**Fibers.** In a group $G$ (either $E(\mathbb{F}_q)$ or $V^-$), let $T_G$ be the ordered triples
of nonzero points with sum $O$; there are $(|G| - 1)(|G| - 2)$ of them
[`ordered_affine_triple_count`]. Two triples in $T_G$ with the same $x$-coordinates differ by
signs, and the sign argument above shows they are equal or negatives of each other. A triple
equals its negative exactly when all three points have order 2; there are
$h = (t_2 - 1)(t_2 - 2)$ such triples, where $t_2 = |E(\mathbb{F}_q)[2]| \in \lbrace 1, 2, 4 \rbrace$
(the same for $E(\mathbb{F}_q)$ and $V^-$). So $T_G$ yields
$\big((|G| - 1)(|G| - 2) + h\big)/2$ distinct $x$-triples.

**Overlap.** An $x$-triple coming from both groups has every $f(x_i) = 0$, so it comes from
one of the $h$ all-2-torsion triples.

**Count.** Adding the two halves and removing the overlap [`curve_plus_twist_count`]:

```math
N = \frac{(n - 1)(n - 2) + h}{2} + \frac{(n' - 1)(n' - 2) + h}{2} - h = q(q - 1) + (q + 1 - n)^2 .
```

So roughly half the zeros are $x$-coordinates of point triples on $E$ and half come from the
twist, and the 2-torsion terms cancel.

## Remark (sketch): the projective count and the Kummer surface

This remark is a sketch, not part of either proof. Consider the map
$(P, Q) \mapsto (x(P), x(Q), x(P + Q))$ from $E \times E$ to $(\mathbb{P}^1)^3$. On points over the
algebraic closure, the sign argument shows that two pairs have the same image only if they are
equal or negatives of each other, and Semaev's lifting theorem shows that every zero of $S_3$
(made homogeneous in each variable) is an image. So the zeros correspond to orbits
$\lbrace \pm(P, Q) \rbrace$, and the $\mathbb{F}_q$-rational zeros to the Frobenius-stable orbits.
Counting those orbits gives

```math
\frac{n^2 + n'^2}{2} = (q + 1)^2 + t^2 .
```

The triples with a coordinate at infinity ($P = O$, $Q = O$ or $P + Q = O$) form three copies
of $\mathbb{P}^1(\mathbb{F}_q)$ meeting at one point, $3q + 1$ in all, which leaves
$q^2 - q + t^2$ affine zeros. Heuristically, the $t^2$ is the Frobenius trace on
$H^1(E) \otimes H^1(E) \subset H^2(E \times E)$, which is invariant under $-1$ (this ignores the
16 singular points of the quotient).

The orbit count itself is known. Rybakov (Theorem 7.1 of the paper cited below, and its proof)
shows that for any abelian surface $A$ over $\mathbb{F}_q$, $q$ odd, the quotient
$X = A/\lbrace \pm 1 \rbrace$ has $(f_A(1) + f_A(-1))/2$ rational points, where $f_A$ is the Weil
polynomial; the proof counts split fibers and degree-2 fibers of $A \to X$ and does not use the
paper's separability assumption on $f_A$. For $A = E \times E$, $f_A(1) = n^2$ and
$f_A(-1) = n'^2$, which gives the displayed orbit count. So the formula is a specialization of
Rybakov's count plus the boundary correction above. We have not found the affine statement for
$S_3$ written out in the summation-polynomial literature; the contribution here is the
elementary first proof and its Lean formalization.

## References

- I. Semaev, *Summation polynomials and the discrete logarithm problem on elliptic curves*,
  IACR Cryptology ePrint Archive 2004/031. <https://eprint.iacr.org/2004/031>
- P. Gaudry, *Index calculus for abelian varieties of small dimension and the elliptic curve
  discrete logarithm problem*, Journal of Symbolic Computation 44 (2009).
- C. Diem, *On the discrete logarithm problem in elliptic curves*, Compositio Mathematica 147
  (2011).
- J. H. Silverman, *The Arithmetic of Elliptic Curves*, 2nd ed., Springer (2009), for twists
  and the trace of Frobenius.
- S. Rybakov, *Finite group subschemes of abelian varieties over finite fields*,
  arXiv:1006.5959v3 (2013), Section 7, Theorem 7.1 (points and zeta functions of Kummer
  surfaces). <https://arxiv.org/abs/1006.5959>
