import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Group.Int.Even
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith

/-!
# Point triples summing to zero

Group-theoretic counts behind the second, structural explanation of the zero count in
`docs/proof.md` (zeros of `S3` come from point triples on the curve and on its quadratic
twist). They are not needed for the main theorem in `SemaevS3.Count`.
-/

open Finset

namespace SemaevS3

/-- In a finite abelian group of order `n`, the ordered pairs `(P, Q)` with `P`, `Q` and
`P + Q` all nonzero number exactly `(n - 1)(n - 2)`. Since `R = -(P + Q)` is determined, this
counts the ordered triples `P + Q + R = 0` with no entry zero. -/
theorem ordered_affine_triple_count (G : Type*) [AddCommGroup G] [Fintype G] [DecidableEq G] :
    #{pq : G × G | pq.1 ≠ 0 ∧ pq.2 ≠ 0 ∧ pq.1 + pq.2 ≠ 0} =
      (Fintype.card G - 1) * (Fintype.card G - 2) := by
  set S : Finset (G × G) :=
    univ.filter (fun pq : G × G => pq.1 ≠ 0 ∧ pq.2 ≠ 0 ∧ pq.1 + pq.2 ≠ 0) with hS
  -- Fiber over the first coordinate `P ∈ univ.erase 0`.
  have hmap : ∀ pq ∈ S, pq.1 ∈ univ.erase (0 : G) := by
    intro pq hpq
    simp only [hS, mem_filter, mem_univ, true_and] at hpq
    simpa using hpq.1
  rw [card_eq_sum_card_fiberwise hmap]
  -- Each fiber is `{P} × ((univ.erase 0).erase (-P))`.
  have hfiber : ∀ P ∈ univ.erase (0 : G),
      (S.filter (fun pq => pq.1 = P)).card = Fintype.card G - 2 := by
    intro P hP
    have hP0 : P ≠ 0 := by simpa using hP
    have himg : S.filter (fun pq => pq.1 = P) =
        ((univ.erase (0 : G)).erase (-P)).image (fun Q => (P, Q)) := by
      ext ⟨P', Q⟩
      simp only [hS, mem_filter, mem_univ, true_and, and_true, mem_image, mem_erase, ne_eq]
      constructor
      · rintro ⟨⟨h1, h2, h3⟩, rfl⟩
        refine ⟨Q, ⟨?_, h2⟩, rfl⟩
        intro hQ
        apply h3
        rw [hQ, add_neg_cancel]
      · rintro ⟨Q', ⟨hQ1, hQ2⟩, hEq⟩
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj hEq
        refine ⟨⟨hP0, hQ2, ?_⟩, rfl⟩
        intro hsum
        apply hQ1
        exact (neg_eq_of_add_eq_zero_right hsum).symm
    rw [himg, card_image_of_injective _ (fun Q Q' h => (Prod.mk.inj h).2)]
    have hnegmem : -P ∈ univ.erase (0 : G) := by simpa using hP0
    rw [card_erase_of_mem hnegmem, card_erase_of_mem (mem_univ 0), card_univ]
    omega
  rw [sum_congr rfl hfiber, sum_const, smul_eq_mul, card_erase_of_mem (mem_univ 0), card_univ]

/-- Curve plus twist: if `n + n' = 2(q + 1)`, the two half-counts
`((n - 1)(n - 2) + h) / 2` and `((n' - 1)(n' - 2) + h) / 2` of `x`-triples, minus their
overlap `h`, give `q (q - 1) + (q + 1 - n)^2`. -/
theorem curve_plus_twist_count (q n n' h c c' : ℤ) (hsum : n + n' = 2 * (q + 1))
    (hc : 2 * c = (n - 1) * (n - 2) + h) (hc' : 2 * c' = (n' - 1) * (n' - 2) + h) :
    c + c' - h = q * (q - 1) + (q + 1 - n) ^ 2 := by
  have hn' : n' = 2 * (q + 1) - n := by linarith
  subst hn'
  have h2 : 2 * (c + c' - h) = 2 * (q * (q - 1) + (q + 1 - n) ^ 2) := by
    linear_combination hc + hc'
  exact mul_left_cancel₀ (by norm_num : (2 : ℤ) ≠ 0) h2

end SemaevS3
