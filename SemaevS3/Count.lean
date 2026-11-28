import Mathlib.Algebra.QuadraticDiscriminant
import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic

/-!
# Counting the zeros of Semaev's third summation polynomial

Let `F` be a finite field of odd characteristic with `q` elements and let
`E : y^2 = f(x) = x^3 + a x + b` be nonsingular (`4 a^3 + 27 b^2 ≠ 0`). Semaev's third
summation polynomial is

  `S3(x₁, x₂, x₃) = (x₁x₂ + x₁x₃ + x₂x₃ - a)^2 - 4 (x₁ + x₂ + x₃)(x₁x₂x₃ + b)`.

Main results:

* `card_zeros_eq_charSum`: the number of `(x₁, x₂, x₃) ∈ F^3` with `S3 = 0` is
  `q (q - 1) + (∑ₓ χ(f x))^2`, where `χ` is the quadratic character of `F`.
* `card_affine_points`: the number of affine solutions of `y^2 = f(x)` is `q + ∑ₓ χ(f x)`.
* `card_zeros_eq`: combining the two, with `n = #E(F)` (affine solutions plus the point at
  infinity), the number of zeros is `q (q - 1) + (q + 1 - n)^2`.

The proof: for `x₁ ≠ x₂`, `S3` is a quadratic in `x₃` with discriminant
`16 f(x₁) f(x₂)`, so it has `1 + χ(f x₁) χ(f x₂)` roots; for `x₁ = x₂` it has degree at most
one in `x₃` and has `χ(f x₁)^2` roots. Summing over `(x₁, x₂)` gives the formula.
-/

open Finset

namespace SemaevS3

section Polynomial

variable {R : Type*} [CommRing R]

/-- Right-hand side `x^3 + a x + b` of the short Weierstrass equation. -/
def rhs (a b x : R) : R := x ^ 3 + a * x + b

/-- Semaev's third summation polynomial for `y^2 = x^3 + a x + b`, in symmetric form. -/
def S3 (a b x₁ x₂ x₃ : R) : R :=
  (x₁ * x₂ + x₁ * x₃ + x₂ * x₃ - a) ^ 2 - 4 * (x₁ + x₂ + x₃) * (x₁ * x₂ * x₃ + b)

theorem S3_swap₁₂ (a b x₁ x₂ x₃ : R) : S3 a b x₁ x₂ x₃ = S3 a b x₂ x₁ x₃ := by
  unfold S3; ring

theorem S3_swap₂₃ (a b x₁ x₂ x₃ : R) : S3 a b x₁ x₂ x₃ = S3 a b x₁ x₃ x₂ := by
  unfold S3; ring

/-- Leading coefficient of `S3` as a polynomial in `x₃`. -/
def coeffA (x₁ x₂ : R) : R := (x₁ - x₂) ^ 2

/-- Linear coefficient of `S3` as a polynomial in `x₃`. -/
def coeffB (a b x₁ x₂ : R) : R := -2 * (x₁ + x₂) * (x₁ * x₂ + a) - 4 * b

/-- Constant coefficient of `S3` as a polynomial in `x₃`. -/
def coeffC (a b x₁ x₂ : R) : R := (x₁ * x₂ - a) ^ 2 - 4 * b * (x₁ + x₂)

/-- `S3` is a quadratic in its last variable (Semaev's displayed form). -/
theorem S3_eq_quadratic (a b x₁ x₂ x₃ : R) :
    S3 a b x₁ x₂ x₃ = coeffA x₁ x₂ * (x₃ * x₃) + coeffB a b x₁ x₂ * x₃ + coeffC a b x₁ x₂ := by
  unfold S3 coeffA coeffB coeffC; ring

/-- The discriminant of that quadratic factors as `16 f(x₁) f(x₂)`. -/
theorem discrim_eq (a b x₁ x₂ : R) :
    discrim (coeffA x₁ x₂) (coeffB a b x₁ x₂) (coeffC a b x₁ x₂) =
      16 * rhs a b x₁ * rhs a b x₂ := by
  unfold discrim coeffA coeffB coeffC rhs; ring

/-- On the diagonal `x₁ = x₂` the linear coefficient is `-4 f(x₁)`. -/
theorem coeffB_diag (a b x : R) : coeffB a b x x = -4 * rhs a b x := by
  unfold coeffB rhs; ring

/-- On the diagonal `x₁ = x₂` the constant coefficient is `f'(x₁)^2 - 8 x₁ f(x₁)`. -/
theorem coeffC_diag (a b x : R) : coeffC a b x x = (3 * x ^ 2 + a) ^ 2 - 8 * x * rhs a b x := by
  unfold coeffC rhs; ring

/-- Nonsingularity: if `4 a^3 + 27 b^2 ≠ 0`, a root of `f` is not a root of `f'`. -/
theorem deriv_ne_zero_of_rhs_eq_zero [IsDomain R] {a b x : R}
    (hdisc : 4 * a ^ 3 + 27 * b ^ 2 ≠ 0) (hx : rhs a b x = 0) : 3 * x ^ 2 + a ≠ 0 := by
  intro hd
  apply hdisc
  unfold rhs at hx
  have ha : a = -3 * x ^ 2 := by linear_combination hd
  have hb : b = 2 * x ^ 3 := by linear_combination hx - x * hd
  subst ha hb
  ring

end Polynomial

section Count

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

/-- A quadratic with nonzero leading coefficient over a finite field of odd characteristic has
`1 + χ(discriminant)` roots. -/
theorem card_roots_quadratic (hF : ringChar F ≠ 2) {A B C : F} (hA : A ≠ 0) :
    (#{x : F | A * (x * x) + B * x + C = 0} : ℤ) = quadraticChar F (discrim A B C) + 1 := by
  have : NeZero (2 : F) := ⟨Ring.two_ne_zero hF⟩
  have h2A : (2 : F) * A ≠ 0 := mul_ne_zero (Ring.two_ne_zero hF) hA
  rw [← quadraticChar_card_sqrts hF, Set.toFinset_ofPred]
  congr 1
  apply Finset.card_nbij' (fun x ↦ 2 * A * x + B) (fun s ↦ (s - B) / (2 * A))
  · intro x hx
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hx ⊢
    exact ((quadratic_eq_zero_iff_discrim_eq_sq hA x).1 hx).symm
  · intro s hs
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hs ⊢
    rw [quadratic_eq_zero_iff_discrim_eq_sq hA]
    rw [show 2 * A * ((s - B) / (2 * A)) + B = s by field_simp; ring]
    exact hs.symm
  · intro x _
    simp only
    field_simp
    ring
  · intro s _
    simp only
    field_simp
    ring

/-- A linear polynomial `B x + C` with `B ≠ 0` has exactly one root. -/
theorem card_roots_linear {B C : F} (hB : B ≠ 0) : #{x : F | B * x + C = 0} = 1 := by
  rw [card_eq_one]
  refine ⟨-C / B, ?_⟩
  ext x
  simp only [mem_filter, mem_univ, true_and, mem_singleton]
  constructor
  · intro h
    field_simp
    linear_combination h
  · rintro rfl
    field_simp
    ring

variable {a b : F}

/-- Number of `x₃` with `S3(x₁, x₂, x₃) = 0` for fixed `x₁, x₂`. -/
theorem card_fiber (hF : ringChar F ≠ 2) (hdisc : 4 * a ^ 3 + 27 * b ^ 2 ≠ 0) (x₁ x₂ : F) :
    (#{x₃ : F | S3 a b x₁ x₂ x₃ = 0} : ℤ) =
      1 + quadraticChar F (rhs a b x₁) * quadraticChar F (rhs a b x₂) -
        if x₁ = x₂ then 1 else 0 := by
  have h2 : (2 : F) ≠ 0 := Ring.two_ne_zero hF
  simp_rw [S3_eq_quadratic]
  by_cases h : x₁ = x₂
  · -- diagonal: the quadratic degenerates to `-4 f(x₁) x₃ + C`
    subst h
    simp only [ite_true]
    have hA : coeffA x₁ x₁ = (0 : F) := by unfold coeffA; ring
    simp only [hA, zero_mul, zero_add, coeffB_diag, coeffC_diag]
    by_cases hf : rhs a b x₁ = 0
    · have hd := deriv_ne_zero_of_rhs_eq_zero hdisc hf
      have hempty : #{x₃ : F | -4 * rhs a b x₁ * x₃ +
          ((3 * x₁ ^ 2 + a) ^ 2 - 8 * x₁ * rhs a b x₁) = 0} = 0 := by
        rw [card_eq_zero, filter_eq_empty_iff]
        intro x₃ _
        rw [hf]
        simpa using hd
      rw [hempty, hf, quadraticChar_zero]
      norm_num
    · have h4 : (-4 : F) * rhs a b x₁ ≠ 0 := by
        refine mul_ne_zero ?_ hf
        rw [show (-4 : F) = -(2 * 2) by norm_num]
        exact neg_ne_zero.2 (mul_ne_zero h2 h2)
      rw [card_roots_linear h4, ← sq, quadraticChar_sq_one hf]
      norm_num
  · simp only [h, ite_false, sub_zero]
    have hA : coeffA x₁ x₂ ≠ 0 := by
      unfold coeffA
      exact pow_ne_zero 2 (sub_ne_zero.2 h)
    rw [card_roots_quadratic hF hA, discrim_eq, map_mul, map_mul,
      show (16 : F) = 4 ^ 2 by norm_num,
      quadraticChar_sq_one' (show (4 : F) ≠ 0 by
        rw [show (4 : F) = 2 * 2 by norm_num]; exact mul_ne_zero h2 h2)]
    ring

/-- **Zero count in terms of the character sum.** The number of `(x₁, x₂, x₃) ∈ F^3` with
`S3(x₁, x₂, x₃) = 0` is `q (q - 1) + (∑ₓ χ(f x))^2`. -/
theorem card_zeros_eq_charSum (hF : ringChar F ≠ 2) (hdisc : 4 * a ^ 3 + 27 * b ^ 2 ≠ 0) :
    (#{v : F × F × F | S3 a b v.1 v.2.1 v.2.2 = 0} : ℤ) =
      Fintype.card F * (Fintype.card F - 1) + (∑ x, quadraticChar F (rhs a b x)) ^ 2 := by
  have hsplit : #{v : F × F × F | S3 a b v.1 v.2.1 v.2.2 = 0} =
      ∑ x₁ : F, ∑ x₂ : F, #{x₃ : F | S3 a b x₁ x₂ x₃ = 0} := by
    simp only [card_filter, Fintype.sum_prod_type]
  rw [hsplit]
  push_cast
  simp_rw [card_fiber hF hdisc]
  simp only [sum_sub_distrib, sum_add_distrib, sum_const, card_univ, ← Fintype.sum_mul_sum,
    sum_ite_eq, mem_univ, ite_true, nsmul_eq_mul, mul_one]
  ring

/-- **Affine point count.** The number of `(x, y) ∈ F^2` with `y^2 = f(x)` is
`q + ∑ₓ χ(f x)`. -/
theorem card_affine_points (hF : ringChar F ≠ 2) :
    (#{p : F × F | p.2 ^ 2 = rhs a b p.1} : ℤ) =
      Fintype.card F + ∑ x, quadraticChar F (rhs a b x) := by
  have hsplit : #{p : F × F | p.2 ^ 2 = rhs a b p.1} =
      ∑ x : F, #{y : F | y ^ 2 = rhs a b x} := by
    simp only [card_filter, Fintype.sum_prod_type]
  rw [hsplit]
  push_cast
  have hx : ∀ x : F, (#{y : F | y ^ 2 = rhs a b x} : ℤ) = quadraticChar F (rhs a b x) + 1 := by
    intro x
    rw [← quadraticChar_card_sqrts hF, Set.toFinset_ofPred]
  simp only [hx, sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, mul_one]
  ring

/-- **Main theorem.** Let `n = #E(F)` be the number of points of `E : y^2 = x^3 + a x + b`
over `F`, counting the point at infinity, and let `q = #F`. Then the number of
`(x₁, x₂, x₃) ∈ F^3` with `S3(x₁, x₂, x₃) = 0` is `q (q - 1) + (q + 1 - n)^2`, that is,
`q (q - 1) + t^2` where `t = q + 1 - n` is the trace of Frobenius. -/
theorem card_zeros_eq (hF : ringChar F ≠ 2) (hdisc : 4 * a ^ 3 + 27 * b ^ 2 ≠ 0) :
    let q : ℤ := Fintype.card F
    let n : ℤ := #{p : F × F | p.2 ^ 2 = rhs a b p.1} + 1
    (#{v : F × F × F | S3 a b v.1 v.2.1 v.2.2 = 0} : ℤ) = q * (q - 1) + (q + 1 - n) ^ 2 := by
  intro q n
  simp only [q, n, card_zeros_eq_charSum hF hdisc]
  rw [card_affine_points hF]
  ring

end Count

end SemaevS3
