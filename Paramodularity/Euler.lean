/-
Euler factors (Sections 2 and 4, Appendix A.4 of the paper): Andrianov's spin factor in
weight two, the shape of the characteristic polynomial of a symplectic Frobenius with
multiplier `q`, the Newton identity used for the point counts, and the separation of the
Gritsenko lifts from the forms of general type.
-/
import Mathlib

namespace Paramodularity

open Polynomial

/-- Andrianov's factor `Q_p(X)` in weight two, in terms of the eigenvalues `l1` of `T(p)` and
`l2` of `T(p^2)`. -/
noncomputable def andrianov (p l1 l2 : ℚ) : ℚ[X] :=
  1 - C l1 * X + C (l1 ^ 2 - l2 - 1) * X ^ 2 - C (p * l1) * X ^ 3 + C (p ^ 2) * X ^ 4

/-- The Euler factor `1 - aX + bX^2 - paX^3 + p^2X^4` of an abelian surface at a good prime. -/
noncomputable def surfaceFactor (p a b : ℚ) : ℚ[X] :=
  1 - C a * X + C b * X ^ 2 - C (p * a) * X ^ 3 + C (p ^ 2) * X ^ 4

lemma andrianov_coeff_one (p l1 l2 : ℚ) : (andrianov p l1 l2).coeff 1 = -l1 := by
  simp only [andrianov, coeff_add, coeff_sub, coeff_one, coeff_C_mul_X_pow, coeff_C_mul_X]
  norm_num

lemma andrianov_coeff_two (p l1 l2 : ℚ) : (andrianov p l1 l2).coeff 2 = l1 ^ 2 - l2 - 1 := by
  simp only [andrianov, coeff_add, coeff_sub, coeff_one, coeff_C_mul_X_pow, coeff_C_mul_X]
  norm_num

lemma surfaceFactor_coeff_one (p a b : ℚ) : (surfaceFactor p a b).coeff 1 = -a := by
  simp only [surfaceFactor, coeff_add, coeff_sub, coeff_one, coeff_C_mul_X_pow, coeff_C_mul_X]
  norm_num

lemma surfaceFactor_coeff_two (p a b : ℚ) : (surfaceFactor p a b).coeff 2 = b := by
  simp only [surfaceFactor, coeff_add, coeff_sub, coeff_one, coeff_C_mul_X_pow, coeff_C_mul_X]
  norm_num

/-- The spin factor of a weight-two eigenform equals the Euler factor of an abelian surface
exactly when `λ_p = a_p` and `λ_{p^2} = a_p^2 - b_p - 1` (Theorem A(d), Section 6). -/
theorem andrianov_eq_surfaceFactor_iff (p l1 l2 a b : ℚ) :
    andrianov p l1 l2 = surfaceFactor p a b ↔ l1 = a ∧ l2 = a ^ 2 - b - 1 := by
  constructor
  · intro h
    have h1 := congrArg (fun P => P.coeff 1) h
    have h2 := congrArg (fun P => P.coeff 2) h
    simp only [andrianov_coeff_one, surfaceFactor_coeff_one, andrianov_coeff_two,
      surfaceFactor_coeff_two] at h1 h2
    have ha : l1 = a := by linarith
    subst ha
    exact ⟨rfl, by linarith⟩
  · rintro ⟨rfl, rfl⟩
    have e : l1 ^ 2 - (l1 ^ 2 - b - 1) - 1 = b := by ring
    simp only [andrianov, surfaceFactor, e]

/-- A Frobenius with eigenvalues `α, q/α, β, q/β` has reverse characteristic polynomial
`1 - sX + tX^2 - qsX^3 + q^2X^4`: the coefficients satisfy `e₃ = q e₁` and `e₄ = q²`
(the shape of `L_p` used in Section 4). -/
theorem symplectic_factor {K : Type*} [Field K] (q α β : K) (hα : α ≠ 0) (hβ : β ≠ 0) :
    (1 - C α * X) * (1 - C (q / α) * X) * ((1 - C β * X) * (1 - C (q / β) * X)) =
      1 - C (α + q / α + β + q / β) * X
        + C (2 * q + (α + q / α) * (β + q / β)) * X ^ 2
        - C (q * (α + q / α + β + q / β)) * X ^ 3 + C (q ^ 2) * X ^ 4 := by
  have h1 : C α * C (q / α) = (C q : K[X]) := by rw [← C_mul, mul_div_cancel₀ _ hα]
  have h2 : C β * C (q / β) = (C q : K[X]) := by rw [← C_mul, mul_div_cancel₀ _ hβ]
  simp only [C_add, C_mul, C_ofNat, C_pow]
  linear_combination (X ^ 2 - (C β + C (q / β)) * X ^ 3 + C β * C (q / β) * X ^ 4) * h1
    + (X ^ 2 - (C α + C (q / α)) * X ^ 3 + C q * X ^ 4) * h2

/-- Newton's identity for four numbers: `2 e₂ = s₁² - s₂`, which gives
`b_p = (s₁² - s₂)/2` in Appendix A.4. -/
theorem newton_two {R : Type*} [CommRing R] (a₁ a₂ a₃ a₄ : R) :
    2 * (a₁ * a₂ + a₁ * a₃ + a₁ * a₄ + a₂ * a₃ + a₂ * a₄ + a₃ * a₄) =
      (a₁ + a₂ + a₃ + a₄) ^ 2 - (a₁ ^ 2 + a₂ ^ 2 + a₃ ^ 2 + a₄ ^ 2) := by
  ring

/-- Separation of Gritsenko lifts (Remark 6.1): for `p ≥ 34`, `(√p - 1)^2 > 4√p`. -/
theorem grit_gap (p : ℝ) (hp : 34 ≤ p) : 4 * Real.sqrt p < (Real.sqrt p - 1) ^ 2 := by
  have hs : 0 ≤ Real.sqrt p := Real.sqrt_nonneg p
  have hsq : Real.sqrt p ^ 2 = p := Real.sq_sqrt (by linarith)
  have h35 : 583 / 100 ≤ Real.sqrt p := by
    by_contra h
    have h' : Real.sqrt p < 583 / 100 := lt_of_not_ge h
    nlinarith
  nlinarith [mul_nonneg (sub_nonneg.mpr h35) (by linarith : (0 : ℝ) ≤ Real.sqrt p - 17 / 100)]

/-- The eigenvalue dictionary `λ_p = a_p`, `λ_{p^2} = a_p^2 - b_p - 1` at the three checks
of Appendix A.4 (levels 277, 353 and 587b at `p = 3`). -/
theorem eigen_checks :
    ((-1 : ℤ) ^ 2 - 1 - 1 = -1) ∧ ((-2 : ℤ) ^ 2 - 4 - 1 = -1) ∧ ((-4 : ℤ) ^ 2 - 9 - 1 = 6) := by
  norm_num

end Paramodularity
