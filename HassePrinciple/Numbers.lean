/-
Betti numbers, Hodge numbers, Euler characteristics and exponent arithmetic
for "Proof of the Hasse Principle for Cubic Forms in Eight Variables".
-/
import Mathlib

namespace HassePrinciple

/-- Middle Betti number `b = (2^(n-1) - 2)/3` of a smooth cubic hyperplane section,
for an even number `n` of variables. -/
def bettiSection (n : ℕ) : ℕ := (2 ^ (n - 1) - 2) / 3

/-- Primitive middle Betti number `b' = (2^n + 2)/3` of a smooth cubic hypersurface
in `n` variables, `n` even. -/
def bettiPrim (n : ℕ) : ℕ := (2 ^ n + 2) / 3

theorem bettiSection_values :
    bettiSection 4 = 2 ∧ bettiSection 6 = 10 ∧ bettiSection 8 = 42 := by
  refine ⟨?_, ?_, ?_⟩ <;> rfl

theorem bettiPrim_values :
    bettiPrim 4 = 6 ∧ bettiPrim 6 = 22 ∧ bettiPrim 8 = 86 := by
  refine ⟨?_, ?_, ?_⟩ <;> rfl

/-- The divisions defining `b` and `b'` are exact for every even `n = 2k + 2`. -/
theorem three_dvd_betti (k : ℕ) :
    (3 : ℤ) ∣ 2 ^ (2 * k + 1) - 2 ∧ (3 : ℤ) ∣ 2 ^ (2 * k + 2) + 2 := by
  have h : (4 : ℤ) - 1 ∣ 4 ^ k - 1 ^ k := sub_dvd_pow_sub_pow _ _ _
  norm_num at h
  obtain ⟨c, hc⟩ := h
  refine ⟨⟨2 * c, ?_⟩, ⟨4 * c + 2, ?_⟩⟩
  · have : (2 : ℤ) ^ (2 * k + 1) = 2 * 4 ^ k := by
      rw [pow_succ, pow_mul]; norm_num; ring
    rw [this]; linarith
  · have : (2 : ℤ) ^ (2 * k + 2) = 4 * 4 ^ k := by
      rw [pow_add, pow_mul]; norm_num; ring
    rw [this]; linarith

/-- Sum of the binomial coefficients `C(N, j)` over `0 ≤ j ≤ N` with `j ≡ -N (mod 3)`:
by Griffiths' theorem and the Jacobian ring of a cubic, this is the primitive middle
Betti number of a smooth cubic hypersurface in `N` variables. -/
def primSum (N : ℕ) : ℕ :=
  ((Finset.range (N + 1)).filter (fun j => (j + N) % 3 = 0)).sum (fun j => N.choose j)

/-- `3 · primSum N = 2^N + 2(-1)^N` for `3 ≤ N ≤ 12` (this covers the hypersurfaces
and their sections for `n = 4, 6, 8`). -/
theorem primSum_formula :
    ∀ N ∈ Finset.Icc 3 12, (3 * primSum N : ℤ) = 2 ^ N + 2 * (-1) ^ N := by
  decide

/-- Hodge numbers `h^{p,q}_n = C(n-1, 3q+4-n)` used in the gamma factors. -/
theorem hodge_values :
    Nat.choose 3 0 = 1 ∧ Nat.choose 5 1 = 5 ∧ Nat.choose 7 2 = 21 ∧
    Nat.choose 5 4 = 5 ∧ Nat.choose 7 5 = 21 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> rfl

/-- The Hodge numbers of the sections sum to `b`: `1+1 = 2`, `5+5 = 10`, `21+21 = 42`. -/
theorem hodge_sum :
    2 * Nat.choose 3 0 = bettiSection 4 ∧ 2 * Nat.choose 5 1 = bettiSection 6 ∧
    2 * Nat.choose 7 2 = bettiSection 8 := by
  refine ⟨?_, ?_, ?_⟩ <;> rfl

/-- Euler characteristics `(m+1) - b` of the sections, `m = n - 3`. -/
theorem euler_characteristics :
    ((1 + 1 : ℤ) - 2 = 0) ∧ ((3 + 1 : ℤ) - 10 = -6) ∧ ((5 + 1 : ℤ) - 42 = -36) := by
  norm_num

/-- Exponents in the theorems on sums of cubes. -/
theorem exponents :
    (11 : ℚ) / 9 < 5 / 4 ∧ (5 : ℚ) / 4 < 99 / 76 ∧ (1 : ℚ) / 4 + 1 = 5 / 4 ∧
    (5 : ℚ) / 4 < 4 / 3 := by
  norm_num

/-- The exponent bookkeeping of the self-contained proof for seven cubes, with
`P = N^(1/3)` and `Q = P^(1/6)`: Weyl saves `Q^(1/4) = P^(1/24)`; the minor arcs give
`P^(1 - 1/24) · P^3 = N^(4/3 - 1/72)`; the major arcs give `Q^3 P^3 = N^(7/6)` and
`N^(4/3) Q^(-1/3) = N^(4/3 - 1/54)`. -/
theorem seven_cubes_exponents :
    (1 : ℚ) / 6 * (1 / 4) = 1 / 24 ∧
    ((1 : ℚ) - 1 / 24 + 3) / 3 = 4 / 3 - 1 / 72 ∧
    (3 : ℚ) * (1 / 18) + 1 = 7 / 6 ∧
    (4 : ℚ) / 3 - (1 / 3) * (1 / 18) = 4 / 3 - 1 / 54 ∧
    (7 : ℚ) / 6 < 4 / 3 - 1 / 72 ∧ (4 : ℚ) / 3 - 1 / 54 < 4 / 3 - 1 / 72 ∧
    (4 : ℚ) / 3 - 1 / 72 < 4 / 3 := by
  norm_num

end HassePrinciple
