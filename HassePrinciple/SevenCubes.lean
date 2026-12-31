/-
Local arithmetic behind the lower bound for the singular series of seven cubes
(Proposition 12.1 of the paper) and the exponent arithmetic of Section 12.
-/
import Mathlib

namespace HassePrinciple

/-- The cubes of units modulo `9` are `±1`. -/
theorem cube_unit_mod_nine : ∀ x : ZMod 9, IsUnit x → x ^ 3 = 1 ∨ x ^ 3 = -1 := by
  decide

/-- The cubes modulo `9` are `0, ±1`. -/
theorem cube_mod_nine : ∀ x : ZMod 9, x ^ 3 = 0 ∨ x ^ 3 = 1 ∨ x ^ 3 = -1 := by
  decide

/-- Every residue modulo `9` is `k` or `-k` with `0 ≤ k ≤ 4`, hence a sum of at most four
(and so of exactly six, padding with zeros) of the cubes `0, ±1`. -/
theorem residue_mod_nine : ∀ t : ZMod 9, ∃ k : Fin 5, t = (k : ℕ) ∨ t = -((k : ℕ) : ZMod 9) := by
  decide

/-- If `3 ∤ p - 1`, cubing is injective on `ZMod p` (`p` prime). -/
theorem cube_injective {p : ℕ} [hp : Fact p.Prime] (h3 : ¬ 3 ∣ p - 1) :
    Function.Injective (fun x : ZMod p => x ^ 3) := by
  intro x y hxy
  simp only at hxy
  by_cases hy : y = 0
  · subst hy
    simpa using hxy
  · have hx : x ≠ 0 := by
      rintro rfl
      exact hy (by simpa using hxy.symm)
    set z := x * y⁻¹ with hz
    have hz3 : z ^ 3 = 1 := by
      rw [hz, mul_pow, hxy, inv_pow, mul_inv_cancel₀ (pow_ne_zero _ hy)]
    have hzp : z ^ (p - 1) = 1 :=
      ZMod.pow_card_sub_one_eq_one (mul_ne_zero hx (inv_ne_zero hy))
    have hg : Nat.gcd 3 (p - 1) = 1 :=
      Nat.Coprime.gcd_eq_one ((Nat.Prime.coprime_iff_not_dvd (by norm_num)).mpr h3)
    have hz1 : z = 1 := by
      have : z ^ Nat.gcd 3 (p - 1) = 1 := pow_gcd_eq_one.mpr ⟨hz3, hzp⟩
      rwa [hg, pow_one] at this
    have : x = z * y := by rw [hz, mul_assoc, inv_mul_cancel₀ hy, mul_one]
    rw [this, hz1, one_mul]

/-- For `p ≡ 1 (mod 3)` the set of cubes has `1 + (p-1)/3` elements, and the
Cauchy--Davenport bound for three summands is `3 (1 + (p-1)/3) - 2 = p`. -/
theorem cauchy_davenport_count {p : ℕ} (hp : 3 ∣ p - 1) (h1 : 1 ≤ p) :
    3 * (1 + (p - 1) / 3) - 2 = p := by
  obtain ⟨k, hk⟩ := hp
  rw [hk, Nat.mul_div_cancel_left k (by norm_num)]
  omega

/-- The density bounds: `3^(6(T-2)+1) / 3^(6T) = 3^(-11)` and `p^(6(T-1)) / p^(6T) = p^(-6)`. -/
theorem density_bounds (T : ℕ) (hT : 2 ≤ T) (p : ℚ) (hp : p ≠ 0) :
    (3 : ℚ) ^ (6 * (T - 2) + 1) / 3 ^ (6 * T) = 1 / 3 ^ 11 ∧
    p ^ (6 * (T - 1)) / p ^ (6 * T) = 1 / p ^ 6 := by
  constructor
  · have e : (3 : ℚ) ^ (6 * T) = 3 ^ (6 * (T - 2) + 1) * 3 ^ 11 := by
      rw [← pow_add]; congr 1; omega
    have h3 : (3 : ℚ) ^ (6 * (T - 2) + 1) ≠ 0 := pow_ne_zero _ (by norm_num)
    rw [e, div_mul_eq_div_div, div_self h3]
  · have e : p ^ (6 * T) = p ^ (6 * (T - 1)) * p ^ 6 := by
      rw [← pow_add]; congr 1; omega
    have h3 : p ^ (6 * (T - 1)) ≠ 0 := pow_ne_zero _ hp
    rw [e, div_mul_eq_div_div, div_self h3]

/-- `|A(q,N)| ≤ C^7 q^(-4/3)`: `φ(q) q^(-7/3) ≤ q · q^(-7/3) = q^(-4/3)`. -/
theorem singular_series_exponent : (1 : ℚ) - 7 / 3 = -4 / 3 ∧ (-4 : ℚ) / 3 + 1 = -1 / 3 := by
  norm_num

end HassePrinciple
