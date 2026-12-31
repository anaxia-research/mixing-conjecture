/-
Elementary analytic steps of Sections 6, 8 and 11 of the paper.
-/
import Mathlib

namespace HassePrinciple

open Real

/-- The comparison used in the truncated Perron formula: for `1/2 ≤ u ≤ 2`,
`|log u| ≥ |u - 1| / 2`. -/
theorem abs_log_ge (u : ℝ) (h1 : 1 / 2 ≤ u) (h2 : u ≤ 2) : |u - 1| / 2 ≤ |Real.log u| := by
  have hu : 0 < u := by linarith
  rcases le_total 1 u with h | h
  · -- `log u ≥ 1 - 1/u = (u - 1)/u ≥ (u - 1)/2`
    have hl : Real.log (u⁻¹) ≤ u⁻¹ - 1 := Real.log_le_sub_one_of_pos (inv_pos.mpr hu)
    rw [Real.log_inv] at hl
    have hlog : 0 ≤ Real.log u := Real.log_nonneg h
    rw [abs_of_nonneg (by linarith), abs_of_nonneg hlog]
    have : (u - 1) / 2 ≤ 1 - u⁻¹ := by
      rw [div_le_iff₀ (by norm_num : (0:ℝ) < 2)]
      have : u⁻¹ ≤ 1 := inv_le_one_of_one_le₀ h
      have hmul : u * u⁻¹ = 1 := mul_inv_cancel₀ hu.ne'
      nlinarith
    linarith
  · -- `-log u ≥ 1 - u ≥ (1 - u)/2`
    have hl : Real.log u ≤ u - 1 := Real.log_le_sub_one_of_pos hu
    have hlog : Real.log u ≤ 0 := Real.log_nonpos hu.le h
    rw [abs_of_nonpos (by linarith), abs_of_nonpos hlog]
    linarith

/-- `(1 - 2^(-1/2))^(-1) ≤ 4`: the bound for the local factors at the bad primes. -/
theorem bad_factor_bound : (1 - (Real.sqrt 2)⁻¹)⁻¹ ≤ 4 := by
  have hs : (4 : ℝ) / 3 ≤ Real.sqrt 2 := by
    rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
  have hpos : 0 < Real.sqrt 2 := by positivity
  have h1 : (Real.sqrt 2)⁻¹ ≤ 3 / 4 := by
    rw [inv_le_comm₀ hpos (by norm_num)]; linarith
  have h2 : (1 : ℝ) / 4 ≤ 1 - (Real.sqrt 2)⁻¹ := by linarith
  calc (1 - (Real.sqrt 2)⁻¹)⁻¹ ≤ (1 / 4 : ℝ)⁻¹ := by
        apply inv_anti₀ (by norm_num) h2
    _ = 4 := by norm_num

/-- `2 · 16^(-1/2) = 1/2`: the threshold `p ≥ 16` in the comparison of `D₁` with `1/L`. -/
theorem threshold : 2 * (Real.sqrt 16)⁻¹ = 1 / 2 := by
  have : Real.sqrt 16 = 4 := by
    rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [this]; norm_num

/-- Cauchy--Schwarz in the counting of sums of three cubes: the square of a sum is at most
the number of non-zero terms times the sum of squares. -/
theorem sq_sum_le_card_mul {ι : Type*} (s : Finset ι) (r : ι → ℝ) :
    (s.sum r) ^ 2 ≤ ((s.filter (fun i => r i ≠ 0)).card : ℝ) * s.sum (fun i => r i ^ 2) := by
  have hsum : s.sum r = (s.filter (fun i => r i ≠ 0)).sum r := by
    rw [Finset.sum_filter_ne_zero]
  have hsq : (s.filter (fun i => r i ≠ 0)).sum (fun i => r i ^ 2) ≤ s.sum (fun i => r i ^ 2) :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      (fun i _ _ => sq_nonneg (r i))
  have key : ((s.filter (fun i => r i ≠ 0)).sum r) ^ 2 ≤
      ((s.filter (fun i => r i ≠ 0)).card : ℝ) *
        (s.filter (fun i => r i ≠ 0)).sum (fun i => r i ^ 2) := by
    have := Finset.sum_mul_sq_le_sq_mul_sq (s.filter (fun i => r i ≠ 0)) (fun _ => (1 : ℝ)) r
    simpa using this
  rw [hsum]
  calc _ ≤ _ := key
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left hsq (by positivity)

/-- The last step of the count of sums of three cubes: from `(X/3)^2 ≤ ϱ B` and
`0 < B ≤ K X^(1+ε)` one gets `ϱ ≥ X^(1-ε) / (9K)`. -/
theorem many_sums {X ϱ B K ε : ℝ} (hX : 0 < X) (hK : 0 < K) (hB : 0 < B)
    (h1 : (X / 3) ^ 2 ≤ ϱ * B) (h2 : B ≤ K * X ^ (1 + ε)) :
    X ^ (1 - ε) / (9 * K) ≤ ϱ := by
  have hXe : 0 < X ^ (1 + ε) := Real.rpow_pos_of_pos hX _
  have hprod : X ^ (1 - ε) * X ^ (1 + ε) = X ^ 2 := by
    rw [← Real.rpow_add hX]; norm_num
  have hϱ : 0 ≤ ϱ := by
    by_contra hneg
    have hneg : ϱ < 0 := lt_of_not_ge hneg
    have : ϱ * B < 0 := mul_neg_of_neg_of_pos hneg hB
    nlinarith [sq_nonneg (X / 3)]
  rw [div_le_iff₀ (by positivity)]
  have : X ^ 2 ≤ 9 * ϱ * B := by nlinarith
  have hB' : 9 * ϱ * B ≤ 9 * ϱ * (K * X ^ (1 + ε)) := by
    apply mul_le_mul_of_nonneg_left h2; positivity
  have : X ^ (1 - ε) * X ^ (1 + ε) ≤ ϱ * (9 * K) * X ^ (1 + ε) := by nlinarith
  exact le_of_mul_le_mul_right this hXe

/-- The normalisation in the Lefschetz formula: with `r = √p`, `n = 2k + 4`,
`∑ λ_j = r^(2k+1) λ` and `∑ β_j = r^(2k+2) κ`, one has
`p (-p ∑ λ_j - ∑ β_j) = -r^(2k+5) (λ + κ / r)`. -/
theorem lefschetz_normalisation (p r lam kap : ℝ) (k : ℕ) (hr : 0 < r) (hp : r ^ 2 = p) :
    p * (-(p * (r ^ (2 * k + 1) * lam)) - r ^ (2 * k + 2) * kap) =
      -(r ^ (2 * k + 5) * (lam + kap / r)) := by
  subst hp
  field_simp
  ring

/-- The identity `1 + p (p^(n-2) - 1)/(p - 1) - (p^(n-1) - 1)/(p - 1) = 0` behind
`S_p(c) = p (p E(c;p) - E(p))`, multiplied out. -/
theorem point_count_identity (p : ℤ) (n : ℕ) (hn : 2 ≤ n) :
    (p - 1) + p * (p ^ (n - 2) - 1) - (p ^ (n - 1) - 1) = 0 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  simp only [Nat.add_sub_cancel, show m + 2 - 1 = m + 1 by omega, pow_succ]
  ring

/-- The scaling count: if `M₀ + (p - 1) M₁ = N` then `(p - 1)(M₀ - M₁) = p M₀ - N`. -/
theorem scaling_count (p M₀ M₁ N : ℤ) (h : M₀ + (p - 1) * M₁ = N) :
    (p - 1) * (M₀ - M₁) = p * M₀ - N := by
  rw [← h]; ring

end HassePrinciple
