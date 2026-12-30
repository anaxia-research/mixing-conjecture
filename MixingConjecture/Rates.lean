import Mathlib

/-!
# Exponent bookkeeping

* The two-range error rate of the mixing theorem, and the uniform rate obtained by using
  it at `ε` and at `4ε`: the deviation is `≪ q^{-1/2+ε} + D^{-ε} + (log D)^{-1/18+4ε}` in
  every range of `q`, and this tends to zero as `q, D → ∞`.
* The scale `ψ(D) = log D / (200 log log D)`, written in the variable `L = log D`: it tends
  to infinity, it is `o(log D)`, it is at least one for `L ≥ 2000`, and the zero-free
  region `Re s ≥ 1 - 20 ψ log ψ / log D` that it defines lies to the right of `Re s = 9/10`,
  hence to the right of the quasi-Riemann line `Re s = 7/8`.
* The exponent count for sparse subgroups.
-/

open Real Filter Topology

namespace MixingConjecture

/-- The two-range error rate `h_ε(q, D)` of the mixing theorem. -/
noncomputable def rate (ε q D : ℝ) : ℝ :=
  if q ≤ D ^ (1 / 2 - ε) then q ^ (-(1 / 2 - ε)) + q ^ (1 / 2 : ℝ) * D ^ (-(1 / 4 - ε))
  else Real.log D ^ (-(1 / 18 - ε))

lemma rate_nonneg {ε q D : ℝ} (hq : 0 ≤ q) (hD : 1 ≤ D) : 0 ≤ rate ε q D := by
  unfold rate
  have hD0 : 0 ≤ D := by linarith
  split_ifs
  · exact add_nonneg (rpow_nonneg hq _) (mul_nonneg (rpow_nonneg hq _) (rpow_nonneg hD0 _))
  · exact rpow_nonneg (Real.log_nonneg hD) _

/-- **Uniform rate.**  Using the two-range rate at `ε` and at `4ε` gives a bound valid in
every range of `q`. -/
theorem min_rate_le {ε q D : ℝ} (hε : 0 ≤ ε) (hq : 0 ≤ q) (hD : 1 ≤ D) :
    min (rate ε q D) (rate (4 * ε) q D)
      ≤ q ^ (-(1 / 2 - ε)) + D ^ (-ε) + Real.log D ^ (-(1 / 18 - 4 * ε)) := by
  have hD0 : 0 ≤ D := by linarith
  have h1 : 0 ≤ q ^ (-(1 / 2 - ε)) := rpow_nonneg hq _
  have h2 : 0 ≤ D ^ (-ε) := rpow_nonneg hD0 _
  have h3 : 0 ≤ Real.log D ^ (-(1 / 18 - 4 * ε)) := rpow_nonneg (Real.log_nonneg hD) _
  by_cases hsmall : q ≤ D ^ (1 / 2 - 4 * ε)
  · have hq' : q ≤ D ^ (1 / 2 - ε) :=
      hsmall.trans (rpow_le_rpow_of_exponent_le hD (by linarith))
    have hsq : q ^ (1 / 2 : ℝ) ≤ D ^ (1 / 4 - 2 * ε) := by
      calc q ^ (1 / 2 : ℝ) ≤ (D ^ (1 / 2 - 4 * ε)) ^ (1 / 2 : ℝ) :=
            rpow_le_rpow hq hsmall (by norm_num)
        _ = D ^ (1 / 4 - 2 * ε) := by
            rw [← rpow_mul hD0]
            ring_nf
    have hprod : q ^ (1 / 2 : ℝ) * D ^ (-(1 / 4 - ε)) ≤ D ^ (-ε) := by
      calc q ^ (1 / 2 : ℝ) * D ^ (-(1 / 4 - ε))
          ≤ D ^ (1 / 4 - 2 * ε) * D ^ (-(1 / 4 - ε)) :=
            mul_le_mul_of_nonneg_right hsq (rpow_nonneg hD0 _)
        _ = D ^ (-ε) := by
            rw [← rpow_add (by linarith)]
            ring_nf
    calc min (rate ε q D) (rate (4 * ε) q D) ≤ rate ε q D := min_le_left _ _
      _ = q ^ (-(1 / 2 - ε)) + q ^ (1 / 2 : ℝ) * D ^ (-(1 / 4 - ε)) := by
          rw [rate, ite_eq_left hq']
      _ ≤ q ^ (-(1 / 2 - ε)) + D ^ (-ε) + Real.log D ^ (-(1 / 18 - 4 * ε)) := by
          linarith
  · calc min (rate ε q D) (rate (4 * ε) q D) ≤ rate (4 * ε) q D := min_le_right _ _
      _ = Real.log D ^ (-(1 / 18 - 4 * ε)) := by rw [rate, ite_eq_right hsmall]
      _ ≤ q ^ (-(1 / 2 - ε)) + D ^ (-ε) + Real.log D ^ (-(1 / 18 - 4 * ε)) := by
          linarith

/-- The uniform rate tends to zero as `q → ∞` and `D → ∞`, for `0 < ε < 1/72`. -/
theorem tendsto_uniform_rate {ε : ℝ} (hε : 0 < ε) (hε' : ε < 1 / 72) :
    Tendsto (fun p : ℝ × ℝ ↦
        p.1 ^ (-(1 / 2 - ε)) + p.2 ^ (-ε) + Real.log p.2 ^ (-(1 / 18 - 4 * ε)))
      (atTop ×ˢ atTop) (𝓝 0) := by
  have a1 : Tendsto (fun p : ℝ × ℝ ↦ p.1 ^ (-(1 / 2 - ε))) (atTop ×ˢ atTop) (𝓝 0) :=
    (tendsto_rpow_neg_atTop (by linarith)).comp tendsto_fst
  have a2 : Tendsto (fun p : ℝ × ℝ ↦ p.2 ^ (-ε)) (atTop ×ˢ atTop) (𝓝 0) :=
    (tendsto_rpow_neg_atTop hε).comp tendsto_snd
  have a3 : Tendsto (fun p : ℝ × ℝ ↦ Real.log p.2 ^ (-(1 / 18 - 4 * ε)))
      (atTop ×ˢ atTop) (𝓝 0) :=
    ((tendsto_rpow_neg_atTop (by linarith)).comp Real.tendsto_log_atTop).comp tendsto_snd
  simpa using (a1.add a2).add a3

/-! ### The scale `ψ(D) = log D / (200 log log D)` -/

/-- The scale `ψ`, as a function of `L = log D`. -/
noncomputable def scale (L : ℝ) : ℝ := L / (200 * Real.log L)

lemma log_le_div_two_hundred {L : ℝ} (hL : 2000 ≤ L) : Real.log L ≤ L / 200 := by
  have hL0 : 0 < L := by linarith
  have h1 : Real.log (L / 2000) ≤ L / 2000 - 1 := Real.log_le_sub_one_of_pos (by positivity)
  rw [Real.log_div hL0.ne' (by norm_num)] at h1
  have h8 : Real.log 2000 < 8 := by
    rw [Real.log_lt_iff_lt_exp (by norm_num)]
    have he : (2.7182818283 : ℝ) ^ 8 < Real.exp 1 ^ 8 :=
      pow_lt_pow_left₀ Real.exp_one_gt_d9 (by norm_num) (by norm_num)
    rw [← Real.exp_nat_mul] at he
    norm_num at he ⊢
    linarith
  linarith

lemma one_lt_log {L : ℝ} (hL : 2000 ≤ L) : 1 < Real.log L := by
  rw [Real.lt_log_iff_exp_lt (by linarith)]
  have : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  linarith

theorem one_le_scale {L : ℝ} (hL : 2000 ≤ L) : 1 ≤ scale L := by
  have hlog := one_lt_log hL
  unfold scale
  rw [le_div_iff₀ (by positivity)]
  linarith [log_le_div_two_hundred hL]

theorem scale_le_self {L : ℝ} (hL : 2000 ≤ L) : scale L ≤ L := by
  have hlog := one_lt_log hL
  unfold scale
  rw [div_le_iff₀ (by positivity)]
  nlinarith

/-- `20 ψ log ψ ≤ L / 10`. -/
theorem scale_bound {L : ℝ} (hL : 2000 ≤ L) : 20 * scale L * Real.log (scale L) ≤ L / 10 := by
  have hlog := one_lt_log hL
  have hs1 := one_le_scale hL
  have hlogs : Real.log (scale L) ≤ Real.log L :=
    Real.log_le_log (by linarith) (scale_le_self hL)
  have hs0 : 0 ≤ scale L := by linarith
  calc 20 * scale L * Real.log (scale L) ≤ 20 * scale L * Real.log L := by
        gcongr
    _ = L / 10 := by
        unfold scale
        field_simp
        ring

/-- The region `Re s ≥ 1 - 20 ψ log ψ / L` lies to the right of `Re s = 9/10`. -/
theorem region_edge {L : ℝ} (hL : 2000 ≤ L) :
    9 / 10 ≤ 1 - 20 * scale L * Real.log (scale L) / L := by
  have hL0 : 0 < L := by linarith
  have h := scale_bound hL
  have : 20 * scale L * Real.log (scale L) / L ≤ 1 / 10 := by
    rw [div_le_iff₀ hL0]
    linarith
  linarith

/-- `ψ = o(log D)`. -/
theorem tendsto_scale_div_self : Tendsto (fun L ↦ scale L / L) atTop (𝓝 0) := by
  have h : Tendsto (fun L : ℝ ↦ (200 * Real.log L)⁻¹) atTop (𝓝 0) :=
    (Real.tendsto_log_atTop.const_mul_atTop (by norm_num)).inv_tendsto_atTop
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with L hL
  unfold scale
  field_simp

/-- `ψ → ∞`. -/
theorem tendsto_scale_atTop : Tendsto scale atTop atTop := by
  have h0 : Tendsto (fun L : ℝ ↦ 200 * (Real.log L / L)) atTop (𝓝 0) := by
    simpa using (Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero).const_mul 200
  have hpos : ∀ᶠ L : ℝ in atTop, 0 < 200 * (Real.log L / L) := by
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with L hL
    have : 0 < Real.log L := Real.log_pos hL
    positivity
  have h1 : Tendsto (fun L : ℝ ↦ 200 * (Real.log L / L)) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨h0, hpos⟩
  refine h1.inv_tendsto_nhdsGT_zero.congr' ?_
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with L hL
  have : 0 < Real.log L := Real.log_pos hL
  unfold scale
  simp only [Pi.inv_apply]
  field_simp

/-! ### Sparse subgroups -/

/-- **The exponent count for sparse subgroups.**  If `h ≤ B D^{1/2+ε}` and
`|H| ≥ D^{1/4+δ}`, then `(h/|H|) · D^{-1/4+ε} ≤ B D^{-(δ-2ε)}`. -/
theorem sparse_exponent {D h Hc ε δ B : ℝ} (hD : 1 ≤ D) (hh : 0 ≤ h)
    (hhD : h ≤ B * D ^ (1 / 2 + ε)) (hH : D ^ (1 / 4 + δ) ≤ Hc) :
    h / Hc * D ^ (-(1 / 4 - ε)) ≤ B * D ^ (-(δ - 2 * ε)) := by
  have hD0 : 0 < D := by linarith
  have hpos : 0 < D ^ (1 / 4 + δ) := rpow_pos_of_pos hD0 _
  have hHc : 0 < Hc := lt_of_lt_of_le hpos hH
  have key : D ^ (1 / 2 + ε) * D ^ (-(1 / 4 - ε)) = D ^ (1 / 4 + δ) * D ^ (-(δ - 2 * ε)) := by
    rw [← rpow_add hD0, ← rpow_add hD0]
    ring_nf
  have hB : 0 ≤ B * D ^ (1 / 2 + ε) := hh.trans hhD
  have hB0 : 0 ≤ B := by
    by_contra hneg
    rw [not_le] at hneg
    have : B * D ^ (1 / 2 + ε) < 0 := mul_neg_of_neg_of_pos hneg (rpow_pos_of_pos hD0 _)
    linarith
  rw [div_mul_eq_mul_div, div_le_iff₀ hHc]
  calc h * D ^ (-(1 / 4 - ε)) ≤ B * D ^ (1 / 2 + ε) * D ^ (-(1 / 4 - ε)) :=
        mul_le_mul_of_nonneg_right hhD (rpow_nonneg hD0.le _)
    _ = B * (D ^ (1 / 4 + δ) * D ^ (-(δ - 2 * ε))) := by rw [mul_assoc, key]
    _ ≤ B * (Hc * D ^ (-(δ - 2 * ε))) := by
        gcongr
    _ = B * D ^ (-(δ - 2 * ε)) * Hc := by ring

end MixingConjecture
