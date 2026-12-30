import MixingConjecture.JointPeriod

/-!
# Averages over cosets of a subgroup

For a subgroup `H` of the class group `G`, the orbit of a special point under `H` is a coset
of `H` in the packet.  We compute the average of a character over a coset, count the
characters trivial on `H` (there are `[G : H]` of them), and deduce the bound for the
deviation of a coset average from the mean in terms of the nontrivial Fourier coefficients.
This is the finite form of the argument for sparse equidistribution in the paper: under
the Lindelöf bound for the Weyl sums, each nontrivial coefficient is small, and only
`[G : H]` of them occur.
-/

open Finset AddChar

namespace MixingConjecture

variable {G : Type*} [AddCommGroup G] [Fintype G] (H : AddSubgroup G) [Fintype H]

set_option linter.unusedSectionVars false

/-- The average of `F` over the coset `a + H`. -/
noncomputable def cosetAverage (F : G → ℂ) (a : G) : ℂ :=
  (Fintype.card H : ℂ)⁻¹ * ∑ h : H, F (a + h)

/-- The characters of `G` that are trivial on `H`. -/
noncomputable def annihilator : Finset (AddChar G ℂ) := by
  classical
  exact univ.filter fun ψ ↦ ∀ h ∈ H, ψ h = 1

lemma mem_annihilator {ψ : AddChar G ℂ} : ψ ∈ annihilator H ↔ ∀ h ∈ H, ψ h = 1 := by
  classical
  simp [annihilator]

lemma zero_mem_annihilator : (0 : AddChar G ℂ) ∈ annihilator H := by
  rw [mem_annihilator]
  intro h _
  rfl

/-- The sum of a character over a subgroup. -/
theorem sum_subgroup_char (ψ : AddChar G ℂ) :
    ∑ h : H, ψ h = if ψ ∈ annihilator H then (Fintype.card H : ℂ) else 0 := by
  classical
  have key := AddChar.sum_eq_ite (ψ.compAddMonoidHom H.subtype)
  simp only [compAddMonoidHom_apply, AddSubgroup.coe_subtype] at key
  rw [key]
  by_cases hψ : ψ ∈ annihilator H
  · have h0 : ψ.compAddMonoidHom H.subtype = 0 := by
      ext ⟨h, hh⟩
      simp [(mem_annihilator H).1 hψ h hh]
    simp [hψ, h0]
  · have h0 : ψ.compAddMonoidHom H.subtype ≠ 0 := by
      intro h0
      apply hψ
      rw [mem_annihilator]
      intro h hh
      simpa using DFunLike.congr_fun h0 ⟨h, hh⟩
    simp [hψ, h0]

/-- **There are exactly `[G : H]` characters trivial on `H`.** -/
theorem card_annihilator_mul_card :
    (annihilator H).card * Fintype.card H = Fintype.card G := by
  classical
  have hc : ((annihilator H).card : ℂ) * Fintype.card H
      = ∑ ψ : AddChar G ℂ, ∑ h : H, ψ h := by
    simp_rw [sum_subgroup_char]
    rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
  have hs : ∑ ψ : AddChar G ℂ, ∑ h : H, ψ h = Fintype.card G := by
    rw [Finset.sum_comm]
    simp_rw [AddChar.sum_apply_eq_ite]
    rw [Finset.sum_eq_single (0 : H)]
    · simp
    · intro h _ hh
      have : (h : G) ≠ 0 := fun h' ↦ hh (Subtype.ext h')
      simp [this]
    · simp
  exact_mod_cast hc.trans hs

/-- The average of a character over a coset. -/
theorem cosetAverage_char (ψ : AddChar G ℂ) (a : G) :
    cosetAverage H ψ a = if ψ ∈ annihilator H then ψ a else 0 := by
  classical
  unfold cosetAverage
  simp_rw [map_add_eq_mul, ← Finset.mul_sum, sum_subgroup_char]
  split_ifs
  · have : (Fintype.card H : ℂ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
    field_simp
  · simp

/-- The coset average of a Fourier synthesis only sees the characters trivial on `H`. -/
theorem cosetAverage_synth (c : AddChar G ℂ → ℂ) (a : G) :
    cosetAverage H (synth c) a = ∑ ψ ∈ annihilator H, c ψ * ψ a := by
  classical
  have : cosetAverage H (synth c) a = ∑ ψ, c ψ * cosetAverage H ψ a := by
    unfold cosetAverage synth
    rw [Finset.sum_comm]
    simp_rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun ψ _ ↦ Finset.sum_congr rfl fun h _ ↦ ?_
    ring
  rw [this]
  simp_rw [cosetAverage_char]
  rw [← Finset.sum_filter_add_sum_filter_not univ (· ∈ annihilator H)]
  have h2 : ∑ ψ ∈ univ.filter (fun ψ ↦ ψ ∉ annihilator H),
      c ψ * (if ψ ∈ annihilator H then ψ a else 0) = 0 := by
    refine Finset.sum_eq_zero fun ψ hψ ↦ ?_
    simp only [mem_filter] at hψ
    simp [hψ.2]
  rw [h2, add_zero]
  have h1 : univ.filter (· ∈ annihilator H) = annihilator H := by
    ext ψ
    simp
  rw [h1]
  refine Finset.sum_congr rfl fun ψ hψ ↦ ?_
  simp [hψ]

/-- **Sparse equidistribution, finite form.**  If every nontrivial Fourier coefficient has
size at most `M`, the average over any coset of `H` differs from the mean by at most
`[G : H] · M`. -/
theorem norm_cosetAverage_sub_le (c : AddChar G ℂ → ℂ) (a : G) {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ ψ, ψ ≠ 0 → ‖c ψ‖ ≤ M) :
    ‖cosetAverage H (synth c) a - c 0‖
      ≤ ((Fintype.card G : ℝ) / Fintype.card H) * M := by
  classical
  rw [cosetAverage_synth, ← Finset.add_sum_erase _ _ (zero_mem_annihilator H)]
  simp only [AddChar.zero_apply, mul_one, add_sub_cancel_left]
  have hcard : ((annihilator H).card : ℝ) = (Fintype.card G : ℝ) / Fintype.card H := by
    have hH : (Fintype.card H : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
    rw [eq_div_iff hH]
    exact_mod_cast card_annihilator_mul_card H
  calc ‖∑ ψ ∈ (annihilator H).erase 0, c ψ * ψ a‖
      ≤ ∑ ψ ∈ (annihilator H).erase 0, ‖c ψ * ψ a‖ := norm_sum_le _ _
    _ ≤ ∑ ψ ∈ (annihilator H).erase 0, M := by
        refine Finset.sum_le_sum fun ψ hψ ↦ ?_
        rw [norm_mul, AddChar.norm_apply, mul_one]
        exact hM ψ (Finset.ne_of_mem_erase hψ)
    _ = ((annihilator H).erase 0).card * M := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (annihilator H).card * M := by
        gcongr
        exact Finset.erase_subset _ _
    _ = ((Fintype.card G : ℝ) / Fintype.card H) * M := by rw [hcard]

end MixingConjecture
