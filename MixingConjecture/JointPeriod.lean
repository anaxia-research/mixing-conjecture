import Mathlib

/-!
# Joint periods on a finite abelian group

A packet of special points of fundamental discriminant `D` is a torsor under the class group
`G = Pic(𝒪_E)`, a finite abelian group.  After the choice of a base point, the joint
(shifted-diagonal) period of a pair of functions `f, g` along a class `s` is the average of
`f x * g (x + s)` over `x ∈ G`.  We expand it in the characters of `G`: only the pairs
`(ψ, -ψ)` contribute, the trivial character gives the product of the two means, and the
deviation from the product of the means is bounded by the sum of the products of the
nontrivial Fourier coefficients.  This is the finite form of the spectral expansion of the
joint period in the paper.
-/

open Finset AddChar

namespace MixingConjecture

variable {G : Type*} [AddCommGroup G] [Fintype G]

/-- The joint period of `f` and `g` along the shift `s`. -/
noncomputable def jointPeriod (f g : G → ℂ) (s : G) : ℂ :=
  (Fintype.card G : ℂ)⁻¹ * ∑ x, f x * g (x + s)

/-- The mean of a function on `G`. -/
noncomputable def mean (f : G → ℂ) : ℂ :=
  (Fintype.card G : ℂ)⁻¹ * ∑ x, f x

/-- The Fourier synthesis `x ↦ ∑ ψ, a ψ * ψ x`. -/
noncomputable def synth (a : AddChar G ℂ → ℂ) : G → ℂ :=
  fun x ↦ ∑ ψ, a ψ * ψ x

lemma card_ne_zero_complex : (Fintype.card G : ℂ) ≠ 0 :=
  Nat.cast_ne_zero.2 Fintype.card_ne_zero

/-- The joint period of two characters vanishes unless they are inverse to each other. -/
theorem jointPeriod_char (ψ φ : AddChar G ℂ) (s : G) [Decidable (ψ + φ = 0)] :
    jointPeriod ψ φ s = if ψ + φ = 0 then φ s else 0 := by
  unfold jointPeriod
  have h : ∀ x, ψ x * φ (x + s) = φ s * (ψ + φ) x := by
    intro x
    rw [map_add_eq_mul, AddChar.add_apply]
    ring
  simp_rw [h, ← Finset.mul_sum, AddChar.sum_eq_ite]
  split_ifs
  · field_simp [card_ne_zero_complex (G := G)]
  · simp

lemma jointPeriod_sum_left {ι : Type*} (t : Finset ι) (f : ι → G → ℂ) (g : G → ℂ) (s : G) :
    jointPeriod (fun x ↦ ∑ i ∈ t, f i x) g s = ∑ i ∈ t, jointPeriod (f i) g s := by
  unfold jointPeriod
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm, Finset.mul_sum]

lemma jointPeriod_sum_right {ι : Type*} (t : Finset ι) (f : G → ℂ) (g : ι → G → ℂ) (s : G) :
    jointPeriod f (fun x ↦ ∑ i ∈ t, g i x) s = ∑ i ∈ t, jointPeriod f (g i) s := by
  unfold jointPeriod
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]

lemma jointPeriod_const_mul_left (c : ℂ) (f g : G → ℂ) (s : G) :
    jointPeriod (fun x ↦ c * f x) g s = c * jointPeriod f g s := by
  unfold jointPeriod
  simp_rw [mul_assoc, ← Finset.mul_sum]
  ring

lemma jointPeriod_const_mul_right (c : ℂ) (f g : G → ℂ) (s : G) :
    jointPeriod f (fun x ↦ c * g x) s = c * jointPeriod f g s := by
  unfold jointPeriod
  have : ∀ x, f x * (c * g (x + s)) = c * (f x * g (x + s)) := fun x ↦ by ring
  simp_rw [this, ← Finset.mul_sum]
  ring

/-- **Character expansion of the joint period.**  Only the pairs `(ψ, -ψ)` contribute. -/
theorem jointPeriod_synth (a b : AddChar G ℂ → ℂ) (s : G) :
    jointPeriod (synth a) (synth b) s = ∑ ψ, a ψ * b (-ψ) * (-ψ) s := by
  classical
  unfold synth
  rw [jointPeriod_sum_left]
  refine Finset.sum_congr rfl fun ψ _ ↦ ?_
  rw [jointPeriod_const_mul_left, jointPeriod_sum_right]
  simp_rw [jointPeriod_const_mul_right, jointPeriod_char]
  rw [Finset.sum_eq_single (-ψ)]
  · simp only [add_neg_cancel, ite_true]
    ring
  · intro φ _ hφ
    have : ψ + φ ≠ 0 := by
      intro h
      exact hφ (eq_neg_of_add_eq_zero_right h)
    simp [this]
  · simp

/-- The mean of a Fourier synthesis is its coefficient at the trivial character. -/
theorem mean_synth (a : AddChar G ℂ → ℂ) : mean (synth a) = a 0 := by
  classical
  unfold mean synth
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum, AddChar.sum_eq_ite]
  rw [Finset.sum_eq_single (0 : AddChar G ℂ)]
  · simp only [ite_true]
    field_simp [card_ne_zero_complex (G := G)]
  · intro ψ _ hψ
    simp [hψ]
  · simp

/-- **The main term.**  The deviation of the joint period from the product of the means is
the sum over the nontrivial characters. -/
theorem jointPeriod_sub_mean_mul_mean (a b : AddChar G ℂ → ℂ) (s : G) :
    jointPeriod (synth a) (synth b) s - mean (synth a) * mean (synth b)
      = ∑ ψ ∈ univ.erase 0, a ψ * b (-ψ) * (-ψ) s := by
  classical
  rw [jointPeriod_synth, mean_synth, mean_synth, ← Finset.add_sum_erase _ _ (mem_univ 0)]
  simp

/-- **Weyl bound for the joint period.** -/
theorem norm_jointPeriod_sub_le (a b : AddChar G ℂ → ℂ) (s : G) :
    ‖jointPeriod (synth a) (synth b) s - mean (synth a) * mean (synth b)‖
      ≤ ∑ ψ ∈ univ.erase 0, ‖a ψ‖ * ‖b (-ψ)‖ := by
  classical
  rw [jointPeriod_sub_mean_mul_mean]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun ψ _ ↦ ?_)
  rw [norm_mul, norm_mul, AddChar.norm_apply, mul_one]

/-- Every function on `G` is a Fourier synthesis. -/
theorem exists_synth (f : G → ℂ) : ∃ a : AddChar G ℂ → ℂ, synth a = f := by
  classical
  refine ⟨fun ψ ↦ (complexBasis G).repr f ψ, ?_⟩
  have h := (complexBasis G).sum_repr f
  funext x
  have hx := congrFun h x
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, complexBasis_apply] at hx
  simpa [synth] using hx

end MixingConjecture
