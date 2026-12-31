/-
The complete exponential sum modulo a prime (Lemma 8.2 of the paper), proved for an
arbitrary homogeneous cubic function on `(ZMod p)^n` and a primitive additive character.
-/
import Mathlib

namespace HassePrinciple

open Finset

variable {p : ℕ} [hp : Fact p.Prime] {n : ℕ}

/-- The pairing `c · x = ∑ c_i x_i`. -/
def dot (c x : Fin n → ZMod p) : ZMod p := ∑ i, c i * x i

theorem dot_smul_right (l : ZMod p) (c x : Fin n → ZMod p) :
    dot c (l • x) = l * dot c x := by
  simp only [dot, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl (fun i _ => by ring)

theorem addChar_sum {ι : Type*} (ψ : AddChar (ZMod p) ℂ) (s : Finset ι) (f : ι → ZMod p) :
    ψ (∑ i ∈ s, f i) = ∏ i ∈ s, ψ (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.prod_insert ha, AddChar.map_add_eq_mul, ih]

/-- The sum of `ψ(c · x)` over all `x` vanishes for `c ≠ 0`. -/
theorem sum_dot_eq_zero (ψ : AddChar (ZMod p) ℂ) (hψ : ψ.IsPrimitive)
    {c : Fin n → ZMod p} (hc : c ≠ 0) : ∑ x : Fin n → ZMod p, ψ (dot c x) = 0 := by
  obtain ⟨i, hi⟩ : ∃ i, c i ≠ 0 := by
    by_contra h
    exact hc (funext fun j => by_contra fun hj => h ⟨j, hj⟩)
  have h1 : ∀ x : Fin n → ZMod p, ψ (dot c x) = ∏ j, ψ (c j * x j) := fun x => by
    simp only [dot]; exact addChar_sum ψ _ _
  simp_rw [h1]
  rw [← Fintype.prod_sum (fun j (y : ZMod p) => ψ (c j * y))]
  apply Finset.prod_eq_zero (Finset.mem_univ i)
  have := AddChar.sum_mulShift (c i) hψ
  simp only [hi, ite_false] at this
  simpa [mul_comm] using this

/-- Orthogonality: `∑_a ψ(a t) = p` if `t = 0` and `0` otherwise. -/
theorem sum_mul_eq (ψ : AddChar (ZMod p) ℂ) (hψ : ψ.IsPrimitive) (t : ZMod p) :
    ∑ a : ZMod p, ψ (a * t) = if t = 0 then (p : ℂ) else 0 := by
  rw [AddChar.sum_mulShift t hψ, ZMod.card]
  split_ifs <;> simp

/-- Scaling invariance of the sum over the zeros of a homogeneous cubic `F`. -/
theorem sum_zeros_scale (ψ : AddChar (ZMod p) ℂ) (F : (Fin n → ZMod p) → ZMod p)
    (hF : ∀ (l : ZMod p) x, F (l • x) = l ^ 3 * F x) (c : Fin n → ZMod p)
    {l : ZMod p} (hl : l ≠ 0) :
    ∑ x ∈ univ.filter (fun x => F x = 0), ψ (l * dot c x) =
      ∑ x ∈ univ.filter (fun x => F x = 0), ψ (dot c x) := by
  simp_rw [← dot_smul_right]
  apply Finset.sum_nbij' (fun x => l • x) (fun y => l⁻¹ • y)
  · intro x hx
    simp only [mem_filter, mem_univ, true_and] at hx ⊢
    rw [hF, hx, mul_zero]
  · intro y hy
    simp only [mem_filter, mem_univ, true_and] at hy ⊢
    rw [hF, hy, mul_zero]
  · intro x _
    simp [smul_smul, inv_mul_cancel₀ hl]
  · intro y _
    simp [smul_smul, mul_inv_cancel₀ hl]
  · intro x _
    rfl

/-- **Lemma 8.2.** For a homogeneous cubic function `F` on `(ZMod p)^n`, a primitive
additive character `ψ` and `c ≠ 0`,
`(p - 1) ∑_{a ≠ 0} ∑_x ψ(a F(x) + c·x) = p (p N_c - N)`, where `N` is the number of zeros
of `F` and `N_c` the number of common zeros of `F` and `c · x`. In projective terms,
`N = 1 + (p-1) ρ(p)` and `N_c = 1 + (p-1) ρ(c;p)`, this is
`S_p(c) = p (1 + p ρ(c;p) - ρ(p))`. -/
theorem exp_sum_prime (ψ : AddChar (ZMod p) ℂ) (hψ : ψ.IsPrimitive)
    (F : (Fin n → ZMod p) → ZMod p) (hF : ∀ (l : ZMod p) x, F (l • x) = l ^ 3 * F x)
    {c : Fin n → ZMod p} (hc : c ≠ 0) :
    ((p : ℂ) - 1) * ∑ a ∈ univ.erase (0 : ZMod p), ∑ x, ψ (a * F x + dot c x) =
      p * (p * ((univ.filter (fun x => F x = 0 ∧ dot c x = 0)).card : ℂ)
        - (univ.filter (fun x => F x = 0)).card) := by
  classical
  set Z := univ.filter (fun x : Fin n → ZMod p => F x = 0) with hZ
  set T := ∑ x ∈ Z, ψ (dot c x) with hT
  -- step 1: the full sum over `a` is `p T`
  have hfull : ∑ a : ZMod p, ∑ x, ψ (a * F x + dot c x) = p * T := by
    rw [Finset.sum_comm]
    have : ∀ x : Fin n → ZMod p, ∑ a : ZMod p, ψ (a * F x + dot c x) =
        ψ (dot c x) * (if F x = 0 then (p : ℂ) else 0) := by
      intro x
      simp_rw [AddChar.map_add_eq_mul]
      rw [← Finset.sum_mul, sum_mul_eq ψ hψ, mul_comm]
    simp_rw [this, mul_ite, mul_zero]
    rw [← Finset.sum_filter, hT, Finset.mul_sum]
    exact Finset.sum_congr rfl (fun x _ => mul_comm _ _)
  -- step 2: remove `a = 0`
  have hrest : ∑ a ∈ univ.erase (0 : ZMod p), ∑ x, ψ (a * F x + dot c x) = p * T := by
    have h0 := Finset.add_sum_erase (univ : Finset (ZMod p))
      (fun a => ∑ x, ψ (a * F x + dot c x)) (mem_univ 0)
    simp only [zero_mul, zero_add] at h0
    rw [sum_dot_eq_zero ψ hψ hc, zero_add] at h0
    rw [h0, hfull]
  -- step 3: `(p - 1) T = p N_c - N`
  have hcard : ((univ.erase (0 : ZMod p)).card : ℂ) = (p : ℂ) - 1 := by
    rw [card_erase_of_mem (mem_univ _), card_univ, ZMod.card]
    have : 1 ≤ p := hp.out.one_lt.le
    push_cast [this]
    ring
  have hscale : ((p : ℂ) - 1) * T =
      ∑ l ∈ univ.erase (0 : ZMod p), ∑ x ∈ Z, ψ (l * dot c x) := by
    rw [← hcard, ← nsmul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_congr rfl (fun l hl => ?_)
    rw [sum_zeros_scale ψ F hF c (Finset.ne_of_mem_erase hl)]
  have hinner : ∀ x : Fin n → ZMod p, ∑ l ∈ univ.erase (0 : ZMod p), ψ (l * dot c x) =
      (if dot c x = 0 then (p : ℂ) else 0) - 1 := by
    intro x
    have h0 := Finset.add_sum_erase (univ : Finset (ZMod p))
      (fun l => ψ (l * dot c x)) (mem_univ 0)
    simp only [zero_mul, AddChar.map_zero_eq_one] at h0
    rw [sum_mul_eq ψ hψ] at h0
    rw [← h0]; ring
  have hT2 : ((p : ℂ) - 1) * T =
      p * ((univ.filter (fun x => F x = 0 ∧ dot c x = 0)).card : ℂ) - Z.card := by
    rw [hscale, Finset.sum_comm]
    simp_rw [hinner]
    rw [Finset.sum_sub_distrib, Finset.sum_ite, Finset.sum_const_zero, add_zero,
      Finset.sum_const, Finset.sum_const, Finset.filter_filter, nsmul_eq_mul, nsmul_eq_mul,
      mul_one, mul_comm]
  rw [hrest, hZ] at *
  rw [show ((p : ℂ) - 1) * (p * T) = p * (((p : ℂ) - 1) * T) by ring, hT2]
