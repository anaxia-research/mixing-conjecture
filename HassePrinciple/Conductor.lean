/-
The arithmetic of the conductor bound (Section 10 of the paper).
-/
import Mathlib

namespace HassePrinciple

/-- If `ℓ` has order `p - 1` modulo `p` and `0 < i ≤ d` with `d + 1 < p`, then
`ℓ^i ≢ 1 (mod p)`. Hence `p` does not divide `|GL_d(F_ℓ)|` and the wild inertia acts
trivially: the Swan conductor vanishes for `p > d + 1`. -/
theorem pow_ne_one_of_orderOf {p ℓ i d : ℕ} [Fact p.Prime]
    (hord : orderOf (ℓ : ZMod p) = p - 1) (hi : 0 < i) (hid : i ≤ d) (hdp : d + 1 < p) :
    (ℓ : ZMod p) ^ i ≠ 1 := by
  intro h
  have hdvd : p - 1 ∣ i := hord ▸ orderOf_dvd_of_pow_eq_one h
  have := Nat.le_of_dvd hi hdvd
  omega

/-- The conductor bound `κ(d, μ) = d (1 + 2μ)`. -/
def kappa (d μ : ℕ) : ℕ := d * (1 + 2 * μ)

theorem kappa_zero (d : ℕ) : kappa d 0 = d := by simp [kappa]

/-- `n = 6`, `b = 10`, `p = 11`, `ℓ = 2`: only `2^10 - 1 = 1023 = 3 · 11 · 31` is divisible
by `11` among `2^i - 1`, `1 ≤ i ≤ 10`, and exactly once; so `μ(10, 11) = 1` and
`κ(10, 11) = 30`. -/
theorem kappa_ten_eleven :
    (∀ i ∈ Finset.Icc 1 9, ¬ 11 ∣ 2 ^ i - 1) ∧ 11 ∣ 2 ^ 10 - 1 ∧ ¬ 121 ∣ 2 ^ 10 - 1 ∧
    kappa 10 1 = 30 := by
  decide

/-- `2` is a primitive root modulo `11`, `3` modulo `7`, and `2` modulo `5` and `3`. -/
theorem primitive_roots :
    orderOf (2 : ZMod 11) = 10 ∧ orderOf (3 : ZMod 7) = 6 ∧ orderOf (2 : ZMod 5) = 4 ∧
    orderOf (2 : ZMod 3) = 2 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
  · rw [orderOf_eq_iff (by norm_num)]
    refine ⟨by decide, ?_⟩
    intro m hm hm0
    interval_cases m <;> decide

/-- The counting step in the bound for the Swan conductor: if every `g i ≥ 1`, then the
sum of those `g i` with `g i ≥ 2` is at most `2 ∑ (g i - 1)`. -/
theorem sum_filter_le_two_mul {ι : Type*} (s : Finset ι) (g : ι → ℕ) :
    ((s.filter (fun i => 2 ≤ g i)).sum g) ≤ 2 * s.sum (fun i => g i - 1) := by
  calc (s.filter (fun i => 2 ≤ g i)).sum g
      ≤ (s.filter (fun i => 2 ≤ g i)).sum (fun i => 2 * (g i - 1)) := by
        apply Finset.sum_le_sum
        intro i hi
        have := (Finset.mem_filter.mp hi).2
        omega
    _ ≤ s.sum (fun i => 2 * (g i - 1)) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          (fun _ _ _ => Nat.zero_le _)
    _ = 2 * s.sum (fun i => g i - 1) := by rw [Finset.mul_sum]

/-- The final chain in the proof of the conductor bound: with `e ≥ 1` the ramification
index, `v` the valuation of the different, `S` the sum of the orders of the non-trivial
higher ramification groups and `k = v_p(e)`, the inequalities `S ≤ 2 (v - (e - 1))`
(Hilbert's formula) and `v ≤ e - 1 + e k` (the bound for the different) give
`d S / e ≤ 2 d k`. -/
theorem swan_chain {d e v S k : ℚ} (hd : 0 ≤ d) (he : 0 < e)
    (hS : S ≤ 2 * (v - (e - 1))) (hv : v ≤ e - 1 + e * k) :
    d * S / e ≤ 2 * d * k := by
  rw [div_le_iff₀ he]
  have : S ≤ 2 * (e * k) := by linarith
  nlinarith

/-- In the computation of the different through an Eisenstein polynomial, the term
`i a_i π^(i-1)` (`1 ≤ i ≤ e - 1`) has valuation `≡ i - 1 (mod e)` and the term `e π^(e-1)`
has valuation `≡ e - 1`; these residues are pairwise distinct. -/
theorem residues_distinct {e i j : ℕ} (hi : 1 ≤ i) (hie : i ≤ e) (hj : 1 ≤ j) (hje : j ≤ e)
    (h : (i - 1) % e = (j - 1) % e) : i = j := by
  have h1 : (i - 1) % e = i - 1 := Nat.mod_eq_of_lt (by omega)
  have h2 : (j - 1) % e = j - 1 := Nat.mod_eq_of_lt (by omega)
  omega

end HassePrinciple
