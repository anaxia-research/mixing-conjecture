/-
Conductor arithmetic (Lemma 9.1 and the proof of Theorem D in Section 9).
-/
import Mathlib

namespace Paramodularity

/-- Theorem D, `B_N = ∅`: if `N = n^2 m` with `m ∣ gcd(30, n)` (Brumer–Kramer, Prop. 8.4,
after `N_B = N^2 = n^4 m^2`) and `N` is squarefree, then `N = 1`. -/
theorem qm_level_eq_one (n m N : ℕ) (hN : N = n ^ 2 * m) (hm : m ∣ Nat.gcd 30 n)
    (hsf : Squarefree N) : N = 1 := by
  have hn : IsUnit n := hsf n ⟨m, by rw [hN]; ring⟩
  rw [Nat.isUnit_iff] at hn
  subst hn
  have : m ∣ 1 := by simpa using hm
  rw [Nat.dvd_one] at this
  simp [hN, this]

/-- Lemma 9.1: Grothendieck's formula `f = t + 2u + δ` with `f = 1`, together with the fact that
wild ramification (`δ > 0`) forces `V^{I} ≠ V`, i.e. `t + 2u ≥ 1`, gives `t = 1`, `u = 0`,
`δ = 0`. -/
theorem toric_rank_one (t u δ : ℕ) (hf : t + 2 * u + δ = 1) (hw : 0 < δ → 1 ≤ t + 2 * u) :
    t = 1 ∧ u = 0 ∧ δ = 0 := by
  omega

/-- Lemma 9.1: conductors multiply in an isogeny decomposition `E₁ × E₂`; for prime `N`
one factor has conductor `1`. -/
theorem factor_prime {p a b : ℕ} (hp : p.Prime) (h : a * b = p) : a = 1 ∨ b = 1 := by
  have := (Nat.prime_mul_iff.mp (h ▸ hp))
  omega

/-- Lemma 9.1 for `N = 249 = 3 · 83`: one factor has conductor at most `3`. -/
theorem factor_249 (a b : ℕ) (h : a * b = 249) : a ≤ 3 ∨ b ≤ 3 := by
  have ha : a ∈ Nat.divisors 249 := Nat.mem_divisors.mpr ⟨⟨b, h.symm⟩, by norm_num⟩
  rw [show Nat.divisors 249 = {1, 3, 83, 249} by decide] at ha
  simp only [Finset.mem_insert, Finset.mem_singleton] at ha
  rcases ha with rfl | rfl | rfl | rfl <;> omega

/-- Lemma 9.1 for `N = 295 = 5 · 59`: one factor has conductor at most `5`. -/
theorem factor_295 (a b : ℕ) (h : a * b = 295) : a ≤ 5 ∨ b ≤ 5 := by
  have ha : a ∈ Nat.divisors 295 := Nat.mem_divisors.mpr ⟨⟨b, h.symm⟩, by norm_num⟩
  rw [show Nat.divisors 295 = {1, 5, 59, 295} by decide] at ha
  simp only [Finset.mem_insert, Finset.mem_singleton] at ha
  rcases ha with rfl | rfl | rfl | rfl <;> omega

/-- The levels of Theorem D are squarefree: the nine levels of `𝓔` and their factorisations. -/
theorem levels_squarefree :
    Squarefree 249 ∧ Squarefree 295 ∧ Nat.Prime 277 ∧ Nat.Prime 349 ∧ Nat.Prime 353 ∧
      Nat.Prime 389 ∧ Nat.Prime 461 ∧ Nat.Prime 523 ∧ Nat.Prime 587 ∧
      249 = 3 * 83 ∧ 295 = 5 * 59 := by
  refine ⟨?_, ?_, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num⟩
  · rw [show (249 : ℕ) = 3 * 83 by norm_num]
    exact (Nat.squarefree_mul_iff.mpr ⟨by norm_num, Nat.prime_three.squarefree,
      (by norm_num : Nat.Prime 83).squarefree⟩)
  · rw [show (295 : ℕ) = 5 * 59 by norm_num]
    exact (Nat.squarefree_mul_iff.mpr ⟨by norm_num, Nat.prime_five.squarefree,
      (by norm_num : Nat.Prime 59).squarefree⟩)

/-- Theorem D, counting: an injection from a finite set with at least `k` elements into one with
at most `k` elements is a bijection. -/
theorem bijective_of_injective_card {α β : Type*} [Fintype α] [Fintype β] (f : α → β)
    (hf : Function.Injective f) (k : ℕ) (hβ : Fintype.card β ≤ k) (hα : k ≤ Fintype.card α) :
    Function.Bijective f :=
  (Fintype.bijective_iff_injective_and_card f).mpr
    ⟨hf, le_antisymm (Fintype.card_le_of_injective f hf) (hβ.trans hα)⟩

end Paramodularity
