import MixingConjecture.Rates

/-!
# The logical structure of the main theorems

Joint packets, test functions, discriminants and zeros of `L`-functions are abstract types
and functions.  The theorems of Blomer–Brumley–Khayutin (mixing under GRH and Ramanujan)
and of Blomer–Brumley–Radziwiłł (joinings under a zero-free region for `L(s, χ_{-D})`)
are recorded as named hypotheses, and so are the generalized Riemann hypothesis and the
Ramanujan conjecture, which the paper takes from the `GL(n)` library, and the quasi-Riemann
bound `Re ρ ≤ 7/8` for the zeros of Dirichlet `L`-functions, which the paper takes from
OpenAI's theorem.  From these we derive:

* the mixing theorem with a rate that is uniform in the shift, and its limit form: the
  deviation tends to zero whenever the minimal norm `q` and the discriminant `D` tend to
  infinity;
* the joinings theorem for every sequence of discriminants, by checking that the
  quasi-Riemann bound (and a fortiori GRH) gives the zero-free region with the scale
  `ψ(D) = log D / (200 log log D)`.
-/

open Real Filter Topology

namespace MixingConjecture

/-! ### Mixing -/

/-- A family of joint Heegner packets with a fixed test function.  For each index `i`:
the discriminant `D`, the minimal norm `q` of an integral ideal in the shifting class, and
the deviation `|P^Δ(φ; s) - ∫ φ|` of the joint period from the product measure. -/
structure MixingFamily where
  Ix : Type*
  disc : Ix → ℝ
  minNorm : Ix → ℝ
  err : Ix → ℝ
  one_le_disc : ∀ i, 1 ≤ disc i
  minNorm_nonneg : ∀ i, 0 ≤ minNorm i
  err_nonneg : ∀ i, 0 ≤ err i

namespace MixingFamily

variable (M : MixingFamily)

/-- The two-range bound `|P^Δ(φ; s) - ∫ φ| ≪_ε h_ε(q, D)` for every `ε > 0`. -/
def TwoRangeBound : Prop :=
  ∀ ε > 0, ∃ C : ℝ, ∀ i, M.err i ≤ C * rate ε (M.minNorm i) (M.disc i)

/-- **Uniform rate.**  `|P^Δ(φ; s) - ∫ φ| ≪_ε q^{-1/2+ε} + D^{-ε} + (log D)^{-1/18+4ε}`. -/
theorem uniform_bound (h : M.TwoRangeBound) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ i, M.err i ≤ C * (M.minNorm i ^ (-(1 / 2 - ε)) + M.disc i ^ (-ε)
      + Real.log (M.disc i) ^ (-(1 / 18 - 4 * ε))) := by
  obtain ⟨C₁, h₁⟩ := h ε hε
  obtain ⟨C₂, h₂⟩ := h (4 * ε) (by linarith)
  refine ⟨max (max C₁ C₂) 0, le_max_right _ _, fun i ↦ ?_⟩
  have hr1 := rate_nonneg (ε := ε) (M.minNorm_nonneg i) (M.one_le_disc i)
  have hr2 := rate_nonneg (ε := 4 * ε) (M.minNorm_nonneg i) (M.one_le_disc i)
  have e1 : M.err i ≤ max (max C₁ C₂) 0 * rate ε (M.minNorm i) (M.disc i) :=
    (h₁ i).trans (mul_le_mul_of_nonneg_right
      (le_trans (le_max_left _ _) (le_max_left _ _)) hr1)
  have e2 : M.err i ≤ max (max C₁ C₂) 0 * rate (4 * ε) (M.minNorm i) (M.disc i) :=
    (h₂ i).trans (mul_le_mul_of_nonneg_right
      (le_trans (le_max_right _ _) (le_max_left _ _)) hr2)
  have hmin : M.err i ≤ max (max C₁ C₂) 0 *
      min (rate ε (M.minNorm i) (M.disc i)) (rate (4 * ε) (M.minNorm i) (M.disc i)) := by
    rcases min_choice (rate ε (M.minNorm i) (M.disc i))
        (rate (4 * ε) (M.minNorm i) (M.disc i)) with hm | hm
    · rw [hm]; exact e1
    · rw [hm]; exact e2
  exact hmin.trans (mul_le_mul_of_nonneg_left
    (min_rate_le hε.le (M.minNorm_nonneg i) (M.one_le_disc i)) (le_max_right _ _))

/-- **Limit form.**  The deviation tends to zero along every sequence with `q → ∞` and
`D → ∞`. -/
theorem tendsto_err (h : M.TwoRangeBound) (u : ℕ → M.Ix)
    (hq : Tendsto (M.minNorm ∘ u) atTop atTop) (hD : Tendsto (M.disc ∘ u) atTop atTop) :
    Tendsto (M.err ∘ u) atTop (𝓝 0) := by
  obtain ⟨C, -, hC⟩ := M.uniform_bound h (ε := 1 / 100) (by norm_num)
  have hlim := ((tendsto_uniform_rate (ε := 1 / 100) (by norm_num) (by norm_num)).comp
    (hq.prodMk hD)).const_mul C
  rw [mul_zero] at hlim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
    (fun n ↦ M.err_nonneg _) (fun n ↦ ?_)
  exact hC (u n)

end MixingFamily

/-- **Mixing theorem, logical form.**  GRH and the Ramanujan conjecture (from the `GL(n)`
library) and the theorem of Blomer–Brumley–Khayutin give the mixing conjecture along every
sequence with `q → ∞` and `D → ∞`. -/
theorem mixing (M : MixingFamily) (GRH Ramanujan : Prop) (hGRH : GRH) (hRam : Ramanujan)
    (hBBK : GRH → Ramanujan → M.TwoRangeBound) (u : ℕ → M.Ix)
    (hq : Tendsto (M.minNorm ∘ u) atTop atTop) (hD : Tendsto (M.disc ∘ u) atTop atTop) :
    Tendsto (M.err ∘ u) atTop (𝓝 0) :=
  M.tendsto_err (hBBK hGRH hRam) u hq hD

/-! ### Joinings -/

/-- The region `Re s ≥ 1 - 20 ψ log ψ / L`, `|Im s| ≤ 2 ψ² / L` with `L = log D`. -/
def region (Ψ : ℝ → ℝ) (L : ℝ) : Set ℂ :=
  {s | 1 - 20 * Ψ L * Real.log (Ψ L) / L ≤ s.re ∧ |s.im| ≤ 2 * Ψ L ^ 2 / L}

/-- A family of joint packets on a product of two quaternionic varieties with a fixed test
function.  For each index: the discriminant `D`, the set of zeros of `L(s, χ_{-D})`, and
the deviation of the joint period from the product measure. -/
structure JoiningFamily where
  Ix : Type*
  disc : Ix → ℝ
  zeros : Ix → Set ℂ
  err : Ix → ℝ

namespace JoiningFamily

variable (J : JoiningFamily)

/-- The theorem of Blomer–Brumley–Radziwiłł: if `ψ → ∞`, `ψ = o(log D)`, `ψ ≥ 1` and
`L(s, χ_{-D})` has no zero in the region defined by `ψ`, then the joint packets
equidistribute. -/
def ZeroFreeCriterion : Prop :=
  ∀ Ψ : ℝ → ℝ, Tendsto Ψ atTop atTop → Tendsto (fun L ↦ Ψ L / L) atTop (𝓝 0) →
    ∀ u : ℕ → J.Ix, Tendsto (J.disc ∘ u) atTop atTop →
      (∀ᶠ n in atTop, 1 ≤ Ψ (Real.log (J.disc (u n))) ∧
        J.zeros (u n) ∩ region Ψ (Real.log (J.disc (u n))) = ∅) →
      Tendsto (J.err ∘ u) atTop (𝓝 0)

/-- The quasi-Riemann bound for the `L`-functions `L(s, χ_{-D})`: every zero in the family
has real part at most `7/8`. -/
def QuasiRH : Prop := ∀ i, ∀ ρ ∈ J.zeros i, ρ.re ≤ 7 / 8

/-- The Riemann hypothesis for the `L`-functions `L(s, χ_{-D})`: every zero in the family
has real part at most `1/2`. -/
def RH : Prop := ∀ i, ∀ ρ ∈ J.zeros i, ρ.re ≤ 1 / 2

/-- The Riemann hypothesis implies the quasi-Riemann bound. -/
theorem quasiRH_of_RH (hRH : J.RH) : J.QuasiRH := fun i ρ hρ ↦ (hRH i ρ hρ).trans (by norm_num)

/-- Under the quasi-Riemann bound the region defined by `ψ(D) = log D / (200 log log D)` is
free of zeros. -/
theorem zeros_inter_region_eq_empty (hQ : J.QuasiRH) (i : J.Ix) {L : ℝ} (hL : 2000 ≤ L) :
    J.zeros i ∩ region scale L = ∅ := by
  ext ρ
  simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and]
  intro hρ hreg
  rw [region, Set.mem_ofPred_eq] at hreg
  have h1 := hQ i ρ hρ
  have h2 := region_edge hL
  linarith [hreg.1]

/-- **Joinings theorem, logical form.**  The quasi-Riemann bound and the theorem of
Blomer–Brumley–Radziwiłł give equidistribution of the joint packets along every sequence of
discriminants. -/
theorem joinings (hQ : J.QuasiRH) (hBBR : J.ZeroFreeCriterion) (u : ℕ → J.Ix)
    (hD : Tendsto (J.disc ∘ u) atTop atTop) : Tendsto (J.err ∘ u) atTop (𝓝 0) := by
  apply hBBR scale tendsto_scale_atTop tendsto_scale_div_self u hD
  have hL : Tendsto (fun n ↦ Real.log (J.disc (u n))) atTop atTop :=
    Real.tendsto_log_atTop.comp hD
  filter_upwards [hL.eventually_ge_atTop 2000] with n hn
  exact ⟨one_le_scale hn, J.zeros_inter_region_eq_empty hQ (u n) hn⟩

/-- The same conclusion under the Riemann hypothesis for `L(s, χ_{-D})`. -/
theorem joinings_of_RH (hRH : J.RH) (hBBR : J.ZeroFreeCriterion) (u : ℕ → J.Ix)
    (hD : Tendsto (J.disc ∘ u) atTop atTop) : Tendsto (J.err ∘ u) atTop (𝓝 0) :=
  J.joinings (J.quasiRH_of_RH hRH) hBBR u hD

end JoiningFamily

end MixingConjecture
