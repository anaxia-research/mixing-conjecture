import MixingConjecture.Subgroup
import MixingConjecture.Rates

/-!
# Sparse equidistribution

Let `G = Pic(𝒪_E)` act simply transitively on a packet of special points, and let `H ≤ G`
be a subgroup.  Expanding a test function along the packet in characters of `G`, the
coefficient at a nontrivial character `χ` is a Weyl sum, whose square is given by
Waldspurger's formula as a central value `L(1/2, π ⊗ θ_χ)` divided by `√D`.  The Lindelöf
bound gives `|c χ| ≤ A D^{-1/4+ε}`; the class number satisfies `h ≤ B D^{1/2+ε}`.  We show
that the average over any coset of a subgroup of size at least `D^{1/4+δ}` is then within
`A B D^{-(δ-2ε)}` of the mean.
-/

open Real Filter Topology

namespace MixingConjecture

variable {G : Type*} [AddCommGroup G] [Fintype G]

/-- **Sparse equidistribution of subgroup orbits.** -/
theorem sparse_equidistribution (H : AddSubgroup G) [Fintype H] (c : AddChar G ℂ → ℂ) (a : G)
    {D ε δ A B : ℝ} (hD : 1 ≤ D) (hA : 0 ≤ A)
    (hc : ∀ ψ, ψ ≠ 0 → ‖c ψ‖ ≤ A * D ^ (-(1 / 4 - ε)))
    (hG : (Fintype.card G : ℝ) ≤ B * D ^ (1 / 2 + ε))
    (hH : D ^ (1 / 4 + δ) ≤ Fintype.card H) :
    ‖cosetAverage H (synth c) a - c 0‖ ≤ A * B * D ^ (-(δ - 2 * ε)) := by
  have hD0 : 0 ≤ D := by linarith
  have hM0 : 0 ≤ A * D ^ (-(1 / 4 - ε)) := mul_nonneg hA (rpow_nonneg hD0 _)
  have h1 := norm_cosetAverage_sub_le H c a hM0 hc
  have h2 := sparse_exponent hD (Nat.cast_nonneg _) hG hH
  calc ‖cosetAverage H (synth c) a - c 0‖
      ≤ ((Fintype.card G : ℝ) / Fintype.card H) * (A * D ^ (-(1 / 4 - ε))) := h1
    _ = A * ((Fintype.card G : ℝ) / Fintype.card H * D ^ (-(1 / 4 - ε))) := by ring
    _ ≤ A * (B * D ^ (-(δ - 2 * ε))) := mul_le_mul_of_nonneg_left h2 hA
    _ = A * B * D ^ (-(δ - 2 * ε)) := by ring

/-- The bound of sparse equidistribution tends to zero when `2ε < δ`. -/
theorem tendsto_sparse_bound {ε δ A B : ℝ} (h : 2 * ε < δ) :
    Tendsto (fun D : ℝ ↦ A * B * D ^ (-(δ - 2 * ε))) atTop (𝓝 0) := by
  simpa using (tendsto_rpow_neg_atTop (by linarith : 0 < δ - 2 * ε)).const_mul (A * B)

end MixingConjecture
