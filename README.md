# Simultaneous equidistribution and effective mixing: Lean formalisation

This repository contains the Lean 4 formalisation that accompanies the paper

> Deep Bhattacharjee, *Proof of the Simultaneous Equidistribution Conjecture for Heegner Packets and of Effective Mixing on Arithmetic Surfaces* (2026).

The paper proves the simultaneous equidistribution conjecture of Michel and Venkatesh for Heegner packets in products of two quaternionic varieties over Q along all fundamental discriminants, the Aka–Einsiedler–Shapira conjecture for squarefree integers and the joint equidistribution of supersingular reductions of CM elliptic curves at two primes; the mixing conjecture on compact arithmetic surfaces with a rate uniform in the discriminant and the shift; and sparse equidistribution for subgroups of index up to the fourth root of the discriminant.

The formalisation covers the finite Fourier analysis on class groups, the bookkeeping of the rates, and the logical structure of the deductions. The analytic inputs (the cited theorems of Blomer–Brumley, Blomer–Brumley–Khayutin and Blomer–Brumley–Radziwiłł, the quasi-Riemann hypothesis of OpenAI, and the generalised Riemann hypothesis and Ramanujan conjecture from the GL(n) library) enter as named assumptions; everything else is proved.

## Closure map

| Paper | Statement | Lean |
|---|---|---|
| Lemma 19.1 (coset averages) | characters trivial on a subgroup H number [A : H]; the average over a coset sees only them; the deviation is at most [A : H] times the largest non-trivial coefficient | `MixingConjecture/Subgroup.lean`: `card_annihilator_mul_card`, `cosetAverage_synth`, `norm_cosetAverage_sub_le` |
| Lemma 19.2 (Parseval for joint periods) | the joint average of two Fourier syntheses is a sum over the pairs of characters (ψ, −ψ); its distance from the product of means is bounded by the off-diagonal coefficients | `MixingConjecture/JointPeriod.lean`: `jointPeriod_synth`, `norm_jointPeriod_sub_le` |
| Lemma 6.2 (uniform rate) | the two-range rate at ε and 4ε gives q^(−1/2+ε) + D^(−ε) + (log D)^(−1/18+4ε), which tends to 0 | `MixingConjecture/Rates.lean`: `min_rate_le`, `tendsto_uniform_rate` |
| Lemma 5.7 (zero-free region) | for L = log D ≥ 2000 and ψ = L/(200 log L), the region of the joinings criterion lies in Re s ≥ 9/10; ψ → ∞ and ψ/L → 0 | `MixingConjecture/Rates.lean`: `scale_bound`, `region_edge`, `tendsto_scale_atTop`, `tendsto_scale_div_self` |
| Theorem 10.1 (sparse equidistribution), last step | twisted periods ≪ D^(−1/4+ε), class number ≪ D^(1/2+ε) and \|G\| ≥ D^(1/4+δ) give the error D^(−(δ−2ε)) | `MixingConjecture/Sparse.lean`: `sparse_equidistribution`, `tendsto_sparse_bound` |
| Theorem 6.1 (mixing), logical form | the two-range bound under GRH and Ramanujan gives convergence along every sequence with q → ∞ | `MixingConjecture/Skeleton.lean`: `MixingFamily.uniform_bound`, `MixingFamily.tendsto_err`, `mixing` |
| Theorem 7.1 (simultaneous equidistribution), logical form | the quasi-Riemann hypothesis (no zero of L(s, χ_{−D}) with Re s > 7/8) verifies the zero-free criterion for every discriminant; RH implies it | `MixingConjecture/Skeleton.lean`: `JoiningFamily.zeros_inter_region_eq_empty`, `JoiningFamily.joinings`, `JoiningFamily.quasiRH_of_RH`, `JoiningFamily.joinings_of_RH` |

## Axioms

Every theorem depends only on the three standard axioms `propext`, `Classical.choice` and `Quot.sound`, and the development contains no `sorry`. To check:

```
lake build
lake env lean Axioms.lean
```

## Build

Lean `v4.34.1` (see `lean-toolchain`) with Mathlib pinned in `lake-manifest.json`.

```
lake exe cache get
lake build
```

## Author

Deep Bhattacharjee.

## License

MIT (see `LICENSE`).
