# Lean formalisations of the research programmes of Deep Bhattacharjee (2026)

This repository holds one Lean 4 library for each programme: `MixingConjecture/` for Programme 1, `HassePrinciple/` for Programme 2 and `Paramodularity/` for Programme 3.

## Programme 1: the simultaneous equidistribution conjecture of Michel–Venkatesh

The library `MixingConjecture/` accompanies the paper

> Deep Bhattacharjee, *Proof of the Simultaneous Equidistribution Conjecture of Michel–Venkatesh*, alphaXiv (2026), [doi:10.83249/mm4b-9k87](https://doi.org/10.83249/mm4b-9k87).

The paper proves the simultaneous equidistribution conjecture of Michel and Venkatesh for Heegner packets in products of two quaternionic varieties over Q along all fundamental discriminants, the Aka–Einsiedler–Shapira conjecture for squarefree integers and the joint equidistribution of supersingular reductions of CM elliptic curves at two primes; the mixing conjecture on compact arithmetic surfaces with a rate uniform in the discriminant and the shift; and sparse equidistribution for subgroups of index up to the fourth root of the discriminant.

The formalisation covers the finite Fourier analysis on class groups, the bookkeeping of the rates, and the logical structure of the deductions. The analytic inputs (the cited theorems of Blomer–Brumley, Blomer–Brumley–Khayutin and Blomer–Brumley–Radziwiłł, the quasi-Riemann hypothesis of OpenAI, and the generalised Riemann hypothesis and Ramanujan conjecture from the GL(n) library) enter as named assumptions; everything else is proved.

### Closure map (Programme 1)

| Paper | Statement | Lean |
|---|---|---|
| Lemma 19.1 (coset averages) | characters trivial on a subgroup H number [A : H]; the average over a coset sees only them; the deviation is at most [A : H] times the largest non-trivial coefficient | `MixingConjecture/Subgroup.lean`: `card_annihilator_mul_card`, `cosetAverage_synth`, `norm_cosetAverage_sub_le` |
| Lemma 19.2 (Parseval for joint periods) | the joint average of two Fourier syntheses is a sum over the pairs of characters (ψ, −ψ); its distance from the product of means is bounded by the off-diagonal coefficients | `MixingConjecture/JointPeriod.lean`: `jointPeriod_synth`, `norm_jointPeriod_sub_le` |
| Lemma 6.2 (uniform rate) | the two-range rate at ε and 4ε gives q^(−1/2+ε) + D^(−ε) + (log D)^(−1/18+4ε), which tends to 0 | `MixingConjecture/Rates.lean`: `min_rate_le`, `tendsto_uniform_rate` |
| Lemma 5.7 (zero-free region) | for L = log D ≥ 2000 and ψ = L/(200 log L), the region of the joinings criterion lies in Re s ≥ 9/10; ψ → ∞ and ψ/L → 0 | `MixingConjecture/Rates.lean`: `scale_bound`, `region_edge`, `tendsto_scale_atTop`, `tendsto_scale_div_self` |
| Theorem 10.1 (sparse equidistribution), last step | twisted periods ≪ D^(−1/4+ε), class number ≪ D^(1/2+ε) and \|G\| ≥ D^(1/4+δ) give the error D^(−(δ−2ε)) | `MixingConjecture/Sparse.lean`: `sparse_equidistribution`, `tendsto_sparse_bound` |
| Theorem 6.1 (mixing), logical form | the two-range bound under GRH and Ramanujan gives convergence along every sequence with q → ∞ | `MixingConjecture/Skeleton.lean`: `MixingFamily.uniform_bound`, `MixingFamily.tendsto_err`, `mixing` |
| Theorem 7.1 (simultaneous equidistribution), logical form | the quasi-Riemann hypothesis (no zero of L(s, χ_{−D}) with Re s > 7/8) verifies the zero-free criterion for every discriminant; RH implies it | `MixingConjecture/Skeleton.lean`: `JoiningFamily.zeros_inter_region_eq_empty`, `JoiningFamily.joinings`, `JoiningFamily.quasiRH_of_RH`, `JoiningFamily.joinings_of_RH` |

## Programme 2: the Hasse principle for cubic forms in eight variables

The library `HassePrinciple/` accompanies the paper

> Deep Bhattacharjee, *Proof of the Hasse Principle for Cubic Forms in Eight Variables*, alphaXiv (2026), [alphaxiv.org/abs/2612.hasse-principle-cubic-forms-eight-variables](https://www.alphaxiv.org/abs/2612.hasse-principle-cubic-forms-eight-variables).

The paper proves the Hasse–Weil hypothesis of Hooley and Heath-Brown (analytic continuation, functional equation and Riemann hypothesis, with a uniform conductor bound) for the hyperplane sections of every nonsingular cubic hypersurface in an even number of variables, and deduces: the Hasse principle for nonsingular cubic forms in eight variables with an asymptotic formula; the almost-all representation theorem for nonsingular quaternary cubic forms; Hypothesis K* of Hardy and Littlewood for cubes; the bound for diagonal quaternary cubic forms; and the asymptotic formulae for sums of seven and eight cubes.

The formalisation covers the prime-modulus identity between the exponential sums of the circle method and point counts, the arithmetic of the conductor bound, the Betti and Hodge numbers, the local arithmetic of the seven-cube singular series, the elementary analytic inequalities, and the logical structure of the deductions. The reciprocity theorem of the GL(n) library and the circle-method theorems of Heath-Brown and Hooley enter as named assumptions; everything else is proved.

### Closure map (Programme 2)

| Paper | Statement | Lean |
|---|---|---|
| Lemma 8.2 (prime moduli) | for a cubic F on (Z/pZ)^n, a primitive additive character ψ and c ≠ 0: (p−1) Σ_{a≠0} Σ_x ψ(aF(x)+c·x) = p(p·N_c − N); vanishing of Σ_x ψ(c·x); scaling invariance | `HassePrinciple/ExpSums.lean`: `exp_sum_prime`, `sum_dot_eq_zero`, `sum_mul_eq`, `sum_zeros_scale`, `addChar_sum` |
| Lemma 8.2, Proposition 8.4 (normalisation) | 1 + p(p^(n−2)−1)/(p−1) − (p^(n−1)−1)/(p−1) = 0; point counts on lines through the origin | `HassePrinciple/Analytic.lean`: `lefschetz_normalisation`, `point_count_identity`, `scaling_count` |
| Proposition 9.3 (Betti and Hodge numbers) | b = 2, 10, 42 and b' = 6, 22, 86; 3 divides 2^(n−1)−2 and 2^n+2 for even n; the roots-of-unity filter for 3 ≤ N ≤ 12; Hodge numbers 1, 5, 21; Euler characteristics 0, −6, −36 | `HassePrinciple/Numbers.lean`: `bettiSection_values`, `bettiPrim_values`, `three_dvd_betti`, `primSum_formula`, `hodge_values`, `hodge_sum`, `euler_characteristics` |
| Theorem 10.5 and (10.1) (conductor bound) | a primitive root ℓ has ℓ^i ≠ 1 mod p for 0 < i ≤ d < p−1, so μ(d,p) = 0 for p > d+1; Σ_{\|G_i\|≥2} \|G_i\| ≤ 2Σ(\|G_i\|−1); the final chain of inequalities | `HassePrinciple/Conductor.lean`: `pow_ne_one_of_orderOf`, `kappa`, `kappa_zero`, `sum_filter_le_two_mul`, `swan_chain` |
| Lemma 10.3 (different), Remark 10.6 | the residues i−1 (1 ≤ i ≤ e−1) and e−1 are distinct mod e; least primitive roots 3, 2, 2, 3, 2 for p = 2, 3, 5, 7, 11; κ(10, 11) = 30 | `HassePrinciple/Conductor.lean`: `residues_distinct`, `primitive_roots`, `kappa_ten_eleven` |
| Proposition 12.1 (singular series) | cubes modulo 9; cubing is injective on Z/pZ when 3 ∤ p−1; the Cauchy–Davenport count; the density bounds 3^(−11) and p^(−6) | `HassePrinciple/SevenCubes.lean`: `cube_unit_mod_nine`, `cube_mod_nine`, `residue_mod_nine`, `cube_injective`, `cauchy_davenport_count`, `density_bounds`, `singular_series_exponent` |
| Theorem 12.5, Theorem E(i) (exponents) | 4/3 − 1/72 and the error terms N^(4/3−1/54), N^(7/6); 1/4 + 1 = 5/4 and 11/9 < 5/4 < 99/76 | `HassePrinciple/Numbers.lean`: `exponents`, `seven_cubes_exponents` |
| Lemma 11.5 and Theorem 11.6 (Perron, partial sums) | \|log u\| ≥ \|u−1\|/2 on [1/2, 2]; (1−2^(−1/2))^(−1) ≤ 4; 2·16^(−1/2) = 1/2 | `HassePrinciple/Analytic.lean`: `abs_log_ge`, `bad_factor_bound`, `threshold` |
| Theorem C (three cubes) | the Cauchy–Schwarz step (Σ r)^2 ≤ #support · Σ r^2 and the final inequality | `HassePrinciple/Analytic.lean`: `sq_sum_le_card_mul`, `many_sums` |
| Theorem A, logical form | Theorem F with Heath-Brown (n ≥ 10), Hooley (n = 9) and Hooley's conditional theorem (n = 8) gives the Hasse principle for n ≥ 8 | `HassePrinciple/Skeleton.lean`: `CubicForms`, `TheoremF`, `CircleMethod`, `theoremA` |
| Theorems C, D, E, logical form | Hypothesis HW for the sections of x₁³+⋯+x₆³ and for diagonal quaternary forms gives K*, the quaternary bound and the seven-cube formula | `HassePrinciple/Skeleton.lean`: `theoremsCDE` |

## Programme 3: the paramodularity of abelian surfaces

The library `Paramodularity/` accompanies the paper

> Deep Bhattacharjee, *Proof of the Paramodularity of Abelian Surfaces*, alphaXiv (2026), [alphaxiv.org/abs/2612.paramodularity-abelian-surfaces](https://www.alphaxiv.org/abs/2612.paramodularity-abelian-surfaces).

The paper proves that every abelian surface A over Q with End_Q(A) = Z is paramodular: there is a weight-two Siegel paramodular newform of level the conductor of A, with rational eigenvalues, orthogonal to the Gritsenko lifts and unique up to scaling, whose spin L-function is L(A, s). It proves the analogue for abelian fourfolds with multiplication by an indefinite quaternion algebra (with L(B, s) = L(f, s, spin)^2), shows that no such form exists for definite quaternion algebras (so the modified conjecture of Brumer and Kramer holds exactly with indefinite algebras), proves the analogue over totally real fields for paramodular representations of PGSp(4), and proves the paramodular conjecture of Brumer and Kramer in both directions at every prime level below 600 and every composite squarefree level below 300.

The formalisation covers the algebra of the Euler factors, the linear algebra of invariant forms and of involutions of quaternion algebras, the conductor arithmetic, the twenty point counts of Table 1 (by kernel evaluation, without `native_decide`), and the logical structure of Theorems A, B and D. The reciprocity theorem of the GL(n) library, Arthur's classification for GSp(4) in the form of Gee–Taïbi, the paramodular newform theory of Roberts–Schmidt, Faltings' isogeny theorem and the computations of Poor, Shurman and Yuen enter as named assumptions; everything else is proved.

### Closure map (Programme 3)

| Paper | Statement | Lean |
|---|---|---|
| (2.1), Theorem A(a), (d) | Andrianov's factor 1 − λ_p X + (λ_p² − λ_{p²} − 1)X² − pλ_p X³ + p²X⁴ equals 1 − aX + bX² − paX³ + p²X⁴ iff λ_p = a and λ_{p²} = a² − b − 1 | `Paramodularity/Euler.lean`: `andrianov_eq_surfaceFactor_iff` |
| Section 4 (shape of L_p) | (1−αX)(1−(q/α)X)(1−βX)(1−(q/β)X) = 1 − sX + tX² − qsX³ + q²X⁴ | `Paramodularity/Euler.lean`: `symplectic_factor` |
| Appendix A.4 | Newton's identity 2e₂ = s₁² − s₂; the three eigenvalue checks at p = 3 | `Paramodularity/Euler.lean`: `newton_two`, `eigen_checks` |
| Remark 6.1 | (√p − 1)² > 4√p for p ≥ 34 | `Paramodularity/Euler.lean`: `grit_gap` |
| Lemma 7.2 | if β ⊗ γ is alternating and γᵀ = cγ ≠ 0, then c² = 1 and cβᵀ = −β; γ symmetric forces β alternating and conversely | `Paramodularity/Forms.lean`: `sq_eq_one_of_transpose`, `kronecker_symmetry`, `alt_of_symm`, `symm_of_alt` |
| Lemma 7.2 (fixed spaces) | φ is fixed by φ ↦ G⁻¹φᵀG iff Gφ is symmetric (G symmetric) or alternating (G alternating); alternating 2 × 2 matrices form a line; symmetric ones are cut out by one equation; the adjugate fixes exactly the scalars | `Paramodularity/Forms.lean`: `fixed_iff_symm`, `fixed_iff_alt`, `alt_two_iff`, `symm_two_iff`, `adjugate_fixed_iff` |
| Theorem B(b) | a symmetric form proportional to an alternating form vanishes (char ≠ 2) | `Paramodularity/Forms.lean`: `symm_prop_alt_eq_zero` |
| Lemma A.3(b) | in (a, b)_Q with a, b < 0, trd(y²) < 0 for nonzero pure y; for a > 0 the canonical involution is not positive | `Paramodularity/Forms.lean`: `pure_sq_re_neg`, `canonical_not_positive` |
| Lemma A.4 | the square-root identities behind the Q8 field | `Paramodularity/Forms.lean`: `q8_identities` |
| Theorem D (B_N = ∅) | N = n²m, m ∣ gcd(30, n), N squarefree ⟹ N = 1 | `Paramodularity/Conductor.lean`: `qm_level_eq_one` |
| Lemma 9.1 | t + 2u + δ = 1 with wild ramification forcing t + 2u ≥ 1 gives t = 1, u = δ = 0; factorisations of a prime, 249 and 295 | `Paramodularity/Conductor.lean`: `toric_rank_one`, `factor_prime`, `factor_249`, `factor_295`, `levels_squarefree` |
| Table 1, Appendix A.4 | for the ten curves and p = 7, 11: #C(F_p), #C(F_{p²}) from F = 4f + h², and the values (a_p, b_p) | `Paramodularity/Counts.lean`: `nonresidues`, `row249`, `row277`, `row295`, `row349`, `row353`, `row389`, `row461`, `row523`, `row587a`, `row587b` |
| Theorem A, logical form | existence and uniqueness of the attached line; injectivity of A ↦ f_A | `Paramodularity/Skeleton.lean`: `InputsA`, `theoremA_existsUnique`, `attach_spec`, `attach_injective` |
| Theorem D, logical form | an injection between finite sets with the PSY and Brumer–Kramer cardinality bounds is a bijection | `Paramodularity/Conductor.lean`: `bijective_of_injective_card`; `Paramodularity/Skeleton.lean`: `theoremD_bijective` |
| Theorem B, logical form | an attached line exists iff the quaternion algebra is indefinite | `Paramodularity/Skeleton.lean`: `InputsB`, `theoremB` |

## Axioms

Every theorem of the three libraries depends only on the three standard axioms `propext`, `Classical.choice` and `Quot.sound`, and the development contains no `sorry`. To check:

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
