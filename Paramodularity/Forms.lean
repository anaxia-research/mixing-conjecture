/-
Bilinear forms and involutions (Lemma 7.2, Theorem B, Appendix A.1–A.3 of the paper).
Bilinear forms are represented by their Gram matrices; the tensor product of forms is the
Kronecker product of Gram matrices.
-/
import Mathlib

namespace Paramodularity

open Matrix

variable {K : Type*} [Field K]

/-- If `γ` is a nonzero form with `γᵀ = c γ`, then `c² = 1`. -/
theorem sq_eq_one_of_transpose {n : Type*} (G : Matrix n n K) (c : K) (hG : G ≠ 0)
    (h : Gᵀ = c • G) : c ^ 2 = 1 := by
  obtain ⟨k, l, hkl⟩ : ∃ k l, G k l ≠ 0 := by
    by_contra h'
    push Not at h'
    exact hG (Matrix.ext h')
  have e1 : G l k = c * G k l := by
    have := congrFun (congrFun h k) l; simpa [transpose_apply] using this
  have e2 : G k l = c * G l k := by
    have := congrFun (congrFun h l) k; simpa [transpose_apply] using this
  have : (c ^ 2 - 1) * G k l = 0 := by linear_combination (-1 : K) * e2 - c * e1
  rcases mul_eq_zero.mp this with h0 | h0
  · linear_combination h0
  · exact absurd h0 hkl

/-- Lemma 7.2, symmetry step: if `e = β ⊗ γ'` is alternating (`eᵀ = -e`) and `γ'ᵀ = c γ'` with
`γ' ≠ 0`, then `c βᵀ = -β`. -/
theorem kronecker_symmetry {m n : Type*} (B : Matrix m m K) (G : Matrix n n K) (c : K)
    (hG : G ≠ 0) (hc : Gᵀ = c • G) (he : (kroneckerMap (· * ·) B G)ᵀ = -kroneckerMap (· * ·) B G) :
    c • Bᵀ = -B := by
  obtain ⟨k, l, hkl⟩ : ∃ k l, G k l ≠ 0 := by
    by_contra h'
    push Not at h'
    exact hG (Matrix.ext h')
  have elk : G l k = c * G k l := by
    have := congrFun (congrFun hc k) l; simpa [transpose_apply] using this
  ext i j
  have := congrFun (congrFun he (i, k)) (j, l)
  simp only [transpose_apply, kroneckerMap_apply, Matrix.neg_apply] at this
  rw [elk] at this
  have h2 : (c * B j i + B i j) * G k l = 0 := by linear_combination this
  rcases mul_eq_zero.mp h2 with h0 | h0
  · simp only [Matrix.smul_apply, transpose_apply, smul_eq_mul, Matrix.neg_apply]; linear_combination h0
  · exact absurd h0 hkl

/-- Corollary: `γ'` symmetric forces `β` alternating. -/
theorem alt_of_symm {m n : Type*} (B : Matrix m m K) (G : Matrix n n K) (hG : G ≠ 0)
    (hc : Gᵀ = G) (he : (kroneckerMap (· * ·) B G)ᵀ = -kroneckerMap (· * ·) B G) : Bᵀ = -B := by
  have := kronecker_symmetry B G 1 hG (by simpa using hc) he
  simpa using this

/-- Corollary: `γ'` alternating forces `β` symmetric. -/
theorem symm_of_alt {m n : Type*} (B : Matrix m m K) (G : Matrix n n K) (hG : G ≠ 0)
    (hc : Gᵀ = -G) (he : (kroneckerMap (· * ·) B G)ᵀ = -kroneckerMap (· * ·) B G) : Bᵀ = B := by
  have := kronecker_symmetry B G (-1) hG (by simpa using hc) he
  simpa using this

/-- The adjoint involution `φ ↦ G⁻¹ φᵀ G` of a symmetric form fixes `φ` iff `Gφ` is symmetric. -/
theorem fixed_iff_symm {n : Type*} [Fintype n] [DecidableEq n] (G φ : Matrix n n K)
    (hG : Gᵀ = G) : φᵀ * G = G * φ ↔ (G * φ)ᵀ = G * φ := by
  rw [transpose_mul, hG]

/-- The adjoint involution of an alternating form fixes `φ` iff `Gφ` is alternating. -/
theorem fixed_iff_alt {n : Type*} [Fintype n] [DecidableEq n] (G φ : Matrix n n K)
    (hG : Gᵀ = -G) : φᵀ * G = G * φ ↔ (G * φ)ᵀ = -(G * φ) := by
  rw [transpose_mul, hG, Matrix.mul_neg]
  constructor
  · intro h; rw [h]
  · intro h; exact neg_injective h

/-- Alternating `2 × 2` matrices form a line (characteristic different from `2`). -/
theorem alt_two_iff (h2 : (2 : K) ≠ 0) (A : Matrix (Fin 2) (Fin 2) K) :
    Aᵀ = -A ↔ A = A 0 1 • !![0, 1; -1, 0] := by
  constructor
  · intro h
    have h00 := congrFun (congrFun h 0) 0
    have h11 := congrFun (congrFun h 1) 1
    have h10 := congrFun (congrFun h 0) 1
    simp only [transpose_apply, Matrix.neg_apply] at h00 h11 h10
    have a00 : A 0 0 = 0 := by
      have : (2 : K) * A 0 0 = 0 := by linear_combination h00
      simpa [h2] using this
    have a11 : A 1 1 = 0 := by
      have : (2 : K) * A 1 1 = 0 := by linear_combination h11
      simpa [h2] using this
    ext i j; fin_cases i <;> fin_cases j <;> simp [a00, a11]; linear_combination h10
  · intro h
    rw [h]; ext i j; fin_cases i <;> fin_cases j <;> simp

omit [Field K] in
/-- Symmetric `2 × 2` matrices are cut out by the single equation `A₀₁ = A₁₀`. -/
theorem symm_two_iff (A : Matrix (Fin 2) (Fin 2) K) : Aᵀ = A ↔ A 0 1 = A 1 0 := by
  constructor
  · intro h; have := congrFun (congrFun h 1) 0; simpa [transpose_apply] using this
  · intro h; ext i j; fin_cases i <;> fin_cases j <;> simp [transpose_apply, h]

/-- The canonical involution of `M₂`, the adjugate, fixes exactly the scalars. -/
theorem adjugate_fixed_iff (h2 : (2 : K) ≠ 0) (φ : Matrix (Fin 2) (Fin 2) K) :
    adjugate φ = φ ↔ ∃ c : K, φ = c • (1 : Matrix (Fin 2) (Fin 2) K) := by
  rw [adjugate_fin_two]
  constructor
  · intro h
    have h00 := congrFun (congrFun h 0) 0
    have h01 := congrFun (congrFun h 0) 1
    have h10 := congrFun (congrFun h 1) 0
    simp at h00 h01 h10
    have b0 : φ 0 1 = 0 := by
      have : (2 : K) * φ 0 1 = 0 := by linear_combination -h01
      simpa [h2] using this
    have c0 : φ 1 0 = 0 := by
      have : (2 : K) * φ 1 0 = 0 := by linear_combination -h10
      simpa [h2] using this
    refine ⟨φ 0 0, ?_⟩
    ext i j; fin_cases i <;> fin_cases j <;> simp [b0, c0, h00]
  · rintro ⟨c, rfl⟩
    ext i j; fin_cases i <;> fin_cases j <;> simp

/-- Theorem B(b), the contradiction: a form proportional to an alternating form and itself
symmetric vanishes (characteristic different from `2`). -/
theorem symm_prop_alt_eq_zero {n : Type*} (h2 : (2 : K) ≠ 0) (G₁ G₂ : Matrix n n K) (c : K)
    (h₁ : G₁ᵀ = -G₁) (h₂ : G₂ᵀ = G₂) (hc : G₂ = c • G₁) : G₂ = 0 := by
  have : G₂ᵀ = -G₂ := by rw [hc, transpose_smul, h₁, smul_neg]
  rw [h₂] at this
  have h' : (2 : K) • G₂ = 0 := by rw [two_smul]; nth_rewrite 1 [this]; exact neg_add_cancel G₂
  exact (smul_eq_zero.mp h').resolve_left h2

/-- Lemma A.3(b), definite case: a nonzero pure quaternion `y` of a definite algebra
`(a, b)_ℚ` (`a, b < 0`) has `trd(y²) < 0`. -/
theorem pure_sq_re_neg (a b : ℚ) (ha : a < 0) (hb : b < 0) (y : QuaternionAlgebra ℚ a 0 b)
    (hre : y.re = 0) (hy : y ≠ 0) : (y * y).re < 0 := by
  have hne : y.imI ≠ 0 ∨ y.imJ ≠ 0 ∨ y.imK ≠ 0 := by
    by_contra h
    push Not at h
    exact hy (QuaternionAlgebra.ext hre h.1 h.2.1 h.2.2)
  simp only [QuaternionAlgebra.re_mul, hre, zero_mul, mul_zero, add_zero, zero_add]
  have hab : 0 < a * b := mul_pos_of_neg_of_neg ha hb
  have t1 : a * y.imI ^ 2 ≤ 0 := mul_nonpos_of_nonpos_of_nonneg ha.le (sq_nonneg _)
  have t2 : b * y.imJ ^ 2 ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hb.le (sq_nonneg _)
  have t3 : 0 ≤ a * b * y.imK ^ 2 := mul_nonneg hab.le (sq_nonneg _)
  rcases hne with h | h | h
  · have q : a * y.imI ^ 2 < 0 :=
      mul_neg_of_neg_of_pos ha (lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 h)))
    nlinarith
  · have q : b * y.imJ ^ 2 < 0 :=
      mul_neg_of_neg_of_pos hb (lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 h)))
    nlinarith
  · have q : 0 < a * b * y.imK ^ 2 :=
      mul_pos hab (lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 h)))
    nlinarith

/-- Lemma A.3(b), indefinite case: if `a > 0` the canonical involution of `(a, b)_ℚ` is not
positive, since `trd(i ī) = -2a < 0`. -/
theorem canonical_not_positive (a b : ℚ) (ha : 0 < a) :
    ∃ x : QuaternionAlgebra ℚ a 0 b, (x * star x).re < 0 := by
  refine ⟨⟨0, 1, 0, 0⟩, ?_⟩
  simp
  linarith

/-- Lemma A.4: the two ratios are squares in `ℚ(√2, √3)`, and the products used for the
orders of the lifts equal `1`. -/
theorem q8_identities :
    (2 - Real.sqrt 2) / (2 + Real.sqrt 2) = (Real.sqrt 2 - 1) ^ 2 ∧
    (3 - Real.sqrt 3) / (3 + Real.sqrt 3) = ((3 - Real.sqrt 3) / Real.sqrt 6) ^ 2 ∧
    (Real.sqrt 2 + 1) * (Real.sqrt 2 - 1) = 1 ∧
    (3 + Real.sqrt 3) * (3 - Real.sqrt 3) / 6 = 1 := by
  have s2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have s3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have s6 : Real.sqrt 6 ^ 2 = 6 := Real.sq_sqrt (by norm_num)
  have p2 : 0 < 2 + Real.sqrt 2 := by positivity
  have p3 : 0 < 3 + Real.sqrt 3 := by positivity
  have p6 : 0 < Real.sqrt 6 := Real.sqrt_pos.mpr (by norm_num)
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [div_eq_iff p2.ne']; nlinarith
  · rw [div_pow, s6, div_eq_div_iff p3.ne' (by norm_num)]; nlinarith
  · nlinarith
  · rw [div_eq_iff (by norm_num)]; nlinarith

end Paramodularity
