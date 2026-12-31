/-
The logical structure of Theorems A, B and D (Sections 5–9 of the paper). The cited theorems
enter as named hypotheses: the existence statement of Section 6 (Faltings, the
Galois-to-automorphic theorem of the GL(n) library, Arthur's classification for `GSp₄` in the
form of Gee–Taïbi, and the paramodular newform theory of Roberts–Schmidt), strong
multiplicity one for the spin Euler factors, Faltings' isogeny theorem, and the uniqueness of
invariant forms of Lemma 7.2.
-/
import Mathlib
import Paramodularity.Forms
import Paramodularity.Conductor

namespace Paramodularity

open Matrix

/-- The objects of Theorem A. -/
structure Setting where
  /-- isogeny classes of abelian surfaces over `ℚ` with `End_ℚ = ℤ` -/
  Surface : Type
  /-- lines of weight-two paramodular eigenforms as in Definition 1.1 -/
  Line : Type
  /-- the conductor -/
  cond : Surface → ℕ
  /-- the paramodular level -/
  level : Line → ℕ
  /-- the coefficients `(a_p, b_p)` of `L_p(A, X)` -/
  euler : Surface → ℕ → ℚ × ℚ
  /-- the eigenvalues `(λ_p, λ_{p^2})` of `T(p)` and `T(p^2)` -/
  eigen : Line → ℕ → ℚ × ℚ

variable (S : Setting)

/-- The eigenvalues that make the spin factor equal to `L_p(A, X)`. -/
def target (A : S.Surface) (p : ℕ) : ℚ × ℚ :=
  ((S.euler A p).1, (S.euler A p).1 ^ 2 - (S.euler A p).2 - 1)

/-- `f` is attached to `A`: its level is the conductor of `A` and its spin factor is `L_p(A, X)`
at every prime not dividing the conductor. -/
def Attached (A : S.Surface) (f : S.Line) : Prop :=
  S.level f = S.cond A ∧ ∀ p, p.Prime → ¬ p ∣ S.cond A → S.eigen f p = target S A p

/-- The cited inputs of Theorem A. -/
structure InputsA : Prop where
  /-- Sections 4–6: every `A` has an attached line -/
  exists_attached : ∀ A, ∃ f, Attached S A f
  /-- Section 6.5: the level and the eigenvalues at good primes determine the line -/
  line_unique : ∀ f g : S.Line, S.level f = S.level g →
    (∀ p, p.Prime → ¬ p ∣ S.level f → S.eigen f p = S.eigen g p) → f = g
  /-- Faltings' isogeny theorem -/
  faltings : ∀ A B : S.Surface, S.cond A = S.cond B →
    (∀ p, p.Prime → ¬ p ∣ S.cond A → S.euler A p = S.euler B p) → A = B

variable {S}

/-- **Theorem A**, existence and uniqueness. -/
theorem theoremA_existsUnique (h : InputsA S) (A : S.Surface) : ∃! f, Attached S A f := by
  obtain ⟨f, hf⟩ := h.exists_attached A
  refine ⟨f, hf, fun g hg => h.line_unique g f (hg.1.trans hf.1.symm) ?_⟩
  intro p hp hpd
  rw [hg.1] at hpd
  rw [hg.2 p hp hpd, hf.2 p hp hpd]

/-- The map `A ↦ f_A` of Theorem A. -/
noncomputable def attach (h : InputsA S) (A : S.Surface) : S.Line :=
  (h.exists_attached A).choose

theorem attach_spec (h : InputsA S) (A : S.Surface) : Attached S A (attach h A) :=
  (h.exists_attached A).choose_spec

/-- **Theorem A**, injectivity: non-isogenous surfaces give different lines. -/
theorem attach_injective (h : InputsA S) : Function.Injective (attach h) := by
  intro A B hAB
  have hA := attach_spec h A
  have hB := attach_spec h B
  rw [hAB] at hA
  have hc : S.cond A = S.cond B := hA.1.symm.trans hB.1
  refine h.faltings A B hc fun p hp hpd => ?_
  have e := (hA.2 p hp hpd).symm.trans (hB.2 p hp (hc ▸ hpd))
  simp only [target, Prod.mk.injEq] at e
  obtain ⟨e1, e2⟩ := e
  exact Prod.ext e1 (by rw [e1] at e2; linarith)

/-- **Theorem D**, the counting step: at a level `N` where the set of lines has at most `k`
elements and the set of surfaces at least `k`, the map of Theorem A is a bijection. -/
theorem theoremD_bijective (h : InputsA S) (N : ℕ)
    [Fintype {A : S.Surface // S.cond A = N}] [Fintype {f : S.Line // S.level f = N}] (k : ℕ)
    (hP : Fintype.card {f : S.Line // S.level f = N} ≤ k)
    (hA : k ≤ Fintype.card {A : S.Surface // S.cond A = N}) :
    Function.Bijective (fun A : {A : S.Surface // S.cond A = N} =>
      (⟨attach h A.1, (attach_spec h A.1).1.trans A.2⟩ : {f : S.Line // S.level f = N})) := by
  refine bijective_of_injective_card _ ?_ k hP hA
  intro A B hAB
  exact Subtype.ext (attach_injective h (congrArg Subtype.val hAB))

/-- The objects of Theorem B: abelian fourfolds with quaternionic multiplication, the
invariant bilinear forms on the four-dimensional constituent `U`, and the lines `f` with
`L(B, s) = L(f, s)^2`. -/
structure SettingB (K : Type*) [Field K] where
  /-- the fourfolds -/
  Fourfold : Type
  /-- the lines of paramodular eigenforms -/
  Line : Type
  /-- the quaternion algebra is definite -/
  definite : Fourfold → Prop
  /-- `L(B, s) = L(f, s)^2` -/
  attachedSq : Fourfold → Line → Prop
  /-- the Gram matrices of the bilinear forms on `U` with multiplier `ε⁻¹` -/
  forms : Fourfold → Set (Matrix (Fin 4) (Fin 4) K)

/-- The inputs of Theorem B. -/
structure InputsB {K : Type*} [Field K] (T : SettingB K) : Prop where
  /-- Lemma 7.2: the invariant forms form a line -/
  forms_line : ∀ B, ∀ G₁ ∈ T.forms B, ∀ G₂ ∈ T.forms B, G₁ ≠ 0 → ∃ c : K, G₂ = c • G₁
  /-- Lemma 7.2: in the definite case a nonzero invariant form is symmetric -/
  definite_symm : ∀ B, T.definite B → ∃ G ∈ T.forms B, G ≠ 0 ∧ Gᵀ = G
  /-- Sections 6 and 10: an attached line makes `U` symplectic -/
  attached_alt : ∀ B f, T.attachedSq B f → ∃ G ∈ T.forms B, G ≠ 0 ∧ Gᵀ = -G
  /-- the indefinite case: Lemma 7.2 and the argument of Theorem A -/
  indefinite_exists : ∀ B, ¬ T.definite B → ∃ f, T.attachedSq B f

/-- **Theorem B**: an attached line exists exactly when the quaternion algebra is indefinite. -/
theorem theoremB {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) {T : SettingB K} (h : InputsB T)
    (B : T.Fourfold) : (∃ f, T.attachedSq B f) ↔ ¬ T.definite B := by
  constructor
  · rintro ⟨f, hf⟩ hdef
    obtain ⟨G₁, hG₁, hne₁, halt⟩ := h.attached_alt B f hf
    obtain ⟨G₂, hG₂, hne₂, hsym⟩ := h.definite_symm B hdef
    obtain ⟨c, hc⟩ := h.forms_line B G₁ hG₁ G₂ hG₂ hne₁
    exact hne₂ (symm_prop_alt_eq_zero h2 G₁ G₂ c halt hsym hc)
  · exact h.indefinite_exists B

end Paramodularity
