/-
The logical structure of the deductions of Theorems A–E from Theorem F
(Sections 4–6 of the paper). The cited theorems of Heath-Brown and Hooley, the
reciprocity theorem of the GL(n) library and the analytic theorems proved in the paper
enter as named hypotheses.
-/
import Mathlib

namespace HassePrinciple

/-- A class of integral cubic forms, with the predicates used in the paper. -/
structure CubicForms where
  /-- the integral cubic forms -/
  Form : Type
  /-- the number of variables -/
  nvars : Form → ℕ
  /-- the projective hypersurface is smooth -/
  nonsingular : Form → Prop
  /-- a non-trivial zero over `ℝ` and over every `ℚ_p` -/
  locallySoluble : Form → Prop
  /-- a non-trivial rational zero -/
  globallySoluble : Form → Prop
  /-- Hypothesis HW for the hyperplane sections (Definition 3.3) -/
  HW : Form → Prop
  /-- the partial-sum estimate of Theorem F(f) -/
  sumBound : Form → Prop

variable (C : CubicForms)

/-- The inputs of Theorem F: parts (a)–(d) from the reciprocity theorem of the GL(n)
library together with the conductor bound and the Hodge numbers proved in the paper, and
parts (e)–(f) from the analytic theorems of Section 11. -/
structure TheoremF : Prop where
  hw : ∀ F, C.nonsingular F → Even (C.nvars F) → 4 ≤ C.nvars F → C.HW F
  sums : ∀ F, C.nonsingular F → Even (C.nvars F) → 4 ≤ C.nvars F → C.HW F → C.sumBound F

/-- The cited circle-method theorems: Heath-Brown (ten or more variables), Hooley (nine
variables), and Hooley's conditional theorem for eight variables. -/
structure CircleMethod : Prop where
  heathBrown : ∀ F, C.nonsingular F → 10 ≤ C.nvars F → C.locallySoluble F →
    C.globallySoluble F
  hooleyNine : ∀ F, C.nonsingular F → C.nvars F = 9 → C.locallySoluble F →
    C.globallySoluble F
  hooleyEight : ∀ F, C.nonsingular F → C.nvars F = 8 → C.HW F → C.sumBound F →
    C.locallySoluble F → C.globallySoluble F

/-- **Theorem A** (logical form): the Hasse principle for nonsingular cubic forms in at
least eight variables. -/
theorem theoremA (hF : TheoremF C) (hC : CircleMethod C) :
    ∀ F, C.nonsingular F → 8 ≤ C.nvars F → C.locallySoluble F → C.globallySoluble F := by
  intro F hns h8 hloc
  rcases Nat.lt_or_ge (C.nvars F) 10 with h | h
  · interval_cases hn : C.nvars F
    · have heven : Even (C.nvars F) := by rw [hn]; decide
      have h4 : 4 ≤ C.nvars F := by omega
      have hhw := hF.hw F hns heven h4
      exact hC.hooleyEight F hns hn hhw (hF.sums F hns heven h4 hhw) hloc
    · exact hC.hooleyNine F hns hn hloc
  · exact hC.heathBrown F hns h hloc

/-- **Theorems C, D, E** (logical form). Here `hwSix` is Hypothesis HW for the sections of
`x₁³ + ⋯ + x₆³`, `hwFour` is Hypothesis HW₄ for a diagonal quaternary form (both given by
Theorem F), `kStar` is the bound `O(P^{3+ε})` for `x₁³+x₂³+x₃³ = x₄³+x₅³+x₆³`, `quaternary`
is Theorem D and `sevenCubes` is the seven-cube formula with error `N^{5/4+ε}`, obtained
from Hooley's unconditional decomposition `r₇ = E₁ + E₂` and Hypothesis K*. -/
theorem theoremsCDE {kStar hwSix hwFour quaternary sevenCubes : Prop}
    (hF6 : hwSix) (hF4 : hwFour)
    (heathBrownSix : hwSix → kStar) (heathBrownFour : hwFour → quaternary)
    (hooleyDecomposition : kStar → sevenCubes) :
    kStar ∧ quaternary ∧ sevenCubes :=
  ⟨heathBrownSix hF6, heathBrownFour hF4, hooleyDecomposition (heathBrownSix hF6)⟩

end HassePrinciple
