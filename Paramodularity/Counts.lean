/-
Point counts (Table 1 and Appendix A.4 of the paper). For each curve
`y^2 + h(x) y = f(x)` of Table 1 and `p = 7, 11`, the numbers of points over `F_p` and
`F_{p^2} = F_p[t]/(t^2 - r)` are computed from the sextic `F = 4f + h^2`, and the coefficients
`a_p = s₁` and `b_p = (s₁² - s₂)/2` of `L_p` are checked by kernel evaluation.
-/
import Mathlib

namespace Paramodularity.Counts

/-- Elements `u + v t` of `F_p[t]/(t^2 - r)`, stored as pairs `(u, v)` with `u, v < p`. -/
abbrev Elt := ℕ × ℕ

/-- Addition in `F_p[t]/(t^2 - r)`. -/
def add (p : ℕ) (x y : Elt) : Elt := ((x.1 + y.1) % p, (x.2 + y.2) % p)

/-- Multiplication in `F_p[t]/(t^2 - r)`. -/
def mul (p r : ℕ) (x y : Elt) : Elt :=
  ((x.1 * y.1 + r * (x.2 * y.2)) % p, (x.1 * y.2 + x.2 * y.1) % p)

/-- Powers. -/
def pow (p r : ℕ) (x : Elt) : ℕ → Elt
  | 0 => (1, 0)
  | n + 1 => mul p r (pow p r x n) x

/-- Reduction of an integer modulo `p`. -/
def red (p : ℕ) (c : ℤ) : ℕ := (c % (p : ℤ)).toNat

/-- Horner evaluation of `∑ cᵢ xⁱ`, coefficients listed in ascending order. -/
def eval (p r : ℕ) (cs : List ℤ) (x : Elt) : Elt :=
  cs.foldr (fun c acc => add p (red p c, 0) (mul p r acc x)) (0, 0)

/-- The quadratic character of `F_q^×` (Euler's criterion), extended by `0` at `0`. -/
def chi (p r q : ℕ) (z : Elt) : ℤ :=
  if z = (0, 0) then 0 else if pow p r z ((q - 1) / 2) = (1, 0) then 1 else -1

/-- Sum of integer polynomials. -/
def padd : List ℤ → List ℤ → List ℤ
  | [], ys => ys
  | x :: xs, [] => x :: xs
  | x :: xs, y :: ys => (x + y) :: padd xs ys

/-- Product of integer polynomials. -/
def pmul : List ℤ → List ℤ → List ℤ
  | [], _ => []
  | x :: xs, ys => padd (ys.map (x * ·)) (0 :: pmul xs ys)

/-- The sextic `F = 4f + h^2` of the model `y^2 + h y = f`. -/
def sextic (h f : List ℤ) : List ℤ := padd (f.map (4 * ·)) (pmul h h)

/-- The elements of `F_p` (`k = 1`) or of `F_{p^2}` (`k = 2`). -/
def elems (p k : ℕ) : List Elt :=
  if k = 1 then (List.range p).map (fun u => (u, 0))
  else (List.range p).flatMap (fun u => (List.range p).map (fun v => (u, v)))

/-- `#C(F_q)` for the smooth model of `Y^2 = F(x)`, `q = p^k`: affine points plus the points at
infinity (`1` if `deg F = 5`, `1 + χ(F₆)` if `deg F = 6`). -/
def npoints (p r k : ℕ) (F : List ℤ) : ℤ :=
  let q := p ^ k
  let aff := ((elems p k).map (fun x => 1 + chi p r q (eval p r F x))).sum
  let c := red p (F.getD 6 0)
  aff + (if c = 0 then 1 else 1 + chi p r q (c, 0))

/-- `s_k = p^k + 1 - #C(F_{p^k})`. -/
def trace (p r k : ℕ) (F : List ℤ) : ℤ := (p : ℤ) ^ k + 1 - npoints p r k F

/-- The check that `a_p = a` and `b_p = b`, i.e. `s₁ = a` and `s₁² - s₂ = 2b`. -/
def check (p r : ℕ) (h f : List ℤ) (a b : ℤ) : Bool :=
  let F := sextic h f
  let s1 := trace p r 1 F
  let s2 := trace p r 2 F
  s1 == a && s1 ^ 2 - s2 == 2 * b

/-- `r = 3` is a quadratic nonresidue modulo `7` and `r = 2` modulo `11`. -/
theorem nonresidues :
    (∀ x : Fin 7, (x : ℕ) ^ 2 % 7 ≠ 3) ∧ (∀ x : Fin 11, (x : ℕ) ^ 2 % 11 ≠ 2) := by
  decide

theorem row249 : check 7 3 [1,0,0,1] [0,0,0,0,1,1] (-1) (-2) = true ∧
    check 11 2 [1,0,0,1] [0,0,0,0,1,1] 1 2 = true := by decide +kernel

theorem row277 : check 7 3 [1,1,1,1] [0,-1,-1] 1 3 = true ∧
    check 11 2 [1,1,1,1] [0,-1,-1] (-2) 4 = true := by decide +kernel

theorem row295 : check 7 3 [1,0,0,1] [0,0,-1,-1] 1 0 = true ∧
    check 11 2 [1,0,0,1] [0,0,-1,-1] 2 14 = true := by decide +kernel

theorem row349 : check 7 3 [1,1,1,1] [0,-1,-1,-1,0,-1] (-2) 12 = true ∧
    check 11 2 [1,1,1,1] [0,-1,-1,-1,0,-1] 1 (-6) = true := by decide +kernel

theorem row353 : check 7 3 [1,0,1,1] [0,0,0,0,1] 0 (-6) = true ∧
    check 11 2 [1,0,1,1] [0,0,0,0,1] 2 1 = true := by decide +kernel

theorem row389 : check 7 3 [0,0,1,1] [0,1,2,2,1] (-3) 6 = true ∧
    check 11 2 [0,0,1,1] [0,1,2,2,1] 4 26 = true := by decide +kernel

theorem row461 : check 7 3 [1,1,1,1] [-3,2,2,-3,-2] 0 6 = true ∧
    check 11 2 [1,1,1,1] [-3,2,2,-3,-2] 2 14 = true := by decide +kernel

theorem row523 : check 7 3 [0,0,1,1] [0,-1,-1,1,0,-1] 2 6 = true ∧
    check 11 2 [0,0,1,1] [0,-1,-1,1,0,-1] 2 2 = true := by decide +kernel

theorem row587a : check 7 3 [1,1,0,1] [14,-14,2,1,4,0,-1] (-2) 11 = true ∧
    check 11 2 [1,1,0,1] [14,-14,2,1,4,0,-1] 1 (-11) = true := by decide +kernel

theorem row587b : check 7 3 [1,1,0,1] [0,-1,-1] 0 (-5) = true ∧
    check 11 2 [1,1,0,1] [0,-1,-1] (-1) (-1) = true := by decide +kernel

end Paramodularity.Counts
