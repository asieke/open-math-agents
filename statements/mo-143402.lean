import Mathlib

/-!
# A planar norm with no radical formula for its dual

Source: https://mathoverflow.net/questions/143402
Question by Mike Battaglia (CC BY-SA). Credit: @asieke

The question asks for a general symbolic algorithm, without prescribing
the language for closed forms. We address the classical algebraic meaning,
expressions in the coordinates using rational constants, arithmetic,
absolute values, maxima and radicals. These allow the familiar rational-p
formulas. Even a single input in dimension two has no possible output in
this language. We also prove the obstruction at a rational dual vector
using the full field of numbers solvable by radicals in ℂ. We make no
claim about languages admitting arbitrary special functions or constants.
-/

namespace OMA.S_mo_143402

abbrev Plane := ℝ × ℝ

/-- Algebraic expressions, even allowing arbitrary real branches of roots.
Reciprocal uses the Lean convention of zero at zero. -/
inductive Radical : (Plane → ℝ) → Prop
  | first : Radical Prod.fst
  | second : Radical Prod.snd
  | rational (q : ℚ) : Radical (fun _ => (q : ℝ))
  | add {f g} : Radical f → Radical g → Radical (fun x => f x + g x)
  | sub {f g} : Radical f → Radical g → Radical (fun x => f x - g x)
  | mul {f g} : Radical f → Radical g → Radical (fun x => f x * g x)
  | div {f g} : Radical f → Radical g → Radical (fun x => f x / g x)
  | power {f} (n : ℕ) : Radical f → Radical (fun x => f x ^ n)
  | absolute {f} : Radical f → Radical (fun x => |f x|)
  | maximum {f g} : Radical f → Radical g → Radical (fun x => max (f x) (g x))
  | root {f g} (n : ℕ) : n ≠ 0 → Radical f → (∀ x, g x ^ n = f x) → Radical g

/-- The norm axioms on the real coordinate plane. -/
def IsPlaneNorm (N : Plane → ℝ) : Prop :=
  (∀ x, 0 ≤ N x) ∧ (∀ x, N x = 0 ↔ x = 0) ∧
  (∀ (a : ℝ) x, N (a • x) = |a| * N x) ∧ (∀ x y, N (x + y) ≤ N x + N y)

/-- Dual norm in the dual coordinate basis. -/
noncomputable def dual (N : Plane → ℝ) (v : Plane) : ℝ :=
  sSup {r | ∃ x : Plane, N x ≤ 1 ∧ r = |v.1 * x.1 + v.2 * x.2|}

noncomputable def exampleNorm (x : Plane) : ℝ :=
  max (|x.1 + x.2| / 6)
    (((|x.1| ^ 5 + 16 * |x.2| ^ 5) / 4326) ^ ((1 : ℝ) / 5))

theorem main : IsPlaneNorm exampleNorm ∧ Radical exampleNorm ∧
    (dual exampleNorm (1, 2) : ℂ) ∉ solvableByRad ℚ ℂ ∧ ¬ Radical (dual exampleNorm) := by
  sorry

end OMA.S_mo_143402
