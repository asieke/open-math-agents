import Mathlib

/-!
# An inward iteration for a two-way diffusion problem

Source: https://mathoverflow.net/questions/139449
Credit: @asieke. Question by Vojta Havlíček. For background see
R. Beals, Partial-range completeness and existence of solutions to
two-way diffusion equations, J. Math. Phys. 22 (1981), 954–960,
erratum 24 (1983), 1932, as suggested in the discussion.

The four fields are f, fₓ, fₓₓ, fₜ on the closed rectangle. We address
regular solutions with bounded Lipschitz fields. For either trace
prescription, solvability at a fixed bound is equivalent to feasibility
of finite linear inequalities on every finite sample. For a point query,
the corresponding finite linear programs give outer ranges that eventually
approximate all attainable values to any prescribed accuracy as samples
are enlarged. This range statement covers nonunique solutions as well.
Hence incompatible data at that regularity have a finite witness. The whole initial face
uses b x t := t = 0. The standard inflow prescription includes both
corners on the interface, which imposes compatibility there. No general
existence for nonsmooth traces or stability of backward diffusion is assumed.

For inflow data the numerical iteration has a uniform contraction factor
and a uniform mesh and iteration error estimate, including the endpoints
and the interface. It needs only evaluations and arithmetic at finitely
many points per query. The two spatial jumps are affine contractions
toward the poles, with weights chosen to realize the diffusion variance.
A third jump supplies the drift. The upwind step in time clips to known
data. At x = 0 the time weight vanishes and the single spatial equation
couples the two halves.
-/

namespace OMA.S_mo_139449
open Set
noncomputable section

abbrev Pt := ℝ × ℝ
abbrev Vec := Fin 4 → ℝ
abbrev Field := Pt → Vec
abbrev Value := ℝ → ℝ → ℝ
abbrev Face := ℝ → ℝ → Prop

def X := Icc (-1 : ℝ) 1
def T := Icc (0 : ℝ) 1
def inside (p : Pt) := p.1 ∈ X ∧ p.2 ∈ T
def inflow (x t : ℝ) := (0 ≤ x ∧ t = 0) ∨ (x ≤ 0 ∧ t = 1)

def node (b : Face) (g : Value) (p : Pt) (u : Vec) : Prop :=
  p.1 * u 3 = (1 - p.1^2) * u 2 - 2 * p.1 * u 1 - u 0 ∧
  (b p.1 p.2 → u 0 = g p.1 p.2)

def lip (M : ℝ) (p q : Pt) (u v : Vec) : Prop :=
  ∀ i, |v i - u i| ≤ M * (|q.1-p.1| + |q.2-p.2|)

def Regular (b : Face) (g : Value) (M : ℝ) (J : Field) : Prop :=
  (∀ p, inside p → (∀ i, |J p i| ≤ M) ∧ node b g p (J p)) ∧
  (∀ p q, inside p → inside q → lip M p q (J p) (J q)) ∧
  ∀ x ∈ X, ∀ t ∈ T,
    HasDerivWithinAt (fun z => J (z,t) 0) (J (x,t) 1) X x ∧
    HasDerivWithinAt (fun z => J (z,t) 1) (J (x,t) 2) X x ∧
    HasDerivWithinAt (fun s => J (x,s) 0) (J (x,t) 3) T t

def localTest (b : Face) (g : Value) (M : ℝ) (p q : Pt) (u v : Vec) : Prop :=
  inside p → inside q → node b g p u ∧ lip M p q u v ∧
    (p.2 = q.2 →
      |v 0 - u 0 - u 1 * (q.1-p.1)| ≤ M * (q.1-p.1)^2 ∧
      |v 1 - u 1 - u 2 * (q.1-p.1)| ≤ M * (q.1-p.1)^2) ∧
    (p.1 = q.1 → |v 0 - u 0 - u 3 * (q.2-p.2)| ≤ M * (q.2-p.2)^2)

def passes (b : Face) (g : Value) (M : ℝ) (S : Finset Pt) (j : S → Vec) :=
  (∀ p i, |j p i| ≤ M) ∧
    ∀ p q : S, localTest b g M p.val q.val (j p) (j q)

def feasible (b : Face) (g : Value) (M : ℝ) :=
  ∀ S : Finset Pt, ∃ j : S → Vec, passes b g M S j

def gap (x t : ℝ) := if x < 0 then 1-t else t
def len (h x t : ℝ) := if x = 0 then h else min h (gap x t)
def move (h x t : ℝ) :=
  if x = 0 then t else if x < 0 then t + len h x t else t - len h x t

def traceVal (g : Value) (h : ℝ) (F : Value) (x t : ℝ) :=
  if gap x t ≤ h then g x (move h x t) else F x (move h x t)

def spatial (h : ℝ) (F : Value) (x t : ℝ) :=
  (1+x) * F (x + h*(1-x)) t + (1-x) * F (x - h*(1+x)) t +
  2*h * F (x-h*x) t

def denom (h x t : ℝ) := len h x t * (2+2*h+h^2) + |x| * h^2

def update (g : Value) (h : ℝ) (F : Value) (x t : ℝ) :=
  (len h x t * spatial h F x t + |x| * h^2 * traceVal g h F x t) / denom h x t

def iterate (g : Value) (h : ℝ) : ℕ → Value
  | 0 => fun _ _ => 0
  | n+1 => update g h (iterate g h n)

def factor (h : ℝ) := (2+3*h) / (2+3*h+h^2)
def close (F G : Value) (r : ℝ) := ∀ x ∈ X, ∀ t ∈ T, |F x t - G x t| ≤ r
def val (J : Field) : Value := fun x t => J (x,t) 0

theorem main :
    (∀ (b : Face) (g : Value) (M : ℝ), 0 ≤ M →
      ((∃ J, Regular b g M J) ↔ feasible b g M)) ∧
    (∀ (b : Face) (g : Value) (M : ℝ), 0 ≤ M →
      ∀ p : Pt, inside p → ∀ i : Fin 4, ∀ ε : ℝ, 0 < ε →
        ∃ S : Finset Pt, ∃ hp : p ∈ S, ∀ j : S → Vec, passes b g M S j →
          ∃ J, Regular b g M J ∧ |J p i - j ⟨p,hp⟩ i| < ε) ∧
    (∀ (g : Value) (h : ℝ), 0 < h → h ≤ 1 →
      0 < factor h ∧ factor h < 1 ∧
      (∀ F G r, 0 ≤ r → close F G r →
        close (update g h F) (update g h G) (factor h * r)) ∧
      ∀ M, 0 ≤ M → ∀ J, Regular inflow g M J → ∀ n,
        close (iterate g h n) (val J) (M * (factor h ^ n + 24*h))) ∧
    ∀ (g : Value) (M N : ℝ) (J K : Field), 0 ≤ M → 0 ≤ N →
      Regular inflow g M J → Regular inflow g N K → close (val J) (val K) 0 := by
  sorry

end
end OMA.S_mo_139449
