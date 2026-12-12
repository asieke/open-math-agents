import Mathlib

/-!
# The Grassmann twist-map, an associated semi-group action, and RSK

Source: https://mathoverflow.net/questions/423396
Credit: @asieke

Two answers in the same coordinates. Use ordinary matrix RSK with Fomin's
local rule. At (i,j) the sequence of row lengths is the insertion shape
of the i by j northwest rectangle. The two far sides are exactly the two
tableau chains (successive differences of shapes give the letters).
Pack row r, numbered from 0, of either side shape (i,j) at (i−r,j−r)
in one-based matrix notation. These are the rectangular GT coordinates.
See also Brubaker, Frieden, Pylyavskyy and Scrimshaw, arXiv:2112.00524.

First fill in the interior from the boundary by a reverse local move.
Retain just the *sizes* B of these shapes. Their minors have a simple
interpretation. They sum the input minors over two independent interlacing
conditions. In particular B is itself TNN and in the square case its
determinant is exactly that of the input.

Here is a necessary and sufficient moment test on B.
For each r independently, put positive integer weights on the two axes.
Take weighted powers 0 through r−1 of the indices, followed by one
difference (P is the prefix sum matrix and its adjugate the difference).
Use these contrasts as left and right probes of B. The determinants of
the resulting moment matrices are nonnegative for all these choices
exactly on the TNN image. All probe weights can be strictly positive.

For the action, take differences of B in the second index only. Use
these columns and fixed step functions in cyclic windows. Two blocks
A,C of window determinants suffice. Every output shape size is the
determinant change for a rank-one perturbation of the *same* A. Read
the shape rows by differencing a min-plus recursion on these changes.
This gives both tableau chains, also on singular strata, with no division.

Conventions for typos in the post: the antidiagonal in one-based indices
has i+j=k+1, the appended column in E is k+j, and the twist uses every
consecutive window as in Marsh and Scott, arXiv:1309.6630, Definition 2.1.
The E-minor is written with the appended column moved to the hole,
which contributes (−1)^i for zero-based row i. The results use no converse
assertion about preservation of positivity on a degenerate stratum.
The action formula holds on every nonnegative input, extending the local
rules formally over the integers if the output is signed.
-/

namespace OMA.S_mo_423396

open Matrix Finset
open scoped Matrix
noncomputable section

abbrev Mat (k m : ℕ) := Matrix (Fin k) (Fin m) ℤ
abbrev Diagram := ℕ → ℕ → ℕ → ℤ

variable {k m : ℕ}

def entry (g : Mat k m) (i j : ℕ) : ℤ :=
  if hi : i < k then if hj : j < m then g ⟨i,hi⟩ ⟨j,hj⟩ else 0 else 0

def shape (g : Mat k m) : Diagram
  | 0, _, _ => 0
  | _+1, 0, _ => 0
  | i+1, j+1, 0 => max (shape g i (j+1) 0) (shape g (i+1) j 0) + entry g i j
  | i+1, j+1, r+1 => max (shape g i (j+1) (r+1)) (shape g (i+1) j (r+1)) +
      min (shape g i (j+1) r) (shape g (i+1) j r) - shape g i j r
termination_by i j _ => i+j

def pack (k m : ℕ) (d : Diagram) : Mat k m :=
  of fun i j =>
    let r := min (k - (i.val+1)) (m - (j.val+1))
    d (i.val+1+r) (j.val+1+r) r

def gt (g : Mat k m) := pack k m (shape g)

def expand (X : Mat k m) (i j r : ℕ) : ℤ :=
  if i < k ∧ j < m then
    max (expand X i (j+1) (r+1)) (expand X (i+1) j (r+1)) +
    min (expand X i (j+1) r) (expand X (i+1) j r) - expand X (i+1) (j+1) (r+1)
  else if r < min i j then entry X (i - (r+1)) (j - (r+1)) else 0
termination_by (k-i)+(m-j)
decreasing_by all_goals omega

def sizes (X : Mat k m) : Mat k m :=
  of fun i j => ∑ r ∈ range (k+m+1), expand X (i.val+1) (j.val+1) r

def P (k : ℕ) : Mat k k := of fun i j => if j ≤ i then 1 else 0

def TNN (g : Mat k m) : Prop :=
  ∀ r (a : Fin r → Fin k) (b : Fin r → Fin m),
    StrictMono a → StrictMono b → 0 ≤ (g.submatrix a b).det

def interlaces {r : ℕ} (x a : Fin r → Fin k) : Prop :=
  ∀ i j, a j ≤ x i ↔ j ≤ i

open scoped Classical in
def band {r : ℕ} (x : Fin r → Fin k) :=
  univ.filter (fun a : Fin r → Fin k => StrictMono a ∧ interlaces x a)

def moments (r : ℕ) (u : Fin k → ℤ) : Mat k r :=
  of fun i t => u i * ((i.val:ℤ) + 1)^t.val

def probe (r : ℕ) (u : Fin k → ℤ) := (moments r u)ᵀ * (P k).adjugate

def Passes (X : Mat k m) : Prop :=
  ∀ r (u : Fin k → ℤ) (v : Fin m → ℤ), (∀ i, 0 < u i) → (∀ j, 0 < v j) →
    0 ≤ (probe r u * sizes X * (probe r v)ᵀ).det

def anti (k : ℕ) : Mat k k :=
  of fun i j => if j = i.rev then (-1)^i.val else 0

/-- The k−1 preceding columns in cyclic order, tested against column b of e.
    Here z is the absolute zero-based column in a block matrix (l | h). -/
def window (e l : Mat k k) (h : Mat k m) (z : ℕ) (b : Fin k) : Mat k k :=
  of fun i t =>
    let u := (z + (m+1) + t.val) % (k+m)
    if t.val+1 = k then e i b
    else if hu : u < k then l i ⟨u,hu⟩ else entry h i.val (u-k)

def cross (e l : Mat k k) (h : Mat k m) (z : ℕ) (b : Fin k) : ℤ :=
  (if z+1 < k then (-1:ℤ)^((z+1)*(k-(z+1))) else 1) * (window e l h z b).det

def front (e l : Mat k k) (h : Mat k m) : Mat k k := of fun b t => cross e l h t.val b
def back (e l : Mat k k) (h : Mat k m) : Mat k m := of fun b j => cross e l h (k+j.val) b

def twist (g : Mat k m) : Mat k m :=
  let a := front 1 (anti k) g
  let c := back 1 (anti k) g
  of fun i j => (-1)^i.val * (a.updateCol i.rev (c.col j)).det

def changes (B : Mat k m) : Mat k m :=
  let h := B * (P m).adjugateᵀ
  let a := front (P k) (P k * anti k) h
  let c := back (P k) (P k * anti k) h * (P m)ᵀ
  of fun i j => (a + vecMulVec (c.col j) ((P k * anti k).row i)).det - a.det

def flow (B : Mat k m) : Diagram
  | 0, _, _ => 0
  | _+1, 0, _ => 0
  | i+1, j+1, 0 => entry B i j
  | i+1, j+1, r+1 =>
    min (flow B i (j+1) (r+1) + flow B (i+1) j r)
      (flow B (i+1) j (r+1) + flow B i (j+1) r) - flow B i j r
termination_by i j _ => i+j

def readRows (B : Mat k m) : Diagram :=
  fun i j r => flow B i j r - flow B i j (r+1)

theorem main : ∀ {k m : ℕ} (g : Mat k m), (∀ i j, 0 ≤ g i j) →
    (TNN g ↔ Passes (gt g)) ∧
    (TNN g → TNN (sizes (gt g))) ∧
    (∀ r (x : Fin r → Fin k) (y : Fin r → Fin m), StrictMono x → StrictMono y →
      ((sizes (gt g)).submatrix x y).det =
        ∑ a ∈ band x, ∑ b ∈ band y, (g.submatrix a b).det) ∧
    (∀ i ≤ k, ∀ j ≤ m, ∀ r, expand (gt g) i j r = shape g i j r) ∧
    (∀ i ≤ k, ∀ j ≤ m, ∀ r,
      shape (twist g) i j r = readRows (changes (sizes (gt g))) i j r) ∧
    gt (twist g) = pack k m (readRows (changes (sizes (gt g)))) := by
  sorry

end

end OMA.S_mo_423396
