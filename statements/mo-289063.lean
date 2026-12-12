import Mathlib

/-!
# Arbitrarily many positions, once each, in three dimensions

Source https://mathoverflow.net/questions/289063 (Wolfgang)

We answer the sharpened three-dimensional question. Positions mean
translation classes. For every n > 0 there is a periodic tiling with
exactly n positions, one tile of each in a connected fundamental cluster.
The tiles are rectangular boxes, with horizontal side lengths √D and
1/√D and vertical side length 1. No face-to-face requirement is imposed.

We give both closed tiles and a half-open convention for exact ownership
even along boundaries. The periods are precisely the translations by
integer horizontal vectors and vertical multiples of n.
-/

open Set
namespace OMA.S_mo_289063
noncomputable section

abbrev E := EuclideanSpace ℝ (Fin 3)
abbrev V := ℤ × ℤ
abbrev Lattice := V × ℤ

def sqLen (u : V) : ℤ := u.1^2 + u.2^2
def along (u : V) (p : E) : ℝ := u.1 * p 0 + u.2 * p 1
def across (u : V) (p : E) : ℝ := u.1 * p 1 - u.2 * p 0

def brick (u : V) : Set E :=
  {p | |along u p| ≤ sqLen u / (2:ℝ) ∧ |across u p| ≤ 1/2 ∧ |p 2| ≤ 1/2}

def half (u : V) : Set E :=
  {p | along u p ∈ Ico (-(sqLen u : ℝ)/2) (sqLen u / (2:ℝ)) ∧
    across u p ∈ Ico (-1/2) (1/2) ∧ p 2 ∈ Ico (-1/2) (1/2)}

def shift (z : E) (B : Set E) : Set E := (fun p => z+p) '' B

variable {n : ℕ}

def period (n : ℕ) (k : Lattice) : E :=
  WithLp.toLp 2 ![(k.1.1:ℝ),(k.1.2:ℝ),(n:ℝ)*k.2]

def center (i : Fin n) (k : Lattice) : E :=
  period n k + WithLp.toLp 2 ![0,0,(i.val:ℝ)]

abbrev Index (n : ℕ) := Fin n × Lattice

def tile (u : Fin n → V) (s : Index n) : Set E :=
  shift (center s.1 s.2) (brick (u s.1))

def owned (u : Fin n → V) (s : Index n) : Set E :=
  shift (center s.1 s.2) (half (u s.1))

def cluster (u : Fin n → V) := ⋃ i, tile u (i,0)

theorem main :
    ∀ n : ℕ, 0 < n → ∃ (D : ℤ) (u : Fin n → V),
      1 < D ∧ (∀ i, sqLen (u i) = D) ∧
      (∀ s, IsCompact (tile u s) ∧ Convex ℝ (tile u s) ∧
        (interior (tile u s)).Nonempty ∧ interior (tile u s) ⊆ owned u s ∧
        owned u s ⊆ tile u s) ∧
      (∀ p : E, ∃! s, p ∈ owned u s) ∧
      (∀ s t, ∃ f : E ≃ᵢ E, f '' tile u s = tile u t) ∧
      (∀ i j z, shift z (brick (u i)) = brick (u j) → i = j ∧ z = 0) ∧
      IsCompact (cluster u) ∧ IsConnected (cluster u) ∧
      ∀ z : E, (∀ s, ∃ t, shift z (tile u s) = tile u t) ↔ z ∈ range (period n) := by
  sorry

end
end OMA.S_mo_289063
