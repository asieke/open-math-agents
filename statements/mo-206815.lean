import Mathlib

/-!
# Prime shuffle with binary input

Source https://mathoverflow.net/questions/206815 (Marzio De Biasi)

The two problems admit polynomial certificate checks and polynomial
reductions from 3-SAT. Thus even the pair version is NP-complete.
We state the arithmetic content explicitly, including size bounds.
A finite index type V labels the list of distinct primes. Each set of
tuples is given by an injective indexing on a finite type I. The same
list permutation acts on all entries, with repeated coordinates allowed
as in the source. A nonpositive threshold always gives a negative answer.

For verification, after a permutation is given, the exponent is one
label or the product of two labels. It can be clipped to the bit length
of the threshold before powering. The bound below also bounds every
partial product. For hardness the only choice is two narrow bands of
primes. Any such bands work. They can be found deterministically by
scanning consecutive intervals and testing divisibility up to the
polynomial bound on the primes. The thresholds are integers built by
powering, with a polynomial bound on their binary lengths.
-/

namespace OMA.S_mo_206815

variable {V I : Type} [Fintype I]

def pairValue (p : V → ℕ) (B : I → V × V) (σ : Equiv.Perm V) : ℕ :=
  ∏ i, p (σ (B i).1) ^ p (σ (B i).2)

def tripleValue (p : V → ℕ) (B : I → V × V × V) (σ : Equiv.Perm V) : ℕ :=
  ∏ i, p (σ (B i).1) ^ (p (σ (B i).2.1) * p (σ (B i).2.2))

def clipped (K : ℕ) (f g : I → ℕ) : ℕ :=
  ∏ i, f i ^ min (g i) (Nat.log 2 K + 1)

/-- One slot for each literal occurrence, and one dummy slot per occurrence. -/
abbrev Occ (m : ℕ) := Fin m × Fin 3
abbrev Slot (m : ℕ) := Occ m ⊕ Occ m
abbrev Formula (m : ℕ) := Occ m → ℕ × Bool

variable {m : ℕ}

def sat (F : Formula m) : Prop :=
  ∃ x : ℕ → Bool, ∀ i : Fin m, ∃ j : Fin 3, x (F (i,j)).1 = (F (i,j)).2

def conflict (F : Formula m) (i j : Occ m) : Prop :=
  (i.1 = j.1 ∧ i ≠ j) ∨ ((F i).1 = (F j).1 ∧ (F i).2 ≠ (F j).2)

instance (F : Formula m) (i j : Occ m) : Decidable (conflict F i j) := by
  unfold conflict
  infer_instance

def neighbor (F : Formula m) : Slot m → Occ m → Slot m
  | .inl i, j => if conflict F i j then .inl j else .inr j
  | .inr _, j => .inr j

def pairs (F : Formula m) (e : Slot m × Occ m) : Slot m × Slot m :=
  (neighbor F e.1 e.2,e.1)

def triples (F : Formula m) (e : Slot m × Occ m) : Slot m × Slot m × Slot m :=
  (neighbor F e.1 e.2,e.1,e.1)

structure Band (V : Type) (t : ℕ) where
  lo : ℕ
  hi : ℕ
  lower : t^3 ≤ lo
  order : lo ≤ hi
  upper : hi ≤ t^4
  short : hi ≤ lo + t^2
  val : V → ℕ
  inj : Function.Injective val
  prime : ∀ i, (val i).Prime
  fits : ∀ i, lo ≤ val i ∧ val i ≤ hi

def scale (m : ℕ) := 1024 * (m+1)^2

def marked : Slot m → Bool
  | .inl i => decide (i.2 = 0)
  | .inr _ => false

abbrev Low (m : ℕ) := Band (Slot m) (scale m)
abbrev High (m : ℕ) := Band (Slot m) ((scale m)^2)

def price (L : Low m) (H : High m) (v : Slot m) : ℕ :=
  if marked v then H.val v else L.val v

def threshold (L : Low m) (H : High m) (e : ℕ) : ℕ :=
  L.hi ^ (3*m^2 * H.hi^e) * H.hi ^ (18*m^2 * L.hi^e) + 1

theorem main :
    (∀ (J : Type) [Fintype J] (K U : ℕ) (f g : J → ℕ), 0 < K →
      (∀ i, 2 ≤ f i ∧ f i ≤ 2^U) →
      ((∏ i, f i ^ g i) < K ↔ clipped K f g < K) ∧
      clipped K f g ≤ 2 ^ (Fintype.card J * U * (Nat.log 2 K + 1))) ∧
    ∀ m : ℕ, Nonempty (Low m) ∧ Nonempty (High m) ∧
      ∀ (L : Low m) (H : High m),
        Function.Injective (price L H) ∧
        (∀ i, (price L H i).Prime ∧ price L H i ≤ (scale m)^8) ∧
        (∀ e ∈ ({1,2} : Finset ℕ), threshold L H e ≤ 2 ^ (21*m^2 * (scale m)^24 + 1)) ∧
        ∀ F : Formula m,
          Function.Injective (pairs F) ∧ Function.Injective (triples F) ∧
          ((∃ σ, pairValue (price L H) (pairs F) σ < threshold L H 1) ↔ sat F) ∧
          ((∃ σ, tripleValue (price L H) (triples F) σ < threshold L H 2) ↔ sat F) := by
  sorry

end OMA.S_mo_206815
