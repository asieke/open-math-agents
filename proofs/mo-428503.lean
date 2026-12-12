import OMAStatements.S_mo_428503

namespace Chords428503
open OMA.S_mo_428503 OMA.S_mo_428503.Pairing
variable {n r : ℕ}

def draw (w : Word n r) : Pairing n r where
  block i := {w.a i, w.b i}
  pair i := Finset.card_eq_two.mpr ⟨_, _, (w.lt i).ne, rfl⟩
  mono := by
    intro i j h
    simpa only [Finset.max'_pair, max_eq_right (w.lt i).le, max_eq_right (w.lt j).le]
      using w.mono h

@[simp] lemma draw_left (w : Word n r) (i : Fin r) : (draw w).left i = w.a i := by
  simp [Pairing.left, draw, min_eq_left (w.lt i).le]

@[simp] lemma draw_right (w : Word n r) (i : Fin r) : (draw w).right i = w.b i := by
  simp [Pairing.right, draw, max_eq_right (w.lt i).le]

lemma two_ends (D : Pairing n r) (i : Fin r) :
    D.left i < D.right i ∧ D.block i = {D.left i, D.right i} := by
  obtain ⟨a,b,h,e⟩ := Finset.card_eq_two.mp (D.pair i)
  unfold Pairing.left Pairing.right
  simp only [e, Finset.min'_pair, Finset.max'_pair]
  rcases h.lt_or_gt with h | h
  · simp [min_eq_left h.le, max_eq_right h.le, h]
  · simp [min_eq_right h.le, max_eq_left h.le, h, Finset.pair_comm b a]

def read (D : Pairing n r) : Word n r :=
  ⟨D.left, D.right, fun i => (two_ends D i).1, D.mono⟩

def matchEquiv : Word n r ≃ Pairing n r where
  toFun := draw
  invFun := read
  left_inv w := by
    have ha : (draw w).left = w.a := funext (draw_left w)
    have hb : (draw w).right = w.b := funext (draw_right w)
    unfold read
    simp only [ha, hb]
  right_inv D := by
    have he : (draw (read D)).block = D.block :=
      funext fun i => (two_ends D i).2.symm
    exact Pairing.mk.injEq .. |>.mpr he

/-- A color attached to a port just as the sweep reaches that port.
At each chord's two ends the color toggles by its marking. -/
def strip (D : Pairing n r) (j : Fin r) (k : ℕ) (v : Vertex n) : Bit :=
  if (D.left j < v ∨ D.left j = v ∧ k ≤ j.val) ∧
      (v < D.right j ∨ v = D.right j ∧ j.val < k) then 1 else 0

def sweep (D : Pairing n r) (x : Fin r → Bit) (k : ℕ) (v : Vertex n) : Bit :=
  ∑ j, strip D j k v * x j

lemma strip_port (D : Pairing n r) (j i : Fin r) (v : Vertex n) :
    strip D j i.val v =
      if D.first j ≤ port v i ∧ port v i < D.last j then 1 else 0 := by
  simp [strip, Pairing.first, Pairing.last, port, Prod.Lex.le_iff, Prod.Lex.lt_iff]

lemma port_distinct {u v : Vertex n} {i j : Fin r} (h : i ≠ j) :
    port u i ≠ port v j := by simp [port, h]

lemma port_order (D : Pairing n r) (i : Fin r) : D.first i < D.last i :=
  Prod.Lex.lt_iff.mpr (.inl (two_ends D i).1)

private lemma alternation {α : Type} [LinearOrder α] (a b c d : α)
    (hab : a < b) (hcd : c < d) (hac : a ≠ c) (_had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) :
    (if (a < c ∧ c < b ∧ b < d) ∨ (c < a ∧ a < d ∧ d < b) then (1 : Bit) else 0) =
    (if c ≤ a ∧ a < d then (1 : Bit) else 0) + (if c ≤ b ∧ b < d then 1 else 0) := by
  split_ifs <;> first | rfl | decide | grind

lemma strip_crossing (D : Pairing n r) (i j : Fin r) :
    strip D j i.val (D.left i) + strip D j i.val (D.right i) =
      D.crossing i j + (if i = j then 1 else 0) := by
  rw [strip_port, strip_port]
  by_cases h : i = j
  · subst j
    have hp := port_order D i
    simp [Pairing.crossing, ← show D.first i = port (D.left i) i from rfl,
      ← show D.last i = port (D.right i) i from rfl, hp]
  · rw [if_neg h, add_zero]
    exact (alternation _ _ _ _ (port_order D i) (port_order D j)
      (port_distinct h) (port_distinct h) (port_distinct h) (port_distinct h)).symm

lemma kernel_iff (D : Pairing n r) (x : Fin r → Bit) :
    D.EvenNeighbors x ↔ ∀ i : Fin r,
      sweep D x i.val (D.left i) + sweep D x i.val (D.right i) = x i := by
  unfold EvenNeighbors sweep
  refine forall_congr' fun i => ?_
  simp only [← Finset.sum_add_distrib, ← add_mul, strip_crossing]
  simp only [add_mul, Finset.sum_add_distrib, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, if_true, add_eq_right]

end Chords428503

namespace Chords428503
open OMA.S_mo_428503 OMA.S_mo_428503.Pairing
variable {n r : ℕ}

lemma start (D : Pairing n r) (x : Fin r → Bit) (v : Vertex n) :
    sweep D x 0 v = D.parity x (finRotate (n+1) v) := by
  unfold sweep parity
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [finRotate_apply]
  have hv := Fin.val_add_one v
  unfold strip
  split_ifs <;> simp <;> simp only [Fin.lt_def, Fin.le_def, Fin.ext_iff, Fin.val_last] at * <;> split at hv <;> omega

lemma finish (D : Pairing n r) (x : Fin r → Bit) (v : Vertex n) :
    sweep D x r v = D.parity x v := by
  unfold sweep parity
  refine Finset.sum_congr rfl fun j _ => ?_
  unfold strip
  split_ifs <;> simp <;> simp only [Fin.lt_def, Fin.le_def, Fin.ext_iff] at * <;> omega

lemma sweep_step (D : Pairing n r) (x : Fin r → Bit) (i : Fin r) (v : Vertex n) :
    sweep D x (i.val+1) v = sweep D x i.val v +
      (if v = D.left i ∨ v = D.right i then x i else 0) := by
  have h1 : ∀ j : Fin r, strip D j (i.val+1) v =
      strip D j i.val v + (if i = j then
        (if v = D.left i ∨ v = D.right i then 1 else 0) else 0) := by
    intro j
    by_cases h : i = j
    · subst j
      rw [if_pos rfl]
      have hh := (two_ends D i).1
      unfold strip
      split_ifs <;> first | decide | (simp only [Fin.lt_def, Fin.ext_iff] at *; omega)
    · rw [if_neg h, add_zero]
      unfold strip
      split_ifs <;> first | rfl | (simp only [Fin.lt_def, Fin.ext_iff] at *; omega)
  simp only [sweep, h1, add_mul, Finset.sum_add_distrib, ite_mul, zero_mul,
    one_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]

def jumps (w : Word n r) (c : Vertex n → Bit) (i : Fin r) :=
  c (w.state i.val (w.a i)) + c (w.state i.val (w.b i))

lemma state_step (w : Word n r) (c : Vertex n → Bit) (i : Fin r) (v : Vertex n) :
    c (w.state (i.val+1) v) = c (w.state i.val v) +
      (if v = (draw w).left i ∨ v = (draw w).right i then jumps w c i else 0) := by
  rw [Word.state, dif_pos i.isLt, Equiv.Perm.mul_apply, draw_left, draw_right]
  by_cases ha : v = w.a i
  · subst v
    simp [jumps, CharTwo.add_cancel_left]
  by_cases hb : v = w.b i
  · subst v
    simp [jumps, add_left_comm, CharTwo.add_self_eq_zero]
  · simp [Equiv.swap_apply_of_ne_of_ne ha hb, ha, hb]

lemma pair_cancel (a b t : Bit) : (a + t) + (b + t) = a + b := by
  rw [add_add_add_comm, CharTwo.add_self_eq_zero, add_zero]

lemma read_color (w : Word n r) (c : Vertex n → Bit) (x : Fin r → Bit)
    (h : ∀ i : Fin r, jumps w c i = x i)
    (k : ℕ) (hk : k ≤ r) (v : Vertex n) :
    c (w.state k v) + sweep (draw w) x k v =
      c (finRotate (n+1) v) + (draw w).parity x (finRotate (n+1) v) := by
  induction k with
  | zero => rw [Word.state, start]
  | succ k ih =>
    let i : Fin r := ⟨k,hk⟩
    rw [state_step w c i v, sweep_step (draw w) x i v, h i, pair_cancel]
    exact ih (by omega)

def Fixed (w : Word n r) (c : Vertex n → Bit) : Prop :=
  ∀ v, c (w.state r v) = c v

lemma along_circle (f : Vertex n → Bit)
    (h : ∀ v, f v = f (finRotate (n+1) v)) (v : Vertex n) : f v = f 0 := by
  induction v using Fin.induction with
  | zero => rfl
  | succ i ih =>
    have e : finRotate (n+1) i.castSucc = i.succ := by
      apply Fin.ext
      rw [finRotate_apply, Fin.val_add_one_of_lt i.castSucc_lt_last]
      rfl
    rw [← e, ← h, ih]

lemma zero_parity (D : Pairing n r) (x : Fin r → Bit) : D.parity x 0 = 0 := by
  simp [parity]

lemma constant_sweep (w : Word n r) (c : Vertex n → Bit) (h : Fixed w c)
    (k : ℕ) (hk : k ≤ r) (v : Vertex n) :
    c (w.state k v) + sweep (draw w) (jumps w c) k v = c 0 := by
  have hv : ∀ t, c t + (draw w).parity (jumps w c) t =
      c (finRotate (n+1) t) + (draw w).parity (jumps w c) (finRotate (n+1) t) := by
    intro t
    have ht := read_color w c (jumps w c) (fun _ => rfl) r le_rfl t
    rwa [finish, h] at ht
  rw [read_color w c _ (fun _ => rfl) k hk v, ← hv]
  simpa only [zero_parity, add_zero] using
    along_circle (fun t => c t + (draw w).parity (jumps w c) t) hv v

lemma xor_equal {a b c d : Bit} (h : a + b = c + d) : a + c = b + d := by
  apply (CharTwo.add_eq_zero).mp
  rw [add_add_add_comm, h, CharTwo.add_self_eq_zero]

lemma marked_of_fixed (w : Word n r) (c : Vertex n → Bit) (h : Fixed w c) :
    (draw w).EvenNeighbors (jumps w c) := by
  rw [kernel_iff]
  intro i
  rw [draw_left, draw_right]
  exact (xor_equal ((constant_sweep w c h i.val i.isLt.le (w.a i)).trans
    (constant_sweep w c h i.val i.isLt.le (w.b i)).symm)).symm

end Chords428503

namespace Chords428503
open OMA.S_mo_428503 OMA.S_mo_428503.Pairing
variable {n r : ℕ}

def paint (D : Pairing n r) (z : Bit) (x : Fin r → Bit) (v : Vertex n) : Bit :=
  z + D.parity x v

lemma decode_jump (w : Word n r) (c : Vertex n → Bit) (x : Fin r → Bit)
    (hx : (draw w).EvenNeighbors x) (z : Bit) (i : Fin r)
    (h : ∀ v, c (w.state i.val v) + sweep (draw w) x i.val v = z) :
    jumps w c i = x i := by
  have he := xor_equal ((h (w.a i)).trans (h (w.b i)).symm)
  have hker := (kernel_iff (draw w) x).mp hx i
  rw [draw_left, draw_right] at hker
  exact he.trans hker

lemma decode_sweep (w : Word n r) (z : Bit) (x : Fin r → Bit)
    (hx : (draw w).EvenNeighbors x) (k : ℕ) (hk : k ≤ r) (v : Vertex n) :
    paint (draw w) z x (w.state k v) + sweep (draw w) x k v = z := by
  induction k generalizing v with
  | zero => rw [Word.state, start, paint, CharTwo.add_cancel_right]
  | succ k ih =>
    let i : Fin r := ⟨k,hk⟩
    have hi := decode_jump w _ x hx z i (ih i.isLt.le)
    rw [state_step w (paint (draw w) z x) i v, sweep_step (draw w) x i v, hi, pair_cancel]
    exact ih (by omega) v

lemma fixed_of_marked (w : Word n r) (z : Bit) (x : Fin r → Bit)
    (hx : (draw w).EvenNeighbors x) : Fixed w (paint (draw w) z x) := by
  intro v
  have h := decode_sweep w z x hx r le_rfl v
  rw [finish] at h
  apply add_right_cancel (b := (draw w).parity x v)
  rw [h, paint, CharTwo.add_cancel_right]

/-- The free bit gives the color at vertex zero. -/
def colorEquiv (w : Word n r) :
    {c // Fixed w c} ≃ Bit × {x // (draw w).EvenNeighbors x} where
  toFun c := ⟨c.val 0, ⟨jumps w c, marked_of_fixed w c c.property⟩⟩
  invFun p := ⟨paint (draw w) p.1 p.2, fixed_of_marked w p.1 p.2 p.2.property⟩
  left_inv c := by
    apply Subtype.ext
    funext v
    have h := constant_sweep w c c.property r le_rfl v
    rw [c.property v, finish] at h
    change c.val 0 + (draw w).parity (jumps w c) v = c.val v
    rw [← h, CharTwo.add_cancel_right]
  right_inv p := by
    apply Prod.ext
    · change paint (draw w) p.1 p.2 0 = p.1
      rw [paint, zero_parity, add_zero]
    · apply Subtype.ext
      funext i
      exact decode_jump w _ _ p.2.property p.1 i
        (decode_sweep w p.1 p.2 p.2.property i.val i.isLt.le)

lemma cycle_color (w : Word n r) (c : Vertex n → Bit) (hc : Fixed w c)
    {u v : Vertex n} (h : (w.state r).SameCycle u v) : c u = c v := by
  obtain ⟨k, _, e⟩ := h.exists_pow_eq'
  rw [← e]
  clear e h
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, hc]
    exact ih (by omega)

/-- A single orbit indicator separates vertices in different orbits. -/
lemma orbits (w : Word n r) (u v : Vertex n) :
    (w.state r).SameCycle u v ↔ (draw w).Together u v := by
  classical
  constructor
  · intro h x hx
    simpa only [paint, zero_add] using
      cycle_color w _ (fixed_of_marked w 0 x hx) h
  · intro h
    let c : Vertex n → Bit := fun y => if (w.state r).SameCycle u y then 1 else 0
    have hc : Fixed w c := by
      intro t
      have he : (w.state r).SameCycle u (w.state r t) ↔ (w.state r).SameCycle u t :=
        ⟨fun hs => hs.trans ((Equiv.Perm.SameCycle.refl _ _).apply_right.symm),
          fun hs => hs.apply_right⟩
      simp only [c, he]
    have he := h (jumps w c) (marked_of_fixed w c hc)
    have hu := constant_sweep w c hc r le_rfl u
    have hv := constant_sweep w c hc r le_rfl v
    rw [hc u, finish, he] at hu
    rw [hc v, finish] at hv
    have e : c u = c v := add_right_cancel (hu.trans hv.symm)
    by_contra hn
    simp [c, Equiv.Perm.SameCycle.refl, hn] at e

variable {l : ℕ}

lemma count_colors (w : Word n r) {μ : Fin l → ℕ}
    (h : Profile μ (w.state r).SameCycle) :
    Nat.card {c // Fixed w c} = 2 ^ l := by
  obtain ⟨p, hp, hrel, _⟩ := h
  let f : (Fin l → Bit) → {c // Fixed w c} := fun g =>
    ⟨fun v => g (p v), fun v =>
      congrArg g ((hrel _ _).mpr (Equiv.Perm.SameCycle.refl _ v).apply_right.symm)⟩
  have hf : Function.Bijective f := by
    constructor
    · intro a b e
      funext i
      obtain ⟨v,rfl⟩ := hp i
      exact congrFun (congrArg Subtype.val e) v
    · intro c
      obtain ⟨q,hq⟩ := hp.hasRightInverse
      refine ⟨fun i => c.val (q i), Subtype.ext (funext fun v => ?_)⟩
      exact cycle_color w c c.property ((hrel _ _).mp (hq (p v)))
  rw [← Nat.card_congr (Equiv.ofBijective f hf), Nat.card_fun, Nat.card_fin]
  rw [show Nat.card Bit = 2 by rw [Nat.card_eq_fintype_card, ZMod.card]]

lemma profile_rank (w : Word n r) {μ : Fin l → ℕ}
    (h : Profile μ (w.state r).SameCycle) (g : ℕ) (hr : r + 1 = 2*g + l) :
    (draw w).RankTest g := by
  have he : 2 * Nat.card {x // (draw w).EvenNeighbors x} = 2^l := by
    have hc := count_colors w h
    rw [Nat.card_congr (colorEquiv w), Nat.card_prod,
      show Nat.card Bit = 2 by rw [Nat.card_eq_fintype_card, ZMod.card]] at hc
    exact hc
  unfold RankTest
  apply Nat.eq_of_mul_eq_mul_left (show 0 < 2 by decide)
  rw [← mul_assoc, he, ← pow_add, add_comm l, ← hr, pow_succ']

end Chords428503

namespace Chords428503
open OMA.S_mo_428503 OMA.S_mo_428503.Pairing
variable {n r : ℕ}

/-! Removing a crossing pair reduces the binary rank by exactly two.
The statement keeps the vacated indices as zero rows, so no reindexing
is needed for the next step. -/

abbrev Form (r : ℕ) := Fin r → Fin r → Bit
def Alt (A : Form r) : Prop := (∀ i j, A i j = A j i) ∧ ∀ i, A i i = 0
def mulVec (A : Form r) (x : Fin r → Bit) (i : Fin r) : Bit := ∑ j, A i j * x j
def Null (A : Form r) (x : Fin r → Bit) := ∀ i, mulVec A x i = 0
def genus (A : Form r) (g : ℕ) := Nat.card {x // Null A x} * 2^(2*g) = 2 ^ r

variable {A : Form r} {p q : Fin r}

lemma alt_pivot (h : Alt A) (p q : Fin r) : Alt (pivot A p q) := by
  constructor
  · intro i j
    unfold pivot
    rw [h.1 i j, h.1 i p, h.1 i q, h.1 q j, h.1 p j]
    ring
  · intro i
    unfold pivot
    rw [h.2, zero_add, h.1 q i, h.1 p i, mul_comm (A i q), CharTwo.add_self_eq_zero]

lemma mulVec_pivot (A : Form r) (p q : Fin r) (x : Fin r → Bit) (i : Fin r) :
    mulVec (pivot A p q) x i =
      mulVec A x i + (A i p * mulVec A x q + A i q * mulVec A x p) := by
  simp only [mulVec, pivot, add_mul, mul_assoc, Finset.sum_add_distrib,
    Finset.mul_sum]

def single (j : Fin r) (a : Bit) : Fin r → Bit := fun i => if i = j then a else 0

lemma mulVec_add (A : Form r) (x y : Fin r → Bit) (i : Fin r) :
    mulVec A (x+y) i = mulVec A x i + mulVec A y i := by
  simp [mulVec, mul_add, Finset.sum_add_distrib]

lemma mulVec_single (A : Form r) (j : Fin r) (a : Bit) (i : Fin r) :
    mulVec A (single j a) i = A i j * a := by
  simp [mulVec, single, mul_ite]

def shift (p q : Fin r) (x : Fin r → Bit) (a b : Bit) :=
  x + (single p a + single q b)

lemma mulVec_shift (A : Form r) (p q : Fin r) (x : Fin r → Bit) (a b : Bit)
    (i : Fin r) : mulVec A (shift p q x a b) i =
      mulVec A x i + (A i p * a + A i q * b) := by
  rw [shift, mulVec_add, mulVec_add, mulVec_single, mulVec_single]

lemma read_q (h : Alt A) (hpq : A p q = 1) (x : Fin r → Bit)
    (hx : Null A x) (a b : Bit) : mulVec A (shift p q x a b) q = a := by
  rw [mulVec_shift, hx q, h.1 q p, hpq, h.2 q, one_mul, zero_mul, add_zero, zero_add]

lemma read_p (h : Alt A) (hpq : A p q = 1) (x : Fin r → Bit)
    (hx : Null A x) (a b : Bit) : mulVec A (shift p q x a b) p = b := by
  rw [mulVec_shift, hx p, hpq, h.2 p, one_mul, zero_mul, zero_add, zero_add]

lemma from_shift (h : Alt A) (hpq : A p q = 1) (x : Fin r → Bit)
    (hx : Null A x) (a b : Bit) : Null (pivot A p q) (shift p q x a b) := by
  intro i
  rw [mulVec_pivot, read_q h hpq x hx, read_p h hpq x hx, mulVec_shift, hx i,
    zero_add, CharTwo.add_self_eq_zero]

lemma to_shift (x : Fin r → Bit) (hx : Null (pivot A p q) x) :
    Null A (shift p q x (mulVec A x q) (mulVec A x p)) := by
  intro i
  rw [mulVec_shift, ← mulVec_pivot]
  exact hx i

lemma shift_shift (p q : Fin r) (x : Fin r → Bit) (a b : Bit) :
    shift p q (shift p q x a b) a b = x := by
  unfold shift
  rw [add_assoc]
  funext i
  simp [CharTwo.add_self_eq_zero]

def pivotEquiv (h : Alt A) (hpq : A p q = 1) :
    ({x // Null A x} × Bit × Bit) ≃ {x // Null (pivot A p q) x} where
  toFun t := ⟨shift p q t.1.val t.2.1 t.2.2, from_shift h hpq _ t.1.property _ _⟩
  invFun x := (⟨_, to_shift x.val x.property⟩, mulVec A x.val q, mulVec A x.val p)
  left_inv t := by
    apply Prod.ext
    · apply Subtype.ext
      dsimp only
      rw [read_q h hpq _ t.1.property, read_p h hpq _ t.1.property, shift_shift]
    · exact Prod.ext (read_q h hpq _ t.1.property _ _) (read_p h hpq _ t.1.property _ _)
  right_inv x := Subtype.ext (shift_shift p q _ _ _)

lemma number_bits : Nat.card Bit = 2 := by
  rw [Nat.card_eq_fintype_card, ZMod.card]

lemma flat (A : Form r) : genus A 0 ↔ ∀ i j, A i j = 0 := by
  let f : {x // Null A x} → (Fin r → Bit) := Subtype.val
  have hf : Function.Injective f := Subtype.val_injective
  have he : genus A 0 ↔ Function.Bijective f := by
    rw [Nat.bijective_iff_injective_and_card, and_iff_right hf, Nat.card_fun,
      Nat.card_fin, number_bits]
    simp [genus]
  rw [he]
  constructor
  · intro hb i j
    obtain ⟨⟨x,hx⟩, he⟩ := hb.2 (single j 1)
    change x = single j 1 at he
    subst x
    have hz := hx i
    rwa [mulVec_single, mul_one] at hz
  · intro hn
    exact ⟨hf, fun x => ⟨⟨x, fun i => by simp [mulVec, hn i]⟩, rfl⟩⟩

lemma pivot_genus (h : Alt A) (hpq : A p q = 1) (g : ℕ) :
    genus (pivot A p q) g ↔ genus A (g+1) := by
  unfold genus
  rw [← Nat.card_congr (pivotEquiv h hpq), Nat.card_prod, Nat.card_prod,
    number_bits, mul_add, mul_one, pow_add, mul_comm (2^(2*g))]
  simp only [pow_two, mul_assoc]

lemma has_pivot {g : ℕ} (hg : genus A (g+1)) : ∃ p q, A p q = 1 := by
  by_contra! hn
  have hz := (flat A).mpr (fun i j => by
    have e : ∀ b : Bit, b ≠ 1 → b = 0 := by decide
    exact e (A i j) (hn i j))
  simp only [genus, Nat.mul_zero, pow_zero, mul_one] at hz
  unfold genus at hg
  rw [hz] at hg
  have ep : (2:ℕ) ^ (2*(g+1)) = 1 := Nat.eq_of_mul_eq_mul_left
    (show 0 < (2:ℕ)^r by positivity) (by rwa [mul_one])
  have elt : 1 < (2:ℕ) ^ (2*(g+1)) :=
    one_lt_pow₀ (by decide) (by omega)
  omega

lemma peels_iff (h : Alt A) (g : ℕ) : genus A g ↔ Peels A g := by
  induction g generalizing A with
  | zero => exact flat A
  | succ g ih =>
    rw [Peels]
    constructor
    · intro hg
      exact ⟨has_pivot hg, fun p q hpq =>
        (ih (alt_pivot h p q)).mp ((pivot_genus h hpq g).mpr hg)⟩
    · rintro ⟨⟨p,q,hpq⟩,ha⟩
      exact (pivot_genus h hpq g).mp ((ih (alt_pivot h p q)).mpr (ha p q hpq))

lemma crossing_alt (D : Pairing n r) : Alt D.crossing :=
  ⟨fun _ _ => by simp only [crossing, or_comm], fun _ => by simp [crossing]⟩

lemma torus (D : Pairing n r) (h : D.RankTest 1) : D.OneHandle := by
  have hp : Peels D.crossing 1 := (peels_iff (crossing_alt D) 1).mp h
  rw [Peels] at hp
  obtain ⟨⟨p,q,hpq⟩, hstep⟩ := hp
  refine ⟨fun hz => zero_ne_one ((hz p q).symm.trans hpq), ?_⟩
  intro a b hab i j
  have hz : pivot D.crossing a b i j = 0 := hstep a b hab i j
  exact CharTwo.add_eq_zero.mp hz

end Chords428503

open Chords428503 OMA.S_mo_428503

theorem OMA.solution : type_of% @OMA.S_mo_428503.main := by
  intro n r
  refine ⟨matchEquiv, fun _ _ => rfl, orbits, fun D => flat D.crossing,
    fun D g => peels_iff (crossing_alt D) g, torus, ?_⟩
  intro g l μ hr w
  have hrel : (w.state r).SameCycle = (matchEquiv w).Together :=
    funext fun u => funext fun v => propext (orbits w u v)
  exact ⟨fun h => ⟨hrel ▸ h, profile_rank w h g hr⟩, fun h => hrel.symm ▸ h.1⟩
