import OMAStatements.S_mo_206630

namespace Box206
open Finset OMA.S_mo_206630
open scoped Classical
noncomputable section

variable {m n : ℕ} {x y z : Row m}

lemma start (x : Row m) : pre x 0 = 0 := by simp [pre]

lemma count (x : Row m) : mass x = ∑ i, (x i).val := by
  simp [mass,pre]

lemma rise (x : Row m) (i : Fin m) :
    pre x i.succ = pre x i.castSucc + (x i).val := by
  unfold pre
  conv_rhs => arg 2; rw [← sum_ite_eq univ i (fun i => (x i).val) |>.trans (if_pos (mem_univ i))]
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro j _
  simp [Fin.ext_iff]
  split_ifs <;> omega

lemma prefix_of (f : Fin (m+1) → ℕ) (zero : f 0 = 0)
    (step : ∀ i : Fin m, f i.succ = f i.castSucc + (x i).val) : pre x = f := by
  funext j
  induction j using Fin.induction with
  | zero => rw [start,zero]
  | succ i ih => rw [rise,ih,step]

lemma realize (f : Fin (m+1) → ℕ) (zero : f 0 = 0)
    (step : ∀ i : Fin m, f i.castSucc ≤ f i.succ ∧ f i.succ ≤ f i.castSucc + 1) :
    ∃ x : Row m, pre x = f := by
  let x (i : Fin m) : Fin 2 := ⟨f i.succ-f i.castSucc, by have := step i; omega⟩
  refine ⟨x, prefix_of f zero ?_⟩
  intro i
  dsimp [x]
  exact (Nat.add_sub_of_le (step i).1).symm

lemma by_prefix (e : pre x = pre y) : x=y := by
  funext i
  apply Fin.ext
  have h := rise x i
  rw [e,rise] at h
  omega

lemma zero_mass (e : mass x = 0) : x=0 := by
  rw [count, sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _)] at e
  exact funext fun i => Fin.ext (e i (mem_univ i))

lemma loosen (h : Strict x y) : Weak x y := by
  refine ⟨h.1,fun i => ⟨h.2.1 i, ?_⟩⟩
  induction i using Fin.cases with
  | zero => simp [start]
  | succ j => rw [rise y]; have := h.2.2 j; omega

def EmptyEnd (x : Row m) := ∀ i : Fin m, i.succ = Fin.last m → (x i).val = 0

lemma right_zero (h : Strict x y) : EmptyEnd y := by
  intro i hi
  have a := h.2.2 i
  have b : pre x (Fin.last m) = pre y (Fin.last m)+1 := h.1
  rw [← hi, rise y] at b
  omega

lemma weak_below (a : Strict x y) (b : Strip y z) : Weak x z := by
  refine ⟨by rw [a.1,b.1], fun i => ⟨(b.2.1 i).trans (a.2.1 i),?_⟩⟩
  cases i using Fin.cases with
  | zero => simp [start]
  | succ i => exact (a.2.2 i).trans (Nat.add_le_add_right (b.2.2 i) _)

lemma weak_above (a : Strip x y) (b : Strict y z) : Weak x z := by
  refine ⟨by rw [a.1,b.1], fun i => ⟨(b.2.1 i).trans (a.2.1 i),?_⟩⟩
  cases i using Fin.lastCases with
  | last => exact le_of_eq (a.1.trans b.1)
  | cast i => exact (a.2.2 i).trans (b.2.2 i)

abbrev Only (x y : Row m) := {i : Fin m // (x i).val = 0 ∧ (y i).val = 1}

lemma count_only (x y : Row m) :
    Fintype.card (Only x y) =
      ∑ i : Fin m, if (x i).val=0 ∧ (y i).val=1 then 1 else 0 := by
  rw [Fintype.card_subtype, sum_boole]
  simp

lemma balance (x y : Row m) :
    Fintype.card (Only y x) + mass y = Fintype.card (Only x y) + mass x := by
  rw [count_only,count_only,count,count,← sum_add_distrib,← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  split_ifs <;> omega

lemma balance_diff (h : Weak x y) :
    Fintype.card (Only y x) = Fintype.card (Only x y) + 1 := by
  have a := h.1
  have b := balance x y
  omega

end
end Box206

/-! ## The local vertical-strip move and its inverse -/


namespace Box206
open Finset OMA.S_mo_206630
open scoped Classical
noncomputable section

variable {m : ℕ} {x y z : Row m}

def departure (x y z : Row m) : Marks z x :=
  fun i => decide (pre z i.val.succ < pre y i.val.succ)

def highRule (x z : Row m) (b : Marks z x) (i : Fin m) (t : ℕ) :=
  pre z i.succ ≤ t ∧ t ≤ pre x i.succ ∧
  pre x i.castSucc ≤ t ∧ t ≤ pre z i.castSucc + 1 ∧
  ∀ h, decide (pre z i.succ < t) = b ⟨i,h⟩

lemma high_choice (h : Weak x z) (b : Marks z x) (i : Fin m) :
    ∃! t, highRule x z b i t := by
  have a := h.2 i.castSucc
  have d := h.2 i.succ
  have sx := rise x i
  have sz := rise z i
  unfold highRule
  by_cases e : (z i).val = 0 ∧ (x i).val = 1
  · cases f : b ⟨i,e⟩
    · refine ⟨pre z i.succ,⟨by omega,by omega,by omega,by omega,?_⟩,?_⟩
      · intro p
        simp [f]
      · intro t ht
        have k := ht.2.2.2.2 e
        simp [f] at k
        omega
    · refine ⟨pre z i.succ+1,⟨by omega,by omega,by omega,by omega,?_⟩,?_⟩
      · intro p
        simp [f]
      · intro t ht
        have k := ht.2.2.2.2 e
        simp [f] at k
        omega
  · refine ⟨max (pre x i.castSucc) (pre z i.succ),
      ⟨by omega,by omega,by omega,by omega,fun p => False.elim (e p)⟩,?_⟩
    intro t ht
    omega

lemma high_unique (h : Weak x z) (hx : EmptyEnd x) (b : Marks z x) :
    ∃! y, Strip x y ∧ Strict y z ∧ departure x y z = b := by
  choose f good using fun i => (high_choice h b i).exists
  let g : Fin (m+1) → ℕ := Fin.cases 0 f
  have cut (i : Fin m) : highRule x z b i (g i.succ) := by simpa [g] using good i
  have init : g 0 = 0 := by simp [g]
  have limits (j : Fin (m+1)) : pre z j ≤ g j ∧ g j ≤ pre x j := by
    cases j using Fin.cases with
    | zero => simp [init,start]
    | succ i => exact ⟨(cut i).1,(cut i).2.1⟩
  have last : g (Fin.last m) = mass x := by
    unfold mass
    generalize hlast : Fin.last m = j
    cases j using Fin.cases with
    | zero => simp [init,start]
    | succ i =>
      apply le_antisymm (limits _).2
      rw [rise,hx i hlast.symm,Nat.add_zero]
      exact (cut i).2.2.1
  obtain ⟨y,hy⟩ := realize g init (by
    intro i
    have t := cut i
    exact ⟨(limits i.castSucc).2.trans t.2.2.1,
      t.2.2.2.1.trans (Nat.add_le_add_right (limits i.castSucc).1 _)⟩)
  have massy : mass y = mass x := by unfold mass; rw [hy]; exact last
  refine ⟨y,?_,?_⟩
  · refine ⟨⟨massy.symm,?_,?_⟩,⟨massy.trans h.1,?_,?_⟩,?_⟩
    · rw [hy]; exact fun i => (limits i).2
    · rw [hy]; exact fun i => (cut i).2.2.1
    · rw [hy]; exact fun i => (limits i).1
    · rw [hy]; exact fun i => (cut i).2.2.2.1
    · funext i
      unfold departure
      rw [hy]
      exact (cut i.val).2.2.2.2 i.property
  · rintro v ⟨hv,lv,e⟩
    apply by_prefix
    rw [hy]
    funext j
    cases j using Fin.cases with
    | zero => rw [init,start]
    | succ i =>
      have k : highRule x z b i (pre v i.succ) :=
        ⟨lv.2.1 _,hv.2.1 _,hv.2.2 _,lv.2.2 _,fun p => congrFun e ⟨i,p⟩⟩
      exact (high_choice h b i).unique k (cut i)

end
end Box206


namespace Box206
open Finset OMA.S_mo_206630
open scoped Classical
noncomputable section

variable {m : ℕ} {x y z : Row m}

def arrival (x y z : Row m) : Marks x z :=
  fun i => decide (pre z i.val.castSucc < pre y i.val.castSucc)

def lowRule (x z : Row m) (b : Marks x z) (i : Fin m) (t : ℕ) :=
  pre z i.castSucc ≤ t ∧ t ≤ pre x i.castSucc ∧
  pre x i.succ ≤ t + 1 ∧ t ≤ pre z i.succ ∧
  ∀ h, decide (pre z i.castSucc < t) = b ⟨i,h⟩

lemma low_choice (h : Weak x z) (b : Marks x z) (i : Fin m) :
    ∃! t, lowRule x z b i t := by
  have a := h.2 i.castSucc
  have d := h.2 i.succ
  have sx := rise x i
  have sz := rise z i
  unfold lowRule
  by_cases e : (x i).val = 0 ∧ (z i).val = 1
  · cases f : b ⟨i,e⟩
    · refine ⟨pre z i.castSucc,⟨by omega,by omega,by omega,by omega,?_⟩,?_⟩
      · intro p
        simp [f]
      · intro t ht
        have k := ht.2.2.2.2 e
        simp [f] at k
        omega
    · refine ⟨pre z i.castSucc+1,⟨by omega,by omega,by omega,by omega,?_⟩,?_⟩
      · intro p
        simp [f]
      · intro t ht
        have k := ht.2.2.2.2 e
        simp [f] at k
        omega
  · refine ⟨min (pre x i.castSucc) (pre z i.succ),
      ⟨by omega,by omega,by omega,by omega,fun p => False.elim (e p)⟩,?_⟩
    intro t ht
    omega

lemma low_unique (h : Weak x z) (b : Marks x z) :
    ∃! y, Strict x y ∧ Strip y z ∧ arrival x y z = b := by
  choose f good using fun i => (low_choice h b i).exists
  let g : Fin (m+1) → ℕ := Fin.lastCases (mass z) f
  have cut (i : Fin m) : lowRule x z b i (g i.castSucc) := by
    simpa [g] using good i
  have last : g (Fin.last m) = mass z := by simp [g]
  have limits (j : Fin (m+1)) : pre z j ≤ g j ∧ g j ≤ pre x j := by
    cases j using Fin.lastCases with
    | last => rw [last]; exact ⟨le_rfl, (Nat.le_succ _).trans h.1.symm.le⟩
    | cast i => exact ⟨(cut i).1,(cut i).2.1⟩
  have init : g 0 = 0 := by have := (limits 0).2; rw [start] at this; omega
  obtain ⟨y,hy⟩ := realize g init (by
    intro i
    have t := cut i
    exact ⟨t.2.2.2.1.trans (limits i.succ).1,(limits i.succ).2.trans t.2.2.1⟩)
  have massy : mass y = mass z := by unfold mass; rw [hy]; exact last
  refine ⟨y,?_,?_⟩
  · refine ⟨⟨h.1.trans (by rw [massy]),?_,?_⟩,⟨massy,?_,?_⟩,?_⟩
    · rw [hy]; exact fun i => (limits i).2
    · rw [hy]; exact fun i => (cut i).2.2.1
    · rw [hy]; exact fun i => (limits i).1
    · rw [hy]; exact fun i => (cut i).2.2.2.1
    · funext i
      unfold arrival
      rw [hy]
      exact (cut i.val).2.2.2.2 i.property
  · rintro v ⟨hv,lv,e⟩
    apply by_prefix
    rw [hy]
    funext j
    cases j using Fin.lastCases with
    | last => exact lv.1.trans last.symm
    | cast i =>
      have k : lowRule x z b i (pre v i.castSucc) :=
        ⟨lv.2.1 _,hv.2.1 _,hv.2.2 _,lv.2.2 _,fun p => congrFun e ⟨i,p⟩⟩
      exact (low_choice h b i).unique k (cut i)

end
end Box206

/-! ## Threading the local move through the triangle -/


namespace Box206
open Finset OMA.S_mo_206630
open scoped Classical
noncomputable section

variable {m n : ℕ} {x y z : Row m}

/-- The only auxiliary indexing is the order of free sites.
Use the final slot for the row's incoming bit. -/
def number {I : Type} [LinearOrder I] [Fintype I] (h : Fintype.card I = n) :
    I ≃ Fin n :=
  let u := (univ : Finset I).orderIsoOfFin (card_univ.trans h)
  { toFun := fun i => u.symm ⟨i,mem_univ _⟩
    invFun := fun j => (u j).val
    left_inv := fun i => by simp
    right_inv := fun j => by simp }

def assign (h : Weak x z) : Marks z x ≃ Marks x z × Bool :=
  let e : Only z x ≃ (Only x z ⊕ Unit) :=
    (number (balance_diff h)).trans
      (finSumFinEquiv.symm.trans
        (Equiv.sumCongr (number rfl).symm (number (show Fintype.card Unit = 1 by simp)).symm))
  (Equiv.arrowCongr e (Equiv.refl Bool)).trans
    ((Equiv.sumArrowEquivProdArrow _ _ Bool).trans
      (Equiv.prodCongr (Equiv.refl _) (Equiv.funUnique Unit Bool)))

def translate (x z : Row m) (b : Marks z x) : Marks x z × Bool :=
  if h : Weak x z then assign h b else (fun _ => false,false)

def gate (x u y z : Row m) (t : Bool) :=
  translate x z (departure x u z) = (arrival x y z,t)

lemma gate_unique (a : Strict x y) (b : Strip y z) (hx : EmptyEnd x) (t : Bool) :
    ∃! u, Strip x u ∧ Strict u z ∧ gate x u y z t := by
  have h := weak_below a b
  have rule (u : Row m) :
      gate x u y z t ↔ departure x u z = (assign h).symm (arrival x y z,t) := by
    simp only [gate,translate, dif_pos h, Equiv.eq_symm_apply]
  simp_rw [rule]
  exact high_unique h hx _

lemma read_unique {u : Row m} (a : Strip x u) (b : Strict u z) :
    ∃! p : Row m × Bool, Strict x p.1 ∧ Strip p.1 z ∧ gate x u p.1 z p.2 := by
  let out := translate x z (departure x u z)
  obtain ⟨y,⟨hy,sy,t⟩,uniq⟩ := low_unique (weak_above a b) out.1
  refine ⟨(y,out.2),⟨hy,sy,?_⟩,?_⟩
  · exact Prod.ext t.symm rfl
  · rintro ⟨y',b'⟩ ⟨k,l,e⟩
    exact Prod.ext (uniq y' ⟨k,l,(congrArg Prod.fst e).symm⟩) (congrArg Prod.snd e).symm

abbrev Tile (n m : ℕ) := SymmBox n m

def first (p : Tile n m) := p.val 0
def rest (p : Tile (n+1) m) : Tile n m :=
  ⟨fun i => p.val i.succ, p.property.1, fun i => p.property.2 i.succ⟩

lemma first_rest (p : Tile (n+1) m) : Strict (first p) (first (rest p)) :=
  p.property.2 0

def push (x : Row m) (p : Tile n m) (h : Strict x (first p)) : Tile (n+1) m :=
  ⟨Fin.cons x p.val, by
    constructor
    · rw [← Fin.succ_last,Fin.cons_succ]
      exact p.property.1
    intro i
    cases i using Fin.cases with
    | zero => simpa [first] using h
    | succ i =>
      rw [← Fin.succ_castSucc,Fin.cons_succ,Fin.cons_succ]
      exact p.property.2 i⟩

lemma first_push (h : Strict x (first p)) : first (push x p h) = x := by
  simp [first,push]

lemma rest_push (h : Strict x (first p)) : rest (push x p h) = p := by
  apply Subtype.ext
  funext i
  simp [rest,push]

lemma tile_ext {p q : Tile (n+1) m} (a : first p = first q) (b : rest p = rest q) : p=q := by
  apply Subtype.ext
  funext i
  cases i using Fin.cases with
  | zero => exact a
  | succ i => exact congrArg (fun u : Tile n m => u.val i) b

def Woven (p q : Tile n m) (bits : Fin n → Bool) : Prop :=
  (∀ i, Strip (p.val i) (q.val i)) ∧
  ∀ i : Fin n, gate (p.val i.castSucc) (q.val i.castSucc)
    (p.val i.succ) (q.val i.succ) (bits i)

lemma woven_succ (p q : Tile (n+1) m) (b : Fin (n+1) → Bool) :
    Woven p q b ↔ Strip (first p) (first q) ∧
      Woven (rest p) (rest q) (Fin.tail b) ∧
      gate (first p) (first q) (first (rest p)) (first (rest q)) (b 0) := by
  constructor
  · rintro ⟨s,r⟩
    exact ⟨s 0,⟨fun i => s i.succ,fun i => r i.succ⟩,r 0⟩
  · rintro ⟨s,⟨v,w⟩,r⟩
    constructor
    · intro i
      cases i using Fin.cases with
      | zero => exact s
      | succ i => exact v i
    · intro i
      cases i using Fin.cases with
      | zero => exact r
      | succ i => exact w i

lemma first_empty (p : Tile 0 m) : first p = 0 := p.property.1

lemma empty_tile (p q : Tile 0 m) : p=q := by
  apply Subtype.ext
  funext i
  have h : i=0 := by apply Fin.ext; simp
  rw [h]
  exact (first_empty p).trans (first_empty q).symm

lemma weave_empty (p q : Tile 0 m) (b : Fin 0 → Bool) : Woven p q b := by
  refine ⟨?_, fun i => Fin.elim0 i⟩
  intro i
  rw [empty_tile p q]
  exact ⟨rfl,fun _ => le_rfl,fun _ => by rw [rise]; omega⟩

end
end Box206


namespace Box206
open Finset OMA.S_mo_206630
open scoped Classical
noncomputable section

variable {m n : ℕ} {x y z : Row m}

/-- Read the seed from the bottom upward, with one independent bit per row. -/
lemma weave_forward (p : Tile n m) (b : Fin n → Bool) (e : EmptyEnd (first p)) :
    ∃! q, Woven p q b := by
  induction n with
  | zero => exact ⟨p,weave_empty _ _ _,fun q _ => empty_tile _ _⟩
  | succ n ih =>
    have s := first_rest p
    obtain ⟨q,hq,u⟩ := ih (rest p) (Fin.tail b) (right_zero s)
    obtain ⟨w,⟨t,a,d⟩,r⟩ := gate_unique s (hq.1 0) e (b 0)
    change Strict w (first q) at a
    refine ⟨push w q a,?_,?_⟩
    · change Woven p (push w q a) b
      rw [woven_succ,first_push,rest_push]
      exact ⟨t,hq,d⟩
    · intro v hv
      rw [woven_succ] at hv
      have m := u (rest v) hv.2.1
      have j := first_rest v
      rw [m] at j
      have z := hv.2.2
      rw [m] at z
      apply tile_ext
      · rw [first_push]
        exact r _ ⟨hv.1,j,z⟩
      · rw [rest_push]
        exact m

/-- Read the inverse from the top down. The boundary marks give the predecessor
of the first row. Each successive gate reads off the new marks and one bit. -/
lemma weave_backward (q : Tile n m) (h : Weak x (first q)) (d : Marks x (first q)) :
    ∃! p : Tile n m × (Fin n → Bool),
      Strict x (first p.1) ∧ Woven p.1 q p.2 ∧ arrival x (first p.1) (first q) = d := by
  induction n generalizing x with
  | zero =>
    obtain ⟨y,⟨k,l,hb⟩,uniq⟩ := low_unique h d
    have eq : y = first q := by
      rw [first_empty]
      apply zero_mass
      rw [l.1,first_empty]
      simp [mass,pre]
    subst y
    refine ⟨(q,fun _ => false),⟨k,weave_empty _ _ _,hb⟩,?_⟩
    exact fun _ _ => Prod.ext (empty_tile _ _) (funext fun i => Fin.elim0 i)
  | succ n ih =>
    obtain ⟨y,⟨k,l,hb⟩,uniq⟩ := low_unique h d
    have hq := first_rest q
    have w := weak_above l hq
    let out := translate y (first (rest q)) (departure y (first q) (first (rest q)))
    obtain ⟨⟨p,b⟩,⟨kp,kb,ke⟩,u⟩ := ih (rest q) w out.1
    change Strict y (first p) at kp
    change Woven p (rest q) b at kb
    change arrival y (first p) (first (rest q)) = out.1 at ke
    let bits : Fin (n+1) → Bool := Fin.cons out.2 b
    refine ⟨(push y p kp,bits),?_,?_⟩
    · change Strict x (first (push y p kp)) ∧ Woven (push y p kp) q bits ∧ _
      simp only [woven_succ, first_push, rest_push]
      refine ⟨k,⟨l,kb,?_⟩,hb⟩
      exact Prod.ext ke.symm rfl
    · rintro ⟨v,c⟩ ⟨j,r,e⟩
      change Woven v q c at r
      rw [woven_succ] at r
      have m := uniq (first v) ⟨j,r.1,e⟩
      have b₁ := first_rest v
      have b₂ := r.2.2
      rw [m] at b₁ b₂
      have eq : out = (arrival y (first (rest v)) (first (rest q)), c 0) := b₂
      have sc := u (rest v,Fin.tail c) ⟨b₁,r.2.1,(congrArg Prod.fst eq).symm⟩
      have va : rest v = p := congrArg Prod.fst sc
      have vb : Fin.tail c = b := congrArg Prod.snd sc
      apply Prod.ext
      · apply tile_ext
        · exact m.trans (first_push kp).symm
        · exact va.trans (rest_push kp).symm
      · change c = bits
        unfold bits
        rw [← vb,show out.2 = c 0 from congrArg Prod.snd eq, Fin.cons_self_tail]

end
end Box206


namespace Box206
open Finset OMA.S_mo_206630
open scoped Classical
noncomputable section

variable {m k : ℕ}

lemma permutation {α β : Type} (r : α → β → Prop)
    (l : ∀ a, ∃! b, r a b) (u : ∀ b, ∃! a, r a b) :
    ∃ e : α ≃ β, ∀ a, r a (e a) := by
  choose f hf using fun a => (l a).exists
  choose g hg using fun b => (u b).exists
  exact ⟨⟨f,g,fun a => (u (f a)).unique (hg _) (hf _),
    fun b => (l (g b)).unique (hf _) (hg _)⟩,hf⟩

def aligned (s : Seed k m) (d : Decorated k m) :=
  s.1.val.1 = d.1.val.1 ∧ Woven s.1.val.2 d.1.val.2 s.2 ∧
    arrival (first d.1.val.1) (first s.1.val.2) (first d.1.val.2) = d.2

lemma forwards (s : Seed k m) : ∃! d, aligned s d := by
  rcases s with ⟨⟨⟨a,p⟩,h⟩,b⟩
  change Strict (first a) (first p) at h
  obtain ⟨q,hq,u⟩ := weave_forward p b (right_zero h)
  let d : Decorated k m := ⟨⟨(a,q),weak_below h (hq.1 0)⟩,
    arrival (first a) (first p) (first q)⟩
  refine ⟨d,⟨rfl,hq,rfl⟩,?_⟩
  rintro ⟨⟨⟨a',q'⟩,h'⟩,c⟩ ⟨l,w,e⟩
  change a = a' at l
  subst a'
  obtain rfl := u q' w
  change arrival (first a) (first p) (first q') = c at e
  subst c
  rfl

lemma backwards (d : Decorated k m) : ∃! s, aligned s d := by
  rcases d with ⟨⟨⟨a,q⟩,h⟩,b⟩
  change Weak (first a) (first q) at h
  obtain ⟨⟨p,c⟩,⟨hp,t,e⟩,u⟩ := weave_backward q h b
  refine ⟨(⟨(a,p),hp⟩,c),⟨rfl,t,e⟩,?_⟩
  rintro ⟨⟨⟨a',p'⟩,h'⟩,c'⟩ ⟨l,w,j⟩
  change a' = a at l
  subst a'
  have same : (p',c') = (p,c) := u (p',c') ⟨h',w,j⟩
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj same
  rfl

lemma insertions (k m : ℕ) : ∃ e : Seed k m ≃ Decorated k m,
    ∀ s, Insertion s.1.val (e s).1.val := by
  obtain ⟨e,h⟩ := permutation aligned (forwards (k:=k) (m:=m)) backwards
  exact ⟨e, fun s => ⟨(h s).1,(h s).2.1.1⟩⟩

end
end Box206

/-! ## Unoriented wires and the independent choices on their paths -/


namespace Box206
open Finset OMA.S_mo_206630
open scoped Classical
noncomputable section

/-- A wiring has free boundary ends and internal links of size zero or two.
The incidence identity says each wire has two ends in total. -/
structure Wiring (E I : Type) [Fintype I] [DecidableEq E] where
  singles : Finset E
  ends : Finset E
  links : I → Finset E
  external : ends ⊆ singles
  inside : ∀ i, links i ⊆ singles
  pairs : ∀ i, (links i).card = 0 ∨ (links i).card = 2
  incidence : ∀ A ⊆ singles, 2*A.card = (A ∩ ends).card + ∑ i, (A ∩ links i).card

namespace Wiring

variable {E I : Type} [Fintype I] [DecidableEq E] (w : Wiring E I)

def Closed (P : E → Prop) : Prop :=
  ∀ i, ∀ x ∈ w.links i, ∀ y ∈ w.links i, P x → P y

def Connected (x y : E) : Prop := ∀ P, w.Closed P → P x → P y

def block (x : E) := w.singles.filter (w.Connected x)

def pieces := w.singles.image w.block

def paths := w.pieces.filter fun A => (A ∩ w.ends).Nonempty

def internal (A : Finset E) := univ.filter fun i => (w.links i).Nonempty ∧ w.links i ⊆ A

variable {w} {x y z : E} {i : I} {A B : Finset E}

lemma path_refl (w : Wiring E I) (x : E) : w.Connected x x := fun _ _ p => p

lemma symm (p : w.Connected x y) : w.Connected y x := by
  intro P h hy
  by_contra hx
  exact (p (fun a => ¬ P a) (fun i j hj k hk n t => n (h i k hk j hj t)) hx) hy

lemma chain (p : w.Connected x y) (q : w.Connected y z) : w.Connected x z :=
  fun P h e => q P h (p P h e)

lemma pair_path (a : x ∈ w.links i) (b : y ∈ w.links i) : w.Connected x y :=
  fun _ h e => h i x a y b e

lemma block_eq (a : w.Connected x y) : w.block x = w.block y := by
  ext z
  simp only [block,mem_filter]
  exact and_congr_right fun _ => ⟨chain (symm a),chain a⟩

lemma in_block (a : x ∈ w.singles) : x ∈ w.block x := mem_filter.mpr ⟨a,w.path_refl x⟩

lemma one_piece (a : A ∈ w.pieces) (b : x ∈ A) : A = w.block x := by
  obtain ⟨y,_,rfl⟩ := mem_image.mp a
  exact block_eq (mem_filter.mp b).2

lemma joined (a : A ∈ w.pieces) (b : x ∈ A) (j : x ∈ w.links i) : w.links i ⊆ A := by
  rw [one_piece a b]
  exact fun y t => mem_filter.mpr ⟨w.inside _ t,pair_path j t⟩

lemma sub (w : Wiring E I) (x : E) : w.block x ⊆ w.singles := filter_subset _ _

lemma no_escape (_hx : x ∈ w.singles) (h : A ⊆ w.block x) (u : x ∈ A)
    (ne : A ≠ w.block x) : ∃ i, (A ∩ w.links i).Nonempty ∧ ¬ w.links i ⊆ A := by
  by_contra! neg
  apply ne
  have k : w.Closed (· ∈ A) := by
    intro i t ht y hy e
    exact neg i ⟨t,mem_inter.mpr ⟨e,ht⟩⟩ hy
  exact Subset.antisymm h (fun y t => (mem_filter.mp t).2 _ k u)

/-- A connected class contains at least its order minus one internal links.
Grow it by one fresh link at a time. -/
lemma growing (hx : x ∈ w.singles) (A : Finset E) (h : A ⊆ w.block x) (u : x ∈ A)
    (le : A.card ≤ (w.internal A).card + 1) :
    (w.block x).card ≤ (w.internal (w.block x)).card + 1 := by
  by_cases e : A=w.block x
  · rwa [← e]
  obtain ⟨i,⟨t,ht⟩,out⟩ := no_escape hx h u e
  obtain ⟨a,b⟩ := mem_inter.mp ht
  have safe : w.links i ⊆ w.block x :=
    joined (mem_image_of_mem _ hx) (h a) b
  let B := A ∪ w.links i
  have grow : A ⊂ B := ssubset_iff_of_subset subset_union_left |>.mpr (by
    by_contra! neg
    exact out (fun y hy => neg y (mem_union_right _ hy)))
  have add : B.card ≤ A.card + 1 := by
    have k : 0 < (A ∩ w.links i).card := card_pos.mpr ⟨t,ht⟩
    have l := card_union_add_card_inter A (w.links i)
    have f := w.pairs i
    unfold B
    omega
  have j : w.internal A ⊂ w.internal B := by
    refine ⟨?_,?_⟩
    · intro i hi
      obtain ⟨_,e,o⟩ := mem_filter.mp hi
      exact mem_filter.mpr ⟨mem_univ _,e,o.trans grow.1⟩
    · intro h'
      have k : i ∈ w.internal B := mem_filter.mpr ⟨mem_univ _, ⟨t,b⟩,subset_union_right⟩
      exact out (mem_filter.mp (h' k)).2.2
  have lt := card_lt_card j
  exact growing hx B (union_subset h safe) (grow.1 u) (by omega)
termination_by (w.block x).card - A.card
decreasing_by
  have le' : B.card ≤ (w.block x).card := card_le_card (union_subset h safe)
  have lt' := card_lt_card grow
  exact Nat.sub_lt_sub_left (lt'.trans_le le') lt'

lemma path_pair (a : A ∈ w.paths) : (A ∩ w.ends).card = 2 := by
  obtain ⟨q,h⟩ := mem_filter.mp a
  obtain ⟨x,hx,rfl⟩ := mem_image.mp q
  have e : ∑ i, (w.block x ∩ w.links i).card = 2 * (w.internal (w.block x)).card := by
    calc
      _ = ∑ i ∈ w.internal (w.block x), 2 := by
        unfold internal
        rw [sum_filter]
        apply sum_congr rfl
        intro i _
        by_cases k : (w.block x ∩ w.links i).Nonempty
        · obtain ⟨y,hy⟩ := k
          obtain ⟨b,c⟩ := mem_inter.mp hy
          have f := joined q b c
          rw [if_pos (And.intro (show (w.links i).Nonempty from ⟨y,c⟩) f),
            inter_eq_right.mpr f]
          exact (w.pairs _).resolve_left (card_pos.mpr ⟨y,c⟩).ne'
        · rw [not_nonempty_iff_eq_empty.mp k,card_empty,if_neg]
          rintro ⟨⟨y,hy⟩,sub⟩
          exact k ⟨y,mem_inter.mpr ⟨sub hy,hy⟩⟩
      _ = _ := by simp [Nat.mul_comm]
  have small := growing hx {x} (singleton_subset_iff.mpr (in_block hx))
    (mem_singleton_self _) (by simp)
  have p := w.incidence _ (w.sub x)
  have d := card_pos.mpr h
  omega

lemma path_card (w : Wiring E I) : w.ends.card = w.paths.card * 2 := by
  let edges (A : Finset E) := A ∩ w.ends
  have both : w.ends = w.paths.biUnion edges := by
    ext x
    rw [mem_biUnion]
    constructor
    · intro hx
      have b := w.external hx
      have d : x ∈ edges (w.block x) := mem_inter.mpr ⟨in_block b,hx⟩
      exact ⟨w.block x,mem_filter.mpr ⟨mem_image_of_mem _ b,⟨x,d⟩⟩,d⟩
    · rintro ⟨_,_,m⟩
      exact (mem_inter.mp m).2
  have dis : (↑w.paths : Set (Finset E)).PairwiseDisjoint edges := by
    intro A ha B hb ne
    refine disjoint_left.mpr ?_
    intro x a b
    have ta := one_piece (mem_filter.mp ha).1 (mem_inter.mp a).1
    have tb := one_piece (mem_filter.mp hb).1 (mem_inter.mp b).1
    exact ne (ta.trans tb.symm)
  rw [both,card_biUnion dis]
  exact (sum_congr rfl (fun A h => path_pair h)).trans (by simp)

end Wiring
end
end Box206


namespace Box206.Wiring
open Finset OMA.S_mo_206630
open scoped Classical
noncomputable section

variable {E I : Type} [Fintype I] [DecidableEq E] (w : Wiring E I) (z : E)

def free := w.paths.erase (w.block z)

def Coherent (a : E → Bool) :=
  (∀ x, x ∉ w.singles → a x = false) ∧ a z = false ∧
  ∀ i, ∀ x ∈ w.links i, ∀ y ∈ w.links i, a x = a y

abbrev State := {a : E → Bool // w.Coherent z a}

def Quiet (a : w.State z) := ∀ e ∈ w.ends, a.val e = false

abbrev Bits := ↥(w.free z) → Bool

variable {w z} {x y : E}

lemma free_card (p : z ∈ w.ends) : Fintype.card ↥(w.free z) = w.paths.card - 1 := by
  have q := w.external p
  have a : w.block z ∈ w.paths :=
    mem_filter.mpr ⟨mem_image_of_mem _ q,⟨z,mem_inter.mpr ⟨in_block q,p⟩⟩⟩
  rw [Fintype.card_coe,free,card_erase_of_mem a]

lemma frozen (a : w.State z) (t : w.Connected x y) : a.val x = a.val y :=
  t (fun u => a.val x = a.val u)
    (fun i u hu v hv k => k.trans (a.property.2.2 i u hu v hv)) rfl

lemma joined_value (a : w.State z) (hx : x ∈ w.singles)
    (t : w.block x = w.block y) : a.val x = a.val y := by
  have h := in_block hx
  rw [t] at h
  exact (frozen a (mem_filter.mp h).2).symm

lemma hit_boundary (u : ↥(w.free z)) : (u.val ∩ w.ends).Nonempty :=
  (mem_filter.mp (mem_of_mem_erase u.property)).2

def select (u : ↥(w.free z)) : E := (hit_boundary u).choose

lemma selected (u : ↥(w.free z)) : select u ∈ w.ends ∧ w.block (select u) = u.val := by
  have t : select u ∈ u.val ∩ w.ends := (hit_boundary u).choose_spec
  have p := mem_inter.mp t
  exact ⟨p.2,(one_piece (mem_filter.mp (mem_of_mem_erase u.property)).1 p.1).symm⟩

def storeBits (a : w.State z) : w.Bits z := fun u => a.val (select u)

def dye (a : w.State z) (b : w.Bits z) : w.State z :=
  ⟨fun e => if t : w.block e ∈ w.free z then b ⟨_,t⟩ else a.val e, by
    constructor
    · intro x hx
      have neg : w.block x ∉ w.free z := by
        intro m
        obtain ⟨y,hy⟩ := hit_boundary (w:=w) (z:=z) ⟨_,m⟩
        have t := (mem_inter.mp hy).1
        have r := (mem_filter.mp t).2
        have : w.Closed (· ∈ w.singles) := fun i _ _ v hv _ => w.inside i hv
        exact hx (symm r _ this (w.external (mem_inter.mp hy).2))
      simp only [dif_neg neg]
      exact a.property.1 _ hx
    constructor
    · simp only [dif_neg (show w.block z ∉ w.free z from notMem_erase _ _)]
      exact a.property.2.1
    · intro i x hx y hy
      have t := pair_path hx hy
      simp only [block_eq t,frozen a t]⟩

lemma retrieve (a : w.State z) (b : w.Bits z) : storeBits (dye a b) = b := by
  funext u
  have t := (selected u).2
  have k : w.block (select u) ∈ w.free z := t.symm ▸ u.property
  simp only [storeBits,dye,dif_pos k]
  exact congrArg b (Subtype.ext t)

def clear (a : w.State z) : w.State z := dye a (fun _ => false)

lemma silent (a : w.State z) : w.Quiet z (clear a) := by
  intro e h
  have p : w.block e ∈ w.paths :=
    mem_filter.mpr ⟨mem_image_of_mem _ (w.external h), ⟨e,mem_inter.mpr ⟨in_block (w.external h),h⟩⟩⟩
  by_cases k : w.block e = w.block z
  · simp only [clear,dye,free,k,notMem_erase,↓reduceDIte]
    exact (joined_value a (w.external h) k).trans a.property.2.1
  · simp only [clear,dye,dif_pos (show w.block e ∈ w.free z from mem_erase.mpr ⟨k,p⟩)]

lemma recover (a : w.State z) : dye (clear a) (storeBits a) = a := by
  apply Subtype.ext
  funext e
  by_cases t : w.block e ∈ w.free z
  · let i : ↥(w.free z) := ⟨_,t⟩
    have q := selected i
    simp only [dye,dif_pos t,storeBits]
    exact joined_value a (w.external q.1) q.2
  · simp only [clear,dye,dif_neg t]

lemma clear_fixed (a : w.State z) (ha : w.Quiet z a) (b : w.Bits z) :
    clear (dye a b) = a := by
  apply Subtype.ext
  funext e
  by_cases t : w.block e ∈ w.free z
  · let i : ↥(w.free z) := ⟨_,t⟩
    have q := selected i
    simp only [clear,dye,dif_pos t]
    exact (ha _ q.1).symm.trans (joined_value a (w.external q.1) q.2)
  · simp only [clear,dye,dif_neg t]

def unpack (w : Wiring E I) (z : E) :
    w.State z ≃ {a : w.State z // w.Quiet z a} × w.Bits z where
  toFun a := (⟨clear a,silent a⟩,storeBits a)
  invFun p := dye p.1.val p.2
  left_inv a := recover a
  right_inv p := Prod.ext (Subtype.ext (clear_fixed p.1.val p.1.property p.2)) (retrieve _ _)

end
end Box206.Wiring

/-! ## Grid flows encoding interlacing rows -/


namespace Box206
open Finset OMA.S_mo_206630
open scoped Classical
noncomputable section

abbrev Cable (n m : ℕ) := ((Fin (n+1) × Fin m) ⊕ (Fin n × Fin (m+1)))
abbrev State (n m : ℕ) := Cable n m → ℕ
abbrev Levels (n m : ℕ) := Fin (n+1) → Fin (m+1) → ℕ

variable {m n k : ℕ} {p : Fin (n+1) → Row m} {r : Fin n → ℕ}

def V (a : Fin (n+1)) (i : Fin m) : Cable n m := .inl (a,i)
def H (a : Fin n) (i : Fin (m+1)) : Cable n m := .inr (a,i)
def north (a : Fin n) (i : Fin m) : Cable n m := V a.castSucc i
def south (a : Fin n) (i : Fin m) : Cable n m := V a.succ i
def west (a : Fin n) (i : Fin m) : Cable n m := H a i.castSucc
def east (a : Fin n) (i : Fin m) : Cable n m := H a i.succ

def Law (a b c d : ℕ) := a+b = c+d ∧ a+b ≤ 1

structure Flow (f : State n m) (r : Fin n → ℕ) : Prop where
  base : ∀ i, f (V (Fin.last n) i) = 0
  leftSide : ∀ a, f (H a 0) = 0
  exits : ∀ a, f (H a (Fin.last m)) = r a
  rule : ∀ a i, Law (f (north a i)) (f (west a i)) (f (south a i)) (f (east a i))

def levels (p : Fin (n+1) → Row m) : Levels n m := fun a => pre (p a)

def raw (f : State n m) : Levels n m := fun a j =>
  ∑ i : Fin m, if i.val < j.val then f (V a i) else 0

def differences (h : Levels n m) : State n m
  | .inl (a,i) => h a i.succ - h a i.castSucc
  | .inr (a,i) => h a.castSucc i - h a.succ i

def lay (p : Fin (n+1) → Row m) := differences (levels p)

def Rows (p : Fin (n+1) → Row m) (r : Fin n → ℕ) :=
  p (Fin.last n) = 0 ∧
  ∀ a : Fin n, mass (p a.castSucc) = mass (p a.succ) + r a ∧
    (∀ i, pre (p a.succ) i ≤ pre (p a.castSucc) i) ∧
    (∀ i : Fin m, pre (p a.castSucc) i.succ ≤ pre (p a.succ) i.castSucc + 1)

lemma lay_V (a : Fin (n+1)) (i : Fin m) :
    lay p (V a i) = (p a i).val := by simp [lay,V,differences,levels,rise]

lemma lay_H (a : Fin n) (i : Fin (m+1)) :
    lay p (H a i) = pre (p a.castSucc) i - pre (p a.succ) i := rfl

lemma raw_lay (p : Fin (n+1) → Row m) : raw (lay p) = levels p := by
  funext a i
  simp only [raw,lay_V,levels,pre]

lemma raw_zero (f : State n m) (a : Fin (n+1)) : raw f a 0 = 0 := by simp [raw]

lemma raw_rise (f : State n m) (a : Fin (n+1)) (i : Fin m) :
    raw f a i.succ = raw f a i.castSucc + f (V a i) := by
  unfold raw
  conv_rhs => arg 2; rw [← sum_ite_eq univ i (fun j => f (V a j)) |>.trans (if_pos (mem_univ i))]
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro j _
  simp [Fin.ext_iff]
  split_ifs <;> omega

lemma raw_sum (f g : State n m) (a : Fin (n+1)) (i : Fin (m+1)) :
    raw (f+g) a i = raw f a i + raw g a i := by
  simp only [raw,Pi.add_apply,← sum_add_distrib]
  apply sum_congr rfl
  intro j _
  split <;> simp

lemma lay_flow (t : Rows p r) : Flow (lay p) r := by
  constructor
  · intro i
    rw [lay_V,t.1]
    rfl
  · intro a
    rw [lay_H,start,start,Nat.sub_zero]
  · intro a
    change mass (p a.castSucc) - mass (p a.succ) = r a
    rw [(t.2 a).1,Nat.add_sub_cancel_left]
  · intro a i
    have q := t.2 a
    have l := q.2.1 i.castSucc
    have u := q.2.1 i.succ
    have w := q.2.2 i
    have big := rise (p a.castSucc) i
    have small := rise (p a.succ) i
    simp only [north,west,south,east,lay_V,lay_H,Law]
    omega

variable {f g : State n m}

lemma bounded (h : Flow f r) (e : Cable n m) : f e ≤ 1 := by
  rcases e with ⟨a,i⟩|⟨a,i⟩
  · cases a using Fin.lastCases with
    | last => exact le_trans (h.base _).le (Nat.zero_le _)
    | cast a => exact (Nat.le_add_right _ _).trans (h.rule a i).2
  · cases i using Fin.cases with
    | zero => exact le_trans (h.leftSide _).le (Nat.zero_le _)
    | succ i =>
      obtain ⟨k,l⟩ := h.rule a i
      exact (Nat.le_add_left _ _).trans (k.symm.le.trans l)

lemma raw_gap (h : Flow f r) (a : Fin n) (i : Fin (m+1)) :
    raw f a.castSucc i = raw f a.succ i + f (H a i) := by
  induction i using Fin.induction with
  | zero => simp [raw_zero,h.leftSide]
  | succ i ih =>
    have law := (h.rule a i).1
    unfold north west south east at law
    rw [raw_rise,raw_rise]
    omega

lemma reproduce (h : Flow f r) : differences (raw f) = f := by
  funext e
  rcases e with ⟨a,i⟩|⟨a,i⟩
  · change raw f a i.succ - raw f a i.castSucc = f (V a i)
    rw [raw_rise,Nat.add_sub_cancel_left]
  · change raw f a.castSucc i - raw f a.succ i = f (H a i)
    rw [raw_gap h,Nat.add_sub_cancel_left]

lemma lift_rows (h : Flow f r) : ∃ p, Rows p r ∧ lay p = f := by
  let p (a : Fin (n+1)) (i : Fin m) : Fin 2 := ⟨f (V a i),Nat.lt_succ_of_le (bounded h _)⟩
  have same : levels p = raw f := rfl
  refine ⟨p,⟨?_,?_⟩,reproduce h⟩
  · exact funext fun i => Fin.ext (h.base i)
  · intro a
    refine ⟨?_,?_,?_⟩
    · exact (raw_gap h a _).trans (by rw [h.exits]; rfl)
    · intro i
      exact le_trans (Nat.le_add_right _ _) (raw_gap h a i).symm.le
    · intro i
      change raw f a.castSucc i.succ ≤ raw f a.succ i.castSucc + 1
      rw [raw_rise,raw_gap h]
      have u := (h.rule a i).2
      unfold north west at u
      omega

lemma lay_injective : Function.Injective (lay (n:=n) (m:=m)) := by
  intro p q h
  funext a i
  apply Fin.ext
  exact (lay_V a i).symm.trans ((congrFun h _).trans (lay_V _ _))

end
end Box206


namespace Box206
open Finset OMA.S_mo_206630
open scoped Classical
noncomputable section

variable {m k : ℕ}

def bright (_ : Fin (k+1)) : ℕ := 1
def dim (a : Fin (k+1)) : ℕ := if a = Fin.last k then 0 else 1

def pad (q : Fin (k+1) → Row m) : Fin (k+1+1) → Row m := Fin.lastCases 0 q

lemma pad_rows (q : SymmBox k m) : Rows (pad q.val) dim := by
  constructor
  · simp [pad]
  intro a
  cases a using Fin.lastCases with
  | last =>
    simp [pad,dim,Fin.succ_last,q.property.1,mass,pre]
  | cast a =>
    have ne := Fin.castSucc_ne_last a
    simp only [pad,Fin.lastCases_castSucc,dim,if_neg ne,Fin.succ_castSucc]
    exact q.property.2 a

lemma unpad (p : Fin (k+1+1) → Row m) (h : Rows p dim) :
    ∃ q : SymmBox k m, pad q.val = p := by
  let q := fun i : Fin (k+1) => p i.castSucc
  have e : Triangle q := by
    constructor
    · apply zero_mass
      have d := (h.2 (Fin.last k)).1
      rw [Fin.succ_last,h.1] at d
      simpa [q,dim,pre,mass] using d
    intro a
    have t := h.2 a.castSucc
    simp only [dim, if_neg (Fin.castSucc_ne_last a)] at t
    exact t
  refine ⟨⟨q,e⟩,?_⟩
  funext i
  cases i using Fin.lastCases with
  | last => simp [pad,h.1]
  | cast i => simp [pad,q]

def topFlow (p : PairBox k m) := lay p.1.val
def lowFlow (p : PairBox k m) := lay (pad p.2.val)

def total (p : PairBox k m) := topFlow p + lowFlow p

lemma valid_top (p : PairBox k m) : Flow (topFlow p) bright :=
  lay_flow (show Rows p.1.val bright from p.1.property)

lemma valid_low (p : PairBox k m) : Flow (lowFlow p) dim :=
  lay_flow (pad_rows p.2)

lemma realize_pair (f g : State (k+1) m) (a : Flow f bright) (b : Flow g dim) :
    ∃ p : PairBox k m, topFlow p = f ∧ lowFlow p = g := by
  obtain ⟨p,hp,eq⟩ := lift_rows a
  obtain ⟨q,hq,t⟩ := lift_rows b
  obtain ⟨s,e⟩ := unpad q hq
  exact ⟨(⟨p,hp⟩,s),eq,by simpa only [lowFlow,e] using t⟩

lemma pair_ext {p q : PairBox k m} (a : topFlow p = topFlow q)
    (b : lowFlow p = lowFlow q) : p=q := by
  refine Prod.ext (Subtype.ext (lay_injective a)) (Subtype.ext ?_)
  have t := lay_injective b
  exact funext fun i => by simpa [pad] using congrFun t i.castSucc

lemma superposition {p q : PairBox k m} (h : total p = total q) : Overlay p q := by
  intro r i
  have e := congrFun h (V r.castSucc i)
  simpa only [total,Pi.add_apply,topFlow,lowFlow,lay_V,pad,Fin.lastCases_castSucc] using e

lemma upper_prefix (p : PairBox k m) (i : Fin (m+1)) :
    raw (topFlow p) 0 i = pre (p.1.val 0) i := by simp [topFlow,raw_lay,levels]

lemma lower_prefix (p : PairBox k m) (i : Fin (m+1)) :
    raw (lowFlow p) 0 i = pre (p.2.val 0) i := by
  have h : (0:Fin (k+1+1)) = (0:Fin (k+1)).castSucc := rfl
  simp only [lowFlow,raw_lay,levels]
  rw [h]
  simp only [pad,Fin.lastCases_castSucc]

lemma triangle_mass {n : ℕ} (q : SymmBox n m) (a : Fin (n+1)) :
    mass (q.val a) + a.val = n := by
  induction a using Fin.reverseInduction with
  | last => simp [q.property.1,mass,pre]
  | cast a ih =>
    rw [(q.property.2 a).1,Fin.val_castSucc]
    rw [Fin.val_succ] at ih
    omega

lemma masses (p : PairBox k m) :
    mass (p.1.val 0) = k+1 ∧ mass (p.2.val 0) = k := by
  exact ⟨by simpa using triangle_mass p.1 0,by simpa using triangle_mass p.2 0⟩

end
end Box206

/-! ## Alternating colors by rounding the sum of the two surfaces -/


namespace Box206
open Finset OMA.S_mo_206630
open scoped Classical
noncomputable section

variable {m k : ℕ} (p : PairBox k m)

lemma total_base (i : Fin (m+1)) : raw (total p) (Fin.last (k+1)) i = 0 := by
  simp [raw,total,(valid_top p).base,(valid_low p).base]

lemma total_gap (a : Fin (k+1)) (i : Fin (m+1)) :
    raw (total p) a.castSucc i = raw (total p) a.succ i + total p (H a i) := by
  simp only [total, raw_sum, raw_gap (valid_top p) a i, raw_gap (valid_low p) a i, Pi.add_apply]
  omega

lemma capacity (a : Fin (k+1)) (i : Fin m) :
    raw (total p) a.castSucc i.succ ≤ raw (total p) a.succ i.castSucc + 2 := by
  rw [raw_rise,total_gap]
  have h := ((valid_top p).rule a i).2
  have b := ((valid_low p).rule a i).2
  simp only [north,west,total,Pi.add_apply] at *
  omega

def levelHalf (p : PairBox k m) (t : ℕ) : Levels (k+1) m :=
  fun a i => (raw (total p) a i + t) / 2

def halfGrid (p : PairBox k m) (t : ℕ) := differences (levelHalf p t)

lemma round_flow (t : ℕ) (ht : t ≤ 1) :
    Flow (halfGrid p t) (fun a => if a=Fin.last k then t else 1) := by
  constructor
  · intro i
    simp [halfGrid, differences, V, levelHalf, total_base]
  · intro a
    simp [halfGrid, differences, H, levelHalf, raw_zero]
  · intro a
    have h := total_gap p a (Fin.last m)
    have he : total p (H a (Fin.last m)) = 1+dim a := by
      exact congrArg₂ (· + ·) ((valid_top p).exits a) ((valid_low p).exits a)
    rw [he] at h
    simp only [halfGrid,differences,H,levelHalf,h,dim]
    by_cases e : a=Fin.last k
    · subst a
      simp [total_base]
      omega
    · rw [if_neg e,if_neg e]
      omega
  · intro a i
    have c := capacity p a i
    have l := total_gap p a i.castSucc
    have r := total_gap p a i.succ
    have u := raw_rise (total p) a.castSucc i
    have d := raw_rise (total p) a.succ i
    simp only [Law, halfGrid,north,south,west,east,H,V,differences,levelHalf]
    omega

lemma recombine : halfGrid p 1 + halfGrid p 0 = total p := by
  funext e
  rcases e with ⟨a,i⟩|⟨a,i⟩
  · have q := raw_rise (total p) a i
    simp only [Pi.add_apply,halfGrid,differences,levelHalf]
    unfold V at q
    omega
  · have q := total_gap p a i
    simp only [Pi.add_apply,halfGrid,differences,levelHalf]
    unfold H at q
    omega

lemma recover_half (t : ℕ) (ht : t ≤ 1) (a : Fin (k+1+1)) (i : Fin (m+1)) :
    raw (halfGrid p t) a i = levelHalf p t a i := by
  induction i using Fin.induction with
  | zero => rw [raw_zero]; simp only [levelHalf,raw_zero]; omega
  | succ i ih =>
    rw [raw_rise,ih]
    have h := raw_rise (total p) a i
    simp only [halfGrid,V,differences,levelHalf]
    omega

abbrev WeakTop (q : PairBox k m) := Weak (q.1.val 0) (q.2.val 0)

/-- Split the combined height surface by rounding up for one layer
and down for the other. At the free side, this alternates singleton colors. -/
lemma canonical : ∃ q : PairBox k m, total q = total p ∧ WeakTop q := by
  have top : Flow (halfGrid p 1) bright := by
    simpa using! round_flow p 1 le_rfl
  have low : Flow (halfGrid p 0) dim := round_flow p 0 (by decide)
  obtain ⟨q,t,l⟩ := realize_pair _ _ top low
  refine ⟨q,?_,?_,?_⟩
  · unfold total
    rw [t,l]
    exact recombine p
  · rw [(masses q).1,(masses q).2]
  · intro i
    rw [← upper_prefix,← lower_prefix,t,l,recover_half p 1 le_rfl,recover_half p 0 (by decide)]
    unfold levelHalf
    omega

def border (i : Fin m) : Cable (k+1) m := V 0 i

lemma weak_agree {p q : PairBox k m} (t : total p = total q) (w : WeakTop q) :
    WeakTop p ↔ ∀ i : Fin m, topFlow p (border i) = topFlow q (border i) := by
  have sum (i : Fin (m+1)) :
      pre (p.1.val 0) i + pre (p.2.val 0) i = pre (q.1.val 0) i + pre (q.2.val 0) i := by
    have e := congrArg (fun f => raw f 0 i) t
    simpa only [total,raw_sum,upper_prefix,lower_prefix] using e
  constructor
  · intro b i
    have eq (j) : pre (p.1.val 0) j = pre (q.1.val 0) j := by
      have l := b.2 j
      have r := w.2 j
      have s := sum j
      omega
    have a := rise (p.1.val 0) i
    rw [eq,eq,rise] at a
    simp only [topFlow,border,lay_V]
    omega
  · intro a
    refine ⟨by rw [(masses p).1,(masses p).2],?_⟩
    intro i
    have e : p.1.val 0 = q.1.val 0 := by
      funext j
      apply Fin.ext
      simpa only [topFlow,border,lay_V] using a j
    have z := sum i
    have k := w.2 i
    rw [e] at z ⊢
    omega

end
end Box206


namespace Box206
open Finset OMA.S_mo_206630
open scoped Classical
noncomputable section

variable {m k n : ℕ} {p : PairBox k m}

def singles (p : PairBox k m) := univ.filter fun e => total p e = 1

def anchor : Cable (k+1) m := H (Fin.last k) (Fin.last m)

def ends (p : PairBox k m) : Finset (Cable (k+1) m) :=
  insert anchor (singles p ∩ univ.image border)

lemma one {e} : e ∈ singles p ↔ total p e = 1 := by simp [singles]

lemma exits_total (p : PairBox k m) (a : Fin (k+1)) :
    total p (H a (Fin.last m)) = 1+dim a :=
  congrArg₂ (· + ·) ((valid_top p).exits a) ((valid_low p).exits a)

lemma anchor_single (p : PairBox k m) : anchor ∈ singles p := by
  simp [one,anchor,exits_total,dim]

lemma end_single (p : PairBox k m) : ends p ⊆ singles p := by
  rw [ends]
  exact insert_subset (anchor_single _) inter_subset_left

lemma anchor_mem (p : PairBox k m) : anchor ∈ ends p := mem_insert_self _ _

lemma border_inj : Function.Injective (border (k:=k) (m:=m)) := by
  intro i j e
  simpa [border,V] using e

lemma external_top (A : Finset (Cable (k+1) m)) (s : A ⊆ singles p) :
    A ∩ ends p = (A ∩ {anchor}) ∪ (A ∩ univ.image border) := by
  ext e
  simp only [ends,mem_inter,mem_union,mem_insert,mem_singleton]
  grind

variable {E : Type} [DecidableEq E]

def mark (A : Finset E) (x : E) : ℕ := if x ∈ A then 1 else 0

lemma mark_card (A : Finset E) [Fintype E] : ∑ i, mark A i = A.card := by
  simp [mark]

lemma mark_inter (A B : Finset E) : (A ∩ B).card = ∑ i ∈ B, mark A i := by
  rw [inter_comm]
  simp [mark]

lemma top_boundary (A : Finset (Cable (k+1) m)) (s : A ⊆ singles p) :
    (A ∩ ends p).card = mark A anchor + ∑ i, mark A (border i) := by
  rw [external_top A s, card_union_of_disjoint,mark_inter,mark_inter,sum_singleton,
    sum_image (border_inj.injOn)]
  simp [disjoint_left,anchor,border,V,H]

lemma border_value (p : PairBox k m) (i : Fin m) :
    total p (border i) = (p.1.val 0 i).val + (p.2.val 0 i).val := by
  change total p (V (0 : Fin (k+1)).castSucc i) = _
  rw [total,Pi.add_apply,topFlow,lowFlow,lay_V,lay_V,pad,Fin.lastCases_castSucc]
  rfl

lemma boundary_count (p : PairBox k m) :
    (ends p).card = 2 * Fintype.card (Only (p.1.val 0) (p.2.val 0)) + 2 := by
  let x := p.1.val 0
  let y := p.2.val 0
  have e : (ends p).card = mark (singles p) anchor + ∑ i, mark (singles p) (border i) := by
    have h := top_boundary (singles p) (p:=p) (Subset.refl _)
    rwa [inter_eq_right.mpr (end_single p)] at h
  have b : ∑ i, mark (singles p) (border i) =
      Fintype.card (Only x y) + Fintype.card (Only y x) := by
    rw [count_only,count_only,← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    simp only [mark,one,border_value,x,y]
    split_ifs <;> omega
  rw [e,b,mark, if_pos (anchor_single p)]
  have t := balance x y
  have i : mass x = k+1 := (masses p).1
  have j : mass y = k := (masses p).2
  change 1+_ = 2*Fintype.card (Only x y)+2
  omega

lemma border_sum (A : Finset (Cable (k+1) m)) (s : A ⊆ singles p) :
    (∑ i, (mark A (V (0 : Fin (k+1+1)) i) + mark A (V (Fin.last (k+1)) i))) +
    (∑ a : Fin (k+1), (mark A (H a 0) + mark A (H a (Fin.last m)))) =
      (A ∩ ends p).card := by
  have z (i) : mark A (V (Fin.last (k+1)) i) = 0 := by
    apply if_neg
    intro h
    have u := one.mp (s h)
    simp [total,(valid_top p).base,(valid_low p).base] at u
  have l (a) : mark A (H a 0) = 0 := by
    apply if_neg
    intro h
    have u := one.mp (s h)
    simp [total,(valid_top p).leftSide,(valid_low p).leftSide] at u
  have r (a : Fin k) : mark A (H a.castSucc (Fin.last m)) = 0 := by
    apply if_neg
    intro h
    have u := one.mp (s h)
    simp [exits_total,dim,Fin.castSucc_ne_last] at u
  simp only [z,l,add_zero,zero_add,top_boundary A s]
  rw [Fin.sum_univ_castSucc (fun a : Fin (k+1) => mark A (H a (Fin.last m)))]
  simp only [r,sum_const_zero,zero_add,anchor,border]
  exact add_comm _ _

end
end Box206


namespace Box206
open Finset OMA.S_mo_206630
open scoped Classical
noncomputable section

variable {m n k : ℕ} {p : PairBox k m}

lemma double_sum (f : Fin (n+1) → ℕ) :
    f 0 + f (Fin.last n) + ∑ i : Fin n, (f i.castSucc + f i.succ) =
      2 * ∑ i, f i := by
  rw [sum_add_distrib,two_mul]
  have l := Fin.sum_univ_succ f
  have r := Fin.sum_univ_castSucc f
  omega

lemma vertical (w : Cable n m → ℕ) :
    (∑ i, (w (V (0 : Fin (n+1)) i) + w (V (Fin.last n) i))) +
      (∑ a : Fin n, ∑ i, (w (north a i) + w (south a i))) =
      2 * ∑ a, ∑ i, w (V a i) := by
  rw [sum_comm (f:=fun a i => w (north a i) + w (south a i)),
    ← sum_add_distrib,sum_comm (f:=fun a i => w (V a i)),mul_sum]
  exact sum_congr rfl (fun i _ => double_sum (fun a => w (V a i)))

lemma horizontal (w : Cable n m → ℕ) :
    (∑ a, (w (H a 0) + w (H a (Fin.last m)))) +
      (∑ a, ∑ i, (w (west a i) + w (east a i))) =
      2 * ∑ a, ∑ i, w (H a i) := by
  rw [← sum_add_distrib,mul_sum]
  exact sum_congr rfl (fun a _ => double_sum (fun i => w (H a i)))

lemma total_ends (A : Finset (Cable (k+1) m)) (s : A ⊆ singles p) :
    2 * A.card = (A ∩ ends p).card +
      ∑ a : Fin (k+1), ∑ i : Fin m, (mark A (north a i) + mark A (west a i) +
        (mark A (south a i) + mark A (east a i))) := by
  have allports :
      ∑ a : Fin (k+1), ∑ i : Fin m, (mark A (north a i) + mark A (west a i) +
        (mark A (south a i) + mark A (east a i))) =
      (∑ a, ∑ i, (mark A (north a i) + mark A (south a i))) +
      (∑ a, ∑ i, (mark A (west a i) + mark A (east a i))) := by
    simp only [sum_add_distrib]
    omega
  rw [allports, ← border_sum A s, ← mark_card A,Fintype.sum_sum_type]
  simp only [Fintype.sum_prod_type]
  have u := vertical (mark A)
  have v := horizontal (mark A)
  unfold V H at *
  omega

end
end Box206

/-! ## Local switch rule and the graph of single edges -/


namespace Box206
open Finset OMA.S_mo_206630
open scoped Classical
noncomputable section

def linkFlag (a b : ℕ) (r s : Bool) := a=1 → b=1 → r=s

def matched (a b c d : ℕ) (r s t u : Bool) :=
  linkFlag a b r s ∧ linkFlag c d t u ∧
  (a+b=1 → linkFlag a c r t ∧ linkFlag a d r u ∧ linkFlag b c s t ∧ linkFlag b d s u)

variable {E : Type} [DecidableEq E] (p : E → ℕ) (x y u v : E)

def terminals (p : E → ℕ) (x y : E) : Finset E := ({x,y} : Finset E).filter (fun e => p e = 1)

def ports (p : E → ℕ) (x y u v : E) (b : Bool) : Finset E :=
  let C := terminals p x y
  let D := terminals p u v
  if p x + p y = 1 then (if b then ∅ else C ∪ D) else (if b then D else C)

def constant (f : E → Bool) (A : Finset E) := ∀ x ∈ A, ∀ y ∈ A, f x = f y

lemma const_two (f : E → Bool) :
    constant f (terminals p x y) ↔ linkFlag (p x) (p y) (f x) (f y) := by
  simp only [constant,terminals,linkFlag,mem_filter,mem_insert,mem_singleton]
  grind

lemma constant_union (f : E → Bool) (A B : Finset E) :
    constant f (A ∪ B) ↔ constant f A ∧ constant f B ∧
      (∀ x ∈ A, ∀ y ∈ B, f x = f y) := by
  unfold constant
  constructor
  · intro h
    exact ⟨fun _ hx _ hy => h _ (mem_union_left _ hx) _ (mem_union_left _ hy),
      fun _ hx _ hy => h _ (mem_union_right _ hx) _ (mem_union_right _ hy),
      fun _ hx _ hy => h _ (mem_union_left _ hx) _ (mem_union_right _ hy)⟩
  · rintro ⟨a,b,c⟩ x hx y hy
    rcases mem_union.mp hx with l|l <;> rcases mem_union.mp hy with r|r
    · exact a _ l _ r
    · exact c _ l _ r
    · exact (c _ r _ l).symm
    · exact b _ l _ r

lemma ports_rule (f : E → Bool) :
    (∀ b, constant f (ports p x y u v b)) ↔
      matched (p x) (p y) (p u) (p v) (f x) (f y) (f u) (f v) := by
  by_cases h : p x + p y = 1
  · have emp : constant f ∅ := by simp [constant]
    simp [ports,h,Bool.forall_bool,matched,constant_union,const_two,emp]
    unfold terminals linkFlag
    simp only [mem_filter,mem_insert,mem_singleton]
    grind
  · simp [ports,h, Bool.forall_bool,const_two,matched,and_comm]

lemma ports_active (b : Bool) (e : E) (t : e ∈ ports p x y u v b) : p e = 1 := by
  by_cases h : p x+p y=1 <;> cases b <;> simp [ports,h,terminals] at t <;> grind

variable {p x y u v}

lemma separate (a : x ≠ u) (b : x ≠ v) (c : y ≠ u) (d : y ≠ v) :
    Disjoint (terminals p x y) (terminals p u v) := by
  simp only [disjoint_left,terminals,mem_filter,mem_insert,mem_singleton]
  grind

def lit (n : ℕ) : ℕ := if n=1 then 1 else 0

lemma lit_pair (p : E → ℕ) (h : x ≠ y) :
    (terminals p x y).card = lit (p x) + lit (p y) := by
  have t := sum_boole (R:=ℕ) (fun e => p e=1) ({x,y} : Finset E)
  rw [sum_insert (show x ∉ ({y} : Finset E) by simpa), sum_singleton, Nat.cast_id] at t
  exact t.symm

lemma count_options {a b : ℕ} (e : a+b ≤ 2) :
    if a+b=1 then lit a + lit b = 1 else lit a + lit b = 0 ∨ lit a + lit b = 2 := by
  unfold lit
  split_ifs <;> omega

lemma ports_size (x₁ : x ≠ y) (x₂ : x ≠ u) (x₃ : x ≠ v)
    (y₂ : y ≠ u) (y₃ : y ≠ v) (z : u ≠ v)
    (h : p x + p y = p u + p v) (d : p x + p y ≤ 2) (b : Bool) :
    (ports p x y u v b).card = 0 ∨ (ports p x y u v b).card = 2 := by
  have i := count_options d
  have o := count_options (h ▸ d : p u + p v ≤ 2)
  rw [← h] at o
  by_cases t : p x + p y = 1
  · rw [if_pos t] at i o
    cases b <;> simp [ports,t,card_union_of_disjoint (separate x₂ x₃ y₂ y₃),
      lit_pair _ x₁,lit_pair _ z,i,o]
  · rw [if_neg t] at i o
    cases b
    · simpa [ports,t,lit_pair _ x₁] using i
    · simpa [ports,t,lit_pair _ z] using o

end
end Box206


namespace Box206
open Finset OMA.S_mo_206630
open scoped Classical
noncomputable section

def sw (b : Bool) (x y : ℕ) := if b then y else x

/- At multiplicity one tie the singleton incoming wire to the
singleton outgoing wire. At multiplicity two the two sides are independent. -/
set_option maxHeartbeats 1600000 in
lemma switch_law {a b c d e f g h : ℕ} (u : Law a b c d) (v : Law e f g h)
    (r s t z : Bool) :
    (Law (sw r a e) (sw s b f) (sw t c g) (sw z d h) ∧
      Law (sw r e a) (sw s f b) (sw t g c) (sw z h d)) ↔
    matched (a+e) (b+f) (c+g) (d+h) r s t z := by
  unfold Law at *
  cases r <;> cases s <;> cases t <;> cases z <;>
    simp [sw,matched,linkFlag] <;> omega

end
end Box206


namespace Box206
open Finset OMA.S_mo_206630
open scoped Classical
noncomputable section

variable {m k : ℕ} {E : Type} [DecidableEq E]

lemma two_marks {f : E → ℕ} {A : Finset E} (h : ∀ e ∈ A, f e=1)
    {x y : E} (ne : x≠y) :
    (A ∩ terminals f x y).card = mark A x + mark A y := by
  have e : A ∩ terminals f x y = A ∩ {x,y} := by
    ext i
    simp only [terminals,mem_inter,mem_filter]
    exact ⟨fun t => ⟨t.1,t.2.1⟩,fun t => ⟨t.1,t.2,h i t.1⟩⟩
  rw [e,mark_inter]
  simp [ne]

lemma lane_marks {f : E → ℕ} {A : Finset E} (h : ∀ e ∈ A, f e=1)
    {x y u v : E} (x₁ : x ≠ y) (x₂ : x ≠ u) (x₃ : x ≠ v)
    (y₂ : y ≠ u) (y₃ : y ≠ v) (z : u ≠ v) :
    ∑ b : Bool, (A ∩ ports f x y u v b).card =
      mark A x + mark A y + (mark A u + mark A v) := by
  rw [Fintype.sum_bool]
  by_cases t : f x+f y=1
  · have d : Disjoint (A ∩ terminals f x y) (A ∩ terminals f u v) :=
      (separate x₂ x₃ y₂ y₃).mono inter_subset_right inter_subset_right
    simp only [ports,if_pos t,Bool.false_eq_true,↓reduceIte,inter_empty,card_empty,zero_add]
    rw [inter_union_distrib_left,card_union_of_disjoint d,two_marks h x₁,two_marks h z]
  · simp [ports,t,two_marks h x₁,two_marks h z,add_comm]

abbrev Slot (k m : ℕ) := Fin (k+1) × Fin m × Bool

def joint (p : PairBox k m) (s : Slot k m) :=
  ports (total p) (north s.1 s.2.1) (west s.1 s.2.1)
    (south s.1 s.2.1) (east s.1 s.2.1) s.2.2

lemma total_rule (p : PairBox k m) (a : Fin (k+1)) (i : Fin m) :
    total p (north a i) + total p (west a i) =
      total p (south a i) + total p (east a i) ∧
    total p (north a i) + total p (west a i) ≤ 2 := by
  obtain ⟨e,h⟩ := (valid_top p).rule a i
  obtain ⟨t,g⟩ := (valid_low p).rule a i
  simp only [total,Pi.add_apply]
  omega

lemma slots_card (p : PairBox k m) (s : Slot k m) :
    (joint p s).card = 0 ∨ (joint p s).card = 2 := by
  obtain ⟨a,i,b⟩ := s
  apply ports_size _ _ _ _ _ _ (total_rule p a i).1 (total_rule p a i).2 b
  all_goals simp [north,south,west,east,V,H,Fin.ext_iff]

set_option maxHeartbeats 800000 in
lemma slots_sum (p : PairBox k m) (A : Finset (Cable (k+1) m)) (h : A ⊆ singles p) :
    2*A.card = (A ∩ ends p).card + ∑ s, (A ∩ joint p s).card := by
  rw [total_ends A h]
  congr 1
  simp only [Fintype.sum_prod_type]
  apply sum_congr rfl
  intro a _
  apply sum_congr rfl
  intro i _
  symm
  refine lane_marks (f:=total p) (x:=north a i) (y:=west a i) (u:=south a i)
    (v:=east a i) (fun _ t => one.mp (h t)) ?_ ?_ ?_ ?_ ?_ ?_
  all_goals simp [north,south,west,east,V,H,Fin.ext_iff]

def network (p : PairBox k m) : Wiring (Cable (k+1) m) (Slot k m) where
  singles := singles p
  ends := ends p
  links := joint p
  external := end_single p
  inside := fun _ _ t => one.mpr (ports_active _ _ _ _ _ _ _ t)
  pairs := slots_card p
  incidence := slots_sum p

lemma network_card (p : PairBox k m) :
    Fintype.card ↥((network p).free anchor) =
      Fintype.card (Only (p.1.val 0) (p.2.val 0)) := by
  rw [Wiring.free_card (w:=network p) (anchor_mem p)]
  have h := (network p).path_card
  change (ends p).card = _ at h
  rw [boundary_count] at h
  omega

end
end Box206

/-! ## All decompositions with given superposition -/


namespace Box206
open Finset OMA.S_mo_206630
open scoped Classical
noncomputable section

variable {m k : ℕ} {p q : PairBox k m}

abbrev Flags (k m : ℕ) := Cable (k+1) m → Bool

def firstColor (p : PairBox k m) (b : Flags k m) : State (k+1) m :=
  fun i => sw (b i) (topFlow p i) (lowFlow p i)

def secondColor (p : PairBox k m) (b : Flags k m) : State (k+1) m :=
  fun i => sw (b i) (lowFlow p i) (topFlow p i)

lemma color_law (p : PairBox k m) (b : Flags k m) (a : Fin (k+1)) (i : Fin m) :
    (Law (firstColor p b (north a i)) (firstColor p b (west a i))
       (firstColor p b (south a i)) (firstColor p b (east a i)) ∧
     Law (secondColor p b (north a i)) (secondColor p b (west a i))
       (secondColor p b (south a i)) (secondColor p b (east a i))) ↔
      (∀ t, constant b (joint p (a,i,t))) := by
  exact (switch_law ((valid_top p).rule a i) ((valid_low p).rule a i)
    (b (north a i)) (b (west a i)) (b (south a i)) (b (east a i))).trans
    (ports_rule (total p) (north a i) (west a i) (south a i) (east a i) b).symm

lemma lawful (p : PairBox k m) (b : (network p).State anchor) :
    Flow (firstColor p b.val) bright ∧ Flow (secondColor p b.val) dim := by
  have both a i := (color_law p b.val a i).mpr (fun t => b.property.2.2 (a,i,t))
  have eq : b.val (H (Fin.last k) (Fin.last m)) = false := b.property.2.1
  refine ⟨⟨?_,?_,?_,fun a i => (both a i).1⟩,⟨?_,?_,?_,fun a i => (both a i).2⟩⟩
  · simp [firstColor,sw,(valid_top p).base,(valid_low p).base]
  · simp [firstColor,sw,(valid_top p).leftSide,(valid_low p).leftSide]
  · intro a
    by_cases h : a=Fin.last k <;>
      simp [firstColor,sw,(valid_top p).exits,(valid_low p).exits,bright,dim,h,eq]
  · simp [secondColor,sw,(valid_top p).base,(valid_low p).base]
  · simp [secondColor,sw,(valid_top p).leftSide,(valid_low p).leftSide]
  · intro a
    by_cases h : a=Fin.last k <;>
      simp [secondColor,sw,(valid_top p).exits,(valid_low p).exits,bright,dim,h,eq]

def compareColor (p q : PairBox k m) : Flags k m :=
  fun e => decide (topFlow p e ≠ topFlow q e)

lemma switch_back (t : total q = total p) :
    firstColor p (compareColor p q) = topFlow q ∧
    secondColor p (compareColor p q) = lowFlow q := by
  have bit (e) : topFlow p e + lowFlow p e = topFlow q e + lowFlow q e :=
    congrFun t.symm e
  have point (e) :
      firstColor p (compareColor p q) e = topFlow q e ∧
      secondColor p (compareColor p q) e = lowFlow q e := by
    have i := bit e
    have a := bounded (valid_top p) e
    have b := bounded (valid_low p) e
    have c := bounded (valid_top q) e
    have d := bounded (valid_low q) e
    simp [firstColor,secondColor,compareColor,sw]
    split <;> omega
  exact ⟨funext fun e => (point e).1, funext fun e => (point e).2⟩

lemma coherent (t : total q = total p) : (network p).Coherent anchor (compareColor p q) := by
  constructor
  · intro e h
    have r : topFlow p e + lowFlow p e ≠ 1 := fun k => h (one.mpr k)
    have eq : topFlow p e + lowFlow p e = topFlow q e + lowFlow q e := congrFun t.symm e
    have a := bounded (valid_top p) e
    have b := bounded (valid_low p) e
    have c := bounded (valid_top q) e
    have d := bounded (valid_low q) e
    simp only [compareColor,decide_eq_false_iff_not,not_not]
    omega
  constructor
  · simp [compareColor,anchor,(valid_top p).exits,(valid_top q).exits]
  · rintro ⟨a,i,s⟩
    apply (color_law p (compareColor p q) a i).mp _ s
    rw [(switch_back t).1,(switch_back t).2]
    exact ⟨(valid_top q).rule a i,(valid_low q).rule a i⟩

lemma get_compare (b : (network p).State anchor) (h : topFlow q = firstColor p b.val) :
    compareColor p q = b.val := by
  funext e
  simp only [compareColor,h,firstColor,sw]
  cases w : b.val e with
  | false => simp
  | true =>
    have t : topFlow p e + lowFlow p e = 1 := by
      apply one.mp
      by_contra k
      have m := b.property.1 e k
      simp [w] at m
    simp
    omega

abbrev Fiber (p : PairBox k m) := {q : PairBox k m // total q = total p}

def paint (p : PairBox k m) (q : Fiber p) : (network p).State anchor :=
  ⟨compareColor p q.val,coherent q.property⟩

lemma paint_bijective (p : PairBox k m) : Function.Bijective (paint p) := by
  constructor
  · rintro ⟨q,hq⟩ ⟨r,hr⟩ e
    have a : compareColor p q = compareColor p r := congrArg Subtype.val e
    apply Subtype.ext
    apply pair_ext
    · exact ((switch_back hq).1.symm.trans (congrArg _ a)).trans (switch_back hr).1
    · exact ((switch_back hq).2.symm.trans (congrArg _ a)).trans (switch_back hr).2
  · intro b
    obtain ⟨u,v⟩ := lawful p b
    obtain ⟨q,eq,lo⟩ := realize_pair _ _ u v
    have t : total q = total p := by
      funext e
      rw [total,eq,lo]
      simp only [Pi.add_apply,firstColor,secondColor,sw,total]
      split <;> omega
    exact ⟨⟨q,t⟩,Subtype.ext (get_compare b eq)⟩

lemma quiet_iff (hp : WeakTop p) (q : Fiber p) :
    WeakTop q.val ↔ (network p).Quiet anchor (paint p q) := by
  rw [weak_agree q.property hp]
  constructor
  · intro k e he
    rcases mem_insert.mp he with t|t
    · subst e
      exact (paint p q).property.2.1
    · obtain ⟨i,_,rfl⟩ := mem_image.mp (mem_inter.mp t).2
      simp [paint,compareColor,k]
  · intro h i
    by_cases t : border i ∈ singles p
    · have w := h _ (mem_insert_of_mem (mem_inter.mpr ⟨t,mem_image_of_mem _ (mem_univ i)⟩))
      exact (not_not.mp (of_decide_eq_false w)).symm
    · have w := (paint p q).property.1 _ t
      exact (not_not.mp (of_decide_eq_false w)).symm

end
end Box206


namespace Box206
open Finset OMA.S_mo_206630
open scoped Classical
noncomputable section

variable {m k : ℕ} {p q : PairBox k m}

abbrev WeakFiber (p : PairBox k m) := {q : Fiber p // WeakTop q.val}
abbrev Deal (p : PairBox k m) := {d : Decorated k m // total d.1.val = total p}

lemma same_boundary (p : PairBox k m) (q : Fiber p) : ends p = ends q.val := by
  simp only [ends,singles,q.property]

/-- A free path can be named by any fixed ordering of its wires.
Only these bit indices need relabeling, not the sets of partitions. -/
def labelBits (p : PairBox k m) (q : Fiber p) :
    (network p).Bits anchor ≃ Marks (q.val.1.val 0) (q.val.2.val 0) :=
  Equiv.arrowCongr (Fintype.equivOfCardEq (by
    change _ = Fintype.card (Only _ _)
    have j := same_boundary p q
    have e := congrArg Finset.card j
    rw [boundary_count,boundary_count] at e
    rw [network_card]
    omega)) (Equiv.refl Bool)

def cards (p : PairBox k m) : WeakFiber p × (network p).Bits anchor ≃ Deal p where
  toFun x :=
    ⟨⟨⟨x.1.val.val,x.1.property⟩,labelBits p x.1.val x.2⟩,x.1.val.property⟩
  invFun y :=
    (⟨⟨y.val.1.val,y.property⟩,y.val.1.property⟩,
      (labelBits p ⟨y.val.1.val,y.property⟩).symm y.val.2)
  left_inv x := Prod.ext rfl ((labelBits p x.1.val).symm_apply_apply x.2)
  right_inv y := by
    rcases y with ⟨⟨⟨q,h⟩,b⟩,r⟩
    apply Subtype.ext
    exact congrArg (fun t => (⟨⟨q,h⟩,t⟩ : Decorated k m))
      ((labelBits p ⟨q,r⟩).apply_symm_apply b)

def localMap (p : PairBox k m) (hp : WeakTop p) : Fiber p ≃ Deal p :=
  let e := Equiv.ofBijective (paint p) (paint_bijective p)
  let t : WeakFiber p ≃ {a : (network p).State anchor // (network p).Quiet anchor a} :=
    Equiv.subtypeEquiv e (quiet_iff hp)
  ((e.trans ((network p).unpack anchor)).trans
    (Equiv.prodCongr t.symm (Equiv.refl _))).trans (cards p)

def content (d : Decorated k m) := total d.1.val

lemma by_total (t : State (k+1) m) :
    Nonempty ({p : PairBox k m // total p = t} ≃ {d : Decorated k m // content d = t}) := by
  by_cases e : ∃ p, total p = t
  · obtain ⟨p,rfl⟩ := e
    obtain ⟨q,h,w⟩ := canonical p
    rw [← h]
    exact ⟨localMap q w⟩
  · let a : IsEmpty {p : PairBox k m // total p = t} := ⟨fun p => e ⟨p.val,p.property⟩⟩
    let b : IsEmpty {d : Decorated k m // content d = t} := ⟨fun d => e ⟨d.val.1.val,d.property⟩⟩
    exact ⟨Equiv.equivOfIsEmpty _ _⟩

lemma recolorings (k m : ℕ) : ∃ e : PairBox k m ≃ Decorated k m,
    ∀ p, Overlay p (e p).1.val := by
  let f (t : State (k+1) m) := (by_total t).some
  let e := (((Equiv.sigmaFiberEquiv (total (k:=k) (m:=m))).symm.trans
    (Equiv.sigmaCongrRight f)).trans (Equiv.sigmaFiberEquiv content))
  refine ⟨e,?_⟩
  intro p
  exact superposition ((f (total p) ⟨p,rfl⟩).property.symm)

end
end Box206

/-! ## Exact fibers of the sampler -/


namespace Box206
open Finset OMA.S_mo_206630
open scoped Classical
noncomputable section

variable {m k : ℕ}

def fiber (e : Seed k m ≃ PairBox k m) (a : SymmBox (k+1) m) :
    {s : Seed k m // (e s).1 = a} ≃ SymmBox k m where
  toFun s := (e s.val).2
  invFun b := ⟨e.symm (a,b), by simp⟩
  left_inv s := by
    apply Subtype.ext
    exact (e.symm_apply_eq.mpr (Prod.ext s.property.symm rfl))
  right_inv b := by simp

lemma area (e : Seed k m ≃ PairBox k m) :
    Fintype.card (SymmBox (k+1) m) * Fintype.card (SymmBox k m) =
      Fintype.card (Ordinary k m) * 2^k := by
  simpa only [PairBox,Seed,Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,
    Fintype.card_bool] using Fintype.card_congr e.symm

end
end Box206


/-! ## Increasing coordinates for the particles -/


namespace Box206
open Finset OMA.S_mo_206630
open scoped Classical
noncomputable section

variable {m n : ℕ} {X : Fin n → ℕ}

def Increasing (m : ℕ) (X : Fin n → ℕ) := StrictMono X ∧ ∀ i, X i < m

def packed (m : ℕ) (X : Fin n → ℕ) : Row m :=
  fun i => if ∃ j, X j = i.val then 1 else 0

lemma positions (h : Increasing m X) (t : Fin (m+1)) :
    pre (packed m X) t = (univ.filter fun j => X j < t.val).card := by
  let A := univ.filter fun i : Fin m => i.val < t.val ∧ ∃ j, X j = i.val
  have s : pre (packed m X) t = A.card := by
    unfold pre A
    have u := sum_boole (R:=ℕ) (fun i : Fin m => i.val < t.val ∧ ∃ j, X j = i.val) univ
    rw [Nat.cast_id] at u
    rw [← u]
    apply sum_congr rfl
    intro i _
    unfold packed
    split_ifs <;> first | rfl | grind
  rw [s]
  symm
  refine card_bij (fun j _ => (⟨X j,h.2 j⟩ : Fin m)) ?_ ?_ ?_
  · intro j hj
    exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hj).2,j,rfl⟩
  · intro i _ j _ e
    exact h.1.injective (congrArg Fin.val e)
  · intro i hi
    obtain ⟨_,lt,j,e⟩ := mem_filter.mp hi
    exact ⟨j,mem_filter.mpr ⟨mem_univ _,e.trans_lt lt⟩,Fin.ext e⟩

lemma packed_mass (h : Increasing m X) : mass (packed m X) = n := by
  simp [mass, positions h, h.2]

lemma rank (h : Increasing m X) (t : Fin (m+1)) (i : Fin n) :
    pre (packed m X) t ≤ i.val ↔ t.val ≤ X i := by
  rw [positions h]
  constructor
  · intro l
    by_contra! a
    have g : Iic i ⊆ univ.filter (fun j => X j < t.val) := by
      intro j hj
      exact mem_filter.mpr ⟨mem_univ _,(h.1.monotone (mem_Iic.mp hj)).trans_lt a⟩
    have e := (card_le_card g).trans l
    simp at e
  · intro l
    have v : univ.filter (fun j => X j < t.val) ⊆ Iio i := by
      intro j hj
      exact mem_Iio.mpr (h.1.lt_iff_lt.mp ((mem_filter.mp hj).2.trans_le l))
    simpa using card_le_card v

lemma rank_gt (h : Increasing m X) (t : Fin (m+1)) (i : Fin n) :
    i.val < pre (packed m X) t ↔ X i < t.val := lt_iff_lt_of_le_iff_le (rank h t i)

lemma packed_inj {Y : Fin n → ℕ} (h : Increasing m X) (g : Increasing m Y)
    (e : packed m X = packed m Y) : X=Y := by
  funext i
  have k (t : Fin (m+1)) : t.val ≤ X i ↔ t.val ≤ Y i :=
    (rank h t i).symm.trans (by rw [e]; exact rank g t i)
  exact le_antisymm ((k ⟨X i,Nat.lt_succ_of_lt (h.2 i)⟩).mp le_rfl)
    ((k ⟨Y i,Nat.lt_succ_of_lt (g.2 i)⟩).mpr le_rfl)

lemma recover_row {x : Row m} (h : mass x = n) :
    ∃ X : Fin n → ℕ, Increasing m X ∧ packed m X = x := by
  let s := univ.filter fun i : Fin m => (x i).val=1
  have hs : s.card = n := by
    rw [← h, count]
    have t := sum_boole (R:=ℕ) (fun i : Fin m => (x i).val=1) univ
    rw [Nat.cast_id] at t
    unfold s
    rw [← t]
    apply sum_congr rfl
    intro i _
    split <;> omega
  let e := s.orderIsoOfFin hs
  let X : Fin n → ℕ := fun i => (e i).val.val
  refine ⟨X,⟨fun _ _ lt => e.strictMono lt,fun i => (e i).val.isLt⟩,?_⟩
  funext i
  have iff : (∃ j, X j=i.val) ↔ (x i).val=1 := by
    constructor
    · rintro ⟨j,k⟩
      have t : (e j).val = i := Fin.ext k
      rw [← t]
      exact (mem_filter.mp (e j).property).2
    · intro t
      let u : ↥s := ⟨i,mem_filter.mpr ⟨mem_univ _,t⟩⟩
      exact ⟨e.symm u,by simp [X,u]⟩
  apply Fin.ext
  simp only [packed,iff]
  split <;> simp <;> omega

def pos (p : Tile n m) : Fin n → ℕ :=
  (recover_row (x:=first p) (n:=n) (by simpa [first] using triangle_mass p 0)).choose

lemma pos_prop (p : Tile n m) : Increasing m (pos p) ∧ packed m (pos p) = first p :=
  (recover_row (x:=first p) (n:=n) (by simpa [first] using triangle_mass p 0)).choose_spec

def Interlace (X : Fin (n+1) → ℕ) (Y : Fin n → ℕ) :=
  ∀ j, X j.castSucc ≤ Y j ∧ Y j < X j.succ

lemma pre_bound (x : Row m) (i : Fin (m+1)) : pre x i ≤ mass x := by
  rw [count]
  exact sum_le_sum fun _ _ => by split <;> omega

lemma strict_iff {X : Fin (n+1) → ℕ} {Y : Fin n → ℕ}
    (h : Increasing m X) (g : Increasing m Y) :
    Strict (packed m X) (packed m Y) ↔ Interlace X Y := by
  constructor
  · intro a j
    let i : Fin m := ⟨Y j,g.2 j⟩
    have w : j.val < pre (packed m Y) i.succ := (rank_gt g _ j).mpr (by simp [i])
    have d := (rank_gt h i.succ j.castSucc).mp (w.trans_le (a.2.1 _))
    have z : pre (packed m Y) i.castSucc ≤ j.val := (rank g _ j).mpr le_rfl
    have c := (rank h i.succ j.succ).mp ((a.2.2 i).trans (Nat.add_le_add_right z 1))
    exact ⟨Nat.le_of_lt_succ d,c⟩
  · intro w
    refine ⟨by rw [packed_mass h,packed_mass g],?_,?_⟩
    · intro i
      by_contra! a
      have t := pre_bound (packed m Y) i
      rw [packed_mass g] at t
      let j : Fin n := ⟨_,a.trans_le t⟩
      have v := (rank_gt g i j).mp a
      have b := (rank h i j.castSucc).mp le_rfl
      exact (not_le_of_gt v) (b.trans (w j).1)
    · intro i
      by_contra! a
      have t := pre_bound (packed m X) i.succ
      rw [packed_mass h] at t
      let j : Fin n := ⟨pre (packed m Y) i.castSucc,by omega⟩
      have v := (rank_gt h i.succ j.succ).mp a
      have b := (rank g i.castSucc j).mp le_rfl
      have l := (w j).2
      simp only [Fin.val_succ, Fin.val_castSucc] at v b
      omega

end
end Box206

/-! ## Independent intervals above and below a fixed row -/


namespace Box206
open Finset OMA.S_mo_206630
open scoped Classical
noncomputable section

variable {m n : ℕ} {X : Fin (n+1) → ℕ} {Y : Fin n → ℕ}

def smaller (X : Fin (n+1) → ℕ) (i : Fin n) := Ico (X i.castSucc) (X i.succ)

def children (X : Fin (n+1) → ℕ) := Fintype.piFinset (smaller X)

lemma child : Y ∈ children X ↔ Interlace X Y := by
  simp [children,Fintype.mem_piFinset,Interlace,smaller]

lemma child_ok (h : Increasing m X) (v : Interlace X Y) : Increasing m Y := by
  refine ⟨?_,fun i => (v i).2.trans (h.2 _)⟩
  intro i j e
  have z : i.succ ≤ j.castSucc := e
  exact ((v i).2.trans_le (h.1.monotone z)).trans_le (v j).1

def upperEdge (m : ℕ) (Y : Fin n → ℕ) (i : Fin (n+1)) :=
  if h : i.val < n then Y ⟨i.val,h⟩ + 1 else m

def lowerEdge (Y : Fin n → ℕ) (i : Fin (n+1)) :=
  if h : 0 < i.val then Y ⟨i.val-1,by omega⟩ + 1 else 0

def larger (m : ℕ) (Y : Fin n → ℕ) (i : Fin (n+1)) :=
  Ico (lowerEdge Y i) (upperEdge m Y i)

def parents (m : ℕ) (Y : Fin n → ℕ) := Fintype.piFinset (larger m Y)

lemma upper_cast (m : ℕ) (Y : Fin n → ℕ) (i : Fin n) :
    upperEdge m Y i.castSucc = Y i+1 := by simp [upperEdge]

lemma lower_succ (Y : Fin n → ℕ) (i : Fin n) :
    lowerEdge Y i.succ = Y i+1 := by simp [lowerEdge]

lemma bounds_order (h : Increasing m Y) (i : Fin (n+1)) :
    lowerEdge Y i ≤ upperEdge m Y i := by
  cases i using Fin.cases with
  | zero => simp [lowerEdge]
  | succ i =>
    rw [lower_succ]
    unfold upperEdge
    split
    · exact Nat.add_le_add_right (h.1.monotone (by simp [Fin.le_def])) _
    · exact h.2 _

lemma upper_le (h : Increasing m Y) (i : Fin (n+1)) : upperEdge m Y i ≤ m := by
  unfold upperEdge
  split
  · exact h.2 _
  · exact le_rfl

lemma parent_iff (h : Increasing m Y) :
    X ∈ parents m Y ↔ Increasing m X ∧ Interlace X Y := by
  simp only [parents,larger,Fintype.mem_piFinset,mem_Ico]
  constructor
  · intro k
    have t : Interlace X Y := by
      intro i
      have a := (k i.castSucc).2
      have b := (k i.succ).1
      rw [upper_cast] at a
      rw [lower_succ] at b
      exact ⟨Nat.le_of_lt_succ a,b⟩
    refine ⟨⟨?_,fun i => (k i).2.trans_le (upper_le h _)⟩,t⟩
    exact Fin.strictMono_iff_lt_succ.mpr fun i => (t i).1.trans_lt (t i).2
  · rintro ⟨a,v⟩ i
    constructor
    · cases i using Fin.cases with
      | zero => simp [lowerEdge]
      | succ i => rw [lower_succ]; exact (v i).2
    · cases i using Fin.lastCases with
      | cast i => rw [upper_cast]; exact Nat.lt_succ_of_le (v i).1
      | last => simpa [upperEdge] using a.2 (Fin.last n)

abbrev Fixed (m : ℕ) {n : ℕ} (X : Fin n → ℕ) := {p : Tile n m // pos p=X}

lemma equal_pos {p q : Tile n m} (h : pos p = pos q) : first p = first q := by
  rw [← (pos_prop p).2,h,(pos_prop q).2]

lemma pack_pos {p : Tile n m} (a : Increasing m Y) (e : first p = packed m Y) : pos p=Y :=
  packed_inj (pos_prop p).1 a ((pos_prop p).2.trans e)

lemma aligned_pos (p : Tile (n+1) m) : Interlace (pos p) (pos (rest p)) := by
  apply (strict_iff (pos_prop p).1 (pos_prop (rest p)).1).mp
  rw [(pos_prop p).2,(pos_prop (rest p)).2]
  exact first_rest p

lemma grow_tile (p : Tile n m) (h : Increasing m X) (e : Interlace X (pos p)) :
    ∃! q, rest q = p ∧ pos q=X := by
  have k := (strict_iff h (pos_prop p).1).mpr e
  rw [(pos_prop p).2] at k
  have u := pack_pos (p:=push _ p k) h (first_push k)
  refine ⟨push _ p k,⟨rest_push k,u⟩,?_⟩
  rintro q ⟨a,b⟩
  exact tile_ext (equal_pos (b.trans u.symm)) (a.trans (rest_push _).symm)

lemma parent_equiv (p : Tile n m) :
    ∃ e : {q : Tile (n+1) m // rest q=p} ≃ ↥(parents m (pos p)),
      ∀ q, pos q.val = (e q).val := by
  let f (q : {q : Tile (n+1) m // rest q=p}) : ↥(parents m (pos p)) :=
    ⟨pos q.val,(parent_iff (pos_prop p).1).mpr
      ⟨(pos_prop _).1, by have e := aligned_pos q.val; rw [q.property] at e; exact e⟩⟩
  have b : Function.Bijective f := by
    constructor
    · intro q v e
      exact Subtype.ext (tile_ext (equal_pos (congrArg Subtype.val e))
        (q.property.trans v.property.symm))
    · rintro ⟨X,t⟩
      obtain ⟨h,j⟩ := (parent_iff (pos_prop p).1).mp t
      obtain ⟨q,⟨a,b⟩,_⟩ := grow_tile p h j
      exact ⟨⟨q,a⟩,Subtype.ext b⟩
  exact ⟨Equiv.ofBijective f b,fun _ => rfl⟩

lemma count_fixed (h : Increasing m X) :
    Fintype.card (Fixed m X) = ∑ Y : ↥(children X), Fintype.card (Fixed m Y.val) := by
  let r (p : Fixed m X) : ↥(children X) :=
    ⟨pos (rest p.val), child.mpr (by have e := aligned_pos p.val; rw [p.property] at e; exact e)⟩
  rw [← Fintype.card_congr (Equiv.sigmaFiberEquiv r),Fintype.card_sigma]
  apply sum_congr rfl
  intro Y _
  let f (p : {q // r q = Y}) : Fixed m Y.val :=
    ⟨rest p.val.val,congrArg Subtype.val p.property⟩
  have b : Function.Bijective f := by
    constructor
    · intro p q t
      exact Subtype.ext (Subtype.ext (tile_ext
        (equal_pos (p.val.property.trans q.val.property.symm)) (congrArg Subtype.val t)))
    · intro v
      have a : Interlace X (pos v.val) := by rw [v.property]; exact child.mp Y.property
      obtain ⟨q,⟨a,b⟩,_⟩ := grow_tile v.val h a
      refine ⟨⟨⟨q,b⟩,Subtype.ext ?_⟩,Subtype.ext a⟩
      exact (congrArg pos a).trans v.property
  exact Fintype.card_congr (Equiv.ofBijective f b)

end
end Box206

/-! ## Pascal summation downwards for the fixed-row count -/


namespace Box206
open Finset Matrix OMA.S_mo_206630
open scoped Classical
noncomputable section

variable {m n : ℕ}

def bin (i j : ℕ) : ℚ := Nat.choose i j

lemma differences_sum {a b : ℕ} (h : a ≤ b) (d j : ℕ) :
    ∑ i ∈ Ico a b, bin (i+d) j =
      bin (b+d) (j+1) - bin (a+d) (j+1) := by
  rw [← Finset.sum_Ico_sub (fun i => bin (i+d) (j+1)) h]
  apply sum_congr rfl
  intro i _
  rw [show i+1+d=i+d+1 by omega,bin,bin,bin,Nat.choose_succ_succ]
  push_cast
  ring

lemma det_sum (s : Fin n → Finset ℕ) (f : Fin n → ℕ → Fin n → ℚ) :
    ∑ y ∈ Fintype.piFinset s, (Matrix.of (fun i => f i (y i))).det =
      (Matrix.of (fun i j => ∑ t ∈ s i, f i t j)).det := by
  have eq : (fun i j => ∑ t ∈ s i, f i t j) = (fun i => ∑ t ∈ s i, f i t) := by
    funext i j
    rw [Finset.sum_apply]
  rw [eq]
  exact (detRowAlternating (R:=ℚ) (n:=Fin n)).toMultilinearMap.map_sum_finset f s |>.symm

def predMat (n r : ℕ) : Matrix (Fin n) (Fin n) ℚ :=
  Matrix.of fun i j => if 0 < i.val ∧ i.val < r ∧ j.val+1 = i.val then 1 else 0

def delta (r : ℕ) (M : Matrix (Fin n) (Fin n) ℚ) := (1 - predMat n r) * M

lemma delta_det (r : ℕ) (M : Matrix (Fin n) (Fin n) ℚ) :
    (delta r M).det = M.det := by
  have h : (1 - predMat n r).IsLowerTriangular := by
    intro i j hij
    change i < j at hij
    have t : j.val+1 ≠ i.val := by omega
    simp [predMat,hij.ne,t]
  rw [delta, Matrix.det_mul, Matrix.det_of_isLowerTriangular _ h]
  simp [predMat]

lemma delta_initial (r : ℕ) (M : Matrix (Fin n) (Fin n) ℚ) (i j : Fin n)
    (h : ¬ (0 < i.val ∧ i.val < r)) : delta r M i j = M i j := by
  have e (t : Fin n) : predMat n r i t = 0 := by
    simp only [predMat,of_apply]
    rw [if_neg (fun k => h ⟨k.1,k.2.1⟩)]
  rw [delta,sub_mul,one_mul,Matrix.sub_apply,Matrix.mul_apply]
  simp [e]

lemma delta_after (r : ℕ) (M : Matrix (Fin n) (Fin n) ℚ) (i j : Fin n)
    (a : 0 < i.val) (b : i.val < r) :
    delta r M i j = M i j - M ⟨i.val-1,by omega⟩ j := by
  let k : Fin n := ⟨i.val-1,by omega⟩
  have e (t : Fin n) : predMat n r i t = if t=k then 1 else 0 := by
    simp only [predMat,of_apply,a,b,true_and,Fin.ext_iff,k]
    split_ifs <;> first | rfl | omega
  rw [delta,sub_mul,one_mul,Matrix.sub_apply,Matrix.mul_apply]
  simp [e,ite_mul,k]

def tableau (X : Fin n → ℕ) : Matrix (Fin n) (Fin n) ℚ :=
  Matrix.of fun i j => bin (X i) j.val

lemma tableau_step {X : Fin (n+1) → ℕ} (h : Increasing m X) :
    ∑ Y ∈ children X, (tableau Y).det = (tableau X).det := by
  rw [children]
  have t := det_sum (smaller X) (fun _ a j => bin a j.val)
  change (∑ y ∈ Fintype.piFinset (smaller X), (tableau y).det) = _ at t
  rw [t, ← delta_det (n+1) (tableau X), Matrix.det_succ_column_zero,Fin.sum_univ_succ]
  have init : delta (n+1) (tableau X) 0 0 = 1 := by
    rw [delta_initial (h:=by simp)]
    simp [tableau,bin]
  have higher (i : Fin n) (j : Fin (n+1)) :
      delta (n+1) (tableau X) i.succ j = bin (X i.succ) j.val - bin (X i.castSucc) j.val := by
    rw [delta_after (a:=by simp) (b:=i.succ.isLt)]
    simp [tableau]
    rfl
  have zero (i : Fin n) : delta (n+1) (tableau X) i.succ 0 = 0 := by
    rw [higher]
    simp [bin]
  simp only [init,zero,Fin.val_zero,pow_zero,mul_one,one_mul,mul_zero,zero_mul,sum_const_zero,add_zero]
  congr 1
  ext i j
  simp only [Matrix.of_apply,Matrix.submatrix_apply,Fin.zero_succAbove,higher,Fin.val_succ,smaller]
  exact differences_sum (h.1 (show i.castSucc < i.succ from Fin.castSucc_lt_succ)).le 0 _

end
end Box206

/-! ## Reverse summation with the boundary rows already in place -/


namespace Box206
open Finset Matrix OMA.S_mo_206630
open scoped Classical
noncomputable section

variable {m n r : ℕ}

def borderEntry (n m i j : ℕ) := bin (m + (n-1-i)) (j + (n-i))

def mixed (n m : ℕ) (X : Fin r → ℕ) : Matrix (Fin n) (Fin n) ℚ :=
  Matrix.of fun i j => if h : i.val < r then
    bin (X ⟨i.val,h⟩ + (n-r)) (j.val + (n-r)) else borderEntry n m i.val j.val

def extChoices (n m : ℕ) (Y : Fin r → ℕ) (i : Fin n) :=
  if h : i.val < r+1 then larger m Y ⟨i.val,h⟩ else ({0} : Finset ℕ)

def lineEntry (m r : ℕ) (i : Fin n) (t : ℕ) (j : Fin n) :=
  if i.val < r+1 then bin (t + (n-(r+1))) (j.val+(n-(r+1))) else borderEntry n m i.val j.val

lemma extension_sum (Y : Fin r → ℕ) (h : r+1 ≤ n) :
    ∑ X ∈ parents m Y, (mixed n m X).det =
      (Matrix.of fun i j => ∑ a ∈ extChoices n m Y i, lineEntry m r i a j).det := by
  rw [← det_sum _ (lineEntry m r)]
  let f (X : Fin (r+1) → ℕ) (i : Fin n) := if a : i.val < r+1 then X ⟨i.val,a⟩ else 0
  let g (V : Fin n → ℕ) (i : Fin (r+1)) := V (Fin.castLE h i)
  apply sum_nbij' f g
  · intro X hx
    rw [Fintype.mem_piFinset]
    intro i
    by_cases a : i.val < r+1
    · simp only [f,extChoices,dif_pos a]
      exact Fintype.mem_piFinset.mp hx _
    · simp only [f,extChoices,dif_neg a,mem_singleton]
  · intro V hv
    rw [parents,Fintype.mem_piFinset]
    intro i
    simpa only [extChoices,g,Fin.val_castLE,dif_pos i.isLt] using (Fintype.mem_piFinset.mp hv (Fin.castLE h i))
  · intro X _
    funext i
    simp only [f,g,Fin.val_castLE,dif_pos i.isLt]
  · intro V hv
    funext i
    by_cases a : i.val < r+1
    · simp only [f,g,dif_pos a]
      rfl
    · have t := Fintype.mem_piFinset.mp hv i
      simp [extChoices,a] at t
      simp only [f,dif_neg a,t]
  · intro X _
    congr 1
    ext i j
    by_cases a : i.val < r+1
    · simp only [mixed,of_apply,f,lineEntry,dif_pos a,if_pos a]
    · simp only [mixed,of_apply,f,lineEntry,dif_neg a,if_neg a]

lemma at_cut {Y : Fin r → ℕ} (hy : Increasing m Y) (h : r+1 ≤ n)
    (i j : Fin n) (a : i.val < r+1) :
    ∑ t ∈ extChoices n m Y i, lineEntry m r i t j = delta (r+1) (mixed n m Y) i j := by
  let k : Fin (r+1) := ⟨i.val,a⟩
  let d := n-(r+1)
  have off : j.val+d+1 = j.val+(n-r) := by unfold d; omega
  have upper :
      bin (upperEdge m Y k + d) (j.val + (n-r)) = mixed n m Y i j := by
    simp only [upperEdge,mixed,of_apply,k]
    by_cases t : i.val < r
    · rw [dif_pos t,dif_pos t]
      congr 1
      unfold d
      omega
    · rw [dif_neg t,dif_neg t]
      unfold borderEntry
      congr 1 <;> omega
  simp only [extChoices,dif_pos a,lineEntry,if_pos a,larger]
  rw [differences_sum (bounds_order hy k) d,off,upper]
  by_cases l : 0 < i.val
  · rw [delta_after (a:=l) (b:=a)]
    simp only [lowerEdge, k, dif_pos l,mixed,of_apply]
    rw [dif_pos (show i.val-1<r by omega)]
    congr 2
    unfold d
    omega
  · rw [delta_initial (h:=fun e => l e.1)]
    have t : d < j.val + (n-r) := by unfold d; omega
    simp [lowerEdge,k,l,bin,Nat.choose_eq_zero_of_lt t]

lemma mixed_step {Y : Fin r → ℕ} (hy : Increasing m Y) (h : r+1 ≤ n) :
    ∑ X ∈ parents m Y, (mixed n m X).det = (mixed n m Y).det := by
  rw [extension_sum _ h, ← delta_det (r+1) (mixed n m Y)]
  congr 1
  ext i j
  rw [of_apply]
  by_cases a : i.val < r+1
  · exact at_cut hy h i j a
  rw [delta_initial (h:=fun e => a e.2)]
  have b : ¬i.val < r := by omega
  simp [extChoices,a,lineEntry,mixed,b]

end
end Box206

/-! ## The corner determinant for ordinary boxes -/


namespace Box206
open Finset Matrix OMA.S_mo_206630
open scoped Classical
noncomputable section

variable {m n r : ℕ}

def emptyBox (m : ℕ) : Tile 0 m := ⟨0,by simp [Triangle]⟩

lemma empty_count (m : ℕ) : Fintype.card (Tile 0 m) = 1 :=
  Fintype.card_eq_one_iff.mpr ⟨emptyBox m,fun p => empty_tile p _⟩

lemma fixed_det {X : Fin n → ℕ} (h : Increasing m X) :
    (Fintype.card (Fixed m X):ℚ) = (tableau X).det := by
  induction n with
  | zero =>
    have e : Fintype.card (Fixed m X) = 1 := by
      apply Fintype.card_eq_one_iff.mpr
      refine ⟨⟨emptyBox m,funext (fun i => Fin.elim0 i)⟩,?_⟩
      intro p
      exact Subtype.ext (empty_tile _ _)
    rw [e, Nat.cast_one,Matrix.det_fin_zero]
  | succ n ih =>
    rw [count_fixed h,Nat.cast_sum,← tableau_step h,← sum_coe_sort (children X)]
    apply sum_congr rfl
    intro Y _
    exact ih (child_ok h (child.mp Y.property))

def joined (n m : ℕ) : Ordinary n m ≃ Σ p : Tile (n+1) m, Fixed m (pos p) where
  toFun p :=
    ⟨p.val.1,push _ p.val.2 p.property,
      pack_pos (pos_prop p.val.1).1 ((first_push p.property).trans (pos_prop _).2.symm)⟩
  invFun p := ⟨(p.1,rest p.2.val),by
    change Strict (first p.1) _
    rw [← equal_pos p.2.property]
    exact first_rest _⟩
  left_inv p := Subtype.ext (Prod.ext rfl (rest_push p.property))
  right_inv p := by
    refine Sigma.ext rfl ?_
    apply heq_of_eq
    apply Subtype.ext
    apply tile_ext
    all_goals
      have a : Strict (first p.1) (first (rest p.2.val)) := by
        rw [← equal_pos p.2.property]
        exact first_rest _
    · exact (first_push a).trans (equal_pos p.2.property.symm)
    · exact rest_push a

lemma square_sum (n m : ℕ) :
    (Fintype.card (Ordinary n m):ℚ) =
      ∑ p : Tile (n+1) m, (tableau (pos p)).det := by
  rw [Fintype.card_congr (joined n m),Fintype.card_sigma,Nat.cast_sum]
  exact sum_congr rfl fun p _ => fixed_det (pos_prop p).1

def corner (n m : ℕ) : Matrix (Fin n) (Fin n) ℚ :=
  Matrix.of fun i j => borderEntry n m i.val j.val

lemma reversed_sum (n m r : ℕ) (h : r ≤ n) :
    ∑ p : Tile r m, (mixed n m (pos p)).det = (corner n m).det := by
  induction r with
  | zero =>
    have e (p : Tile 0 m) : mixed n m (pos p) = corner n m := by
      ext i j
      simp [mixed,corner]
    simp [e,empty_count]
  | succ r ih =>
    rw [← ih (by omega),← Fintype.sum_fiberwise (rest (n:=r) (m:=m))]
    apply sum_congr rfl
    intro p _
    obtain ⟨e,b⟩ := parent_equiv p
    rw [← mixed_step (pos_prop p).1 h,← sum_coe_sort (parents m (pos p))]
    apply Fintype.sum_equiv e
    intro q
    rw [b q]

lemma ordinary_det (n m : ℕ) :
    (Fintype.card (Ordinary n m):ℚ) = (corner (n+1) m).det := by
  rw [square_sum,← reversed_sum (n+1) m (n+1) le_rfl]
  apply sum_congr rfl
  intro p _
  congr 1
  ext i j
  simp only [mixed,of_apply,dif_pos i.isLt,tableau,Nat.sub_self,Nat.add_zero]

end
end Box206

/-! ## Row and column factors relative to height zero -/


namespace Box206
open Finset Matrix OMA.S_mo_206630
open scoped Classical
noncomputable section

variable {n : ℕ}

lemma full_pos (p : Tile n n) : pos p = Fin.val := by
  have inc := (pos_prop p).1
  let f : Fin n → Fin n := fun i => ⟨pos p i,inc.2 i⟩
  have s : StrictMono f := inc.1
  funext i
  exact congrArg Fin.val ((s.le_id i).antisymm (s.id_le i))

lemma packed_tableau (n : ℕ) : (tableau (@Fin.val n)).det = 1 := by
  have t : (tableau (@Fin.val n)).IsLowerTriangular := by
    intro i j h
    change i < j at h
    simp [tableau,bin,Nat.choose_eq_zero_of_lt (show i.val < j.val from h)]
  rw [det_of_isLowerTriangular _ t]
  simp [tableau,bin]

lemma full_count (n : ℕ) : (Fintype.card (Tile n n):ℚ) = 1 := by
  let e : Tile n n ≃ Fixed n (@Fin.val n) :=
    { toFun p := ⟨p,full_pos p⟩
      invFun q := q.val
      left_inv p := rfl
      right_inv q := rfl }
  have h : Increasing n (@Fin.val n) := ⟨fun _ _ e => e,fun i => i.isLt⟩
  rw [Fintype.card_congr e,fixed_det h,packed_tableau]

lemma corner_base (n : ℕ) : (corner n n).det = 1 := by
  cases n with
  | zero => exact Matrix.det_fin_zero
  | succ n =>
    rw [← ordinary_det,square_sum]
    simp [full_pos,packed_tableau,full_count]

def fac (i : ℕ) := (Nat.factorial i:ℚ)

lemma fac_pos (i : ℕ) : 0 < fac i := by
  unfold fac
  exact_mod_cast (Nat.factorial_pos i)

lemma fac_ne (i : ℕ) : fac i ≠ 0 := ne_of_gt (fac_pos _)

lemma bin_fac {a b : ℕ} (h : b ≤ a) : bin a b = fac a / (fac b * fac (a-b)) := by
  apply (eq_div_iff (mul_ne_zero (fac_ne _) (fac_ne _))).mpr
  rw [← mul_assoc]
  unfold bin fac
  exact_mod_cast Nat.choose_mul_factorial_mul_factorial h

def growth (n c i : ℕ) := fac (n+c+i) / fac (n+i)

def shrink (c i : ℕ) := fac i / fac (c+i)

lemma scale_border (n c : ℕ) (i j : Fin n) :
    corner n (n+c) i j =
      growth n c i.rev.val * (shrink c j.rev.val * corner n n i j) := by
  simp only [corner,borderEntry,of_apply,growth,shrink,Fin.val_rev]
  have a : n-1-i.val=n-(i.val+1) := by omega
  have b : n+c+(n-1-i.val)-(j.val+(n-i.val))=c+(n-(j.val+1)) := by omega
  have d : n+(n-1-i.val)-(j.val+(n-i.val))=n-(j.val+1) := by omega
  rw [bin_fac (by omega), bin_fac (by omega),b,d,a]
  field_simp [fac_ne]

lemma scale_corner (n c : ℕ) :
    (corner n (n+c)).det = ∏ i ∈ range n, growth n c i * shrink c i := by
  let f (i : Fin n) := growth n c (Fin.revPerm i).val
  let g (i : Fin n) := shrink c (Fin.revPerm i).val
  have a : corner n (n+c) =
      Matrix.of fun i j => f i * (Matrix.of (fun i j => g j * corner n n i j)) i j := by
    ext i j
    exact scale_border n c i j
  rw [a,Matrix.det_mul_column f,Matrix.det_mul_row g,corner_base,mul_one]
  rw [prod_mul_distrib,← Fin.prod_univ_eq_prod_range (growth n c),
    ← Fin.prod_univ_eq_prod_range (shrink c)]
  exact congrArg₂ (· * ·)
    (Equiv.prod_comp Fin.revPerm (fun i : Fin n => growth n c i.val))
    (Equiv.prod_comp Fin.revPerm (fun i : Fin n => shrink c i.val))

end
end Box206

/-! ## Products over the square and the two triangles -/


namespace Box206
open Finset OMA.S_mo_206630
open scoped Classical
noncomputable section

def hook (c i j : ℕ) : ℚ := (c+i+j+1:ℚ)/(i+j+1:ℚ)

def boxProduct (n c : ℕ) := ∏ i ∈ range n, ∏ j ∈ range n, hook c i j

def topProduct (n c : ℕ) := ∏ i ∈ range n, ∏ j ∈ range (i+1), hook c i j

def lowProduct (n c : ℕ) := ∏ i ∈ range n, ∏ j ∈ range i, hook c i j

lemma fac_succ (x : ℕ) : fac (x+1) = ((x:ℚ)+1) * fac x := by
  unfold fac
  rw [Nat.factorial_succ]
  push_cast
  rfl

lemma hook_row (n c i : ℕ) : ∏ j ∈ range n, hook c i j = growth n c i * shrink c i := by
  induction n with
  | zero =>
    simp only [growth,shrink,zero_add,range_zero,prod_empty]
    field_simp [fac_ne]
  | succ n ih =>
    rw [prod_range_succ,ih]
    simp only [growth,shrink,hook]
    rw [show n+1+c+i=(n+c+i)+1 by omega,show n+1+i=(n+i)+1 by omega,
      fac_succ,fac_succ]
    push_cast
    field_simp [fac_ne]
    ring

lemma ordinary_product (k c : ℕ) :
    (Fintype.card (Ordinary k (k+1+c)):ℚ) = boxProduct (k+1) c := by
  rw [ordinary_det,scale_corner,boxProduct]
  exact prod_congr rfl fun i _ => (hook_row _ _ i).symm

lemma hook_sym (c i j : ℕ) : hook c i j = hook c j i := by
  unfold hook
  ring

lemma row_double (i : ℕ) : ∏ j ∈ range (i+1), hook 1 i j = 2 := by
  rw [hook_row,growth,shrink]
  rw [show i+1+1+i=(i+1+i)+1 by omega,show 1+i=i+1 by omega,fac_succ,fac_succ i]
  push_cast
  field_simp [fac_ne]
  ring

lemma raise (c i j : ℕ) : hook (c+1) i j = hook c (i+1) j * hook 1 i j := by
  unfold hook
  push_cast
  field_simp
  ring

lemma low_raise (n c : ℕ) :
    topProduct n (c+1) = (2:ℚ)^n * lowProduct (n+1) c := by
  rw [lowProduct,prod_range_succ']
  simp only [range_zero,prod_empty,mul_one]
  have e : (2:ℚ)^n = ∏ _i ∈ range n, (2:ℚ) := by simp
  rw [e,← prod_mul_distrib]
  apply prod_congr rfl
  intro i _
  rw [← row_double i,mul_comm,← prod_mul_distrib]
  exact prod_congr rfl fun j _ => raise c i j

lemma pair_product (n c : ℕ) : boxProduct n c = topProduct n c * lowProduct n c := by
  induction n with
  | zero => simp [boxProduct,topProduct,lowProduct]
  | succ n ih =>
    unfold boxProduct topProduct lowProduct at *
    rw [prod_range_succ,prod_range_succ (fun i => ∏ j ∈ range (i+1), hook c i j),
      prod_range_succ (fun i => ∏ j ∈ range i, hook c i j)]
    have e : (∏ i ∈ range n, ∏ j ∈ range (n+1), hook c i j) =
        (∏ i ∈ range n, ∏ j ∈ range n, hook c i j) * (∏ i ∈ range n, hook c n i) := by
      rw [← prod_mul_distrib]
      apply prod_congr rfl
      intro i _
      rw [prod_range_succ,hook_sym c i n]
    rw [e,ih]
    ring

lemma top_pos (n c : ℕ) : 0 < topProduct n c := by
  exact prod_pos (fun i _ => prod_pos (fun j _ => by unfold hook; positivity))

end
end Box206


namespace Box206
open Finset OMA.S_mo_206630
open scoped Classical
noncomputable section

lemma symmetric_product (n c : ℕ) :
    (Fintype.card (SymmBox n (n+c)):ℚ) = topProduct n c := by
  induction n generalizing c with
  | zero =>
    exact (congrArg (Nat.cast : ℕ → ℚ) (empty_count (0+c))).trans (by simp [topProduct])
  | succ n ih =>
    let m := n+1+c
    obtain ⟨r,_⟩ := recolorings n m
    obtain ⟨i,_⟩ := insertions n m
    have e : (Fintype.card (SymmBox (n+1) m):ℚ) * Fintype.card (SymmBox n m) =
        (Fintype.card (Ordinary n m):ℚ) * 2^n := by
      exact_mod_cast area (i.trans r.symm)
    have smallerCount : (Fintype.card (SymmBox n m):ℚ) = topProduct n (c+1) := by
      rw [show m = n+(c+1) by unfold m; omega]
      exact ih _
    rw [smallerCount,ordinary_product n c,pair_product] at e
    apply mul_right_cancel₀ (ne_of_gt (top_pos n (c+1)))
    rw [e,low_raise]
    ring

end
end Box206


open Box206 OMA.S_mo_206630
open scoped Classical

theorem OMA.solution : type_of% @OMA.S_mo_206630.main := by
  intro k c m
  obtain ⟨r,hr⟩ := recolorings k m
  obtain ⟨i,hi⟩ := insertions k m
  let e := i.trans r.symm
  exact ⟨r,i,hr,hi,fun a => Fintype.card_congr (fiber e a),area e,
    ordinary_product k c, symmetric_product (k+1) c⟩
