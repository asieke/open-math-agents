import OMAStatements.S_mo_198959

/-! ## Counting a strictly increasing particle row to the left of each cut -/

namespace Motzkin198
open Finset OMA.S_mo_198959
open scoped Classical
noncomputable section

variable {l n : ℕ} {X Y : Fin n → Fin l}

def count (X : Fin n → Fin l) (t : Fin (l+1)) :=
  (univ.filter (fun i => (X i).val < t.val)).card

lemma count_le (X : Fin n → Fin l) (t : Fin (l+1)) : count X t ≤ n :=
  (card_le_univ _).trans (le_of_eq (Fintype.card_fin _))

lemma rank (h : StrictMono X) (t : Fin (l+1)) (i : Fin n) :
    count X t ≤ i.val ↔ t.val ≤ (X i).val := by
  constructor
  · intro u
    by_contra! a
    have g : Iic i ⊆ univ.filter (fun j => (X j).val < t.val) := by
      intro j hj
      exact mem_filter.mpr ⟨mem_univ _,Nat.lt_of_le_of_lt (h.monotone (mem_Iic.mp hj)) a⟩
    have e := (card_le_card g).trans u
    simp at e
  · intro u
    have v : univ.filter (fun j => (X j).val < t.val) ⊆ Iio i := by
      intro j hj
      exact mem_Iio.mpr (h.lt_iff_lt.mp ((mem_filter.mp hj).2.trans_le u))
    simpa [count] using card_le_card v

lemma rank_lt (h : StrictMono X) (t : Fin (l+1)) (i : Fin n) :
    i.val < count X t ↔ (X i).val < t.val := lt_iff_lt_of_le_iff_le (rank h t i)

lemma rank_eq (h : StrictMono X) (t : Fin (l+1)) {a : ℕ}
    (b : a ≤ n) (test : ∀ i : Fin n, a ≤ i.val ↔ t.val ≤ (X i).val) :
    count X t = a := by
  have u := count_le X t
  by_contra! ne
  rcases lt_or_gt_of_ne ne with q|q
  · let i : Fin n := ⟨count X t,by omega⟩
    exact q.not_ge ((test i).mpr ((rank h t i).mp le_rfl))
  · let i : Fin n := ⟨a,by omega⟩
    exact q.not_ge ((rank h t i).mpr ((test i).mp le_rfl))

lemma count_inj (h : StrictMono X) (g : StrictMono Y) (e : count X = count Y) : X=Y := by
  funext i
  have k (t : Fin (l+1)) : t.val ≤ (X i).val ↔ t.val ≤ (Y i).val :=
    (rank h t i).symm.trans (by rw [e]; exact rank g t i)
  exact le_antisymm ((k (X i).castSucc).mp le_rfl) ((k (Y i).castSucc).mpr le_rfl)

lemma jump (h : StrictMono X) (t : Fin l) :
    count X t.castSucc ≤ count X t.succ ∧ count X t.succ ≤ count X t.castSucc+1 := by
  constructor
  · apply card_le_card
    intro a ha
    exact mem_filter.mpr ⟨mem_univ _, Nat.lt_succ_of_lt (mem_filter.mp ha).2⟩
  · by_contra! bad
    have u := count_le X t.succ
    let i : Fin n := ⟨count X t.castSucc,by omega⟩
    let j : Fin n := ⟨count X t.castSucc+1,by omega⟩
    have l := (rank h t.castSucc i).mp le_rfl
    have r := (rank_lt h t.succ j).mp bad
    have s := h (show i < j from Nat.lt_succ_self _)
    simp only [Fin.val_castSucc,Fin.val_succ] at l r
    omega

def Path (n : ℕ) (f : Fin (l+1) → ℕ) :=
  f 0 = 0 ∧ f (Fin.last l) = n ∧
    ∀ i : Fin l, f i.castSucc ≤ f i.succ ∧ f i.succ ≤ f i.castSucc + 1

lemma count_path (h : StrictMono X) : Path n (count X) := by
  refine ⟨by simp [count],?_,jump h⟩
  simp [count]

lemma realize {f : Fin (l+1) → ℕ} (h : Path n f) :
    ∃ X : Fin n → Fin l, StrictMono X ∧ count X = f := by
  have mono : Monotone f := Fin.monotone_iff_le_succ.mpr fun i => (h.2.2 i).1
  have e (a : Fin n) : ∃ t : Fin l, f t.castSucc = a.val ∧ f t.succ = a.val+1 := by
    suffices ∀ j, a.val < f j → ∃ t : Fin l, f t.castSucc = a.val ∧ f t.succ = a.val+1 from
      this (Fin.last l) (by rw [h.2.1]; exact a.isLt)
    intro j
    induction j using Fin.induction with
    | zero => simp [h.1]
    | succ j ih =>
      intro u
      by_cases t : a.val < f j.castSucc
      · exact ih t
      have v := h.2.2 j
      exact ⟨j,by omega,by omega⟩
  choose X hx using e
  have inc : StrictMono X := by
    intro a b r
    by_contra! t
    have q := mono (Fin.castSucc_le_castSucc_iff.mpr t)
    rw [(hx a).1,(hx b).1] at q
    exact r.not_ge q
  refine ⟨X,inc,?_⟩
  funext t
  apply rank_eq inc t ((mono (Fin.le_last _)).trans_eq h.2.1)
  intro a
  constructor
  · intro u
    by_contra! bad
    have q := mono (show (X a).succ ≤ t from bad)
    rw [(hx a).2] at q
    omega
  · intro u
    exact (mono (show t ≤ (X a).castSucc from u)).trans_eq (hx a).1

end
end Motzkin198

/-! ## Horizontal strips as simultaneous unit-gradient constraints -/

namespace Motzkin198
open Finset OMA.S_mo_198959
open scoped Classical
noncomputable section

variable {l m n : ℕ} {b : Bool}

lemma strip_iff {X Y : Fin n → Fin l} (h : StrictMono X) (g : StrictMono Y) :
    ((∀ a, X a ≤ Y a) ∧ ∀ a d, a < d → Y a < X d) ↔
    ((∀ j, count Y j ≤ count X j) ∧
      ∀ j : Fin l, count X j.succ ≤ count Y j.castSucc + 1) := by
  constructor
  · rintro ⟨u,v⟩
    constructor
    · intro j
      apply card_le_card
      intro a ha
      exact mem_filter.mpr ⟨mem_univ _,Nat.lt_of_le_of_lt (u a) (mem_filter.mp ha).2⟩
    · intro j
      by_contra! bad
      have s := count_le X j.succ
      let a : Fin n := ⟨count Y j.castSucc,by omega⟩
      let d : Fin n := ⟨count Y j.castSucc+1,by omega⟩
      have t := (rank_lt h j.succ d).mp bad
      have w := (rank g j.castSucc a).mp le_rfl
      have k := v a d (Nat.lt_succ_self _)
      simp only [Fin.val_succ, Fin.val_castSucc] at t w
      omega
  · rintro ⟨u,v⟩
    constructor
    · intro a
      have t := (rank_lt g (Y a).succ a).mpr (Nat.lt_succ_self _)
      exact Nat.le_of_lt_succ ((rank_lt h _ a).mp (t.trans_le (u _)))
    · intro a d e
      have t := (rank g (Y a).castSucc a).mpr le_rfl
      exact (rank h (Y a).succ d).mp ((v _).trans ((Nat.add_le_add_right t 1).trans e))

structure Legal (b : Bool) (f : HeightField m n) : Prop where
  path : ∀ i, Path n (f i)
  first : ∀ j, f 0 j = min j.val n
  last : ∀ j, f (Fin.last m) j = (j.val+1-b.toNat)/2
  vert : ∀ (i : Fin m) j, f i.succ j ≤ f i.castSucc j
  slant : ∀ (i : Fin m) (j : Fin (2*n)), f i.castSucc j.succ ≤ f i.succ j.castSucc + 1

abbrev Layer (m n : ℕ) (b : Bool) := {f : HeightField m n // Legal b f}

def profile (p : Particles m n) : HeightField m n := fun i => count (p i)

lemma valid_profile (p : Stair m n b) : Legal b (profile p.val) := by
  obtain ⟨h,a,z,u,v⟩ := p.property
  refine ⟨fun i => count_path (h i),?_,?_,?_,?_⟩
  · intro j
    apply rank_eq (h 0) _ (min_le_right _ _)
    intro i
    rw [a i]
    omega
  · intro j
    apply rank_eq (h (Fin.last m)) _ (by omega)
    intro i
    rw [z i]
    cases b <;> simp <;> omega
  · exact fun i => ((strip_iff (h _) (h _)).mp ⟨u i,v i⟩).1
  · exact fun i => ((strip_iff (h _) (h _)).mp ⟨u i,v i⟩).2

lemma legal_chain {p : Particles m n} (h : ∀ i, StrictMono (p i))
    (u : Legal b (profile p)) : Chain b p := by
  have w (i : Fin m) := (strip_iff (h i.castSucc) (h i.succ)).mpr ⟨u.vert i,u.slant i⟩
  refine ⟨h,?_,?_,fun i => (w i).1,fun i => (w i).2⟩
  · intro a
    have e (j : Fin (2*n+1)) : min j.val n ≤ a.val ↔ j.val ≤ (p 0 a).val := by
      rw [← u.first]
      exact rank (h _) j a
    have s := e (p 0 a).succ
    have t := e (p 0 a).castSucc
    simp only [Fin.val_succ,Fin.val_castSucc] at s t
    omega
  · intro a
    have e (j : Fin (2*n+1)) :
        (j.val+1-b.toNat)/2 ≤ a.val ↔ j.val ≤ (p (Fin.last m) a).val := by
      rw [← u.last]
      exact rank (h _) j a
    have s := e (p (Fin.last m) a).succ
    have t := e (p (Fin.last m) a).castSucc
    simp only [Fin.val_succ,Fin.val_castSucc] at s t
    cases b <;> simp_all only [Bool.toNat_true,Bool.toNat_false] <;> omega

def toLayer (p : Stair m n b) : Layer m n b := ⟨profile p.val,valid_profile p⟩

lemma layer_bijective (m n : ℕ) (b : Bool) : Function.Bijective (toLayer (m:=m) (n:=n) (b:=b)) := by
  constructor
  · intro p q e
    apply Subtype.ext
    funext i
    exact count_inj (p.property.1 i) (q.property.1 i) (congrFun (congrArg Subtype.val e) i)
  · intro f
    choose p h e using (fun i => realize (f.property.path i))
    have v : profile p = f.val := funext e
    have q : Legal b (profile p) := by rw [v]; exact f.property
    exact ⟨⟨p,legal_chain h q⟩,Subtype.ext v⟩

def layers (m n : ℕ) (b : Bool) : Stair m n b ≃ Layer m n b :=
  Equiv.ofBijective _ (layer_bijective m n b)

end
end Motzkin198

/-! ## The Motzkin pile and its balanced splitting by rounding -/

namespace Motzkin198
open Finset OMA.S_mo_198959
open scoped Classical
noncomputable section

variable {m n : ℕ} {b : Bool}

abbrev Duo (m n : ℕ) (b : Bool) := Layer m n false × Layer m n b

def total (p : Duo m n b) : HeightField m n := p.1.val + p.2.val

lemma total_first (p : Duo m n b) (j : Fin (2*n+1)) : total p 0 j = 2*min j.val n := by
  simp only [total, Pi.add_apply, p.1.property.first,p.2.property.first]
  omega

lemma total_last (p : Duo m n b) (j : Fin (2*n+1)) :
    total p (Fin.last m) j = j.val + (if b then 0 else j.val % 2) := by
  simp only [total,Pi.add_apply,p.1.property.last,p.2.property.last,Bool.toNat_false]
  cases b <;> simp <;> omega

lemma downward (p : Duo m n b) (j : Fin (2*n+1)) :
    Antitone (fun i => total p i j) := by
  apply (Fin.monotone_iff_le_succ (f:=fun i => OrderDual.toDual (total p i j))).mpr
  exact fun i => Nat.add_le_add (p.1.property.vert i j) (p.2.property.vert i j)

lemma height_bounds (p : Duo m n b) (i : Fin (m+1)) (j : Fin (2*n+1)) :
    j.val ≤ total p i j ∧ total p i j ≤ j.val + n := by
  have l : total p (Fin.last m) j ≤ total p i j := downward p j (Fin.le_last _)
  have u : total p i j ≤ total p 0 j := downward p j (Fin.zero_le _)
  rw [total_last] at l
  rw [total_first] at u
  omega

def mountain (p : Duo m n b) : Heights m n :=
  fun i j => ⟨total p i j - j.val, by have := height_bounds p i j; omega⟩

lemma restore (p : Duo m n b) : lifted (mountain p) = total p := by
  funext i j
  exact Nat.sub_add_cancel (height_bounds p i j).1

lemma pile_of (p : Duo m n b) : Pile b (mountain p) := by
  unfold mountain
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · intro i
    simp only [total,Pi.add_apply,(p.1.property.path i).1,(p.2.property.path i).1,
      (p.1.property.path i).2.1,(p.2.property.path i).2.1,Fin.val_last,Fin.val_zero,true_and]
    omega
  · intro j
    simp only [total_first]
    omega
  · intro j
    simp only [total_last]
    omega
  · intro i j
    have x := (p.1.property.path i).2.2 j
    have y := (p.2.property.path i).2.2 j
    have l := height_bounds p i j.succ
    have r := height_bounds p i j.castSucc
    simp only [total,Pi.add_apply,Fin.val_succ,Fin.val_castSucc] at l r ⊢
    omega
  · intro i j
    exact Nat.sub_le_sub_right (Nat.add_le_add (p.1.property.vert i j) (p.2.property.vert i j)) _
  · intro i j
    have x := p.1.property.slant i j
    have y := p.2.property.slant i j
    simp only [total,Pi.add_apply,Fin.val_succ,Fin.val_castSucc]
    omega

def pile (p : Duo m n b) : Stack m n b := ⟨mountain p,pile_of p⟩

lemma lifted_inj {h k : Heights m n} (e : lifted h = lifted k) : h = k := by
  funext i j
  exact Fin.ext (Nat.add_right_cancel (congrFun (congrFun e i) j))

lemma same_pile (p : Duo m n b) (h : Stack m n b) :
    pile p = h ↔ total p = lifted h.val := by
  rw [← restore]
  exact ⟨fun e => congrArg lifted (congrArg Subtype.val e),fun e => Subtype.ext (lifted_inj e)⟩

def half (h : Heights m n) (d : ℕ) : HeightField m n :=
  fun i j => (lifted h i j + d) / 2

lemma half_legal (h : Stack m n b) (upper : Bool) :
    Legal (if upper then false else b) (half h.val upper.toNat) := by
  obtain ⟨ends,a,z,r,v,s⟩ := h.property
  have ht : upper.toNat ≤ 1 := by cases upper <;> simp
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro i
    refine ⟨?_,?_,?_⟩
    · simp only [half,lifted,(ends i).1,Fin.val_zero]
      omega
    · simp only [half,lifted,(ends i).2,Fin.val_last]
      omega
    · intro j
      have q := r i j
      simp only [half,lifted,Fin.val_castSucc,Fin.val_succ]
      omega
  · intro j
    simp only [half,lifted,a]
    omega
  · intro j
    simp only [half,lifted,z]
    cases b <;> cases upper <;> simp <;> omega
  · intro i j
    have q := v i j
    simp only [half,lifted]
    omega
  · intro i j
    have q := s i j
    simp only [half,lifted,Fin.val_castSucc,Fin.val_succ]
    omega

def balanced (h : Stack m n b) : Duo m n b :=
  (⟨_,half_legal h true⟩,⟨_,half_legal h false⟩)

lemma balanced_total (h : Stack m n b) : total (balanced h) = lifted h.val := by
  funext i j
  simp only [total,balanced,Pi.add_apply,half,Bool.toNat_true,Bool.toNat_false]
  omega

end
end Motzkin198

/-! ## Two triangle rules for the gradients of each layer -/

namespace Motzkin198
open Finset OMA.S_mo_198959
open scoped Classical
noncomputable section

variable {m n : ℕ} {b : Bool}

abbrev Flux (m n : ℕ) := Edge m n → ℕ

structure Flat (s : Flux m n) : Prop where
  up : ∀ i j, s (diag i j) = s (row i.castSucc j) + s (side i j.castSucc)
  down : ∀ i j, s (diag i j) = s (row i.succ j) + s (side i j.succ)

lemma horizontal (p : Layer m n b) (i : Fin (m+1)) (j : Fin (2*n)) :
    p.val i j.succ = p.val i j.castSucc + step p.val (row i j) :=
  (Nat.add_sub_of_le ((p.property.path i).2.2 j).1).symm

lemma vertical (p : Layer m n b) (i : Fin m) (j : Fin (2*n+1)) :
    p.val i.castSucc j = p.val i.succ j + step p.val (side i j) :=
  (Nat.add_sub_of_le (p.property.vert i j)).symm

lemma flat (p : Layer m n b) : Flat (step p.val) := by
  constructor
  · intro i j
    have x := horizontal p i.castSucc j
    have y := vertical p i j.castSucc
    rw [show step p.val (diag i j) = p.val i.castSucc j.succ - p.val i.succ j.castSucc from rfl]
    omega
  · intro i j
    have x := horizontal p i.succ j
    have y := vertical p i j.succ
    rw [show step p.val (diag i j) = p.val i.castSucc j.succ - p.val i.succ j.castSucc from rfl]
    omega

lemma unit (p : Layer m n b) (e : Edge m n) : step p.val e ≤ 1 := by
  rcases e with ⟨i,j⟩|⟨i,j⟩|⟨i,j⟩
  · exact Nat.sub_le_iff_le_add'.mpr ((p.property.path i).2.2 j).2
  · cases j using Fin.lastCases with
    | last => simp [step,(p.property.path _).2.1]
    | cast j =>
      apply Nat.sub_le_iff_le_add'.mpr
      exact ((p.property.path i.castSucc).2.2 j).1.trans (p.property.slant i j)
  · exact Nat.sub_le_iff_le_add'.mpr (p.property.slant i j)

lemma sum_step (p : Duo m n b) (e : Edge m n) :
    step (total p) e = step p.1.val e + step p.2.val e := by
  rcases e with ⟨i,j⟩|⟨i,j⟩|⟨i,j⟩
  · have x := ((p.1.property.path i).2.2 j).1
    have y := ((p.2.property.path i).2.2 j).1
    simp only [step,total,Pi.add_apply]
    omega
  · have x := p.1.property.vert i j
    have y := p.2.property.vert i j
    simp only [step,total,Pi.add_apply]
    omega
  · have x := (p.1.property.vert i j.castSucc).trans
      (((p.1.property.path i.castSucc).2.2 j).1)
    have y := (p.2.property.vert i j.castSucc).trans
      (((p.2.property.path i.castSucc).2.2 j).1)
    simp only [step,total,Pi.add_apply]
    omega

lemma layer_ext {p q : Layer m n b} (e : ∀ i j, step p.val (row i j)=step q.val (row i j)) :
    p = q := by
  apply Subtype.ext
  funext i j
  induction j using Fin.induction with
  | zero => rw [(p.property.path _).1,(q.property.path _).1]
  | succ j ih => rw [horizontal p i j,horizontal q i j,e,ih]

end
end Motzkin198

/-! ## Recovering a layer by integrating gradients from the left boundary -/

namespace Motzkin198
open Finset OMA.S_mo_198959
open scoped Classical
noncomputable section

variable {m n : ℕ} {b : Bool}

def potential (s : Flux m n) : HeightField m n :=
  fun i u => ∑ j : Fin (2*n), if j.val < u.val then s (row i j) else 0

lemma left_zero (s : Flux m n) (i : Fin (m+1)) : potential s i 0 = 0 := by simp [potential]

lemma along (s : Flux m n) (i : Fin (m+1)) (j : Fin (2*n)) :
    potential s i j.succ = potential s i j.castSucc + s (row i j) := by
  unfold potential
  conv_rhs => arg 2; rw [← sum_ite_eq univ j (fun j => s (row i j)) |>.trans (if_pos (mem_univ j))]
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro a _
  simp only [Fin.val_castSucc,Fin.val_succ,Fin.ext_iff]
  split_ifs <;> omega

lemma across {s : Flux m n} (h : Flat s) (z : ∀ i, s (side i 0) = 0)
    (i : Fin m) (j : Fin (2*n+1)) :
    potential s i.castSucc j = potential s i.succ j + s (side i j) := by
  induction j using Fin.induction with
  | zero => rw [left_zero,left_zero,z,add_zero]
  | succ j ih =>
    rw [along,along,ih]
    have x := h.up i j
    have y := h.down i j
    omega

lemma recover_steps {s : Flux m n} (h : Flat s) (z : ∀ i, s (side i 0) = 0) :
    step (potential s) = s := by
  funext e
  rcases e with ⟨i,j⟩|⟨i,j⟩|⟨i,j⟩
  · change _ = s (row i j)
    rw [step,along,Nat.add_sub_cancel_left]
  · change _ = s (side i j)
    rw [step,across h z,Nat.add_sub_cancel_left]
  · change _ = s (diag i j)
    rw [step,along,across h z,h.up]
    omega

lemma on_row (s : Flux m n) (p : Layer m n b) (i : Fin (m+1))
    (c : ∀ j, s (row i j) = step p.val (row i j)) : potential s i = p.val i := by
  funext j
  induction j using Fin.induction with
  | zero => rw [left_zero,(p.property.path i).1]
  | succ j ih => rw [along,horizontal p i j,c,ih]

lemma integrate (s : Flux m n) (p : Layer m n b) (h : Flat s) (u : ∀ e, s e ≤ 1)
    (z : ∀ i, s (side i 0) = 0) (r : ∀ i, s (side i (Fin.last (2*n))) = 0)
    (a : ∀ j, s (row 0 j) = step p.val (row 0 j))
    (t : ∀ j, s (row (Fin.last m) j) = step p.val (row (Fin.last m) j)) :
    ∃ q : Layer m n b, step q.val = s := by
  have start := on_row s p 0 a
  have goal := on_row s p (Fin.last m) t
  have d := across h z
  have q : Legal b (potential s) := by
    constructor
    · intro i
      refine ⟨left_zero s i,?_,?_⟩
      · induction i using Fin.induction with
        | zero => rw [start,(p.property.path 0).2.1]
        | succ i ih => rw [d,r,add_zero] at ih; exact ih
      · intro j
        rw [along]
        exact ⟨Nat.le_add_right _ _,Nat.add_le_add_left (u _) _⟩
    · intro j
      rw [start,p.property.first]
    · intro j
      rw [goal,p.property.last]
    · intro i j
      rw [d]
      exact Nat.le_add_right _ _
    · intro i j
      rw [along,d]
      have v := h.up i j
      have w := u (diag i j)
      omega
  exact ⟨⟨_,q⟩,recover_steps h z⟩

end
end Motzkin198

/-! ## Independent bits on contours disjoint from the terminal boundary -/

namespace Motzkin198
open Finset OMA.S_mo_198959
open scoped Classical
noncomputable section

variable {m n : ℕ} {h : Heights m n} {e f : Edge m n}

abbrev Flags (m n : ℕ) := Edge m n → Bool

structure Coherent (h : Heights m n) (g : Flags m n) : Prop where
  off : ∀ e, step (lifted h) e ≠ 1 → g e = false
  pin : ∀ j, g (row (Fin.last m) j) = false
  links : ∀ e f, Join h e f → g e = g f

abbrev Ink (h : Heights m n) := {g : Flags m n // Coherent h g}
abbrev Colors (h : Heights m n) := ↥(loops h) → Bool

lemma on_contour (h : Heights m n) (e : Edge m n) : e ∈ contour h e :=
  mem_filter.mpr ⟨mem_univ _,Relation.ReflTransGen.refl⟩

lemma same_contour (a : Join h e f) : contour h e = contour h f := by
  have r : Join h f e := by
    obtain ⟨s,t,i,j,u,x,y⟩ := a
    exact ⟨t,s,i,j,u,y,x⟩
  ext g
  simp only [contour,mem_filter,mem_univ,true_and]
  exact ⟨fun z => Relation.ReflTransGen.head r z,fun z => Relation.ReflTransGen.head a z⟩

lemma uniform (g : Ink h) (a : f ∈ contour h e) : g.val e = g.val f := by
  have r := (mem_filter.mp a).2
  change Relation.ReflTransGen (Join h) e f at r
  clear a
  induction r with
  | refl => rfl
  | tail _ z ih => exact ih.trans (g.property.links _ _ z)

lemma representative (C : ↥(loops h)) :
    ∃ e : Edge m n, step (lifted h) e = 1 ∧ contour h e = C.val := by
  obtain ⟨e,t,k⟩ := mem_image.mp (mem_filter.mp C.property).1
  exact ⟨e,(mem_filter.mp t).2,k⟩

def extract (g : Ink h) : Colors h := fun C => g.val (representative C).choose

def shade (b : Colors h) (e : Edge m n) :=
  if t : step (lifted h) e = 1 ∧ contour h e ∈ loops h then b ⟨_,t.2⟩ else false

lemma shade_coherent (b : Colors h) : Coherent h (shade b) := by
  constructor
  · intro e a
    exact dif_neg (fun t => a t.1)
  · intro j
    apply dif_neg
    intro t
    exact (mem_filter.mp t.2).2 j (on_contour _ _)
  · intro e f a
    unfold shade
    have t := same_contour a
    split
    · next x =>
        rw [dif_pos (show step (lifted h) f = 1 ∧ contour h f ∈ loops h from
          ⟨a.2.1,t ▸ x.2⟩)]
        exact congrArg b (Subtype.ext t)
    · next x =>
        symm
        apply dif_neg
        intro k
        exact x ⟨a.1,t.symm ▸ k.2⟩

def colorEquiv (h : Heights m n) : Ink h ≃ Colors h where
  toFun := extract
  invFun b := ⟨shade b,shade_coherent b⟩
  left_inv g := by
    apply Subtype.ext
    funext e
    dsimp only [shade,extract]
    split
    · next t =>
        let C : ↥(loops h) := ⟨_,t.2⟩
        apply uniform
        rw [(representative C).choose_spec.2]
        exact on_contour _ _
    · next t =>
        by_cases a : step (lifted h) e = 1
        · have q : ∃ j, row (Fin.last m) j ∈ contour h e := by
            by_contra! z
            exact t ⟨a,mem_filter.mpr ⟨mem_image.mpr ⟨e,
              mem_filter.mpr ⟨mem_univ _,a⟩,rfl⟩,z⟩⟩
          obtain ⟨j,v⟩ := q
          exact ((uniform g v).trans (g.property.pin j)).symm
        · exact (g.property.off e a).symm
  right_inv b := by
    funext C
    dsimp only [extract,shade]
    have e := (representative C).choose_spec
    rw [dif_pos (show step (lifted h) (representative C).choose = 1 ∧
      contour h (representative C).choose ∈ loops h from ⟨e.1,e.2.symm ▸ C.property⟩)]
    exact congrArg b (Subtype.ext e.2)

end
end Motzkin198

/-! ## The exact local criterion for exchanging the two gradients -/

namespace Motzkin198
open Finset OMA.S_mo_198959
open scoped Classical
noncomputable section

variable {m n : ℕ} {b d : Bool}

def pick (r : Bool) (x y : ℕ) := if r then y else x

def exchange (p : Layer m n b) (q : Layer m n d) (g : Flags m n) : Flux m n :=
  fun e => pick (g e) (step p.val e) (step q.val e)

lemma gate {x y z u v w : ℕ} (s : z=x+y) (t : w=u+v) (a : z ≤ 1) (b : w ≤ 1)
    (r k l : Bool) :
    pick l z w = pick r x u + pick k y v ↔
      (x+u=1 → y+v=1 → r=k) ∧ (x+u=1 → z+w=1 → r=l) ∧ (y+v=1 → z+w=1 → k=l) := by
  cases r <;> cases k <;> cases l <;> simp [pick] <;> omega

def Together (s : Flux m n) (g : Flags m n) (A : Finset (Edge m n)) :=
  ∀ e ∈ A, ∀ f ∈ A, s e = 1 → s f = 1 → g e = g f

lemma together_three (s : Flux m n) (g : Flags m n) (x y z : Edge m n) :
    Together s g {x,y,z} ↔
      (s x=1 → s y=1 → g x=g y) ∧
      (s x=1 → s z=1 → g x=g z) ∧ (s y=1 → s z=1 → g y=g z) := by
  constructor
  · intro a
    exact ⟨a x (by simp) y (by simp),a x (by simp) z (by simp),a y (by simp) z (by simp)⟩
  · rintro ⟨a,b,c⟩ e he f hf u v
    simp only [mem_insert,mem_singleton] at he hf
    rcases he with rfl|rfl|rfl <;> rcases hf with rfl|rfl|rfl <;> grind

lemma gate_face (p : Layer m n b) (q : Layer m n d) (g : Flags m n)
    (s : Flux m n) (e : ∀ a, s a = step p.val a + step q.val a)
    (x y z : Edge m n)
    (u : step p.val z = step p.val x + step p.val y)
    (v : step q.val z = step q.val x + step q.val y) :
    exchange p q g z = exchange p q g x + exchange p q g y ↔ Together s g {x,y,z} := by
  rw [together_three,e x,e y,e z]
  exact gate u v (unit p z) (unit q z) _ _ _

lemma flat_iff (p : Layer m n b) (q : Layer m n d) (g : Flags m n)
    (h : Heights m n) (e : ∀ a, step (lifted h) a = step p.val a + step q.val a) :
    Flat (exchange p q g) ↔ ∀ a f, Join h a f → g a = g f := by
  have u (i : Fin m) (j : Fin (2*n)) := gate_face p q g _ e _ _ _
    ((flat p).up i j) ((flat q).up i j)
  have v (i : Fin m) (j : Fin (2*n)) := gate_face p q g _ e _ _ _
    ((flat p).down i j) ((flat q).down i j)
  constructor
  · rintro a x y ⟨r,t,i,j,k,s,z⟩
    cases k
    · exact (v i j).mp (a.down i j) x s y z r t
    · exact (u i j).mp (a.up i j) x s y z r t
  · intro a
    constructor
    · intro i j
      exact (u i j).mpr fun x r y t l w => a x y ⟨l,w,i,j,true,r,t⟩
    · intro i j
      exact (v i j).mpr fun x r y t l w => a x y ⟨l,w,i,j,false,r,t⟩

lemma exchange_valid (h : Heights m n) (g : Ink h)
    (p : Layer m n b) (q : Layer m n d)
    (e : ∀ a, step (lifted h) a = step p.val a + step q.val a) :
    ∃ z : Layer m n b, step z.val = exchange p q g.val := by
  apply integrate _ p ((flat_iff p q _ h e).mpr g.property.links)
  · intro a
    unfold exchange pick
    split
    · exact unit q _
    · exact unit p _
  · intro i
    simp [exchange,pick,step,side,(p.property.path _).1,(q.property.path _).1]
  · intro i
    simp [exchange,pick,step,side,(p.property.path _).2.1,(q.property.path _).2.1]
  · intro j
    simp [exchange,pick,step,row,p.property.first,q.property.first]
  · intro j
    simp [exchange,pick,g.property.pin]

end
end Motzkin198

/-! ## Classifying every pair over the same pile -/

namespace Motzkin198
open Finset OMA.S_mo_198959
open scoped Classical
noncomputable section

variable {m n : ℕ} {b : Bool} {h : Stack m n b}

lemma total_ext {p q : Duo m n b}
    (t : ∀ e, step p.1.val e + step p.2.val e = step q.1.val e + step q.2.val e) :
    total p = total q := by
  funext i j
  induction j using Fin.induction with
  | zero => simp [total,(p.1.property.path _).1,(p.2.property.path _).1,
      (q.1.property.path _).1,(q.2.property.path _).1]
  | succ j ih =>
    simp only [total,Pi.add_apply] at ih ⊢
    rw [horizontal p.1 i j,horizontal p.2 i j,horizontal q.1 i j,horizontal q.2 i j]
    have w := t (row i j)
    omega

abbrev Fiber (h : Stack m n b) := {p : Duo m n b // pile p = h}

lemma ref (h : Stack m n b) (e : Edge m n) :
    step (lifted h.val) e =
      step (balanced h).1.val e + step (balanced h).2.val e := by
  rw [← sum_step,balanced_total]

lemma sum_pair (p : Fiber h) (e : Edge m n) :
    step (lifted h.val) e =
      step p.val.1.val e + step p.val.2.val e := by
  rw [← sum_step,(same_pile _ _).mp p.property]

lemma sums (p : Fiber h) (e : Edge m n) :
    step (balanced h).1.val e + step (balanced h).2.val e =
      step p.val.1.val e + step p.val.2.val e :=
  (ref h e).symm.trans (sum_pair p e)

def flags (p : Fiber h) : Flags m n :=
  fun e => decide (step (balanced h).1.val e ≠ step p.val.1.val e)

lemma recover_first (p : Fiber h) :
    exchange (balanced h).1 (balanced h).2 (flags p) = step p.val.1.val := by
  funext e
  have a := unit (balanced h).1 e
  have d := unit (balanced h).2 e
  have u := unit p.val.1 e
  have v := unit p.val.2 e
  have r := sums p e
  simp only [exchange,pick,flags,decide_eq_true_eq]
  split <;> omega

lemma flag_valid (p : Fiber h) : Coherent h.val (flags p) := by
  constructor
  · intro e c
    have a := unit (balanced h).1 e
    have d := unit (balanced h).2 e
    have u := unit p.val.1 e
    have v := unit p.val.2 e
    have r := sums p e
    rw [ref] at c
    simp only [flags,decide_eq_false_iff_not,not_ne_iff]
    omega
  · intro j
    simp [flags,row,step,(balanced h).1.property.last,p.val.1.property.last]
  · apply (flat_iff _ _ _ h.val (ref h)).mp
    rw [recover_first]
    exact flat _

def encode (p : Fiber h) : Ink h.val := ⟨flags p,flag_valid p⟩

lemma mark_unique (h : Stack m n b) : Function.Injective (encode (h:=h)) := by
  intro p q u
  have g : flags p = flags q := congrArg Subtype.val u
  have e : step p.val.1.val = step q.val.1.val := by
    rw [← recover_first p,← recover_first q,g]
  apply Subtype.ext
  apply Prod.ext
  · exact layer_ext fun i j => congrFun e _
  · apply layer_ext
    intro i j
    have r := (sum_pair p (row i j)).symm.trans (sum_pair q (row i j))
    rw [e] at r
    exact Nat.add_left_cancel r

lemma pick_total (t : Bool) (x y : ℕ) : pick t x y + pick t y x = x+y := by
  cases t <;> simp [pick,Nat.add_comm]

lemma mark_all (h : Stack m n b) : Function.Surjective (encode (h:=h)) := by
  intro g
  obtain ⟨p,a⟩ := exchange_valid h.val g (balanced h).1 (balanced h).2 (ref h)
  obtain ⟨q,d⟩ := exchange_valid h.val g (balanced h).2 (balanced h).1
    (fun e => (ref h e).trans (Nat.add_comm _ _))
  have t : total (p,q) = total (balanced h) := by
    apply total_ext
    intro e
    dsimp only
    rw [a,d]
    exact pick_total _ _ _
  have r := (same_pile (p,q) h).mpr (t.trans (balanced_total h))
  refine ⟨⟨(p,q),r⟩,Subtype.ext ?_⟩
  funext e
  change decide (step (balanced h).1.val e ≠ step p.val e) = g.val e
  rw [a]
  by_cases y : g.val e = false
  · simp [exchange,pick,y]
  · have u : step (lifted h.val) e = 1 := by
      by_contra v
      exact y (g.property.off e v)
    rw [ref h e] at u
    simp only [exchange,pick,Bool.eq_true_of_not_eq_false y,if_true,decide_eq_true_eq]
    omega

def decode (h : Stack m n b) : Fiber h ≃ Colors h.val :=
  (Equiv.ofBijective _ ⟨mark_unique h,mark_all h⟩).trans (colorEquiv _)

def model (m n : ℕ) (b : Bool) : (Stair m n false × Stair m n b) ≃ Model m n b :=
  (Equiv.prodCongr (layers m n false) (layers m n b)).trans
    (((Equiv.sigmaFiberEquiv pile).symm).trans (Equiv.sigmaCongrRight decode))

end
end Motzkin198

/-! ## Area loss gives both generating functions -/

namespace Motzkin198
open Finset OMA.S_mo_198959
open scoped Classical
noncomputable section

variable {m n l : ℕ} {b : Bool}

lemma row_area (X : Fin n → Fin l) :
    ∑ j, count X j = ∑ a, (l - (X a).val) := by
  have t (j : Fin (l+1)) : count X j = ∑ a, if (X a).val < j.val then 1 else 0 := by
    simp [count]
  simp only [t]
  rw [sum_comm]
  apply sum_congr rfl
  intro a _
  rw [sum_boole,Nat.cast_id]
  have e : univ.filter (fun j : Fin (l+1) => (X a).val < j.val) = Ioi (X a).castSucc := by
    ext j
    simp [Fin.lt_def]
  rw [e,Fin.card_Ioi]
  simp

lemma area_loss (p : Stair m n b) (i : Fin m) :
    boxes p.val i = ∑ j, step (toLayer p).val (side i j) := by
  change _ = ∑ j, (count (p.val i.castSucc) j - count (p.val i.succ) j)
  rw [sum_tsub_distrib _ (f:=count (p.val i.castSucc)) (g:=count (p.val i.succ))
      (fun j _ => (valid_profile p).vert i j),row_area,row_area,
    ← sum_tsub_distrib _ (fun a _ => Nat.sub_le_sub_left (p.property.2.2.2.1 i a) _)]
  apply sum_congr rfl
  intro a _
  omega

lemma preserved (p : Stair m n false × Stair m n b) (i : Fin m) :
    boxes p.1.val i + boxes p.2.val i = area (model m n b p).1.val i := by
  let q : Duo m n b := (toLayer p.1,toLayer p.2)
  change _ = area (mountain q) i
  rw [area_loss,area_loss,← sum_add_distrib]
  apply sum_congr rfl
  intro j _
  change step q.1.val (side i j) + step q.2.val (side i j) = _
  rw [← sum_step,← restore,side,step,lifted,lifted]
  omega

lemma enumerator (m n : ℕ) (b : Bool) (R : Type) [CommSemiring R] (x : Fin m → R) :
    schur x n false * schur x n b =
      ∑ h : Stack m n b, (2:R) ^ (loops h.val).card * ∏ i, x i ^ area h.val i := by
  calc
    _ = ∑ p : Stair m n false × Stair m n b,
        ∏ i, x i ^ (boxes p.1.val i + boxes p.2.val i) := by
      simp only [Fintype.sum_prod_type,schur,pow_add,prod_mul_distrib,sum_mul_sum]
    _ = ∑ y : Model m n b, ∏ i, x i ^ area y.1.val i := by
      apply Fintype.sum_equiv (model m n b)
      intro p
      simp only [preserved p]
    _ = _ := by
      rw [Fintype.sum_sigma]
      apply sum_congr rfl
      intro h _
      simp [nsmul_eq_mul]

end
end Motzkin198

open Motzkin198

theorem OMA.solution : type_of% @OMA.S_mo_198959.main := by
  intro m n b
  exact ⟨⟨model m n b,preserved⟩,enumerator m n b⟩
