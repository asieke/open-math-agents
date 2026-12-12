import OMAStatements.S_mo_279270

/-! ## Encoding each distinct ordered pair by a single letter -/

namespace Product279
open OMA.S_mo_279270 Finset Matrix
open scoped Classical TensorProduct
noncomputable section

variable {k : Type} [CommRing k] {d n m : ℕ}

abbrev Pair (d n m : ℕ) := Word d n × Word d m

def same (d n m : ℕ) : Setoid (Pair d n m) where
  r p q := ∃ s : Equiv.Perm (Fin d), p.1 ∘ s = q.1 ∧ p.2 ∘ s = q.2
  iseqv := by
    constructor
    · exact fun _ => ⟨Equiv.refl _,rfl,rfl⟩
    · rintro p q ⟨s,e,f⟩
      exact ⟨s.symm,by rw [← e]; ext; simp,by rw [← f]; ext; simp⟩
    · rintro p q r ⟨s,a,b⟩ ⟨t,c,e⟩
      refine ⟨t.trans s,?_,?_⟩
      · change (p.1 ∘ s) ∘ t = _
        rw [a,c]
      · change (p.2 ∘ s) ∘ t = _
        rw [b,e]

def tag (p : Pair d n m) (i : Fin d) :=
  (Quotient.mk (Setoid.ker (fun j => (p.1 j,p.2 j))) i).out

lemma tags (p : Pair d n m) (i : Fin d) :
    p.1 (tag p i) = p.1 i ∧ p.2 (tag p i) = p.2 i :=
  Prod.mk.inj (Quotient.mk_out (s := Setoid.ker (fun j => (p.1 j,p.2 j))) i)

lemma tag_unique (p : Pair d n m) (s t : Equiv.Perm (Fin d))
    (f : p.1 ∘ s = p.1 ∘ t) (g : p.2 ∘ s = p.2 ∘ t) : tag p ∘ s = tag p ∘ t := by
  funext i
  exact congrArg Quotient.out (Quotient.sound
    (show (Setoid.ker (fun j => (p.1 j,p.2 j))) (s i) (t i) from
      Prod.ext (congrFun f i) (congrFun g i)))

def through (k : Type) [CommRing k] (p : Pair d n m) :=
  push k p.1 * weight k (tag p) * (push k p.2)ᵀ

lemma entry (k : Type) [CommRing k] (p q : Pair d n m) (z : Word d d) :
    (push k p.1 * weight k (tag p)) q.1 z * (push k p.2)ᵀ z q.2 =
    if ∃ s : Equiv.Perm (Fin d), p.1 ∘ s = q.1 ∧ p.2 ∘ s = q.2 ∧ tag p ∘ s = z
      then 1 else 0 := by
  rw [weight,mul_diagonal,transpose_apply,push,push,of_apply,of_apply]
  have reduce (s : Equiv.Perm (Fin d)) :
      p.1 ∘ (tag p ∘ s) = p.1 ∘ s ∧ p.2 ∘ (tag p ∘ s) = p.2 ∘ s :=
    ⟨funext fun i => (tags p (s i)).1,funext fun i => (tags p (s i)).2⟩
  by_cases h : ∃ s : Equiv.Perm (Fin d), p.1 ∘ s = q.1 ∧ p.2 ∘ s = q.2 ∧ tag p ∘ s = z
  · rw [if_pos h]
    obtain ⟨s,a,b,rfl⟩ := h
    rw [(reduce s).1,(reduce s).2,if_pos a,if_pos b,if_pos ⟨s,rfl⟩,mul_one,mul_one]
  rw [if_neg h]
  by_cases e : ∃ s : Equiv.Perm (Fin d), tag p ∘ s = z
  · rw [if_pos e]
    obtain ⟨s,rfl⟩ := e
    rw [(reduce s).1,(reduce s).2]
    split
    next a =>
      rw [if_neg (fun b => h ⟨s,a,b,rfl⟩),mul_zero]
    next => rw [zero_mul,zero_mul]
  rw [if_neg e,mul_zero,zero_mul]

lemma through_eq (k : Type) [CommRing k] (p q : Pair d n m) :
    through k p q.1 q.2 = if (same d n m).r p q then 1 else 0 := by
  rw [through,Matrix.mul_apply]
  simp_rw [entry]
  split
  next h =>
    obtain ⟨s,a,b⟩ := h
    rw [sum_eq_single (tag p ∘ s)]
    · exact if_pos ⟨s,a,b,rfl⟩
    · intro z _ ne
      apply if_neg
      rintro ⟨t,c,e,rfl⟩
      exact ne (tag_unique p t s (c.trans a.symm) (e.trans b.symm))
    · simp
  next h =>
    apply sum_eq_zero
    intro z _
    exact if_neg (fun ⟨s,a,b,_⟩ => h ⟨s,a,b⟩)

abbrev Orbit (d n m : ℕ) := Quotient (same d n m)

instance orbitFintype : Fintype (Orbit d n m) := Fintype.ofFinite _

lemma expand {A : Matrix (Word d n) (Word d m) k} (h : Invariant A) :
    A = ∑ o : Orbit d n m, A o.out.1 o.out.2 • through k o.out := by
  ext x y
  rw [Matrix.sum_apply,sum_eq_single (Quotient.mk (same d n m) (x,y))]
  · let p := Quotient.mk (same d n m) (x,y)
    have hp : (same d n m).r p.out (x,y) := Quotient.mk_out _
    rw [Matrix.smul_apply,through_eq k p.out (x,y),if_pos hp,smul_eq_mul,mul_one]
    obtain ⟨s,e,f⟩ := hp
    exact (congrArg₂ A e.symm f.symm).trans (h _ _ _)
  · intro q _ ne
    have nq : ¬ (same d n m).r q.out (x,y) := fun e => ne (q.out_eq.symm.trans (Quotient.sound e))
    rw [Matrix.smul_apply,through_eq k q.out (x,y),if_neg nq,smul_zero]
  · simp

end
end Product279

/-! ## The sparse operators and their products -/

namespace Product279
open OMA.S_mo_279270 Finset Matrix
open scoped Classical TensorProduct
noncomputable section

variable {k : Type} [CommRing k] {d n m : ℕ}

lemma same_precomp {α : Type} (u v : Fin d → α) (s : Equiv.Perm (Fin d)) :
    (u ∘ s = v ∘ s) ↔ u = v := by
  constructor
  · intro h
    funext j
    obtain ⟨t,rfl⟩ := s.surjective j
    exact congrFun h t
  · rintro rfl; rfl

lemma push_inv (u : Word d n) : Invariant (push k u) := by
  intro x y s
  simp only [push,of_apply,← Function.comp_assoc,same_precomp]

lemma back_inv (u : Word d n) : Invariant (push k u)ᵀ :=
  fun x y s => push_inv u y x s

lemma weight_inv (t : Word d d) : Invariant (weight k t) := by
  intro x y s
  have eq : (∃ r : Equiv.Perm (Fin d), t ∘ r = x ∘ s) ↔
      ∃ r : Equiv.Perm (Fin d), t ∘ r = x := by
    constructor
    · rintro ⟨r,e⟩
      refine ⟨s.symm.trans r,?_⟩
      change (t ∘ r) ∘ s.symm = x
      rw [e]
      ext; simp
    · rintro ⟨r,rfl⟩
      exact ⟨s.trans r,rfl⟩
  simp only [weight,Matrix.diagonal_apply,same_precomp,eq]

variable {U V W X : Obj k d}

lemma mul_inv {a : Matrix (Word d n) (Word d m) k}
    {b : Matrix (Word d m) (Word d l) k} (ha : Invariant a) (hb : Invariant b) :
    Invariant (a*b) := by
  intro u v s
  rw [Matrix.mul_apply,Matrix.mul_apply]
  let p := Equiv.arrowCongr s.symm (Equiv.refl (Fin m))
  refine Fintype.sum_equiv p.symm _ _ fun w => ?_
  obtain ⟨z,rfl⟩ := p.surjective w
  rw [p.symm_apply_apply]
  change a (u ∘ s) (z ∘ s) * b (z ∘ s) (v ∘ s) = _
  rw [ha u z s,hb z v s]

def cut (U V : Obj k d) (a : Matrix (Word d V.rank) (Word d U.rank) k)
    (ha : Invariant a) : Mor U V :=
  ⟨V.e * a * U.e,mul_inv (mul_inv V.inv ha) U.inv,
    by rw [← Matrix.mul_assoc,← Matrix.mul_assoc,V.idem],
    by rw [Matrix.mul_assoc,U.idem]⟩

def raw (a : Matrix (Word d d) (Word d d) k) (ha : Invariant a) :
    Mor (E k d) (E k d) := ⟨a,ha,Matrix.one_mul _,Matrix.mul_one _⟩

lemma assoc (c : Mor W X) (b : Mor V W) (a : Mor U V) :
    after c (after b a) = after (after c b) a :=
  Subtype.ext (Matrix.mul_assoc _ _ _).symm

lemma unit_left (a : Mor U V) : after (ident V) a = a := Subtype.ext a.property.2.1

lemma unit_right (a : Mor U V) : after a (ident U) = a := Subtype.ext a.property.2.2

def three (k : Type) [CommRing k] (p : Pair d d d) : Mor (E k d) (E k d) :=
  after (after (raw (push k p.1) (push_inv _)) (raw (weight k (tag p)) (weight_inv _)))
    (raw (push k p.2)ᵀ (back_inv _))

lemma three_eq (a : Mor (E k d) (E k d)) :
    a = ∑ o : Orbit d d d, a.val o.out.1 o.out.2 • three k o.out := by
  apply Subtype.ext
  rw [Submodule.coe_sum]
  exact expand (show Invariant a.val from a.property.1)

end
end Product279

/-! ## Decomposing the identity on any retract through rank d -/

namespace Product279
open OMA.S_mo_279270 Finset Matrix
open scoped Classical TensorProduct
noncomputable section

variable {k : Type} [CommRing k] {d n m : ℕ}

abbrev Keys (U : Obj k d) := Orbit d U.rank U.rank

def coeff (U : Obj k d) (o : Keys U) := U.e o.out.1 o.out.2

def enter (U : Obj k d) (o : Keys U) : Mor U (E k d) :=
  cut U (E k d) (push k o.out.2)ᵀ (back_inv _)

def leave (U : Obj k d) (o : Keys U) : Mor (E k d) U :=
  cut (E k d) U (push k o.out.1 * weight k (tag o.out)) (mul_inv (push_inv _) (weight_inv _))

lemma through_cut (U : Obj k d) (o : Keys U) :
    (after (leave U o) (enter U o)).val = U.e * through k o.out * U.e := by
  have h (a : Matrix (Word d U.rank) (Word d d) k) (b : Matrix (Word d d) (Word d U.rank) k) :
      U.e * a * (1 : Matrix (Word d d) (Word d d) k) * ((1 : Matrix (Word d d) (Word d d) k) * b * U.e) = U.e * (a*b) * U.e := by
    rw [Matrix.mul_one,Matrix.one_mul]
    simp only [Matrix.mul_assoc]
  exact h (push k o.out.1 * weight k (tag o.out)) (push k o.out.2)ᵀ

lemma frame (U : Obj k d) :
    ident U = ∑ o : Keys U, coeff U o • after (leave U o) (enter U o) := by
  apply Subtype.ext
  rw [Submodule.coe_sum]
  simp only [Submodule.coe_smul_of_tower,through_cut,coeff]
  calc
    _ = U.e * U.e * U.e := by rw [U.idem,U.idem]; rfl
    _ = U.e * (∑ o : Keys U, U.e o.out.1 o.out.2 • through k o.out) * U.e := by
      rw [← expand U.inv]
    _ = _ := by simp only [Matrix.mul_sum,Matrix.sum_mul,Matrix.smul_mul,Matrix.mul_smul]

variable {F G : Strict k d} {H : Contra k d}

def right (G : Strict k d) (H : Contra k d) {U V : Obj k d} :
    Mor U V →ₗ[k] (G.val (H.val V) →ₗ[k] G.val (H.val U)) :=
  G.act.comp H.act

lemma right_unit (G : Strict k d) (H : Contra k d) (U : Obj k d) (y : G.val (H.val U)) :
    right G H (ident U) y = y := by
  rw [right,LinearMap.comp_apply,H.unit,G.unit]

lemma right_comp (G : Strict k d) (H : Contra k d) {U V W : Obj k d}
    (a : Mor V W) (b : Mor U V) (y : G.val (H.val W)) :
    right G H (after a b) y = right G H b (right G H a y) := by
  rw [right,LinearMap.comp_apply,H.comp,G.comp]
  rfl

lemma reconstruct (F : Strict k d) (U : Obj k d) (x : F.val U) :
    (∑ o : Keys U, coeff U o • F.act (leave U o) (F.act (enter U o) x)) = x := by
  have h := F.unit U x
  rw [frame] at h
  simpa only [map_sum,map_smul,LinearMap.sum_apply,LinearMap.smul_apply,F.comp] using h

lemma reconstruct_right (G : Strict k d) (H : Contra k d) (U : Obj k d) (y : G.val (H.val U)) :
    (∑ o : Keys U, coeff U o • right G H (enter U o) (right G H (leave U o) y)) = y := by
  have h := right_unit G H U y
  rw [frame] at h
  simpa only [map_sum,map_smul,LinearMap.sum_apply,LinearMap.smul_apply,right_comp] using h

end
end Product279

/-! ## It suffices to balance the three sparse families -/

namespace Product279
open OMA.S_mo_279270 Finset Matrix
open scoped Classical TensorProduct
noncomputable section

variable {k : Type} [CommRing k] {d n m : ℕ}

variable {F G : Strict k d} {H : Contra k d}
  {Y : Type} [AddCommGroup Y] [Module k Y]

abbrev BasePair (F G : Strict k d) (H : Contra k d) (Y : Type) [AddCommGroup Y] [Module k Y] :=
  F.val (E k d) →ₗ[k] G.val (H.val (E k d)) →ₗ[k] Y

def Moves (F G : Strict k d) (H : Contra k d) (B : BasePair F G H Y)
    (a : Mor (E k d) (E k d)) :=
  ∀ x y, B (F.act a x) y = B x (right G H a y)

lemma move_mul {B : BasePair F G H Y} {a b : Mor (E k d) (E k d)}
    (ha : Moves F G H B a) (hb : Moves F G H B b) : Moves F G H B (after a b) := by
  intro x y
  rw [F.comp,ha,hb,right_comp]

lemma sufficient {B : BasePair F G H Y}
    (basic : ∀ a, Generator a → Moves F G H B a) :
    ∀ a, Moves F G H B a := by
  have triples (p : Pair d d d) : Moves F G H B (three k p) := by
    apply move_mul
    · apply move_mul
      · exact basic _ (Or.inl ⟨_,rfl⟩)
      · exact basic _ (Or.inr (Or.inr ⟨_,rfl⟩))
    · exact basic _ (Or.inr (Or.inl ⟨_,rfl⟩))
  intro a x y
  rw [three_eq a]
  simp only [map_sum,map_smul,LinearMap.sum_apply,LinearMap.smul_apply]
  refine sum_congr rfl fun o _ => ?_
  rw [triples]

def base (F G : Strict k d) (H : Contra k d) : BasePair F G H (Value F G H) :=
  TensorProduct.curry (relations F G H).mkQ

lemma base_moves (F G : Strict k d) (H : Contra k d) :
    ∀ a, Moves F G H (base F G H) a := by
  apply sufficient
  intro a ha x y
  apply sub_eq_zero.mp
  change (relations F G H).mkQ (F.act a x ⊗ₜ[k] y) -
    (relations F G H).mkQ (x ⊗ₜ[k] G.act (H.act a) y) = 0
  rw [← map_sub,Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero]
  exact Submodule.subset_span ⟨a,ha,x,y,rfl⟩

lemma base_lift {B : BasePair F G H Y} (hb : ∀ a, Moves F G H B a) :
    ∃! l : Value F G H →ₗ[k] Y, ∀ x y, l (base F G H x y) = B x y := by
  have le : relations F G H ≤ LinearMap.ker (TensorProduct.lift B) := by
    apply Submodule.span_le.mpr
    rintro t ⟨a,ha,x,y,rfl⟩
    rw [SetLike.mem_coe,LinearMap.mem_ker,map_sub,TensorProduct.lift.tmul,TensorProduct.lift.tmul]
    exact sub_eq_zero.mpr (hb a _ _)
  let l := (relations F G H).liftQ (TensorProduct.lift B) le
  have eq (x y) : l (base F G H x y) = B x y := by
    rw [base,TensorProduct.curry_apply]
    exact TensorProduct.lift.tmul _ _
  refine ⟨l,eq,?_⟩
  intro f hf
  have e : f.comp (relations F G H).mkQ = l.comp (relations F G H).mkQ :=
    TensorProduct.ext' fun x y => (hf x y).trans (eq x y).symm
  refine LinearMap.ext fun z => ?_
  obtain ⟨t,rfl⟩ := (relations F G H).mkQ_surjective z
  exact DFunLike.congr_fun e t

end
end Product279

/-! ## Extending a balanced pair out of the free object -/

namespace Product279
open OMA.S_mo_279270 Finset Matrix
open scoped Classical TensorProduct
noncomputable section

variable {k : Type} [CommRing k] {d n m : ℕ}

variable {F G : Strict k d} {H : Contra k d}
  {Y : Type} [AddCommGroup Y] [Module k Y]

abbrev Family (F G : Strict k d) (H : Contra k d) (Y : Type) [AddCommGroup Y] [Module k Y] :=
  ∀ U, F.val U →ₗ[k] G.val (H.val U) →ₗ[k] Y

def Balanced (F G : Strict k d) (H : Contra k d) (t : Family F G H Y) :=
  ∀ {U V} (a : Mor U V) x y, t V (F.act a x) y = t U x (right G H a y)

def spread (F G : Strict k d) (H : Contra k d) (B : BasePair F G H Y) : Family F G H Y :=
  fun U => ∑ o : Keys U, coeff U o •
    ((B.comp (F.act (enter U o))).compl₂ (right G H (leave U o)))

lemma spread_apply (B : BasePair F G H Y) (U : Obj k d) (x : F.val U) (y : G.val (H.val U)) :
    spread F G H B U x y = ∑ o : Keys U, coeff U o •
        B (F.act (enter U o) x) (right G H (leave U o) y) := by
  simp only [spread,LinearMap.sum_apply,LinearMap.smul_apply]
  rfl

variable {B : BasePair F G H Y}

lemma bridge (h : ∀ a, Moves F G H B a)
    {U : Obj k d} (a : Mor U (E k d)) (x : F.val U) (y : G.val (H.val (E k d))) :
    B (F.act a x) y = spread F G H B U x (right G H a y) := by
  rw [spread_apply]
  conv_lhs => rw [← reconstruct F U x]
  simp only [map_sum,map_smul,LinearMap.sum_apply,LinearMap.smul_apply]
  refine sum_congr rfl fun o _ => ?_
  rw [← F.comp,h,right_comp]

lemma spread_base (h : ∀ a, Moves F G H B a) (x : F.val (E k d))
    (y : G.val (H.val (E k d))) :
    spread F G H B (E k d) x y = B x y := by
  have t := bridge h (ident _) x y
  rw [F.unit,right_unit] at t
  exact t.symm

lemma spread_balanced (h : ∀ a, Moves F G H B a) :
    Balanced F G H (spread F G H B) := by
  intro U V a x y
  rw [spread_apply]
  conv_rhs => rw [← reconstruct_right G H V y]
  simp only [map_sum,map_smul]
  refine sum_congr rfl fun o _ => ?_
  rw [← F.comp,bridge h,right_comp]

lemma determined {t : Family F G H Y} (h : Balanced F G H t)
    (U : Obj k d) (x : F.val U) (y : G.val (H.val U)) :
    t U x y = spread F G H (t (E k d)) U x y := by
  rw [spread_apply]
  conv_lhs => rw [← reconstruct F U x]
  simp only [map_sum,map_smul,LinearMap.sum_apply,LinearMap.smul_apply]
  refine sum_congr rfl fun o _ => ?_
  rw [h]

end
end Product279

/-! ## Currying in the second variable and the universal property -/

namespace Product279
open OMA.S_mo_279270 Finset Matrix
open scoped Classical TensorProduct
noncomputable section

variable {k : Type} [CommRing k] {d n m : ℕ}

variable {F G : Strict k d} {H : Contra k d}
  {Y : Type} [AddCommGroup Y] [Module k Y]

def makeCone (F G : Strict k d) (H : Contra k d) (t : Family F G H Y) : Cone F G H Y :=
  fun U V =>
    { toFun f := (t U).compl₂ (G.act f)
      map_add' f g := by
        ext x y
        change t U x (G.act (f+g) y) = t U x (G.act f y) + t U x (G.act g y)
        rw [map_add,LinearMap.add_apply,map_add]
      map_smul' c f := by
        ext x y
        change t U x (G.act (c • f) y) = c • t U x (G.act f y)
        rw [map_smul,LinearMap.smul_apply,map_smul] }

lemma makeCone_good {t : Family F G H Y} (h : Balanced F G H t) :
    Natural F G H (makeCone F G H t) := by
  constructor
  · intro U U' V a f x y
    change t U' (F.act a x) (G.act f y) = t U x (G.act (after (H.act a) f) y)
    rw [h,G.comp]
    rfl
  · intro U V V' a f x y
    change t U x (G.act f (G.act a y)) = t U x (G.act (after f a) y)
    rw [G.comp]

def extract (F G : Strict k d) (H : Contra k d) (u : Cone F G H Y) : Family F G H Y :=
  fun U => u U _ (ident _)

lemma extract_balanced {u : Cone F G H Y} (h : Natural F G H u) :
    Balanced F G H (extract F G H u) := by
  intro U V a x y
  have s := h.1 U V _ a (ident _) x y
  have t := h.2 U _ _ (H.act a) (ident _) x y
  rw [unit_right] at s
  rw [unit_left] at t
  exact s.trans t.symm

lemma recover {u : Cone F G H Y} (h : Natural F G H u)
    (U V : Obj k d) (f : Mor V (H.val U)) (x : F.val U) (y : G.val V) :
    u U V f x y =
      spread F G H (extract F G H u (E k d)) U x (G.act f y) := by
  rw [← determined (extract_balanced h)]
  have s := h.2 U _ _ f (ident _) x y
  rw [unit_left] at s
  exact s.symm

def canonical (F G : Strict k d) (H : Contra k d) :=
  makeCone F G H (spread F G H (base F G H))

lemma normal (F G : Strict k d) (H : Contra k d) (x : F.val (E k d))
    (y : G.val (H.val (E k d))) :
    canonical F G H (E k d) (H.val (E k d)) (ident _) x y =
      (relations F G H).mkQ (x ⊗ₜ[k] y) := by
  change spread F G H (base F G H) _ x (G.act (ident _) y) = _
  rw [G.unit,spread_base (base_moves F G H)]
  rfl

lemma universal {u : Cone F G H Y} (h : Natural F G H u) :
    ∃! l : Value F G H →ₗ[k] Y, ∀ U V f x y, l (canonical F G H U V f x y) = u U V f x y := by
  have move : ∀ a, Moves F G H (extract F G H u (E k d)) a :=
    fun a => extract_balanced h a
  obtain ⟨l,hl,unique⟩ := base_lift move
  refine ⟨l,?_,?_⟩
  · intro U V f x y
    change l (spread F G H (base F G H) U x (G.act f y)) = _
    rw [recover h,spread_apply,spread_apply]
    simp only [map_sum,map_smul,hl]
  · intro l' hl'
    apply unique
    intro x y
    have t := hl' (E k d) (H.val (E k d)) (ident _) x y
    rw [normal] at t
    exact t

end
end Product279

/-! ## The action of a change of parameter on the quotient -/

namespace Product279
open OMA.S_mo_279270 Finset Matrix
open scoped Classical TensorProduct
noncomputable section

variable {k : Type} [CommRing k] {d n m : ℕ}

variable {H J : Contra k d} (F G : Strict k d)

def newPair (s : changes H J) : BasePair F G H (Value F G J) :=
  (base F G J).compl₂ (G.act (s.val (E k d)))

lemma newPair_moves (s : changes H J) (a : Mor (E k d) (E k d)) :
    Moves F G H (newPair F G s) a := by
  intro x y
  change base F G J (F.act a x) (G.act (s.val _) y) =
    base F G J x (G.act (s.val _) (G.act (H.act a) y))
  rw [base_moves]
  change base F G J x (G.act (J.act a) (G.act (s.val _) y)) = _
  rw [← G.comp,← G.comp,s.property _ _ a]

def induced (s : changes H J) : Value F G H →ₗ[k] Value F G J :=
  Classical.choose (base_lift (newPair_moves F G s)).exists

lemma induced_apply (s : changes H J) (x : F.val (E k d)) (y : G.val (H.val (E k d))) :
    induced F G s (base F G H x y) = base F G J x (G.act (s.val (E k d)) y) :=
  Classical.choose_spec (base_lift (newPair_moves F G s)).exists x y

lemma on_tensors {Y : Type} [AddCommGroup Y] [Module k Y]
    {a b : Value F G H →ₗ[k] Y} (h : ∀ x y, a (base F G H x y) = b (base F G H x y)) :
    a = b := by
  have e : a.comp (relations F G H).mkQ = b.comp (relations F G H).mkQ :=
    TensorProduct.ext' h
  refine LinearMap.ext fun z => ?_
  obtain ⟨t,rfl⟩ := (relations F G H).mkQ_surjective z
  exact DFunLike.congr_fun e t

def act (H J : Contra k d) :
    changes H J →ₗ[k] (Value F G H →ₗ[k] Value F G J) where
  toFun s := induced F G s
  map_add' s t := by
    apply on_tensors
    intro x y
    rw [LinearMap.add_apply,induced_apply,induced_apply,induced_apply]
    simp
  map_smul' c s := by
    apply on_tensors
    intro x y
    rw [LinearMap.smul_apply,induced_apply,induced_apply]
    simp

lemma action : Action F G := by
  refine ⟨act F G,fun _ _ s x y => induced_apply F G s x y,?_,?_⟩
  · intro P s hs
    apply on_tensors
    intro x y
    change induced F G s _ = _
    rw [induced_apply,hs,G.unit,LinearMap.id_apply]
  · intro P Q R s t u hu
    apply on_tensors
    intro x y
    change induced F G u _ = induced F G t (induced F G s _)
    rw [induced_apply,induced_apply,induced_apply,hu,G.comp]

end
end Product279

open OMA.S_mo_279270 Product279

theorem OMA.solution : type_of% @OMA.S_mo_279270.main := by
  intro k _ d F G
  refine ⟨?_,action F G⟩
  intro H
  refine ⟨canonical F G H,makeCone_good (spread_balanced (base_moves F G H)),normal F G H,?_⟩
  intro Y _ _ u h
  exact universal h
