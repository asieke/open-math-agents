import OMAStatements.S_mo_142304

/-!
# Computing Kelly tensor products by adjoining kernel lifts

Source: https://mathoverflow.net/questions/142304 by Martin Brandenburg.
The input description via separately left exact presheaves is as in the
question and §2.3 of D. Schäppi, Ind-abelian categories and quasi-coherent
sheaves. Compare Lemma 6.5 there. The following argument does not require
the individual categories to be ind-abelian.

Use raw terms in the names of the presentation. Besides linear operations,
allow formal preimages under the specified kernel inclusions. A derivation
of an equation both certifies that its two sides are defined and identifies
them. Quotienting the defined terms yields another left exact presheaf.
The map back to the given object is an isomorphism. The existence of the
inverse uses the universal property of the presentation, while its action
on terms follows by induction on derivations, using uniqueness at a lift.

Every such derivation can be flattened into a larger finite linear
presentation. A lift simply needs one new variable and an equation in
the forward direction. Existence is witnessed by the lifted element in
the presented object itself. Its image under any natural transformation
is uniquely specified by that equation.

Given a finite diagram, first include the images of the original
generators along all arrows. This suffices because morphisms agree if
they agree on the original generators, even for diagrams with cycles.
Map the enlarged finite presentations into the colimit and identify
equal labels. An assignment respecting these finitely many equations
defines a cocone and so factors uniquely as required.
-/

open CategoryTheory OMA.S_mo_142304
namespace KellyProof
noncomputable section
universe u
variable {I : Type u} [SmallCategory I] [Preadditive I]
  {K : Set (Test I)} {M N L : Obj K} {P : Input K} {i j : I}

/-- The chosen inverse is only read on the specified kernel. -/
lemma inv_eq (e : K) (x : M.F e.val.b) (h : M.act e.val.r x = M.z e.val.c) :
    M.act e.val.q (M.inv e x) = x := by
  rw [Obj.inv, dif_pos h]
  exact (M.lift e x h).choose_spec

lemma sound (d : Presents P M) {x y : Term P i} (h : Der P x y) : ev d x = ev d y := by
  induction h with
  | sym _ ih => exact ih.symm
  | tr _ _ h g => exact h.trans g
  | mono e _ _ _ _ _ h => exact M.mono e (by simpa [ev] using h)
  | solve e _ _ _ h => simp only [ev] at h ⊢; exact inv_eq e _ h
  | row0 _ h => exact d.valid _ h
  | rowA _ _ _ h => exact d.valid _ h
  | rowF _ _ _ h => exact d.valid _ h
  | _ => simp_all only [ev, Obj.unit, Obj.assoc, Obj.one, Obj.comp,
      Obj.zeroMap, Obj.sumMap, Obj.mapZero, Obj.mapSum, Obj.kill] <;> apply Obj.comm

abbrev Good (P : Input K) (i : I) := {t : Term P i // Der P t t}
def rel (P : Input K) (i : I) : Setoid (Good P i) where
  r x y := Der P x.val y.val
  iseqv := ⟨fun x => x.property, fun h => Der.sym h, fun h g => Der.tr h g⟩

abbrev Q (P : Input K) (i : I) := Quotient (rel P i)
def rep (x : Q P i) : Term P i := x.out.val
lemma ok (x : Q P i) : Der P (rep x) (rep x) := x.out.property
def cls (t : Term P i) (h : Der P t t) : Q P i := Quotient.mk (rel P i) ⟨t,h⟩
lemma beta (t : Term P i) (h : Der P t t) : Der P (rep (cls t h)) t := by
  exact Quotient.exact (s := rel P i) (Quotient.out_eq (cls t h))
lemma same {x y : Q P i} : x = y ↔ Der P (rep x) (rep y) := by
  refine ⟨fun e => e ▸ ok x, fun h => ?_⟩
  calc
    x = Quotient.mk (rel P i) x.out := (Quotient.out_eq x).symm
    _ = Quotient.mk (rel P i) y.out := Quotient.sound h
    _ = y := Quotient.out_eq y

def zz (P : Input K) (i : I) : Q P i := cls (.zero i) (.zero i)
def aa (x y : Q P i) : Q P i := cls (.plus (rep x) (rep y)) (.add (ok x) (ok y))
def ff (f : i ⟶ j) (x : Q P i) : Q P j := cls (.act f (rep x)) (.act f (ok x))

lemma bz (P : Input K) (i : I) : Der P (rep (zz P i)) (.zero i) := beta _ _
lemma ba (x y : Q P i) : Der P (rep (aa x y)) (.plus (rep x) (rep y)) := beta _ _
lemma bf (f : i ⟶ j) (x : Q P i) : Der P (rep (ff f x)) (.act f (rep x)) := beta _ _
end
end KellyProof

open CategoryTheory OMA.S_mo_142304
namespace KellyProof
noncomputable section
universe u
variable {I : Type u} [SmallCategory I] [Preadditive I]
  {K : Set (Test I)} {M N L : Obj K} {P : Input K} {i j : I}

/-- The syntax modulo the finitary rules satisfies the original kernel
conditions, including existence of every required lifted section. -/
def termObject (P : Input K) : Obj K where
  F := Q P
  z := zz P
  add := aa
  act := ff
  unit {i} x := same.mpr ((ba _ _).tr ((Der.add (ok x) (bz P i)).tr (.unit (ok x))))
  comm x y := same.mpr ((ba x y).tr ((Der.comm (ok x) (ok y)).tr (ba y x).sym))
  assoc x y w := by
    apply same.mpr
    exact (ba _ _).tr ((Der.add (ba x y) (ok w)).tr
      ((Der.assoc (ok x) (ok y) (ok w)).tr
        ((Der.add (ok x) (ba y w).sym).tr (ba _ _).sym)))
  one x := same.mpr ((bf _ x).tr (.one (ok x)))
  comp f g x := same.mpr ((bf _ x).tr ((Der.comp f g (ok x)).tr
    ((Der.act g (bf f x).sym).tr (bf _ _).sym)))
  zeroMap x := same.mpr ((bf _ x).tr ((Der.zeroMap (ok x)).tr (bz _ _).sym))
  sumMap f g x := same.mpr ((bf _ x).tr ((Der.sumMap f g (ok x)).tr
    ((Der.add (bf f x).sym (bf g x).sym).tr (ba _ _).sym)))
  mapZero f := same.mpr ((bf f _).tr ((Der.act f (bz _ _)).tr
    ((Der.mapZero f).tr (bz _ _).sym)))
  mapSum f x y := same.mpr ((bf f _).tr ((Der.act f (ba x y)).tr
    ((Der.mapSum f (ok x) (ok y)).tr ((Der.add (bf f x).sym (bf f y).sym).tr (ba _ _).sym))))
  mono e := by
    intro x y h
    exact same.mpr (.mono e (ok x) (ok y)
      ((bf _ x).sym.tr ((same.mp h).tr (bf _ y))))
  kill e x := same.mpr ((bf _ _).tr ((Der.act _ (bf _ _)).tr
    ((Der.kill e (ok x)).tr (bz _ _).sym)))
  lift e x h := by
    have hx := (bf _ x).sym.tr ((same.mp h).tr (bz _ _))
    let y := cls _ (Der.back e (ok x) hx)
    refine ⟨y, same.mpr ?_⟩
    exact (bf _ y).tr ((Der.act _ (beta _ (Der.back e (ok x) hx))).tr
      (Der.solve e (ok x) hx))

def realize (d : Presents P M) : Hom (termObject P) M where
  app _ x := ev d (rep (P := P) x)
  zero i := sound d (bz P i)
  plus x y := sound d (ba (P := P) x y)
  nat f x := sound d (bf (P := P) f x)

/-- Assign a term to each generator and any default outside the support. -/
def initial (P : Input K) : ∀ i, P.V i → Q P i := by
  classical
  exact fun i x => if h : (⟨i,x⟩ : Σ i, P.V i) ∈ P.G then
    cls _ (Der.gen x h) else zz P i

lemma init_ok {x : P.V i} (h : (⟨i,x⟩ : Σ i, P.V i) ∈ P.G) :
    Der P (rep (P := P) (i := i) (initial P i x)) (.var x) := by
  rw [initial, dif_pos h]
  exact beta _ _

lemma init_rows (P : Input K) (r : Equation P.V) (h : r ∈ P.R) : r.holds (M := termObject P) (initial P) := by
  have hh := P.useRows r h
  cases r with
  | @zero i x =>
    change (initial P i x : Q P i) = zz P i
    exact same.mpr ((init_ok hh).tr ((Der.row0 x h).tr (bz _ _).sym))
  | plus x y z =>
    simp only [Equation.uses] at hh
    apply (same (P := P)).mpr
    exact (init_ok hh.2.2).tr ((Der.rowA x y z h).tr
      ((Der.add (init_ok hh.1).sym (init_ok hh.2.1).sym).tr (ba _ _).sym))
  | act f x y =>
    simp only [Equation.uses] at hh
    apply (same (P := P)).mpr
    exact (init_ok hh.2).tr ((Der.rowF f x y h).tr ((Der.act f (init_ok hh.1).sym).tr (bf _ _).sym))
end
end KellyProof

open CategoryTheory OMA.S_mo_142304
namespace KellyProof
noncomputable section
universe u
variable {I : Type u} [SmallCategory I] [Preadditive I]
  {K : Set (Test I)} {M N L : Obj K} {P : Input K} {i j : I}

def ident (M : Obj K) : Hom M M where
  app _ x := x
  zero _ := rfl
  plus _ _ := rfl
  nat _ _ := rfl

def chain (f : Hom M N) (g : Hom N L) : Hom M L where
  app i x := g.app i (f.app i x)
  zero i := by rw [f.zero, g.zero]
  plus x y := by rw [f.plus, g.plus]
  nat t x := by rw [f.nat, g.nat]

lemma respects (f : Hom M N) (r : Row M) : r.holds f.app := by
  cases r with
  | zero i => exact f.zero i
  | plus x y => exact f.plus x y
  | act t x => exact f.nat t x

lemma ext_on (P : Presentation M) {f g : Hom M N} (h : Agree P.G f.app g.app) : f = g :=
  (P.universal N g.app (fun r _ => respects g r)).unique h (fun _ _ _ => rfl)

section Readback
variable (d : Presents P M) (f : Hom M (termObject P))

def Reads (t : Term P i) : Prop := Der P (rep (P := P) (i := i) (f.app i (ev d t))) t

lemma read_z (i : I) : Reads d f (.zero i) := by
  unfold Reads
  rw [ev, f.zero]
  exact bz P i

lemma read_a {x y : Term P i} (hx : Reads d f x) (hy : Reads d f y) : Reads d f (.plus x y) := by
  unfold Reads
  rw [ev, f.plus]
  exact (ba _ _).tr (.add hx hy)

lemma read_f (t : i ⟶ j) {x : Term P i} (hx : Reads d f x) : Reads d f (.act t x) := by
  unfold Reads
  rw [ev, f.nat]
  exact (bf _ _).tr (.act _ hx)

lemma read_b (e : K) {x : Term P e.val.b} (hx : Reads d f x) (dx : Der P x x)
    (he : Der P (.act e.val.r x) (.zero e.val.c)) : Reads d f (.back e x) := by
  have hk : M.act e.val.r (ev d x) = M.z e.val.c := sound d he
  have ha : M.act e.val.q (ev d (.back e x)) = ev d x := inv_eq e _ hk
  let a : Q P e.val.a := f.app _ (ev d (.back e x))
  have hb : ff e.val.q a = f.app _ (ev d x) := by
    exact (f.nat e.val.q _).symm.trans (congrArg (f.app _) ha)
  have hu : Der P (.act e.val.q (rep a)) x := by
    have h := (bf e.val.q a).sym
    rw [hb] at h
    exact h.tr hx
  exact Der.mono e (ok a) (Der.back e dx he) (hu.tr (Der.solve e dx he).sym)

def Assigned : Prop :=
  ∀ i x, (⟨i,x⟩ : Σ i, P.V i) ∈ P.G → f.app i (d.name i x) = initial P i x

lemma read_var (hf : Assigned d f) {x : P.V i}
    (hx : (⟨i,x⟩ : Σ i, P.V i) ∈ P.G) : Reads d f (.var x) := by
  unfold Reads
  rw [ev, hf i x hx]
  exact init_ok hx

lemma read_all (hf : Assigned d f) {x y : Term P i}
    (h : Der P x y) : Reads d f x := by
  induction h with
  | gen x hx => exact read_var d f hf hx
  | zero i => exact read_z d f i
  | sym h ih =>
    unfold Reads at ih ⊢
    rw [← sound d h]
    exact ih.tr h
  | tr _ _ ih _ => exact ih
  | add _ _ hx hy => exact read_a d f hx hy
  | act t _ hx => exact read_f d f t hx
  | row0 i h => exact read_var d f hf (P.useRows _ h)
  | rowA x y z h =>
    have hr := P.useRows _ h
    simp only [Equation.uses] at hr
    exact read_var d f hf hr.2.2
  | rowF t x y h =>
    have hr := P.useRows _ h
    simp only [Equation.uses] at hr
    exact read_var d f hf hr.2
  | unit _ hx => exact read_a d f hx (read_z d f _)
  | comm _ _ hx hy => exact read_a d f hx hy
  | assoc _ _ _ hx hy hw => exact read_a d f (read_a d f hx hy) hw
  | one _ hx => exact read_f d f _ hx
  | comp _ _ _ hx => exact read_f d f _ hx
  | zeroMap _ hx => exact read_f d f _ hx
  | sumMap _ _ _ hx => exact read_f d f _ hx
  | mapZero _ => exact read_f d f _ (read_z d f _)
  | mapSum _ _ _ hx hy => exact read_f d f _ (read_a d f hx hy)
  | mono _ _ _ _ hx _ _ => exact hx
  | kill _ _ hx => exact read_f d f _ (read_f d f _ hx)
  | back e dx h hx _ => exact read_b d f e hx dx h
  | solve e dx h hx _ => exact read_f d f _ (read_b d f e hx dx h)

end Readback

lemma describe (d : Presents P M) : Sections d := by
  obtain ⟨g, hg, _⟩ := d.universal (termObject P) (initial P) (init_rows P)
  have h : chain g (realize d) = ident M := by
    apply (d.universal M d.name d.valid).unique
    · intro i x hx
      change ev d (rep (P := P) (i := i) (g.app i (d.name i x))) = d.name i x
      rw [hg i x hx]
      exact sound d (init_ok hx)
    · intro _ _ _
      rfl
  constructor
  · intro i x
    let t : Q P i := g.app i x
    exact ⟨rep t, ok t, congrArg (fun u => u.app i x) h⟩
  intro i x y hx hy
  refine ⟨sound d, fun he => ?_⟩
  have hu := read_all d g hg hx
  unfold Reads at hu
  rw [he] at hu
  exact hu.sym.tr (read_all d g hg hy)
end
end KellyProof

open CategoryTheory OMA.S_mo_142304
namespace KellyProof
noncomputable section
universe u
variable {I : Type u} [SmallCategory I] [Preadditive I]
  {K : Set (Test I)} {M N L : Obj K} {P : Presentation M} {i j : I}

/-- Interpret an internal presentation as an ordinary table. -/
def entry : Row M → Equation M.F
  | .zero i => .zero (M.z i)
  | .plus x y => .plus x y (M.add x y)
  | .act f x => .act f x (M.act f x)

def display (P : Presentation M) : Input K where
  V := M.F
  G := P.G
  R := entry '' P.R
  fg := P.fg
  fr := P.fr.image _
  useRows _ h := by
    obtain ⟨r,hr,rfl⟩ := h
    have := P.useRows _ hr
    cases r <;> exact this

def interpret (P : Presentation M) : Presents (display P) M where
  name _ x := x
  valid _ h := by
    obtain ⟨r,_,rfl⟩ := h
    cases r <;> rfl
  universal N a ha := by
    refine P.universal N a ?_
    intro r hr
    have := ha _ ⟨r,hr,rfl⟩
    cases r <;> exact this

/-- Name an additional value and impose one linear relation. It is
enough that the row uniquely determines that value given the old ones. -/
lemma extendOne (A : Presentation M) (x : M.F i) (r : Row M)
    (hr : r.uses (insert (⟨i,x⟩ : Σ i, M.F i) A.G))
    (det : ∀ (N : Obj K) (a : Assign M N) (f : Hom M N),
      Agree A.G f.app a → r.holds a → f.app i x = a i x) :
    ∃ B : Presentation M, A.G ⊆ B.G ∧ (⟨i,x⟩ : Σ i, M.F i) ∈ B.G := by
  refine ⟨⟨insert ⟨i,x⟩ A.G, insert r A.R, A.fg.insert _, A.fr.insert _, ?_, ?_⟩,
    Set.subset_insert _ _, Set.mem_insert _ _⟩
  · intro s hs
    rcases hs with h|h
    · exact h.symm ▸ hr
    have := A.useRows _ h
    cases s <;> simp only [Row.uses] at this ⊢ <;>
      simp only [Set.mem_insert_iff] <;> tauto
  · intro N a ha
    obtain ⟨f,hf,hu⟩ := A.universal N a (fun s hs => ha _ (Set.mem_insert_of_mem _ hs))
    refine ⟨f, ?_, fun g hg => hu g (fun j y hy => hg j y (Set.mem_insert_of_mem _ hy))⟩
    intro j y hy
    rcases hy with h|h
    · cases h
      exact det N a f hf (ha _ (Set.mem_insert _ _))
    · exact hf _ _ h

def Can (P : Presentation M) {i} (x : M.F i) : Prop :=
  ∀ A : Presentation M, P.G ⊆ A.G →
    ∃ B : Presentation M, A.G ⊆ B.G ∧ (⟨i,x⟩ : Σ i, M.F i) ∈ B.G

lemma can_old {x : M.F i} (h : (⟨i,x⟩ : Σ i, M.F i) ∈ P.G) : Can P x :=
  fun A hA => ⟨A, Set.Subset.rfl, hA h⟩

lemma can_z (P : Presentation M) (i : I) : Can P (M.z i) := by
  intro A _
  apply extendOne A _ (.zero i) (Set.mem_insert _ _)
  intro N a f _ he
  exact (f.zero _).trans (Eq.symm he)

lemma can_a {x y : M.F i} (hx : Can P x) (hy : Can P y) : Can P (M.add x y) := by
  intro A hA
  obtain ⟨B,hab,hb⟩ := hx A hA
  obtain ⟨C,hbc,hc⟩ := hy B (hA.trans hab)
  have hnew := extendOne C (M.add x y) (.plus x y)
    ⟨Set.mem_insert_of_mem _ (hbc hb), Set.mem_insert_of_mem _ hc, Set.mem_insert _ _⟩
    (by
      intro N a f ha he
      rw [f.plus, ha _ _ (hbc hb), ha _ _ hc]
      exact Eq.symm he)
  obtain ⟨D,hcd,hd⟩ := hnew
  exact ⟨D, hab.trans (hbc.trans hcd), hd⟩

lemma can_f (t : i ⟶ j) {x : M.F i} (hx : Can P x) : Can P (M.act t x) := by
  intro A hA
  obtain ⟨B,hab,hb⟩ := hx A hA
  obtain ⟨C,hbc,hc⟩ := extendOne B (M.act t x) (.act t x)
    ⟨Set.mem_insert_of_mem _ hb, Set.mem_insert _ _⟩ (by
      intro N a f ha he
      rw [f.nat, ha _ _ hb]
      exact Eq.symm he)
  exact ⟨C, hab.trans hbc, hc⟩

lemma can_b (e : K) {x : M.F e.val.b} (hx : Can P x)
    (he : M.act e.val.r x = M.z e.val.c) : Can P (M.inv e x) := by
  intro A hA
  obtain ⟨B,hab,hb⟩ := hx A hA
  have hz := inv_eq e x he
  obtain ⟨C,hbc,hc⟩ := extendOne B (M.inv e x) (.act e.val.q (M.inv e x))
    ⟨Set.mem_insert _ _, Set.mem_insert_of_mem _ (by rw [hz]; exact hb)⟩ (by
      intro N a f ha h
      apply N.mono e
      rw [← f.nat, ← show a _ (M.act e.val.q (M.inv e x)) = _ from h, hz]
      exact ha _ _ hb)
  exact ⟨C, hab.trans hbc, hc⟩
end
end KellyProof

open CategoryTheory OMA.S_mo_142304
namespace KellyProof
noncomputable section
universe u
variable {I : Type u} [SmallCategory I] [Preadditive I]
  {K : Set (Test I)} {M N L : Obj K} {P : Presentation M} {i j : I}

/-- The proof of a term is also a recipe for extending the presentation.
In particular back-terms only require one equation in the forward direction. -/
lemma can_term {S : Input K} (d : Presents S M)
    (gen : ∀ i x, (⟨i,x⟩ : Σ i, S.V i) ∈ S.G → Can P (d.name i x))
    {x y : Term S i} (h : Der S x y) : Can P (ev d x) := by
  induction h with
  | gen x hx => exact gen _ x hx
  | zero i => exact can_z P i
  | sym h ih => rw [← sound d h]; exact ih
  | tr _ _ ih _ => exact ih
  | add _ _ hx hy => exact can_a hx hy
  | act t _ hx => exact can_f t hx
  | row0 x h => exact gen _ x (S.useRows _ h)
  | rowA x y z h =>
    have hr := S.useRows _ h
    simp only [Equation.uses] at hr
    exact gen _ z hr.2.2
  | rowF t x y h =>
    have hr := S.useRows _ h
    simp only [Equation.uses] at hr
    exact gen _ y hr.2
  | unit _ hx => exact can_a hx (can_z P _)
  | comm _ _ hx hy => exact can_a hx hy
  | assoc _ _ _ hx hy hw => exact can_a (can_a hx hy) hw
  | one _ hx => exact can_f _ hx
  | comp _ _ _ hx => exact can_f _ hx
  | zeroMap _ hx => exact can_f _ hx
  | sumMap _ _ _ hx => exact can_f _ hx
  | mapZero _ => exact can_f _ (can_z P _)
  | mapSum _ _ _ hx hy => exact can_f _ (can_a hx hy)
  | mono _ _ _ _ hx _ _ => exact hx
  | kill _ _ hx => exact can_f _ (can_f _ hx)
  | back e _ h hx _ => exact can_b e hx (sound d h)
  | solve e _ h hx _ => exact can_f _ (can_b e hx (sound d h))

lemma enlarge (P : Presentation M) (G : Names M) (hg : G.Finite) :
    ∃ B : Presentation M, P.G ⊆ B.G ∧ G ⊆ B.G := by
  induction G, hg using Set.Finite.induction_on with
  | empty => exact ⟨P, Set.Subset.rfl, Set.empty_subset _⟩
  | @insert p s _ _ ih =>
    obtain ⟨i,x⟩ := p
    obtain ⟨t,ht,he⟩ := (describe (interpret P)).1 i x
    obtain ⟨A,ha,hs⟩ := ih
    have hx := can_term (P := P) (interpret P) (fun _ _ hg => can_old hg) ht
    rw [he] at hx
    obtain ⟨B,hb,hm⟩ := hx A ha
    exact ⟨B,ha.trans hb, Set.insert_subset hm (hs.trans hb)⟩

lemma present_pure (h : Pure M) : Nonempty (Presentation M) := by
  obtain ⟨i,x,h⟩ := h
  refine ⟨⟨{⟨i,x⟩}, ∅, Set.finite_singleton _, Set.finite_empty, by simp, ?_⟩⟩
  intro N a _
  obtain ⟨f,hf,hu⟩ := h N (a i x)
  refine ⟨f, ?_, fun g hg => hu g (hg i x rfl)⟩
  intro j y hy
  change Sigma.mk j y = (⟨i,x⟩ : Σ i, M.F i) at hy
  cases hy
  exact hf

def push (f : Hom M N) : Row M → Row N
  | .zero i => .zero i
  | .plus x y => .plus (f.app _ x) (f.app _ y)
  | .act g x => .act g (f.app _ x)

def send (f : Hom M N) (x : Σ i, M.F i) : Σ i, N.F i := ⟨x.1,f.app _ x.2⟩

lemma push_uses {f : Hom M N} {G : Names M} {H : Names N} {r : Row M}
    (hf : Set.MapsTo (send f) G H) (hr : r.uses G) : (push f r).uses H := by
  cases r with
  | zero i =>
    have := hf hr
    simpa [push, send, Row.uses, f.zero] using this
  | plus x y =>
    simp only [Row.uses] at hr
    have := hf hr.2.2
    exact ⟨hf hr.1,hf hr.2.1, by simpa [send, f.plus] using this⟩
  | act g x =>
    simp only [Row.uses] at hr
    have := hf hr.2
    exact ⟨hf hr.1, by simpa [send, f.nat] using this⟩

lemma push_holds {f : Hom M N} {r : Row M} {a : Assign N L}
    (h : (push f r).holds a) : r.holds (N := L) (fun i x => a i (f.app i x)) := by
  cases r <;> simpa [push, Row.holds, f.zero, f.plus, f.nat] using h
end
end KellyProof

open CategoryTheory OMA.S_mo_142304
namespace KellyProof
noncomputable section
universe u
variable {I : Type u} [SmallCategory I] [Preadditive I]
  {K : Set (Test I)} {M N L : Obj K} {P : Presentation M} {i j : I}

/-- To encode an arrow it suffices to include the images of the original
source generators in the target list. There is no iteration around cycles. -/
lemma enlargeDiagram (D : Diagram K) (A : ∀ j, Presentation (D.obj j)) :
    ∃ B : ∀ j, Presentation (D.obj j),
      (∀ j, (A j).G ⊆ (B j).G) ∧
      ∀ a, Set.MapsTo (send (D.arr a)) (A (D.src a)).G (B (D.dst a)).G := by
  classical
  let := D.arrows
  let target (j : D.J) (a : {a // D.dst a = j}) :
      Hom (D.obj (D.src a.val)) (D.obj j) := Eq.ndrec (motive := fun j => Hom (D.obj (D.src a.val)) (D.obj j)) (D.arr a.val) a.property
  let S (j : D.J) : Names (D.obj j) :=
    ⋃ a : {a // D.dst a = j}, send (target j a) '' (A (D.src a.val)).G
  have hs (j) : (S j).Finite :=
    Set.finite_iUnion fun a => (A _).fg.image _
  choose B hb hb' using fun j => enlarge (A j) (S j) (hs j)
  refine ⟨B,hb,?_⟩
  intro a x hx
  apply hb'
  refine Set.mem_iUnion.mpr ⟨⟨a,rfl⟩, x, hx, ?_⟩
  rfl

lemma present_colim (D : Diagram K) (C : Cone D M) (hc : Colim C)
    (p : ∀ j, Nonempty (Presentation (D.obj j))) : Nonempty (Presentation M) := by
  classical
  let := D.vertices
  let A := fun j => Classical.choice (p j)
  obtain ⟨B,hb,hm⟩ := enlargeDiagram D A
  let G : Names M := ⋃ j, send (C.leg j) '' (B j).G
  let R : Set (Row M) := ⋃ j, push (C.leg j) '' (B j).R
  have inc (j) : Set.MapsTo (send (C.leg j)) (B j).G G :=
    fun x hx => Set.mem_iUnion.mpr ⟨j, x, hx, rfl⟩
  refine ⟨⟨G,R,Set.finite_iUnion (fun j => (B j).fg.image _),
    Set.finite_iUnion (fun j => (B j).fr.image _), ?_, ?_⟩⟩
  · intro r hr
    obtain ⟨j,t,ht,rfl⟩ := Set.mem_iUnion.mp hr
    exact push_uses (inc j) ((B j).useRows _ ht)
  intro N a ha
  let b (j) : Assign (D.obj j) N := fun i x => a i ((C.leg j).app i x)
  have hrow (j) (r) (hr : r ∈ (B j).R) : r.holds (b j) :=
    push_holds (f := C.leg j) (a := a) (ha _ (Set.mem_iUnion.mpr ⟨j,r,hr,rfl⟩))
  choose g hg using fun j => ((B j).universal N (b j) (hrow j)).exists
  have compat (t) : chain (D.arr t) (g (D.dst t)) = g (D.src t) := by
    apply ext_on (A (D.src t))
    intro i x hx
    change (g (D.dst t)).app i ((D.arr t).app i x) = _
    rw [hg _ _ _ (hm t hx), hg _ _ _ (hb _ hx)]
    simp only [b, C.glue]
  let cone : Cone D N :=
    ⟨g, fun t i x => congrArg (fun f => f.app i x) (compat t)⟩
  obtain ⟨f,hf,hu⟩ := hc N cone
  refine ⟨f, ?_, ?_⟩
  · intro i x hx
    obtain ⟨j,⟨k,y⟩,hy,he⟩ := Set.mem_iUnion.mp hx
    change (⟨k,(C.leg j).app k y⟩ : Σ i, M.F i) = ⟨i,x⟩ at he
    cases he
    exact (hf j _ y).trans (hg j _ y hy)
  · intro f' hf'
    apply hu
    intro j i x
    have e : chain (C.leg j) f' = g j := by
      apply ext_on (B j)
      intro l y hy
      exact (hf' l _ (inc j hy)).trans (hg j l y hy).symm
    exact congrArg (fun k => k.app i x) e

lemma presented (h : Kelly M) : Nonempty (Presentation M) :=
  h (fun X => Nonempty (Presentation X)) (fun _ => present_pure)
    (fun D _ C => present_colim D C)
end
end KellyProof

theorem OMA.solution : type_of% @OMA.S_mo_142304.main := by
  intro I _ _ K M
  exact ⟨KellyProof.presented, fun _ d => KellyProof.describe d⟩
