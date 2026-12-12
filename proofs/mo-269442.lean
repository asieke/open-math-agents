import OMAStatements.S_mo_269442

/-!
# An obstruction to semigroup structure on a Roelcke completion

Source https://mathoverflow.net/questions/269442

The obstruction is elementary. A left fixed point times a right fixed
point would be fixed on both sides. To separate these three conditions
we build a homogeneous structure with two-point blocks. Between two
blocks the color depends on just one of the endpoints, and actually
depends on it. All such choices occur independently on finite sets.

The Roelcke completion is represented by the closure of the matrices
of colors between two copies. Constant rows and constant columns are
separately possible, but a constant matrix is not. We prove the
homogeneity by back and forth and check the double-coset uniformity.
-/

namespace TwoPoint
open Set Topology Filter UniformSpace OMA.S_mo_269442
noncomputable section

abbrev A := ℕ × Bool
abbrev C := Bool × Bool

/-- A table chooses a side and optionally complements its bit. -/
def readBit (t : C) (a b : Bool) := (if t.1 then a else b) ^^ t.2
def rev (t : C) : C := (!t.1,t.2)

theorem rev_read (t : C) (a b : Bool) : readBit (rev t) a b = readBit t b a := by
  rcases t with ⟨_|_,d⟩ <;> rfl

def twist (t : C) (x y : Bool) : C := (t.1,if t.1 then t.2 else t.2 ^^ (x ^^ y))

theorem twist_read (t : C) (x y a b : Bool) :
    readBit (twist t x y) a (y ^^ b) = readBit t a (x ^^ b) := by
  rcases t with ⟨_|_,d⟩
  · cases a <;> cases b <;> cases d <;> cases x <;> cases y <;> rfl
  · rfl

abbrev Code := Σ n : ℕ, Fin n → C

def decoder : ℕ → Code := Classical.choose (exists_surjective_nat Code)

def raw (n i : ℕ) : C :=
  let w := decoder (Nat.unpair n).1
  if h : i < w.1 then w.2 ⟨i,h⟩ else (true,false)

def tab (n i : ℕ) := if i < n then raw n i else rev (raw i n)

theorem realize (s : Finset ℕ) (f : ℕ → C) :
    ∃ n, n ∉ s ∧ ∀ i ∈ s, tab n i = f i := by
  obtain ⟨k,hk⟩ := s.exists_nat_subset_range
  have hs : Function.Surjective decoder := Classical.choose_spec (exists_surjective_nat Code)
  obtain ⟨l,hl⟩ := hs ⟨k,fun i => f i.val⟩
  refine ⟨Nat.pair l k,fun h => (Nat.right_le_pair l k).not_gt (Finset.mem_range.mp (hk h)),?_⟩
  intro i hi
  have he := Finset.mem_range.mp (hk hi)
  rw [tab,if_pos (he.trans_le (Nat.right_le_pair l k))]
  unfold raw
  rw [Nat.unpair_pair]
  change (if h : i < (decoder l).1 then (decoder l).2 ⟨i,h⟩ else (true,false)) = f i
  rw [hl,dif_pos he]

def K (x y : A) : C :=
  if x.1 = y.1 then (true,x.2 ^^ y.2) else (false,readBit (tab x.1 y.1) x.2 y.2)

theorem sym (x y : A) : K x y = K y x := by
  rcases lt_trichotomy x.1 y.1 with h|h|h
  · simp only [K,h.ne,h.ne',if_false,tab,h,h.not_gt,if_true,rev_read]
  · simp [K,h,Bool.xor_comm]
  · simp only [K,h.ne,h.ne',if_false,tab,h,h.not_gt,if_true,rev_read]

theorem color_eq (x y : A) : K x y = (true,false) ↔ x=y := by
  rcases x with ⟨i,a⟩
  rcases y with ⟨j,b⟩
  by_cases h : i=j
  · subst j
    cases a <;> cases b <;> simp [K]
  · simp [K,h]

theorem first_eq (x y : A) : (K x y).1 = true ↔ x.1 = y.1 := by
  by_cases h : x.1=y.1 <;> simp [K,h]

def sw (x : A) (a : Bool) : A := (x.1,x.2 ^^ a)

@[simp] theorem sw_f (x : A) : sw x false = x := by simp [sw]
@[simp] theorem sw_base (x : A) (a : Bool) : (sw x a).1 = x.1 := rfl

theorem sw_self (x : A) (a b : Bool) : K (sw x a) (sw x b) = (true,a ^^ b) := by
  rcases x with ⟨i,c⟩
  cases a <;> cases b <;> cases c <;> simp [sw,K]

theorem sw_all {x y : A} (h : x.1=y.1) : ∃ b, sw x b = y := by
  refine ⟨x.2 ^^ y.2,Prod.ext h ?_⟩
  change (x.2 ^^ (x.2 ^^ y.2)) = y.2
  cases x.2 <;> cases y.2 <;> rfl

theorem sw_unique {x y : A} {a : Bool} (h : K x y = (true,a)) : y = sw x a := by
  have he := (first_eq x y).mp (congrArg Prod.fst h)
  obtain ⟨b,rfl⟩ := sw_all he
  have hc : K x (sw x b) = (true,b) := by simpa using sw_self x false b
  rw [hc] at h
  rw [show b=a from congrArg Prod.snd h]

theorem nonconstant (x y : A) :
    ¬ ∀ a b, K (sw x a) (sw y b) = K x y := by
  intro h
  by_cases he : x.1=y.1
  · obtain ⟨c,rfl⟩ := sw_all he
    have hh := h true false
    rw [sw_f,sw_self] at hh
    have hc : K x (sw x c) = (true,c) := by simpa using sw_self x false c
    rw [hc] at hh
    cases c <;> contradiction
  · have h₁ := h true true
    simp only [K,sw,he,if_false,Prod.mk.injEq,true_and] at h₁
    generalize tab x.1 y.1 = t at h₁
    rcases t with ⟨_|_,d⟩ <;>
      cases hx : x.2 <;> cases hy : y.2 <;> cases d <;> simp [hx,hy,readBit] at h₁

end

/-! ## Adding one block -/

noncomputable section

abbrev Links := Finset (A × A)

def ok (p q : A × A) : Prop :=
  ∀ a b, K (sw p.1 a) (sw q.1 b) = K (sw p.2 a) (sw q.2 b)

def Good (s : Links) : Prop := ∀ p ∈ s, ∀ q ∈ s, ok p q

theorem ok_self (p : A × A) : ok p p := fun a b => by rw [sw_self,sw_self]

theorem ok_rev {p q : A × A} (h : ok p q) : ok q p := by
  intro a b
  rw [sym,h b a,sym]

theorem add_link {p : A × A} {s : Links} (h : Good s) (e : ∀ q ∈ s, ok p q) :
    Good (insert p s) := by
  intro v hv₀ w hw₀
  rcases Finset.mem_insert.mp hv₀ with rfl|hv <;> rcases Finset.mem_insert.mp hw₀ with rfl|hw
  · exact ok_self _
  · exact e w hw
  · exact ok_rev (e v hv)
  · exact h v hv w hw

theorem parity {a b c d : Bool} (h : (a ^^ b) = (c ^^ d)) : (a ^^ c) = (b ^^ d) := by
  cases a <;> cases b <;> cases c <;> cases d <;> first | rfl | contradiction

def request (i : ℕ) (p : A × A) := twist (tab i p.1.1) p.1.2 p.2.2

theorem request_eq {p q : A × A} (h : ok p q) (hy : p.2.1 = q.2.1) (i : ℕ) :
    request i p = request i q := by
  have he : K p.1 q.1 = K p.2 q.2 := by simpa using h false false
  have hx : p.1.1 = q.1.1 := by
    rw [← first_eq,he,first_eq]
    exact hy
  rw [K,K,if_pos hx,if_pos hy] at he
  have hh : (p.1.2 ^^ q.1.2) = (p.2.2 ^^ q.2.2) := congrArg Prod.snd he
  unfold request twist
  rw [hx,parity hh]

def src (s : Links) := s.image (fun p => p.1.1)
def dst (s : Links) := s.image (fun p => p.2.1)

theorem src_mem {s : Links} {p : A × A} (hp : p ∈ s) : p.1.1 ∈ src s :=
  Finset.mem_image_of_mem _ hp
theorem dst_mem {s : Links} {p : A × A} (hp : p ∈ s) : p.2.1 ∈ dst s :=
  Finset.mem_image_of_mem _ hp

theorem fresh {s : Links} (hs : Good s) (i : ℕ) (hi : i ∉ src s)
    (F : Finset ℕ) (hF : ∀ j ∈ dst s, j ∉ F) :
    ∃ n, n ∉ F ∧ (∀ j ∈ F, tab n j = (true,false)) ∧
      Good (insert ((i,false),(n,false)) s) := by
  classical
  have pick (j : ℕ) : ∃ c : C, (j ∈ F → c = (true,false)) ∧
      ∀ p ∈ s, p.2.1 = j → c = request i p := by
    by_cases hj : j ∈ dst s
    · have h := hF j hj
      obtain ⟨p,hp,he⟩ := Finset.mem_image.mp hj
      exact ⟨request i p,fun e => (h e).elim,fun q hq eq =>
        request_eq (hs p hp q hq) (he.trans eq.symm) i⟩
    · exact ⟨(true,false),fun _ => rfl,fun p hp he =>
        (hj (he ▸ dst_mem hp)).elim⟩
  choose f hf using pick
  obtain ⟨n,hn,he⟩ := realize (F ∪ dst s) f
  refine ⟨n,fun h => hn (Finset.mem_union_left _ h),fun j hj =>
    (he j (Finset.mem_union_left _ hj)).trans ((hf j).1 hj),add_link hs ?_⟩
  intro p hp a b
  have e : tab n p.2.1 = request i p :=
    (he _ (Finset.mem_union_right _ (dst_mem hp))).trans ((hf _).2 p hp rfl)
  have ni : i ≠ p.1.1 := fun h => hi (h.symm ▸ src_mem hp)
  have nn : n ≠ p.2.1 := fun h => hn (Finset.mem_union_right _ (h.symm ▸ dst_mem hp))
  change K (sw (i,false) a) (sw p.1 b) = K (sw (n,false) a) (sw p.2 b)
  simp only [K,sw,ni,nn,if_false,e,request,twist_read]

theorem swap_good {s : Links} (hs : Good s) : Good (s.image Prod.swap) := by
  intro p hp q hq a b
  obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hp
  obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hq
  exact (hs x hx y hy a b).symm

theorem forth {s : Links} (hs : Good s) (i : ℕ) :
    ∃ t : Links, Good t ∧ s ⊆ t ∧ i ∈ src t := by
  by_cases hi : i ∈ src s
  · exact ⟨s,hs,Finset.Subset.refl _,hi⟩
  obtain ⟨n,_,_,h⟩ := fresh hs i hi ∅ (by simp)
  exact ⟨_,h,Finset.subset_insert _ _,src_mem (Finset.mem_insert_self _ _)⟩

theorem back {s : Links} (hs : Good s) (i : ℕ) :
    ∃ t : Links, Good t ∧ s ⊆ t ∧ i ∈ dst t := by
  obtain ⟨t,ht,he,h⟩ := forth (swap_good hs) i
  obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp h
  refine ⟨_,swap_good ht,?_,dst_mem (Finset.mem_image_of_mem _ hp)⟩
  intro p hp
  exact Finset.mem_image.mpr ⟨p.swap,he (Finset.mem_image_of_mem _ hp),rfl⟩

end

/-! ## Back and forth -/

noncomputable section

def aut : Subgroup (Equiv.Perm A) where
  carrier := {g | ∀ x y, K (g x) (g y) = K x y}
  one_mem' := fun _ _ => rfl
  mul_mem' := by
    intro f g hf hg x y
    exact (hf (g x) (g y)).trans (hg x y)
  inv_mem' := by
    intro f hf x y
    have h := hf (f.symm x) (f.symm y)
    rw [Equiv.apply_symm_apply,Equiv.apply_symm_apply] at h
    exact h.symm

abbrev G := ↥aut

def act (g : G) (x : A) : A := g.val x

theorem preserve (g : G) (x y : A) : K (act g x) (act g y) = K x y := g.property _ _

@[simp] theorem act_one (x : A) : act 1 x = x := rfl
@[simp] theorem act_mul (g h : G) (x : A) : act (g*h) x = act g (act h x) := rfl
@[simp] theorem act_cancel (g : G) (x : A) : act g⁻¹ (act g x) = x := g.val.symm_apply_apply x
@[simp] theorem act_cancel' (g : G) (x : A) : act g (act g⁻¹ x) = x := g.val.apply_symm_apply x

theorem act_inj (g : G) : Function.Injective (act g) := g.val.injective

theorem move (g : G) (x y : A) : K x (act g y) = K (act g⁻¹ x) y := by
  simpa only [act_cancel] using (preserve g⁻¹ x (act g y)).symm

theorem act_sw (g : G) (x : A) (a : Bool) : act g (sw x a) = sw (act g x) a := by
  apply sw_unique
  rw [preserve]
  simpa using sw_self x false a

abbrev Part := {s : Links // Good s}

def cover (i : ℕ) : Order.Cofinal Part where
  carrier := {s | i ∈ src s.val ∧ i ∈ dst s.val}
  isCofinal := by
    intro s
    obtain ⟨t,ht,he,hx⟩ := forth s.property i
    obtain ⟨u,hu,hf,hy⟩ := back ht i
    exact ⟨⟨u,hu⟩,⟨Finset.image_mono (fun p : A × A => p.1.1) hf hx,hy⟩,he.trans hf⟩

def Link (J : Order.Ideal Part) (x y : A) :=
  ∃ s ∈ J, ∃ p ∈ s.val, ∃ b, sw p.1 b = x ∧ sw p.2 b = y

theorem link_color {J : Order.Ideal Part} {x y z w : A}
    (h : Link J x y) (k : Link J z w) : K x z = K y w := by
  obtain ⟨s,hs,p,hp,b,rfl,rfl⟩ := h
  obtain ⟨t,ht,q,hq,c,rfl,rfl⟩ := k
  obtain ⟨u,_,h₁,h₂⟩ := J.directed s hs t ht
  exact u.property p (h₁ hp) q (h₂ hq) b c

theorem extend {s : Links} (hs : Good s) : ∃ g : G, ∀ p ∈ s, act g p.1 = p.2 := by
  let S : Part := ⟨s,hs⟩
  let J := Order.idealOfCofinals S cover
  have hx (x : A) : ∃ y, Link J x y := by
    obtain ⟨t,⟨h,_⟩,ht⟩ := Order.cofinal_meets_idealOfCofinals S cover x.1
    obtain ⟨p,hp,e⟩ := Finset.mem_image.mp h
    obtain ⟨b,hb⟩ := sw_all (x := p.1) (y := x) e
    exact ⟨_,t,ht,p,hp,b,hb,rfl⟩
  have hy (y : A) : ∃ x, Link J x y := by
    obtain ⟨t,⟨_,h⟩,ht⟩ := Order.cofinal_meets_idealOfCofinals S cover y.1
    obtain ⟨p,hp,e⟩ := Finset.mem_image.mp h
    obtain ⟨b,hb⟩ := sw_all (x := p.2) (y := y) e
    exact ⟨_,t,ht,p,hp,b,rfl,hb⟩
  choose f hf using hx
  have hf' (x y : A) : Link J x y → f x = y := by
    intro h
    apply (color_eq _ _).mp
    rw [← link_color (hf x) h]
    exact (color_eq _ _).mpr rfl
  have hb : Function.Bijective f := by
    constructor
    · intro x z e
      apply (color_eq _ _).mp
      rw [link_color (hf x) (hf z)]
      exact (color_eq _ _).mpr e
    · intro y
      obtain ⟨x,hx'⟩ := hy y
      exact ⟨x,hf' x y hx'⟩
  let g : G := ⟨Equiv.ofBijective f hb,fun x y => (link_color (hf x) (hf y)).symm⟩
  exact ⟨g,fun p hp => hf' _ _ ⟨S,Order.mem_idealOfCofinals S cover,p,hp,false,sw_f _,sw_f _⟩⟩

theorem transitive (x y : A) : ∃ g : G, act g x = y := by
  have h : Good {(x,y)} := by
    intro p hp q hq
    rw [Finset.mem_singleton.mp hp,Finset.mem_singleton.mp hq]
    exact ok_self _
  obtain ⟨g,hg⟩ := extend h
  exact ⟨g,hg (x,y) (Finset.mem_singleton_self _)⟩

end

/-! ## Double cosets and finite copies -/

noncomputable section

def window (F : Finset ℕ) : Finset A := F ×ˢ Finset.univ
@[simp] theorem mem_window {F : Finset ℕ} {x : A} : x ∈ window F ↔ x.1 ∈ F := by
  simp [window]

def fixes (F : Finset ℕ) (a : G) := ∀ x ∈ window F, act a x = x
def agrees (F : Finset ℕ) (g h : G) :=
  ∀ x ∈ window F, ∀ y ∈ window F, K x (act g y) = K x (act h y)

def links (F : Finset ℕ) (g h : G) : Links :=
  (window F).image (fun x => (x,x)) ∪ (window F).image (fun x => (act g x,act h x))

theorem mix {F : Finset ℕ} {g h : G} (e : agrees F g h)
    {x y : A} (hx : x ∈ window F) (hy : y ∈ window F) : ok (x,x) (act g y,act h y) := by
  intro a b
  change K (sw x a) (sw (act g y) b) = K (sw x a) (sw (act h y) b)
  rw [← act_sw,← act_sw]
  exact e (sw x a) (by simpa only [mem_window,sw_base] using hx)
    (sw y b) (by simpa only [mem_window,sw_base] using hy)

theorem good_links {F : Finset ℕ} {g h : G} (e : agrees F g h) : Good (links F g h) := by
  intro p hp q hq
  rcases Finset.mem_union.mp hp with hp'|hp' <;>
    rcases Finset.mem_union.mp hq with hq'|hq' <;>
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hp' <;>
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hq'
  · exact fun _ _ => rfl
  · exact mix e hx hy
  · exact ok_rev (mix e hy hx)
  · intro a b
    simp only [← act_sw,preserve]

theorem double {F : Finset ℕ} {g h : G} (e : agrees F g h) :
    ∃ a b : G, fixes F a ∧ fixes F b ∧ h = a*g*b := by
  obtain ⟨a,ha⟩ := extend (good_links e)
  have hx (x : A) (hx : x ∈ window F) : act a x = x :=
    ha (x,x) (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hx))
  have hy (x : A) (hx : x ∈ window F) : act (a*g) x = act h x :=
    ha (act g x,act h x) (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hx))
  refine ⟨a,(a*g)⁻¹*h,hx,?_,by rw [mul_inv_cancel_left]⟩
  intro x h'
  rw [act_mul,← hy x h',act_cancel]

theorem agree_shift (F : Finset ℕ) (g : G) {a b : G} (ha : fixes F a) (hb : fixes F b) :
    agrees F g (a*g*b) := by
  intro x hx y hy
  rw [act_mul,hb y hy,act_mul,move a]
  have h : act a⁻¹ x = x := by rw [← ha x hx,act_cancel,ha x hx]
  rw [h]

def Far (F : Finset ℕ) (s : Links) :=
  ∀ p ∈ s, p.2.1 ∉ F ∧ p.1.2 = false ∧ p.2.2 = false ∧
    ∀ j ∈ F, tab p.2.1 j = (true,false)

theorem separate (F I : Finset ℕ) : ∃ s : Links, Good s ∧ Far F s ∧ I ⊆ src s := by
  induction I using Finset.induction_on with
  | empty => exact ⟨∅,by simp [Good],by simp [Far],Finset.empty_subset _⟩
  | @insert i I _ ih =>
    obtain ⟨s,hs,hf,hI⟩ := ih
    by_cases h : i ∈ src s
    · exact ⟨s,hs,hf,Finset.insert_subset h hI⟩
    have he (j : ℕ) (hj : j ∈ dst s) : j ∉ F := by
      obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hj
      exact (hf p hp).1
    obtain ⟨n,hn,ht,hg⟩ := fresh hs i h F he
    refine ⟨_,hg,?_,Finset.insert_subset (src_mem (Finset.mem_insert_self _ _))
      (hI.trans (Finset.image_mono _ (Finset.subset_insert _ _)))⟩
    intro p hp
    rcases Finset.mem_insert.mp hp with rfl|h'
    · exact ⟨hn,rfl,rfl,ht⟩
    · exact hf p h'

theorem constant_rows (F : Finset ℕ) :
    ∃ g : G, ∀ x ∈ window F, ∀ y ∈ window F, K x (act g y) = (false,y.2) := by
  obtain ⟨s,hs,hf,h⟩ := separate F F
  obtain ⟨g,hg⟩ := extend hs
  refine ⟨g,?_⟩
  intro x hx y hy
  obtain ⟨p,hp,he⟩ := Finset.mem_image.mp (h (mem_window.mp hy))
  obtain ⟨hn,hx',hy',ht⟩ := hf p hp
  have hsw : sw p.1 y.2 = y := Prod.ext he (by simp [sw,hx'])
  have hne : p.2.1 ≠ x.1 := fun e => hn (e.symm ▸ mem_window.mp hx)
  have hay : act g y = sw p.2 y.2 := by
    calc
      _ = act g (sw p.1 y.2) := congrArg (act g) hsw.symm
      _ = _ := by rw [act_sw,hg p hp]
  rw [hay,sym]
  simp [K,sw,hne,ht _ (mem_window.mp hx),readBit,hy']

end

/-! ## The pointwise convergence topology -/

noncomputable section

instance actTopology : TopologicalSpace G := TopologicalSpace.induced act inferInstance

theorem faithful : Function.Injective act := by
  intro g h he
  exact Subtype.ext (Equiv.ext (congrFun he))

instance separated : T2Space G := (IsEmbedding.induced faithful).t2Space

theorem continuous_action (x : A) : Continuous (fun g => act g x) :=
  (continuous_apply x).comp (show Continuous act from continuous_induced_dom)

theorem eventually_same {Y Z : Type} [TopologicalSpace Y] [TopologicalSpace Z]
    [DiscreteTopology Z] {f : Y → Z} (h : Continuous f) (y : Y) :
    ∀ᶠ z in 𝓝 y, f z = f y := by
  exact h.continuousAt.preimage_mem_nhds
    ((isOpen_discrete ({f y} : Set Z)).mem_nhds (mem_singleton _))

instance top_group : IsTopologicalGroup G where
  continuous_mul := by
    apply continuous_induced_rng.mpr
    apply continuous_pi
    intro x
    apply continuous_iff_continuousAt.mpr
    intro p
    apply tendsto_nhds_of_eventually_eq
    have h := eventually_same ((continuous_action x).comp
      (continuous_snd : Continuous (Prod.snd : G × G → G))) p
    have k := eventually_same ((continuous_action (act p.2 x)).comp
      (continuous_fst : Continuous (Prod.fst : G × G → G))) p
    filter_upwards [h,k] with q hq kq
    change act q.2 x = act p.2 x at hq
    change act (q.1*q.2) x = act (p.1*p.2) x
    rw [act_mul,hq]
    exact kq
  continuous_inv := by
    apply continuous_induced_rng.mpr
    apply continuous_pi
    intro x
    apply continuous_iff_continuousAt.mpr
    intro g
    apply tendsto_nhds_of_eventually_eq
    filter_upwards [eventually_same (continuous_action (act g⁻¹ x)) g] with h he
    change act h⁻¹ x = act g⁻¹ x
    apply act_inj h
    rw [act_cancel',he,act_cancel']

theorem basic_nhds {I Y : Type} [TopologicalSpace Y] [DiscreteTopology Y] {f : I → Y}
    {S : Set (I → Y)} (h : S ∈ 𝓝 f) :
    ∃ T : Finset I, ∀ g, (∀ i ∈ T, g i = f i) → g ∈ S := by
  rw [nhds_pi] at h
  obtain ⟨T,t,ht,hs⟩ := Filter.mem_pi'.mp h
  refine ⟨T,fun g hg => hs ?_⟩
  intro i hi
  rw [hg i hi]
  exact mem_of_mem_nhds (ht i)

theorem pointwise {U : Set G} (hu : U ∈ 𝓝 1) :
    ∃ F : Finset ℕ, ∀ g, fixes F g → g ∈ U := by
  rw [show 𝓝 (1 : G) = Filter.comap act (𝓝 (act 1)) from nhds_induced act 1] at hu
  obtain ⟨S,hs,he⟩ := Filter.mem_comap.mp hu
  obtain ⟨T,ht⟩ := basic_nhds hs
  exact ⟨T.image Prod.fst,fun g hg => he
    (ht (act g) (fun x hx => hg x (mem_window.mpr (Finset.mem_image_of_mem _ hx))))⟩

theorem fixes_nhds (F : Finset ℕ) : {g : G | fixes F g} ∈ 𝓝 1 := by
  change ∀ᶠ g in 𝓝 (1 : G), ∀ x ∈ window F, act g x = x
  exact (Filter.eventually_all_finset _).mpr (fun x _ => eventually_same (continuous_action x) 1)

end

/-! ## The uniform completion -/

noncomputable section

abbrev Arrays := A × A → C
def pattern (g : G) : Arrays := fun p => K p.1 (act g p.2)
abbrev X := ↥(closure (range pattern))

def emb (g : G) : X := ⟨pattern g,subset_closure (mem_range_self _)⟩

theorem inj : Function.Injective emb := by
  intro g h e
  apply faithful
  funext y
  have he : K (act g y) (act g y) = K (act g y) (act h y) :=
    congrArg (fun w : X => w.val (act g y,y)) e
  rw [← color_eq,← he]
  exact (color_eq _ _).mpr rfl

theorem dense : DenseRange emb := by
  intro p
  rw [closure_subtype]
  have he : Subtype.val '' range emb = range pattern := by
    ext x
    constructor
    · rintro ⟨y,⟨g,rfl⟩,rfl⟩
      exact ⟨g,rfl⟩
    · rintro ⟨g,rfl⟩
      exact ⟨emb g,mem_range_self _,rfl⟩
  rw [he]
  exact p.property

theorem complete : CompleteSpace X := by
  let : IsClosed (closure (range pattern)) := isClosed_closure
  exact IsClosed.completeSpace_coe

def support (T : Finset (A × A)) :=
  T.image (fun p => p.1.1) ∪ T.image (fun p => p.2.1)

theorem windows {T : Finset (A × A)} {p : A × A} (hp : p ∈ T) :
    p.1 ∈ window (support T) ∧ p.2 ∈ window (support T) :=
  ⟨mem_window.mpr (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hp)),
    mem_window.mpr (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hp))⟩

theorem finite_test {E : Set (X × X)} (he : E ∈ uniformity X) :
    ∃ F : Finset ℕ, ∀ g h, agrees F g h → (emb g,emb h) ∈ E := by
  rw [uniformity_subtype] at he
  obtain ⟨U,hu,hue⟩ := Filter.mem_comap.mp he
  rw [Pi.uniformity] at hu
  obtain ⟨T,ht,V,hv,rfl⟩ := Filter.mem_iInf.mp hu
  refine ⟨support ht.toFinset,fun g h ha => hue ?_⟩
  apply mem_iInter.mpr
  intro p
  obtain ⟨W,hw,hv'⟩ := Filter.mem_comap.mp (hv p)
  apply hv'
  have hm := windows (ht.mem_toFinset.mpr p.property)
  change (pattern g p.val,pattern h p.val) ∈ W
  exact mem_uniformity_of_eq hw (ha p.val.1 hm.1 p.val.2 hm.2)

theorem uniform_eval (p : A × A) : UniformContinuous (fun x : X => x.val p) :=
  (Pi.uniformContinuous_proj (fun _ : A × A => C) p).comp uniformContinuous_subtype_val

theorem detects (p : A × A) : ∀ᶠ xy : X × X in uniformity X, xy.1.val p = xy.2.val p := by
  have h : diagonal C ∈ uniformity C := by
    rw [← nhdsSet_diagonal_eq_uniformity,(isOpen_discrete _).mem_nhdsSet]
  exact uniform_eval p h

theorem check_all (F : Finset ℕ) :
    {uv : X × X | ∀ x ∈ window F, ∀ y ∈ window F, uv.1.val (x,y) = uv.2.val (x,y)}
      ∈ uniformity X := by
  change ∀ᶠ uv : X × X in uniformity X, ∀ x ∈ window F, ∀ y ∈ window F,
    uv.1.val (x,y) = uv.2.val (x,y)
  apply (Filter.eventually_all_finset _).mpr
  intro x _
  exact (Filter.eventually_all_finset _).mpr (fun y _ => detects (x,y))

theorem roelcke : Roelcke emb := by
  refine ⟨inj,dense,fun V => ?_⟩
  constructor
  · rintro ⟨E,he,hs⟩
    obtain ⟨F,hf⟩ := finite_test he
    exact ⟨_,fixes_nhds F,fun g _ ha _ hb => hs _ _ (hf _ _ (agree_shift F g ha hb))⟩
  · rintro ⟨U,hu,hs⟩
    obtain ⟨F,hf⟩ := pointwise hu
    refine ⟨_,check_all F,fun g h he => ?_⟩
    obtain ⟨a,b,ha,hb,rfl⟩ := double (g := g) (h := h) (F := F) he
    exact hs g _ (hf _ ha) _ (hf _ hb)

end

/-! ## The two one-sided fixed points -/

noncomputable section

theorem realizes_limit {m : Arrays}
    (h : ∀ F, ∃ g, ∀ x ∈ window F, ∀ y ∈ window F, pattern g (x,y) = m (x,y)) :
    m ∈ closure (range pattern) := by
  apply mem_closure_iff_nhds.mpr
  intro S hs
  obtain ⟨T,ht⟩ := basic_nhds hs
  obtain ⟨g,hg⟩ := h (support T)
  exact ⟨pattern g,ht _ (fun p hp => hg _ (windows hp).1 _ (windows hp).2),mem_range_self _⟩

def L : X :=
  ⟨fun p => (false,p.2.2),realizes_limit constant_rows⟩

def R : X :=
  ⟨fun p => (false,p.1.2),by
    apply realizes_limit
    intro F
    obtain ⟨g,hg⟩ := constant_rows F
    refine ⟨g⁻¹,fun x hx y hy => ?_⟩
    change K x (act g⁻¹ y) = _
    rw [move,inv_inv,sym,hg y hy x hx]⟩

theorem no_constant (z : X) (c : C) (h : ∀ x y, z.val (x,y) = c) : False := by
  let o : A := (0,false)
  let S := {w : X | ∀ a b, w.val (sw o a,sw o b) = c}
  have hs : S ∈ 𝓝 z := by
    change ∀ᶠ w in 𝓝 z, ∀ a b, w.val (sw o a,sw o b) = c
    apply Filter.eventually_all.mpr
    intro a
    apply Filter.eventually_all.mpr
    intro b
    rw [← h (sw o a) (sw o b)]
    exact eventually_same (uniform_eval _).continuous z
  obtain ⟨w,hw,⟨g,rfl⟩⟩ := mem_closure_iff_nhds.mp (dense z) S hs
  have he (a b : Bool) : K (sw o a) (sw (act g o) b) = c := by
    rw [← act_sw]
    exact hw a b
  apply nonconstant o (act g o)
  intro a b
  have hk := he false false
  simp only [sw_f] at hk
  rw [he,hk]

theorem obstruction : ¬ Extends emb := by
  rintro ⟨m,ha,hm,hc⟩
  have left (g : G) (w : X) (x y : A) :
      (m (emb g) w).val (x,y) = w.val (act g⁻¹ x,y) := by
    have he : (fun u : X => (m (emb g) u).val (x,y)) =
        (fun u : X => u.val (act g⁻¹ x,y)) := by
      apply dense.equalizer ((uniform_eval _).continuous.comp (hc g).1) (uniform_eval _).continuous
      funext b
      simp only [Function.comp_apply,hm]
      exact move g x (act b y)
    exact congrFun he w
  have right (g : G) (w : X) (x y : A) :
      (m w (emb g)).val (x,y) = w.val (x,act g y) := by
    have he : (fun u : X => (m u (emb g)).val (x,y)) =
        (fun u : X => u.val (x,act g y)) := by
      apply dense.equalizer ((uniform_eval _).continuous.comp (hc g).2) (uniform_eval _).continuous
      funext b
      simp only [Function.comp_apply,hm]
      rfl
    exact congrFun he w
  have hl (g : G) : m (emb g) L = L := by
    apply Subtype.ext
    funext p
    exact left g L p.1 p.2
  have hr (g : G) : m R (emb g) = R := by
    apply Subtype.ext
    funext p
    exact right g R p.1 p.2
  let o : A := (0,false)
  apply no_constant (m L R) ((m L R).val (o,o))
  intro x y
  obtain ⟨g,hg⟩ := transitive x o
  obtain ⟨b,hb⟩ := transitive o y
  have h₁ := left g (m L R) o y
  have h₂ := right b (m L R) o o
  have hi : act g⁻¹ o = x := by rw [← hg,act_cancel]
  rw [← ha,hl,hi] at h₁
  rw [ha,hr,hb] at h₂
  exact h₁.symm.trans h₂.symm

end
end TwoPoint

open TwoPoint

theorem OMA.solution : type_of% @OMA.S_mo_269442.main := by
  exact ⟨G,inferInstance,inferInstance,top_group,separated,
    X,inferInstance,emb,inferInstance,complete,roelcke,obstruction⟩
