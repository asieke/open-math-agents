import OMAStatements.S_mo_278993

/-!
# A two-column calculation of the exterior square

Source https://mathoverflow.net/questions/278993

We use the classical Hopf description of the nonabelian exterior square
(Miller, Brown–Loday). The source describes the equivalent model using a
Schur cover. In the comments DenisT. points to computations of tensor
squares by McDermott, Rocco and Ellis. Our construction instead uses an
abelian presentation and the elementary factor-set construction of a
central extension. We prove that only the two generator directions are
needed for the cocycle equations. We then compute the exact correction
for abelianization from one orbit of skew symbols.
-/

open scoped commutatorElement
open OMA.S_mo_278993
namespace TwoColumns
noncomputable section

theorem linear_letter {I B : Type} [CommGroup B] (f : I → B) (i : I) :
    linear f (letter i) = f i := by
  rw [linear,letter,Abelianization.lift_apply_of,FreeGroup.lift_apply_of]

variable {G : Type} [Group G] {x y : G}

def Generates (x y : G) := Subgroup.closure ({x,y} : Set G) = ⊤

theorem Generates.mem (h : Generates x y) (g : G) :
    g ∈ Subgroup.closure ({x,y} : Set G) := (Subgroup.eq_top_iff' _).mp h g

theorem degree_symbol (x y a b : G) :
    degree x y (symbol x y a b) = letter a * letter b / letter (a*b) := by
  exact linear_letter (fun p : G × G => letter p.1 * letter p.2 / letter (p.1*p.2)) (a,b)

def AssocAt {B : Type} [CommGroup B] (f : G → G → B) (k : G) : Prop :=
  ∀ a b, f a b * f (a*b) k = f b k * f a (b*k)

theorem specified {k : G} (hk : k ∈ ({x,y} : Set G)) : AssocAt (symbol x y) k := by
  intro a b
  have he : rel a b k ∈ relations x y := Subgroup.subset_closure ⟨a,b,k,hk,rfl⟩
  rw [← QuotientGroup.ker_mk' (relations x y),MonoidHom.mem_ker] at he
  unfold rel at he
  rw [map_div,map_mul,map_mul,div_eq_one] at he
  exact he

theorem step_assoc {B : Type} [CommGroup B] {f : G → G → B} {l : G}
    (hl : AssocAt f l) (k : G) : AssocAt f (k*l) ↔ AssocAt f k := by
  unfold AssocAt
  apply forall_congr'
  intro a
  apply forall_congr'
  intro b
  conv_lhs =>
    rw [← mul_left_cancel_iff (a := f k l),mul_left_comm (f k l),← hl (a*b) k,
      ← mul_assoc (f a b),← mul_assoc (f k l),← hl b k,mul_assoc (f b k),
      ← mul_assoc b k l,← hl a (b*k),← mul_assoc (f b k),mul_assoc a b k,
      mul_right_cancel_iff]

theorem cocycle (h : Generates x y) (k : G) : AssocAt (symbol x y) k := by
  have hx : AssocAt (symbol x y) x := specified (by simp)
  have ho : AssocAt (symbol x y) 1 := (step_assoc hx 1).mp (by rwa [one_mul])
  induction h.mem k using Subgroup.closure_induction with
  | mem g hg => exact specified hg
  | one => exact ho
  | mul a b _ _ ha hb => exact (step_assoc hb a).mpr ha
  | inv a _ ha => exact (step_assoc ha a⁻¹).mp (by rwa [inv_mul_cancel])

theorem neutral (h : Generates x y) (g : G) :
    symbol x y g 1 = symbol x y 1 1 ∧ symbol x y 1 g = symbol x y 1 1 := by
  have h1 := cocycle h 1 g 1
  have h2 := cocycle h g 1 1
  simp only [mul_one,one_mul] at h1 h2
  exact ⟨mul_right_cancel h1,(mul_right_cancel h2).symm⟩

end

/-! ## The universal property and two generating columns -/

noncomputable section
variable {G : Type} [Group G] {x y : G}

theorem symbol_ext {B : Type} [Group B] (f g : Symbols x y →* B)
    (he : ∀ a b, f (symbol x y a b) = g (symbol x y a b)) : f = g := by
  apply QuotientGroup.monoidHom_ext (relations x y)
  apply Abelianization.hom_ext
  apply FreeGroup.ext_hom
  rintro ⟨a,b⟩
  exact he a b

def descend {B : Type} [CommGroup B] (x y : G) (f : G → G → B) (h : ∀ k, AssocAt f k) :
    Symbols x y →* B :=
  QuotientGroup.lift (relations x y) (linear (fun p : G × G => f p.1 p.2)) (by
    apply (Subgroup.closure_le _).mpr
    rintro _ ⟨a,b,k,_,rfl⟩
    apply MonoidHom.mem_ker.mpr
    simp only [rel,map_div,map_mul,linear_letter,div_eq_one]
    exact h k a b)

theorem descend_apply {B : Type} [CommGroup B] (f : G → G → B) (h : ∀ k, AssocAt f k)
    (x y a b : G) : descend x y f h (symbol x y a b) = f a b :=
  linear_letter (fun p : G × G => f p.1 p.2) (a,b)

theorem reduce_columns (h : Generates x y) (a b : G) : symbol x y a b ∈ columns x y := by
  have hx : symbol x y 1 x ∈ columns x y := Subgroup.subset_closure ⟨1,x,by simp,rfl⟩
  have he (g : G) : symbol x y g 1 ∈ columns x y := by
    rw [(neutral h g).1, ← (neutral h x).2]
    exact hx
  induction h.mem b using Subgroup.closure_induction generalizing a with
  | mem g hg => exact Subgroup.subset_closure ⟨a,g,hg,rfl⟩
  | one => exact he a
  | mul u v _ _ hu hv =>
    have hs := (columns x y).mul_mem (hu a) (hv (a*u))
    rw [cocycle h v a u] at hs
    exact ((columns x y).mul_mem_cancel_left (hv u)).mp hs
  | inv u _ hu =>
    have hs := (columns x y).mul_mem (hu u⁻¹) (he a)
    have hc := cocycle h u a u⁻¹
    rw [inv_mul_cancel] at hc
    rw [← hc] at hs
    exact ((columns x y).mul_mem_cancel_right (hu (a*u⁻¹))).mp hs

theorem all_columns (h : Generates x y) : columns x y = ⊤ := by
  have he : QuotientGroup.mk' (columns x y) = 1 := by
    apply symbol_ext
    intro a b
    exact (QuotientGroup.eq_one_iff _).mpr (reduce_columns h a b)
  apply (Subgroup.eq_top_iff' _).mpr
  intro z
  rw [← QuotientGroup.ker_mk' (columns x y),he]
  exact (MonoidHom.mem_ker.mpr rfl)

end

/-! ## The central extension -/

noncomputable section
variable {G : Type} [Group G] {x y : G}

/-- We keep the unnormalized section. This leaves the letter for the
identity in the free presentation, so the unit has a correction factor. -/
structure Pack (h : Generates x y) where
  a : G
  z : Symbols x y

variable {h : Generates x y}

theorem Pack.ext {p q : Pack h} (ha : p.a = q.a) (hz : p.z = q.z) : p = q := by
  cases p
  cases q
  congr

instance (h : Generates x y) : Group (Pack h) where
  mul p q := ⟨p.a*q.a,p.z*q.z*symbol x y p.a q.a⟩
  one := ⟨1,(symbol x y 1 1)⁻¹⟩
  inv p := ⟨p.a⁻¹,(symbol x y 1 1)⁻¹ * (symbol x y p.a⁻¹ p.a)⁻¹ * p.z⁻¹⟩
  mul_assoc p q u := by
    apply Pack.ext
    · exact mul_assoc _ _ _
    · change p.z*q.z*symbol x y p.a q.a*u.z*symbol x y (p.a*q.a) u.a =
        p.z*(q.z*u.z*symbol x y q.a u.a)*symbol x y p.a (q.a*u.a)
      calc
        _ = p.z*q.z*u.z*(symbol x y p.a q.a * symbol x y (p.a*q.a) u.a) := by
          simp only [mul_assoc,mul_left_comm,mul_comm]
        _ = _ := by
          rw [cocycle h u.a p.a q.a]
          simp only [mul_assoc,mul_left_comm,mul_comm]
  one_mul p := by
    apply Pack.ext
    · exact one_mul _
    · change (symbol x y 1 1)⁻¹ * p.z * symbol x y 1 p.a = p.z
      rw [(neutral h p.a).2,mul_comm _ p.z, mul_assoc,inv_mul_cancel,mul_one]
  mul_one p := by
    apply Pack.ext
    · exact mul_one _
    · change p.z * (symbol x y 1 1)⁻¹ * symbol x y p.a 1 = p.z
      rw [(neutral h p.a).1, mul_assoc,inv_mul_cancel,mul_one]
  inv_mul_cancel p := by
    apply Pack.ext
    · exact inv_mul_cancel _
    · change (symbol x y 1 1)⁻¹ * (symbol x y p.a⁻¹ p.a)⁻¹ * p.z⁻¹ * p.z *
        symbol x y p.a⁻¹ p.a = (symbol x y 1 1)⁻¹
      group

theorem pack_a (p q : Pack h) : (p*q).a = p.a*q.a := rfl
theorem pack_z (p q : Pack h) : (p*q).z = p.z*q.z*symbol x y p.a q.a := rfl

def project (h : Generates x y) : Pack h →* G where
  toFun := Pack.a
  map_one' := rfl
  map_mul' _ _ := rfl

def basic (h : Generates x y) (a : G) : Pack h := ⟨a,1⟩

def embed (h : Generates x y) : Symbols x y →* Pack h where
  toFun z := ⟨1,z * (symbol x y 1 1)⁻¹⟩
  map_one' := Pack.ext rfl (one_mul _)
  map_mul' z w := by
    apply Pack.ext
    · exact (one_mul _).symm
    · rw [pack_z]
      dsimp
      rw [mul_assoc (z * _),mul_assoc w, inv_mul_cancel, mul_one]
      simp only [mul_assoc,mul_comm,mul_left_comm]

theorem embed_injective (h : Generates x y) : Function.Injective (embed h) := by
  intro z w he
  exact mul_right_cancel (show z * (symbol x y 1 1)⁻¹ = w * (symbol x y 1 1)⁻¹
    from congrArg Pack.z he)

theorem embed_act (z : Symbols x y) (p : Pack h) :
    embed h z * p = ⟨p.a,z*p.z⟩ := by
  apply Pack.ext
  · exact one_mul _
  · rw [pack_z]
    change z * (symbol x y 1 1)⁻¹ * p.z * symbol x y 1 p.a = _
    rw [(neutral h p.a).2, mul_assoc, mul_assoc, mul_comm p.z, inv_mul_cancel_left]

theorem factor (p : Pack h) : embed h p.z * basic h p.a = p := by
  rw [embed_act]
  exact Pack.ext rfl (mul_one _)

theorem prod_basic (h : Generates x y) (a b : G) :
    basic h a * basic h b = embed h (symbol x y a b) * basic h (a*b) := by
  rw [embed_act]
  apply Pack.ext
  · rfl
  · change 1*1*symbol x y a b = symbol x y a b * 1
    simp

theorem pack_central {p : Pack h} (hp : p.a = 1) (q : Pack h) : p*q=q*p := by
  apply Pack.ext
  · rw [pack_a,pack_a,hp,one_mul,mul_one]
  · rw [pack_z,pack_z,hp,(neutral h q.a).1,(neutral h q.a).2,mul_comm p.z]

def weight (h : Generates x y) : Pack h →* Words G where
  toFun p := degree x y p.z * letter p.a
  map_one' := by
    change degree x y ((symbol x y 1 1)⁻¹) * letter 1 = _
    rw [map_inv,degree_symbol,one_mul,mul_div_cancel_right, inv_mul_cancel]
  map_mul' p q := by
    rw [pack_a,pack_z,map_mul,map_mul,degree_symbol,mul_assoc _ (_ / _),
      div_mul_cancel]
    simp only [mul_assoc,mul_left_comm,mul_comm]

end

/-! ## The free presentation -/

noncomputable section
variable {G : Type} [Group G] {x y : G}

def sectionG (a : G) : Universal G :=
  QuotientGroup.mk' (defects G) (FreeGroup.of a)

theorem universal_ext {B : Type} [Group B] (f g : Universal G →* B)
    (he : ∀ a : G, f (sectionG a) = g (sectionG a)) : f = g := by
  apply QuotientGroup.monoidHom_ext (defects G)
  apply FreeGroup.ext_hom
  exact he

def word (G : Type) [Group G] := FreeGroup.lift (id : G → G)

theorem descends {B : Type} [Group B] (f : FreeGroup G →* B)
    (h : ∀ u, word G u = 1 → ∀ v, f u * f v = f v * f u) :
    defects G ≤ f.ker := by
  apply Subgroup.commutator_le.mpr
  intro u hu v _
  rw [MonoidHom.mem_ker,map_commutatorElement,commutatorElement_eq_one_iff_mul_comm]
  exact h u hu v

def projU (G : Type) [Group G] : Universal G →* G :=
  QuotientGroup.lift _ (word G) (descends (word G) (fun u hu v => by rw [hu,one_mul,mul_one]))

theorem sec_proj (a : G) : projU G (sectionG a) = a := FreeGroup.lift_apply_of

theorem proj_onto (G : Type) [Group G] : Function.Surjective (projU G) :=
  fun a => ⟨sectionG a,sec_proj a⟩

theorem proj_central {u : Universal G} (hu : projU G u = 1) (v : Universal G) : u*v=v*u := by
  obtain ⟨a,rfl⟩ := QuotientGroup.mk'_surjective (defects G) u
  obtain ⟨b,rfl⟩ := QuotientGroup.mk'_surjective (defects G) v
  rw [← commutatorElement_eq_one_iff_mul_comm,← map_commutatorElement,
    ← MonoidHom.mem_ker,QuotientGroup.ker_mk']
  exact Subgroup.commutator_mem_commutator
    (H₁ := (FreeGroup.lift (id : G → G)).ker) (H₂ := ⊤)
    (show a ∈ (FreeGroup.lift (id : G → G)).ker from hu) (Subgroup.mem_top b)

theorem project_lift (h : Generates x y) :
    (project h).comp (FreeGroup.lift (basic h)) = word G := by
  apply FreeGroup.ext_hom
  intro a
  rw [MonoidHom.comp_apply,FreeGroup.lift_apply_of,word,FreeGroup.lift_apply_of]
  rfl

def forward (h : Generates x y) : Universal G →* Pack h :=
  QuotientGroup.lift _ (FreeGroup.lift (basic h)) (descends _ (by
    intro u hu v
    apply pack_central
    change ((project h).comp (FreeGroup.lift (basic h))) u = 1
    rw [project_lift,hu]))

theorem forward_sec (h : Generates x y) (a : G) :
    forward h (sectionG a) = basic h a := FreeGroup.lift_apply_of

theorem forward_a (h : Generates x y) (u : Universal G) : (forward h u).a = projU G u := by
  have he : (project h).comp (forward h) = projU G := by
    apply universal_ext
    intro a
    rw [MonoidHom.comp_apply,forward_sec,sec_proj]
    rfl
  exact DFunLike.congr_fun he u

theorem image_derived (G : Type) [Group G] :
    (commutator (Universal G)).map (projU G) = commutator G := by
  unfold commutator
  rw [Subgroup.map_commutator,Subgroup.map_top_of_surjective _ (proj_onto G)]

end

/-! ## The inverse in coordinates -/

noncomputable section
variable {G : Type} [Group G] {x y : G}

def twist (a b : G) : Subgroup.center (Universal G) :=
  ⟨sectionG a * sectionG b * (sectionG (a*b))⁻¹,by
    apply Subgroup.mem_center_iff.mpr
    intro v
    symm
    apply proj_central
    rw [map_mul,map_mul,map_inv,sec_proj,sec_proj,sec_proj,mul_inv_cancel]⟩

theorem twist_eq (a b : G) :
    (twist a b : Universal G) = sectionG a * sectionG b * (sectionG (a*b))⁻¹ := rfl

local instance centerComm : CommGroup ↥(Subgroup.center (Universal G)) where
  __ := (inferInstance : Group ↥(Subgroup.center (Universal G)))
  mul_comm a b := Subtype.ext (Subgroup.mem_center_iff.mp b.property a.val)

theorem twist_assoc (k : G) : AssocAt twist k := by
  intro a b
  apply Subtype.ext
  rw [Subgroup.coe_mul,Subgroup.coe_mul,twist_eq a (b*k),
    ← mul_assoc (twist b k : Universal G), ← mul_assoc (twist b k : Universal G),
    ← Subgroup.mem_center_iff.mp (twist b k).property (sectionG a)]
  simp only [twist_eq,mul_assoc a b k]
  group

def restore (x y : G) : Symbols x y →* Universal G :=
  (Subgroup.center (Universal G)).subtype.comp (descend x y twist twist_assoc)

theorem restore_symbol (x y a b : G) :
    restore x y (symbol x y a b) = sectionG a * sectionG b * (sectionG (a*b))⁻¹ := by
  unfold restore
  rw [MonoidHom.comp_apply,descend_apply]
  rfl

theorem restore_center (z : Symbols x y) (u : Universal G) :
    u * restore x y z = restore x y z * u :=
  Subgroup.mem_center_iff.mp (descend x y twist twist_assoc z).property u

def back (h : Generates x y) : Pack h →* Universal G :=
  MonoidHom.mk' (fun p => restore x y p.z * sectionG p.a) (by
    intro p q
    rw [pack_a,pack_z,map_mul,map_mul,restore_symbol,
      ← mul_assoc _ (restore x y q.z),mul_assoc _ (sectionG p.a) (restore x y q.z),
      restore_center q.z (sectionG p.a)]
    group)

theorem back_forward (h : Generates x y) (u : Universal G) :
    back h (forward h u) = u := by
  have he : (back h).comp (forward h) = MonoidHom.id (Universal G) := by
    apply universal_ext
    intro a
    rw [MonoidHom.comp_apply,forward_sec]
    change restore x y 1 * sectionG a = sectionG a
    rw [map_one,one_mul]
  exact DFunLike.congr_fun he u

theorem forward_restore (h : Generates x y) (z : Symbols x y) :
    forward h (restore x y z) = embed h z := by
  have he : (forward h).comp (restore x y) = embed h := by
    apply symbol_ext
    intro a b
    rw [MonoidHom.comp_apply,restore_symbol,map_mul,map_mul,map_inv,forward_sec,
      forward_sec,forward_sec,prod_basic,mul_inv_cancel_right]
  exact DFunLike.congr_fun he z

theorem forward_back (h : Generates x y) (p : Pack h) :
    forward h (back h p) = p := by
  change forward h (restore x y p.z * sectionG p.a) = p
  rw [map_mul,forward_restore,forward_sec,factor]

theorem forward_inj (h : Generates x y) : Function.Injective (forward h) :=
  Function.LeftInverse.injective (back_forward h)

end

/-! ## The degree condition -/

noncomputable section
variable {G : Type} [Group G] {x y : G}

theorem weight_basic (h : Generates x y) (a : G) :
    weight h (basic h a) = letter a := by
  change degree x y 1 * letter a = _
  rw [map_one,one_mul]

theorem zero_weight (h : Generates x y) (u : Universal G) :
    u ∈ commutator (Universal G) ↔ weight h (forward h u) = 1 := by
  refine ⟨fun hu => Abelianization.commutator_subset_ker ((weight h).comp (forward h)) hu,?_⟩
  intro hu
  let l := linear (fun g : G => Abelianization.of (sectionG g))
  have he : l.comp ((weight h).comp (forward h)) = Abelianization.of := by
    apply universal_ext
    intro a
    rw [MonoidHom.comp_apply,MonoidHom.comp_apply,forward_sec,weight_basic]
    exact linear_letter _ _
  rw [← Abelianization.ker_of,← he,MonoidHom.mem_ker,
    MonoidHom.comp_apply,MonoidHom.comp_apply,hu,map_one]

def coords (h : Generates x y) : Exterior G →* Pack h :=
  (forward h).comp (commutator (Universal G)).subtype

def first (G : Type) [Group G] : Exterior G →* G :=
  (projU G).comp (commutator (Universal G)).subtype

def second (h : Generates x y) (g : Exterior G) := (coords h g).z

theorem coords_a (h : Generates x y) (g : Exterior G) :
    (coords h g).a = first G g := forward_a h g.val

theorem coords_inj (h : Generates x y) : Function.Injective (coords h) :=
  fun _ _ he => Subtype.ext (forward_inj h he)

theorem in_first (g : Exterior G) : first G g ∈ commutator G := by
  rw [← image_derived]
  exact ⟨g.val,g.property,rfl⟩

theorem onto_first {a : G} (ha : a ∈ commutator G) : ∃ g : Exterior G, first G g = a := by
  rw [← image_derived] at ha
  obtain ⟨u,hu,rfl⟩ := ha
  exact ⟨⟨u,hu⟩,rfl⟩

theorem coordinates (h : Generates x y) (a : G) (z : Symbols x y) :
    (a ∈ commutator G ∧ degree x y z * letter a = 1) ↔
      ∃! g, first G g = a ∧ second h g = z := by
  have inj (u v : Exterior G) (hp : first G u = first G v) (hz : second h u = second h v) :
      u = v :=
    coords_inj h (Pack.ext (by rw [coords_a,coords_a,hp]) hz)
  constructor
  · rintro ⟨_,hw⟩
    let p : Pack h := ⟨a,z⟩
    have hu : back h p ∈ commutator (Universal G) := by
      rw [zero_weight h,forward_back]
      exact hw
    let g : Exterior G := ⟨back h p,hu⟩
    have he : coords h g = p := forward_back h p
    have ha : first G g = a := by rw [← coords_a h,he]
    have hz : second h g = z := congrArg Pack.z he
    exact ⟨g,⟨ha,hz⟩,fun u h' => inj u g (h'.1.trans ha.symm) (h'.2.trans hz.symm)⟩
  · rintro ⟨g,⟨rfl,rfl⟩,_⟩
    refine ⟨in_first g,?_⟩
    rw [← coords_a h]
    exact (zero_weight h g.val).mp g.property

theorem second_mul (h : Generates x y) (u v : Exterior G) :
    second h (u*v) = second h u * second h v * symbol x y (first G u) (first G v) := by
  unfold second
  rw [map_mul,pack_z,coords_a,coords_a]

end

/-! ## Derived subgroup and abelianization -/

noncomputable section
variable {G : Type} [Group G] {x y : G} {h : Generates x y}

def Meta (G : Type) [Group G] : Prop :=
  ∀ a ∈ commutator G, ∀ b ∈ commutator G, a*b=b*a

theorem comm_mem (a b : G) : ⁅a,b⁆ ∈ commutator G :=
  Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)

theorem pack_comm (p q : Pack h) (he : p.a*q.a=q.a*p.a) :
    ⁅p,q⁆ = embed h (skew x y p.a q.a) := by
  have hc : p*q = embed h (skew x y p.a q.a) * (q*p) := by
    rw [embed_act]
    apply Pack.ext
    · exact he
    · change (p*q).z = skew x y p.a q.a * (q*p).z
      rw [pack_z,pack_z,skew,mul_comm q.z p.z, mul_left_comm (_ / _), div_mul_cancel]
  rw [commutatorElement_def,hc]
  group

theorem coord_comm (h : Generates x y) (hm : Meta G) (g k : Exterior G) :
    coords h ⁅g,k⁆ = embed h (skew x y (first G g) (first G k)) := by
  have he : (coords h g).a * (coords h k).a = (coords h k).a * (coords h g).a := by
    rw [coords_a,coords_a]
    exact hm _ (in_first g) _ (in_first k)
  rw [map_commutatorElement,pack_comm _ _ he,coords_a,coords_a]

theorem skew_image (h : Generates x y) (hm : Meta G) :
    (commutator (Exterior G)).map (coords h) = (diag x y).map (embed h) := by
  apply le_antisymm
  · apply Subgroup.map_le_iff_le_comap.mpr
    apply Subgroup.commutator_le.mpr
    intro u _ v _
    rw [Subgroup.mem_comap,coord_comm h hm]
    apply Subgroup.mem_map_of_mem
    exact Subgroup.subset_closure ⟨_,in_first u,_,in_first v,rfl⟩
  · apply Subgroup.map_le_iff_le_comap.mpr
    apply (Subgroup.closure_le _).mpr
    rintro _ ⟨a,ha,b,hb,rfl⟩
    obtain ⟨u,rfl⟩ := onto_first ha
    obtain ⟨v,rfl⟩ := onto_first hb
    exact ⟨_,comm_mem u v,coord_comm h hm u v⟩

def derived_iso (h : Generates x y) (hm : Meta G) :
    ↥(commutator (Exterior G)) ≃* ↥(diag x y) :=
  ((commutator (Exterior G)).equivMapOfInjective (coords h) (coords_inj h)).trans
    ((MulEquiv.subgroupCongr (skew_image h hm)).trans
      ((diag x y).equivMapOfInjective (embed h) (embed_injective h)).symm)

theorem compare_pack (p q : Pack h) :
    p/q ∈ (diag x y).map (embed h) ↔ p.a = q.a ∧ p.z/q.z ∈ diag x y := by
  constructor
  · rintro ⟨z,hz,he⟩
    have e := div_eq_iff_eq_mul.mp he.symm
    rw [embed_act] at e
    rw [e]
    refine ⟨rfl,?_⟩
    change z * q.z / q.z ∈ diag x y
    rw [mul_div_cancel_right]
    exact hz
  · rintro ⟨he,hz⟩
    refine ⟨_,hz,?_⟩
    symm
    rw [div_eq_iff_eq_mul,embed_act,div_mul_cancel]
    exact Pack.ext he rfl

theorem ab_eq (h : Generates x y) (hm : Meta G) (u v : Exterior G) :
    Abelianization.of u = Abelianization.of v ↔
      first G u = first G v ∧ second h u / second h v ∈ diag x y := by
  rw [← div_eq_one,← map_div,← MonoidHom.mem_ker,Abelianization.ker_of,
    ← Subgroup.mem_map_iff_mem (coords_inj h),skew_image h hm,map_div,compare_pack,
    coords_a,coords_a]
  rfl

end

/-! ## The commutator orbit -/

noncomputable section
variable {G : Type} [Group G] {x y : G} {h : Generates x y}

theorem generated_comm {B : Type} [Group B] (h : Generates x y)
    (f : G →* B) (hxy : Commute (f x) (f y)) (a b : G) : Commute (f a) (f b) := by
  have first_gen (c : G) (hc : c ∈ ({x,y} : Set G)) (d : G) :
      Commute (f c) (f d) := by
    induction h.mem d using Subgroup.closure_induction with
    | mem g hg =>
      simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hc hg
      rcases hc with rfl|rfl <;> rcases hg with rfl|rfl
      · exact Commute.refl _
      · exact hxy
      · exact hxy.symm
      · exact Commute.refl _
    | one => rw [map_one]; exact Commute.one_right _
    | mul i j _ _ hi hj => rw [map_mul]; exact hi.mul_right hj
    | inv i _ hi => rw [map_inv]; exact hi.inv_right
  induction h.mem a using Subgroup.closure_induction with
  | mem c hc => exact first_gen c hc b
  | one => rw [map_one]; exact Commute.one_left _
  | mul i j _ _ hi hj => rw [map_mul]; exact hi.mul_left hj
  | inv i _ hi => rw [map_inv]; exact hi.inv_left

theorem cyclic_derived (h : Generates x y) :
    commutator G = Subgroup.normalClosure ({⁅x,y⁆} : Set G) := by
  let N := Subgroup.normalClosure ({⁅x,y⁆} : Set G)
  let f := QuotientGroup.mk' N
  have hc : Commute (f x) (f y) := by
    rw [← commutatorElement_eq_one_iff_commute,← map_commutatorElement]
    exact (QuotientGroup.eq_one_iff _).mpr (Subgroup.subset_normalClosure (Set.mem_singleton _))
  apply le_antisymm
  · apply Subgroup.commutator_le.mpr
    intro a _ b _
    have he := (generated_comm h f hc a b).commutator_eq
    rw [← map_commutatorElement] at he
    exact (QuotientGroup.eq_one_iff _).mp he
  · apply Subgroup.normalClosure_le_normal
    rw [Set.singleton_subset_iff]
    exact comm_mem x y

theorem embed_conj (p : Pack h) (z : Symbols x y) :
    p * embed h z * p⁻¹ = embed h z := by
  rw [← pack_central (p := embed h z) rfl p,mul_inv_cancel_right]

theorem basic_comm (h : Generates x y) {a b : G} (he : a*b=b*a) :
    ⁅basic h a,basic h b⁆ = embed h (skew x y a b) := pack_comm _ _ he

theorem bilinear (h : Generates x y) {a b c : G} (ha : a*c=c*a) (hb : b*c=c*b) :
    skew x y (a*b) c = skew x y a c * skew x y b c := by
  have he : a*b*c=c*(a*b) := by rw [mul_assoc,hb,←mul_assoc,ha,mul_assoc]
  have hx : ⁅basic h a * basic h b,basic h c⁆ = embed h (skew x y (a*b) c) :=
    pack_comm _ _ he
  apply embed_injective h
  rw [← hx,commutatorElement_mul_left_eq_conj_mul,basic_comm h hb,embed_conj,
    basic_comm h ha,mul_comm (skew x y a c), map_mul]

theorem invariant (h : Generates x y) (g : G) {a b : G} (ha : a*b=b*a) :
    skew x y (g*a*g⁻¹) (g*b*g⁻¹) = skew x y a b := by
  let p := basic h g * basic h a * (basic h g)⁻¹
  let q := basic h g * basic h b * (basic h g)⁻¹
  have he : g*a*g⁻¹ * (g*b*g⁻¹) = g*b*g⁻¹ * (g*a*g⁻¹) := by
    calc
      _ = g*(a*b)*g⁻¹ := by group
      _ = _ := by rw [ha]; group
  have hx : ⁅p,q⁆ = embed h (skew x y (g*a*g⁻¹) (g*b*g⁻¹)) := pack_comm p q he
  apply embed_injective h
  rw [← hx]
  unfold p q
  rw [← conjugate_commutatorElement,basic_comm h ha,embed_conj]

end

/-! ## Compressing the skew symbols -/

noncomputable section
variable {G : Type} [Group G] {x y : G}

theorem conj_mem {a : G} (ha : a ∈ commutator G) (g : G) : g*a*g⁻¹ ∈ commutator G :=
  Subgroup.Normal.conj_mem inferInstance a ha g

theorem reduce_first (h : Generates x y) (hm : Meta G) (S : Subgroup (Symbols x y))
    {b : G} (hb : b ∈ commutator G)
    (he : ∀ g : G, skew x y (g*⁅x,y⁆*g⁻¹) b ∈ S)
    {a : G} (ha : a ∈ commutator G) : skew x y a b ∈ S := by
  have ho : skew x y 1 b = 1 := by
    rw [skew,(neutral h b).2,(neutral h b).1,div_eq_one]
  have mul {u v} (hu : u ∈ commutator G) (hv : v ∈ commutator G) :=
    bilinear h (hm _ hu _ hb) (hm _ hv _ hb)
  rw [cyclic_derived h] at ha
  unfold Subgroup.normalClosure at ha
  induction ha using Subgroup.closure_induction with
  | mem u hu =>
    rw [Group.mem_conjugatesOfSet_iff] at hu
    obtain ⟨w,hw,hc⟩ := hu
    rw [Set.mem_singleton_iff] at hw
    obtain ⟨g,rfl⟩ := isConj_iff.mp hc
    rw [hw]
    exact he g
  | one => rw [ho]; exact S.one_mem
  | mul u v hu hv hi hj =>
    have hu' : u ∈ commutator G := by rw [cyclic_derived h]; exact hu
    have hv' : v ∈ commutator G := by rw [cyclic_derived h]; exact hv
    rw [mul hu' hv']
    exact S.mul_mem hi hj
  | inv u hu hi =>
    have hu' : u ∈ commutator G := by rw [cyclic_derived h]; exact hu
    have e := mul hu' ((commutator G).inv_mem hu')
    rw [mul_inv_cancel,ho] at e
    rw [← mul_eq_one_iff_inv_eq.mp e.symm]
    exact S.inv_mem hi

theorem reverse_skew {a b : G} {S : Subgroup (Symbols x y)} (he : skew x y a b ∈ S) :
    skew x y b a ∈ S := by
  simpa only [skew,inv_div] using S.inv_mem he

theorem same_action (hm : Meta G) {a : G} (ha : a ∈ commutator G)
    {u v : G} (he : Abelianization.of u = Abelianization.of v) :
    u*a*u⁻¹ = v*a*v⁻¹ := by
  have hv : v⁻¹*u ∈ commutator G := by
    rw [← Abelianization.ker_of,MonoidHom.mem_ker,map_mul,map_inv,he,inv_mul_cancel]
  have hc := hm _ hv _ ha
  calc
    _ = v*(v⁻¹*u*a)*u⁻¹ := by group
    _ = _ := by rw [hc]; group

theorem orbit_pair (h : Generates x y) (hm : Meta G)
    (r : Abelianization G → G) (hr : ∀ q, Abelianization.of (r q) = q) (g k : G) :
    skew x y (g*⁅x,y⁆*g⁻¹) (k*⁅x,y⁆*k⁻¹) ∈ orbit x y r := by
  let w := ⁅x,y⁆
  have hw : w ∈ commutator G := comm_mem x y
  have hk := conj_mem hw (g⁻¹*k)
  have he := invariant h g (hm _ hw _ hk)
  have hs : g*(g⁻¹*k*w*(g⁻¹*k)⁻¹)*g⁻¹ = k*w*k⁻¹ := by group
  rw [hs] at he
  change skew x y (g*w*g⁻¹) (k*w*k⁻¹) ∈ _
  rw [he,same_action hm hw (hr (Abelianization.of (g⁻¹*k))).symm]
  exact Subgroup.subset_closure (Set.mem_range_self _)

theorem orbit_eq (h : Generates x y) (hm : Meta G)
    (r : Abelianization G → G) (hr : ∀ q, Abelianization.of (r q) = q) :
    orbit x y r = diag x y := by
  apply le_antisymm
  · apply (Subgroup.closure_le _).mpr
    rintro _ ⟨q,rfl⟩
    exact Subgroup.subset_closure ⟨_,comm_mem x y,_,conj_mem (comm_mem x y) (r q),rfl⟩
  · apply (Subgroup.closure_le _).mpr
    rintro _ ⟨a,ha,b,hb,rfl⟩
    refine reduce_first h hm (orbit x y r) hb (fun g => ?_) ha
    apply reverse_skew
    exact reduce_first h hm _ (conj_mem (comm_mem x y) g) (fun k => orbit_pair h hm r hr k g) hb

end
end TwoColumns

open TwoColumns

theorem OMA.solution : type_of% @OMA.S_mo_278993.main := by
  intro G _ _ x y h hm
  exact ⟨all_columns h,orbit_eq h hm,⟨derived_iso h hm⟩,first G,second h,coordinates h,
    second_mul h,ab_eq h hm⟩
