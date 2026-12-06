import OMAStatements.S_mo_349926

namespace MO349926

/-- Element-wise form of: every quotient is centerless. -/
def QC (G : Type*) [Group G] : Prop :=
  ∀ N : Subgroup G, N.Normal → ∀ g : G, (∀ x : G, g * x * g⁻¹ * x⁻¹ ∈ N) → g ∈ N

theorem center_quot_of_QC {G : Type*} [Group G] (h : QC G) (N : Subgroup G) [hN : N.Normal] :
    Subgroup.center (G ⧸ N) = ⊥ := by
  rw [eq_bot_iff]
  intro z hz
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective z
  rw [Subgroup.mem_bot, QuotientGroup.eq_one_iff]
  apply h N hN
  intro x
  rw [← QuotientGroup.eq_one_iff]
  have hc := Subgroup.mem_center_iff.mp hz (x : G ⧸ N)
  simp only [QuotientGroup.mk_mul, QuotientGroup.mk_inv]
  rw [← hc]
  group

theorem commutator_top_of_QC {G : Type*} [Group G] (h : QC G) (g : G) : g ∈ commutator G := by
  have hn : (commutator G).Normal := by
    rw [commutator_def]; infer_instance
  apply h (commutator G) hn
  intro x
  have := Subgroup.commutator_mem_commutator (Subgroup.mem_top g) (Subgroup.mem_top x)
  rwa [commutatorElement_def] at this

theorem QC_pi {I : Type*} [Finite I] {S : Type*} [Group S] [IsSimpleGroup S]
    (hS : Subgroup.center S = ⊥) : QC (I → S) := by
  classical
  intro N hN g hg
  apply Subgroup.pi_mem_of_mulSingle_mem
  intro i
  have hnorm : (N.comap (MonoidHom.mulSingle (fun _ : I => S) i)).Normal := hN.comap _
  have key : ∀ s : S,
      g i * s * (g i)⁻¹ * s⁻¹ ∈ N.comap (MonoidHom.mulSingle (fun _ : I => S) i) := by
    intro s
    rw [Subgroup.mem_comap]
    have := hg (Pi.mulSingle i s)
    convert this using 1
    funext j
    by_cases hj : j = i
    · subst hj; simp
    · simp [Pi.mulSingle_eq_of_ne hj]
  rcases hnorm.eq_bot_or_eq_top with hb | ht
  · have hc : g i ∈ Subgroup.center S := by
      rw [Subgroup.mem_center_iff]
      intro s
      have := key s
      rw [hb, Subgroup.mem_bot, mul_inv_eq_one, mul_inv_eq_iff_eq_mul] at this
      exact this.symm
    rw [hS, Subgroup.mem_bot] at hc
    rw [hc, Pi.mulSingle_one]
    exact N.one_mem
  · have : g i ∈ N.comap (MonoidHom.mulSingle (fun _ : I => S) i) := by
      rw [ht]; trivial
    exact this

/-- The semidirect product of the augmentation module of `(ZMod p)[H]` with `H`. -/
structure Aff (H : Type) [Group H] [Fintype H] (p : ℕ) where
  f : H → ZMod p
  h : H
  hf : ∑ x, f x = 0

namespace Aff

variable {H : Type} [Group H] [Fintype H] {p : ℕ}

theorem ext' {a b : Aff H p} (h1 : a.f = b.f) (h2 : a.h = b.h) : a = b := by
  cases a; cases b; simp_all

instance instMulAff : Mul (Aff H p) :=
  ⟨fun a b => ⟨fun x => a.f x + b.f (a.h⁻¹ * x), a.h * b.h, by
    rw [Finset.sum_add_distrib, a.hf, zero_add, ← b.hf]
    exact Equiv.sum_comp (Equiv.mulLeft a.h⁻¹) b.f⟩⟩

instance instOneAff : One (Aff H p) := ⟨⟨fun _ => 0, 1, by simp⟩⟩

instance instInvAff : Inv (Aff H p) :=
  ⟨fun a => ⟨fun x => - a.f (a.h * x), a.h⁻¹, by
    rw [Finset.sum_neg_distrib, neg_eq_zero, ← a.hf]
    exact Equiv.sum_comp (Equiv.mulLeft a.h) a.f⟩⟩

theorem mul_f0 (a b : Aff H p) : (a * b).f = fun x => a.f x + b.f (a.h⁻¹ * x) := rfl
theorem mul_h0 (a b : Aff H p) : (a * b).h = a.h * b.h := rfl
theorem one_f0 : (1 : Aff H p).f = fun _ => 0 := rfl
theorem one_h0 : (1 : Aff H p).h = 1 := rfl
theorem inv_f0 (a : Aff H p) : (a⁻¹).f = fun x => - a.f (a.h * x) := rfl
theorem inv_h0 (a : Aff H p) : (a⁻¹).h = a.h⁻¹ := rfl

instance instGroupAff : Group (Aff H p) :=
  Group.ofLeftAxioms
    (by
      intro a b c
      apply ext'
      · funext x
        simp only [mul_f0, mul_h0, mul_inv_rev, mul_assoc, add_assoc]
      · simp only [mul_h0, mul_assoc])
    (by
      intro a
      apply ext'
      · funext x
        simp only [mul_f0, one_f0, one_h0, inv_one, one_mul, zero_add]
      · simp only [mul_h0, one_h0, one_mul])
    (by
      intro a
      apply ext'
      · funext x
        simp only [mul_f0, inv_f0, inv_h0, inv_inv, one_f0, neg_add_cancel]
      · simp only [mul_h0, inv_h0, one_h0, inv_mul_cancel])

@[simp] theorem mul_f (a b : Aff H p) : (a * b).f = fun x => a.f x + b.f (a.h⁻¹ * x) := rfl
@[simp] theorem mul_h (a b : Aff H p) : (a * b).h = a.h * b.h := rfl
@[simp] theorem one_f : (1 : Aff H p).f = fun _ => 0 := rfl
@[simp] theorem one_h : (1 : Aff H p).h = 1 := rfl
@[simp] theorem inv_f (a : Aff H p) : (a⁻¹).f = fun x => - a.f (a.h * x) := rfl
@[simp] theorem inv_h (a : Aff H p) : (a⁻¹).h = a.h⁻¹ := rfl

theorem finite_aff [NeZero p] : Finite (Aff H p) :=
  Finite.of_injective (fun a : Aff H p => (a.f, a.h)) (by
    intro a b hab
    simp only [Prod.mk.injEq] at hab
    exact ext' hab.1 hab.2)

/-- Projection onto `H`. -/
def rightHom : Aff H p →* H where
  toFun := Aff.h
  map_one' := rfl
  map_mul' := fun _ _ => rfl

/-- Inclusion of `H`. -/
def inr (y : H) : Aff H p := ⟨fun _ => 0, y, by simp⟩

@[simp] theorem inr_f (y : H) : (inr y : Aff H p).f = fun _ => 0 := rfl
@[simp] theorem inr_h (y : H) : (inr y : Aff H p).h = y := rfl
@[simp] theorem rightHom_apply (a : Aff H p) : rightHom a = a.h := rfl

theorem rightHom_surjective : Function.Surjective (rightHom : Aff H p →* H) :=
  fun y => ⟨inr y, rfl⟩

theorem vert_mem [Fact p.Prime] (hp : Fintype.card H < p) (N : Subgroup (Aff H p))
    (u : Aff H p) (hu : u.h = 1) (hc : ∀ x, u * x * u⁻¹ * x⁻¹ ∈ N) : u ∈ N := by
  let M : AddSubgroup (H → ZMod p) :=
    { carrier := {w | ∃ g ∈ N, g.f = w ∧ g.h = 1}
      zero_mem' := ⟨1, N.one_mem, rfl, rfl⟩
      add_mem' := by
        rintro w1 w2 ⟨g1, h1, rfl, e1⟩ ⟨g2, h2, rfl, e2⟩
        refine ⟨g1 * g2, N.mul_mem h1 h2, ?_, ?_⟩
        · funext x; simp [e1]
        · simp [e1, e2]
      neg_mem' := by
        rintro w ⟨g, h, rfl, e⟩
        refine ⟨g⁻¹, N.inv_mem h, ?_, ?_⟩
        · funext x; simp [e]
        · simp [e] }
  have hM : ∀ y : H, (fun x => u.f x - u.f (y⁻¹ * x)) ∈ M := by
    intro y
    refine ⟨u * inr y * u⁻¹ * (inr y)⁻¹, hc (inr y), ?_, ?_⟩
    · funext x; simp [hu, sub_eq_add_neg]
    · simp [hu]
  have hsum : (∑ y : H, fun x => u.f x - u.f (y⁻¹ * x)) ∈ M :=
    AddSubgroup.sum_mem M (fun y _ => hM y)
  have hsum' : (∑ y : H, fun x => u.f x - u.f (y⁻¹ * x)) = (Fintype.card H : ZMod p) • u.f := by
    funext x
    rw [Finset.sum_apply]
    have h0 : ∑ y : H, u.f (y⁻¹ * x) = 0 := by
      rw [← u.hf]
      exact Equiv.sum_comp ((Equiv.inv H).trans (Equiv.mulRight x)) u.f
    simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Pi.smul_apply,
      smul_eq_mul, nsmul_eq_mul, h0, sub_zero]
  rw [hsum'] at hsum
  have hne : (Fintype.card H : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    intro hd
    have := Nat.le_of_dvd Fintype.card_pos hd
    omega
  have h3 : u.f ∈ M := by
    have := ZMod.smul_mem hsum ((Fintype.card H : ZMod p)⁻¹)
    rwa [smul_smul, inv_mul_cancel₀ hne, one_smul] at this
  obtain ⟨g, hgN, hgf, hgh⟩ := h3
  have : g = u := ext' hgf (hgh.trans hu.symm)
  rw [← this]; exact hgN

theorem QC_aff [Fact p.Prime] (hp : Fintype.card H < p) (hH : QC H) : QC (Aff H p) := by
  intro N hN g hg
  have h1 : g.h ∈ N.map (rightHom : Aff H p →* H) := by
    apply hH _ (hN.map _ rightHom_surjective)
    intro y
    have := Subgroup.mem_map_of_mem (rightHom : Aff H p →* H) (hg (inr y))
    simpa using this
  obtain ⟨g', hg'N, hg'⟩ := Subgroup.mem_map.mp h1
  have h2 : g * g'⁻¹ ∈ N := by
    apply vert_mem hp N
    · have : g'.h = g.h := hg'
      simp [this]
    · intro x
      have e : g * g'⁻¹ * x * (g * g'⁻¹)⁻¹ * x⁻¹
          = (g * (g'⁻¹ * (x * g' * x⁻¹)) * g⁻¹) * (g * x * g⁻¹ * x⁻¹) := by group
      rw [e]
      exact N.mul_mem (hN.conj_mem _ (N.mul_mem (N.inv_mem hg'N) (hN.conj_mem _ hg'N x)) g) (hg x)
  have e : g = g * g'⁻¹ * g' := by group
  rw [e]; exact N.mul_mem h2 hg'N

/-- The invariant functional attached to a subgroup `K`. -/
def lam (K : Subgroup H) [DecidablePred (· ∈ K)] (g : Aff H p) : ZMod p :=
  ∑ x, if x ∈ K then g.f x else 0

theorem lam_mul (K : Subgroup H) [DecidablePred (· ∈ K)] (a b : Aff H p) (ha : a.h ∈ K) :
    lam K (a * b) = lam K a + lam K b := by
  unfold lam
  have e : ∀ x, (if x ∈ K then (a * b).f x else 0)
      = (if x ∈ K then a.f x else 0) + (if a.h⁻¹ * x ∈ K then b.f (a.h⁻¹ * x) else 0) := by
    intro x
    have hx : a.h⁻¹ * x ∈ K ↔ x ∈ K := K.mul_mem_cancel_left (K.inv_mem ha)
    by_cases hxK : x ∈ K <;> simp [hxK, hx]
  rw [Finset.sum_congr rfl (fun x _ => e x), Finset.sum_add_distrib]
  congr 1
  exact Equiv.sum_comp (Equiv.mulLeft a.h⁻¹) (fun y => if y ∈ K then b.f y else 0)

theorem lam_one (K : Subgroup H) [DecidablePred (· ∈ K)] : lam K (1 : Aff H p) = 0 := by
  simp [lam]

theorem lam_inv (K : Subgroup H) [DecidablePred (· ∈ K)] (a : Aff H p) (ha : a.h ∈ K) :
    lam K a⁻¹ = - lam K a := by
  have := lam_mul K a a⁻¹ ha
  rw [mul_inv_cancel, lam_one] at this
  exact eq_neg_of_add_eq_zero_right this.symm

/-- Membership in the kernel of `lam` restricted to the preimage of `K`. -/
def Good (K : Subgroup H) [DecidablePred (· ∈ K)] (g : Aff H p) : Prop :=
  g.h ∈ K ∧ lam K g = 0

theorem good_comm (K : Subgroup H) [DecidablePred (· ∈ K)] (a b : Aff H p)
    (ha : a.h ∈ K) (hb : b.h ∈ K) : Good K (a * b * a⁻¹ * b⁻¹) := by
  refine ⟨?_, ?_⟩
  · simp only [mul_h, inv_h]
    exact K.mul_mem (K.mul_mem (K.mul_mem ha hb) (K.inv_mem ha)) (K.inv_mem hb)
  · have h1 : (a * b).h ∈ K := K.mul_mem ha hb
    have h2 : (a * b * a⁻¹).h ∈ K := K.mul_mem h1 (K.inv_mem ha)
    rw [lam_mul K _ _ h2, lam_mul K _ _ h1, lam_mul K _ _ ha, lam_inv K a ha, lam_inv K b hb]
    ring

theorem good_prod (K : Subgroup H) [DecidablePred (· ∈ K)] (L : List (Aff H p))
    (hL : ∀ g ∈ L, Good K g) : Good K L.prod := by
  induction L with
  | nil => exact ⟨K.one_mem, lam_one K⟩
  | cons x L ih =>
    rw [List.prod_cons]
    have hx := hL x (List.mem_cons_self)
    have hr := ih (fun g hg => hL g (List.mem_cons_of_mem _ hg))
    refine ⟨K.mul_mem hx.1 hr.1, ?_⟩
    rw [lam_mul K _ _ hx.1, hx.2, hr.2, add_zero]

/-- The element that is not a short product of commutators. -/
def tgt (H : Type) [Group H] [Fintype H] [DecidableEq H] (p : ℕ) : Aff H p :=
  ⟨fun x => (if x = 1 then (Fintype.card H : ZMod p) else 0) - 1, 1, by
    simp [Finset.sum_sub_distrib]⟩

theorem not_good_tgt [DecidableEq H] (hp : Fintype.card H < p) (K : Subgroup H)
    [DecidablePred (· ∈ K)] (z : H) (hz : z ∉ K) : ¬ Good K (tgt H p) := by
  rintro ⟨-, h0⟩
  unfold lam tgt at h0
  have e : ∀ x : H, (if x ∈ K then ((if x = 1 then (Fintype.card H : ZMod p) else 0) - 1) else 0)
      = (if x = 1 then (Fintype.card H : ZMod p) else 0) - (if x ∈ K then 1 else 0) := by
    intro x
    by_cases hxK : x ∈ K
    · simp [hxK]
    · have : x ≠ 1 := fun h => hxK (h ▸ K.one_mem)
      simp [hxK, this]
  simp only [e, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true,
    Finset.sum_boole] at h0
  rw [sub_eq_zero, ZMod.natCast_eq_natCast_iff'] at h0
  have hlt : (Finset.univ.filter (fun x => x ∈ K)).card < Fintype.card H := by
    rw [← Finset.card_univ]
    exact Finset.card_lt_card (Finset.filter_ssubset.mpr ⟨z, Finset.mem_univ z, hz⟩)
  rw [Nat.mod_eq_of_lt hp, Nat.mod_eq_of_lt (hlt.trans hp)] at h0
  omega

end Aff

/-- The subgroup of functions agreeing at two indices. -/
def Dsub {I S : Type} [Group S] (i j : I) : Subgroup (I → S) where
  carrier := {h | h i = h j}
  mul_mem' := by
    intro a b ha hb
    change a i = a j at ha
    change b i = b j at hb
    change a i * b i = a j * b j
    rw [ha, hb]
  one_mem' := rfl
  inv_mem' := by
    intro a ha
    change a i = a j at ha
    change (a i)⁻¹ = (a j)⁻¹
    rw [ha]

theorem general (S : Type) [Group S] [Finite S] [IsSimpleGroup S]
    (hS : Subgroup.center S = ⊥) (n : ℕ) :
    ∃ (G : Type) (_ : Group G) (_ : Finite G),
    (∀ (N : Subgroup G) [N.Normal], Subgroup.center (G ⧸ N) = ⊥) ∧
    ∃ g ∈ commutator G, ¬ ∃ (a b : Fin n → G),
      g = (List.ofFn fun i => a i * b i * (a i)⁻¹ * (b i)⁻¹).prod := by
  classical
  have : Fintype S := Fintype.ofFinite S
  obtain ⟨p, hpl, hpp⟩ := Nat.exists_infinite_primes
    (Fintype.card (Option ((Fin n → S) × (Fin n → S)) → S) + 1)
  have : Fact p.Prime := ⟨hpp⟩
  have : NeZero p := ⟨hpp.ne_zero⟩
  have hlt : Fintype.card (Option ((Fin n → S) × (Fin n → S)) → S) < p := by omega
  have hQH : QC (Option ((Fin n → S) × (Fin n → S)) → S) := QC_pi hS
  have hQ : QC (Aff (Option ((Fin n → S) × (Fin n → S)) → S) p) := Aff.QC_aff hlt hQH
  refine ⟨Aff (Option ((Fin n → S) × (Fin n → S)) → S) p, inferInstance, Aff.finite_aff,
    fun N hN => center_quot_of_QC hQ N, Aff.tgt _ p, commutator_top_of_QC hQ _, ?_⟩
  rintro ⟨a, b, hab⟩
  obtain ⟨i, j, hij, hc⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun i : Option ((Fin n → S) × (Fin n → S)) =>
      ((fun l => (a l).h i, fun l => (b l).h i) : (Fin n → S) × (Fin n → S)))
    (by rw [Fintype.card_option]; exact Nat.lt_succ_self _)
  simp only [Prod.mk.injEq] at hc
  obtain ⟨s, hs⟩ := exists_ne (1 : S)
  have hz : Pi.mulSingle i s ∉ (Dsub i j : Subgroup (Option ((Fin n → S) × (Fin n → S)) → S)) := by
    intro hmem
    have h1 : (Pi.mulSingle i s : Option ((Fin n → S) × (Fin n → S)) → S) i
        = (Pi.mulSingle i s : Option ((Fin n → S) × (Fin n → S)) → S) j := hmem
    rw [Pi.mulSingle_eq_same, Pi.mulSingle_eq_of_ne hij.symm] at h1
    exact hs h1
  apply Aff.not_good_tgt hlt (Dsub i j) _ hz
  rw [hab]
  apply Aff.good_prod
  rw [List.forall_mem_ofFn_iff]
  intro l
  exact Aff.good_comm _ _ _ (congrFun hc.1 l) (congrFun hc.2 l)

end MO349926

theorem OMA.solution : type_of% @OMA.S_mo_349926.main := by
  intro n
  exact MO349926.general (alternatingGroup (Fin 5))
    (alternatingGroup.center_eq_bot (by simp)) n
