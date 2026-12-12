import OMAStatements.S_mo_469530

/-! ## Dot transposition and the cleared intertwiner -/

namespace Dots469
open OMA.S_mo_469530 Finset MvPolynomial
open scoped Classical
noncomputable section

variable {I T H : Type} [DecidableEq I] [Fintype I] [Ring H] (d : Data I T H)

omit [DecidableEq I] [Fintype I] in
lemma act_one (p : A I) : act 1 p = p := by
  change rename id p = _
  rw [rename_id]
  rfl

omit [DecidableEq I] [Fintype I] in
lemma act_mul (g h : G I) (p : A I) : act g (act h p) = act (g*h) p := by
  unfold act
  rw [rename_rename]
  rfl

omit [DecidableEq I] [Fintype I] in
lemma inj_act (g : G I) : Function.Injective (act g) :=
  rename_injective _ g.injective

lemma regular : D I ≠ 0 := by
  apply prod_ne_zero_iff.mpr
  intro z _
  unfold gap
  split
  · exact one_ne_zero
  · exact sub_ne_zero.mpr fun e => by apply_assumption; exact X_injective e

lemma invariant (g : G I) : act g (D I) = D I := by
  unfold act D
  rw [map_prod]
  apply Fintype.prod_equiv (Equiv.prodCongr g g)
  intro z
  by_cases e : z.1 = z.2 <;> simp [gap,e]

lemma clear (t : T) : omitGap d t * (X (d.b t) - X (d.a t)) = D I := by
  have e := prod_erase_mul (univ : Finset (I × I)) gap (mem_univ (d.b t,d.a t))
  rw [show gap (d.b t,d.a t) = X (d.b t) - X (d.a t) by simp [gap,d.ne]] at e
  exact e

omit [Fintype I] in
lemma dot_swap (p q : A I) (v : H) :
    d.dot p * (d.dot q * v) = d.dot q * (d.dot p * v) := by
  rw [← mul_assoc,← map_mul,mul_comm p,map_mul,mul_assoc]

lemma u_dot (t : T) (i : I) : u d t * d.dot (X i) =
    d.dot (X (swap d t i)) * u d t := by
  have h : d.dot (D I) =
      d.dot (omitGap d t) * d.dot (X (d.b t)) - d.dot (omitGap d t) * d.dot (X (d.a t)) := by
    rw [← mul_sub,← map_sub,← map_mul,clear]
  unfold u swap
  rw [sub_mul, mul_assoc, d.cross, mul_add,dot_swap, mul_sub, ← mul_assoc,
    show d.dot (X (Equiv.swap (d.a t) (d.b t) i)) * d.dot (omitGap d t) =
      d.dot (omitGap d t) * d.dot (X (Equiv.swap (d.a t) (d.b t) i)) by
      rw [← map_mul,mul_comm,map_mul]]
  by_cases hb : i = d.b t
  · subst i
    rw [Equiv.swap_apply_right,if_pos rfl,mul_one]
    abel_nf
    rw [h]
    abel
  by_cases ha : i = d.a t
  · subst i
    rw [Equiv.swap_apply_left,if_neg hb,if_pos rfl,mul_neg_one,h]
    abel
  rw [Equiv.swap_apply_of_ne_of_ne ha hb, if_neg hb,if_neg ha,mul_zero,add_zero]

lemma intertwine (t : T) (p : A I) : u d t * d.dot p =
    d.dot (act (swap d t) p) * u d t := by
  unfold act
  induction p using MvPolynomial.induction_on with
  | C c =>
    rw [rename_C]
    unfold u
    rw [sub_mul,mul_assoc,d.scalar,dot_swap,mul_sub,← mul_assoc,← map_mul,mul_comm (C c),map_mul]
    rw [← map_mul d.dot (omitGap d t), mul_comm (omitGap d t), map_mul]
  | add p q hp hq => rw [map_add,mul_add,hp,hq,map_add,map_add,add_mul]
  | mul_X p i hp =>
    rw [map_mul,← mul_assoc,hp,mul_assoc,u_dot,map_mul,rename_X,map_mul,mul_assoc]

end
end Dots469

/-! ## Orbit expansion with a common polynomial denominator -/

namespace Dots469
open OMA.S_mo_469530 Finset MvPolynomial
open scoped Classical
noncomputable section

variable {I T H : Type} [DecidableEq I] [Fintype I] [Ring H] (d : Data I T H)

def combine (F : A I) (p : G I → H) := ∑ g, d.dot (act g F) * p g

lemma combine_dot (F r : A I) (p : G I → H) :
    combine d F (fun g => d.dot r * p g) = d.dot r * combine d F p := by
  unfold combine
  rw [mul_sum]
  exact sum_congr rfl fun g _ => dot_swap d _ _ _

lemma combine_add (F : A I) (p q : G I → H) :
    combine d F (fun g => p g + q g) = combine d F p + combine d F q := by
  simp [combine, mul_add,sum_add_distrib]

lemma combine_u (F : A I) (t : T) (p : G I → H) :
    combine d F (fun g => u d t * p ((swap d t)⁻¹ * g)) = u d t * combine d F p := by
  unfold combine
  rw [mul_sum]
  symm
  refine Fintype.sum_equiv (Equiv.mulLeft (swap d t)) _ _ fun g => ?_
  rw [← mul_assoc, intertwine, act_mul, mul_assoc]
  change _ = d.dot (act (swap d t * g) F) * (u d t * p ((swap d t)⁻¹ * (swap d t * g)))
  rw [inv_mul_cancel_left]

lemma join_step (t : T) (k : ℕ) (y : H) :
    d.dot (D I ^ (k+1)) * (d.s t * y) =
      u d t * (d.dot (D I ^ k) * y) + d.dot (omitGap d t) * (d.dot (D I ^ k) * y) := by
  have h : act (swap d t) (D I ^ k) = D I ^ k := by
    change rename _ _ = _
    rw [map_pow]
    exact congrArg (· ^ k) (invariant _)
  rw [← mul_assoc (u d t),intertwine,h,mul_assoc,dot_swap d (omitGap d t),
    ← mul_add,← add_mul,u, sub_add_cancel,pow_succ,map_mul]
  simp only [mul_assoc]

lemma join_plus (k l : ℕ) (y z : H) : d.dot (D I ^ (k+l)) * (y+z) =
    d.dot (D I ^ l) * (d.dot (D I ^ k) * y) +
    d.dot (D I ^ k) * (d.dot (D I ^ l) * z) := by
  rw [pow_add, map_mul, mul_add,mul_assoc,mul_assoc,dot_swap d (D I ^ l)]

lemma expansion (v : Input I T) (R : H) (F : A I) :
    d.dot (D I ^ count v) * (value d v * d.dot F * R) = combine d F (parts d R v) := by
  induction v with
  | dot p =>
    simp only [value,count,pow_zero,map_one,one_mul,combine,parts,mul_ite,mul_zero,
      sum_ite_eq',mem_univ,if_true,act_one]
    rw [mul_assoc,dot_swap]
  | plus v w hv hw =>
    rw [value,count,add_mul,add_mul,join_plus,hv,hw]
    change _ = combine d F (fun g =>
      d.dot (D I ^ count w) * parts d R v g + d.dot (D I ^ count v) * parts d R w g)
    rw [combine_add,combine_dot,combine_dot]
  | step t v hv =>
    rw [value,count,mul_assoc (d.s t), mul_assoc (d.s t), join_step, hv]
    change _ = combine d F (fun g => u d t * parts d R v ((swap d t)⁻¹ * g) +
      d.dot (omitGap d t) * parts d R v g)
    rw [combine_add,combine_u,combine_dot]

lemma coordinates (v : Input I T) (R B : H) (F : A I) :
    value d v * d.dot F * R = B ↔
      ∀ w, ∑ g, act g F * d.normal (parts d R v g) w = D I ^ count v * d.normal B w := by
  have fmt (w : G I) :
      D I ^ count v * d.normal (value d v * d.dot F * R) w =
      ∑ g, act g F * d.normal (parts d R v g) w := by
    rw [← d.pbw, expansion,combine,map_sum,Finset.sum_apply]
    exact sum_congr rfl fun g _ => d.pbw _ _ _
  simp only [← fmt]
  constructor
  · intro h
    rw [h]
    exact fun _ => rfl
  · intro h
    apply d.faithful
    funext w
    exact mul_left_cancel₀ (pow_ne_zero _ regular) (h w)

end
end Dots469

/-! ## Orbit consistency by averaging, without inverting the discriminant -/

namespace Dots469
open OMA.S_mo_469530 Finset MvPolynomial
open scoped Classical
noncomputable section

variable {I T H : Type} [DecidableEq I] [Fintype I] [Ring H] (d : Data I T H)

omit [DecidableEq I] [Fintype I] in
lemma perm_sum {J : Type} [Fintype J] (g : G I) (z : J → A I) :
    act g (∑ i, z i) = ∑ i, act g (z i) := map_sum _ _ _

omit [DecidableEq I] [Fintype I] in
lemma perm_prod (g : G I) (p q : A I) : act g (p*q) = act g p * act g q := map_mul _ _ _

lemma cancel_card (z : A I) :
    C (Fintype.card (G I) : ℂ)⁻¹ * ∑ _g : G I, z = z := by
  rw [sum_const,card_univ,nsmul_eq_mul,← mul_assoc]
  rw [← map_natCast (C : ℂ →+* A I), ← map_mul, inv_mul_cancel₀, map_one,one_mul]
  exact Nat.cast_ne_zero.mpr Fintype.card_ne_zero

lemma left_inverse (F : A I) : recover (fun g => C (act g F)) = F := by
  simp only [recover,constantCoeff_C,act_mul,inv_mul_cancel,act_one]
  exact cancel_card _

lemma propagate (F : A I) (m : G I → A I) (b : A I)
    (h : ∑ g, act g F * m g = b) (t : G I) :
    ∑ g, act g F * act t (m (t⁻¹ * g)) = act t b := by
  rw [← h, perm_sum]
  symm
  refine Fintype.sum_equiv (Equiv.mulLeft t) _ _ fun g => ?_
  change _ = act (t * g) F * act t (m (t⁻¹ * (t*g)))
  rw [perm_prod,act_mul,inv_mul_cancel_left]

lemma project (m : G I → A I) (b : A I) (c : G I → Aux I)
    (h : ∀ t, ∑ g, constantCoeff (c g) * act t (m (t⁻¹ * g)) = act t b) :
    ∑ g, act g (recover c) * m g = b := by
  have e : ∀ t, ∑ g, act t⁻¹ (constantCoeff (c (t*g))) * m g = b := by
    intro t
    apply inj_act t
    rw [perm_sum,← h]
    refine Fintype.sum_equiv (Equiv.mulLeft t) _ _ fun g => ?_
    change _ = constantCoeff (c (t*g)) * act t (m (t⁻¹ * (t*g)))
    rw [perm_prod,act_mul,mul_inv_cancel,act_one,inv_mul_cancel_left]
  have proj : ∀ g, act g (recover c) = C (Fintype.card (G I) : ℂ)⁻¹ *
      ∑ t, act t⁻¹ (constantCoeff (c (t * g))) := by
    intro g
    unfold recover
    rw [perm_prod,perm_sum,show act g (C (Fintype.card (G I) : ℂ)⁻¹) =
      C (Fintype.card (G I) : ℂ)⁻¹ from rename_C _ _]
    congr 1
    symm
    refine Fintype.sum_equiv (Equiv.mulRight g) _ _ fun t => ?_
    change _ = act g (act (t*g)⁻¹ (constantCoeff (c (t*g))))
    rw [act_mul,mul_inv_rev,← mul_assoc,mul_inv_cancel,one_mul]
  simp only [proj,mul_assoc]
  rw [← mul_sum]
  simp only [sum_mul]
  rw [sum_comm]
  simp only [e]
  exact cancel_card _

end
end Dots469

/-! ## Reading the linear part of an arbitrary ideal certificate -/

namespace Dots469
open OMA.S_mo_469530 Finset MvPolynomial
open scoped Classical
noncomputable section

variable {I T H : Type} [DecidableEq I] [Fintype I] [Ring H] (d : Data I T H)

lemma unpack (p : Aux I) (a : Row I → A I) (j : Row I) :
    coeff (Finsupp.single j 1) (p * pack a) = constantCoeff p * a j := by
  rw [pack,mul_sum,coeff_sum]
  rw [sum_eq_single j]
  · rw [← mul_assoc, coeff_mul_X']
    simp only [tsub_self]
    simp [← constantCoeff_eq]
  · intro i _ ne
    rw [← mul_assoc, coeff_mul_X']
    simp [ne]
  · simp

lemma system_of_pack (a : G I → Row I → A I) (b : Row I → A I) (c : G I → Aux I)
    (h : ∑ g, c g * pack (a g) = pack b) (j : Row I) :
    ∑ g, constantCoeff (c g) * a g j = b j := by
  have hh := congrArg (coeff (Finsupp.single j 1)) h
  rw [coeff_sum, ← one_mul (pack b),unpack] at hh
  simpa only [unpack,map_one,one_mul] using hh

lemma pack_of_system (a : G I → Row I → A I) (b : Row I → A I) (c : G I → A I)
    (h : ∀ j, ∑ g, c g * a g j = b j) :
    ∑ g, C (c g) * pack (a g) = pack b := by
  simp only [pack,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [← h, map_sum, sum_mul]
  simp [mul_assoc]

end
end Dots469

/-! ## Finite universal remainder test over the field -/

namespace Dots469
open OMA.S_mo_469530 Finset MvPolynomial
open scoped Classical
noncomputable section

variable {I T H : Type} [DecidableEq I] [Fintype I] [Ring H] (d : Data I T H)

variable {J : Type} [Finite J]

lemma minima (s : Set (J →₀ ℕ)) :
    ∃ E : Finset (J →₀ ℕ), (∀ b ∈ E, b ∈ s) ∧ ∀ a ∈ s, ∃ b ∈ E, b ≤ a := by
  let B := {b | Minimal (fun x => x ∈ s) b}
  have fin : B.Finite := by
    by_contra e
    let f := Set.Infinite.natEmbedding B e
    obtain ⟨i,j,hij,le⟩ := WellQuasiOrderedLE.wqo (fun i => (f i).val)
    have rev : (f j).val ≤ (f i).val := (f j).property.2 (f i).property.1 le
    exact hij.ne (f.injective (Subtype.ext (le_antisymm le rev)))
  refine ⟨fin.toFinset, fun b hb => ?_, fun a ha => ?_⟩
  · exact (show b ∈ B from fin.mem_toFinset.mp hb).1
  · obtain ⟨b,le,hb⟩ := (Set.isPWO_of_wellQuasiOrderedLE s).exists_le_minimal ha
    exact ⟨b,fin.mem_toFinset.mpr hb,le⟩

lemma division (L : Ideal (A J)) :
    ∃ E : Finset (J →₀ ℕ),
      (∀ x, ∃ y ∈ L, ∀ a ∈ (x-y).support, ∀ b ∈ E, ¬ b ≤ a) ∧
      ∀ x ∈ L, (∀ a ∈ x.support, ∀ b ∈ E, ¬ b ≤ a) → x = 0 := by
  obtain ⟨n,⟨e⟩⟩ := Finite.exists_equiv_fin J
  let := LinearOrder.lift' e e.injective
  let m : MonomialOrder J := MonomialOrder.lex
  let s := {a | ∃ p ∈ L, p ≠ 0 ∧ m.degree p = a}
  obtain ⟨E,sub,cov⟩ := minima s
  have select : ∀ b : E, ∃ p ∈ L, p ≠ 0 ∧ m.degree p = b.val :=
    fun b => sub _ b.property
  choose p hp hn he using select
  have units : ∀ b, IsUnit (m.leadingCoeff (p b)) :=
    fun b => isUnit_iff_ne_zero.mpr (MonomialOrder.leadingCoeff_ne_zero_iff.mpr (hn b))
  refine ⟨E, ?_, ?_⟩
  · intro x
    obtain ⟨q,r,ex,_,hr⟩ := MonomialOrder.div units x
    let y := Finsupp.linearCombination (A J) p q
    have hy : y ∈ L := by
      unfold y
      rw [Finsupp.linearCombination_apply]
      exact L.sum_mem fun b _ => L.mul_mem_left _ (hp b)
    refine ⟨y,hy,?_⟩
    have er : x - y = r := by rw [ex]; exact add_sub_cancel_left y r
    rw [er]
    intro a ha b hb
    rw [← show m.degree (p ⟨b,hb⟩) = b from he _]
    exact hr _ ha _
  · intro x hx hr
    by_contra hn
    obtain ⟨b,hb,le⟩ := cov (m.degree x) ⟨x,hx,hn,rfl⟩
    exact hr _ (MonomialOrder.degree_mem_support hn) _ hb le

end
end Dots469

/-! ## Exact obstruction and reconstruction in the Hecke algebra -/

namespace Dots469
open OMA.S_mo_469530 Finset MvPolynomial
open scoped Classical
noncomputable section

variable {I T H : Type} [DecidableEq I] [Fintype I] [Ring H] (d : Data I T H)

lemma to_certificate (v : Input I T) (R B : H) (F : A I) (h : value d v * d.dot F * R = B) :
    ∑ g, C (act g F) * column d v R g = rhs d v B := by
  unfold column rhs
  apply pack_of_system
  intro j
  exact propagate F (fun g => d.normal (parts d R v g) j.2) _
    ((coordinates d v R B F).mp h j.2) j.1

lemma from_certificate (v : Input I T) (R B : H) (c : G I → Aux I)
    (h : ∑ g, c g * column d v R g = rhs d v B) :
    value d v * d.dot (recover c) * R = B := by
  apply (coordinates d v R B _).mpr
  intro w
  apply project
  intro t
  unfold column rhs at h
  exact system_of_pack _ _ c h (t,w)

lemma all_answers (v : Input I T) (R : H) (F : A I) (B : H) :
    value d v * d.dot F * R = B ↔
    ∃ c : G I → Aux I, ∑ g, c g * column d v R g = rhs d v B ∧ recover c = F := by
  constructor
  · intro h
    exact ⟨_,to_certificate d v R B F h, left_inverse F⟩
  · rintro ⟨c,h,rfl⟩
    exact from_certificate d v R B c h

lemma obstruction (v : Input I T) (R B : H) :
    (∃ F, value d v * d.dot F * R = B) ↔
      rhs d v B ∈ Ideal.span (Set.range (column d v R)) := by
  rw [Ideal.mem_span_range_iff_exists_fun]
  constructor
  · rintro ⟨F,h⟩
    exact ⟨_,to_certificate d v R B F h⟩
  · rintro ⟨c,h⟩
    exact ⟨_,from_certificate d v R B c h⟩

end
end Dots469

/-! ## Flattening the dot and auxiliary polynomial rings -/

namespace Dots469
open OMA.S_mo_469530 Finset MvPolynomial
open scoped Classical
noncomputable section

variable {I T H : Type} [DecidableEq I] [Fintype I] [Ring H] (d : Data I T H)

omit [DecidableEq I] in
lemma flat_test (L : Ideal (Aux I)) :
    ∃ E, (∀ x, ∃ y ∈ L, reduced E (x-y)) ∧ ∀ x ∈ L, reduced E x → x = 0 := by
  let f := sumAlgEquiv ℂ (Row I) I
  let K := L.comap f.toRingHom
  obtain ⟨E,ex,no⟩ := division K
  refine ⟨E, ?_, ?_⟩
  · intro x
    obtain ⟨y,hy,h⟩ := ex (f.symm x)
    refine ⟨f y,hy,?_⟩
    change ∀ a ∈ (f.symm _).support, _
    rw [map_sub, f.symm_apply_apply]
    exact h
  · intro x hx hr
    have h : f.symm x ∈ K := by
      change f (f.symm x) ∈ L
      rwa [f.apply_symm_apply]
    have z := no _ h hr
    simpa using congrArg f z

end
end Dots469

open OMA.S_mo_469530 Dots469

theorem OMA.solution : type_of% @OMA.S_mo_469530.main := by
  intro I T H _ _ _ d v R
  refine ⟨expansion d v R, obstruction d v R, all_answers d v R, ?_⟩
  let L := Ideal.span (Set.range (column d v R))
  obtain ⟨E,ex,no⟩ := flat_test L
  refine ⟨E,?_,?_⟩
  · intro b
    obtain ⟨y,hy,h⟩ := ex b
    obtain ⟨c,rfl⟩ := Ideal.mem_span_range_iff_exists_fun.mp hy
    refine ⟨c,_,?_,h⟩
    abel
  intro B c r eq hr
  rw [obstruction,eq]
  have h : ∑ g, c g * column d v R g ∈ L := Ideal.mem_span_range_iff_exists_fun.mpr ⟨c,rfl⟩
  constructor
  · intro hx
    exact no r (by simpa using L.sub_mem hx h) hr
  · rintro rfl
    rwa [add_zero]
