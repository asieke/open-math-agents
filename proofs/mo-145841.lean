import OMAStatements.S_mo_145841

open Set Filter Topology Cardinal

namespace OMA.Aux145841

/-- With the identity dynamics, the Birkhoff averages are eventually constant,
so a level set is exactly a fiber of the observable. -/
lemma level_id {X : Type*} (f : X → ℝ) (a : ℝ) :
    OMA.S_mo_145841.level id f a = f ⁻¹' {a} := by
  ext x
  simp only [OMA.S_mo_145841.level, mem_ofPred_eq, mem_preimage, mem_singleton_iff]
  have h : (fun n : ℕ => birkhoffAverage ℝ id f n x) =ᶠ[atTop] fun _ => f x := by
    filter_upwards [eventually_ne_atTop 0] with n hn
    exact Function.IsFixedPt.birkhoffAverage_eq ℝ (f := id) (x := x) rfl f
      (Nat.cast_ne_zero.mpr hn)
  rw [tendsto_congr' h]
  constructor
  · intro h'
    exact tendsto_nhds_unique tendsto_const_nhds h'
  · rintro rfl
    exact tendsto_const_nhds

/-- A bijection from the plane to the line carrying the open right half-plane
onto the positive reals. -/
lemma exists_g : ∃ g : ℝ × ℝ → ℝ, Function.Bijective g ∧ ∀ p, 0 < g p ↔ 0 < p.1 := by
  have h1 : Cardinal.mk ↥((Ioi (0:ℝ)) ×ˢ (univ : Set ℝ)) = Cardinal.mk ↥(Ioi (0:ℝ)) := by
    rw [mk_setProd, mk_Ioi_real, mk_univ_real, continuum_mul_self]
  have h2 : Cardinal.mk ↥((Iic (0:ℝ)) ×ˢ (univ : Set ℝ)) = Cardinal.mk ↥(Iic (0:ℝ)) := by
    rw [mk_setProd, mk_Iic_real, mk_univ_real, continuum_mul_self]
  obtain ⟨e1⟩ := Cardinal.eq.mp h1
  obtain ⟨e2⟩ := Cardinal.eq.mp h2
  have m1 : ∀ p : ℝ × ℝ, 0 < p.1 → p ∈ (Ioi (0:ℝ)) ×ˢ (univ : Set ℝ) :=
    fun p hp => ⟨hp, mem_univ _⟩
  have m2 : ∀ p : ℝ × ℝ, ¬ 0 < p.1 → p ∈ (Iic (0:ℝ)) ×ˢ (univ : Set ℝ) :=
    fun p hp => ⟨not_lt.mp hp, mem_univ _⟩
  have pos1 : ∀ z : ↥((Ioi (0:ℝ)) ×ˢ (univ : Set ℝ)), 0 < ((e1 z : ↥(Ioi (0:ℝ))) : ℝ) :=
    fun z => (e1 z).2
  have npos2 : ∀ z : ↥((Iic (0:ℝ)) ×ˢ (univ : Set ℝ)), ¬ 0 < ((e2 z : ↥(Iic (0:ℝ))) : ℝ) :=
    fun z => not_lt.mpr (e2 z).2
  refine ⟨fun p => if h : 0 < p.1 then ((e1 ⟨p, m1 p h⟩ : ↥(Ioi (0:ℝ))) : ℝ)
    else ((e2 ⟨p, m2 p h⟩ : ↥(Iic (0:ℝ))) : ℝ), ⟨?_, ?_⟩, ?_⟩
  · intro p q hpq
    by_cases hp : 0 < p.1 <;> by_cases hq : 0 < q.1
    · simp only [hp, hq, dif_pos] at hpq
      have := e1.injective (Subtype.ext hpq)
      exact congrArg Subtype.val this
    · simp only [hp, hq, dif_pos, dif_neg, not_false_eq_true] at hpq
      have a1 := pos1 ⟨p, m1 p hp⟩
      rw [hpq] at a1
      exact absurd a1 (npos2 _)
    · simp only [hp, hq, dif_pos, dif_neg, not_false_eq_true] at hpq
      have a1 := pos1 ⟨q, m1 q hq⟩
      rw [← hpq] at a1
      exact absurd a1 (npos2 _)
    · simp only [hp, hq, dif_neg, not_false_eq_true] at hpq
      have := e2.injective (Subtype.ext hpq)
      exact congrArg Subtype.val this
  · intro a
    by_cases ha : 0 < a
    · refine ⟨((e1.symm ⟨a, ha⟩ : ↥((Ioi (0:ℝ)) ×ˢ (univ : Set ℝ))) : ℝ × ℝ), ?_⟩
      have hm : 0 < ((e1.symm ⟨a, ha⟩ : ↥((Ioi (0:ℝ)) ×ˢ (univ : Set ℝ))) : ℝ × ℝ).1 :=
        (e1.symm ⟨a, ha⟩).2.1
      simp only [hm, dif_pos, Subtype.coe_eta, Equiv.apply_symm_apply]
    · have ha' : a ∈ Iic (0:ℝ) := not_lt.mp ha
      refine ⟨((e2.symm ⟨a, ha'⟩ : ↥((Iic (0:ℝ)) ×ˢ (univ : Set ℝ))) : ℝ × ℝ), ?_⟩
      have hm : ¬ 0 < ((e2.symm ⟨a, ha'⟩ : ↥((Iic (0:ℝ)) ×ˢ (univ : Set ℝ))) : ℝ × ℝ).1 :=
        not_lt.mpr (e2.symm ⟨a, ha'⟩).2.1
      simp only [hm, dif_neg, not_false_eq_true, Subtype.coe_eta, Equiv.apply_symm_apply]
  · intro p
    by_cases hp : 0 < p.1
    · simp only [hp, dif_pos, iff_true]
      exact pos1 _
    · simp only [hp, dif_neg, not_false_eq_true, iff_false]
      exact npos2 _

end OMA.Aux145841

theorem OMA.solution : type_of% @OMA.S_mo_145841.main := by
  obtain ⟨g, ⟨ginj, gsurj⟩, hg⟩ := OMA.Aux145841.exists_g
  refine ⟨id, g, ?_, ?_, ?_⟩
  · intro a
    refine ⟨?_, ?_, ?_⟩
    · rw [OMA.Aux145841.level_id]
      exact dimH_subsingleton (fun x hx y hy => hx.trans hy.symm)
    · rw [OMA.Aux145841.level_id]
      exact dimH_subsingleton (fun x hx y hy => ginj (hx.trans hy.symm))
    · rw [OMA.Aux145841.level_id, OMA.Aux145841.level_id]
      constructor
      · intro _
        obtain ⟨p, hp⟩ := gsurj a
        exact ⟨p, hp⟩
      · intro _
        exact ⟨a, rfl⟩
  · have hU : (⋃ (a : ℝ) (_ : 0 < a), OMA.S_mo_145841.level id (id : ℝ → ℝ) a) = Ioi 0 := by
      ext x
      simp [OMA.Aux145841.level_id]
    rw [hU]
    have h := Real.dimH_of_nonempty_interior (s := Ioi (0:ℝ))
      (by rw [interior_Ioi]; exact ⟨1, by simp⟩)
    simpa using h
  · have hU : (⋃ (a : ℝ) (_ : 0 < a), OMA.S_mo_145841.level id g a)
        = {p : ℝ × ℝ | 0 < p.1} := by
      ext p
      simp [OMA.Aux145841.level_id, hg]
    rw [hU]
    have hopen : IsOpen {p : ℝ × ℝ | 0 < p.1} := isOpen_lt continuous_const continuous_fst
    have h := Real.dimH_of_nonempty_interior (s := {p : ℝ × ℝ | 0 < p.1})
      (by rw [hopen.interior_eq]; exact ⟨(1, 0), by simp⟩)
    rw [h]
    simp
