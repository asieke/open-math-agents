import OMAStatements.S_mo_68623

namespace OMA.P_mo_68623

open OMA.S_mo_68623

theorem not_mem_sup (a : ℤ) (ha : a ≤ -2) :
    (Finsupp.single (-1 : ℤ) (1 : ℂ)) ∉ (leftChart ⊔ rightChart a) := by
  intro h
  obtain ⟨y, hy, z, hz, hyz⟩ := Submodule.mem_sup.mp h
  have h1 : y (-1) = 0 := (Finsupp.mem_supported' ℂ y).mp hy (-1) (by simp)
  have h2 : z (-1) = 0 := (Finsupp.mem_supported' ℂ z).mp hz (-1) (by simp; omega)
  have h3 := congrArg (fun f : Laurent => f (-1)) hyz
  simp only [Finsupp.add_apply, h1, h2, add_zero, Finsupp.single_eq_same] at h3
  exact zero_ne_one h3

theorem mk_ne (a : ℤ) (ha : a ≤ -2) :
    (Submodule.Quotient.mk (Finsupp.single (-1 : ℤ) (1 : ℂ)) : H1 a) ≠ 0 := by
  rw [Ne, Submodule.Quotient.mk_eq_zero]
  exact not_mem_sup a ha

theorem sup_top (a : ℤ) (ha : -1 ≤ a) (f : Laurent) : f ∈ leftChart ⊔ rightChart a := by
  rw [← Finsupp.filter_add_filter_not (p := fun n : ℤ => 0 ≤ n) f]
  refine Submodule.add_mem_sup ?_ ?_
  · rw [leftChart, Finsupp.mem_supported']
    intro x hx
    simp only [Set.mem_Ici, not_le] at hx
    rw [Finsupp.filter_apply, if_neg (by omega)]
  · rw [rightChart, Finsupp.mem_supported']
    intro x hx
    simp only [Set.mem_Iic, not_le] at hx
    rw [Finsupp.filter_apply, if_neg (by omega)]


end OMA.P_mo_68623

open OMA.S_mo_68623 OMA.P_mo_68623 in
theorem OMA.solution : type_of% @OMA.S_mo_68623.main := by
  refine ⟨?_, mk_ne (-2) le_rfl, ?_, ?_⟩
  · intro V _ d val hd hval h3
    have h1 : ∀ v, 3 ≤ val v + 3 * d v := fun v => by
      by_cases h : d v = 0
      · have := h3 v h; omega
      · omega
    have h2 : ∑ _v : V, 3 ≤ ∑ v, (val v + 3 * d v) := Finset.sum_le_sum fun v _ => h1 v
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
      smul_eq_mul, hd] at h2
    have hpos : 0 < Fintype.card V := by
      by_contra h
      have : IsEmpty V := Fintype.card_eq_zero_iff.mp (by omega)
      simp at hd
    omega
  · intro a
    constructor
    · intro hnt
      by_contra ha
      push Not at ha
      obtain ⟨x, hx⟩ := exists_ne (0 : H1 a)
      apply hx
      obtain ⟨f, rfl⟩ := Submodule.Quotient.mk_surjective _ x
      rw [Submodule.Quotient.mk_eq_zero]
      exact sup_top a (by omega) f
    · intro ha
      exact nontrivial_of_ne _ _ (mk_ne a ha)
  · intro f hf
    have hz : ∀ x : H0 (-1), x = 0 := by
      rintro ⟨g, hg1, hg2⟩
      ext n
      simp only [Submodule.coe_zero, Finsupp.coe_zero, Pi.zero_apply]
      by_cases hn : 0 ≤ n
      · exact (Finsupp.mem_supported' ℂ g).mp hg2 n (by simp; omega)
      · exact (Finsupp.mem_supported' ℂ g).mp hg1 n (by simp; omega)
    have hmem : Finsupp.single (0 : ℤ) (1 : ℂ) ∈ leftChart ⊓ rightChart 0 :=
      ⟨Finsupp.single_mem_supported ℂ _ (by simp), Finsupp.single_mem_supported ℂ _ (by simp)⟩
    obtain ⟨x, hx⟩ := hf ⟨_, hmem⟩
    have : x = 0 := Prod.ext (hz _) (hz _)
    rw [this, map_zero] at hx
    have := congrArg (fun y : H0 0 => (y : Laurent) 0) hx
    simp at this
