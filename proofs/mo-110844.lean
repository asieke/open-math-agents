import OMAStatements.S_mo_110844

namespace OMA.P_mo_110844

open OMA.S_mo_110844


end OMA.P_mo_110844

open OMA.S_mo_110844 OMA.P_mo_110844 in
theorem OMA.solution : type_of% @OMA.S_mo_110844.main := by
  intro I _ d G _ H s K Y _ q hd hsum hpair hfin hidx hsH hss hcos hcomm hsurj hker
  have key : ∀ x y : ℤ, 0 ≤ x → 0 ≤ y → hodge x y → x = 0 ∧ y = 0 := by
    rintro x y hx hy ⟨u, v, hu, hv, h⟩
    have h' := h v (-u) (by ring)
    have h1 : 0 ≤ v ^ 2 * x := mul_nonneg (sq_nonneg _) hx
    have h2 : 0 ≤ (-u) ^ 2 * y := mul_nonneg (sq_nonneg _) hy
    have hv2 : v ^ 2 ≠ 0 := pow_ne_zero 2 hv.ne'
    have hu2 : (-u) ^ 2 ≠ 0 := pow_ne_zero 2 (neg_ne_zero.mpr hu.ne')
    have hA : v ^ 2 * x = 0 ∧ (-u) ^ 2 * y = 0 := by
      generalize v ^ 2 * x = A at *
      generalize (-u) ^ 2 * y = B at *
      omega
    exact ⟨(mul_eq_zero.mp hA.1).resolve_left hv2, (mul_eq_zero.mp hA.2).resolve_left hu2⟩
  obtain ⟨i0, hi0⟩ : ∃ i, 0 < d i := by
    by_contra h
    push Not at h
    have : ∑ i, d i ≤ 0 := Finset.sum_nonpos (fun i _ => h i)
    omega
  have huniq : ∀ j, j = i0 := by
    intro j
    by_contra hj
    have := (key _ _ (hd i0) (hd j) (hpair i0 j (Ne.symm hj))).1
    omega
  have hK0 : K i0 = ⊤ := by
    have hfi := hfin i0 hi0
    have hne : (K i0).index ≠ 0 := Subgroup.FiniteIndex.index_ne_zero
    rw [← Subgroup.index_eq_one]
    by_contra h1
    have hgt : 1 < (K i0).index := by omega
    have h2 := hidx i0 hfi hgt
    have hnn : 0 ≤ (((K i0).index : ℤ) - 1) * d i0 := by
      apply mul_nonneg _ (hd i0)
      have : (1 : ℤ) ≤ (K i0).index := by exact_mod_cast hgt.le
      omega
    have := (key _ _ (hd i0) hnn h2).1
    omega
  refine ⟨fun i => huniq i ▸ hK0, ?_⟩
  set s0 := s i0 with hs0
  have hss0 : s0 * s0 = 1 := hss i0
  have hinv : s0⁻¹ = s0 := inv_eq_of_mul_eq_one_right hss0
  have hcommH : ∀ h ∈ H, h * s0 = s0 * h := by
    intro h hh
    exact hcomm i0 ⟨h, hh⟩ (by rw [hK0]; exact Subgroup.mem_top _)
  have hcent : ∀ g : G, g * s0 = s0 * g := by
    intro g
    rcases hcos i0 g with hg | hg
    · exact hcommH g hg
    · have e := hcommH _ hg
      have hg' : g = g * s0 * s0 := by rw [mul_assoc, hss0, mul_one]
      calc g * s0 = g * s0 * s0 * s0 := by rw [mul_assoc (g * s0), hss0, mul_one]
        _ = s0 * (g * s0) * s0 := by rw [e]
        _ = s0 * g := by rw [mul_assoc, mul_assoc, hss0, mul_one]
  let N : Subgroup G :=
    { carrier := {g | g = 1 ∨ g = s0}
      mul_mem' := by
        rintro a b (rfl | rfl) (rfl | rfl) <;> simp [hss0]
      one_mem' := Or.inl rfl
      inv_mem' := by
        rintro a (rfl | rfl)
        · simp
        · right; exact hinv }
  have hN : N.Normal := ⟨by
    rintro n (rfl | rfl) g
    · left; simp
    · right
      show g * s0 * g⁻¹ = s0
      rw [hcent, mul_assoc, mul_inv_cancel, mul_one]⟩
  have hle : q.ker ≤ N := by
    rw [hker]
    apply Subgroup.normalClosure_le_normal
    rintro _ ⟨i, rfl⟩
    right
    rw [huniq i]
  have hqs : q s0 = 1 := by
    rw [← MonoidHom.mem_ker, hker]
    exact Subgroup.subset_normalClosure ⟨i0, rfl⟩
  constructor
  · rw [injective_iff_map_eq_one]
    intro a ha
    have hmem : (a : G) ∈ N := hle (by simpa using ha)
    rcases hmem with h | h
    · exact Subtype.ext h
    · exact absurd (show s0 ∈ H from h ▸ a.2) (hsH i0)
  · intro y
    obtain ⟨g, rfl⟩ := hsurj y
    rcases hcos i0 g with hg | hg
    · exact ⟨⟨g, hg⟩, rfl⟩
    · refine ⟨⟨g * s0, hg⟩, ?_⟩
      simp [hqs]
