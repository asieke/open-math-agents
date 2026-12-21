import OMAStatements.S_mo_353013
import Mathlib

open OMA.S_mo_353013

namespace OMA.P353013

theorem even_weight {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E]
    (H : UniformHypergraph3 V E) (x : E → ZMod 2) (hx : x ∈ circuitSpace H) :
    Even (circuitWeight x) := by
  have hv : ∀ v, ∑ e, incidenceMatrix H v e * x e = 0 := by
    intro v
    have := congrFun (LinearMap.mem_ker.mp hx) v
    simpa [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct] using this
  have hsum : ∑ v, ∑ e, incidenceMatrix H v e * x e = 0 := by simp [hv]
  rw [Finset.sum_comm] at hsum
  have h3 : ∀ e, ∑ v, incidenceMatrix H v e * x e = x e := by
    intro e
    simp only [incidenceMatrix, ite_mul, one_mul, zero_mul]
    rw [← Finset.sum_filter, Finset.sum_const, Finset.filter_mem_eq_inter, Finset.univ_inter,
      H.uniform e]
    have h : ∀ a : ZMod 2, (3 : ℕ) • a = a := by decide
    exact h _
  simp only [h3] at hsum
  have h1 : ∀ a : ZMod 2, a ≠ 0 → a = 1 := by decide
  have hw : (∑ e, x e) = (circuitWeight x : ZMod 2) := by
    rw [← Finset.sum_filter_ne_zero, circuitWeight, Finset.sum_congr rfl
      (fun e he => h1 _ (Finset.mem_filter.mp he).2)]
    simp
  rw [hw] at hsum
  exact (ZMod.natCast_eq_zero_iff_even).mp hsum

theorem card_le_of_mem {M : Type*} [AddCommGroup M] [Module (ZMod 2) M] [Module.Finite (ZMod 2) M]
    {k : ℕ} (c : Module.Basis (Fin k) (ZMod 2) M) (U : Submodule (ZMod 2) M) (s : Finset (Fin k))
    (hs : ∀ j ∈ s, c j ∈ U) : s.card ≤ Module.finrank (ZMod 2) U := by
  have hli : LinearIndependent (ZMod 2) (fun j : s => (⟨c j, hs j j.2⟩ : U)) := by
    apply LinearIndependent.of_comp U.subtype
    exact c.linearIndependent.comp _ Subtype.val_injective
  simpa using hli.fintype_card_le_finrank

theorem finrank_S_le {M : Type*} [AddCommGroup M] [Module (ZMod 2) M] [Module.Finite (ZMod 2) M]
    {k : ℕ} (b : Fin k → M) (i : Fin k) :
    Module.finrank (ZMod 2) (Submodule.span (ZMod 2) (Set.range (fun j : {j : Fin k // j < i} => b j.1)))
      ≤ (Finset.univ.filter (fun j : Fin k => j < i)).card := by
  refine (finrank_range_le_card _).trans ?_
  rw [Fintype.card_subtype]


theorem not_mem_span_exists {M : Type*} [AddCommGroup M] [Module (ZMod 2) M]
    {k : ℕ} (b : Module.Basis (Fin k) (ZMod 2) M) (i : Fin k) (x : M)
    (hx : x ∉ Submodule.span (ZMod 2) (Set.range (fun j : {j : Fin k // j < i} => b j.1))) :
    ∃ j, i ≤ j ∧ b.repr x j ≠ 0 := by
  by_contra hno
  push Not at hno
  apply hx
  rw [← b.sum_repr x]
  apply Submodule.sum_mem
  intro j _
  by_cases hj : j < i
  · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨j, hj⟩, rfl⟩)
  · rw [hno j (not_lt.mp hj), zero_smul]; exact Submodule.zero_mem _

theorem exchange {M : Type*} [AddCommGroup M] [Module (ZMod 2) M] [Module.Finite (ZMod 2) M]
    {k : ℕ} (b : Module.Basis (Fin k) (ZMod 2) M) (j : Fin k) (x : M) (hj : b.repr x j ≠ 0) :
    ∃ c : Module.Basis (Fin k) (ZMod 2) M, ⇑c = Function.update (⇑b) j x := by
  have h1 : ∀ a : ZMod 2, a ≠ 0 → a = 1 := by decide
  have hr := h1 _ hj
  set f := Function.update (⇑b) j x with hf
  have hspan : ⊤ ≤ Submodule.span (ZMod 2) (Set.range f) := by
    rw [← b.span_eq]
    apply Submodule.span_le.mpr
    rintro _ ⟨l, rfl⟩
    by_cases hl : l = j
    · subst hl
      have hx' : x = b l + ∑ m ∈ Finset.univ.erase l, b.repr x m • b m := by
        conv_lhs => rw [← b.sum_repr x]
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ l), hr, one_smul]
      have hbl : b l = x - ∑ m ∈ Finset.univ.erase l, b.repr x m • b m := by
        rw [eq_sub_iff_add_eq, ← hx']
      rw [SetLike.mem_coe, hbl]
      refine Submodule.sub_mem _ (Submodule.subset_span (Set.mem_range.mpr ⟨l, by simp [hf]⟩)) ?_
      apply Submodule.sum_mem
      intro m hm
      exact Submodule.smul_mem _ _
        (Submodule.subset_span (Set.mem_range.mpr ⟨m, by simp [hf, Finset.ne_of_mem_erase hm]⟩))
    · exact Submodule.subset_span ⟨l, by simp [hf, hl]⟩
  refine ⟨basisOfTopLeSpanOfCardEqFinrank f hspan
    (by simp [Module.finrank_eq_card_basis b]), ?_⟩
  simp


theorem min_to_greedy {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E]
    {H : UniformHypergraph3 V E} {k : ℕ}
    (b : Module.Basis (Fin k) (ZMod 2) (circuitSpace H))
    (hmono : Monotone (fun i : Fin k => circuitWeight (b i).1)) (hmin : IsMinWeightBasis b) :
    IsGreedyBasis b := by
  refine ⟨hmono, fun i x hx => ?_⟩
  by_contra hlt
  push Not at hlt
  obtain ⟨j, hij, hj⟩ := not_mem_span_exists b i x hx
  obtain ⟨c, hc⟩ := exchange b j x hj
  have hcmp := hmin c
  unfold basisWeight at hcmp
  rw [hc] at hcmp
  have hupd : (fun l => circuitWeight ((Function.update (⇑b) j x l) : circuitSpace H).1) =
      Function.update (fun l => circuitWeight (b l).1) j (circuitWeight x.1) := by
    ext l; by_cases hl : l = j
    · subst hl; simp
    · simp [hl]
  rw [hupd, Finset.sum_update_of_mem (Finset.mem_univ j), Finset.sdiff_singleton_eq_erase,
    ← Finset.add_sum_erase _ _ (Finset.mem_univ j)] at hcmp
  have hle := hmono hij
  simp only at hle
  omega

theorem greedy_to_min {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E]
    {H : UniformHypergraph3 V E} {k : ℕ}
    (b : Module.Basis (Fin k) (ZMod 2) (circuitSpace H)) (hg : IsGreedyBasis b) :
    IsMinWeightBasis b := by
  intro c
  set w := fun y : circuitSpace H => circuitWeight y.1 with hw
  set T := Fintype.card E + 1 with hT
  have hwT : ∀ y : circuitSpace H, w y < T := fun y =>
    Nat.lt_succ_of_le (Finset.card_le_univ _)
  have hcount : ∀ n, n < T → n = ((Finset.range T).filter (fun t => t < n)).card := by
    intro n hn
    rw [show (Finset.range T).filter (fun t => t < n) = Finset.range n by
      ext t; simp only [Finset.mem_filter, Finset.mem_range]; omega]
    simp
  have hsum : ∀ d : Module.Basis (Fin k) (ZMod 2) (circuitSpace H),
      basisWeight d = ∑ t ∈ Finset.range T, (Finset.univ.filter (fun i => t < w (d i))).card := by
    intro d
    unfold basisWeight
    rw [Finset.sum_congr rfl (fun i _ => hcount (w (d i)) (hwT _))]
    simp only [Finset.card_filter]
    exact Finset.sum_comm
  rw [hsum b, hsum c]
  apply Finset.sum_le_sum
  intro t _
  have hb := Finset.card_filter_add_card_filter_not (s := Finset.univ)
    (fun i => t < w (b i))
  have hc := Finset.card_filter_add_card_filter_not (s := Finset.univ)
    (fun j => t < w (c j))
  suffices h : (Finset.univ.filter (fun j => ¬ t < w (c j))).card ≤
      (Finset.univ.filter (fun i => ¬ t < w (b i))).card by omega
  by_cases hex : ∃ i, t < w (b i)
  · have hne : (Finset.univ.filter (fun i => t < w (b i))).Nonempty := by
      obtain ⟨i, hi⟩ := hex; exact ⟨i, by simp [hi]⟩
    set i0 := Finset.min' _ hne with hi0def
    have hi0 : t < w (b i0) := (Finset.mem_filter.mp (Finset.min'_mem _ hne)).2
    have hA : Finset.univ.filter (fun i => ¬ t < w (b i)) =
        Finset.univ.filter (fun j : Fin k => j < i0) := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro hi; by_contra hle; push Not at hle
        exact hi (lt_of_lt_of_le hi0 (hg.1 hle))
      · intro hi hti
        have := Finset.min'_le (Finset.univ.filter (fun i => t < w (b i))) i (by simp [hti])
        exact absurd hi (not_lt.mpr this)
    rw [hA]
    refine le_trans ?_ (finrank_S_le (⇑b) i0)
    apply card_le_of_mem c
    intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    by_contra hnot
    have := hg.2 i0 (c j) hnot
    exact hj (lt_of_lt_of_le hi0 this)
  · push Not at hex
    rw [Finset.filter_true_of_mem (fun i _ => not_lt.mpr (hex i))]
    exact Finset.card_le_univ _

end OMA.P353013

open OMA.S_mo_353013 in
theorem OMA.solution : type_of% @OMA.S_mo_353013.main := by
  intro V E _ _ _ H k b
  exact ⟨fun x hx => OMA.P353013.even_weight H x hx,
    fun hmono => ⟨OMA.P353013.min_to_greedy b hmono, OMA.P353013.greedy_to_min b⟩⟩
