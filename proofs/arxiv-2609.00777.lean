import OMAStatements.S_arxiv_2609_00777

namespace OMA.S_arxiv_2609_00777

lemma observed_numericMap {Ω : Type*} (T : Finset Ω) (c : Ω → Cell) (f : ℝ → ℝ) :
    observed T (fun ω => numericMap f (c ω)) = observed T c := by
  ext ω
  simp only [observed, Finset.mem_filter]
  cases c ω <;> rfl

lemma numericMap_value (f : ℝ → ℝ) (x : Cell) :
    (numericMap f x).elim id (fun _ => 0) = x.elim f (fun _ => 0) := by
  cases x <;> rfl

lemma impute_affine_sub {Ω : Type*} (T : Finset Ω) (c : Ω → Cell)
    (f : ℝ → ℝ) (a b : ℝ) (hn : (observed T c).Nonempty) :
    impute T (fun ω => numericMap (fun x => f x - (a * x + b)) (c ω)) =
      impute T (fun ω => numericMap f (c ω)) - (a • impute T c + b • 1) := by
  funext ω
  simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.one_apply, mul_one]
  cases hω : c ω with
  | inl x => simp [impute, hω, numericMap]
  | inr u =>
    have hmissing (g : ℝ → ℝ) :
        impute T (fun w => numericMap g (c w)) ω =
          (∑ i ∈ observed T c, (c i).elim g (fun _ => 0)) / (observed T c).card := by
      simp only [impute, observed_numericMap, numericMap_value]
      simp only [hω, numericMap, Sum.elim_inr]
    have hraw : impute T c ω =
        (∑ i ∈ observed T c, (c i).elim id (fun _ => 0)) / (observed T c).card := by
      simp only [impute, hω, Sum.elim_inr]
    have hsum :
        (∑ i ∈ observed T c, (c i).elim (fun x => f x - (a * x + b)) (fun _ => 0)) =
          ∑ i ∈ observed T c,
            ((c i).elim f (fun _ => 0) - (a * (c i).elim id (fun _ => 0) + b)) := by
      apply Finset.sum_congr rfl
      intro i hi
      have hi' : (c i).isLeft = true := (Finset.mem_filter.mp hi).2
      cases hci : c i with
      | inl x => rfl
      | inr u' => simp [hci] at hi'
    rw [hmissing, hmissing, hraw, hsum, Finset.sum_sub_distrib, Finset.sum_add_distrib,
      ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
    have hcard : ((observed T c).card : ℝ) ≠ 0 := by
      exact_mod_cast Finset.card_ne_zero.mpr hn
    field_simp

lemma column_mem_affineSpan {Ω : Type*} {C : Set (Ω → ℝ)} {x : Ω → ℝ}
    (hx : x ∈ C) : x ∈ affineSpan C :=
  Submodule.subset_span (Set.mem_insert_of_mem _ hx)

lemma one_mem_affineSpan {Ω : Type*} (C : Set (Ω → ℝ)) : 1 ∈ affineSpan C :=
  Submodule.subset_span (Set.mem_insert _ _)

lemma affineSpan_le_of_columns {Ω : Type*} {B C : Set (Ω → ℝ)}
    (h : B ⊆ affineSpan C) : affineSpan B ≤ affineSpan C := by
  apply Submodule.span_le.mpr
  intro x hx
  rcases Set.mem_insert_iff.mp hx with rfl | hx
  · exact one_mem_affineSpan C
  · exact h hx

lemma affineSpan_transform {Ω J : Type*} (B : Set (Ω → ℝ)) (P L : J → Ω → ℝ)
    (s : J → ℝ) (hs : ∀ j, s j ≠ 0) (hL : ∀ j, L j ∈ affineSpan B) :
    affineSpan (B ∪ Set.range (fun j => (s j)⁻¹ • (P j - L j))) =
      affineSpan (B ∪ Set.range P) := by
  let Q (j : J) := (s j)⁻¹ • (P j - L j)
  change affineSpan (B ∪ Set.range Q) = affineSpan (B ∪ Set.range P)
  have hB (D : Set (Ω → ℝ)) : affineSpan B ≤ affineSpan (B ∪ D) :=
    Submodule.span_mono (Set.insert_subset_insert Set.subset_union_left)
  apply le_antisymm <;> apply affineSpan_le_of_columns
  · rintro x (hx | ⟨j, rfl⟩)
    · exact column_mem_affineSpan (Or.inl hx)
    · have hj : P j ∈ affineSpan (B ∪ Set.range P) :=
        column_mem_affineSpan (Or.inr (Set.mem_range_self j))
      exact (affineSpan _).smul_mem _ ((affineSpan _).sub_mem hj (hB _ (hL j)))
  · rintro x (hx | ⟨j, rfl⟩)
    · exact column_mem_affineSpan (Or.inl hx)
    · have hj : Q j ∈ affineSpan (B ∪ Set.range Q) :=
        column_mem_affineSpan (Or.inr (Set.mem_range_self j))
      exact ((affineSpan _).sub_mem_iff_left (hB _ (hL j))).mp
        (((affineSpan _).smul_mem_iff (inv_ne_zero (hs j))).mp hj)

lemma measurable_numericMap {f : ℝ → ℝ} (hf : Measurable f) :
    Measurable (numericMap f) :=
  (measurable_inl.comp hf).sumElim measurable_inr

end OMA.S_arxiv_2609_00777

open OMA.S_arxiv_2609_00777

theorem OMA.solution : type_of% @OMA.S_arxiv_2609_00777.main := by
  intro Ω ι J₂ J₃ T X p₂ p₃ hobs
  dsimp only
  refine ⟨?_, ?_, ?_, ?_⟩
  · let F (x : ι → Cell) :=
      (x, (fun j => numericMap H₂ (x (p₂ j))), (fun j => numericMap H₃ (x (p₃ j))))
    have h₂ : Measurable H₂ := by
      unfold H₂
      fun_prop
    have h₃ : Measurable H₃ := by
      unfold H₃
      fun_prop
    have hF : Measurable F :=
      measurable_id.prodMk
        ((measurable_pi_iff.mpr fun j => (measurable_numericMap h₂).comp (measurable_pi_apply (p₂ j))).prodMk
          (measurable_pi_iff.mpr fun j => (measurable_numericMap h₃).comp (measurable_pi_apply (p₃ j))))
    exact le_antisymm
      (MeasurableSpace.comap_le_comap_of_eq_comp F hF rfl)
      (MeasurableSpace.comap_le_comap_of_eq_comp Prod.fst measurable_fst rfl)
  · let base i := impute T (fun ω => X ω i)
    let square j := impute T (fun ω => numericMap (fun x => x ^ 2) (X ω (p₂ j)))
    have h₂ (j : J₂) :
        impute T (fun ω => numericMap H₂ (X ω (p₂ j))) = square j - 1 := by
      unfold H₂
      simpa only [zero_mul, zero_add, zero_smul, one_smul] using
        impute_affine_sub T (fun ω => X ω (p₂ j)) (fun x => x ^ 2) 0 1 (hobs (p₂ j))
    simp_rw [h₂]
    simpa only [inv_one, one_smul] using
      affineSpan_transform (Set.range base) square (fun _ => 1) (fun _ => 1)
        (fun _ => one_ne_zero) (fun _ => one_mem_affineSpan _)
  · let base i := impute T (fun ω => X ω i)
    let cube j := impute T (fun ω => numericMap (fun x => x ^ 3) (X ω (p₃ j)))
    have h₃ (j : J₃) :
        impute T (fun ω => numericMap H₃ (X ω (p₃ j))) = cube j - (2 : ℝ) • base (p₃ j) := by
      unfold H₃
      simpa only [add_zero, zero_smul] using
        impute_affine_sub T (fun ω => X ω (p₃ j)) (fun x => x ^ 3) 2 0 (hobs (p₃ j))
    simp_rw [h₃]
    simpa only [inv_one, one_smul] using
      affineSpan_transform (Set.range base) cube (fun j => (2 : ℝ) • base (p₃ j)) (fun _ => 1)
        (fun _ => one_ne_zero)
        (fun j => (OMA.S_arxiv_2609_00777.affineSpan _).smul_mem _
          (column_mem_affineSpan (Set.mem_range_self (p₃ j))))
  · intro C m s hs
    have hcolumns :
        (fun j ω => (C j ω - m j) / s j) =
          (fun j => (s j)⁻¹ • (C j - m j • 1)) := by
      funext j ω
      simp only [Pi.smul_apply, Pi.sub_apply, Pi.one_apply, smul_eq_mul, mul_one, div_eq_inv_mul]
    rw [hcolumns]
    simpa only [Set.empty_union] using
      affineSpan_transform ∅ C (fun j => m j • 1) s hs
        (fun j => (OMA.S_arxiv_2609_00777.affineSpan _).smul_mem _ (one_mem_affineSpan _))
