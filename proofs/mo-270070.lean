import OMAStatements.S_mo_270070

/-!
The common-height coordinates record exactly which pairs of clades coexist at a
positive height. Each finite support has a canonical representative of height one.
The unit mass equations make this representative unique for partitions.

For inversion, group all faces in the first complex according to their last
proper subset. The binomial multiplicity cancels the local normalization.
This gives an inverse for a general lower triangular substitution matrix,
both the multiplication and the composition matrix being special cases.
-/

namespace Slices270
open OMA.S_mo_270070 Finset PowerSeries
open scoped Classical

variable {S A B : Clade} {F : Family} {z : Point}

lemma pairPos (h : Stratum S F z) (A B : Clade) :
    0 < z A B ↔ A ∈ F ∧ B ∈ F := by
  rw [h.1.2.2.1, lt_min_iff, h.2 A, h.2 B]

lemma pairZero (h : Stratum S F z) (A B : Clade) :
    z A B = 0 ↔ ¬(A ∈ F ∧ B ∈ F) := by
  have hn : 0 ≤ z A B := by
    rw [h.1.2.2.1]
    exact le_min (h.1.1 A) (h.1.1 B)
  rw [← pairPos h, not_lt]
  exact ⟨fun e => e.le, fun e => le_antisymm e hn⟩

lemma bounds (h : Stratum S F z) (ha : A ∈ F) : A.Nonempty ∧ A ⊆ S :=
  h.1.2.1 A ((h.2 A).mp ha)

lemma proper_of (h : Stratum S F z) (hs : z S S = 0) : Proper S F := by
  intro A ha
  obtain ⟨hne,hsub⟩ := bounds h ha
  refine ⟨hne, Finset.ssubset_iff_subset_ne.mpr ⟨hsub,?_⟩⟩
  rintro rfl
  exact ((h.2 _).mp ha).ne' hs

noncomputable def unitHeight (F : Family) : Point :=
  fun A B => if A ∈ F ∧ B ∈ F then 1 else 0

lemma unit_stratum (hb : ∀ A ∈ F, A.Nonempty ∧ A ⊆ S)
    (hl : ∀ A ∈ F, ∀ B ∈ F, A ⊆ B ∨ B ⊆ A ∨ Disjoint A B) :
    Stratum S F (unitHeight F) := by
  have h (A B : Clade) : 0 < unitHeight F A B ↔ A ∈ F ∧ B ∈ F := by
    unfold unitHeight; split <;> simp_all
  refine ⟨⟨?_,?_,?_,?_⟩,fun A => by simp [h]⟩
  · intro A
    unfold unitHeight
    split <;> norm_num
  · intro A ha
    exact hb _ ((h _ _).mp ha).1
  · intro A B
    by_cases ha : A ∈ F <;> by_cases hb' : B ∈ F <;> simp [unitHeight,ha,hb']
  · intro A B hp
    obtain ⟨ha,hb'⟩ := (h _ _).mp hp
    exact hl A ha B hb'

lemma proper_zero (h : Proper S F) : unitHeight F S S = 0 := by
  have hn : S ∉ F := fun hs => (h S hs).2.2 (Subset.rfl)
  simp [unitHeight,hn]

lemma disj_contra (ha : A.Nonempty) (h : A ⊆ B) (hd : Disjoint A B) : False := by
  obtain ⟨i,hi⟩ := ha
  exact disjoint_left.mp hd hi (h hi)

lemma chains (S : Clade) (F : Family) :
    (∃ z, Stratum S F z ∧ First S z) ↔ PermFace S F := by
  constructor
  · rintro ⟨z,h,hz,hd⟩
    refine ⟨proper_of h hz,?_⟩
    intro A ha B hb
    have hp := (pairPos h A B).mpr ⟨ha,hb⟩
    rcases h.1.2.2.2 A B hp with h'|h'|h'
    · exact Or.inl h'
    · exact Or.inr h'
    · exact False.elim (hp.ne' (hd _ _ h'))
  · rintro ⟨hp,ht⟩
    have h : Stratum S F (unitHeight F) :=
      unit_stratum (fun A ha => ⟨(hp _ ha).1,(hp _ ha).2.1⟩)
        (fun A ha B hb => (ht A ha B hb).imp_right Or.inl)
    refine ⟨_,h,proper_zero hp,?_⟩
    intro A B hd
    apply (pairZero h _ _).mpr
    rintro ⟨ha,hb⟩
    rcases ht _ ha _ hb with h'|h'
    · exact disj_contra (hp _ ha).1 h' hd
    · exact disj_contra (hp _ hb).1 h' hd.symm

lemma tubings (S : Clade) (F : Family) :
    (∃ z, Stratum S F z ∧ Second S z) ↔ AssocFace S F := by
  constructor
  · rintro ⟨z,h,hz,hi,hd⟩
    refine ⟨proper_of h hz,?_,?_⟩
    · intro A ha
      by_contra hc
      exact ((h.2 A).mp ha).ne' (hi _ hc)
    · intro A ha B hb
      have hp := (pairPos h A B).mpr ⟨ha,hb⟩
      exact (h.1.2.2.2 A B hp).imp_right (Or.imp_right fun d =>
        ⟨d, fun hu => hp.ne' (hd A B d hu)⟩)
  · rintro ⟨hp,hi,ht⟩
    have h : Stratum S F (unitHeight F) :=
      unit_stratum (fun A ha => ⟨(hp _ ha).1,(hp _ ha).2.1⟩)
        (fun A ha B hb => (ht A ha B hb).imp_right (Or.imp_right And.left))
    refine ⟨_,h,proper_zero hp,?_,?_⟩
    · intro A hbad
      exact (pairZero h _ _).mpr fun hu => hbad (hi _ hu.1)
    · intro A B hd hu
      apply (pairZero h _ _).mpr
      rintro ⟨ha,hb⟩
      rcases ht _ ha _ hb with h'|h'|h'
      · exact disj_contra (hp _ ha).1 h' hd
      · exact disj_contra (hp _ hb).1 h' hd.symm
      · exact h'.2 hu

lemma partition_of (h : Stratum S F z) (ht : Third S z) : NC S F := by
  refine ⟨fun _ ha => bounds h ha,?_,?_,?_⟩
  · intro i hi
    by_contra! hn
    have hs := ht.1 i hi
    rw [sum_eq_zero] at hs
    · exact zero_ne_one hs
    intro B hb
    exact (pairZero h _ _).mpr fun u => hn B u.1 (mem_filter.mp hb).2
  · intro A ha B hb hn
    have hp := (pairPos h A B).mpr ⟨ha,hb⟩
    rcases h.1.2.2.2 A B hp with h'|h'|h'
    · exact False.elim (hp.ne' (ht.2.1 _ _ hn h'))
    · exact False.elim (((pairPos h B A).mpr ⟨hb,ha⟩).ne' (ht.2.1 _ _ hn.symm h'))
    · exact h'
  · intro A ha B hb hc
    exact ((pairPos h A B).mpr ⟨ha,hb⟩).ne' (ht.2.2 _ _ hc)

lemma single_mass (hn : NC S F) (h : Stratum S F z) (ha : A ∈ F) {i : ℕ} (hi : i ∈ A) :
    (∑ B ∈ S.powerset with i ∈ B, z B B) = z A A := by
  apply sum_eq_single_of_mem A (mem_filter.mpr ⟨mem_powerset.mpr (hn.1 A ha).2,hi⟩)
  intro B hb hne
  exact (pairZero h _ _).mpr fun hu =>
    disjoint_left.mp (hn.2.2.1 _ hu.1 _ ha hne) (mem_filter.mp hb).2 hi

lemma partitions (S : Clade) (F : Family) :
    (∃ z, Stratum S F z ∧ Third S z) ↔ NC S F := by
  constructor
  · rintro ⟨z,h,ht⟩
    exact partition_of h ht
  intro hn
  have h : Stratum S F (unitHeight F) := by
    apply unit_stratum hn.1
    intro A ha B hb
    by_cases he : A = B
    · exact Or.inl he.subset
    · exact Or.inr (Or.inr (hn.2.2.1 _ ha _ hb he))
  refine ⟨_,h,?_,?_,?_⟩
  · intro i hi
    obtain ⟨A,ha,hiA⟩ := hn.2.1 i hi
    rw [single_mass hn h ha hiA]
    simp [unitHeight,ha]
  · intro A B hne hs
    exact (pairZero h _ _).mpr fun hu =>
      disj_contra (hn.1 A hu.1).1 hs (hn.2.2.1 _ hu.1 _ hu.2 hne)
  · intro A B hc
    exact (pairZero h _ _).mpr fun hu => hn.2.2.2 A hu.1 B hu.2 hc

lemma unique (h : Stratum S F z) (ht : Third S z) : z = unitHeight F := by
  have hn := partition_of h ht
  have diag (A : Clade) (ha : A ∈ F) : z A A = 1 := by
    obtain ⟨i,hi⟩ := (hn.1 _ ha).1
    exact (single_mass hn h ha hi).symm.trans (ht.1 i ((hn.1 _ ha).2 hi))
  funext A B
  unfold unitHeight
  split
  · next hab => rw [h.1.2.2.1,diag A hab.1,diag B hab.2,min_self]
  · next hab => exact (pairZero h A B).mpr hab

lemma memFlags :
    F ∈ flags S ↔ (∀ A ∈ F, A ⊆ S) ∧ ∅ ∈ F ∧ S ∈ F ∧ TotallyNested F := by
  unfold flags
  rw [mem_filter,mem_powerset]
  simp only [Finset.subset_iff,mem_powerset]

lemma geometric_flags (S : Clade) :
    (flags S : Set Family) =
      (fun F => insert ∅ (insert S F)) '' {F | ∃ z, Stratum S F z ∧ First S z} := by
  ext F
  change F ∈ flags S ↔ _
  rw [memFlags]
  constructor
  · rintro ⟨hb,he,hs,ht⟩
    refine ⟨(F.erase S).erase ∅, (chains S _).mpr ⟨?_,?_⟩,?_⟩
    · intro A ha
      obtain ⟨hne,ha⟩ := mem_erase.mp ha
      obtain ⟨hns,ha⟩ := mem_erase.mp ha
      exact ⟨nonempty_iff_ne_empty.mpr hne,Finset.ssubset_iff_subset_ne.mpr ⟨hb _ ha,hns⟩⟩
    · intro A ha B hB
      exact ht A (mem_of_mem_erase (mem_of_mem_erase ha))
        B (mem_of_mem_erase (mem_of_mem_erase hB))
    · ext A
      simp only [mem_insert,mem_erase]
      by_cases ha : A = ∅
      · subst A
        simp [he]
      by_cases ha' : A = S
      · subst A
        simp [hs]
      simp [ha,ha']
  · rintro ⟨G,hg,rfl⟩
    obtain ⟨hp,ht⟩ := (chains S G).mp hg
    have hb : ∀ A ∈ insert S G, A ⊆ S := by
      intro A ha
      rcases mem_insert.mp ha with rfl|ha
      · exact Subset.rfl
      · exact (hp _ ha).2.1
    refine ⟨?_,by simp,by simp,?_⟩
    · intro A ha
      rcases mem_insert.mp ha with rfl|ha
      · exact empty_subset _
      · exact hb _ ha
    · intro A ha B hB
      rcases mem_insert.mp ha with rfl|ha
      · exact Or.inl (empty_subset _)
      rcases mem_insert.mp hB with rfl|hB
      · exact Or.inr (empty_subset _)
      rcases mem_insert.mp ha with rfl|hA0
      · exact Or.inr (hb _ hB)
      rcases mem_insert.mp hB with rfl|hB0
      · exact Or.inl (hp _ hA0).2.1
      exact ht _ hA0 _ hB0

end Slices270

namespace Slices270
open OMA.S_mo_270070 Finset Filter Topology
open scoped Classical
variable {S : Clade} {F G : Family} {z u : Point}

/-- Each of the two homogeneous cuts is constant on every positive-support stratum. -/
lemma support_transfer (P : Point → Prop) (hp : P = First S ∨ P = Second S)
    (h : Stratum S G u) (hs : P u) {v : Point} (hv : Stratum S G v) : P v := by
  have hz (A B : Clade) : u A B = 0 → v A B = 0 := fun e =>
    (pairZero hv _ _).mpr ((pairZero h _ _).mp e)
  rcases hp with rfl|rfl
  · exact ⟨hz _ _ hs.1, fun A B hd => hz A B (hs.2 A B hd)⟩
  · exact ⟨hz _ _ hs.1, fun A ha => hz A A (hs.2.1 A ha),
      fun A B hd hi => hz A B (hs.2.2 A B hd hi)⟩

lemma closure_criterion (P : Point → Prop) (hp : P = First S ∨ P = Second S)
    (hf : Stratum S F z) (hg : Stratum S G u) (hu : P u) :
    z ∈ closure {v | Stratum S G v ∧ P v} ↔ F ⊆ G := by
  constructor
  · intro hz A ha
    by_contra han
    have hd : IsClosed {v : Point | v A A = 0} :=
      isClosed_eq (by fun_prop) continuous_const
    have hb : ∀ v, Stratum S G v → v A A = 0 :=
      fun _ h => (pairZero h _ _).mpr fun hh => han hh.1
    have hc := closure_minimal
      (show {v | Stratum S G v ∧ P v} ⊆ {v | v A A = 0} from fun _ h => hb _ h.1) hd hz
    exact ((hf.2 A).mp ha).ne' hc
  intro hsub
  let x (t : ℝ) (A : Clade) := z A A + t * u A A
  let v (t : ℝ) : Point := fun A B => min (x t A) (x t B)
  have hv (t : ℝ) (ht : 0 < t) : Stratum S G (v t) := by
    have eq (A : Clade) : v t A A = x t A := min_self _
    have hpos (A : Clade) : A ∈ G ↔ 0 < v t A A := by
      rw [eq]
      constructor
      · exact fun h => add_pos_of_nonneg_of_pos (hf.1.1 A) (mul_pos ht ((hg.2 A).mp h))
      intro h
      by_contra hn
      have he := (pairZero hf A A).mpr (fun hm => hn (hsub hm.1))
      have he' := (pairZero hg A A).mpr (fun hm => hn hm.1)
      simp [x,he,he'] at h
    refine ⟨⟨?_, fun A ha => bounds hg ((hpos A).mpr ha),?_,?_⟩,hpos⟩
    · intro A
      rw [eq]
      exact add_nonneg (hf.1.1 _) (mul_nonneg ht.le (hg.1.1 _))
    · intro A B
      rw [eq,eq]
    · intro A B h
      have hh : 0 < v t A A ∧ 0 < v t B B := by
        rw [eq,eq]
        exact lt_min_iff.mp h
      exact hg.1.2.2.2 _ _ ((pairPos hg _ _).mpr
        ⟨(hpos _).mpr hh.1,(hpos _).mpr hh.2⟩)
  have hc : Continuous v := by unfold v x; fun_prop
  have he : v 0 = z := by
    funext A B
    simpa [v,x] using (hf.1.2.2.1 A B).symm
  have hl : Tendsto v (𝓝[>] (0:ℝ)) (𝓝 z) :=
    he ▸ hc.continuousWithinAt
  apply mem_closure_of_tendsto hl
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact ⟨hv t ht,support_transfer P hp hg hu (hv t ht)⟩

end Slices270

namespace Slices270
open OMA.S_mo_270070 Finset
open scoped Classical
variable {S : Clade} {F G : Family} {z u : Point}

lemma blockEntry (h : Stratum S F z) (ht : Third S z)
    {A : Clade} (ha : A ∈ F) {i : ℕ} (hi : i ∈ A) (j : ℕ) :
    (∑ B ∈ S.powerset with i ∈ B ∧ j ∈ B, z B B) =
      if j ∈ A then (1 : ℝ) else 0 := by
  have hn := partition_of h ht
  have hdis (B) (hb : i ∈ B) (hne : B ≠ A) : z B B = 0 :=
    (pairZero h _ _).mpr fun hu =>
      disjoint_left.mp (hn.2.2.1 _ hu.1 _ ha hne) hb hi
  split
  · next hj =>
    rw [sum_eq_single_of_mem A (mem_filter.mpr
      ⟨mem_powerset.mpr (hn.1 _ ha).2,hi,hj⟩)]
    · exact (single_mass hn h ha hi).symm.trans (ht.1 i ((hn.1 _ ha).2 hi))
    · exact fun B hb e => hdis _ (mem_filter.mp hb).2.1 e
  · next hj =>
    apply sum_eq_zero
    intro B hb
    obtain ⟨_,hb',hb''⟩ := mem_filter.mp hb
    exact hdis _ hb' (fun e => hj (e ▸ hb''))

lemma refinement (h : Stratum S F z) (ht : Third S z)
    (hg : Stratum S G u) (hu : Third S u) :
    (∀ A ∈ F, ∃ B ∈ G, A ⊆ B) ↔
      ∀ i ∈ S, ∀ j ∈ S, (∑ B ∈ S.powerset with i ∈ B ∧ j ∈ B, z B B) ≤
        ∑ B ∈ S.powerset with i ∈ B ∧ j ∈ B, u B B := by
  have hf := partition_of h ht
  have hg' := partition_of hg hu
  constructor
  · intro hs i hi j _
    obtain ⟨A,ha,hiA⟩ := hf.2.1 i hi
    obtain ⟨B,hb,hsub⟩ := hs A ha
    rw [blockEntry h ht ha hiA,blockEntry hg hu hb (hsub hiA)]
    by_cases hj : j ∈ A
    · simp [hj,hsub hj]
    simp only [if_neg hj]
    split <;> norm_num
  intro hs A ha
  obtain ⟨i,hi⟩ := (hf.1 _ ha).1
  have hiS := (hf.1 _ ha).2 hi
  obtain ⟨B,hb,hiB⟩ := hg'.2.1 i hiS
  refine ⟨B,hb,?_⟩
  intro j hj
  have hh := hs i hiS j ((hf.1 _ ha).2 hj)
  rw [blockEntry h ht ha hi,blockEntry hg hu hb hiB] at hh
  by_contra hn
  norm_num [hj,hn] at hh
end Slices270

namespace Slices270
open OMA.S_mo_270070 Finset PowerSeries
open scoped Classical
variable {S A B : Clade} {F : Family}
variable {R : Type} [Field R]

lemma extendFlag (hs : A ⊂ S) (hf : F ∈ flags A) : insert S F ∈ flags S := by
  obtain ⟨hb,he,_,ht⟩ := memFlags.mp hf
  refine memFlags.mpr ⟨?_,mem_insert_of_mem he,mem_insert_self _ _,?_⟩
  · intro B hB
    rcases mem_insert.mp hB with rfl|hB
    · exact Subset.rfl
    · exact (hb B hB).trans hs.1
  · intro B hB C hC
    rcases mem_insert.mp hB with rfl|hB0
    · refine Or.inr ?_
      rcases mem_insert.mp hC with rfl|hC
      · exact Subset.rfl
      · exact (hb C hC).trans hs.1
    rcases mem_insert.mp hC with rfl|hC
    · exact Or.inl ((hb B hB0).trans hs.1)
    · exact ht _ hB0 _ hC

lemma dropEnd (hs : S.Nonempty) (hf : F ∈ flags S) :
    ∃ A, A ⊂ S ∧ F.erase S ∈ flags A := by
  obtain ⟨hb,he,_,ht⟩ := memFlags.mp hf
  have he' : ∅ ∈ F.erase S := mem_erase.mpr ⟨hs.ne_empty.symm,he⟩
  obtain ⟨A,ha,hmax⟩ := exists_max_image (F.erase S) card ⟨∅,he'⟩
  obtain ⟨hne,haF⟩ := mem_erase.mp ha
  refine ⟨A,Finset.ssubset_iff_subset_ne.mpr ⟨hb A haF,hne⟩,
    memFlags.mpr ⟨?_,he',ha,fun _ hB _ hC => ht _ (mem_of_mem_erase hB) _ (mem_of_mem_erase hC)⟩⟩
  intro B hB
  rcases ht A haF B (mem_of_mem_erase hB) with h|h
  · exact (eq_of_subset_of_card_le h (hmax _ hB)).symm.subset
  · exact h

lemma top_not_mem (hs : A ⊂ S) (hf : F ∈ flags A) : S ∉ F :=
  fun h => hs.2 ((memFlags.mp hf).1 _ h)

lemma transition (w : ℕ → ℕ → R) (hs : A ⊂ S) (hf : F ∈ flags A) :
    weight w (insert S F) = weight w F * w S.card A.card := by
  obtain ⟨hb,_,ha,_⟩ := memFlags.mp hf
  have hp : predecessorSize (insert S F) S = A.card := by
    unfold predecessorSize
    apply le_antisymm
    · apply Finset.sup_le
      intro B hB
      obtain ⟨hm,ht⟩ := mem_filter.mp hB
      rcases mem_insert.mp hm with rfl|hm
      · exact (ht.2 Subset.rfl).elim
      exact card_le_card (hb B hm)
    · exact Finset.le_sup (f := card) (mem_filter.mpr ⟨mem_insert_of_mem ha,hs⟩)
  have hn : S ≠ ∅ := by
    intro h
    subst S
    exact hs.2 (empty_subset _)
  unfold weight
  rw [erase_insert_of_ne hn,prod_insert (fun h => top_not_mem hs hf (mem_of_mem_erase h)),hp,mul_comm]
  congr 1
  apply prod_congr rfl
  intro B hB
  have hsub := hb _ (mem_of_mem_erase hB)
  have hbad : ¬ S ⊂ B := fun h => hs.2 (h.1.trans hsub)
  simp [predecessorSize,filter_insert,hbad]

def smaller (S : Clade) : Family :=
  S.powerset.filter fun A => A ⊂ S

lemma mem_smaller : A ∈ smaller S ↔ A ⊂ S := by
  simp only [smaller,mem_filter,mem_powerset]
  exact ⟨And.right,fun h => ⟨h.1,h⟩⟩

noncomputable def faceSum (w : ℕ → ℕ → R) (S : Clade) : R :=
  ∑ F ∈ flags S, weight w F

lemma peel (w : ℕ → ℕ → R) (hs : S.Nonempty) :
    faceSum w S = ∑ A ∈ smaller S, faceSum w A * w S.card A.card := by
  unfold faceSum
  simp_rw [sum_mul]
  rw [sum_sigma']
  symm
  refine sum_bij (fun p _ => insert S p.2) ?_ ?_ ?_ ?_
  · rintro ⟨A,F⟩ h
    obtain ⟨ha,hf⟩ := mem_sigma.mp h
    exact extendFlag (mem_smaller.mp ha) hf
  · rintro ⟨A,F⟩ h ⟨B,G⟩ h' eq
    obtain ⟨ha,hf⟩ := mem_sigma.mp h
    obtain ⟨hb,hg⟩ := mem_sigma.mp h'
    have hfg : F = G := by
      have h := congrArg (fun L : Family => L.erase S) eq
      change (insert S F).erase S = (insert S G).erase S at h
      rwa [erase_insert (top_not_mem (mem_smaller.mp ha) hf),
        erase_insert (top_not_mem (mem_smaller.mp hb) hg)] at h
    subst G
    obtain ⟨hfa,_,ha',_⟩ := memFlags.mp hf
    obtain ⟨hfb,_,hb',_⟩ := memFlags.mp hg
    have e : A = B := Subset.antisymm (hfb _ ha') (hfa _ hb')
    subst B
    rfl
  · intro F hf
    obtain ⟨A,ha,hA⟩ := dropEnd hs hf
    exact ⟨⟨A,F.erase S⟩,mem_sigma.mpr ⟨mem_smaller.mpr ha,hA⟩,
      insert_erase (memFlags.mp hf).2.2.1⟩
  · rintro ⟨A,F⟩ h
    obtain ⟨ha,hf⟩ := mem_sigma.mp h
    exact (transition w (mem_smaller.mp ha) hf).symm

lemma no_labels (w : ℕ → ℕ → R) : faceSum w ∅ = 1 := by
  have h : flags ∅ = {{∅}} := by
    ext F
    rw [memFlags,mem_singleton]
    constructor
    · rintro ⟨h,e,_⟩
      ext A
      rw [mem_singleton]
      exact ⟨fun ha => subset_empty.mp (h _ ha),fun he => he.symm ▸ e⟩
    · rintro rfl
      simp [TotallyNested]
  simp [faceSum,h,weight]

end Slices270

namespace Slices270
open OMA.S_mo_270070 Finset PowerSeries
open scoped Classical
variable {S A B : Clade} {F : Family}
variable {R : Type} [Field R]

lemma dimensions (w : ℕ → ℕ → R) (hs : S.Nonempty)
    (ih : ∀ A, A ⊂ S → faceSum w A = faceSum w (range A.card)) :
    faceSum w S = ∑ k ∈ range S.card, (S.card.choose k : R) *
      (faceSum w (range k) * w S.card k) := by
  have hm : ∀ A ∈ smaller S, A.card ∈ range S.card :=
    fun _ ha => mem_range.mpr (card_lt_card (mem_smaller.mp ha))
  rw [peel w hs,←sum_fiberwise_of_maps_to (g:=card) hm]
  refine sum_congr rfl fun k hk => ?_
  have hk' := mem_range.mp hk
  have hh : (smaller S).filter (fun A => A.card = k) = S.powersetCard k := by
    ext A
    rw [mem_filter,mem_smaller,mem_powersetCard]
    constructor
    · exact fun h => ⟨h.1.1,h.2⟩
    rintro ⟨h,rfl⟩
    refine ⟨Finset.ssubset_iff_subset_ne.mpr ⟨h,?_⟩,rfl⟩
    exact ne_of_apply_ne card hk'.ne
  rw [hh]
  calc
    _ = ∑ _A ∈ S.powersetCard k, faceSum w (range k) * w S.card k := by
      refine sum_congr rfl fun A hA => ?_
      obtain ⟨hsub,ha⟩ := mem_powersetCard.mp hA
      rw [ih A (Finset.ssubset_iff_subset_ne.mpr ⟨hsub,
        ne_of_apply_ne card (by omega)⟩),ha]
    _ = _ := by rw [sum_const,card_powersetCard,nsmul_eq_mul]

lemma same_size (w : ℕ → ℕ → R) (S : Clade) :
    faceSum w S = faceSum w (range S.card) := by
  induction eqn : S.card using Nat.strong_induction_on generalizing S with
  | h n ih =>
    rcases n with _|n
    · have he := card_eq_zero.mp ‹S.card = 0›
      simp [he]
    have he : S.card = n + 1 := by assumption
    have pos : S.Nonempty := card_pos.mp (by omega)
    have pos' : (range (n + 1)).Nonempty := nonempty_range_iff.mpr (by omega)
    rw [dimensions w pos,dimensions w pos',card_range,he]
    · intro A ha
      apply ih A.card _ A rfl
      simpa using card_lt_card ha
    · intro A ha
      apply ih A.card _ A rfl
      exact (card_lt_card ha).trans_eq he

variable [CharZero R]

lemma convolution (d : ℕ) (hd : d ≤ 1) (rows : ℕ → PowerSeries R)
    (hn : ∀ n, constantCoeff (rows n) ≠ 0) (n : ℕ) :
    ∑ k ∈ range (n+1), coeff k (series d rows) * coeff (n-k) (rows k) =
      if n = 0 then 1 else 0 := by
  let W := step d rows
  have hcoeff (k : ℕ) : coeff k (series d rows) =
      faceSum W (range k) / (constantCoeff (rows 0) * ((k+d).factorial : R)) := by
    rw [series,coeff_mk]
    rfl
  by_cases h : n = 0
  · subst n
    have hd' : d = 0 ∨ d = 1 := by omega
    rcases hd' with rfl|rfl <;> simp [hcoeff,no_labels,coeff_zero_eq_constantCoeff,hn]
  have p : (range n).Nonempty := nonempty_range_iff.mpr h
  have hs := dimensions W p (fun A _ => same_size W A)
  rw [card_range] at hs
  rw [if_neg h,sum_range_succ, Nat.sub_self,coeff_zero_eq_constantCoeff,hcoeff n,hs]
  rw [div_eq_mul_inv, mul_assoc, Finset.sum_mul, ←Finset.sum_add_distrib]
  apply sum_eq_zero
  intro k hk
  have hk' := mem_range.mp hk
  have a : (n.choose k : R) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hk'.le).ne'
  have b : ((k+d).factorial : R) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_pos _).ne'
  have c : ((n+d).factorial : R) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_pos _).ne'
  have hN := hn n
  have h0 := hn 0
  rw [hcoeff]
  change _ + _ * _ = _
  simp only [W,step]
  field_simp
  ring

end Slices270

namespace Slices270
open OMA.S_mo_270070 Finset PowerSeries
open scoped Classical
variable {R : Type} [Field R] [CharZero R]

lemma multiply (f : PowerSeries R) (h : constantCoeff f ≠ 0) :
    series 0 (fun _ => f) * f = 1 := by
  ext n
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j => coeff i (series 0 (fun _ => f)) * coeff j f),coeff_one]
  exact convolution 0 (by decide) (fun _ => f) (fun _ => h) n

lemma compose (f : PowerSeries R) (h : constantCoeff f ≠ 0) :
    (X * series 1 (fun k => f ^ (k+1))).subst ((X : PowerSeries R) * f) =
      (X : PowerSeries R) := by
  let g := series 1 (fun k => f ^ (k+1))
  have hs : HasSubst (X * f) :=
    HasSubst.of_constantCoeff_zero (show constantCoeff (X * f) = 0 by simp)
  change (X * g).subst ((X : PowerSeries R) * f) = (X : PowerSeries R)
  ext n
  rw [coeff_subst' hs, finsum_eq_sum_of_support_subset _ (s:=range (n+1)) ?_]
  · cases n with
    | zero => simp
    | succ n =>
      rw [sum_range_succ',coeff_X]
      have cv := convolution 1 (by decide) (fun k => f ^ (k+1))
        (fun k => by rw [map_pow]; exact pow_ne_zero _ h) n
      simp only [coeff_zero_eq_constantCoeff, map_mul, constantCoeff_X, zero_mul,
        zero_smul,add_zero, Nat.succ.injEq]
      convert cv using 1
      refine sum_congr rfl fun k hk => ?_
      have hk' : k + 1 ≤ n + 1 := mem_range.mp hk
      rw [coeff_succ_X_mul, smul_eq_mul, mul_pow, coeff_X_pow_mul',if_pos hk',
        Nat.add_sub_add_right]
  · intro d hd
    by_contra hlt
    have hn : ¬ d ≤ n := by simpa [mem_range] using hlt
    change coeff d (X * g) • coeff n ((X * f) ^ d) ≠ 0 at hd
    rw [mul_pow,coeff_X_pow_mul',if_neg hn,smul_zero] at hd
    exact hd rfl

end Slices270

namespace Slices270
open PowerSeries
variable {R : Type} [Field R]

lemma other_side (P Q : PowerSeries R) (hp : constantCoeff P = 0)
    (h1 : coeff 1 P ≠ 0) (hq : Q.subst P = X) : P.subst Q = X := by
  let B := P.substInvOfIsUnit (isUnit_iff_ne_zero.mpr h1)
  have right : P.subst B = X := subst_substInvOfIsUnit_right P hp _
  have hb : HasSubst B :=
    HasSubst.of_constantCoeff_zero (show constantCoeff B = 0 from constantCoeff_substInvOfIsUnit P _)
  have he : Q = B := by
    have hcomp := subst_comp_subst_apply (HasSubst.of_constantCoeff_zero hp) hb Q
    rw [hq,right,X_subst,subst_X hb] at hcomp
    exact hcomp.symm
  rwa [he]

end Slices270

open Slices270 OMA.S_mo_270070 PowerSeries

theorem OMA.solution : type_of% @OMA.S_mo_270070.main := by
  refine ⟨fun S F => ⟨chains S F,tubings S F,partitions S F,?_⟩,?_,?_,geometric_flags,?_⟩
  · intro z z' hz ht hz' ht'
    exact (Slices270.unique hz ht).trans (Slices270.unique hz' ht').symm
  · intro _ _ _ _ _ P
    exact closure_criterion P
  · intro _ _ _ _ _
    exact refinement
  · intro K inst inst' f h r
    have hl := Slices270.compose f h
    exact ⟨other_side _ r (by simp) (by simpa [coeff_zero_eq_constantCoeff] using h) hl,
      hl,multiply f h⟩
