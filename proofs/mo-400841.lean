import OMAStatements.S_mo_400841

open MeasureTheory Set Topology
open scoped ENNReal

namespace OMA.P400841

def Kset (g : ℕ → ℕ) : Set (ℕ → ℕ) := {z | ∀ n, z n ≤ g n}
def Sset (k : ℕ) (g : ℕ → ℕ) : Set (ℕ → ℕ) := {z | ∀ n < k, z n ≤ g n}

lemma isCompact_Kset (g : ℕ → ℕ) : IsCompact (Kset g) := by
  have : Kset g = Set.pi univ (fun n => Iic (g n)) := by
    ext z; simp [Kset, Pi.le_def]
  rw [this]
  exact isCompact_univ_pi (fun n => (Set.finite_Iic (g n)).isCompact)

lemma Kset_sub_Sset (k : ℕ) (g : ℕ → ℕ) : Kset g ⊆ Sset k g := fun _ hz n _ => hz n

lemma Sset_congr {k : ℕ} {g g' : ℕ → ℕ} (h : ∀ n < k, g n = g' n) : Sset k g = Sset k g' := by
  ext z; simp only [Sset, mem_ofPred_eq]
  constructor
  · intro hz n hn; rw [← h n hn]; exact hz n hn
  · intro hz n hn; rw [h n hn]; exact hz n hn

lemma exists_Sset_subset (g : ℕ → ℕ) (V : Set (ℕ → ℕ)) (hV : IsOpen V) (hK : Kset g ⊆ V) :
    ∃ k, Sset k g ⊆ V := by
  let U : ℕ → Set (ℕ → ℕ) := fun N => {z | PiNat.cylinder z N ⊆ V}
  have hUo : ∀ N, IsOpen (U N) := by
    intro N
    rw [isOpen_iff_mem_nhds]
    intro z hz
    apply Filter.mem_of_superset ((PiNat.isOpen_cylinder (fun _ : ℕ => ℕ) z N).mem_nhds (PiNat.self_mem_cylinder z N))
    intro w hw
    have : PiNat.cylinder w N = PiNat.cylinder z N := by
      ext u; simp only [PiNat.mem_cylinder_iff] at hw ⊢
      constructor
      · intro hu i hi; rw [hu i hi, hw i hi]
      · intro hu i hi; rw [hu i hi, hw i hi]
    show PiNat.cylinder w N ⊆ V
    rw [this]; exact hz
  have hcov : Kset g ⊆ ⋃ N, U N := by
    intro z hz
    have hzV : V ∈ 𝓝 z := hV.mem_nhds (hK hz)
    rcases (PiNat.isTopologicalBasis_cylinders (fun _ : ℕ => ℕ)).mem_nhds_iff.1 hzV with
      ⟨t, ⟨x, N, rfl⟩, hzt, htV⟩
    refine mem_iUnion.2 ⟨N, ?_⟩
    show PiNat.cylinder z N ⊆ V
    have : PiNat.cylinder z N = PiNat.cylinder x N := by
      ext u; simp only [PiNat.mem_cylinder_iff] at hzt ⊢
      constructor
      · intro hu i hi; rw [hu i hi, hzt i hi]
      · intro hu i hi; rw [hu i hi, hzt i hi]
    rw [this]; exact htV
  have hdir : Directed (· ⊆ ·) U := by
    apply Monotone.directed_le
    intro a b hab z hz
    exact (PiNat.cylinder_anti z hab).trans hz
  obtain ⟨N, hN⟩ := (isCompact_Kset g).elim_directed_cover U hUo hcov hdir
  refine ⟨N, fun w hw => ?_⟩
  let t : ℕ → ℕ := fun n => if n < N then w n else 0
  have ht : t ∈ Kset g := by
    intro n; by_cases hn : n < N
    · simp only [t, if_pos hn]; exact hw n hn
    · simp only [t, if_neg hn]; exact Nat.zero_le _
  apply hN ht
  intro i hi
  simp only [t, if_pos hi]


lemma Sset_succ_eq (k : ℕ) (h : ℕ → ℕ) :
    Sset k h = ⋃ m, Sset (k + 1) (Function.update h k m) := by
  ext z
  simp only [mem_iUnion]
  constructor
  · intro hz
    refine ⟨z k, fun n hn => ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.1 hn with hn | rfl
    · rw [Function.update_of_ne (Nat.ne_of_lt hn)]; exact hz n hn
    · simp
  · rintro ⟨m, hm⟩ n hn
    have := hm n (Nat.lt_succ_of_lt hn)
    rwa [Function.update_of_ne (Nat.ne_of_lt hn)] at this

lemma Sset_mono (k : ℕ) (h : ℕ → ℕ) : Monotone (fun m => Sset (k + 1) (Function.update h k m)) := by
  intro a b hab z hz n hn
  have := hz n hn
  rcases Nat.lt_succ_iff_lt_or_eq.1 hn with hn' | rfl
  · rwa [Function.update_of_ne (Nat.ne_of_lt hn')] at this ⊢
  · simp only [Function.update_self] at this ⊢; omega

lemma step {X : Type*} [MeasurableSpace X] (μ : Measure X) (f : (ℕ → ℕ) → X) (c : ℝ≥0∞)
    (k : ℕ) (h : ℕ → ℕ) (hc : c < μ (f '' Sset k h)) :
    ∃ m, c < μ (f '' Sset (k + 1) (Function.update h k m)) := by
  rw [Sset_succ_eq, image_iUnion] at hc
  have hmono : Monotone (fun m => f '' Sset (k + 1) (Function.update h k m)) :=
    fun a b hab => image_mono (Sset_mono k h hab)
  rw [hmono.measure_iUnion] at hc
  exact lt_iSup_iff.1 hc

lemma key {X : Type*} [TopologicalSpace X] [MeasurableSpace X] (μ : Measure X) [μ.OuterRegular]
    (f : (ℕ → ℕ) → X) (hf : Continuous f) (c : ℝ≥0∞) (hc : c < μ (range f)) :
    ∃ g, c ≤ μ (f '' Kset g) := by
  have st := step μ f c
  choose! m hm using st
  let H : ℕ → ℕ → ℕ := fun k =>
    Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => 0) (fun k h => Function.update h k (m k h)) k
  have hH : ∀ k, H (k + 1) = Function.update (H k) k (m k (H k)) := fun k => rfl
  have hpos : ∀ k, c < μ (f '' Sset k (H k)) := by
    intro k
    induction k with
    | zero =>
      have : Sset 0 (H 0) = univ := by ext z; simp [Sset]
      rw [this, image_univ]; exact hc
    | succ k ih => rw [hH]; exact hm k (H k) ih
  let g : ℕ → ℕ := fun n => H (n + 1) n
  have hstab : ∀ n j, n < j → H j n = g n := by
    intro n j hj
    induction j with
    | zero => omega
    | succ j ih =>
      rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj' | hj'
      · rw [hH, Function.update_of_ne (Nat.ne_of_lt hj')]; exact ih hj'
      · subst hj'; rfl
  have hS : ∀ k, Sset k g = Sset k (H k) := fun k =>
    Sset_congr (fun n hn => (hstab n k hn).symm)
  refine ⟨g, ?_⟩
  by_contra hlt
  rw [not_le] at hlt
  obtain ⟨U, hKU, hUo, hU⟩ := Set.exists_isOpen_lt_of_lt _ c hlt
  obtain ⟨k, hk⟩ := exists_Sset_subset g (f ⁻¹' U) (hUo.preimage hf)
    (fun z hz => hKU (mem_image_of_mem f hz))
  have h1 : f '' Sset k (H k) ⊆ U := by
    rw [← hS k, image_subset_iff]; exact hk
  exact absurd (lt_of_lt_of_le (hpos k) (measure_mono h1)) (not_lt.2 hU.le)

lemma not_countable_baire : ¬ Countable (ℕ → ℕ) := by
  intro h
  obtain ⟨s, hs⟩ := exists_surjective_nat (ℕ → ℕ)
  apply Function.cantor_surjective (fun n => {k | s n k = 1})
  intro S
  classical
  obtain ⟨n, hn⟩ := hs (fun k => if k ∈ S then 1 else 0)
  refine ⟨n, ?_⟩
  ext k
  simp only [mem_ofPred_eq, hn]
  split_ifs with hk <;> simp [hk]

lemma not_countable_I : ¬ Countable OMA.S_mo_400841.I := by
  intro h
  have := Cardinal.mk_Icc_real (show (0:ℝ) < 1 by norm_num)
  have h2 := Cardinal.mk_le_aleph0_iff.2 h
  rw [this] at h2
  exact absurd h2 (not_le.2 Cardinal.aleph0_lt_continuum)

lemma isClosed_C {X : Type*} [TopologicalSpace X] [T2Space X] (f : (ℕ → ℕ) → X)
    (hf : Continuous f) : IsClosed {p : X × (ℕ → ℕ) | p.1 ∈ f '' Kset p.2} := by
  rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
  rintro ⟨x, g⟩ hp
  simp only [mem_compl_iff, mem_ofPred_eq] at hp
  have hKc : IsCompact (f '' Kset g) := (isCompact_Kset g).image hf
  obtain ⟨U, W, hUo, hWo, hKU, hxW, hUW⟩ :=
    SeparatedNhds.of_isCompact_isCompact hKc isCompact_singleton
      (disjoint_singleton_right.2 hp)
  obtain ⟨k, hk⟩ := exists_Sset_subset g (f ⁻¹' U) (hUo.preimage hf)
    (fun z hz => hKU (mem_image_of_mem f hz))
  have hn : W ×ˢ PiNat.cylinder g k ∈ 𝓝 (x, g) :=
    prod_mem_nhds (hWo.mem_nhds (hxW rfl))
      ((PiNat.isOpen_cylinder (fun _ : ℕ => ℕ) g k).mem_nhds (PiNat.self_mem_cylinder g k))
  apply Filter.mem_of_superset hn
  rintro ⟨x', g'⟩ ⟨hx', hg'⟩ hq
  simp only [mem_ofPred_eq] at hq
  obtain ⟨z, hz, rfl⟩ := hq
  have hS : Sset k g' = Sset k g := Sset_congr (fun n hn => (PiNat.mem_cylinder_iff.1 hg') n hn)
  have : z ∈ f ⁻¹' U := hk (hS ▸ Kset_sub_Sset k g' hz)
  exact hUW.le_bot ⟨this, hx'⟩

end OMA.P400841

open OMA.P400841

theorem OMA.solution : type_of% @OMA.S_mo_400841.main := by
  intro A hA
  rw [AnalyticSet] at hA
  rcases hA with rfl | ⟨f, hf, rfl⟩
  · refine ⟨∅, MeasurableSet.empty, by simp, ?_⟩
    intro μ _ _ h
    simp at h
  let e : (ℕ → ℕ) ≃ᵐ OMA.S_mo_400841.I :=
    PolishSpace.measurableEquivOfNotCountable not_countable_baire not_countable_I
  let C : Set (OMA.S_mo_400841.I × (ℕ → ℕ)) := {p | p.1 ∈ f '' Kset p.2}
  have hC : MeasurableSet C := (isClosed_C f hf).measurableSet
  refine ⟨Prod.map id e.symm ⁻¹' C, ?_, ?_, ?_⟩
  · exact (measurable_id.prodMap e.symm.measurable) hC
  · ext x
    simp only [mem_image, mem_preimage, Prod.exists, Prod.map_apply, id_eq, C, mem_ofPred_eq]
    constructor
    · rintro ⟨a, b, ⟨z, -, rfl⟩, rfl⟩; exact ⟨z, rfl⟩
    · rintro ⟨z, rfl⟩
      exact ⟨f z, e z, ⟨z, fun n => by simp, rfl⟩, rfl⟩
  · intro μ _ _ hμ
    obtain ⟨g, hg⟩ := key μ f hf (1 / 2) (by rw [hμ]; norm_num)
    refine ⟨e g, ?_⟩
    have hK : MeasurableSet (f '' Kset g) := ((isCompact_Kset g).image hf).measurableSet
    have : (fun x => (Prod.map id e.symm ⁻¹' C).indicator (fun _ => (1 : ℝ)) (x, e g))
        = (f '' Kset g).indicator 1 := by
      ext x
      have hmem : ((x, e g) ∈ Prod.map id e.symm ⁻¹' C) ↔ x ∈ f '' Kset g := by
        simp only [mem_preimage, Prod.map_apply, id_eq, MeasurableEquiv.symm_apply_apply, C,
          mem_ofPred_eq]
      by_cases hx : x ∈ f '' Kset g
      · rw [indicator_of_mem (hmem.2 hx), indicator_of_mem hx]; rfl
      · rw [indicator_of_notMem (fun h => hx (hmem.1 h)), indicator_of_notMem hx]
    rw [this, integral_indicator_one hK]
    apply ENNReal.toReal_pos
    · exact (lt_of_lt_of_le (by norm_num) hg).ne'
    · exact measure_ne_top _ _
