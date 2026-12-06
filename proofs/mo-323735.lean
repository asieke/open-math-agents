import OMAStatements.S_mo_323735

namespace OMAProofMo323735

open OMA.S_mo_323735

/-- Incremental stage checks are equivalent to being an embedding. -/
lemma embeds_iff {m n k : ℕ} (p : LogGraph m k) (h : LogGraph n k) (f : Fin m → Fin n) :
    Embeds p h f ↔ ∀ i, stageOK p h f i := by
  constructor
  · rintro ⟨hinj, htag, harc⟩ i
    refine ⟨htag i, fun j hj hfe => ?_, fun j _ key => ⟨harc j i key, harc i j key⟩⟩
    exact (ne_of_lt hj) (hinj hfe)
  · intro hs
    refine ⟨?_, fun i => (hs i).1, ?_⟩
    · intro a b hab
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact (hs b).2.1 a hlt hab
      · exact (hs a).2.1 b hgt hab.symm
    · intro i j key
      rcases le_total i j with hij | hji
      · exact ((hs j).2.2 i hij key).1
      · exact ((hs i).2.2 j hji key).2

/-- For an embedding, the chosen image lies in every justified bucket. -/
lemma mem_pool_of_embeds {m n k : ℕ} (p : LogGraph m k) (h : LogGraph n k)
    (f : Fin m → Fin n) (hf : Embeds p h f) (i : Fin m) (s : Probe m k)
    (hj : justified p i s) : f i ∈ pool p h f i s := by
  obtain ⟨_, htag, harc⟩ := hf
  unfold pool
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  refine ⟨htag i, ?_⟩
  cases s with
  | tagOnly => trivial
  | loopAt key => exact lt_of_lt_of_le hj (harc i i key)
  | fromEarlier j key => exact lt_of_lt_of_le hj.2 (harc j i key)
  | toEarlier j key => exact lt_of_lt_of_le hj.2 (harc i j key)

/-- Exact trace count of an embedding. -/
lemma traces_card_mul {m n k d : ℕ} (p : LogGraph m k) (h : LogGraph n k)
    (select : (Fin m → Fin n) → Fin m → Probe m k) (pick : Picker m n d)
    (hj : ∀ f i, justified p i (select f i))
    (huniform : ∀ f i v, v ∈ pool p h f i (select f i) →
      (Finset.univ.filter (fun z => pick f i z = some v)).card *
        (pool p h f i (select f i)).card = d)
    (f : Fin m → Fin n) (hf : Embeds p h f) :
    (traces pick f).card * (∏ i, (pool p h f i (select f i)).card) = d ^ m := by
  unfold traces
  rw [Fintype.card_piFinset, ← Finset.prod_mul_distrib]
  have hstage : ∀ i ∈ (Finset.univ : Finset (Fin m)),
      (tickets pick f i).card * (pool p h f i (select f i)).card = d := by
    intro i _
    exact huniform f i (f i) (mem_pool_of_embeds p h f hf i _ (hj f i))
  rw [Finset.prod_congr rfl hstage]
  simp

/-- A causal picker lets one recover the map from any of its traces. -/
lemma traces_determine {m n d : ℕ} (pick : Picker m n d) (hc : Causal pick)
    (f g : Fin m → Fin n) (t : Fin m → Fin d)
    (hf : t ∈ traces pick f) (hg : t ∈ traces pick g) : f = g := by
  unfold traces at hf hg
  rw [Fintype.mem_piFinset] at hf hg
  funext i
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    have h1 := hf i
    have h2 := hg i
    unfold tickets at h1 h2
    rw [Finset.mem_filter] at h1 h2
    have h3 := hc f g i ih (t i)
    rw [h1.2, h2.2] at h3
    exact Option.some.inj h3

end OMAProofMo323735

open OMA.S_mo_323735 OMAProofMo323735

theorem OMA.solution : type_of% @OMA.S_mo_323735.main := by
  intro m n k d p h select pick cap hc hj huniform hcap
  have h2 : ∀ f ∈ embeddings p h,
      (traces pick f).card * (∏ i, (pool p h f i (select f i)).card) = d ^ m := by
    intro f hf
    have hf' : Embeds p h f := by
      unfold embeddings at hf
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hf
      exact hf
    exact traces_card_mul p h select pick hj huniform f hf'
  have h3 : (∑ f ∈ embeddings p h,
      (traces pick f).card * (∏ i, (pool p h f i (select f i)).card)) =
      (embeddings p h).card * d ^ m := by
    rw [Finset.sum_congr rfl h2, Finset.sum_const, smul_eq_mul]
  refine ⟨embeds_iff p h, h2, h3, ?_⟩
  rw [← h3]
  have hdisj : ((embeddings p h).biUnion (traces pick)).card =
      ∑ f ∈ embeddings p h, (traces pick f).card := by
    apply Finset.card_biUnion
    intro f _ g _ hne
    show Disjoint (traces pick f) (traces pick g)
    rw [Finset.disjoint_left]
    intro t htf htg
    exact hne (traces_determine pick hc f g t htf htg)
  rw [hdisj, Finset.sum_mul]
  apply Finset.sum_le_sum
  intro f _
  apply Nat.mul_le_mul_left
  apply Finset.prod_le_prod'
  intro i _
  exact hcap f i
