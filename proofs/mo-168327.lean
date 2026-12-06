import OMAStatements.S_mo_168327

namespace OMA.S_mo_168327.Dis

open OMA.S_mo_168327

noncomputable def pc : Point := !₂[1/2, 0]
noncomputable def pP (u : ℝ) : Point := !₂[u, 2*u^2 - 2*u + 1]

lemma seg_coords {a b q : Point} (h : q ∈ segment ℝ a b) :
    ∃ s : ℝ, 0 ≤ s ∧ s ≤ 1 ∧ q = (1 - s) • a + s • b ∧
      q 0 = (1 - s) * a 0 + s * b 0 ∧ q 1 = (1 - s) * a 1 + s * b 1 := by
  obtain ⟨s1, s2, hs1, hs2, hs, rfl⟩ := h
  obtain rfl : s1 = 1 - s2 := by linarith
  refine ⟨s2, hs2, by linarith, rfl, ?_, ?_⟩ <;> simp

lemma chord_ray {u a b : ℝ} (hu0 : 0 < u) (hu1 : u < 1) (hab : a ≠ b) {q : Point}
    (h1 : q ∈ segment ℝ pc (pP u)) (h2 : q ∈ segment ℝ (pP a) (pP b)) :
    q = pP u ∧ (q = pP a ∨ q = pP b) := by
  obtain ⟨s, hs0, hs1, hq1, hX1, hY1⟩ := seg_coords h1
  obtain ⟨r, hr0, hr1, hq2, hX2, hY2⟩ := seg_coords h2
  simp only [pc, pP] at hX1 hY1 hX2 hY2
  simp at hX1 hY1 hX2 hY2
  have key : (1 - s) * (1 - s * (2*u-1)^2) / 2 + 2 * r * (1 - r) * (a - b)^2 = 0 := by
    have hX := hX1.symm.trans hX2
    have hY := hY1.symm.trans hY2
    linear_combination (2 * ((1 - s) * (1/2) + s * u) + 2 * ((1 - r) * a + r * b) - 2) * hX - hY
  have hpos : 0 < 1 - s * (2*u-1)^2 := by nlinarith
  have hA : 0 ≤ (1 - s) * (1 - s * (2*u-1)^2) / 2 := by
    have : 0 ≤ 1 - s := by linarith
    positivity
  have hB : 0 ≤ 2 * r * (1 - r) * (a - b)^2 := by
    have : 0 ≤ 1 - r := by linarith
    positivity
  have hA0 : (1 - s) * (1 - s * (2*u-1)^2) = 0 := by linarith
  have hB0 : r * (1 - r) * (a - b)^2 = 0 := by linarith
  have hs : s = 1 := by
    rcases mul_eq_zero.1 hA0 with h | h
    · linarith
    · linarith
  have hab' : (a - b)^2 ≠ 0 := by
    have : a - b ≠ 0 := sub_ne_zero.2 hab
    positivity
  subst hs
  refine ⟨by simp [hq1], ?_⟩
  rcases mul_eq_zero.1 hB0 with h | h
  · rcases mul_eq_zero.1 h with h | h
    · left; rw [hq2, h]; simp
    · right; rw [hq2, show r = 1 by linarith]; simp
  · exact absurd h hab'

lemma ray_ray {u v : ℝ} (hu0 : 0 < u) (hu1 : u < 1) (hv0 : 0 < v) (hv1 : v < 1) (huv : u ≠ v)
    {q : Point} (h1 : q ∈ segment ℝ pc (pP u)) (h2 : q ∈ segment ℝ pc (pP v)) : q = pc := by
  obtain ⟨s, hs0, hs1, hq1, hX1, hY1⟩ := seg_coords h1
  obtain ⟨r, hr0, hr1, hq2, hX2, hY2⟩ := seg_coords h2
  simp only [pc, pP] at hX1 hY1 hX2 hY2
  simp at hX1 hY1 hX2 hY2
  have hX := hX1.symm.trans hX2
  have hY := hY1.symm.trans hY2
  have key : s * ((u - v) * (1 - (2*u-1)*(2*v-1)) / 2) = 0 := by
    linear_combination (2*v^2 - 2*v + 1) * hX - (v - 1/2) * hY
  have hne : (u - v) * (1 - (2*u-1)*(2*v-1)) / 2 ≠ 0 := by
    have h1 : u - v ≠ 0 := sub_ne_zero.2 huv
    have h2 : 1 - (2*u-1)*(2*v-1) ≠ 0 := by nlinarith
    positivity
  have hs : s = 0 := by
    rcases mul_eq_zero.1 key with h | h
    · exact h
    · exact absurd h hne
  rw [hq1, hs]; simp

lemma mem_nc {n : ℕ} (x : Fin n → Point) (G : Finset (Set Point)) :
    G ∈ noncrossingGraphs x ↔ G ⊆ availableEdges x ∧
      ∀ s ∈ G, ∀ t ∈ G, s ≠ t → s ∩ t ⊆ endpoints x s ∩ endpoints x t := by
  unfold noncrossingGraphs
  simp only [Finset.mem_filter, Finset.mem_powerset]

lemma toggle {n : ℕ} (x : Fin n → Point) (e : Set Point) (he : e ∈ availableEdges x)
    (hfree : ∀ t ∈ availableEdges x, t ≠ e → e ∩ t ⊆ endpoints x e ∩ endpoints x t) :
    2 * ((noncrossingGraphs x).filter (fun G => e ∈ G)).card = (noncrossingGraphs x).card := by
  classical
  have h := Finset.card_filter_add_card_filter_not (s := noncrossingGraphs x) (fun G => e ∈ G)
  have hbij : ((noncrossingGraphs x).filter (fun G => e ∈ G)).card =
      ((noncrossingGraphs x).filter (fun G => e ∉ G)).card := by
    apply Finset.card_nbij' (fun G => G.erase e) (fun G => insert e G)
    · intro G hG
      simp only [Finset.coe_filter, Set.mem_ofPred_eq] at hG ⊢
      refine ⟨?_, Finset.notMem_erase e G⟩
      rw [mem_nc] at hG ⊢
      refine ⟨(Finset.erase_subset e G).trans hG.1.1, ?_⟩
      intro s hs t ht hst
      exact hG.1.2 s (Finset.mem_of_mem_erase hs) t (Finset.mem_of_mem_erase ht) hst
    · intro G hG
      simp only [Finset.coe_filter, Set.mem_ofPred_eq] at hG ⊢
      refine ⟨?_, Finset.mem_insert_self e G⟩
      rw [mem_nc] at hG ⊢
      refine ⟨Finset.insert_subset he hG.1.1, ?_⟩
      intro s hs t ht hst
      rw [Finset.mem_insert] at hs ht
      rcases hs with rfl | hs <;> rcases ht with rfl | ht
      · exact absurd rfl hst
      · exact hfree t (hG.1.1 ht) (Ne.symm hst)
      · exact fun q hq => (hfree s (hG.1.1 hs) hst ⟨hq.2, hq.1⟩).symm
      · exact hG.1.2 s hs t ht hst
    · intro G hG
      simp only [Finset.coe_filter, Set.mem_ofPred_eq] at hG
      exact Finset.insert_erase hG.2
    · intro G hG
      simp only [Finset.coe_filter, Set.mem_ofPred_eq] at hG
      exact Finset.erase_insert hG.2
  omega

lemma mean_ge {n : ℕ} (x : Fin n → Point) (U : Finset (Set Point))
    (hU : ∀ e ∈ U, e ∈ availableEdges x ∧
      ∀ t ∈ availableEdges x, t ≠ e → e ∩ t ⊆ endpoints x e ∩ endpoints x t) :
    (∑ e ∈ U, Metric.diam e) / 2 ≤ meanTotalLength x := by
  classical
  have hF : 0 < ((noncrossingGraphs x).card : ℝ) := by
    have : (∅ : Finset (Set Point)) ∈ noncrossingGraphs x := by
      rw [mem_nc]; simp
    exact_mod_cast Finset.card_pos.2 ⟨_, this⟩
  have step1 : ∀ G ∈ noncrossingGraphs x,
      ∑ e ∈ U, (if e ∈ G then Metric.diam e else 0) ≤ ∑ s ∈ G, Metric.diam s := by
    intro G _
    rw [← Finset.sum_filter]
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro e he
      exact (Finset.mem_filter.1 he).2
    · intros; exact Metric.diam_nonneg
  have step2 : ∑ G ∈ noncrossingGraphs x, ∑ e ∈ U, (if e ∈ G then Metric.diam e else 0) =
      ∑ e ∈ U, Metric.diam e * (((noncrossingGraphs x).card : ℝ) / 2) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl ?_
    intro e he
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    have h2 := toggle x e (hU e he).1 (hU e he).2
    have h3 : (((noncrossingGraphs x).filter (fun G => e ∈ G)).card : ℝ) =
        ((noncrossingGraphs x).card : ℝ) / 2 := by
      rw [← h2]; push_cast; ring
    rw [h3]; ring
  unfold meanTotalLength
  simp only
  rw [le_div_iff₀ hF]
  calc (∑ e ∈ U, Metric.diam e) / 2 * ((noncrossingGraphs x).card : ℝ)
      = ∑ e ∈ U, Metric.diam e * (((noncrossingGraphs x).card : ℝ) / 2) := by
        rw [Finset.sum_div, Finset.sum_mul]; refine Finset.sum_congr rfl ?_; intros; ring
    _ = _ := step2.symm
    _ ≤ _ := Finset.sum_le_sum step1

lemma mem_avail {n : ℕ} (x : Fin n → Point) (a b : Fin n) (h : x a ≠ x b) :
    segment ℝ (x a) (x b) ∈ availableEdges x := by
  unfold availableEdges
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨(a, b), h, rfl⟩

lemma ep_left {n : ℕ} (x : Fin n → Point) (a b : Fin n) (h : x a ≠ x b) :
    x a ∈ endpoints x (segment ℝ (x a) (x b)) := ⟨a, b, h, rfl, Or.inl rfl⟩

lemma ep_right {n : ℕ} (x : Fin n → Point) (a b : Fin n) (h : x a ≠ x b) :
    x b ∈ endpoints x (segment ℝ (x a) (x b)) := ⟨a, b, h, rfl, Or.inr rfl⟩

noncomputable def uu (m : ℕ) (i : Fin m) : ℝ := (((i : ℕ) : ℝ) + 1) / ((m : ℝ) + 1)

lemma uu_pos (m : ℕ) (i : Fin m) : 0 < uu m i := by unfold uu; positivity

lemma uu_lt (m : ℕ) (i : Fin m) : uu m i < 1 := by
  unfold uu
  rw [div_lt_one (by positivity)]
  have : ((i : ℕ) : ℝ) + 1 ≤ m := by exact_mod_cast i.isLt
  linarith

lemma uu_inj (m : ℕ) (i j : Fin m) (h : uu m i = uu m j) : i = j := by
  unfold uu at h
  have hm : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  rw [div_left_inj' hm.ne'] at h
  have : ((i : ℕ) : ℝ) = ((j : ℕ) : ℝ) := by linarith
  exact Fin.ext (by exact_mod_cast this)

noncomputable def cfg (m : ℕ) : Fin (m + 1) → Point :=
  Fin.cons pc (fun i : Fin m => pP (uu m i))

lemma cfg_zero (m : ℕ) : cfg m 0 = pc := by simp [cfg]

lemma cfg_succ (m : ℕ) (i : Fin m) : cfg m i.succ = pP (uu m i) := by simp [cfg]

lemma cfg_cases (m : ℕ) (a : Fin (m + 1)) :
    cfg m a = pc ∨ ∃ i : Fin m, cfg m a = pP (uu m i) := by
  cases a using Fin.cases with
  | zero => exact Or.inl (cfg_zero m)
  | succ i => exact Or.inr ⟨i, cfg_succ m i⟩

lemma pc_ne (u : ℝ) : pc ≠ pP u := by
  intro h
  have := congrArg (fun p : Point => p 1) h
  simp [pc, pP] at this
  nlinarith [sq_nonneg (2*u-1)]

lemma free (m : ℕ) (i : Fin m) :
    ∀ t ∈ availableEdges (cfg m), t ≠ segment ℝ pc (pP (uu m i)) →
      segment ℝ pc (pP (uu m i)) ∩ t ⊆
        endpoints (cfg m) (segment ℝ pc (pP (uu m i))) ∩ endpoints (cfg m) t := by
  intro t ht hne q ⟨hq1, hq2⟩
  unfold availableEdges at ht
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at ht
  obtain ⟨⟨a, b⟩, hab, rfl⟩ := ht
  simp only at hab hne hq2 ⊢
  have hx : cfg m 0 ≠ cfg m i.succ := by rw [cfg_zero, cfg_succ]; exact pc_ne _
  have hE : segment ℝ pc (pP (uu m i)) = segment ℝ (cfg m 0) (cfg m i.succ) := by
    rw [cfg_zero, cfg_succ]
  rw [hE]
  rcases cfg_cases m a with ha | ⟨j, ha⟩ <;> rcases cfg_cases m b with hb | ⟨k, hb⟩
  · exact absurd (ha.trans hb.symm) hab
  · have hki : uu m k ≠ uu m i := by
      intro h; apply hne; rw [ha, hb, h]
    rw [ha, hb] at hq2
    have hq : q = pc :=
      ray_ray (uu_pos m i) (uu_lt m i) (uu_pos m k) (uu_lt m k) hki.symm hq1 hq2
    refine ⟨?_, ?_⟩
    · rw [hq, ← cfg_zero m]; exact ep_left _ _ _ hx
    · rw [hq, ← ha]; exact ep_left _ _ _ hab
  · have hji : uu m j ≠ uu m i := by
      intro h; apply hne; rw [ha, hb, h, segment_symm]
    rw [ha, hb, segment_symm] at hq2
    have hq : q = pc :=
      ray_ray (uu_pos m i) (uu_lt m i) (uu_pos m j) (uu_lt m j) hji.symm hq1 hq2
    refine ⟨?_, ?_⟩
    · rw [hq, ← cfg_zero m]; exact ep_left _ _ _ hx
    · rw [hq, ← hb]; exact ep_right _ _ _ hab
  · have hjk : uu m j ≠ uu m k := by
      intro h; apply hab; rw [ha, hb, h]
    rw [ha, hb] at hq2
    obtain ⟨hq, hq'⟩ := chord_ray (uu_pos m i) (uu_lt m i) hjk hq1 hq2
    refine ⟨?_, ?_⟩
    · rw [hq, ← cfg_succ m i]; exact ep_right _ _ _ hx
    · rcases hq' with hq' | hq'
      · rw [hq', ← ha]; exact ep_left _ _ _ hab
      · rw [hq', ← hb]; exact ep_right _ _ _ hab

lemma diam_ge (u : ℝ) : 1 / 2 ≤ Metric.diam (segment ℝ pc (pP u)) := by
  have hb : Bornology.IsBounded (segment ℝ pc (pP u)) := by
    rw [segment_eq_image]
    exact (isCompact_Icc.image (by fun_prop)).isBounded
  refine le_trans ?_
    (Metric.dist_le_diam_of_mem hb (left_mem_segment ℝ _ _) (right_mem_segment ℝ _ _))
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_two]
  simp [pc, pP]
  rw [Real.le_sqrt (by norm_num) (by positivity)]
  nlinarith [sq_nonneg (2*u-1), sq_nonneg (2⁻¹ - u)]

lemma cfg_bound (m : ℕ) : ∀ i j, cfg m i j ∈ Set.Icc (0 : ℝ) 1 := by
  intro a j
  rcases cfg_cases m a with ha | ⟨i, ha⟩
  · rw [ha]; fin_cases j <;> simp [pc] <;> norm_num
  · rw [ha]
    have h0 := uu_pos m i
    have h1 := uu_lt m i
    fin_cases j <;> simp [pP]
    · constructor <;> linarith
    · constructor <;> nlinarith

theorem not_main : ¬ (∃ C : ℝ, ∀ (n : ℕ) (x : Fin n → Point),
    (∀ i j, x i j ∈ Set.Icc (0 : ℝ) 1) → meanTotalLength x ≤ C) := by
  rintro ⟨C, hC⟩
  obtain ⟨m, hm⟩ := exists_nat_gt (4 * C)
  have h := hC (m + 1) (cfg m) (cfg_bound m)
  classical
  set U := (Finset.univ : Finset (Fin m)).image (fun i => segment ℝ pc (pP (uu m i))) with hUdef
  have hinj : Function.Injective (fun i : Fin m => segment ℝ pc (pP (uu m i))) := by
    intro i j hij
    simp only at hij
    by_contra hne
    have huv : uu m i ≠ uu m j := fun h => hne (uu_inj m i j h)
    have h1 : pP (uu m i) ∈ segment ℝ pc (pP (uu m i)) := right_mem_segment ℝ _ _
    have h2 : pP (uu m i) ∈ segment ℝ pc (pP (uu m j)) := hij ▸ h1
    exact pc_ne _ (ray_ray (uu_pos m i) (uu_lt m i) (uu_pos m j) (uu_lt m j) huv h1 h2).symm
  have hcard : U.card = m := by
    rw [hUdef, Finset.card_image_of_injective _ hinj]; simp
  have hU : ∀ e ∈ U, e ∈ availableEdges (cfg m) ∧
      ∀ t ∈ availableEdges (cfg m), t ≠ e →
        e ∩ t ⊆ endpoints (cfg m) e ∩ endpoints (cfg m) t := by
    intro e he
    rw [hUdef, Finset.mem_image] at he
    obtain ⟨i, _, rfl⟩ := he
    refine ⟨?_, free m i⟩
    have := mem_avail (cfg m) 0 i.succ (by rw [cfg_zero, cfg_succ]; exact pc_ne _)
    rwa [cfg_zero, cfg_succ] at this
  have hmean := mean_ge (cfg m) U hU
  have hsum : (m : ℝ) * (1 / 2) ≤ ∑ e ∈ U, Metric.diam e := by
    have := Finset.card_nsmul_le_sum U Metric.diam (1 / 2) (by
      intro e he
      rw [hUdef, Finset.mem_image] at he
      obtain ⟨i, _, rfl⟩ := he
      exact diam_ge _)
    rw [hcard, nsmul_eq_mul] at this
    exact this
  linarith

end OMA.S_mo_168327.Dis

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_168327.main) := by
  exact OMA.S_mo_168327.Dis.not_main
