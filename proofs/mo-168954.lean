import OMAStatements.S_mo_168954

namespace OMAProof168954

noncomputable def phi (u : ℝ) : ℝ := |Real.sin (Real.pi / u)|

def Xs : Set (ℝ × ℝ) := {q | q.2 ≤ phi q.1}

lemma phi_nonneg (u : ℝ) : 0 ≤ phi u := abs_nonneg _

lemma phi_zero : phi 0 = 0 := by simp [phi]

lemma phi_nat (n : ℕ) : phi (1 / (n : ℝ)) = 0 := by
  unfold phi
  rw [div_div_eq_mul_div, div_one, mul_comm, Real.sin_nat_mul_pi, abs_zero]

lemma phi_half (n : ℕ) : phi (2 / (2 * (n : ℝ) + 1)) = 1 := by
  unfold phi
  have : Real.pi / (2 / (2 * (n : ℝ) + 1)) = (n : ℝ) * Real.pi + Real.pi / 2 := by
    field_simp
  rw [this, Real.sin_add_pi_div_two, Real.cos_nat_mul_pi, abs_pow, abs_neg, abs_one, one_pow]

lemma phi_nbhd (x v : ℝ) (h : v < phi x) : ∃ ρ > 0, ∀ u, |u - x| < ρ → v ≤ phi u := by
  by_cases hv : v ≤ 0
  · exact ⟨1, one_pos, fun u _ => hv.trans (phi_nonneg u)⟩
  · have hx : x ≠ 0 := by
      rintro rfl
      rw [phi_zero] at h
      linarith
    have hc : ContinuousAt phi x := by
      unfold phi
      exact continuous_abs.continuousAt.comp
        (Real.continuous_sin.continuousAt.comp (continuousAt_const.div continuousAt_id hx))
    obtain ⟨δ, hδ, hδ'⟩ := Metric.continuousAt_iff.mp hc (phi x - v) (by linarith)
    refine ⟨δ, hδ, fun u hu => ?_⟩
    have h1 := hδ' (x := u) (by rwa [Real.dist_eq])
    rw [Real.dist_eq] at h1
    have := (abs_lt.mp h1).1
    linarith

lemma box_joined (S : Set (ℝ × ℝ)) (a b : ℝ × ℝ)
    (h : ∀ t : ℝ × ℝ, t.1 ∈ Set.uIcc a.1 b.1 → t.2 ∈ Set.uIcc a.2 b.2 → t ∈ S) :
    JoinedIn S a b := by
  apply JoinedIn.of_segment_subset
  rintro t ⟨α, β, hα, hβ, hαβ, rfl⟩
  apply h
  · rw [← segment_eq_uIcc]; exact ⟨α, β, hα, hβ, hαβ, by simp⟩
  · rw [← segment_eq_uIcc]; exact ⟨α, β, hα, hβ, hαβ, by simp⟩

lemma uIcc_le {a b t : ℝ} (h : t ∈ Set.uIcc a b) : t ≤ max a b := by
  rcases Set.mem_uIcc.mp h with h | h
  · exact le_max_of_le_right h.2
  · exact le_max_of_le_left h.2

lemma uIcc_ge {a b t : ℝ} (h : t ∈ Set.uIcc a b) : min a b ≤ t := by
  rcases Set.mem_uIcc.mp h with h | h
  · exact min_le_of_left_le h.1
  · exact min_le_of_right_le h.1

lemma uIcc_same {a t : ℝ} (h : t ∈ Set.uIcc a a) : t = a := by
  simpa using h

lemma Xs_pc : IsPathConnected Xs := by
  refine ⟨(0, -1), ?_, fun {y} hy => ?_⟩
  · show (-1 : ℝ) ≤ phi 0
    linarith [phi_nonneg 0]
  have hy' : y.2 ≤ phi y.1 := hy
  have h1 : JoinedIn Xs (0, -1) (y.1, -1) := box_joined _ _ _ (fun t _ ht2 => by
    have := uIcc_same ht2
    show t.2 ≤ phi t.1
    rw [this]; linarith [phi_nonneg t.1])
  have h2 : JoinedIn Xs (y.1, -1) y := box_joined _ _ _ (fun t ht1 ht2 => by
    have e := uIcc_same ht1
    have := uIcc_le ht2
    show t.2 ≤ phi t.1
    rw [e]
    have : max (-1) y.2 ≤ phi y.1 := max_le (by linarith [phi_nonneg y.1]) hy'
    simp only at *
    linarith)
  exact h1.trans h2

lemma noCut_pc (z : ℝ × ℝ) : IsPathConnected (Xs \ {z}) := by
  set c := min z.2 0 - 1 with hc
  have hcz : c < z.2 := by have := min_le_left z.2 0; linarith
  have hc0 : c < 0 := by have := min_le_right z.2 0; linarith
  have horiz : ∀ u : ℝ, JoinedIn (Xs \ {z}) (u, c) (z.1, c) := fun u =>
    box_joined _ _ _ (fun t _ ht2 => by
      have e : t.2 = c := uIcc_same ht2
      refine ⟨?_, ?_⟩
      · show t.2 ≤ phi t.1
        rw [e]; linarith [phi_nonneg t.1]
      · intro ht
        rw [Set.mem_singleton_iff] at ht
        rw [ht] at e; linarith)
  have vert : ∀ w : ℝ × ℝ, w.1 ≠ z.1 → w.2 ≤ phi w.1 → JoinedIn (Xs \ {z}) w (w.1, c) :=
    fun w hw1 hw2 => box_joined _ _ _ (fun t ht1 ht2 => by
      have e : t.1 = w.1 := uIcc_same ht1
      have := uIcc_le ht2
      have hm : max w.2 c ≤ phi w.1 := max_le hw2 (by linarith [phi_nonneg w.1])
      refine ⟨?_, ?_⟩
      · show t.2 ≤ phi t.1
        rw [e]; simp only at this; linarith
      · intro ht
        rw [Set.mem_singleton_iff] at ht
        rw [ht] at e; exact hw1 e.symm)
  refine ⟨(z.1, c), ⟨?_, ?_⟩, fun {y} hy => ?_⟩
  · show c ≤ phi z.1
    linarith [phi_nonneg z.1]
  · intro h
    rw [Set.mem_singleton_iff] at h
    have := congrArg Prod.snd h
    simp only at this; linarith
  apply JoinedIn.symm
  obtain ⟨hyX, hyz⟩ := hy
  have hy' : y.2 ≤ phi y.1 := hyX
  rw [Set.mem_singleton_iff] at hyz
  by_cases h1 : y.1 = z.1
  · rcases lt_trichotomy y.2 z.2 with h2 | h2 | h2
    · have := box_joined (Xs \ {z}) y (z.1, c) (fun t ht1 ht2 => by
        have e : t.1 = z.1 := by rw [← h1]; exact uIcc_same (by simpa [h1] using ht1)
        have := uIcc_le ht2
        have hm1 : max y.2 c < z.2 := max_lt h2 hcz
        have hm2 : max y.2 c ≤ phi y.1 := max_le hy' (by linarith [phi_nonneg y.1])
        simp only at this
        refine ⟨?_, ?_⟩
        · show t.2 ≤ phi t.1
          rw [e, ← h1]; linarith
        · intro ht
          rw [Set.mem_singleton_iff] at ht
          rw [ht] at this; linarith)
      exact this
    · exact absurd (Prod.ext h1 h2) hyz
    · set v := (z.2 + y.2) / 2 with hv
      have hvz : z.2 < v := by rw [hv]; linarith
      have hvy : v < y.2 := by rw [hv]; linarith
      obtain ⟨ρ, hρ, hρ'⟩ := phi_nbhd z.1 v (by rw [← h1]; linarith)
      have j1 : JoinedIn (Xs \ {z}) y (y.1, v) := box_joined _ _ _ (fun t ht1 ht2 => by
        have e : t.1 = y.1 := uIcc_same ht1
        have hle := uIcc_le ht2
        have hge := uIcc_ge ht2
        simp only at hle hge
        rw [max_eq_left hvy.le] at hle
        rw [min_eq_right hvy.le] at hge
        refine ⟨?_, ?_⟩
        · show t.2 ≤ phi t.1
          rw [e]; linarith
        · intro ht
          rw [Set.mem_singleton_iff] at ht
          rw [ht] at hge; linarith)
      have j2 : JoinedIn (Xs \ {z}) (y.1, v) (z.1 + ρ / 2, v) := box_joined _ _ _
        (fun t ht1 ht2 => by
          have e : t.2 = v := uIcc_same ht2
          have hle := uIcc_le ht1
          have hge := uIcc_ge ht1
          simp only at hle hge
          rw [h1] at hle hge
          rw [max_eq_right (by linarith)] at hle
          rw [min_eq_left (by linarith)] at hge
          refine ⟨?_, ?_⟩
          · show t.2 ≤ phi t.1
            rw [e]; apply hρ'
            rw [abs_lt]; constructor <;> linarith
          · intro ht
            rw [Set.mem_singleton_iff] at ht
            rw [ht] at e; linarith)
      have j3 := vert (z.1 + ρ / 2, v) (by simp only; linarith)
        (hρ' _ (by simp only; rw [abs_lt]; constructor <;> linarith))
      exact ((j1.trans j2).trans j3).trans (horiz _)
  · exact (vert y h1 hy').trans (horiz _)

lemma locConn_aux (x : ℝ × ℝ) (hx : x ∈ Xs) (ε : ℝ) (hε : 0 < ε) :
    ∃ r > 0, r ≤ ε ∧ IsPathConnected (Xs ∩ (Metric.ball x.1 r ×ˢ Metric.ball x.2 ε)) := by
  have hx' : x.2 ≤ phi x.1 := hx
  set h := x.2 - ε / 2 with hh
  obtain ⟨ρ, hρ, hρ'⟩ := phi_nbhd x.1 h (by linarith)
  refine ⟨min ρ ε, lt_min hρ hε, min_le_right _ _, (x.1, h), ⟨?_, ?_, ?_⟩, fun {y} hy => ?_⟩
  · exact hρ' _ (by simp [hρ])
  · simp [lt_min hρ hε]
  · simp only [Metric.mem_ball, Real.dist_eq]
    rw [hh, abs_lt]; constructor <;> linarith
  obtain ⟨hyX, hy1, hy2⟩ := hy
  have hy' : y.2 ≤ phi y.1 := hyX
  simp only [Metric.mem_ball, Real.dist_eq, lt_min_iff, abs_lt] at hy1 hy2
  have j1 : JoinedIn (Xs ∩ (Metric.ball x.1 (min ρ ε) ×ˢ Metric.ball x.2 ε)) (x.1, h) (y.1, h) :=
    box_joined _ _ _ (fun t ht1 ht2 => by
      have e : t.2 = h := uIcc_same ht2
      have hle := uIcc_le ht1
      have hge := uIcc_ge ht1
      simp only at hle hge
      have a1 : t.1 - x.1 < ρ := by
        rcases le_total x.1 y.1 with hh' | hh'
        · rw [max_eq_right hh'] at hle; linarith
        · rw [max_eq_left hh'] at hle; linarith
      have a2 : -ρ < t.1 - x.1 := by
        rcases le_total x.1 y.1 with hh' | hh'
        · rw [min_eq_left hh'] at hge; linarith
        · rw [min_eq_right hh'] at hge; linarith
      have a3 : t.1 - x.1 < ε := by
        rcases le_total x.1 y.1 with hh' | hh'
        · rw [max_eq_right hh'] at hle; linarith
        · rw [max_eq_left hh'] at hle; linarith
      have a4 : -ε < t.1 - x.1 := by
        rcases le_total x.1 y.1 with hh' | hh'
        · rw [min_eq_left hh'] at hge; linarith
        · rw [min_eq_right hh'] at hge; linarith
      refine ⟨?_, ?_, ?_⟩
      · show t.2 ≤ phi t.1
        rw [e]; apply hρ'; rw [abs_lt]; exact ⟨a2, a1⟩
      · simp only [Metric.mem_ball, Real.dist_eq, lt_min_iff, abs_lt]
        exact ⟨⟨a2, a1⟩, ⟨a4, a3⟩⟩
      · simp only [Metric.mem_ball, Real.dist_eq, abs_lt]
        rw [e, hh]; constructor <;> linarith)
  have hyh : h ≤ phi y.1 := hρ' _ (by rw [abs_lt]; exact ⟨hy1.1.1, hy1.1.2⟩)
  have j2 : JoinedIn (Xs ∩ (Metric.ball x.1 (min ρ ε) ×ˢ Metric.ball x.2 ε)) (y.1, h) y :=
    box_joined _ _ _ (fun t ht1 ht2 => by
      have e : t.1 = y.1 := uIcc_same ht1
      have hle := uIcc_le ht2
      have hge := uIcc_ge ht2
      simp only at hle hge
      have b1 : t.2 ≤ max h y.2 := hle
      have b2 : min h y.2 ≤ t.2 := hge
      have b3 : max h y.2 ≤ phi y.1 := max_le hyh hy'
      have b4 : t.2 - x.2 < ε := by
        have : max h y.2 - x.2 < ε := by
          rcases le_total h y.2 with q | q
          · rw [max_eq_right q]; linarith
          · rw [max_eq_left q, hh]; linarith
        linarith
      have b5 : -ε < t.2 - x.2 := by
        have : -ε < min h y.2 - x.2 := by
          rcases le_total h y.2 with q | q
          · rw [min_eq_left q, hh]; linarith
          · rw [min_eq_right q]; linarith
        linarith
      refine ⟨?_, ?_, ?_⟩
      · show t.2 ≤ phi t.1
        rw [e]; linarith
      · simp only [Metric.mem_ball, Real.dist_eq, lt_min_iff, abs_lt]
        rw [e]; exact ⟨⟨hy1.1.1, hy1.1.2⟩, ⟨hy1.2.1, hy1.2.2⟩⟩
      · simp only [Metric.mem_ball, Real.dist_eq, abs_lt]
        exact ⟨b5, b4⟩)
  exact j1.trans j2


instance Xs_infinite : Infinite Xs := by
  refine Infinite.of_injective (fun t : ℝ => (⟨(t, -1), ?_⟩ : Xs)) ?_
  · show (-1 : ℝ) ≤ phi t
    linarith [phi_nonneg t]
  · intro a b hab
    have := congrArg (fun q : Xs => q.1.1) hab
    simpa using this

instance Xs_conn : ConnectedSpace Xs :=
  isConnected_iff_connectedSpace.mp Xs_pc.isConnected

instance Xs_lc : LocallyConnectedSpace Xs := by
  rw [locallyConnectedSpace_iff_connected_subsets]
  intro x U hU
  rw [mem_nhds_subtype] at hU
  obtain ⟨u, hu, huU⟩ := hU
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hu
  obtain ⟨r, hr, hrε, hpc⟩ := locConn_aux x.1 x.2 ε hε
  set T : Set (ℝ × ℝ) := Metric.ball x.1.1 r ×ˢ Metric.ball x.1.2 ε with hT
  refine ⟨Subtype.val ⁻¹' T, ?_, ?_, ?_⟩
  · apply ((Metric.isOpen_ball.prod Metric.isOpen_ball).preimage continuous_subtype_val).mem_nhds
    simp [hT, hr, hε]
  · have h1 := (hpc.preimage_coe (U := Xs) Set.inter_subset_left).isConnected.isPreconnected
    have h2 : (Subtype.val ⁻¹' (Xs ∩ T) : Set Xs) = Subtype.val ⁻¹' T := by
      ext w; simp [w.2]
    rw [h2] at h1
    exact h1
  · intro w hw
    apply huU
    apply hball
    have : T ⊆ Metric.ball x.1 ε := by
      rw [hT]
      calc Metric.ball x.1.1 r ×ˢ Metric.ball x.1.2 ε ⊆ Metric.ball x.1.1 ε ×ˢ Metric.ball x.1.2 ε :=
            Set.prod_mono (Metric.ball_subset_ball hrε) le_rfl
        _ = Metric.ball x.1 ε := ball_prod_same _ _ _
    exact this hw

lemma noCut (x : Xs) : IsConnected ({x}ᶜ : Set Xs) := by
  have h1 := ((noCut_pc x.1).preimage_coe (U := Xs) Set.sdiff_subset).isConnected
  have h2 : (Subtype.val ⁻¹' (Xs \ {x.1}) : Set Xs) = {x}ᶜ := by
    ext w; simp [w.2, Subtype.ext_iff]
  rw [h2] at h1
  exact h1

end OMAProof168954

open OMAProof168954

theorem OMA.solution : type_of% @OMA.S_mo_168954.main := by
  intro H
  obtain ⟨B, hB, hBc⟩ := H Xs noCut
  have hp : ((0 : ℝ), (0 : ℝ)) ∈ Xs := by
    show (0 : ℝ) ≤ phi 0
    exact phi_nonneg 0
  let p : Xs := ⟨(0, 0), hp⟩
  obtain ⟨U, hUB, hpU, hUW⟩ := hB.exists_subset_of_mem_open (a := p)
    (u := Subtype.val ⁻¹' Metric.ball ((0 : ℝ), (0 : ℝ)) (1 / 2))
    (by simp [p]) (Metric.isOpen_ball.preimage continuous_subtype_val)
  have hUo := hB.isOpen hUB
  obtain ⟨u, hu, huU⟩ := (mem_nhds_subtype _ _ _).mp (hUo.mem_nhds hpU)
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hu
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hδ
  set a : ℝ := 1 / ((k + 2 : ℕ) : ℝ) with ha
  set b : ℝ := 1 / ((k + 1 : ℕ) : ℝ) with hb
  set c : ℝ := 2 / (2 * ((k + 1 : ℕ) : ℝ) + 1) with hc
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have ha0 : 0 < a := by rw [ha]; push_cast; positivity
  have hbδ : b < δ := by rw [hb]; push_cast; exact hk
  have hac : a < c := by
    rw [ha, hc]; push_cast
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]; nlinarith
  have hcb : c < b := by
    rw [hb, hc]; push_cast
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]; nlinarith
  have hphia : phi a = 0 := phi_nat _
  have hphib : phi b = 0 := phi_nat _
  have hphic : phi c = 1 := phi_half _
  have hpre := (hBc U hUB).2
  have hcX : (c, (1 : ℝ)) ∈ Xs := by
    show (1 : ℝ) ≤ phi c
    rw [hphic]
  have hmX : ((0 : ℝ), (-1 : ℝ)) ∈ Xs := by
    show (-1 : ℝ) ≤ phi 0
    linarith [phi_nonneg 0]
  have notW : ∀ q : Xs, (1 : ℝ) ≤ |q.1.2| → q ∉ U := by
    intro q hq hqU
    have := hUW hqU
    simp only [Set.mem_preimage, Metric.mem_ball, Prod.dist_eq, Real.dist_eq, sub_zero] at this
    have h3 := le_max_right |q.1.1| |q.1.2|
    linarith
  obtain ⟨w, hwU, hw1, hw2⟩ := hpre (Subtype.val ⁻¹' (Set.Ioo a b ×ˢ Set.Ioi 0))
    (Subtype.val ⁻¹' (Set.Icc a b ×ˢ Set.Ici 0)ᶜ)
    ((isOpen_Ioo.prod isOpen_Ioi).preimage continuous_subtype_val)
    ((isClosed_Icc.prod isClosed_Ici).isOpen_compl.preimage continuous_subtype_val)
    (by
      intro w hw
      by_contra hcon
      simp only [Set.mem_union, Set.mem_preimage, Set.mem_compl_iff, Set.mem_prod, Set.mem_Ioo,
        Set.mem_Ioi, Set.mem_Icc, Set.mem_Ici, not_or, not_and, not_not, not_lt] at hcon
      obtain ⟨hc1, hc0⟩ := hcon
      have hc2 : (a ≤ w.1.1 ∧ w.1.1 ≤ b) ∧ 0 ≤ w.1.2 := by tauto
      have hwX : w.1.2 ≤ phi w.1.1 := w.2
      have hz : w.1.2 ≤ 0 := by
        rcases eq_or_lt_of_le hc2.1.1 with h | h
        · rw [← h, hphia] at hwX; exact hwX
        rcases eq_or_lt_of_le hc2.1.2 with h' | h'
        · rw [h', hphib] at hwX; exact hwX
        exact hc1 ⟨h, h'⟩
      apply hw
      apply huU
      apply hball
      show dist w.1 ((0 : ℝ), (0 : ℝ)) < δ
      simp only [Prod.dist_eq, Real.dist_eq, sub_zero]
      rw [max_lt_iff, abs_lt, abs_lt]
      refine ⟨⟨by linarith [hc2.1.1], by linarith [hc2.1.2]⟩, ⟨by linarith, by linarith [hc2.2]⟩⟩)
    ⟨⟨(c, 1), hcX⟩, notW _ (by simp), ⟨hac, hcb⟩, by norm_num⟩
    ⟨⟨(0, -1), hmX⟩, notW _ (by simp), by
      simp only [Set.mem_preimage, Set.mem_compl_iff, Set.mem_prod, Set.mem_Icc, not_and]
      intro h; linarith [h.1]⟩
  exact hw2 ⟨⟨hw1.1.1.le, hw1.1.2.le⟩, Set.mem_Ici.mpr (le_of_lt hw1.2)⟩
