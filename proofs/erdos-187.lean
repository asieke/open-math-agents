import OMAStatements.S_erdos_187

open Finset



def E187Bset {Ω I : Type*} [Fintype Ω] [DecidableEq Ω] (A : I → Finset Ω) (T : Finset I) :
    Finset Ω :=
  Finset.univ.filter (fun ω => ∀ j ∈ T, ω ∉ A j)

theorem e187_Bset_empty {Ω I : Type*} [Fintype Ω] [DecidableEq Ω] (A : I → Finset Ω) :
    E187Bset A (∅ : Finset I) = Finset.univ := by
  ext ω; simp [E187Bset]

theorem e187_Bset_mono {Ω I : Type*} [Fintype Ω] [DecidableEq Ω] (A : I → Finset Ω)
    {T T' : Finset I} (h : T ⊆ T') : E187Bset A T' ⊆ E187Bset A T := by
  intro ω hω
  simp only [E187Bset, mem_filter, mem_univ, true_and] at hω ⊢
  exact fun j hj => hω j (h hj)

theorem e187_Bset_insert {Ω I : Type*} [Fintype Ω] [DecidableEq Ω] [DecidableEq I]
    (A : I → Finset Ω) (T : Finset I) (j : I) :
    (E187Bset A (insert j T)).card + (A j ∩ E187Bset A T).card = (E187Bset A T).card := by
  have : E187Bset A (insert j T) = E187Bset A T \ A j := by
    ext ω
    simp only [E187Bset, mem_filter, mem_univ, true_and, mem_insert, forall_eq_or_imp, mem_sdiff]
    tauto
  rw [this, inter_comm]
  exact card_sdiff_add_card_inter _ _

theorem e187_chain {Ω I : Type*} [Fintype Ω] [DecidableEq Ω] [DecidableEq I]
    (A : I → Finset Ω) (J : Finset I) (x : I → ℝ) (hx1 : ∀ i, x i < 1) (m : ℕ)
    (H : ∀ S' ⊆ J, S'.card < m → ∀ i ∈ J, i ∉ S' →
      ((A i ∩ E187Bset A S').card : ℝ) ≤ x i * (E187Bset A S').card)
    (S T1 : Finset I) (hS : S ⊆ J) (hT : T1 ⊆ J) (hdisj : Disjoint S T1)
    (hcard : (S ∪ T1).card ≤ m) :
    ((E187Bset A S).card : ℝ) * ∏ j ∈ T1, (1 - x j) ≤ (E187Bset A (S ∪ T1)).card := by
  induction T1 using Finset.induction_on with
  | empty => simp
  | insert j T1' hj ih =>
    have hjS : j ∉ S := fun h => (Finset.disjoint_left.1 hdisj h) (mem_insert_self _ _)
    have hdisj' : Disjoint S T1' := Finset.disjoint_of_subset_right (subset_insert _ _) hdisj
    have hU : S ∪ insert j T1' = insert j (S ∪ T1') := by
      ext y; simp only [mem_union, mem_insert]; tauto
    have hjU : j ∉ S ∪ T1' := by simp [hjS, hj]
    have hcardU : (S ∪ T1').card < m := by
      have : (insert j (S ∪ T1')).card ≤ m := by rw [← hU]; exact hcard
      rw [card_insert_of_notMem hjU] at this; omega
    have hT' : T1' ⊆ J := (subset_insert _ _).trans hT
    have ih' := ih hT' hdisj' (by
      have : (S ∪ T1').card ≤ m := hcardU.le
      exact this)
    have hjJ : j ∈ J := hT (mem_insert_self _ _)
    have h1 := H (S ∪ T1') (union_subset hS hT') hcardU j hjJ hjU
    have h2 := e187_Bset_insert A (S ∪ T1') j
    have h2' : ((E187Bset A (insert j (S ∪ T1'))).card : ℝ) + ((A j ∩ E187Bset A (S ∪ T1')).card : ℝ)
        = (E187Bset A (S ∪ T1')).card := by exact_mod_cast h2
    rw [hU, prod_insert hj]
    have hxj := hx1 j
    have hpos : 0 ≤ (1 - x j) := by linarith
    calc ((E187Bset A S).card : ℝ) * ((1 - x j) * ∏ k ∈ T1', (1 - x k))
        = (1 - x j) * (((E187Bset A S).card : ℝ) * ∏ k ∈ T1', (1 - x k)) := by ring
      _ ≤ (1 - x j) * (E187Bset A (S ∪ T1')).card := mul_le_mul_of_nonneg_left ih' hpos
      _ ≤ _ := by nlinarith

theorem e187_lll {Ω I : Type*} [Fintype Ω] [DecidableEq Ω] [Nonempty Ω] [DecidableEq I]
    (A : I → Finset Ω) (J : Finset I) (nb : I → Finset I) (x : I → ℝ)
    (hx0 : ∀ i, 0 ≤ x i) (hx1 : ∀ i, x i < 1)
    (hp : ∀ i ∈ J, ((A i).card : ℝ) ≤ x i * (∏ j ∈ nb i, (1 - x j)) * Fintype.card Ω)
    (hind : ∀ i ∈ J, ∀ T ⊆ J, i ∉ T → Disjoint T (nb i) →
      ((A i ∩ E187Bset A T).card : ℝ) * Fintype.card Ω
        = ((A i).card : ℝ) * (E187Bset A T).card) :
    (∏ j ∈ J, (1 - x j)) * Fintype.card Ω ≤ (E187Bset A J).card := by
  have hΩ : (0 : ℝ) < Fintype.card Ω := by exact_mod_cast Fintype.card_pos
  have key : ∀ n : ℕ, ∀ T ⊆ J, T.card = n → ∀ i ∈ J, i ∉ T →
      ((A i ∩ E187Bset A T).card : ℝ) ≤ x i * (E187Bset A T).card := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n IH =>
      intro T hTJ hTn i hiJ hiT
      have H : ∀ S' ⊆ J, S'.card < n → ∀ i ∈ J, i ∉ S' →
          ((A i ∩ E187Bset A S').card : ℝ) ≤ x i * (E187Bset A S').card :=
        fun S' hS' hlt i hi hiS' => IH S'.card hlt S' hS' rfl i hi hiS'
      classical
      set T1 := T.filter (fun j => j ∈ nb i) with hT1
      set T2 := T.filter (fun j => j ∉ nb i) with hT2
      have hunion : T2 ∪ T1 = T := by
        rw [hT2, hT1, union_comm]; exact Finset.filter_union_filter_not_eq _ _
      have hdis : Disjoint T2 T1 := by
        rw [hT2, hT1]; exact (Finset.disjoint_filter_filter_not _ _ _).symm
      have hT2J : T2 ⊆ J := (filter_subset _ _).trans hTJ
      have hT1J : T1 ⊆ J := (filter_subset _ _).trans hTJ
      have hiT2 : i ∉ T2 := fun h => hiT (filter_subset _ _ h)
      have hdn : Disjoint T2 (nb i) := by
        rw [Finset.disjoint_left]
        intro a ha hb
        exact (mem_filter.1 ha).2 hb
      have hI := hind i hiJ T2 hT2J hiT2 hdn
      have hch := e187_chain A J x hx1 n H T2 T1 hT2J hT1J hdis (by rw [hunion]; omega)
      rw [hunion] at hch
      have hsub : E187Bset A T ⊆ E187Bset A T2 :=
        e187_Bset_mono A (by rw [← hunion]; exact subset_union_left)
      have h1 : ((A i ∩ E187Bset A T).card : ℝ) ≤ ((A i ∩ E187Bset A T2).card : ℝ) := by
        exact_mod_cast card_le_card (inter_subset_inter_left hsub)
      have hT1nb : T1 ⊆ nb i := fun a ha => (mem_filter.1 ha).2
      have hprod : ∏ j ∈ nb i, (1 - x j) ≤ ∏ j ∈ T1, (1 - x j) :=
        prod_le_prod_of_subset_of_le_one hT1nb (fun j _ => by linarith [hx1 j])
          (fun j _ _ => by linarith [hx0 j])
      have hA : ((A i).card : ℝ) ≤ x i * (∏ j ∈ T1, (1 - x j)) * Fintype.card Ω := by
        refine (hp i hiJ).trans ?_
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hprod (hx0 i)) hΩ.le
      have hB2 : (0 : ℝ) ≤ (E187Bset A T2).card := Nat.cast_nonneg _
      have hBT2 : (0:ℝ) ≤ ∏ j ∈ T1, (1 - x j) := prod_nonneg (fun j _ => by linarith [hx1 j])
      have h3 : ((A i ∩ E187Bset A T2).card : ℝ) * Fintype.card Ω
          ≤ x i * (E187Bset A T).card * Fintype.card Ω := by
        rw [hI]
        calc ((A i).card : ℝ) * (E187Bset A T2).card
            ≤ x i * (∏ j ∈ T1, (1 - x j)) * Fintype.card Ω * (E187Bset A T2).card :=
              mul_le_mul_of_nonneg_right hA hB2
          _ = (x i * Fintype.card Ω) * (((E187Bset A T2).card : ℝ) * ∏ j ∈ T1, (1 - x j)) := by ring
          _ ≤ (x i * Fintype.card Ω) * (E187Bset A T).card :=
              mul_le_mul_of_nonneg_left hch (mul_nonneg (hx0 i) hΩ.le)
          _ = _ := by ring
      have := le_of_mul_le_mul_right h3 hΩ
      linarith
  have H : ∀ S' ⊆ J, S'.card < J.card + 1 → ∀ i ∈ J, i ∉ S' →
      ((A i ∩ E187Bset A S').card : ℝ) ≤ x i * (E187Bset A S').card :=
    fun S' hS' _ i hi hiS' => key S'.card S' hS' rfl i hi hiS'
  have := e187_chain A J x hx1 (J.card + 1) H ∅ J (empty_subset _) subset_rfl (disjoint_empty_left _)
    (by simp)
  rw [e187_Bset_empty, empty_union] at this
  simpa [mul_comm] using this



theorem e187_indep_count {V : Type*} [Fintype V] [DecidableEq V] (U : Finset V)
    (f g : (V → Bool) → Prop) [DecidablePred f] [DecidablePred g]
    (hf : ∀ ω ω', (∀ v ∈ U, ω v = ω' v) → (f ω ↔ f ω'))
    (hg : ∀ ω ω', (∀ v ∉ U, ω v = ω' v) → (g ω ↔ g ω')) :
    ((univ.filter (fun ω => f ω ∧ g ω)).card : ℝ) * Fintype.card (V → Bool)
      = ((univ.filter f).card : ℝ) * (univ.filter g).card := by
  let sw : (V → Bool) × (V → Bool) → (V → Bool) × (V → Bool) := fun p =>
    (fun v => if v ∈ U then p.1 v else p.2 v, fun v => if v ∈ U then p.2 v else p.1 v)
  have hsw : ∀ p, sw (sw p) = p := by
    intro p
    ext v <;> by_cases hv : v ∈ U <;> simp [sw, hv]
  have hcard : ((univ.filter f) ×ˢ (univ.filter g)).card
      = ((univ.filter (fun ω => f ω ∧ g ω)) ×ˢ (univ : Finset (V → Bool))).card := by
    refine Finset.card_nbij' sw sw ?_ ?_ (fun p _ => hsw p) (fun p _ => hsw p)
    · intro p hp
      simp only [Finset.mem_coe, mem_product, mem_filter, mem_univ, true_and, and_true] at hp ⊢
      obtain ⟨h1, h2⟩ := hp
      have e1 : f (sw p).1 ↔ f p.1 := hf _ _ (fun v hv => by simp [sw, hv])
      have e2 : g (sw p).1 ↔ g p.2 := hg _ _ (fun v hv => by simp [sw, hv])
      exact ⟨e1.2 h1, e2.2 h2⟩
    · intro p hp
      simp only [Finset.mem_coe, mem_product, mem_filter, mem_univ, true_and, and_true] at hp ⊢
      obtain ⟨h1, h2⟩ := hp
      have e1 : f (sw p).1 ↔ f p.1 := hf _ _ (fun v hv => by simp [sw, hv])
      have e2 : g (sw p).2 ↔ g p.1 := hg _ _ (fun v hv => by simp [sw, hv])
      exact ⟨e1.2 h1, e2.2 h2⟩
  have := congrArg (fun n : ℕ => (n : ℝ)) hcard
  simp only [card_product, card_univ, Nat.cast_mul] at this
  linarith

theorem e187_const_count {m : ℕ} (S : Finset (Fin m)) (b : Bool) :
    (univ.filter (fun ω : Fin m → Bool => ∀ v ∈ S, ω v = b)).card * 2 ^ S.card = 2 ^ m := by
  have e : {ω : Fin m → Bool // ∀ v, (v ∈ S → ω v = b)} ≃ ∀ v, {y : Bool // v ∈ S → y = b} :=
    Equiv.subtypePiEquivPi (p := fun v y => v ∈ S → y = b)
  have h1 : (univ.filter (fun ω : Fin m → Bool => ∀ v ∈ S, ω v = b)).card
      = Fintype.card {ω : Fin m → Bool // ∀ v, (v ∈ S → ω v = b)} := by
    rw [Fintype.card_subtype]
  have h2 : Fintype.card (∀ v, {y : Bool // v ∈ S → y = b})
      = ∏ v : Fin m, Fintype.card {y : Bool // v ∈ S → y = b} := Fintype.card_pi
  have h3 : ∀ v : Fin m, Fintype.card {y : Bool // v ∈ S → y = b} = if v ∈ S then 1 else 2 := by
    intro v
    by_cases hv : v ∈ S
    · simp only [hv, true_implies, if_true]
      rw [Fintype.card_subtype]
      cases b <;> decide
    · simp only [hv, false_implies, if_false]
      simp
  rw [h1, Fintype.card_congr e, h2]
  simp only [h3]
  rw [Finset.prod_ite, Finset.prod_const_one, Finset.prod_const, one_mul]
  have : (univ.filter (fun v : Fin m => v ∉ S)).card + S.card = m := by
    have := Finset.card_filter_add_card_filter_not (s := (univ : Finset (Fin m))) (fun v => v ∈ S)
    simp only [card_univ, Fintype.card_fin] at this
    rw [Finset.filter_mem_eq_inter, univ_inter] at this
    omega
  rw [← pow_add, this]



theorem e187_pow_ge (ε : ℝ) (hε : 0 < ε) (d : ℕ) (hd : 1 ≤ d) :
    (d : ℝ) ^ (1 + ε) ≤ 2 ^ (⌈(1 + ε) * Real.logb 2 d⌉₊) := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  calc (d : ℝ) ^ (1 + ε) = ((2 : ℝ) ^ (Real.logb 2 d)) ^ (1 + ε) := by
        rw [Real.rpow_logb (by norm_num) (by norm_num) hd']
    _ = (2 : ℝ) ^ (Real.logb 2 d * (1 + ε)) := (Real.rpow_mul (by norm_num) _ _).symm
    _ ≤ (2 : ℝ) ^ ((⌈(1 + ε) * Real.logb 2 d⌉₊ : ℕ) : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by
          have := Nat.le_ceil ((1 + ε) * Real.logb 2 d)
          linarith)
    _ = 2 ^ (⌈(1 + ε) * Real.logb 2 d⌉₊) := Real.rpow_natCast _ _

theorem e187_L_le (ε : ℝ) (hε : 0 < ε) (e : ℕ) (he : 1 ≤ e) :
    (⌈(1 + ε) * Real.logb 2 e⌉₊ : ℝ) ≤ (1 + ε) * Real.log e / Real.log 2 + 1 := by
  have he' : (1 : ℝ) ≤ e := by exact_mod_cast he
  have h0 : 0 ≤ (1 + ε) * Real.logb 2 e :=
    mul_nonneg (by linarith) (Real.logb_nonneg (by norm_num) he')
  have := (Nat.ceil_lt_add_one h0).le
  rw [Real.logb] at this
  calc _ ≤ _ := this
    _ = _ := by ring

theorem e187_q_summable (ε : ℝ) (hε : 0 < ε) :
    Summable (fun e : ℕ => (⌈(1 + ε) * Real.logb 2 e⌉₊ : ℝ) * (e : ℝ) ^ (-(1 + ε / 2))) := by
  set C : ℝ := 4 * (1 + ε) / (ε * Real.log 2) + 2 with hC
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hsum : Summable (fun e : ℕ => C * (e : ℝ) ^ (-(1 + ε / 4))) :=
    (Real.summable_nat_rpow.2 (by linarith)).mul_left C
  refine Summable.of_nonneg_of_le (fun e => ?_) (fun e => ?_) hsum
  · positivity
  · rcases Nat.eq_zero_or_pos e with rfl | he
    · simp
      exact mul_nonneg (show (0:ℝ) ≤ C by rw [hC]; positivity) (Real.rpow_nonneg le_rfl _)
    · have he' : (1 : ℝ) ≤ e := by exact_mod_cast he
      have hL := e187_L_le ε hε e he
      have hlog : Real.log e ≤ (e : ℝ) ^ (ε / 4) / (ε / 4) :=
        Real.log_le_rpow_div (by positivity) (by positivity)
      have hpow1 : (1 : ℝ) ≤ (e : ℝ) ^ (ε / 4) := Real.one_le_rpow he' (by positivity)
      have hLC : (⌈(1 + ε) * Real.logb 2 e⌉₊ : ℝ) ≤ C * (e : ℝ) ^ (ε / 4) := by
        have h1 : (1 + ε) * Real.log e / Real.log 2
            ≤ (4 * (1 + ε) / (ε * Real.log 2)) * (e : ℝ) ^ (ε / 4) := by
          have : (1 + ε) * Real.log e / Real.log 2
              ≤ (1 + ε) * ((e : ℝ) ^ (ε / 4) / (ε / 4)) / Real.log 2 := by
            apply div_le_div_of_nonneg_right _ hl2.le
            exact mul_le_mul_of_nonneg_left hlog (by linarith)
          calc _ ≤ _ := this
            _ = _ := by field_simp
        calc _ ≤ _ := hL
          _ ≤ (4 * (1 + ε) / (ε * Real.log 2)) * (e : ℝ) ^ (ε / 4) + 1 * (e : ℝ) ^ (ε / 4) := by
              linarith
          _ ≤ C * (e : ℝ) ^ (ε / 4) := by
              rw [hC]
              have : 0 ≤ 4 * (1 + ε) / (ε * Real.log 2) := by positivity
              nlinarith
      have hrpow : (e : ℝ) ^ (ε / 4) * (e : ℝ) ^ (-(1 + ε / 2)) = (e : ℝ) ^ (-(1 + ε / 4)) := by
        rw [← Real.rpow_add (by positivity)]; ring_nf
      calc (⌈(1 + ε) * Real.logb 2 e⌉₊ : ℝ) * (e : ℝ) ^ (-(1 + ε / 2))
          ≤ C * (e : ℝ) ^ (ε / 4) * (e : ℝ) ^ (-(1 + ε / 2)) :=
            mul_le_mul_of_nonneg_right hLC (by positivity)
        _ = C * (e : ℝ) ^ (-(1 + ε / 4)) := by rw [mul_assoc, hrpow]

theorem e187_analytic (ε : ℝ) (hε : 0 < ε) :
    ∃ N : ℕ, 4 ≤ N ∧ ∃ S : ℝ, 0 ≤ S ∧
      (∀ m : ℕ, ∑ e ∈ Finset.Ico N m, (⌈(1 + ε) * Real.logb 2 e⌉₊ : ℝ) * (e : ℝ) ^ (-(1 + ε / 2)) ≤ S) ∧
      ∀ d : ℕ, N ≤ d → 2 ≤ ⌈(1 + ε) * Real.logb 2 d⌉₊ ∧
        2 * (d : ℝ) ^ (-(1 + ε)) ≤
          (d : ℝ) ^ (-(1 + ε / 2)) * Real.exp (-2 * (⌈(1 + ε) * Real.logb 2 d⌉₊ : ℝ) * S) := by
  set q : ℕ → ℝ := fun e => (⌈(1 + ε) * Real.logb 2 e⌉₊ : ℝ) * (e : ℝ) ^ (-(1 + ε / 2)) with hq
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hl2' : Real.log 2 < 1 := by
    have := Real.log_two_lt_d9; linarith
  have hqs : Summable q := e187_q_summable ε hε
  have hq0 : ∀ e, 0 ≤ q e := fun e => by simp only [hq]; positivity
  set δ : ℝ := ε * Real.log 2 / (8 * (1 + ε)) with hδ
  have hδpos : 0 < δ := by positivity
  have htend := tendsto_sum_nat_add q
  obtain ⟨N1, hN1⟩ := (Filter.eventually_atTop.1 (htend.eventually_le_const hδpos))
  refine ⟨max (max 4 ⌈Real.exp (8 / ε)⌉₊) N1, le_trans (le_max_left _ _) (le_max_left _ _), δ, hδpos.le, ?_, ?_⟩
  · intro m
    have hN : N1 ≤ max (max 4 ⌈Real.exp (8 / ε)⌉₊) N1 := le_max_right _ _
    set N := max (max 4 ⌈Real.exp (8 / ε)⌉₊) N1
    have h1 : ∑ e ∈ Finset.Ico N m, q e = ∑ k ∈ Finset.range (m - N), q (N + k) :=
      Finset.sum_Ico_eq_sum_range _ _ _
    have h2 : ∑ k ∈ Finset.range (m - N), q (N + k) ≤ ∑' k, q (k + N) := by
      have hs : Summable (fun k => q (k + N)) := (summable_nat_add_iff N).2 hqs
      calc ∑ k ∈ Finset.range (m - N), q (N + k) = ∑ k ∈ Finset.range (m - N), q (k + N) := by
            apply Finset.sum_congr rfl; intro k _; rw [add_comm]
        _ ≤ _ := hs.sum_le_tsum _ (fun k _ => hq0 _)
    rw [h1]
    exact h2.trans (hN1 N hN)
  · intro d hd
    have h4 : 4 ≤ d := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hd
    have hexp : ⌈Real.exp (8 / ε)⌉₊ ≤ d :=
      le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hd
    have hd4 : (4 : ℝ) ≤ d := by exact_mod_cast h4
    have hdpos : (0 : ℝ) < d := by linarith
    have hdexp : Real.exp (8 / ε) ≤ d := le_trans (Nat.le_ceil _) (by exact_mod_cast hexp)
    have ht : 8 / ε ≤ Real.log d := by
      rw [Real.le_log_iff_exp_le hdpos]; exact hdexp
    set t := Real.log d with htdef
    have ht4 : Real.log 4 ≤ t := Real.log_le_log (by norm_num) hd4
    have hlog4 : 2 * Real.log 2 = Real.log 4 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
    have htpos : 2 * Real.log 2 ≤ t := by linarith
    constructor
    · have h1 : (1 : ℝ) < Real.logb 2 d := by
        rw [Real.logb, lt_div_iff₀ hl2]; linarith
      have h2 : 1 < ⌈(1 + ε) * Real.logb 2 d⌉₊ := Nat.lt_ceil.2 (by push_cast; nlinarith)
      omega
    · have hL := e187_L_le ε hε d (by omega)
      set L : ℝ := (⌈(1 + ε) * Real.logb 2 d⌉₊ : ℝ) with hLdef
      have hL0 : 0 ≤ L := Nat.cast_nonneg _
      rw [← htdef] at hL
      -- key: log 2 + 2 L δ ≤ (ε/2) t
      have hLδ : 2 * L * δ ≤ ε / 4 * t + 2 * δ := by
        have h := mul_le_mul_of_nonneg_left hL (by positivity : 0 ≤ 2 * δ)
        calc 2 * L * δ = 2 * δ * L := by ring
          _ ≤ _ := h
          _ = ε / 4 * t + 2 * δ := by rw [hδ]; field_simp; ring
      have hδ2 : 2 * δ ≤ Real.log 2 / 4 := by
        rw [hδ]
        have : ε / (1 + ε) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
        calc 2 * (ε * Real.log 2 / (8 * (1 + ε))) = Real.log 2 / 4 * (ε / (1 + ε)) := by
              field_simp; ring
          _ ≤ Real.log 2 / 4 * 1 := mul_le_mul_of_nonneg_left this (by positivity)
          _ = _ := by ring
      have hεt : 2 ≤ ε / 4 * t := by
        calc (2 : ℝ) = ε / 4 * (8 / ε) := by field_simp; ring
          _ ≤ ε / 4 * t := mul_le_mul_of_nonneg_left ht (by positivity)
      have hkey : Real.log 2 + 2 * L * δ ≤ ε / 2 * t := by
        nlinarith
      have e1 : (d : ℝ) ^ (-(1 + ε)) = Real.exp (-(1 + ε) * t) := by
        rw [Real.rpow_def_of_pos hdpos]; congr 1; rw [← htdef]; ring
      have e2 : (d : ℝ) ^ (-(1 + ε / 2)) = Real.exp (-(1 + ε / 2) * t) := by
        rw [Real.rpow_def_of_pos hdpos]; congr 1; rw [← htdef]; ring
      rw [e1, e2, ← Real.exp_add]
      calc 2 * Real.exp (-(1 + ε) * t) = Real.exp (Real.log 2 + (-(1 + ε) * t)) := by
            rw [Real.exp_add, Real.exp_log (by norm_num)]
        _ ≤ _ := Real.exp_le_exp.2 (by nlinarith [hkey])



def E187pts (L : ℕ → ℕ) (i : ℕ × ℕ) : Finset ℕ :=
  (Finset.range (L i.2)).image (fun k => i.1 + k * i.2)

def E187vars (m : ℕ) (L : ℕ → ℕ) (i : ℕ × ℕ) : Finset (Fin m) :=
  Finset.univ.filter (fun v => v.val ∈ E187pts L i)

def E187A (m : ℕ) (L : ℕ → ℕ) (i : ℕ × ℕ) : Finset (Fin m → Bool) :=
  Finset.univ.filter (fun ω => ∃ b : Bool, ∀ v ∈ E187vars m L i, ω v = b)

def E187J (m N : ℕ) (L : ℕ → ℕ) : Finset (ℕ × ℕ) :=
  ((Finset.range m) ×ˢ (Finset.Ico N m)).filter (fun i => ∀ k < L i.2, i.1 + k * i.2 < m)

def E187nb (m N : ℕ) (L : ℕ → ℕ) (i : ℕ × ℕ) : Finset (ℕ × ℕ) :=
  (E187J m N L).filter (fun j => ¬ Disjoint (E187vars m L i) (E187vars m L j))

theorem e187_pts_card (L : ℕ → ℕ) (i : ℕ × ℕ) (hd : 0 < i.2) :
    (E187pts L i).card = L i.2 := by
  unfold E187pts
  rw [Finset.card_image_of_injective, Finset.card_range]
  intro k k' h
  simp only at h
  have : k * i.2 = k' * i.2 := by omega
  exact Nat.eq_of_mul_eq_mul_right hd this

theorem e187_mem_pts (L : ℕ → ℕ) (i : ℕ × ℕ) (n : ℕ) :
    n ∈ E187pts L i ↔ ∃ k < L i.2, i.1 + k * i.2 = n := by
  simp [E187pts]

theorem e187_J_mem (m N : ℕ) (L : ℕ → ℕ) (i : ℕ × ℕ) :
    i ∈ E187J m N L ↔ (i.1 < m ∧ N ≤ i.2 ∧ i.2 < m) ∧ ∀ k < L i.2, i.1 + k * i.2 < m := by
  simp only [E187J, Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_Ico]

theorem e187_vars_card (m N : ℕ) (hN : 1 ≤ N) (L : ℕ → ℕ) (i : ℕ × ℕ) (hi : i ∈ E187J m N L) :
    (E187vars m L i).card = L i.2 := by
  obtain ⟨⟨_, hNd, _⟩, hw⟩ := (e187_J_mem m N L i).1 hi
  have hd : 0 < i.2 := by omega
  have : (E187vars m L i).map Fin.valEmbedding = E187pts L i := by
    ext n
    simp only [Finset.mem_map, E187vars, Finset.mem_filter, Finset.mem_univ, true_and,
      Fin.valEmbedding_apply]
    constructor
    · rintro ⟨v, hv, rfl⟩; exact hv
    · intro hn
      obtain ⟨k, hk, rfl⟩ := (e187_mem_pts L i n).1 hn
      exact ⟨⟨_, hw k hk⟩, hn, rfl⟩
  rw [← e187_pts_card L i hd, ← this, Finset.card_map]

theorem e187_A_card (m N : ℕ) (hN : 1 ≤ N) (L : ℕ → ℕ) (i : ℕ × ℕ) (hi : i ∈ E187J m N L) :
    ((E187A m L i).card : ℝ) * 2 ^ (L i.2) ≤ 2 * 2 ^ m := by
  have hsub : E187A m L i ⊆
      univ.filter (fun ω : Fin m → Bool => ∀ v ∈ E187vars m L i, ω v = true) ∪
      univ.filter (fun ω : Fin m → Bool => ∀ v ∈ E187vars m L i, ω v = false) := by
    intro ω hω
    simp only [E187A, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union] at hω ⊢
    obtain ⟨b, hb⟩ := hω
    cases b
    · exact Or.inr hb
    · exact Or.inl hb
  have h1 := e187_const_count (E187vars m L i) true
  have h2 := e187_const_count (E187vars m L i) false
  rw [e187_vars_card m N hN L i hi] at h1 h2
  have h3 := Finset.card_le_card hsub
  have h4 := Finset.card_union_le
    (univ.filter (fun ω : Fin m → Bool => ∀ v ∈ E187vars m L i, ω v = true))
    (univ.filter (fun ω : Fin m → Bool => ∀ v ∈ E187vars m L i, ω v = false))
  have h5 : (E187A m L i).card * 2 ^ (L i.2) ≤ 2 * 2 ^ m := by
    calc (E187A m L i).card * 2 ^ (L i.2) ≤ _ := Nat.mul_le_mul_right _ (h3.trans h4)
      _ = _ := by rw [add_mul, h1, h2] <;> ring
  exact_mod_cast h5



theorem e187_one_sub_ge (y : ℝ) (h0 : 0 ≤ y) (h1 : y ≤ 1 / 2) :
    Real.exp (-2 * y) ≤ 1 - y := by
  have hpos : 0 < 1 - y := by linarith
  have h3 := Real.one_sub_inv_le_log_of_pos hpos
  have h4 : (1 - y)⁻¹ ≤ 1 + 2 * y := by
    rw [inv_eq_one_div, div_le_iff₀ hpos]; nlinarith
  have h2 : -2 * y ≤ Real.log (1 - y) := by linarith
  exact (Real.le_log_iff_exp_le hpos).1 h2

theorem e187_prod_ge {I : Type*} (s : Finset I) (x : I → ℝ) (h0 : ∀ j ∈ s, 0 ≤ x j)
    (h1 : ∀ j ∈ s, x j ≤ 1 / 2) :
    Real.exp (-2 * ∑ j ∈ s, x j) ≤ ∏ j ∈ s, (1 - x j) := by
  rw [Finset.mul_sum, Real.exp_sum]
  exact Finset.prod_le_prod (fun _ _ => (Real.exp_pos _).le)
    (fun j hj => e187_one_sub_ge _ (h0 j hj) (h1 j hj))

theorem e187_nb_card (m N : ℕ) (hN : 1 ≤ N) (L : ℕ → ℕ) (i : ℕ × ℕ) (hi : i ∈ E187J m N L)
    (e : ℕ) :
    ((E187nb m N L i).filter (fun j => j.2 = e)).card ≤ L i.2 * L e := by
  obtain ⟨⟨_, hNd, _⟩, _⟩ := (e187_J_mem m N L i).1 hi
  have hsub : (E187nb m N L i).filter (fun j => j.2 = e) ⊆
      ((E187pts L i) ×ˢ Finset.range (L e)).image (fun pk : ℕ × ℕ => (pk.1 - pk.2 * e, e)) := by
    intro j hj
    simp only [E187nb, Finset.mem_filter] at hj
    obtain ⟨⟨_, hnd⟩, hje⟩ := hj
    obtain ⟨v, hv1, hv2⟩ := Finset.not_disjoint_iff.1 hnd
    simp only [E187vars, Finset.mem_filter, Finset.mem_univ, true_and] at hv1 hv2
    obtain ⟨k, hk, hkv⟩ := (e187_mem_pts L j v.val).1 hv2
    rw [Finset.mem_image]
    refine ⟨(v.val, k), ?_, ?_⟩
    · rw [Finset.mem_product]
      refine ⟨hv1, Finset.mem_range.2 ?_⟩
      rw [hje] at hk; exact hk
    · simp only
      rw [hje] at hkv
      ext
      · simp only; omega
      · simp only [hje]
  refine (Finset.card_le_card hsub).trans (Finset.card_image_le.trans ?_)
  rw [Finset.card_product, Finset.card_range]
  have h1 : (E187pts L i).card = L i.2 := e187_pts_card L i (by omega)
  rw [h1]

theorem e187_hind (m N : ℕ) (L : ℕ → ℕ) (i : ℕ × ℕ) (hi : i ∈ E187J m N L) (T : Finset (ℕ × ℕ))
    (hT : T ⊆ E187J m N L) (hiT : i ∉ T) (hdis : Disjoint T (E187nb m N L i)) :
    ((E187A m L i ∩ E187Bset (E187A m L) T).card : ℝ) * Fintype.card (Fin m → Bool)
      = ((E187A m L i).card : ℝ) * (E187Bset (E187A m L) T).card := by
  classical
  have key := e187_indep_count (E187vars m L i)
    (fun ω : Fin m → Bool => ∃ b : Bool, ∀ v ∈ E187vars m L i, ω v = b)
    (fun ω : Fin m → Bool => ∀ j ∈ T, ω ∉ E187A m L j)
    (fun ω ω' h => by
      constructor
      · rintro ⟨b, hb⟩; exact ⟨b, fun v hv => (h v hv).symm.trans (hb v hv)⟩
      · rintro ⟨b, hb⟩; exact ⟨b, fun v hv => (h v hv).trans (hb v hv)⟩)
    (fun ω ω' h => by
      have hj : ∀ j ∈ T, (ω ∈ E187A m L j ↔ ω' ∈ E187A m L j) := by
        intro j hjT
        have hjn : Disjoint (E187vars m L i) (E187vars m L j) := by
          by_contra hcon
          exact Finset.disjoint_left.1 hdis hjT (by
            simp only [E187nb, Finset.mem_filter]; exact ⟨hT hjT, hcon⟩)
        have hagree : ∀ v ∈ E187vars m L j, ω v = ω' v := by
          intro v hv
          apply h
          intro hvi
          exact Finset.disjoint_left.1 hjn hvi hv
        simp only [E187A, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨b, hb⟩; exact ⟨b, fun v hv => (hagree v hv).symm.trans (hb v hv)⟩
        · rintro ⟨b, hb⟩; exact ⟨b, fun v hv => (hagree v hv).trans (hb v hv)⟩
      constructor
      · intro hg j hjT hmem; exact hg j hjT ((hj j hjT).2 hmem)
      · intro hg j hjT hmem; exact hg j hjT ((hj j hjT).1 hmem))
  have e1 : E187A m L i ∩ E187Bset (E187A m L) T
      = Finset.univ.filter (fun ω : Fin m → Bool =>
          (∃ b : Bool, ∀ v ∈ E187vars m L i, ω v = b) ∧ ∀ j ∈ T, ω ∉ E187A m L j) := by
    ext ω
    simp only [E187A, E187Bset, Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and]
  have e2 : E187A m L i = Finset.univ.filter
      (fun ω : Fin m → Bool => ∃ b : Bool, ∀ v ∈ E187vars m L i, ω v = b) := rfl
  have e3 : E187Bset (E187A m L) T = Finset.univ.filter
      (fun ω : Fin m → Bool => ∀ j ∈ T, ω ∉ E187A m L j) := rfl
  rw [e1, e2, e3]
  convert key



theorem e187_window (ε : ℝ) (hε : 0 < ε) (L : ℕ → ℕ)
    (hLpow : ∀ d : ℕ, 1 ≤ d → (d : ℝ) ^ (1 + ε) ≤ 2 ^ (L d))
    (N : ℕ) (hN : 4 ≤ N) (S : ℝ)
    (hSsum : ∀ m : ℕ, ∑ e ∈ Finset.Ico N m, (L e : ℝ) * (e : ℝ) ^ (-(1 + ε / 2)) ≤ S)
    (hd : ∀ d : ℕ, N ≤ d → 2 ≤ L d ∧
      2 * (d : ℝ) ^ (-(1 + ε)) ≤ (d : ℝ) ^ (-(1 + ε / 2)) * Real.exp (-2 * (L d : ℝ) * S))
    (m : ℕ) :
    ∃ ω : ℕ → Bool, ∀ a d : ℕ, N ≤ d → (∀ i < L d, a + i * d < m) →
      ¬ ∃ b : Bool, ∀ i < L d, ω (a + i * d) = b := by
  classical
  set x : ℕ × ℕ → ℝ := fun j => if 2 ≤ j.2 then (j.2 : ℝ) ^ (-(1 + ε / 2)) else 0 with hx
  have hxj : ∀ j : ℕ × ℕ, 2 ≤ j.2 → x j = (j.2 : ℝ) ^ (-(1 + ε / 2)) := fun j hj => by
    simp [hx, hj]
  have hxhalf : ∀ j, x j ≤ 1 / 2 := by
    intro j
    by_cases hj : 2 ≤ j.2
    · rw [hxj j hj]
      have h2 : (2 : ℝ) ≤ j.2 := by exact_mod_cast hj
      calc (j.2 : ℝ) ^ (-(1 + ε / 2)) ≤ (j.2 : ℝ) ^ (-1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
        _ = (j.2 : ℝ)⁻¹ := Real.rpow_neg_one _
        _ ≤ 1 / 2 := by rw [inv_eq_one_div]; exact one_div_le_one_div_of_le (by norm_num) h2
    · simp [hx, hj]
  have hx0 : ∀ j, 0 ≤ x j := by
    intro j
    by_cases hj : 2 ≤ j.2
    · rw [hxj j hj]; positivity
    · simp [hx, hj]
  have hx1 : ∀ j, x j < 1 := fun j => by linarith [hxhalf j]
  have hΩ : Nonempty (Fin m → Bool) := ⟨fun _ => true⟩
  have hcardΩ : (Fintype.card (Fin m → Bool) : ℝ) = 2 ^ m := by simp [Fintype.card_fun]
  -- sum bound
  have hsum : ∀ i ∈ E187J m N L, ∑ j ∈ E187nb m N L i, x j ≤ (L i.2 : ℝ) * S := by
    intro i hi
    have hmaps : ∀ j ∈ E187nb m N L i, j.2 ∈ Finset.Ico N m := by
      intro j hj
      have := (Finset.mem_filter.1 hj).1
      obtain ⟨⟨_, h1, h2⟩, _⟩ := (e187_J_mem m N L j).1 this
      exact Finset.mem_Ico.2 ⟨h1, h2⟩
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    have hfib : ∀ e ∈ Finset.Ico N m,
        ∑ j ∈ (E187nb m N L i).filter (fun j => j.2 = e), x j
          ≤ (L i.2 : ℝ) * ((L e : ℝ) * (e : ℝ) ^ (-(1 + ε / 2))) := by
      intro e he
      have he2 : 2 ≤ e := by have := (Finset.mem_Ico.1 he).1; omega
      have : ∀ j ∈ (E187nb m N L i).filter (fun j => j.2 = e), x j = (e : ℝ) ^ (-(1 + ε / 2)) := by
        intro j hj
        have hje := (Finset.mem_filter.1 hj).2
        rw [hxj j (by omega), hje]
      rw [Finset.sum_congr rfl this, Finset.sum_const, nsmul_eq_mul]
      have hc := e187_nb_card m N (by omega) L i hi e
      have hc' : (((E187nb m N L i).filter (fun j => j.2 = e)).card : ℝ) ≤ (L i.2 : ℝ) * (L e : ℝ) := by
        exact_mod_cast hc
      calc _ ≤ (L i.2 : ℝ) * (L e : ℝ) * (e : ℝ) ^ (-(1 + ε / 2)) :=
            mul_le_mul_of_nonneg_right hc' (by positivity)
        _ = _ := by ring
    calc _ ≤ ∑ e ∈ Finset.Ico N m, (L i.2 : ℝ) * ((L e : ℝ) * (e : ℝ) ^ (-(1 + ε / 2))) :=
          Finset.sum_le_sum hfib
      _ = (L i.2 : ℝ) * ∑ e ∈ Finset.Ico N m, (L e : ℝ) * (e : ℝ) ^ (-(1 + ε / 2)) := by
          rw [Finset.mul_sum]
      _ ≤ _ := mul_le_mul_of_nonneg_left (hSsum m) (Nat.cast_nonneg _)
  have hp : ∀ i ∈ E187J m N L, ((E187A m L i).card : ℝ) ≤
      x i * (∏ j ∈ E187nb m N L i, (1 - x j)) * Fintype.card (Fin m → Bool) := by
    intro i hi
    obtain ⟨⟨_, hNd, _⟩, _⟩ := (e187_J_mem m N L i).1 hi
    obtain ⟨hL2, hineq⟩ := hd i.2 hNd
    have hdpos : (0 : ℝ) < i.2 := by
      have : (0 : ℝ) < i.2 := by exact_mod_cast (show 0 < i.2 by omega)
      exact this
    have hA := e187_A_card m N (by omega) L i hi
    have hpw := hLpow i.2 (by omega)
    have hcard : ((E187A m L i).card : ℝ) ≤ 2 * 2 ^ m * (i.2 : ℝ) ^ (-(1 + ε)) := by
      have h1 : ((E187A m L i).card : ℝ) * (i.2 : ℝ) ^ (1 + ε) ≤ 2 * 2 ^ m :=
        le_trans (mul_le_mul_of_nonneg_left hpw (Nat.cast_nonneg _)) hA
      have h2 : (i.2 : ℝ) ^ (-(1 + ε)) = ((i.2 : ℝ) ^ (1 + ε))⁻¹ := Real.rpow_neg hdpos.le _
      have h3 : 0 < (i.2 : ℝ) ^ (1 + ε) := Real.rpow_pos_of_pos hdpos _
      rw [h2, ← div_eq_mul_inv, le_div_iff₀ h3]
      exact h1
    have hP : Real.exp (-2 * ((L i.2 : ℝ) * S)) ≤ ∏ j ∈ E187nb m N L i, (1 - x j) := by
      refine le_trans ?_ (e187_prod_ge _ x (fun j _ => hx0 j) (fun j _ => hxhalf j))
      apply Real.exp_le_exp.2
      have := hsum i hi
      linarith
    have hxi : x i = (i.2 : ℝ) ^ (-(1 + ε / 2)) := hxj i (by omega)
    rw [hcardΩ, hxi]
    have h2m : (0 : ℝ) ≤ 2 ^ m := by positivity
    calc ((E187A m L i).card : ℝ) ≤ 2 * 2 ^ m * (i.2 : ℝ) ^ (-(1 + ε)) := hcard
      _ = (2 * (i.2 : ℝ) ^ (-(1 + ε))) * 2 ^ m := by ring
      _ ≤ ((i.2 : ℝ) ^ (-(1 + ε / 2)) * Real.exp (-2 * (L i.2 : ℝ) * S)) * 2 ^ m :=
          mul_le_mul_of_nonneg_right hineq h2m
      _ ≤ ((i.2 : ℝ) ^ (-(1 + ε / 2)) * ∏ j ∈ E187nb m N L i, (1 - x j)) * 2 ^ m := by
          apply mul_le_mul_of_nonneg_right _ h2m
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          calc Real.exp (-2 * (L i.2 : ℝ) * S) = Real.exp (-2 * ((L i.2 : ℝ) * S)) := by ring_nf
            _ ≤ _ := hP
      _ = _ := by ring
  have hLLL := e187_lll (E187A m L) (E187J m N L) (E187nb m N L) x hx0 hx1 hp
    (fun i hi T hT hiT hdis => e187_hind m N L i hi T hT hiT hdis)
  have hposprod : 0 < ∏ j ∈ E187J m N L, (1 - x j) :=
    Finset.prod_pos (fun j _ => by linarith [hx1 j])
  have hcardpos : (0 : ℝ) < Fintype.card (Fin m → Bool) := by exact_mod_cast Fintype.card_pos
  have hBpos : 0 < (E187Bset (E187A m L) (E187J m N L)).card := by
    have := mul_pos hposprod hcardpos
    have h2 : (0 : ℝ) < (E187Bset (E187A m L) (E187J m N L)).card := lt_of_lt_of_le this hLLL
    exact_mod_cast h2
  obtain ⟨ω, hω⟩ := Finset.card_pos.1 hBpos
  simp only [E187Bset, Finset.mem_filter, Finset.mem_univ, true_and] at hω
  refine ⟨fun n => if h : n < m then ω ⟨n, h⟩ else false, ?_⟩
  intro a d hNd hwin ⟨b, hb⟩
  have hL2 := (hd d hNd).1
  have ha : a < m := by simpa using hwin 0 (by omega)
  have hdm : d < m := by have := hwin 1 (by omega); omega
  have hmem : (a, d) ∈ E187J m N L := by
    rw [e187_J_mem]; exact ⟨⟨ha, hNd, hdm⟩, hwin⟩
  apply hω (a, d) hmem
  simp only [E187A, Finset.mem_filter, Finset.mem_univ, true_and]
  refine ⟨b, fun v hv => ?_⟩
  simp only [E187vars, Finset.mem_filter, Finset.mem_univ, true_and] at hv
  obtain ⟨k, hk, hkv⟩ := (e187_mem_pts L (a, d) v.val).1 hv
  have := hb k hk
  simp only at hkv
  rw [hkv] at this
  have h2 : (if h : (v : ℕ) < m then ω ⟨v, h⟩ else false) = b := this
  rw [dif_pos v.2] at h2
  exact h2



theorem e187_closed_notmono (L : ℕ) (hL : 1 ≤ L) (p : ℕ → ℤ) :
    IsClosed {c : ℤ → Bool | ¬ ∃ b : Bool, ∀ i < L, c (p i) = b} := by
  have : {c : ℤ → Bool | ¬ ∃ b : Bool, ∀ i < L, c (p i) = b}
      = ⋃ i ∈ Finset.range L, {c : ℤ → Bool | c (p i) ≠ c (p 0)} := by
    ext c
    simp only [Set.mem_setOf_eq, Set.mem_iUnion, Finset.mem_range, exists_prop]
    constructor
    · intro h
      by_contra h2
      push_neg at h2
      exact h ⟨c (p 0), fun i hi => h2 i hi⟩
    · rintro ⟨i, hi, hne⟩ ⟨b, hb⟩
      exact hne ((hb i hi).trans (hb 0 (by omega)).symm)
  rw [this]
  refine isClosed_biUnion_finset (fun i _ => ?_)
  have hcont : Continuous (fun c : ℤ → Bool => (c (p i), c (p 0))) :=
    (continuous_apply (p i)).prodMk (continuous_apply (p 0))
  exact (isClosed_discrete {q : Bool × Bool | q.1 ≠ q.2}).preimage hcont

theorem e187_beck (ε : ℝ) (hε : 0 < ε) :
    ∃ N : ℕ, 4 ≤ N ∧ ∃ c : ℤ → Bool, ∀ (a : ℤ) (d : ℕ), N ≤ d →
      ¬ ∃ b : Bool, ∀ i < ⌈(1 + ε) * Real.logb 2 d⌉₊, c (a + (i : ℤ) * (d : ℤ)) = b := by
  obtain ⟨N, hN4, S, hS0, hSsum, hd⟩ := e187_analytic ε hε
  set L : ℕ → ℕ := fun d => ⌈(1 + ε) * Real.logb 2 d⌉₊ with hL
  have win := fun m => e187_window ε hε L (fun d hd1 => e187_pow_ge ε hε d hd1) N hN4 S hSsum hd m
  let G : ℕ → Set (ℤ → Bool) := fun n => {c | ∀ (a : ℤ) (d : ℕ), N ≤ d →
    (∀ i < L d, -(n : ℤ) ≤ a + (i : ℤ) * (d : ℤ) ∧ a + (i : ℤ) * (d : ℤ) < n) →
      ¬ ∃ b : Bool, ∀ i < L d, c (a + (i : ℤ) * (d : ℤ)) = b}
  have hanti : ∀ n, G (n + 1) ⊆ G n := by
    intro n c hc a d hNd hw
    apply hc a d hNd
    intro i hi
    have := hw i hi
    push_cast
    omega
  have hclosed : ∀ n, IsClosed (G n) := by
    intro n
    have : G n = ⋂ a : ℤ, ⋂ d : ℕ, {c : ℤ → Bool | N ≤ d →
      (∀ i < L d, -(n : ℤ) ≤ a + (i : ℤ) * (d : ℤ) ∧ a + (i : ℤ) * (d : ℤ) < n) →
        ¬ ∃ b : Bool, ∀ i < L d, c (a + (i : ℤ) * (d : ℤ)) = b} := by
      ext c; simp only [G, Set.mem_setOf_eq, Set.mem_iInter]
    rw [this]
    refine isClosed_iInter (fun a => isClosed_iInter (fun d => ?_))
    by_cases hNd : N ≤ d
    · by_cases hw : ∀ i < L d, -(n : ℤ) ≤ a + (i : ℤ) * (d : ℤ) ∧ a + (i : ℤ) * (d : ℤ) < n
      · have hL2 : 2 ≤ L d := (hd d hNd).1
        have hL1 : 1 ≤ L d := by omega
        have := e187_closed_notmono (L d) hL1 (fun i => a + (i : ℤ) * (d : ℤ))
        have heq : {c : ℤ → Bool | N ≤ d →
            (∀ i < L d, -(n : ℤ) ≤ a + (i : ℤ) * (d : ℤ) ∧ a + (i : ℤ) * (d : ℤ) < n) →
            ¬ ∃ b : Bool, ∀ i < L d, c (a + (i : ℤ) * (d : ℤ)) = b}
            = {c : ℤ → Bool | ¬ ∃ b : Bool, ∀ i < L d, c (a + (i : ℤ) * (d : ℤ)) = b} := by
          ext c
          simp only [Set.mem_setOf_eq]
          exact ⟨fun h => h hNd hw, fun h _ _ => h⟩
        rw [heq]; exact this
      · have heq : {c : ℤ → Bool | N ≤ d →
            (∀ i < L d, -(n : ℤ) ≤ a + (i : ℤ) * (d : ℤ) ∧ a + (i : ℤ) * (d : ℤ) < n) →
            ¬ ∃ b : Bool, ∀ i < L d, c (a + (i : ℤ) * (d : ℤ)) = b} = Set.univ := by
          ext c
          simp only [Set.mem_setOf_eq, Set.mem_univ, iff_true]
          intro _ h; exact absurd h hw
        rw [heq]; exact isClosed_univ
    · have heq : {c : ℤ → Bool | N ≤ d →
            (∀ i < L d, -(n : ℤ) ≤ a + (i : ℤ) * (d : ℤ) ∧ a + (i : ℤ) * (d : ℤ) < n) →
            ¬ ∃ b : Bool, ∀ i < L d, c (a + (i : ℤ) * (d : ℤ)) = b} = Set.univ := by
        ext c
        simp only [Set.mem_setOf_eq, Set.mem_univ, iff_true]
        intro h; exact absurd h hNd
      rw [heq]; exact isClosed_univ
  have hne : ∀ n, (G n).Nonempty := by
    intro n
    obtain ⟨ω, hω⟩ := win (2 * n)
    refine ⟨fun x : ℤ => ω (x + n).toNat, ?_⟩
    intro a d hNd hw ⟨b, hb⟩
    have hL2 : 2 ≤ L d := (hd d hNd).1
    have ha : -(n : ℤ) ≤ a := by
      have := (hw 0 (by omega)).1
      simpa using this
    have key : ∀ p : ℕ, (-(n : ℤ) ≤ a + p ∧ a + p < n) →
        (a + n).toNat + p < 2 * n ∧ (((a + n).toNat + p : ℕ) : ℤ) = a + p + n := by
      intro p hp; omega
    apply hω (a + n).toNat d hNd
    · intro i hi
      have := hw i hi
      have h2 := key (i * d) (by push_cast; exact this)
      exact h2.1
    · refine ⟨b, fun i hi => ?_⟩
      have h1 := hb i hi
      have h2 := key (i * d) (by push_cast; exact hw i hi)
      have h3 : (a + (i : ℤ) * (d : ℤ) + n).toNat = (a + n).toNat + i * d := by
        push_cast at h2
        omega
      simp only at h1
      rw [h3] at h1
      exact h1
  have hcompact := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed G hanti hne
    (hclosed 0).isCompact hclosed
  obtain ⟨c, hc⟩ := hcompact
  refine ⟨N, hN4, c, ?_⟩
  intro a d hNd
  have hcn := Set.mem_iInter.1 hc (a.natAbs + L d * d + 1)
  apply hcn a d hNd
  intro i hi
  have hid : i * d ≤ L d * d := Nat.mul_le_mul_right _ hi.le
  have : ((i * d : ℕ) : ℤ) ≤ ((L d * d : ℕ) : ℤ) := by exact_mod_cast hid
  have h1 : (a.natAbs : ℤ) = |a| := Int.natCast_natAbs a
  have h2 := neg_abs_le a
  have h3 := le_abs_self a
  push_cast at this ⊢
  constructor <;> nlinarith [abs_nonneg a, this]



theorem e187_vdw_bound (k : ℕ) :
    ∃ W : ℕ, 1 ≤ W ∧ ∀ c : ℤ → Bool, ∃ d : ℕ, 1 ≤ d ∧ d ≤ W ∧ ∃ (a : ℤ) (b : Bool),
      ∀ i < k + 1, c (a + (i : ℤ) * (d : ℤ)) = b := by
  by_contra hcon
  push_neg at hcon
  let T : ℕ → Set (ℤ → Bool) := fun W => {c | ∀ d : ℕ, 1 ≤ d → d ≤ W → ∀ a : ℤ,
    ¬ ∃ b : Bool, ∀ i < k + 1, c (a + (i : ℤ) * (d : ℤ)) = b}
  have hanti : ∀ W, T (W + 1) ⊆ T W := by
    intro W c hc d h1 h2
    exact hc d h1 (by omega)
  have hclosed : ∀ W, IsClosed (T W) := by
    intro W
    have : T W = ⋂ d : ℕ, ⋂ (_ : 1 ≤ d ∧ d ≤ W), ⋂ a : ℤ,
        {c : ℤ → Bool | ¬ ∃ b : Bool, ∀ i < k + 1, c (a + (i : ℤ) * (d : ℤ)) = b} := by
      ext c
      simp only [T, Set.mem_setOf_eq, Set.mem_iInter]
      constructor
      · intro h d hd a; exact h d hd.1 hd.2 a
      · intro h d h1 h2 a; exact h d ⟨h1, h2⟩ a
    rw [this]
    refine isClosed_iInter (fun d => isClosed_iInter (fun _ => isClosed_iInter (fun a => ?_)))
    exact e187_closed_notmono (k + 1) (by omega) (fun i => a + (i : ℤ) * (d : ℤ))
  have hne : ∀ W, (T W).Nonempty := by
    intro W
    have := hcon (max W 1) (le_max_right _ _)
    obtain ⟨c, hc⟩ := this
    refine ⟨c, fun d h1 h2 a => ?_⟩
    rintro ⟨b, hb⟩
    obtain ⟨i, hi, hne⟩ := hc d h1 (h2.trans (le_max_left _ _)) a b
    exact hne (hb i hi)
  obtain ⟨c, hc⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed T hanti hne
    (hclosed 0).isCompact hclosed
  obtain ⟨d, hd, b, c', hbc⟩ := Combinatorics.exists_mono_homothetic_copy
    ((Finset.range (k + 1)).image (fun i : ℕ => (i : ℤ))) c
  have hcd := Set.mem_iInter.1 hc d
  apply hcd d hd le_rfl b
  refine ⟨c', fun i hi => ?_⟩
  have := hbc (i : ℤ) (Finset.mem_image.2 ⟨i, Finset.mem_range.2 hi, rfl⟩)
  rw [← this]
  congr 1
  simp only [nsmul_eq_mul]
  ring


open Filter


theorem e187_part1 : ∀ f : ℕ → ℕ, OMA.S_erdos_187.Works f → ∀ ε : ℝ, 0 < ε →
    ∃ᶠ d : ℕ in atTop, (f d : ℝ) ≤ (1 + ε) * Real.logb 2 d := by
  intro f hf ε hε
  by_contra hcon
  rw [Filter.not_frequently, Filter.eventually_atTop] at hcon
  obtain ⟨N0, hN0⟩ := hcon
  obtain ⟨N, hN4, c, hc⟩ := e187_beck ε hε
  have hfin : {d : ℕ | 0 < d ∧ OMA.S_erdos_187.HasMonoAP c d (f d)}.Finite := by
    refine (Set.finite_Iio (max N N0)).subset ?_
    intro d ⟨hd0, a, b, hab⟩
    by_contra hlt
    have hge : max N N0 ≤ d := not_lt.1 hlt
    have h1 : (f d : ℝ) > (1 + ε) * Real.logb 2 d := not_le.1 (hN0 d (le_trans (le_max_right _ _) hge))
    have h2 : ⌈(1 + ε) * Real.logb 2 d⌉₊ ≤ f d := Nat.ceil_le.2 h1.le
    exact hc a d (le_trans (le_max_left _ _) hge) ⟨b, fun i hi => hab i (lt_of_lt_of_le hi h2)⟩
  exact (hf c) hfin

theorem e187_part2 : ∃ f : ℕ → ℕ, OMA.S_erdos_187.Works f ∧ Tendsto f atTop atTop := by
  choose W hW1 hW using fun k => e187_vdw_bound k
  obtain ⟨m, hm0, hms⟩ : ∃ m : ℕ → ℕ, m 0 = 1 ∧ ∀ k, m (k + 1) = m k * W k + 1 :=
    ⟨fun k => Nat.rec (motive := fun _ => ℕ) 1 (fun k mk => mk * W k + 1) k, rfl, fun k => rfl⟩
  have hmge : ∀ k, k + 1 ≤ m k := by
    intro k
    induction k with
    | zero => simp [hm0]
    | succ k ih =>
      rw [hms]
      have := hW1 k
      nlinarith
  have hmpos : ∀ k, 1 ≤ m k := fun k => le_trans (by omega) (hmge k)
  have hmmono : StrictMono m := by
    apply strictMono_nat_of_lt_succ
    intro k
    rw [hms]
    have := hW1 k
    have := hmpos k
    nlinarith
  obtain ⟨f, hf⟩ : ∃ f : ℕ → ℕ, ∀ d, f d = Nat.findGreatest (fun k : ℕ => m k ≤ d) d + 1 :=
    ⟨fun d => Nat.findGreatest (fun k : ℕ => m k ≤ d) d + 1, fun d => rfl⟩
  have hfeq : ∀ k d : ℕ, m k ≤ d → d ≤ m k * W k → f d = k + 1 := by
    intro k d h1 h2
    have hkd : k ≤ d := by have := hmge k; omega
    have : Nat.findGreatest (fun k : ℕ => m k ≤ d) d = k := by
      refine Nat.findGreatest_eq_iff.2 ⟨hkd, fun _ => h1, ?_⟩
      intro j hj _ hmj
      have : m (k + 1) ≤ m j := hmmono.monotone hj
      rw [hms] at this
      omega
    rw [hf, this]
  refine ⟨f, ?_, ?_⟩
  · intro c
    apply Set.infinite_of_forall_exists_gt
    intro a0
    have hk := hmge a0
    obtain ⟨d0, h1, h2, a1, b, hab⟩ := hW a0 (fun x : ℤ => c ((Nat.cast (m a0) : ℤ) * x))
    have hd1 : m a0 ≤ m a0 * d0 := Nat.le_mul_of_pos_right _ h1
    have hd2 : m a0 * d0 ≤ m a0 * W a0 := Nat.mul_le_mul_left _ h2
    have hpos := hmpos a0
    refine ⟨m a0 * d0, ⟨Nat.mul_pos hpos h1, (Nat.cast (m a0) : ℤ) * a1, b, ?_⟩, by omega⟩
    intro i hi
    rw [hfeq a0 _ hd1 hd2] at hi
    have := hab i hi
    rw [← this]
    congr 1
    push_cast
    ring
  · rw [Filter.tendsto_atTop_atTop]
    intro K
    refine ⟨m K, fun d hd => ?_⟩
    have hKd : K ≤ d := le_trans (by have := hmge K; omega) hd
    have : K ≤ Nat.findGreatest (fun k => m k ≤ d) d := Nat.le_findGreatest (P := fun k => m k ≤ d) hKd hd
    rw [hf]
    omega

theorem OMA.solution : type_of% @OMA.S_erdos_187.main := by
  exact ⟨e187_part1, e187_part2⟩
