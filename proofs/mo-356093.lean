import OMAStatements.S_mo_356093

namespace OMA.Aux356093

open OMA.S_mo_356093 Finset Filter Classical

variable {n m : ℕ}

-- Some vertex of `A` is joined to `b` using only edges of `S`.
def Reach (ends : Fin m → Fin n × Fin n) (b : Fin n)
    (A : Finset (Fin n)) (S : Finset (Fin m)) : Prop :=
  ∃ u ∈ A, ConnectedBy ends S u b

theorem conn_mono (ends : Fin m → Fin n × Fin n) {S T : Finset (Fin m)} (h : S ⊆ T)
    {x y : Fin n} (hc : ConnectedBy ends S x y) : ConnectedBy ends T x y := by
  have hle : (fun p q => ∃ e ∈ S, ends e = (p, q) ∨ ends e = (q, p)) ≤
      (fun p q => ∃ e ∈ T, ends e = (p, q) ∨ ends e = (q, p)) := by
    rintro p q ⟨e, he, hpq⟩
    exact ⟨e, h he, hpq⟩
  exact Relation.ReflTransGen.mono hle x y hc

theorem reach_mono_S (ends : Fin m → Fin n × Fin n) (b : Fin n) {A : Finset (Fin n)}
    {S T : Finset (Fin m)} (h : S ⊆ T) (hr : Reach ends b A S) : Reach ends b A T := by
  obtain ⟨u, hu, hc⟩ := hr
  exact ⟨u, hu, conn_mono ends h hc⟩

theorem reach_mono_A (ends : Fin m → Fin n × Fin n) (b : Fin n) {A B : Finset (Fin n)}
    {S : Finset (Fin m)} (h : A ⊆ B) (hr : Reach ends b A S) : Reach ends b B S := by
  obtain ⟨u, hu, hc⟩ := hr
  exact ⟨u, h hu, hc⟩

-- Path surgery: a path using the extra edge `e = uv` yields a path from `x`, `u` or `v` avoiding it.
theorem conn_insert (ends : Fin m → Fin n × Fin n) (b : Fin n) {S : Finset (Fin m)}
    {e : Fin m} {u v : Fin n} (he : ends e = (u, v) ∨ ends e = (v, u)) {x : Fin n}
    (hc : ConnectedBy ends (insert e S) x b) :
    ConnectedBy ends S x b ∨ ConnectedBy ends S u b ∨ ConnectedBy ends S v b := by
  unfold ConnectedBy at hc
  induction hc using Relation.ReflTransGen.head_induction_on with
  | refl => exact Or.inl Relation.ReflTransGen.refl
  | @head p q h' _ ih =>
    obtain ⟨e', he', hpq⟩ := h'
    rcases Finset.mem_insert.1 he' with rfl | heS
    · rcases ih with h1 | h2 | h3
      · have hq : q = u ∨ q = v := by
          rcases he with h | h <;> rcases hpq with h' | h' <;> rw [h] at h' <;>
            simp only [Prod.mk.injEq] at h' <;> obtain ⟨h1', h2'⟩ := h' <;> simp [← h1', ← h2']
        rcases hq with rfl | rfl
        · exact Or.inr (Or.inl h1)
        · exact Or.inr (Or.inr h1)
      · exact Or.inr (Or.inl h2)
      · exact Or.inr (Or.inr h3)
    · rcases ih with h1 | h2 | h3
      · exact Or.inl (Relation.ReflTransGen.head ⟨e', heS, hpq⟩ h1)
      · exact Or.inr (Or.inl h2)
      · exact Or.inr (Or.inr h3)

-- Opening a boundary edge `e = uv` with `u ∈ A` amounts to adding `v` to `A`.
theorem reach_insert (ends : Fin m → Fin n × Fin n) (b : Fin n) {A : Finset (Fin n)}
    (S : Finset (Fin m)) {e : Fin m} {u v : Fin n} (hu : u ∈ A)
    (he : ends e = (u, v) ∨ ends e = (v, u)) :
    Reach ends b A (insert e S) ↔ Reach ends b (insert v A) S := by
  constructor
  · rintro ⟨w, hw, hc⟩
    rcases conn_insert ends b he hc with h1 | h2 | h3
    · exact ⟨w, Finset.mem_insert_of_mem hw, h1⟩
    · exact ⟨u, Finset.mem_insert_of_mem hu, h2⟩
    · exact ⟨v, Finset.mem_insert_self v A, h3⟩
  · rintro ⟨w, hw, hc⟩
    have hc' : ConnectedBy ends (insert e S) w b := conn_mono ends (Finset.subset_insert e S) hc
    rcases Finset.mem_insert.1 hw with rfl | hwA
    · exact ⟨u, hu, Relation.ReflTransGen.head ⟨e, Finset.mem_insert_self e S, he⟩ hc'⟩
    · exact ⟨w, hwA, hc'⟩

-- If no edge of `S` leaves `A`, then reaching `b` from `A` forces `b ∈ A`.
theorem reach_closed (ends : Fin m → Fin n × Fin n) (b : Fin n) {A : Finset (Fin n)}
    {S : Finset (Fin m)} (h : ∀ e ∈ S, ((ends e).1 ∈ A ↔ (ends e).2 ∈ A))
    (hr : Reach ends b A S) : b ∈ A := by
  obtain ⟨u, hu, hc⟩ := hr
  unfold ConnectedBy at hc
  induction hc with
  | refl => exact hu
  | tail _ hstep ih =>
    obtain ⟨e, he, hpq⟩ := hstep
    have := h e he
    rcases hpq with h' | h' <;> rw [h'] at this <;> simp only at this
    · exact this.1 ih
    · exact this.2 ih

def ind (ends : Fin m → Fin n × Fin n) (b : Fin n)
    (A : Finset (Fin n)) (S : Finset (Fin m)) [Decidable (Reach ends b A S)] : ℝ :=
  if Reach ends b A S then 1 else 0

def IsBr (ends : Fin m → Fin n × Fin n) (b : Fin n)
    (A : Finset (Fin n)) (S : Finset (Fin m)) (e : Fin m) : Prop :=
  Reach ends b A S ∧ ¬ Reach ends b A (S.erase e)

def bcr (ends : Fin m → Fin n × Fin n) (b : Fin n)
    (A : Finset (Fin n)) (S : Finset (Fin m)) [DecidablePred (IsBr ends b A S)] : ℝ :=
  ((S.filter (IsBr ends b A S)).card : ℝ)

theorem ind_nonneg (ends : Fin m → Fin n × Fin n) (b : Fin n)
    (A : Finset (Fin n)) (S : Finset (Fin m)) : 0 ≤ ind ends b A S := by
  unfold ind
  split_ifs <;> norm_num

theorem ind_le_one (ends : Fin m → Fin n × Fin n) (b : Fin n)
    (A : Finset (Fin n)) (S : Finset (Fin m)) : ind ends b A S ≤ 1 := by
  unfold ind
  split_ifs <;> norm_num

theorem ind_insert (ends : Fin m → Fin n × Fin n) (b : Fin n) {A : Finset (Fin n)}
    (S : Finset (Fin m)) {e : Fin m} {u v : Fin n} (hu : u ∈ A)
    (he : ends e = (u, v) ∨ ends e = (v, u)) :
    ind ends b A (insert e S) = ind ends b (insert v A) S := by
  classical
  have h := reach_insert ends b S hu he
  unfold ind
  by_cases h1 : Reach ends b A (insert e S)
  · rw [if_pos h1, if_pos (h.1 h1)]
  · rw [if_neg h1, if_neg (fun h2 => h1 (h.2 h2))]

theorem bcr_insert (ends : Fin m → Fin n × Fin n) (b : Fin n) {A : Finset (Fin n)}
    {S : Finset (Fin m)} {e : Fin m} {u v : Fin n} (hu : u ∈ A)
    (he : ends e = (u, v) ∨ ends e = (v, u)) (heS : e ∉ S) :
    bcr ends b A (insert e S) =
      bcr ends b (insert v A) S + ind ends b (insert v A) S - ind ends b A S := by
  unfold bcr ind
  rw [Finset.filter_insert]
  have h1 : Reach ends b A (insert e S) ↔ Reach ends b (insert v A) S :=
    reach_insert ends b S hu he
  have h3 : S.filter (IsBr ends b A (insert e S)) = S.filter (IsBr ends b (insert v A) S) := by
    apply Finset.filter_congr
    intro e' he'
    have hne : e ≠ e' := by
      rintro rfl
      exact heS he'
    unfold IsBr
    rw [Finset.erase_insert_of_ne hne, reach_insert ends b S hu he,
      reach_insert ends b (S.erase e') hu he]
  have h4 : IsBr ends b A (insert e S) e ↔
      (Reach ends b (insert v A) S ∧ ¬ Reach ends b A S) := by
    unfold IsBr
    rw [Finset.erase_insert heS, h1]
  rw [h3]
  by_cases hA : Reach ends b A S
  · have hvA : Reach ends b (insert v A) S :=
      reach_mono_A ends b (Finset.subset_insert v A) hA
    rw [if_neg (fun h => (h4.1 h).2 hA), if_pos hvA, if_pos hA]
    ring
  · by_cases hvA : Reach ends b (insert v A) S
    · rw [if_pos (h4.2 ⟨hvA, hA⟩), Finset.card_insert_of_notMem (by simp [heS]),
        if_pos hvA, if_neg hA]
      push_cast
      ring
    · rw [if_neg (fun h => hvA (h4.1 h).1), if_neg hvA, if_neg hA]
      ring

theorem bcr_closed (ends : Fin m → Fin n × Fin n) (b : Fin n) {A : Finset (Fin n)}
    {S : Finset (Fin m)} (h : ∀ e ∈ S, ((ends e).1 ∈ A ↔ (ends e).2 ∈ A)) :
    bcr ends b A S = 0 := by
  unfold bcr
  rw [Nat.cast_eq_zero, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  rintro e - ⟨hr, hnr⟩
  exact hnr ⟨b, reach_closed ends b h hr, Relation.ReflTransGen.refl⟩

theorem sumInd_bounds (ends : Fin m → Fin n × Fin n) (b : Fin n)
    (A : Finset (Fin n)) (R : Finset (Fin m)) :
    0 ≤ ∑ S ∈ R.powerset, ind ends b A S ∧
      ∑ S ∈ R.powerset, ind ends b A S ≤ (2 : ℝ) ^ R.card := by
  constructor
  · exact Finset.sum_nonneg fun S _ => ind_nonneg ends b A S
  · calc ∑ S ∈ R.powerset, ind ends b A S ≤ ∑ S ∈ R.powerset, (1 : ℝ) :=
          Finset.sum_le_sum fun S _ => ind_le_one ends b A S
      _ = (2 : ℝ) ^ R.card := by
          rw [Finset.sum_const, Finset.card_powerset]
          simp

-- The potential-function inequality, proved by exploring the cluster of `A` one boundary edge at a time.
theorem key (ends : Fin m → Fin n × Fin n) (b : Fin n) (s : ℝ) :
    ∀ (k : ℕ) (R : Finset (Fin m)) (A : Finset (Fin n)), R.card = k →
      s * (∑ S ∈ R.powerset, bcr ends b A S) * (2 : ℝ) ^ k ≤
        ((n : ℝ) - A.card) * ((2 : ℝ) ^ k) ^ 2 +
          s ^ 2 * ((∑ S ∈ R.powerset, ind ends b A S) *
            ((2 : ℝ) ^ k - ∑ S ∈ R.powerset, ind ends b A S)) := by
  classical
  have hclosed : ∀ (k : ℕ) (R : Finset (Fin m)) (A : Finset (Fin n)), R.card = k →
      (∀ e ∈ R, ((ends e).1 ∈ A ↔ (ends e).2 ∈ A)) →
      s * (∑ S ∈ R.powerset, bcr ends b A S) * (2 : ℝ) ^ k ≤
        ((n : ℝ) - A.card) * ((2 : ℝ) ^ k) ^ 2 +
          s ^ 2 * ((∑ S ∈ R.powerset, ind ends b A S) *
            ((2 : ℝ) ^ k - ∑ S ∈ R.powerset, ind ends b A S)) := by
    intro k R A hk hcl
    have hz : ∑ S ∈ R.powerset, bcr ends b A S = 0 := by
      apply Finset.sum_eq_zero
      intro S hS
      exact bcr_closed ends b fun e he => hcl e (Finset.mem_powerset.1 hS he)
    obtain ⟨h0, h1⟩ := sumInd_bounds ends b A R
    rw [hk] at h1
    have hA : (A.card : ℝ) ≤ n := by
      have := Finset.card_le_univ A
      simp only [Fintype.card_fin] at this
      exact_mod_cast this
    rw [hz]
    have t1 : 0 ≤ ((n : ℝ) - A.card) * ((2 : ℝ) ^ k) ^ 2 :=
      mul_nonneg (by linarith) (sq_nonneg _)
    have t2 : 0 ≤ s ^ 2 * ((∑ S ∈ R.powerset, ind ends b A S) *
        ((2 : ℝ) ^ k - ∑ S ∈ R.powerset, ind ends b A S)) :=
      mul_nonneg (sq_nonneg _) (mul_nonneg h0 (by linarith))
    linarith
  intro k
  induction k with
  | zero =>
    intro R A hk
    apply hclosed 0 R A hk
    intro e he
    rw [Finset.card_eq_zero] at hk
    rw [hk] at he
    simp at he
  | succ k ih =>
    intro R A hk
    by_cases hb : ∀ e ∈ R, ((ends e).1 ∈ A ↔ (ends e).2 ∈ A)
    · exact hclosed (k + 1) R A hk hb
    · obtain ⟨e, heR, hne⟩ : ∃ e ∈ R, ¬ ((ends e).1 ∈ A ↔ (ends e).2 ∈ A) := by
        by_contra hcon
        exact hb fun e he => by
          by_contra h'
          exact hcon ⟨e, he, h'⟩
      -- extract the endpoint `u ∈ A` and the new vertex `v ∉ A`
      obtain ⟨u, v, hu, hv, he⟩ : ∃ u v, u ∈ A ∧ v ∉ A ∧
          (ends e = (u, v) ∨ ends e = (v, u)) := by
        by_cases h1 : (ends e).1 ∈ A
        · have h2 : (ends e).2 ∉ A := fun h2 => hne ⟨fun _ => h2, fun _ => h1⟩
          exact ⟨(ends e).1, (ends e).2, h1, h2, Or.inl rfl⟩
        · have h2 : (ends e).2 ∈ A := by
            by_contra h2
            exact hne ⟨fun h => absurd h h1, fun h => absurd h h2⟩
          exact ⟨(ends e).2, (ends e).1, h2, h1, Or.inr rfl⟩
      have hcard : (R.erase e).card = k := by
        rw [Finset.card_erase_of_mem heR, hk]
        rfl
      have hR : R = insert e (R.erase e) := (Finset.insert_erase heR).symm
      have hnot : e ∉ R.erase e := Finset.notMem_erase e R
      have ih0 := ih (R.erase e) A hcard
      have ih1 := ih (R.erase e) (insert v A) hcard
      have hcA : ((insert v A).card : ℝ) = A.card + 1 := by
        rw [Finset.card_insert_of_notMem hv]
        push_cast
        ring
      rw [hcA] at ih1
      have hB : ∑ S ∈ R.powerset, bcr ends b A S =
          ∑ S ∈ (R.erase e).powerset, bcr ends b A S +
            (∑ S ∈ (R.erase e).powerset, bcr ends b (insert v A) S +
              ∑ S ∈ (R.erase e).powerset, ind ends b (insert v A) S -
              ∑ S ∈ (R.erase e).powerset, ind ends b A S) := by
        conv_lhs => rw [hR]
        rw [Finset.sum_powerset_insert hnot]
        congr 1
        rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl
        intro S hS
        have heS : e ∉ S := fun h => hnot (Finset.mem_powerset.1 hS h)
        exact bcr_insert ends b hu he heS
      have hC : ∑ S ∈ R.powerset, ind ends b A S =
          ∑ S ∈ (R.erase e).powerset, ind ends b A S +
            ∑ S ∈ (R.erase e).powerset, ind ends b (insert v A) S := by
        conv_lhs => rw [hR]
        rw [Finset.sum_powerset_insert hnot]
        congr 1
        apply Finset.sum_congr rfl
        intro S _
        exact ind_insert ends b S hu he
      rw [hB, hC]
      generalize ∑ S ∈ (R.erase e).powerset, bcr ends b A S = B0 at *
      generalize ∑ S ∈ (R.erase e).powerset, bcr ends b (insert v A) S = B1 at *
      generalize ∑ S ∈ (R.erase e).powerset, ind ends b A S = C0 at *
      generalize ∑ S ∈ (R.erase e).powerset, ind ends b (insert v A) S = C1 at *
      rw [pow_succ]
      generalize (2 : ℝ) ^ k = N at *
      nlinarith [sq_nonneg (N - s * (C1 - C0)), sq_nonneg N]

theorem bridgeCount_eq (ends : Fin m → Fin n × Fin n) (a b : Fin n) (S : Finset (Fin m)) :
    (bridgeCount ends S a b : ℝ) = bcr ends b {a} S := by
  have h : ∀ T : Finset (Fin m), Reach ends b {a} T ↔ ConnectedBy ends T a b := by
    intro T
    simp [Reach]
  unfold bridgeCount bcr
  congr 2
  ext e
  simp only [Finset.mem_filter, IsBr, h]

theorem expected_le (ends : Fin m → Fin n × Fin n) (a b : Fin n) :
    expectedBridgeCount ends a b ≤ 2 * Real.sqrt n := by
  have hn : 0 < n := Fin.pos a
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hs : 0 < Real.sqrt n := Real.sqrt_pos.2 (by linarith)
  have hs2 : Real.sqrt n ^ 2 = n := Real.sq_sqrt (by linarith)
  have hk := key ends b (Real.sqrt n) m Finset.univ {a} (by simp)
  obtain ⟨h0, h1⟩ := sumInd_bounds ends b {a} (Finset.univ : Finset (Fin m))
  simp only [Finset.card_univ, Fintype.card_fin] at h1
  unfold expectedBridgeCount
  simp only [bridgeCount_eq]
  simp only [Finset.card_singleton, Nat.cast_one] at hk
  rw [hs2] at hk
  generalize ∑ S ∈ (Finset.univ : Finset (Fin m)).powerset, bcr ends b {a} S = B at *
  generalize ∑ S ∈ (Finset.univ : Finset (Fin m)).powerset, ind ends b {a} S = C at *
  have hN : (0 : ℝ) < 2 ^ m := by positivity
  generalize (2 : ℝ) ^ m = N at *
  generalize Real.sqrt n = s at *
  rw [div_le_iff₀ hN]
  have hCN : C * (N - C) ≤ N ^ 2 / 4 := by nlinarith [sq_nonneg (N - 2 * C)]
  have hsN : 0 < s * N := mul_pos hs hN
  have key2 : s * N * B ≤ s * N * (2 * s * N) := by
    have e1 : s * N * (2 * s * N) = 2 * s ^ 2 * N ^ 2 := by ring
    rw [e1, hs2]
    have hn0 : (0 : ℝ) ≤ n := by linarith
    nlinarith [mul_le_mul_of_nonneg_left hCN hn0, sq_nonneg N, mul_nonneg hn0 (sq_nonneg N)]
  exact le_of_mul_le_mul_left key2 hsN

end OMA.Aux356093

theorem OMA.solution : type_of% @OMA.S_mo_356093.main := by
  refine ⟨fun n => 2 * Real.sqrt n, ?_, ?_⟩
  · have h : (fun n : ℕ => 2 * Real.sqrt n / (n : ℝ)) = fun n : ℕ => 2 / Real.sqrt n := by
      funext n
      rw [mul_div_assoc, Real.sqrt_div_self']
      ring
    rw [h]
    exact tendsto_const_nhds.div_atTop
      (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  · intro n m ends a b
    exact OMA.Aux356093.expected_le ends a b
