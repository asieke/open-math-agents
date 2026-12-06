import OMAStatements.S_mo_339662
import Mathlib.Data.Nat.Size

open OMA.S_mo_339662

theorem bits_last (m : ℕ) (hm : 0 < m) : ∃ l, m.bits = l ++ [true] := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    obtain ⟨a, rfl | rfl⟩ : ∃ a, m = 2 * a ∨ m = 2 * a + 1 := ⟨m / 2, by omega⟩
    · have ha : a ≠ 0 := by omega
      obtain ⟨l, hl⟩ := ih a (by omega) (by omega)
      exact ⟨false :: l, by rw [Nat.bit0_bits a ha, hl]; rfl⟩
    · rcases Nat.eq_zero_or_pos a with rfl | ha
      · exact ⟨[], by simp⟩
      · obtain ⟨l, hl⟩ := ih a (by omega) ha
        exact ⟨true :: l, by rw [Nat.bit1_bits, hl]; rfl⟩

theorem bits_inj (m m' : ℕ) (h : m.bits = m'.bits) : m = m' := by
  induction m using Nat.strong_induction_on generalizing m' with
  | _ m ih =>
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · rcases Nat.eq_zero_or_pos m' with rfl | hm'
      · rfl
      · obtain ⟨l, hl⟩ := bits_last m' hm'
        simp [hl] at h
    · rcases Nat.eq_zero_or_pos m' with rfl | hm'
      · obtain ⟨l, hl⟩ := bits_last m hm
        simp [hl] at h
      · have h1 : m.bodd = m'.bodd := by
          rw [Nat.bodd_eq_bits_head, Nat.bodd_eq_bits_head, h]
        have h2 : m.div2.bits = m'.div2.bits := by
          rw [Nat.div2_bits_eq_tail, Nat.div2_bits_eq_tail, h]
        have h3 : m.div2 = m'.div2 := ih _ (by rw [Nat.div2_val]; omega) _ h2
        have e1 := Nat.bodd_add_div2 m
        have e2 := Nat.bodd_add_div2 m'
        rw [h1, h3] at e1
        omega

theorem binary_inj {n : ℕ} (k k' : Candidate n) (h : binary k = binary k') : k = k' := by
  unfold binary at h
  have := bits_inj _ _ (List.reverse_injective h)
  exact Fin.ext (by omega)

theorem binary_head {n : ℕ} (k : Candidate n) : [true] <:+: binary k := by
  unfold binary
  obtain ⟨l, hl⟩ := bits_last (k.val + 1) (by omega)
  rw [hl]
  simp
  exact ⟨[], l.reverse, by simp⟩

theorem binary_len {n : ℕ} (k : Candidate n) : (binary k).length ≤ n.log2 + 1 := by
  unfold binary
  rw [List.length_reverse, Nat.size_eq_bits_len]
  apply Nat.size_le.2
  have h1 : k.val + 1 ≤ n := k.isLt
  have h2 : n < 2 ^ (n.log2 + 1) := Nat.lt_log2_self
  omega

theorem mem_wordsThrough (m : ℕ) (w : Word) : w ∈ wordsThrough m ↔ w.length ≤ m := by
  induction m generalizing w with
  | zero => cases w <;> simp [wordsThrough]
  | succ m ih =>
    cases w with
    | nil => simp [wordsThrough]
    | cons b w => cases b <;> simp [wordsThrough, ih]

theorem mem_queries {n : ℕ} (q : Word) : q ∈ queries n ↔ q.length ≤ longest n + 1 := by
  unfold queries; exact mem_wordsThrough _ _

theorem binary_len_le_longest {n : ℕ} (k : Candidate n) : (binary k).length ≤ longest n :=
  Finset.le_sup (f := fun k : Candidate n => (binary k).length) (Finset.mem_univ k)

theorem truth_false_of_long {n : ℕ} (q : Word) (k : Candidate n) (h : longest n < q.length) :
    truth q k = false := by
  unfold truth
  have := binary_len_le_longest k
  simp only [decide_eq_false_iff_not]
  intro hi
  have := hi.length_le
  omega

theorem exists_query {n : ℕ} (q : Word) : ∃ q' ∈ queries n, ∀ k : Candidate n, truth q' k = truth q k := by
  by_cases h : q.length ≤ longest n + 1
  · exact ⟨q, (mem_queries q).2 h, fun k => rfl⟩
  · refine ⟨List.replicate (longest n + 1) false, (mem_queries _).2 (by simp), fun k => ?_⟩
    rw [truth_false_of_long _ k (by simp), truth_false_of_long _ k (by omega)]

theorem step_congr {n : ℕ} (S : State n) (q q' : Word) (b : Bool)
    (h : ∀ k : Candidate n, truth q' k = truth q k) : step S q' b = step S q b := by
  unfold step
  simp only [h]

theorem step_empty {n : ℕ} (X : Finset (Candidate n)) (q : Word) (b : Bool) :
    step ⟨∅, X⟩ q b = ⟨∅, X.filter (fun k => truth q k = b)⟩ := by
  simp [step]

theorem viable_step_sub {n : ℕ} (S : State n) (q : Word) (b : Bool) :
    viable (step S q b) ⊆ viable S := by
  intro k hk
  simp only [viable, step, Finset.mem_union, Finset.mem_filter] at hk ⊢
  tauto

theorem win_of_card {n : ℕ} (h : ℕ) (S : State n) (hc : (viable S).card ≤ 1) : win h S = true := by
  cases h with
  | zero => simp [win, hc]
  | succ h => simp [win, hc]

theorem exactWin_of_card {n : ℕ} (h : ℕ) (S : State n) (hc : (viable S).card ≤ 1) :
    exactWin h S = true := by
  induction h generalizing S with
  | zero =>
    simp only [exactWin, decide_eq_true_eq]
    refine le_trans (Finset.card_le_card ?_) hc
    intro k hk
    simp [viable, hk]
  | succ h ih =>
    simp only [exactWin, decide_eq_true_eq]
    refine ⟨[], (mem_queries _).2 (by simp), ih _ ?_, ih _ ?_⟩
    · exact le_trans (Finset.card_le_card (viable_step_sub _ _ _)) hc
    · exact le_trans (Finset.card_le_card (viable_step_sub _ _ _)) hc

theorem accepted_step {n : ℕ} (r : Bool) (S : State n) (q : Word) (b : Bool) (k : Candidate n)
    (e : ℕ) : accepted r (step S q b) k e ↔
      accepted r S k (e + if truth q k = b then 0 else 1) := by
  cases r <;> by_cases h : truth q k = b <;>
    simp [accepted, possible, step, h] <;> omega

theorem winsBy_ask {n : ℕ} (r : Bool) (S : State n) (q : Word) (y z : Tree n) :
    WinsBy r S (.ask q y z) ↔ WinsBy r (step S q true) y ∧ WinsBy r (step S q false) z := by
  constructor
  · intro H
    constructor
    · intro h a hp k hk
      refine H ((q, true) :: h) a (Play.yes hp) k ?_
      have := (accepted_step r S q true k (errors k h)).1 hk
      simpa [errors, add_comm] using this
    · intro h a hp k hk
      refine H ((q, false) :: h) a (Play.no hp) k ?_
      have := (accepted_step r S q false k (errors k h)).1 hk
      simpa [errors, add_comm] using this
  · rintro ⟨H1, H2⟩ h a hp k hk
    cases hp with
    | yes hp =>
      refine H1 _ a hp k ((accepted_step r S q true k _).2 ?_)
      simpa [errors, add_comm] using hk
    | no hp =>
      refine H2 _ a hp k ((accepted_step r S q false k _).2 ?_)
      simpa [errors, add_comm] using hk

theorem winsBy_leaf {n : ℕ} (r : Bool) (S : State n) (a : Option (Candidate n)) :
    WinsBy r S (.leaf a) ↔ ∀ k, accepted r S k 0 → a = some k := by
  constructor
  · intro H k hk
    exact H [] a (Play.leaf a) k (by simpa [errors] using hk)
  · intro H h a' hp k hk
    cases hp
    exact H k (by simpa [errors] using hk)

theorem wins_eq {n : ℕ} (S : State n) (T : Tree n) : Wins S T ↔ WinsBy false S T := by
  simp [Wins, WinsBy, accepted]

theorem leaf_exists {n : ℕ} (X : Finset (Candidate n)) (hc : X.card ≤ 1) :
    ∃ a : Option (Candidate n), ∀ k ∈ X, a = some k := by
  by_cases hX : X = ∅
  · exact ⟨none, by simp [hX]⟩
  · obtain ⟨x, hx⟩ := Finset.nonempty_iff_ne_empty.2 hX
    refine ⟨some x, fun k hk => ?_⟩
    have := Finset.card_le_one.1 hc k hk x hx
    simp [this]

theorem card_le_one_of_leaf {n : ℕ} (X : Finset (Candidate n)) (a : Option (Candidate n))
    (h : ∀ k ∈ X, a = some k) : X.card ≤ 1 := by
  rw [Finset.card_le_one]
  intro x hx y hy
  have h1 := h x hx
  have h2 := h y hy
  rw [h1] at h2
  exact Option.some.inj h2

theorem win_iff_tree {n : ℕ} (h : ℕ) (S : State n) :
    win h S = true ↔ ∃ T : Tree n, T.height ≤ h ∧ Wins S T := by
  induction h generalizing S with
  | zero =>
    constructor
    · intro hw
      simp only [win, decide_eq_true_eq] at hw
      obtain ⟨a, ha⟩ := leaf_exists _ hw
      refine ⟨.leaf a, by simp [Tree.height], ?_⟩
      rw [wins_eq, winsBy_leaf]
      intro k hk
      apply ha
      simpa [accepted, possible, viable] using hk
    · rintro ⟨T, hT, hW⟩
      cases T with
      | leaf a =>
        rw [wins_eq, winsBy_leaf] at hW
        simp only [win, decide_eq_true_eq]
        refine card_le_one_of_leaf _ a ?_
        intro k hk
        apply hW
        simpa [accepted, possible, viable] using hk
      | ask q y z => simp [Tree.height] at hT
  | succ h ih =>
    constructor
    · intro hw
      by_cases hc : (viable S).card ≤ 1
      · obtain ⟨a, ha⟩ := leaf_exists _ hc
        refine ⟨.leaf a, by simp [Tree.height], ?_⟩
        rw [wins_eq, winsBy_leaf]
        intro k hk
        apply ha
        simpa [accepted, possible, viable] using hk
      · simp only [win, hc, decide_false, Bool.false_or, decide_eq_true_eq] at hw
        obtain ⟨q, _, h1, h2⟩ := hw
        obtain ⟨T1, hT1, hW1⟩ := (ih _).1 h1
        obtain ⟨T2, hT2, hW2⟩ := (ih _).1 h2
        refine ⟨.ask q T1 T2, ?_, ?_⟩
        · simp [Tree.height]; omega
        · rw [wins_eq, winsBy_ask]
          exact ⟨(wins_eq _ _).1 hW1, (wins_eq _ _).1 hW2⟩
    · rintro ⟨T, hT, hW⟩
      cases T with
      | leaf a =>
        rw [wins_eq, winsBy_leaf] at hW
        apply win_of_card
        refine card_le_one_of_leaf _ a ?_
        intro k hk
        apply hW
        simpa [accepted, possible, viable] using hk
      | ask q y z =>
        rw [wins_eq, winsBy_ask] at hW
        simp only [Tree.height] at hT
        obtain ⟨q', hq', hqq⟩ := exists_query (n := n) q
        have e1 := step_congr S q q' true hqq
        have e2 := step_congr S q q' false hqq
        simp only [win, Bool.or_eq_true, decide_eq_true_eq]
        right
        refine ⟨q', hq', ?_, ?_⟩
        · rw [e1]; exact (ih _).2 ⟨y, by omega, (wins_eq _ _).2 hW.1⟩
        · rw [e2]; exact (ih _).2 ⟨z, by omega, (wins_eq _ _).2 hW.2⟩

theorem exactWin_iff_tree {n : ℕ} (h : ℕ) (S : State n) :
    exactWin h S = true ↔ ∃ T : Tree n, FixedDepth T h ∧ WinsBy true S T := by
  induction h generalizing S with
  | zero =>
    constructor
    · intro hw
      simp only [exactWin, decide_eq_true_eq] at hw
      obtain ⟨a, ha⟩ := leaf_exists _ hw
      refine ⟨.leaf a, by simp [FixedDepth], ?_⟩
      rw [winsBy_leaf]
      intro k hk
      apply ha
      simpa [accepted] using hk
    · rintro ⟨T, hT, hW⟩
      cases T with
      | leaf a =>
        rw [winsBy_leaf] at hW
        simp only [exactWin, decide_eq_true_eq]
        refine card_le_one_of_leaf _ a ?_
        intro k hk
        apply hW
        simpa [accepted] using hk
      | ask q y z => simp [FixedDepth] at hT
  | succ h ih =>
    constructor
    · intro hw
      simp only [exactWin, decide_eq_true_eq] at hw
      obtain ⟨q, _, h1, h2⟩ := hw
      obtain ⟨T1, hT1, hW1⟩ := (ih _).1 h1
      obtain ⟨T2, hT2, hW2⟩ := (ih _).1 h2
      exact ⟨.ask q T1 T2, ⟨hT1, hT2⟩, (winsBy_ask _ _ _ _ _).2 ⟨hW1, hW2⟩⟩
    · rintro ⟨T, hT, hW⟩
      cases T with
      | leaf a => simp [FixedDepth] at hT
      | ask q y z =>
        rw [winsBy_ask] at hW
        obtain ⟨q', hq', hqq⟩ := exists_query (n := n) q
        have e1 := step_congr S q q' true hqq
        have e2 := step_congr S q q' false hqq
        simp only [exactWin, decide_eq_true_eq]
        refine ⟨q', hq', ?_, ?_⟩
        · rw [e1]; exact (ih _).2 ⟨y, hT.1, hW.1⟩
        · rw [e2]; exact (ih _).2 ⟨z, hT.2, hW.2⟩

theorem win_mono {n : ℕ} (h : ℕ) (S : State n) (hw : win h S = true) : win (h + 1) S = true := by
  obtain ⟨T, hT, hW⟩ := (win_iff_tree h S).1 hw
  exact (win_iff_tree _ _).2 ⟨T, by omega, hW⟩

theorem win_mono_le {n : ℕ} {h h' : ℕ} (hh : h ≤ h') (S : State n) :
    win h S = true → win h' S = true := by
  induction hh with
  | refl => exact id
  | step _ ih => exact fun hw => win_mono _ _ (ih hw)

theorem part2_win {n : ℕ} (h : ℕ) (S : State n) (hc : 1 < (viable S).card)
    (hw : win (h + 1) S = true) :
    ∃ q, winningQuestion false h S = some q ∧ ∀ b, win h (step S q b) = true := by
  simp only [win, Bool.or_eq_true, decide_eq_true_eq] at hw
  have hne : ¬ (viable S).card ≤ 1 := by omega
  obtain ⟨q, hq, h1, h2⟩ := hw.resolve_left hne
  have hnon : ((queries n).filter (fun q => win h (step S q true) = true ∧
      win h (step S q false) = true)).Nonempty := ⟨q, by simp [hq, h1, h2]⟩
  refine ⟨Finset.min' _ hnon, ?_, ?_⟩
  · exact (show winningQuestion false h S = some (Finset.min' _ hnon) by
      unfold winningQuestion
      simp only [Bool.false_eq_true, if_false]
      rw [dif_pos hnon])
  · intro b
    have := Finset.min'_mem _ hnon
    simp only [Finset.mem_filter] at this
    cases b
    · exact this.2.2
    · exact this.2.1

theorem part2_exact {n : ℕ} (h : ℕ) (S : State n)
    (hw : exactWin (h + 1) S = true) :
    ∃ q, winningQuestion true h S = some q ∧ ∀ b, exactWin h (step S q b) = true := by
  simp only [exactWin, decide_eq_true_eq] at hw
  obtain ⟨q, hq, h1, h2⟩ := hw
  have hnon : ((queries n).filter (fun q => exactWin h (step S q true) = true ∧
      exactWin h (step S q false) = true)).Nonempty := ⟨q, by simp [hq, h1, h2]⟩
  refine ⟨Finset.min' _ hnon, ?_, ?_⟩
  · exact (show winningQuestion true h S = some (Finset.min' _ hnon) by
      unfold winningQuestion
      simp only [if_true]
      rw [dif_pos hnon])
  · intro b
    have := Finset.min'_mem _ hnon
    simp only [Finset.mem_filter] at this
    cases b
    · exact this.2.2
    · exact this.2.1

theorem part3_win {n : ℕ} (h : ℕ) (S : State n) (q : Word) (hw : win (h + 1) S = false) :
    win h (step S q (respond h S q)) = false ∧ 1 < (viable (step S q (respond h S q))).card := by
  have hc : ¬ (viable S).card ≤ 1 := fun hc => by
    rw [win_of_card _ S hc] at hw; exact absurd hw (by simp)
  obtain ⟨q', hq', hqq⟩ := exists_query (n := n) q
  have e1 := step_congr S q q' true hqq
  have e2 := step_congr S q q' false hqq
  have hno : ¬ (win h (step S q' true) = true ∧ win h (step S q' false) = true) := by
    rintro ⟨h1, h2⟩
    have : win (h + 1) S = true := by
      simp only [win, Bool.or_eq_true, decide_eq_true_eq]
      right; exact ⟨q', hq', h1, h2⟩
    rw [this] at hw; exact absurd hw (by simp)
  rw [e1, e2] at hno
  have key : win h (step S q (respond h S q)) = false := by
    unfold respond
    cases hA : win h (step S q true)
    · simpa using hA
    · simp only [Bool.not_true]
      by_contra hB
      exact hno ⟨hA, by simpa using hB⟩
  refine ⟨key, ?_⟩
  by_contra hcc
  rw [win_of_card _ _ (by omega)] at key
  exact absurd key (by simp)

theorem part3_exact {n : ℕ} (h : ℕ) (S : State n) (q : Word) (hw : exactWin (h + 1) S = false) :
    exactWin h (step S q (!(exactWin h (step S q true)))) = false ∧
      1 < (viable (step S q (!(exactWin h (step S q true))))).card := by
  obtain ⟨q', hq', hqq⟩ := exists_query (n := n) q
  have e1 := step_congr S q q' true hqq
  have e2 := step_congr S q q' false hqq
  have hno : ¬ (exactWin h (step S q' true) = true ∧ exactWin h (step S q' false) = true) := by
    rintro ⟨h1, h2⟩
    have : exactWin (h + 1) S = true := by
      simp only [exactWin, decide_eq_true_eq]
      exact ⟨q', hq', h1, h2⟩
    rw [this] at hw; exact absurd hw (by simp)
  rw [e1, e2] at hno
  have key : exactWin h (step S q (!(exactWin h (step S q true)))) = false := by
    cases hA : exactWin h (step S q true)
    · simpa using hA
    · simp only [Bool.not_true]
      by_contra hB
      exact hno ⟨hA, by simpa using hB⟩
  refine ⟨key, ?_⟩
  by_contra hcc
  rw [exactWin_of_card _ _ (by omega)] at key
  exact absurd key (by simp)

theorem disjoint_step {n : ℕ} (S : State n) (hd : Disjoint S.fresh S.spent) (q : Word) (b : Bool) :
    Disjoint (step S q b).fresh (step S q b).spent := by
  simp only [step]
  rw [Finset.disjoint_left]
  intro k hk1 hk2
  simp only [Finset.mem_filter, Finset.mem_union] at hk1 hk2
  rcases hk2 with ⟨h2, h3⟩ | ⟨h2, h3⟩
  · exact Finset.disjoint_left.1 hd hk1.1 h2
  · exact h3 hk1.2

theorem step_card {n : ℕ} (S : State n) (hd : Disjoint S.fresh S.spent) (q : Word) :
    (step S q true).fresh.card + (step S q false).fresh.card = S.fresh.card ∧
    (step S q true).spent.card + (step S q false).spent.card = S.spent.card + S.fresh.card := by
  have hF := Finset.card_filter_add_card_filter_not (s := S.fresh) (fun k => truth q k = true)
  have hS := Finset.card_filter_add_card_filter_not (s := S.spent) (fun k => truth q k = true)
  simp only [Bool.not_eq_true] at hF hS
  have d1 : Disjoint (S.spent.filter (fun k => truth q k = true))
      (S.fresh.filter (fun k => truth q k ≠ true)) :=
    Finset.disjoint_of_subset_left (Finset.filter_subset _ _)
      (Finset.disjoint_of_subset_right (Finset.filter_subset _ _) hd.symm)
  have d2 : Disjoint (S.spent.filter (fun k => truth q k = false))
      (S.fresh.filter (fun k => truth q k ≠ false)) :=
    Finset.disjoint_of_subset_left (Finset.filter_subset _ _)
      (Finset.disjoint_of_subset_right (Finset.filter_subset _ _) hd.symm)
  refine ⟨by simpa [step] using hF, ?_⟩
  simp only [step]
  rw [Finset.card_union_of_disjoint d1, Finset.card_union_of_disjoint d2]
  simp only [ne_eq, Bool.not_eq_true, Bool.not_eq_false] at *
  omega

theorem le_pow_of_card {n : ℕ} (h : ℕ) (S : State n) (hd : Disjoint S.fresh S.spent)
    (hc : (viable S).card ≤ 1) : (h + 1) * S.fresh.card + S.spent.card ≤ 2 ^ h := by
  have : (viable S).card = S.fresh.card + S.spent.card := Finset.card_union_of_disjoint hd
  have h1 : 1 ≤ 2 ^ h := Nat.one_le_two_pow
  have h2 : h < 2 ^ h := Nat.lt_two_pow_self
  rcases Nat.eq_zero_or_pos S.fresh.card with h0 | h0
  · rw [h0]; omega
  · have : S.fresh.card = 1 := by omega
    have : S.spent.card = 0 := by omega
    simp [*]
    omega

theorem volume {n : ℕ} (h : ℕ) (S : State n) (hd : Disjoint S.fresh S.spent)
    (hw : win h S = true) : (h + 1) * S.fresh.card + S.spent.card ≤ 2 ^ h := by
  induction h generalizing S with
  | zero =>
    apply le_pow_of_card _ S hd
    simpa [win] using hw
  | succ h ih =>
    by_cases hc : (viable S).card ≤ 1
    · exact le_pow_of_card _ S hd hc
    · simp only [win, hc, decide_false, Bool.false_or, decide_eq_true_eq] at hw
      obtain ⟨q, _, h1, h2⟩ := hw
      have i1 := ih _ (disjoint_step S hd q true) h1
      have i2 := ih _ (disjoint_step S hd q false) h2
      obtain ⟨c1, c2⟩ := step_card S hd q
      have e : (h + 1) * (step S q true).fresh.card + (h + 1) * (step S q false).fresh.card
          = (h + 1) * S.fresh.card := by rw [← Nat.mul_add, c1]
      rw [pow_succ]
      have e2 := Nat.succ_mul (h + 1) S.fresh.card
      simp only [Nat.succ_eq_add_one] at e2
      omega

theorem step_step_same {n : ℕ} (S : State n) (q : Word) (a : Bool) :
    step (step S q a) q a = ⟨S.fresh.filter (fun k => truth q k = a),
      S.spent.filter (fun k => truth q k = a)⟩ := by
  cases S with
  | mk F Sp =>
    cases a <;> (simp only [step, State.mk.injEq]; constructor <;> ext k <;> cases hb : truth q k <;> simp [hb] <;> tauto)

theorem step_step_diff {n : ℕ} (S : State n) (q : Word) (a : Bool) :
    step (step S q a) q (!a) = ⟨∅, S.fresh⟩ := by
  cases S with
  | mk F Sp =>
    cases a <;> (simp only [step, State.mk.injEq]; constructor <;> ext k <;> cases hb : truth q k <;> simp [hb] <;> tauto)

theorem win_succ_of {n : ℕ} {h : ℕ} {S : State n} {q : Word} (hq : q ∈ queries n)
    (h1 : win h (step S q true) = true) (h2 : win h (step S q false) = true) :
    win (h + 1) S = true := by
  simp only [win, Bool.or_eq_true, decide_eq_true_eq]
  right; exact ⟨q, hq, h1, h2⟩

theorem exactWin_succ_of {n : ℕ} {h : ℕ} {S : State n} {q : Word} (hq : q ∈ queries n)
    (h1 : exactWin h (step S q true) = true) (h2 : exactWin h (step S q false) = true) :
    exactWin (h + 1) S = true := by
  simp only [exactWin, decide_eq_true_eq]
  exact ⟨q, hq, h1, h2⟩

theorem viable_empty {n : ℕ} (Y : Finset (Candidate n)) : viable ⟨∅, Y⟩ = Y := by
  simp [viable]

theorem win_sub {n : ℕ} (h : ℕ) : ∀ (Y Z : Finset (Candidate n)), Z ⊆ Y →
    win h ⟨∅, Y⟩ = true → win h ⟨∅, Z⟩ = true := by
  induction h with
  | zero =>
    intro Y Z hZ hw
    simp only [win, viable_empty, decide_eq_true_eq] at hw ⊢
    exact le_trans (Finset.card_le_card hZ) hw
  | succ h ih =>
    intro Y Z hZ hw
    by_cases hc : Y.card ≤ 1
    · apply win_of_card
      rw [viable_empty]
      exact le_trans (Finset.card_le_card hZ) hc
    · simp only [win, viable_empty, hc, decide_false, Bool.false_or, decide_eq_true_eq] at hw
      obtain ⟨q, hq, h1, h2⟩ := hw
      rw [step_empty] at h1 h2
      apply win_succ_of hq
      · rw [step_empty]; exact ih _ _ (Finset.filter_subset_filter _ hZ) h1
      · rw [step_empty]; exact ih _ _ (Finset.filter_subset_filter _ hZ) h2

theorem exactWin_of_win_empty {n : ℕ} (h : ℕ) : ∀ (S : State n), S.fresh = ∅ →
    win h S = true → exactWin h S = true := by
  induction h with
  | zero =>
    intro S hF hw
    simp only [win, decide_eq_true_eq] at hw
    simp only [exactWin, decide_eq_true_eq]
    refine le_trans (Finset.card_le_card ?_) hw
    intro k hk
    simp [viable, hk]
  | succ h ih =>
    intro S hF hw
    by_cases hc : (viable S).card ≤ 1
    · exact exactWin_of_card _ S hc
    · simp only [win, hc, decide_false, Bool.false_or, decide_eq_true_eq] at hw
      obtain ⟨q, hq, h1, h2⟩ := hw
      apply exactWin_succ_of hq
      · exact ih _ (by simp [step, hF]) h1
      · exact ih _ (by simp [step, hF]) h2

theorem det_win {n : ℕ} (d : ℕ) : ∀ (F Sp : Finset (Candidate n)),
    win d ⟨∅, F ∪ Sp⟩ = true → win (2 * d + 1) ⟨F, Sp⟩ = true := by
  induction d with
  | zero =>
    intro F Sp hw
    apply win_of_card
    rw [show viable (⟨F, Sp⟩ : State n) = F ∪ Sp from rfl]
    simpa [win, viable_empty] using hw
  | succ d ih =>
    intro F Sp hw
    by_cases hc : (F ∪ Sp).card ≤ 1
    · exact win_of_card _ _ hc
    · have hw' := hw
      simp only [win, viable_empty, hc, decide_false, Bool.false_or, decide_eq_true_eq] at hw'
      obtain ⟨q, hq, h1, h2⟩ := hw'
      rw [step_empty] at h1 h2
      have hF : win (2 * d + 1) ⟨∅, F⟩ = true :=
        win_mono_le (by omega) _ (win_sub _ _ _ Finset.subset_union_left hw)
      have hsame : ∀ a : Bool, win d ⟨∅, (F ∪ Sp).filter (fun k => truth q k = a)⟩ = true := by
        intro a; cases a
        · exact h2
        · exact h1
      have inner : ∀ a b : Bool,
          win (2 * d + 1) (step (step ⟨F, Sp⟩ q a) q b) = true := by
        intro a b
        by_cases hab : b = a
        · subst hab
          rw [step_step_same]
          apply ih
          have := hsame b
          rwa [Finset.filter_union] at this
        · have : b = !a := by cases a <;> cases b <;> simp_all
          subst this
          rw [step_step_diff]
          exact hF
      have : 2 * (d + 1) + 1 = (2 * d + 2) + 1 := by omega
      rw [this]
      apply win_succ_of hq
      · exact win_succ_of hq (inner true true) (inner true false)
      · exact win_succ_of hq (inner false true) (inner false false)

theorem det_exact {n : ℕ} (d : ℕ) : ∀ (F Sp : Finset (Candidate n)),
    win d ⟨∅, F ∪ Sp⟩ = true → exactWin (2 * d + 1) ⟨F, Sp⟩ = true := by
  induction d with
  | zero =>
    intro F Sp hw
    apply exactWin_of_card
    rw [show viable (⟨F, Sp⟩ : State n) = F ∪ Sp from rfl]
    simpa [win, viable_empty] using hw
  | succ d ih =>
    intro F Sp hw
    by_cases hc : (F ∪ Sp).card ≤ 1
    · exact exactWin_of_card _ _ hc
    · have hw' := hw
      simp only [win, viable_empty, hc, decide_false, Bool.false_or, decide_eq_true_eq] at hw'
      obtain ⟨q, hq, h1, h2⟩ := hw'
      rw [step_empty] at h1 h2
      have hF : exactWin (2 * d + 1) ⟨∅, F⟩ = true :=
        exactWin_of_win_empty _ _ rfl
          (win_mono_le (by omega) _ (win_sub _ _ _ Finset.subset_union_left hw))
      have hsame : ∀ a : Bool, win d ⟨∅, (F ∪ Sp).filter (fun k => truth q k = a)⟩ = true := by
        intro a; cases a
        · exact h2
        · exact h1
      have inner : ∀ a b : Bool,
          exactWin (2 * d + 1) (step (step ⟨F, Sp⟩ q a) q b) = true := by
        intro a b
        by_cases hab : b = a
        · subst hab
          rw [step_step_same]
          apply ih
          have := hsame b
          rwa [Finset.filter_union] at this
        · have : b = !a := by cases a <;> cases b <;> simp_all
          subst this
          rw [step_step_diff]
          exact hF
      have : 2 * (d + 1) + 1 = (2 * d + 2) + 1 := by omega
      rw [this]
      apply exactWin_succ_of hq
      · exact exactWin_succ_of hq (inner true true) (inner true false)
      · exact exactWin_succ_of hq (inner false true) (inner false false)

theorem win_of_forall_eq {n : ℕ} (h : ℕ) (X : Finset (Candidate n)) (p : Word)
    (hX : ∀ k ∈ X, binary k = p) : win h ⟨∅, X⟩ = true := by
  apply win_of_card
  rw [viable_empty, Finset.card_le_one]
  intro x hx y hy
  exact binary_inj _ _ ((hX x hx).trans (hX y hy).symm)

theorem eq_of_no_ext (p s : Word) (h : p <:+: s) (h1 : ∀ c : Bool, ¬ (p ++ [c]) <:+: s)
    (h2 : ∀ c : Bool, ¬ (c :: p) <:+: s) : s = p := by
  obtain ⟨u, v, rfl⟩ := h
  have hv : v = [] := by
    rcases v with _ | ⟨c, v'⟩
    · rfl
    · exfalso
      apply h1 c
      exact ⟨u, v', by simp⟩
  have hu : u = [] := by
    rcases List.eq_nil_or_concat u with hu | ⟨u', c, hu⟩
    · exact hu
    · exfalso
      apply h2 c
      exact ⟨u', v, by simp [hu]⟩
  subst hv; subst hu; simp

theorem truth_true_iff {n : ℕ} (q : Word) (k : Candidate n) : truth q k = true ↔ q <:+: binary k := by
  simp [truth]

theorem truth_false_iff {n : ℕ} (q : Word) (k : Candidate n) :
    truth q k = false ↔ ¬ q <:+: binary k := by
  simp [truth]

theorem left_phase {n : ℕ} : ∀ (m : ℕ) (p : Word) (X : Finset (Candidate n)),
    p.length + m = longest n →
    (∀ k ∈ X, p <:+: binary k ∧ ∀ c : Bool, ¬ (p ++ [c]) <:+: binary k) →
    win (2 * m + 2) ⟨∅, X⟩ = true := by
  intro m
  induction m with
  | zero =>
    intro p X hl hX
    apply win_of_forall_eq _ X p
    intro k hk
    exact ((hX k hk).1.eq_of_length (le_antisymm (by have := (hX k hk).1.length_le; omega)
      (by have := binary_len_le_longest k; omega))).symm
  | succ m ih =>
    intro p X hl hX
    have hq1 : (true :: p) ∈ queries n := (mem_queries _).2 (by simp; omega)
    have hq2 : (false :: p) ∈ queries n := (mem_queries _).2 (by simp; omega)
    have step1 : ∀ (c : Bool) (Y : Finset (Candidate n)), (∀ k ∈ Y, k ∈ X) →
        (∀ k ∈ Y, (c :: p) <:+: binary k) → win (2 * m + 2) ⟨∅, Y⟩ = true := by
      intro c Y hYX hY
      apply ih (c :: p) Y (by simp; omega)
      intro k hk
      refine ⟨hY k hk, fun d hd => (hX k (hYX k hk)).2 d ?_⟩
      obtain ⟨s, t, hst⟩ := hd
      exact ⟨s ++ [c], t, by simpa using hst⟩
    have : 2 * (m + 1) + 2 = (2 * m + 3) + 1 := by omega
    rw [this]
    apply win_succ_of hq1
    · rw [step_empty]
      apply win_mono
      apply step1 true
      · intro k hk; exact (Finset.mem_filter.1 hk).1
      · intro k hk; exact (truth_true_iff _ _).1 (Finset.mem_filter.1 hk).2
    · rw [step_empty]
      apply win_succ_of hq2
      · rw [step_empty]
        apply step1 false
        · intro k hk; exact (Finset.mem_filter.1 (Finset.mem_filter.1 hk).1).1
        · intro k hk; exact (truth_true_iff _ _).1 (Finset.mem_filter.1 hk).2
      · rw [step_empty]
        apply win_of_forall_eq _ _ p
        intro k hk
        simp only [Finset.mem_filter] at hk
        obtain ⟨⟨hk1, hk2⟩, hk3⟩ := hk
        rw [truth_false_iff] at hk2 hk3
        exact eq_of_no_ext p _ (hX k hk1).1 (hX k hk1).2
          (fun c => by cases c; exact hk3; exact hk2)

theorem right_phase {n : ℕ} : ∀ (m : ℕ) (p : Word) (X : Finset (Candidate n)),
    p.length + m = longest n → (∀ k ∈ X, p <:+: binary k) →
    win (2 * m + 4) ⟨∅, X⟩ = true := by
  intro m
  induction m with
  | zero =>
    intro p X hl hX
    apply win_of_forall_eq _ X p
    intro k hk
    exact ((hX k hk).eq_of_length (le_antisymm (by have := (hX k hk).length_le; omega)
      (by have := binary_len_le_longest k; omega))).symm
  | succ m ih =>
    intro p X hl hX
    have hq1 : (p ++ [false]) ∈ queries n := (mem_queries _).2 (by simp; omega)
    have hq2 : (p ++ [true]) ∈ queries n := (mem_queries _).2 (by simp; omega)
    have step1 : ∀ (c : Bool) (Y : Finset (Candidate n)), (∀ k ∈ Y, k ∈ X) →
        (∀ k ∈ Y, (p ++ [c]) <:+: binary k) → win (2 * m + 4) ⟨∅, Y⟩ = true := by
      intro c Y hYX hY
      exact ih (p ++ [c]) Y (by simp; omega) hY
    have : 2 * (m + 1) + 4 = (2 * m + 5) + 1 := by omega
    rw [this]
    apply win_succ_of hq1
    · rw [step_empty]
      apply win_mono
      apply step1 false
      · intro k hk; exact (Finset.mem_filter.1 hk).1
      · intro k hk; exact (truth_true_iff _ _).1 (Finset.mem_filter.1 hk).2
    · rw [step_empty]
      have : 2 * m + 5 = (2 * m + 4) + 1 := by omega
      rw [this]
      apply win_succ_of hq2
      · rw [step_empty]
        apply step1 true
        · intro k hk; exact (Finset.mem_filter.1 (Finset.mem_filter.1 hk).1).1
        · intro k hk; exact (truth_true_iff _ _).1 (Finset.mem_filter.1 hk).2
      · rw [step_empty]
        have : 2 * m + 4 = 2 * (m + 1) + 2 := by omega
        rw [this]
        apply left_phase (m + 1) p
        · omega
        · intro k hk
          simp only [Finset.mem_filter] at hk
          obtain ⟨⟨hk1, hk2⟩, hk3⟩ := hk
          rw [truth_false_iff] at hk2 hk3
          exact ⟨hX k hk1, fun c => by cases c; exact hk2; exact hk3⟩

theorem det_bound {n : ℕ} (hn : 1 ≤ n) :
    win (2 * n.log2 + 4) ⟨∅, (Finset.univ : Finset (Candidate n))⟩ = true := by
  have h0 : 1 ≤ longest n := by
    have := (binary_head (⟨0, hn⟩ : Candidate n)).length_le
    have := binary_len_le_longest (⟨0, hn⟩ : Candidate n)
    simp at *
    omega
  have hL : longest n ≤ n.log2 + 1 := by
    apply Finset.sup_le
    intro k _
    exact binary_len k
  have := right_phase (n := n) (longest n - 1) [true] Finset.univ (by simp; omega)
    (fun k _ => binary_head k)
  exact win_mono_le (by omega) _ this

theorem upper_win {n : ℕ} (hn : 1 ≤ n) : win (4 * n.log2 + 9) (initial n) = true := by
  have := det_win (2 * n.log2 + 4) Finset.univ ∅ (by simpa using det_bound hn)
  have e : 2 * (2 * n.log2 + 4) + 1 = 4 * n.log2 + 9 := by omega
  rw [e] at this
  exact this

theorem upper_exact {n : ℕ} (hn : 1 ≤ n) : exactWin (4 * n.log2 + 9) (initial n) = true := by
  have := det_exact (2 * n.log2 + 4) Finset.univ ∅ (by simpa using det_bound hn)
  have e : 2 * (2 * n.log2 + 4) + 1 = 4 * n.log2 + 9 := by omega
  rw [e] at this
  exact this

theorem d2 : win 1 (⟨∅, Finset.univ⟩ : State 2) = true := by decide +kernel
theorem d3 : win 2 (⟨∅, Finset.univ⟩ : State 3) = true := by decide +kernel
theorem d4 : win 2 (⟨∅, Finset.univ⟩ : State 4) = true := by decide +kernel
theorem d5 : win 3 (⟨∅, Finset.univ⟩ : State 5) = true := by decide +kernel
theorem d6 : win 4 (⟨∅, Finset.univ⟩ : State 6) = true := by decide +kernel

/-- Variant of `win` searching only a given list of query words. -/
def winR {n : ℕ} (qs : List Word) : ℕ → State n → Bool
  | 0, S => decide ((viable S).card ≤ 1)
  | h + 1, S => decide ((viable S).card ≤ 1) ||
      qs.any (fun q => winR qs h (step S q true) && winR qs h (step S q false))

theorem win_eq_winR {n : ℕ} (qs : List Word) (hsub : ∀ q ∈ qs, q ∈ queries n)
    (hcov : ∀ q ∈ queries n, ∃ r ∈ qs, ∀ k : Candidate n, truth r k = truth q k) :
    ∀ (h : ℕ) (S : State n), win h S = winR qs h S := by
  intro h
  induction h with
  | zero => intro S; rfl
  | succ h ih =>
    intro S
    simp only [win, winR]
    congr 1
    apply Bool.eq_iff_iff.2
    simp only [decide_eq_true_eq, List.any_eq_true, Bool.and_eq_true]
    constructor
    · rintro ⟨q, hq, h1, h2⟩
      obtain ⟨r, hr, hrq⟩ := hcov q hq
      refine ⟨r, hr, ?_, ?_⟩
      · rw [← ih, step_congr S q r true hrq]; exact h1
      · rw [← ih, step_congr S q r false hrq]; exact h2
    · rintro ⟨r, hr, h1, h2⟩
      refine ⟨r, hsub r hr, ?_, ?_⟩
      · rw [ih]; exact h1
      · rw [ih]; exact h2

theorem reps_sub3 : ∀ q ∈ ([[], [false], [false, false], [true, true], [false, true]] : List Word),
    q ∈ queries 3 := by decide +kernel

theorem reps_cov3 : ∀ q ∈ queries 3, ∃ r ∈ ([[], [false], [false, false], [true, true],
    [false, true]] : List Word), ∀ k : Candidate 3, truth r k = truth q k := by decide +kernel

theorem reps_sub4 : ∀ q ∈ ([[], [false], [false, false], [true, true], [false, true]] : List Word),
    q ∈ queries 4 := by decide +kernel

theorem reps_cov4 : ∀ q ∈ queries 4, ∃ r ∈ ([[], [false], [false, false], [true, true],
    [false, true]] : List Word), ∀ k : Candidate 4, truth r k = truth q k := by decide +kernel

theorem l3 : win 4 (initial 3) = false := by
  rw [win_eq_winR _ reps_sub3 reps_cov3]
  decide +kernel

theorem l4 : win 4 (initial 4) = false := by
  rw [win_eq_winR _ reps_sub4 reps_cov4]
  decide +kernel

theorem win_two_n (n d : ℕ) (hd : win d (⟨∅, Finset.univ⟩ : State n) = true) :
    win (2 * d + 1) (initial n) = true := by
  have := det_win d Finset.univ ∅ (by simpa using hd)
  exact this

theorem pow_aux : ∀ l, 3 ≤ l → 4 * l + 12 ≤ 3 * 2 ^ l := by
  intro l hl
  induction l, hl using Nat.le_induction with
  | base => decide
  | succ l hl ih => rw [pow_succ]; omega

theorem log2_ge_two {n : ℕ} (hn : 4 ≤ n) : 2 ≤ n.log2 := by
  have hl : n < 2 ^ (n.log2 + 1) := Nat.lt_log2_self
  by_contra hcon
  have : 2 ^ (n.log2 + 1) ≤ 2 ^ 2 := Nat.pow_le_pow_right (by omega) (by omega)
  omega

theorem exists_win (n : ℕ) : ∃ h, h ≤ 3 * (n - 1) ∧ win h (initial n) = true := by
  by_cases h1 : n ≤ 1
  · exact ⟨0, by omega, win_of_card _ _ (by simp [viable, initial]; omega)⟩
  by_cases h6 : n ≤ 6
  · have h2 : 2 ≤ n := by omega
    obtain rfl | rfl | rfl | rfl | rfl : n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 := by omega
    · exact ⟨3, by omega, win_two_n 2 1 d2⟩
    · exact ⟨5, by omega, win_two_n 3 2 d3⟩
    · exact ⟨5, by omega, win_two_n 4 2 d4⟩
    · exact ⟨7, by omega, win_two_n 5 3 d5⟩
    · exact ⟨9, by omega, win_two_n 6 4 d6⟩
  · refine ⟨4 * n.log2 + 9, ?_, upper_win (by omega)⟩
    have hl : n < 2 ^ (n.log2 + 1) := Nat.lt_log2_self
    have hp : 2 ^ n.log2 ≤ n := Nat.log2_self_le (by omega)
    by_cases hl3 : 3 ≤ n.log2
    · have := pow_aux _ hl3
      generalize 2 ^ n.log2 = P at *
      omega
    · have : 2 ^ (n.log2 + 1) ≤ 2 ^ 3 := Nat.pow_le_pow_right (by omega) (by omega)
      omega

theorem optimal_spec (n : ℕ) :
    (∀ h, optimal n ≤ h ↔ win h (initial n) = true) ∧ win (optimal n) (initial n) = true ∧
      optimal n ≤ 3 * (n - 1) := by
  obtain ⟨h0, hh0, hw0⟩ := exists_win n
  have hne : ((Finset.range (3 * (n - 1) + 1)).filter
      (fun h => win h (initial n) = true)).Nonempty :=
    ⟨h0, by simp only [Finset.mem_filter, Finset.mem_range]; exact ⟨by omega, hw0⟩⟩
  have hopt : optimal n = ((Finset.range (3 * (n - 1) + 1)).filter
      (fun h => win h (initial n) = true)).min' hne := by
    unfold optimal
    simp only []
    rw [dif_pos hne]
  have hmem := Finset.min'_mem _ hne
  rw [← hopt] at hmem
  simp only [Finset.mem_filter, Finset.mem_range] at hmem
  have hle : ∀ h, h ≤ 3 * (n - 1) → win h (initial n) = true → optimal n ≤ h := by
    intro h hh hw
    rw [hopt]
    apply Finset.min'_le
    simp only [Finset.mem_filter, Finset.mem_range]
    exact ⟨by omega, hw⟩
  refine ⟨fun h => ⟨fun hh => win_mono_le hh _ hmem.2, fun hw => ?_⟩, hmem.2, by omega⟩
  by_cases hh : h ≤ 3 * (n - 1)
  · exact hle h hh hw
  · omega

theorem optimal_le_bound (n : ℕ) : optimal n ≤ 4 * n.log2 + 9 := by
  obtain ⟨hiff, hwin, hle⟩ := optimal_spec n
  by_cases h7 : 7 ≤ n
  · exact (hiff _).2 (upper_win (by omega))
  · by_cases h4 : 4 ≤ n
    · have := log2_ge_two h4
      omega
    · omega

theorem exactOptimal_spec (n : ℕ) :
    0 < exactOptimal n ∧ exactOptimal n ≤ 4 * n.log2 + 9 ∧
      exactWin (exactOptimal n) (initial n) = true ∧
      ∀ h, 0 < h → exactWin h (initial n) = true → exactOptimal n ≤ h := by
  have hex : ∃ h, 0 < h ∧ h ≤ 4 * n.log2 + 9 ∧ exactWin h (initial n) = true := by
    by_cases hn : 1 ≤ n
    · exact ⟨_, by omega, le_refl _, upper_exact hn⟩
    · have : n = 0 := by omega
      subst this
      exact ⟨1, by omega, by omega, exactWin_of_card _ _ (by simp [viable, initial])⟩
  obtain ⟨h0, hp0, hb0, hw0⟩ := hex
  have hne : ((Finset.range (4 * n.log2 + 9 + 1)).filter
      (fun h => 0 < h ∧ exactWin h (initial n) = true)).Nonempty :=
    ⟨h0, by simp only [Finset.mem_filter, Finset.mem_range]; exact ⟨by omega, hp0, hw0⟩⟩
  have hopt : exactOptimal n = ((Finset.range (4 * n.log2 + 9 + 1)).filter
      (fun h => 0 < h ∧ exactWin h (initial n) = true)).min' hne := by
    unfold exactOptimal
    simp only []
    rw [dif_pos hne]
  have hmem := Finset.min'_mem _ hne
  rw [← hopt] at hmem
  simp only [Finset.mem_filter, Finset.mem_range] at hmem
  refine ⟨hmem.2.1, by omega, hmem.2.2, fun h hh hw => ?_⟩
  by_cases hb : h ≤ 4 * n.log2 + 9
  · rw [hopt]
    apply Finset.min'_le
    simp only [Finset.mem_filter, Finset.mem_range]
    exact ⟨by omega, hh, hw⟩
  · omega

theorem OMA.solution : type_of% @OMA.S_mo_339662.main := by
  refine ⟨fun n h S => ⟨win_iff_tree h S, fun hc hw => part2_win h S hc hw,
      fun q hw => part3_win h S q hw⟩,
    fun n h S => ⟨exactWin_iff_tree h S, fun hw => part2_exact h S hw,
      fun q hw => part3_exact h S q hw⟩,
    fun n => ?_, ?_⟩
  · obtain ⟨hiff, hwin, hle⟩ := optimal_spec n
    obtain ⟨e1, e2, e3, e4⟩ := exactOptimal_spec n
    refine ⟨fun h => (hiff h).trans (win_iff_tree h _), ?_, optimal_le_bound n, e1, e2, e3, e4⟩
    have := volume (optimal n) (initial n) (by simp [initial]) hwin
    simpa [initial] using this
  · have w3 : win 5 (initial 3) = true := win_two_n 3 2 d3
    have w4 : win 5 (initial 4) = true := win_two_n 4 2 d4
    constructor
    · obtain ⟨hiff, _, _⟩ := optimal_spec 3
      have a1 := (hiff 5).2 w3
      have a2 : ¬ optimal 3 ≤ 4 := fun h => by
        have := (hiff 4).1 h
        rw [l3] at this; exact absurd this (by simp)
      omega
    · obtain ⟨hiff, _, _⟩ := optimal_spec 4
      have a1 := (hiff 5).2 w4
      have a2 : ¬ optimal 4 ≤ 4 := fun h => by
        have := (hiff 4).1 h
        rw [l4] at this; exact absurd this (by simp)
      omega
