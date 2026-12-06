import OMAStatements.S_mo_343762

namespace OMA.Sol343762

open scoped unitInterval

/-- tent function supported on [0,1] with peak 1 at 1/2 -/
def T (x : ℝ) : ℝ := max 0 (1 - |2 * x - 1|)

lemma T_cont : Continuous T := by unfold T; fun_prop

lemma T_neg {x : ℝ} (h : x ≤ 0) : T x = 0 := by
  unfold T; rw [abs_of_nonpos (by linarith)]; exact max_eq_left (by linarith)

lemma T_up {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1/2) : T x = 2 * x := by
  unfold T; rw [abs_of_nonpos (by linarith)]; rw [max_eq_right (by linarith)]; ring

lemma T_down {x : ℝ} (h0 : 1/2 ≤ x) (h1 : x ≤ 1) : T x = 2 - 2 * x := by
  unfold T; rw [abs_of_nonneg (by linarith)]; rw [max_eq_right (by linarith)]; ring

lemma T_big {x : ℝ} (h : 1 ≤ x) : T x = 0 := by
  unfold T; rw [abs_of_nonneg (by linarith)]; exact max_eq_left (by linarith)

/-- tall, short, tall -/
def P (t : ℝ) : ℝ := 2 * T (3 * t) + T (3 * t - 1) + 2 * T (3 * t - 2)
/-- short, tall, tall -/
def Q (t : ℝ) : ℝ := T (3 * t) + 2 * T (3 * t - 1) + 2 * T (3 * t - 2)

lemma P_cont : Continuous P := by unfold P; have := T_cont; fun_prop
lemma Q_cont : Continuous Q := by unfold Q; have := T_cont; fun_prop

lemma P0 {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1/6) : P t = 0 + 12 * t := by
  unfold P; rw [T_up (by linarith) (by linarith), T_neg (by linarith), T_neg (by linarith)]; ring
lemma P1 {t : ℝ} (h0 : 1/6 ≤ t) (h1 : t ≤ 1/3) : P t = 4 + (-12) * t := by
  unfold P; rw [T_down (by linarith) (by linarith), T_neg (by linarith), T_neg (by linarith)]; ring
lemma P2 {t : ℝ} (h0 : 1/3 ≤ t) (h1 : t ≤ 1/2) : P t = -2 + 6 * t := by
  unfold P; rw [T_big (by linarith), T_up (by linarith) (by linarith), T_neg (by linarith)]; ring
lemma P3 {t : ℝ} (h0 : 1/2 ≤ t) (h1 : t ≤ 2/3) : P t = 4 + (-6) * t := by
  unfold P; rw [T_big (by linarith), T_down (by linarith) (by linarith), T_neg (by linarith)]; ring
lemma P4 {t : ℝ} (h0 : 2/3 ≤ t) (h1 : t ≤ 5/6) : P t = -8 + 12 * t := by
  unfold P; rw [T_big (by linarith), T_big (by linarith), T_up (by linarith) (by linarith)]; ring
lemma P5 {t : ℝ} (h0 : 5/6 ≤ t) (h1 : t ≤ 1) : P t = 12 + (-12) * t := by
  unfold P; rw [T_big (by linarith), T_big (by linarith), T_down (by linarith) (by linarith)]; ring

lemma Q0 {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1/6) : Q t = 0 + 6 * t := by
  unfold Q; rw [T_up (by linarith) (by linarith), T_neg (by linarith), T_neg (by linarith)]; ring
lemma Q1 {t : ℝ} (h0 : 1/6 ≤ t) (h1 : t ≤ 1/3) : Q t = 2 + (-6) * t := by
  unfold Q; rw [T_down (by linarith) (by linarith), T_neg (by linarith), T_neg (by linarith)]; ring
lemma Q2 {t : ℝ} (h0 : 1/3 ≤ t) (h1 : t ≤ 1/2) : Q t = -4 + 12 * t := by
  unfold Q; rw [T_big (by linarith), T_up (by linarith) (by linarith), T_neg (by linarith)]; ring
lemma Q3 {t : ℝ} (h0 : 1/2 ≤ t) (h1 : t ≤ 2/3) : Q t = 8 + (-12) * t := by
  unfold Q; rw [T_big (by linarith), T_down (by linarith) (by linarith), T_neg (by linarith)]; ring
lemma Q4 {t : ℝ} (h0 : 2/3 ≤ t) (h1 : t ≤ 5/6) : Q t = -8 + 12 * t := by
  unfold Q; rw [T_big (by linarith), T_big (by linarith), T_up (by linarith) (by linarith)]; ring
lemma Q5 {t : ℝ} (h0 : 5/6 ≤ t) (h1 : t ≤ 1) : Q t = 12 + (-12) * t := by
  unfold Q; rw [T_big (by linarith), T_big (by linarith), T_down (by linarith) (by linarith)]; ring

lemma P_bd {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) : 0 ≤ P t ∧ P t ≤ 2 := by
  rcases le_total t (1/6) with h | h
  · rw [P0 h0 h]; constructor <;> linarith
  rcases le_total t (1/3) with h' | h'
  · rw [P1 h h']; constructor <;> linarith
  rcases le_total t (1/2) with h'' | h''
  · rw [P2 h' h'']; constructor <;> linarith
  rcases le_total t (2/3) with h3 | h3
  · rw [P3 h'' h3]; constructor <;> linarith
  rcases le_total t (5/6) with h4 | h4
  · rw [P4 h3 h4]; constructor <;> linarith
  · rw [P5 h4 h1]; constructor <;> linarith

lemma Q_bd {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) : 0 ≤ Q t ∧ Q t ≤ 2 := by
  rcases le_total t (1/6) with h | h
  · rw [Q0 h0 h]; constructor <;> linarith
  rcases le_total t (1/3) with h' | h'
  · rw [Q1 h h']; constructor <;> linarith
  rcases le_total t (1/2) with h'' | h''
  · rw [Q2 h' h'']; constructor <;> linarith
  rcases le_total t (2/3) with h3 | h3
  · rw [Q3 h'' h3]; constructor <;> linarith
  rcases le_total t (5/6) with h4 | h4
  · rw [Q4 h3 h4]; constructor <;> linarith
  · rw [Q5 h4 h1]; constructor <;> linarith

lemma reg_piece {F : ℝ → ℝ} {u v α β : ℝ} (hβ : β ≠ 0) (hv1 : v ≤ 1)
    (hF : ∀ t : ℝ, u ≤ t → t ≤ v → F t = α + β * t)
    (a b : I) (hab : a < b) (hu : u ≤ (a : ℝ)) (hv : (a : ℝ) < v) :
    ∃ c ∈ Set.Icc a b, F c ≠ F a := by
  have hab' : (a : ℝ) < b := hab
  refine ⟨⟨min (b : ℝ) v, ⟨le_min b.2.1 (by linarith [a.2.1]), (min_le_right _ _).trans hv1⟩⟩,
    ⟨?_, ?_⟩, ?_⟩
  · show (a : ℝ) ≤ min (b : ℝ) v
    exact le_min hab'.le hv.le
  · show min (b : ℝ) v ≤ b
    exact min_le_left _ _
  · show F (min (b : ℝ) v) ≠ F a
    have hc1 : (a : ℝ) < min (b : ℝ) v := lt_min hab' hv
    rw [hF _ (by linarith) (min_le_right _ _), hF _ hu hv.le]
    intro h
    have : β * (min (b : ℝ) v - a) = 0 := by linarith
    rcases mul_eq_zero.mp this with h1 | h1
    · exact hβ h1
    · linarith

lemma P_reg : OMA.S_mo_343762.RegularPath (fun t : I => P t) := by
  intro a b hab
  have ha1 : (a : ℝ) < 1 := lt_of_lt_of_le hab b.2.2
  have ha0 : (0 : ℝ) ≤ a := a.2.1
  rcases lt_or_ge (a : ℝ) (1/6) with h | h
  · exact reg_piece (by norm_num) (by norm_num) (fun t h0 h1 => P0 h0 h1) a b hab ha0 h
  rcases lt_or_ge (a : ℝ) (1/3) with h' | h'
  · exact reg_piece (by norm_num) (by norm_num) (fun t h0 h1 => P1 h0 h1) a b hab h h'
  rcases lt_or_ge (a : ℝ) (1/2) with h'' | h''
  · exact reg_piece (by norm_num) (by norm_num) (fun t h0 h1 => P2 h0 h1) a b hab h' h''
  rcases lt_or_ge (a : ℝ) (2/3) with h3 | h3
  · exact reg_piece (by norm_num) (by norm_num) (fun t h0 h1 => P3 h0 h1) a b hab h'' h3
  rcases lt_or_ge (a : ℝ) (5/6) with h4 | h4
  · exact reg_piece (by norm_num) (by norm_num) (fun t h0 h1 => P4 h0 h1) a b hab h3 h4
  · exact reg_piece (by norm_num) (le_refl _) (fun t h0 h1 => P5 h0 h1) a b hab h4 ha1

lemma Q_reg : OMA.S_mo_343762.RegularPath (fun t : I => Q t) := by
  intro a b hab
  have ha1 : (a : ℝ) < 1 := lt_of_lt_of_le hab b.2.2
  have ha0 : (0 : ℝ) ≤ a := a.2.1
  rcases lt_or_ge (a : ℝ) (1/6) with h | h
  · exact reg_piece (by norm_num) (by norm_num) (fun t h0 h1 => Q0 h0 h1) a b hab ha0 h
  rcases lt_or_ge (a : ℝ) (1/3) with h' | h'
  · exact reg_piece (by norm_num) (by norm_num) (fun t h0 h1 => Q1 h0 h1) a b hab h h'
  rcases lt_or_ge (a : ℝ) (1/2) with h'' | h''
  · exact reg_piece (by norm_num) (by norm_num) (fun t h0 h1 => Q2 h0 h1) a b hab h' h''
  rcases lt_or_ge (a : ℝ) (2/3) with h3 | h3
  · exact reg_piece (by norm_num) (by norm_num) (fun t h0 h1 => Q3 h0 h1) a b hab h'' h3
  rcases lt_or_ge (a : ℝ) (5/6) with h4 | h4
  · exact reg_piece (by norm_num) (by norm_num) (fun t h0 h1 => Q4 h0 h1) a b hab h3 h4
  · exact reg_piece (by norm_num) (le_refl _) (fun t h0 h1 => Q5 h0 h1) a b hab h4 ha1

/-- swap the first two thirds -/
noncomputable def sw (t : I) : I :=
  if h : (t : ℝ) < 1/3 then ⟨t + 1/3, ⟨by linarith [t.2.1], by linarith⟩⟩
  else if h' : (t : ℝ) < 2/3 then ⟨t - 1/3, ⟨by linarith, by linarith⟩⟩
  else t

lemma sw_val (t : I) : ((sw t : I) : ℝ) =
    if (t : ℝ) < 1/3 then (t : ℝ) + 1/3 else if (t : ℝ) < 2/3 then (t : ℝ) - 1/3 else t := by
  unfold sw; split_ifs <;> rfl

lemma sw_inv : Function.Involutive sw := by
  intro t
  have := t.2.1
  have := t.2.2
  apply Subtype.ext
  rw [sw_val, sw_val]
  split_ifs <;> linarith

lemma sw_Q (t : I) : Q (sw t) = P t := by
  have h0 := t.2.1
  have h1 := t.2.2
  rw [sw_val]
  split_ifs with h h'
  · unfold P Q
    rw [T_neg (x := 3 * (t : ℝ) - 1) (by linarith), T_neg (x := 3 * (t : ℝ) - 2) (by linarith),
      T_big (x := 3 * ((t : ℝ) + 1/3)) (by linarith),
      T_neg (x := 3 * ((t : ℝ) + 1/3) - 2) (by linarith)]
    ring_nf
  · unfold P Q
    rw [T_big (x := 3 * (t : ℝ)) (by linarith), T_neg (x := 3 * (t : ℝ) - 2) (by linarith),
      T_neg (x := 3 * ((t : ℝ) - 1/3) - 1) (by linarith),
      T_neg (x := 3 * ((t : ℝ) - 1/3) - 2) (by linarith)]
    ring_nf
  · unfold P Q
    rw [T_big (x := 3 * (t : ℝ)) (by linarith), T_big (x := 3 * (t : ℝ) - 1) (by linarith)]
    ring

end OMA.Sol343762

open scoped unitInterval

open OMA.Sol343762 in
theorem OMA.solution : type_of% @OMA.S_mo_343762.main := by
  refine ⟨⟨fun t => P t, P_cont.comp continuous_subtype_val⟩,
    ⟨fun t => Q t, Q_cont.comp continuous_subtype_val⟩, P_reg, Q_reg, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · show P 0 = Q 0
    rw [P0 le_rfl (by norm_num), Q0 le_rfl (by norm_num)]; norm_num
  · show P 1 = Q 1
    rw [P5 (by norm_num) le_rfl, Q5 (by norm_num) le_rfl]
  · ext y
    constructor
    · rintro ⟨t, rfl⟩
      exact ⟨sw t, sw_Q t⟩
    · rintro ⟨s, rfl⟩
      refine ⟨sw s, ?_⟩
      show P (sw s) = Q s
      rw [← sw_Q, sw_inv s]
  · intro y
    refine ⟨Equiv.subtypeEquiv (Function.Involutive.toPerm sw sw_inv) ?_⟩
    intro t
    show P t = y ↔ Q (sw t) = y
    rw [sw_Q]
  · intro a b _
    have ha := P_bd a.2.1 a.2.2
    have hb := P_bd b.2.1 b.2.2
    refine ⟨⟨(P a + 4) / 12, ⟨by linarith, by linarith⟩⟩,
      ⟨(12 - P b) / 12, ⟨by linarith, by linarith⟩⟩, ?_, ?_, ?_⟩
    · show (P a + 4) / 12 < (12 - P b) / 12
      linarith
    · show Q ((P a + 4) / 12) = P a
      rw [Q2 (by linarith) (by linarith)]; ring
    · show Q ((12 - P b) / 12) = P b
      rw [Q5 (by linarith) (by linarith)]; ring
  · intro a b _
    have ha := Q_bd a.2.1 a.2.2
    have hb := Q_bd b.2.1 b.2.2
    refine ⟨⟨Q a / 12, ⟨by linarith, by linarith⟩⟩,
      ⟨(12 - Q b) / 12, ⟨by linarith, by linarith⟩⟩, ?_, ?_, ?_⟩
    · show Q a / 12 < (12 - Q b) / 12
      linarith
    · show P (Q a / 12) = Q a
      rw [P0 (by linarith) (by linarith)]; ring
    · show P ((12 - Q b) / 12) = Q b
      rw [P5 (by linarith) (by linarith)]; ring
  · rintro ⟨e, he, hpq⟩
    have hpq' : ∀ t : I, P t = Q (e t) := hpq
    let t3 : I := ⟨1/3, ⟨by norm_num, by norm_num⟩⟩
    let t' : I := e.symm t3
    have het' : e t' = t3 := e.apply_symm_apply t3
    -- p t' = 0
    have hpt : P t' = 0 := by
      rw [hpq', het']
      show Q (1/3) = 0
      rw [Q1 (by norm_num) (by norm_num)]; norm_num
    -- 0 < t'
    have hpos : (0 : ℝ) < t' := by
      have h1 : e (e.symm 0) < e t' := by
        rw [e.apply_symm_apply, het']
        show ((0 : I) : ℝ) < 1/3
        norm_num
      have h2 : e.symm 0 < t' := he.lt_iff_lt.mp h1
      exact lt_of_le_of_lt (e.symm 0).2.1 h2
    -- for r ≤ t', p r < 2
    have hlt : ∀ r : I, r ≤ t' → P r < 2 := by
      intro r hr
      rw [hpq']
      have : e r ≤ t3 := het' ▸ he.monotone hr
      have h3 : ((e r : I) : ℝ) ≤ 1/3 := this
      have h0 := (e r).2.1
      rcases le_total ((e r : I) : ℝ) (1/6) with h | h
      · rw [Q0 h0 h]; linarith
      · rw [Q1 h h3]; linarith
    rcases le_total ((t' : I) : ℝ) (1/6) with h | h
    · rw [P0 hpos.le h] at hpt; linarith
    · have := hlt ⟨1/6, ⟨by norm_num, by norm_num⟩⟩ h
      rw [P0 (by norm_num) le_rfl] at this
      norm_num at this
