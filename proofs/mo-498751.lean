import OMAStatements.S_mo_498751

namespace OMA.S_mo_498751

def fd (m : ℕ) : ℕ := min m (991 - m)

lemma gap_eq (b : ℕ) (hb : 4 ≤ b) : gap b = fd (827 * b % 991) := by
  have h1 : 1 < b := by omega
  unfold gap fd
  rw [dif_pos h1]
  apply le_antisymm
  · refine (Finset.inf'_le _ (b := (827 * b + 495) / 991) ?_).trans ?_
    · rw [Finset.mem_Ico]; omega
    · by_cases hm : 827 * b % 991 ≤ 495
      · have hd : (827 * b + 495) / 991 = 827 * b / 991 := by omega
        omega
      · have hd : (827 * b + 495) / 991 = 827 * b / 991 + 1 := by omega
        omega
  · apply Finset.le_inf'
    intro a ha
    rw [Finset.mem_Ico] at ha
    rcases (by omega : a ≤ 827 * b / 991 ∨ 827 * b / 991 + 1 ≤ a) with h | h
    · omega
    · omega

lemma err_eq (b : ℕ) (hb : 4 ≤ b) : err b = (fd (827 * b % 991) : ℝ) / (991 * (b : ℝ)) := by
  unfold err; rw [gap_eq b hb]

lemma lt_iff (x y gx gy : ℕ) (hx : 0 < x) (hy : 0 < y) :
    (gx : ℝ) / (991 * (x : ℝ)) < (gy : ℝ) / (991 * (y : ℝ)) ↔ gx * y < gy * x := by
  have hx' : (0 : ℝ) < x := by exact_mod_cast hx
  have hy' : (0 : ℝ) < y := by exact_mod_cast hy
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  constructor
  · intro h
    have : ((gx * y : ℕ) : ℝ) < ((gy * x : ℕ) : ℝ) := by
      push_cast
      nlinarith
    exact_mod_cast this
  · intro h
    have : ((gx * y : ℕ) : ℝ) < ((gy * x : ℕ) : ℝ) := by exact_mod_cast h
    push_cast at this
    nlinarith

lemma round_small (m : ℕ) (hm : m < 991) :
    round ((m : ℝ) / 991) = if m ≤ 495 then 0 else 1 := by
  rw [round_eq]
  split_ifs with h
  · rw [Int.floor_eq_iff]
    have : (m : ℝ) ≤ 495 := by exact_mod_cast h
    constructor <;> push_cast <;> linarith
  · rw [Int.floor_eq_iff]
    have : (496 : ℝ) ≤ m := by exact_mod_cast (by omega : 496 ≤ m)
    have : (m : ℝ) ≤ 990 := by exact_mod_cast (by omega : m ≤ 990)
    constructor <;> push_cast <;> linarith

lemma norm_small (m : ℕ) (hm : m < 991) :
    ‖(((m : ℝ) / 991 : ℝ) : UnitAddCircle)‖ = (fd m : ℝ) / 991 := by
  rw [UnitAddCircle.norm_eq, round_small m hm]
  unfold fd
  split_ifs with h
  · have : min m (991 - m) = m := by omega
    rw [this]
    simp
    positivity
  · have : min m (991 - m) = 991 - m := by omega
    rw [this]
    have : (m : ℝ) ≤ 990 := by exact_mod_cast (by omega : m ≤ 990)
    rw [Nat.cast_sub (by omega)]
    simp
    rw [abs_of_nonpos (by linarith)]
    ring

lemma norm_branch (b : ℕ) :
    ‖(((5 * ((b % 6 : ℕ) : ℝ) / 6 + 7 * (b : ℝ) / (6 * 991) : ℝ)) : UnitAddCircle)‖
      = (fd (827 * b % 991) : ℝ) / 991 := by
  have hb6 : (b : ℝ) = 6 * ((b / 6 : ℕ) : ℝ) + ((b % 6 : ℕ) : ℝ) := by
    exact_mod_cast (Nat.div_add_mod b 6).symm
  have h827 : (827 * b : ℝ) = 991 * ((827 * b / 991 : ℕ) : ℝ) + ((827 * b % 991 : ℕ) : ℝ) := by
    exact_mod_cast (Nat.div_add_mod (827 * b) 991).symm
  have hlt : 827 * b % 991 < 991 := Nat.mod_lt _ (by norm_num)
  have key : (5 * ((b % 6 : ℕ) : ℝ) / 6 + 7 * (b : ℝ) / (6 * 991) : ℝ)
      = ((827 * b % 991 : ℕ) : ℝ) / 991
        + (((827 * b / 991 : ℕ) : ℤ) - 5 * ((b / 6 : ℕ) : ℤ) : ℤ) := by
    have : (5 * ((b % 6 : ℕ) : ℝ) / 6 + 7 * (b : ℝ) / (6 * 991) : ℝ)
        = 827 * (b : ℝ) / 991 - 5 * ((b / 6 : ℕ) : ℝ) := by
      field_simp
      rw [hb6]
      ring
    rw [this]
    generalize (827 * b / 991 : ℕ) = q at h827 ⊢
    generalize (827 * b % 991 : ℕ) = m at h827 ⊢
    generalize (b / 6 : ℕ) = k at hb6 ⊢
    push_cast
    have h827' : (827 * (b:ℝ)) = 991 * q + m := h827
    have : (827 * (b : ℝ)) / 991 = q + m / 991 := by
      rw [h827']; field_simp
    rw [this]; ring
  rw [key]
  rw [UnitAddCircle.norm_eq, round_add_intCast, round_small _ hlt]
  have := norm_small _ hlt
  rw [UnitAddCircle.norm_eq, round_small _ hlt] at this
  rw [← this]
  push_cast
  congr 1
  ring

lemma err_branch (b : ℕ) (hb : 2 ≤ b) :
    err b = branch ⟨b % 6, Nat.mod_lt _ (by decide)⟩ b := by
  unfold branch
  simp only []
  rw [norm_branch b]
  have hb0 : (0 : ℝ) < b := by exact_mod_cast (by omega : 0 < b)
  rcases (by omega : b = 2 ∨ b = 3 ∨ 4 ≤ b) with h | h | h
  · subst h
    have g : gap 2 = 663 := by decide
    unfold err; rw [g]
    have : fd (827 * 2 % 991) = 328 := by decide
    rw [this]
    norm_num
  · subst h
    have g : gap 3 = 499 := by decide
    unfold err; rw [g]
    have : fd (827 * 3 % 991) = 492 := by decide
    rw [this]
    norm_num
  · rw [err_eq b h]
    have hn : 0 ≤ (fd (827 * b % 991) : ℝ) / 991 := by positivity
    rcases (by omega : b ≤ 6 ∨ 7 ≤ b) with h6 | h7
    · interval_cases b
      · have : fd (827 * 4 % 991) = 335 := by decide
        rw [this]; push_cast; rw [max_eq_left (by norm_num)]; field_simp
      · have : fd (827 * 5 % 991) = 171 := by decide
        rw [this]; push_cast; rw [max_eq_left (by norm_num)]; field_simp
      · have : fd (827 * 6 % 991) = 7 := by decide
        rw [this]; push_cast; rw [max_eq_left (by norm_num)]; field_simp
    · rw [max_eq_left]
      · field_simp
      · have : (7 : ℝ) ≤ b := by exact_mod_cast h7
        have : 1 - 164 * (b : ℝ) / 991 ≤ 0 := by
          rw [sub_nonpos, le_div_iff₀ (by norm_num)]; linarith
        linarith

lemma core (c u gm gp : ℕ) (hc : 4 ≤ c)
    (H1 : gp ≤ u + 7 ∧ gm ≤ u + 7)
    (H2 : 7 ≤ u → gm + 7 = u ∨ gp + 7 = u)
    (H3 : u ≤ 6 → (gp = u + 7 ∧ gm + u = 7) ∨ (gm = u + 7 ∧ gp + u = 7))
    (H4 : u ≤ 6 → 74 ≤ c) :
    (u * c < gm * (c + 6) ∧ u * (c + 12) < gp * (c + 6)) ↔ u ≤ 3 := by
  by_cases hu : 7 ≤ u
  · have : ¬ (u * c < gm * (c + 6) ∧ u * (c + 12) < gp * (c + 6)) := by
      rintro ⟨h1, h2⟩
      have g1 := Nat.mul_le_mul_right (c + 6) H1.1
      have g2 := Nat.mul_le_mul_right (c + 6) H1.2
      rcases H2 hu with h | h
      · obtain ⟨k, rfl⟩ : ∃ k, u = gm + 7 := ⟨gm, by omega⟩
        nlinarith
      · obtain ⟨k, rfl⟩ : ∃ k, u = gp + 7 := ⟨gp, by omega⟩
        nlinarith
    constructor
    · intro h; exact absurd h this
    · intro h; omega
  · have h6 : u ≤ 6 := by omega
    have hc' := H4 h6
    have h3 := H3 h6
    obtain ⟨v, rfl⟩ : ∃ v, c = v + 74 := ⟨c - 74, by omega⟩
    rcases h3 with ⟨h, h'⟩ | ⟨h, h'⟩
    · obtain rfl : gm = 7 - u := by omega
      subst h
      clear H1 H2 H3 H4 hc hc' h'
      interval_cases u <;> simp only [Nat.reduceSub, Nat.reduceAdd] <;> omega
    · obtain rfl : gp = 7 - u := by omega
      subst h
      clear H1 H2 H3 H4 hc hc' h'
      interval_cases u <;> simp only [Nat.reduceSub, Nat.reduceAdd] <;> omega

lemma small_check : ∀ b < 80, 10 ≤ b → 7 ≤ fd (827 * b % 991) := by
  decide +kernel

lemma list_iff : ∀ c < 991,
    (c ∈ ([0,139,284,423,568,707,852] : List ℕ)) ↔ fd (827 * c % 991) ≤ 3 := by
  decide +kernel

lemma res : ∀ m < 991,
    (fd ((m + 7) % 991) ≤ fd m + 7 ∧ fd ((m + 984) % 991) ≤ fd m + 7) ∧
    (7 ≤ fd m → fd ((m + 984) % 991) + 7 = fd m ∨ fd ((m + 7) % 991) + 7 = fd m) ∧
    (fd m ≤ 6 → (fd ((m + 7) % 991) = fd m + 7 ∧ fd ((m + 984) % 991) + fd m = 7) ∨
      (fd ((m + 984) % 991) = fd m + 7 ∧ fd ((m + 7) % 991) + fd m = 7)) := by
  decide +kernel

lemma loc_big (c : ℕ) (hc : 4 ≤ c) :
    localMinimum (c + 6) ↔ (c + 6) % 991 ∈ ([0,139,284,423,568,707,852] : List ℕ) := by
  unfold localMinimum
  have e1 : c + 6 - 6 = c := by omega
  have e2 : c + 6 + 6 = c + 12 := by omega
  rw [e1, e2, err_eq (c+6) (by omega), err_eq c hc, err_eq (c+12) (by omega),
    lt_iff _ _ _ _ (by omega) (by omega), lt_iff _ _ _ _ (by omega) (by omega)]
  have hl := list_iff ((c + 6) % 991) (Nat.mod_lt _ (by norm_num))
  have hm : 827 * ((c + 6) % 991) % 991 = 827 * (c + 6) % 991 := by omega
  rw [hm] at hl
  rw [hl]
  have hr := res (827 * (c + 6) % 991) (Nat.mod_lt _ (by norm_num))
  have hp : (827 * (c + 6) % 991 + 7) % 991 = 827 * (c + 12) % 991 := by omega
  have hq : (827 * (c + 6) % 991 + 984) % 991 = 827 * c % 991 := by omega
  rw [hp, hq] at hr
  refine core c (fd (827 * (c + 6) % 991)) (fd (827 * c % 991)) (fd (827 * (c + 12) % 991))
    hc hr.1 hr.2.1 hr.2.2 ?_
  intro h
  by_contra hlt
  have := small_check (c + 6) (by omega) (by omega)
  omega

lemma loc_main (b : ℕ) (hb : 8 ≤ b) :
    localMinimum b ↔ b % 991 ∈ ([0,139,284,423,568,707,852] : List ℕ) := by
  rcases (by omega : b = 8 ∨ b = 9 ∨ 10 ≤ b) with h | h | h
  · subst h
    constructor
    · intro hl
      have h2 := hl.2
      rw [err_eq 8 (by norm_num), err_eq (8 + 6) (by norm_num),
        lt_iff _ _ _ _ (by norm_num) (by norm_num)] at h2
      revert h2; decide
    · intro h; exact absurd h (by decide)
  · subst h
    constructor
    · intro hl
      have h2 := hl.2
      rw [err_eq 9 (by norm_num), err_eq (9 + 6) (by norm_num),
        lt_iff _ _ _ _ (by norm_num) (by norm_num)] at h2
      revert h2; decide
    · intro h; exact absurd h (by decide)
  · obtain ⟨c, rfl⟩ : ∃ c, b = c + 6 := ⟨b - 6, by omega⟩
    exact loc_big c (by omega)

lemma cont (r : Fin 6) : ContinuousOn (branch r) (Set.Ioi 0) := by
  unfold branch
  apply ContinuousOn.div
  · apply Continuous.continuousOn
    apply Continuous.max
    · exact continuous_norm.comp (AddCircle.continuous_mk' 1 |>.comp (by fun_prop))
    · fun_prop
  · exact continuousOn_id
  · intro x hx
    exact ne_of_gt hx

theorem main_proof : type_of% @main := by
  refine ⟨cont, fun b hb => err_branch b hb, ?_⟩
  intro b hb
  exact loc_main b hb

end OMA.S_mo_498751

theorem OMA.solution : type_of% @OMA.S_mo_498751.main := by
  exact OMA.S_mo_498751.main_proof
