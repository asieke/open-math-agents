import OMAStatements.S_mo_237441

open OMA.S_mo_237441

lemma sq_count (d : ℕ) :
    (Finset.univ.filter (fun x : Fin (d+2) × Fin (d+2) × Fin (d+2) × Fin (d+2) =>
      x.1 ≠ x.2.2.1 ∧ x.1 ≠ x.2.2.2 ∧ x.2.1 ≠ x.2.2.1 ∧ x.2.1 ≠ x.2.2.2)).card
    = (d+2)*(d+1)^2 + (d+2)*(d+1)*d^2 := by
  rw [Finset.card_filter]
  simp only [Fintype.sum_prod_type]
  have key : ∀ a b : Fin (d+2), (∑ c : Fin (d+2), ∑ e : Fin (d+2),
      (if a ≠ c ∧ a ≠ e ∧ b ≠ c ∧ b ≠ e then 1 else 0)) =
      if a = b then (d+1)^2 else d^2 := by
    intro a b
    have h1 : ∀ c e : Fin (d+2), (if a ≠ c ∧ a ≠ e ∧ b ≠ c ∧ b ≠ e then 1 else 0) =
        (if a ≠ c ∧ b ≠ c then 1 else 0) * (if a ≠ e ∧ b ≠ e then 1 else 0) := by
      intro c e
      split_ifs <;> first | rfl | (exfalso; tauto)
    simp_rw [h1]
    rw [← Finset.sum_mul_sum, ← sq]
    have h2 : (∑ c : Fin (d+2), (if a ≠ c ∧ b ≠ c then 1 else 0)) = (({a, b} : Finset (Fin (d+2)))ᶜ).card := by
      rw [← Finset.card_filter]
      congr 1
      ext c; simp; tauto
    rw [h2, Finset.card_compl]
    by_cases hab : a = b
    · subst hab; simp
    · simp [hab, Finset.card_pair hab]
  simp_rw [key]
  simp [Finset.sum_ite, Finset.filter_eq, Finset.filter_ne]
  ring

lemma P_count (n : ℕ) : (∑ c : Fin n, ∑ e : Fin n, if c < e then 1 else 0) = n.choose 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [Fin.sum_univ_succ, Fin.succ_lt_succ_iff, Fin.succ_pos, not_lt_zero]
    simp [-Finset.sum_boole, ih, Nat.choose_succ_succ]

lemma R_count (n : ℕ) : (∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n, ∑ e : Fin n,
    if a < b ∧ c < e ∧ a < c then 1 else 0) = 2 * n.choose 3 + 3 * n.choose 4 := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [Fin.sum_univ_succ, Fin.succ_lt_succ_iff, Fin.succ_pos, not_lt_zero]
    simp [-Finset.sum_boole, ih, P_count, Nat.choose_succ_succ]
    rcases n with _ | _ | k
    · simp
    · simp [Nat.choose]
    · have h := Nat.choose_succ_right_eq (k+2) 2
      simp only [Nat.add_sub_cancel] at h
      nlinarith

def tupEquiv (T : Type) : (Fin 4 → T) ≃ T × T × T × T where
  toFun f := (f 0, f 1, f 2, f 3)
  invFun x := ![x.1, x.2.1, x.2.2.1, x.2.2.2]
  left_inv f := by funext i; fin_cases i <;> rfl
  right_inv x := rfl

lemma sq_fiber (T : Type) [Fintype T] (d : ℕ) (hT : Fintype.card T = d + 2) :
    Nat.card {f : Fin 4 → T // f 0 ≠ f 2 ∧ f 0 ≠ f 3 ∧ f 1 ≠ f 2 ∧ f 1 ≠ f 3}
      = (d+2)*(d+1)^2 + (d+2)*(d+1)*d^2 := by
  let e : T ≃ Fin (d+2) := Fintype.equivFinOfCardEq hT
  let E : (Fin 4 → T) ≃ Fin (d+2) × Fin (d+2) × Fin (d+2) × Fin (d+2) :=
    (Equiv.arrowCongr (Equiv.refl _) e).trans (tupEquiv _)
  have h : ∀ f : Fin 4 → T, (f 0 ≠ f 2 ∧ f 0 ≠ f 3 ∧ f 1 ≠ f 2 ∧ f 1 ≠ f 3) ↔
      (e (f 0) ≠ e (f 2) ∧ e (f 0) ≠ e (f 3) ∧ e (f 1) ≠ e (f 2) ∧ e (f 1) ≠ e (f 3)) := by
    intro f
    simp [e.injective.ne_iff]
  rw [Nat.card_congr (Equiv.subtypeEquiv E (q := fun x : Fin (d+2) × Fin (d+2) × Fin (d+2) × Fin (d+2) =>
      x.1 ≠ x.2.2.1 ∧ x.1 ≠ x.2.2.2 ∧ x.2.1 ≠ x.2.2.1 ∧ x.2.1 ≠ x.2.2.2) (fun f => h f)),
    Nat.card_eq_fintype_card, Fintype.card_subtype]
  exact sq_count d

lemma rd_fiber (T : Type) [Fintype T] (g : T → ℕ) (hg : Function.Injective g) (d : ℕ)
    (hT : Fintype.card T = d + 2) :
    Nat.card {f : Fin 4 → T // g (f 0) < g (f 1) ∧ g (f 2) < g (f 3) ∧ g (f 0) < g (f 2)}
      = 2 * (d+2).choose 3 + 3 * (d+2).choose 4 := by
  letI : LinearOrder T := LinearOrder.lift' g hg
  let e : T ≃o Fin (d+2) := (Fintype.orderIsoFinOfCardEq T hT).symm
  let E : (Fin 4 → T) ≃ Fin (d+2) × Fin (d+2) × Fin (d+2) × Fin (d+2) :=
    (Equiv.arrowCongr (Equiv.refl _) e.toEquiv).trans (tupEquiv _)
  have h : ∀ f : Fin 4 → T, (g (f 0) < g (f 1) ∧ g (f 2) < g (f 3) ∧ g (f 0) < g (f 2)) ↔
      (e (f 0) < e (f 1) ∧ e (f 2) < e (f 3) ∧ e (f 0) < e (f 2)) := by
    intro f
    have hl : ∀ x y : T, g x < g y ↔ e x < e y := fun x y => e.lt_iff_lt.symm
    simp only [hl]
  rw [Nat.card_congr (Equiv.subtypeEquiv E (q := fun x : Fin (d+2) × Fin (d+2) × Fin (d+2) × Fin (d+2) =>
      x.1 < x.2.1 ∧ x.2.2.1 < x.2.2.2 ∧ x.1 < x.2.2.1) (fun f => h f)),
    Nat.card_eq_fintype_card, Fintype.card_subtype,
    Finset.card_filter]
  simp only [Fintype.sum_prod_type]
  exact R_count (d+2)

lemma lc_card {m : ℕ} (d : ℕ) (S : Finset (Fin m)) (hS : S.card = d + 2) :
    Fintype.card (LocalCircuit d S) = d + 2 := by
  rw [Fintype.card_of_subtype (S.powersetCard (d+1)) (by intro U; simp [Finset.mem_powersetCard]),
    Finset.card_powersetCard, hS]
  exact Nat.choose_succ_self_right (d+1)

lemma supp_card (m d : ℕ) : Fintype.card (Support m d) = m.choose (d+2) := by
  simp

lemma choose_id (d : ℕ) : 2*(d+2).choose 2 + 12*(d+2).choose 3 + 24*(d+2).choose 4 =
    (d+2)*(d+1)^2 + (d+2)*(d+1)*d^2 := by
  rcases Nat.lt_or_ge d 2 with hd | hd
  · interval_cases d <;> simp [Nat.choose]
  · obtain ⟨k, hk⟩ : ∃ k, d = k + 2 := ⟨d - 2, by omega⟩
    subst hk
    have h1 := Nat.choose_succ_right_eq (k+2+2) 1
    have h2 := Nat.choose_succ_right_eq (k+2+2) 2
    have h3 := Nat.choose_succ_right_eq (k+2+2) 3
    rw [show k+2+2-1 = k+3 by omega, Nat.choose_one_right] at h1
    rw [show k+2+2-2 = k+2 by omega] at h2
    rw [show k+2+2-3 = k+1 by omega] at h3
    zify at h1 h2 h3 ⊢
    push_cast at h1 h2 h3 ⊢
    linear_combination 6*h3 + 2*((k:ℤ)+3)*h2 + ((k:ℤ)^2+5*k+7)*h1

theorem OMA.solution : type_of% @OMA.S_mo_237441.main := by
  intro m d _ key hkey
  constructor
  · show Nat.card (Σ S : Support m d, _) = _
    rw [Nat.card_sigma]
    have : ∀ S : Support m d, Nat.card {f : Fin 4 → LocalCircuit d S.val //
        f 0 ≠ f 2 ∧ f 0 ≠ f 3 ∧ f 1 ≠ f 2 ∧ f 1 ≠ f 3} =
        (d+2)*(d+1)^2 + (d+2)*(d+1)*d^2 :=
      fun S => sq_fiber _ d (lc_card d S.val S.property)
    rw [Finset.sum_congr rfl (fun S _ => this S), Finset.sum_const, Finset.card_univ,
      supp_card, smul_eq_mul, choose_id]
  · show Nat.card (Σ S : Support m d, _) = _
    rw [Nat.card_sigma]
    have : ∀ S : Support m d, Nat.card {f : Fin 4 → LocalCircuit d S.val //
        key (f 0).val < key (f 1).val ∧ key (f 2).val < key (f 3).val ∧
          key (f 0).val < key (f 2).val} =
        2 * (d+2).choose 3 + 3 * (d+2).choose 4 :=
      fun S => rd_fiber _ (fun U => key U.val)
        (fun x y hxy => Subtype.ext (hkey hxy)) d (lc_card d S.val S.property)
    rw [Finset.sum_congr rfl (fun S _ => this S), Finset.sum_const, Finset.card_univ,
      supp_card, smul_eq_mul]
