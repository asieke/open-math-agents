import OMAStatements.S_mo_306904

namespace OMA.P306904
open Equiv Equiv.Perm OMA.S_mo_306904

lemma back_aux {n : ℕ} (σ : Perm (Fin n)) (p : Fin (n+1)) (y : Fin n) (k : ℕ) :
    (∀ x, ((decomposeFin.symm (p, σ)) ^ k) x.succ = y.succ → SameCycle σ x y) ∧
    (((decomposeFin.symm (p, σ)) ^ k) 0 = y.succ → ∃ q, p = Fin.succ q ∧ SameCycle σ q y) := by
  set τ := decomposeFin.symm (p, σ) with hτ
  induction k with
  | zero =>
    refine ⟨fun x hx => ?_, fun h => ?_⟩
    · simp only [pow_zero, Perm.one_apply] at hx
      rw [Fin.succ_inj.mp hx]
    · simp only [pow_zero, Perm.one_apply] at h
      exact absurd h.symm (Fin.succ_ne_zero y)
  | succ k ih =>
    refine ⟨fun x hx => ?_, fun h => ?_⟩
    · rw [pow_succ, Perm.mul_apply] at hx
      have h1 : τ x.succ = swap 0 p (σ x).succ := by
        rw [hτ, decomposeFin_symm_apply_succ]
      by_cases hp : (σ x).succ = p
      · rw [h1, ← hp, swap_apply_right] at hx
        obtain ⟨q, hq, hs⟩ := ih.2 hx
        rw [hq, Fin.succ_inj] at hp
        rw [← hp] at hs
        exact (sameCycle_apply_right.mpr (SameCycle.refl σ x)).trans hs
      · rw [h1, swap_apply_of_ne_of_ne (Fin.succ_ne_zero _) hp] at hx
        exact (sameCycle_apply_right.mpr (SameCycle.refl σ x)).trans (ih.1 _ hx)
    · rw [pow_succ, Perm.mul_apply] at h
      have h0 : τ 0 = p := by rw [hτ, decomposeFin_symm_apply_zero]
      rw [h0] at h
      cases p using Fin.cases with
      | zero => exact ih.2 h
      | succ q => exact ⟨q, rfl, ih.1 q h⟩

lemma fwd_step {n : ℕ} (σ : Perm (Fin n)) (p : Fin (n+1)) (x : Fin n) :
    SameCycle (decomposeFin.symm (p, σ)) x.succ (σ x).succ := by
  set τ := decomposeFin.symm (p, σ) with hτ
  have h1 : τ x.succ = swap 0 p (σ x).succ := by
    rw [hτ, decomposeFin_symm_apply_succ]
  have h0 : τ 0 = p := by rw [hτ, decomposeFin_symm_apply_zero]
  by_cases hp : (σ x).succ = p
  · rw [← hp, swap_apply_right] at h1
    have e : (σ x).succ = τ (τ x.succ) := by rw [h1, h0, hp]
    rw [e, sameCycle_apply_right, sameCycle_apply_right]
  · rw [swap_apply_of_ne_of_ne (Fin.succ_ne_zero _) hp] at h1
    rw [← h1, sameCycle_apply_right]

lemma sameCycle_succ_iff {n : ℕ} (σ : Perm (Fin n)) (p : Fin (n+1)) (x y : Fin n) :
    SameCycle (decomposeFin.symm (p, σ)) x.succ y.succ ↔ SameCycle σ x y := by
  constructor
  · intro h
    obtain ⟨k, hk⟩ := h.exists_nat_pow_eq
    exact (back_aux σ p y k).1 x hk
  · intro h
    obtain ⟨k, rfl⟩ := h.exists_nat_pow_eq
    clear h
    induction k with
    | zero => exact SameCycle.refl _ _
    | succ k ih =>
      refine ih.trans ?_
      rw [pow_succ', Perm.mul_apply]
      exact fwd_step σ p _

lemma card_cycles_decomp {n : ℕ} (σ : Perm (Fin n)) (p : Fin (n+1)) :
    Nat.card (Cycles (decomposeFin.symm (p, σ))) =
      Nat.card (Cycles σ) + if p = 0 then 1 else 0 := by
  set τ := decomposeFin.symm (p, σ) with hτ
  have h0 : τ 0 = p := by rw [hτ, decomposeFin_symm_apply_zero]
  let f : Cycles σ → Cycles τ := Quotient.map (Fin.succ) (fun x y h =>
    (sameCycle_succ_iff σ p x y).mpr h)
  have finj : Function.Injective f := by
    intro c d hcd
    induction c using Quotient.inductionOn
    induction d using Quotient.inductionOn
    exact Quotient.sound ((sameCycle_succ_iff σ p _ _).mp (Quotient.exact hcd))
  cases p using Fin.cases with
  | zero =>
    simp only [if_true]
    let g : Option (Cycles σ) → Cycles τ := fun o => o.elim (Quotient.mk _ 0) f
    have hg : Function.Bijective g := by
      constructor
      · intro o1 o2 h
        have key : ∀ c : Cycles σ, (Quotient.mk _ 0 : Cycles τ) ≠ f c := by
          intro c hc
          induction c using Quotient.inductionOn with
          | h x =>
          have := (Quotient.exact hc : SameCycle τ 0 x.succ).eq_of_left h0
          exact Fin.succ_ne_zero x this.symm
        cases o1 <;> cases o2
        · rfl
        · exact absurd h (key _)
        · exact absurd h.symm (key _)
        · exact congrArg some (finj h)
      · intro c
        induction c using Quotient.inductionOn with
        | h z =>
        cases z using Fin.cases with
        | zero => exact ⟨none, rfl⟩
        | succ x => exact ⟨some (Quotient.mk _ x), rfl⟩
    rw [← Nat.card_eq_of_bijective g hg, Finite.card_option]
  | succ q =>
    simp only [Fin.succ_ne_zero, if_false, add_zero]
    refine (Nat.card_eq_of_bijective f ⟨finj, ?_⟩).symm
    intro c
    induction c using Quotient.inductionOn with
    | h z =>
    cases z using Fin.cases with
    | zero =>
      refine ⟨Quotient.mk _ q, Quotient.sound ?_⟩
      show SameCycle τ q.succ 0
      rw [← h0]
      exact (sameCycle_apply_right.mpr (SameCycle.refl τ 0)).symm
    | succ x => exact ⟨Quotient.mk _ x, rfl⟩

lemma sum_cycles (z : ℝ) : ∀ n : ℕ,
    ∑ σ : Perm (Fin n), z ^ Nat.card (Cycles σ) = ∏ i : Fin n, (z + i.val)
  | 0 => by
    simp
  | n + 1 => by
    rw [← (decomposeFin (n := n)).symm.sum_comp, Fintype.sum_prod_type, Fin.prod_univ_castSucc]
    simp only [card_cycles_decomp, Fin.val_castSucc, Fin.val_last]
    rw [← sum_cycles z n, Fin.sum_univ_succ]
    simp only [if_true, Fin.succ_ne_zero, if_false, add_zero, pow_succ,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [← Finset.sum_mul]
    ring


lemma card_merged {m : ℕ} (a : Fin m → ℕ) (σ : Perm (Fin m)) :
    (mergedParts a σ).card = Nat.card (Cycles σ) := by
  let _ : Fintype (Cycles σ) := Fintype.ofFinite _
  show (Multiset.map _ (Finset.univ : Finset (Cycles σ)).val).card = _
  rw [Multiset.card_map, Finset.card_val, Finset.card_univ]
  exact Nat.card_eq_fintype_card.symm

lemma sum_merged {m : ℕ} (a : Fin m → ℕ) (σ : Perm (Fin m)) :
    (mergedParts a σ).sum = ∑ i, a i := by
  classical
  unfold mergedParts
  rw [Finset.sum_map_val, Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  convert Finset.sum_ite_eq (Finset.univ : Finset (Cycles σ)) (Quotient.mk _ i) (fun _ => a i)
  simp

lemma pos_merged {m : ℕ} (a : Fin m → ℕ) (ha : ∀ i, 0 < a i) (σ : Perm (Fin m)) :
    ∀ x ∈ mergedParts a σ, 0 < x := by
  classical
  intro x hx
  unfold mergedParts at hx
  obtain ⟨c, _, rfl⟩ := Multiset.mem_map.mp hx
  induction c using Quotient.inductionOn with
  | h i =>
  refine lt_of_lt_of_le (ha i) ?_
  convert Finset.single_le_sum (f := fun j => if (Quotient.mk _ j : Cycles σ) = Quotient.mk _ i
    then a j else 0) (fun j _ => Nat.zero_le _) (Finset.mem_univ i) using 1
  simp

end OMA.P306904

open OMA.P306904

theorem OMA.solution : type_of% @OMA.S_mo_306904.main := by
  intro m a ha z hz
  classical
  have hL : (0 : ℝ) < OMA.S_mo_306904.labelingFactor a := by
    unfold OMA.S_mo_306904.labelingFactor
    exact_mod_cast Finset.prod_pos fun j _ => Nat.factorial_pos _
  set L : ℝ := (OMA.S_mo_306904.labelingFactor a : ℝ) with hLdef
  have hcoef : ∀ b : Multiset ℕ, |OMA.S_mo_306904.coefficient a b| =
      (∑ σ : Equiv.Perm (Fin m), if OMA.S_mo_306904.mergedParts a σ = b then (1 : ℝ) else 0) / L := by
    intro b
    have : OMA.S_mo_306904.coefficient a b = (-1) ^ (m - b.card) *
        (∑ σ : Equiv.Perm (Fin m), if OMA.S_mo_306904.mergedParts a σ = b then (1 : ℝ) else 0) / L := by
      unfold OMA.S_mo_306904.coefficient
      rw [Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun σ _ => ?_
      split_ifs with h
      · rw [← h, card_merged, mul_one]
      · rw [mul_zero]
    rw [this, abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_of_pos hL,
      abs_of_nonneg (Finset.sum_nonneg fun _ _ => by positivity)]
  simp only [hcoef]
  have hterm : ∀ b : Nat.Partition (∑ i, a i),
      (∑ σ : Equiv.Perm (Fin m), if OMA.S_mo_306904.mergedParts a σ = b.parts then (1 : ℝ) else 0)
        / L * z ^ b.parts.card =
      ∑ σ : Equiv.Perm (Fin m), if OMA.S_mo_306904.mergedParts a σ = b.parts
        then z ^ Nat.card (OMA.S_mo_306904.Cycles σ) / L else 0 := by
    intro b
    rw [Finset.sum_div, Finset.sum_mul]
    refine Finset.sum_congr rfl fun σ _ => ?_
    split_ifs with h
    · rw [← h, card_merged]
      ring
    · ring
  simp only [hterm]
  rw [← sum_cycles z m, Finset.sum_div, Finset.sum_comm]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [Finset.sum_eq_single (⟨OMA.S_mo_306904.mergedParts a σ,
    fun {i} hi => pos_merged a ha σ i hi, sum_merged a σ⟩ : Nat.Partition (∑ i, a i))]
  · simp
  · intro b _ hb
    rw [if_neg]
    intro h
    exact hb (Nat.Partition.ext h.symm)
  · intro h
    exact absurd (Finset.mem_univ _) h
