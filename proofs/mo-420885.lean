import OMAStatements.S_mo_420885

namespace MyProof
open Finset OMA.S_mo_420885 OMA.S_mo_420885.SubsetProductTransfer OMA.S_mo_420885.MatrixCollisionCounts

section Transfer
variable {A : Type*} [Monoid A] [Fintype A] [DecidableEq A] {k : ℕ}

lemma wp_snoc (a : Fin k → A) (s : A) (w : Fin k → Bool) (t : Bool) :
    wordProduct (Fin.snoc a s : Fin (k+1) → A) (Fin.snoc w t : Fin (k+1) → Bool) =
      if t then wordProduct a w * s else wordProduct a w := by
  simp [wordProduct]

lemma mult_snoc (a : Fin k → A) (s z : A) :
    SubsetProductTransfer.multiplicity (Fin.snoc a s : Fin (k+1) → A) z =
      SubsetProductTransfer.multiplicity a z + ∑ b ∈ univ.filter (fun b : A => b * s = z), SubsetProductTransfer.multiplicity a b := by
  unfold SubsetProductTransfer.multiplicity
  rw [← (Fin.snocEquiv (fun _ => Bool)).sum_comp, Fintype.sum_prod_type, Fintype.sum_bool]
  have e : ∀ (t : Bool) (y : Fin k → Bool),
      (Fin.snocEquiv fun _ : Fin (k+1) => Bool) (t, y) = (Fin.snoc y t : Fin (k+1) → Bool) :=
    fun _ _ => rfl
  simp only [e, wp_snoc]
  simp only [if_true, Bool.false_eq_true, if_false]
  rw [add_comm]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [Finset.sum_filter, Finset.sum_eq_single (wordProduct a w)]
  · by_cases h : wordProduct a w * s = z <;> simp [h]
  · intro b _ hb
    simp [Ne.symm hb]
  · simp


lemma min_sum_min {ι : Type*} (S : Finset ι) (y : ι → ℕ) (x : ℕ) :
    min 2 (x + ∑ i ∈ S, min 2 (y i)) = min 2 (x + ∑ i ∈ S, y i) := by
  classical
  induction S using Finset.induction_on generalizing x with
  | empty => simp
  | insert i S hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, ← add_assoc, ih, ← add_assoc]
    omega

def profile (a : Fin k → A) : Profile A := fun z => cap (SubsetProductTransfer.multiplicity a z)

lemma profile_snoc (a : Fin k → A) (s : A) :
    profile (Fin.snoc a s : Fin (k+1) → A) = advance (profile a) s := by
  funext z
  apply Fin.ext
  simp only [profile, advance, cap, mult_snoc]
  rw [← min_sum_min]
  omega

lemma profile_nil (a : Fin 0 → A) : profile a = empty A := by
  funext z
  apply Fin.ext
  simp [profile, empty, cap, SubsetProductTransfer.multiplicity, wordProduct]
  by_cases h : z = 1 <;> simp [h, eq_comm]

lemma weight_eq (k : ℕ) (c : Profile A) :
    weight k c = (univ.filter (fun a : Fin k → A => profile a = c)).card := by
  induction k generalizing c with
  | zero =>
    simp only [weight]
    simp [profile_nil]
    split_ifs <;> simp
  | succ k ih =>
    simp only [weight, ih, transition]
    have e : ∀ (t : A) (y : Fin k → A),
      (Fin.snocEquiv fun _ : Fin (k+1) => A) (t, y) = (Fin.snoc y t : Fin (k+1) → A) :=
      fun _ _ => rfl
    rw [Finset.card_filter, ← (Fin.snocEquiv (fun _ => A)).sum_comp, Fintype.sum_prod_type]
    simp only [Finset.card_filter, e, profile_snoc, Finset.sum_mul_sum]
    rw [Finset.sum_comm (s := (univ : Finset A))]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s _ => ?_
    simp only [ite_mul, one_mul, zero_mul]
    rw [Finset.sum_eq_single (profile a)]
    · simp
    · intro b _ hb
      simp [Ne.symm hb]
    · simp

lemma hits_eq (a : Fin k → A) : hits a = stateHits (profile a) := by
  unfold hits stateHits
  congr 1
  apply Finset.filter_congr
  intro z _
  simp only [profile, cap]
  constructor
  · intro h; apply Fin.ext; simp; omega
  · intro h; have := congrArg Fin.val h; simp at this; omega

lemma sum_profile (g : Profile A → ℚ) :
    ∑ a : Fin k → A, g (profile a) = ∑ c : Profile A, (weight k c : ℚ) * g c := by
  rw [← Finset.sum_fiberwise (Finset.univ : Finset (Fin k → A)) profile (fun a => g (profile a))]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [weight_eq, Finset.sum_congr rfl (g := fun _ => g c)]
  · simp
  · intro a ha
    rw [(Finset.mem_filter.1 ha).2]

lemma wp_false (a : Fin k → A) : wordProduct a (fun _ => false) = 1 := by
  induction k with
  | zero => simp [wordProduct]
  | succ k ih =>
    have e : Fin.init (fun _ : Fin (k+1) => false) = fun _ => false := rfl
    simp [wordProduct, e, ih]

lemma wp_single (a : Fin k → A) (j : Fin k) :
    wordProduct a (Function.update (fun _ => false) j true) = a j := by
  induction k with
  | zero => exact j.elim0
  | succ k ih =>
    induction j using Fin.lastCases with
    | last =>
      have : Fin.init (Function.update (fun _ : Fin (k+1) => false) (Fin.last k) true)
          = fun _ => false := by
        rw [Fin.init_update_last]; rfl
      simp [wordProduct, this, wp_false]
    | cast j =>
      have : Fin.init (Function.update (fun _ : Fin (k+1) => false) (Fin.castSucc j) true)
          = Function.update (fun _ => false) j true := by
        rw [Fin.init_update_castSucc]; rfl
      have h2 : (Function.update (fun _ : Fin (k+1) => false) (Fin.castSucc j) true)
          (Fin.last k) = false := by
        simp [Function.update_of_ne (Fin.castSucc_lt_last j).ne']
      simp only [wordProduct, this, h2]
      simp [ih]
      rfl

lemma wp_update_one (a : Fin k → A) (i : Fin k) (hi : a i = 1) (w : Fin k → Bool) (b : Bool) :
    wordProduct a (Function.update w i b) = wordProduct a w := by
  induction k with
  | zero => exact i.elim0
  | succ k ih =>
    induction i using Fin.lastCases with
    | last =>
      simp only [wordProduct, Fin.init_update_last, Function.update_self]
      rw [hi]
      cases b <;> cases h : w (Fin.last k) <;> simp
    | cast i =>
      have h2 : (Function.update w (Fin.castSucc i) b) (Fin.last k) = w (Fin.last k) :=
        Function.update_of_ne (Fin.castSucc_lt_last i).ne' _ _
      simp only [wordProduct, Fin.init_update_castSucc, h2]
      rw [ih (Fin.init a) i (by simpa [Fin.init] using hi)]

lemma two_le_mult_of_ne (a : Fin k → A) (z : A) (w w' : Fin k → Bool) (h : w ≠ w')
    (h1 : wordProduct a w = z) (h2 : wordProduct a w' = z) :
    2 ≤ SubsetProductTransfer.multiplicity a z := by
  unfold SubsetProductTransfer.multiplicity
  rw [← Finset.card_filter]
  exact Finset.one_lt_card.2 ⟨w, by simp [h1], w', by simp [h2], h⟩

lemma all_mult (a : Fin k → A) (h : ∀ z : A, ∃ i, a i = z) (z : A) :
    2 ≤ SubsetProductTransfer.multiplicity a z := by
  obtain ⟨i, hi⟩ := h 1
  obtain ⟨j, hj⟩ := h z
  by_cases hz : z = 1
  · subst hz
    refine two_le_mult_of_ne a 1 (fun _ => false) (Function.update (fun _ => false) i true) ?_
      (wp_false a) (by rw [wp_single, hi])
    intro h
    have := congrFun h i
    simp at this
  · have hij : i ≠ j := by
      rintro rfl; exact hz (hj.symm.trans hi)
    refine two_le_mult_of_ne a z (Function.update (fun _ => false) j true)
      (Function.update (Function.update (fun _ => false) j true) i true) ?_
      (by rw [wp_single, hj]) ?_
    · intro h
      have := congrFun h i
      simp [Function.update_of_ne hij] at this
    · rw [wp_update_one a i hi, wp_single, hj]

lemma bound_card (k : ℕ) :
    (univ.filter (fun a : Fin k → A => hits a < Fintype.card A)).card
      ≤ Fintype.card A * (Fintype.card A - 1) ^ k := by
  have hsub : (univ.filter (fun a : Fin k → A => hits a < Fintype.card A)) ⊆
      univ.biUnion (fun z : A => Fintype.piFinset fun _ : Fin k => univ.erase z) := by
    intro a ha
    rw [Finset.mem_filter] at ha
    rw [Finset.mem_biUnion]
    by_contra hcon
    push Not at hcon
    have hall : ∀ z : A, ∃ i, a i = z := by
      intro z
      by_contra hz
      push Not at hz
      apply hcon z (Finset.mem_univ _)
      rw [Fintype.mem_piFinset]
      intro i
      simp [hz i]
    have : hits a = Fintype.card A := by
      unfold hits
      rw [Finset.filter_true_of_mem (fun z _ => all_mult a hall z)]
      simp
    omega
  calc _ ≤ (univ.biUnion (fun z : A => Fintype.piFinset fun _ : Fin k => univ.erase z)).card :=
        Finset.card_le_card hsub
    _ ≤ ∑ z : A, (Fintype.piFinset fun _ : Fin k => univ.erase z).card := Finset.card_biUnion_le
    _ = Fintype.card A * (Fintype.card A - 1) ^ k := by
        simp [Fintype.card_piFinset, Finset.card_erase_of_mem]

lemma bound_rat (k : ℕ) :
    ((univ.filter (fun a : Fin k → A => hits a < Fintype.card A)).card : ℚ) /
      (Fintype.card A)^k ≤ (Fintype.card A : ℚ) * (1 - 1 / (Fintype.card A : ℚ))^k := by
  have hN : (0 : ℚ) < Fintype.card A := by exact_mod_cast Fintype.card_pos
  have h1 : (1 : ℕ) ≤ Fintype.card A := Fintype.card_pos
  have h := bound_card (A := A) k
  have h' : ((univ.filter (fun a : Fin k → A => hits a < Fintype.card A)).card : ℚ)
      ≤ (Fintype.card A : ℚ) * ((Fintype.card A : ℚ) - 1) ^ k := by
    have := (Nat.cast_le (α := ℚ)).2 h
    push_cast [Nat.cast_sub h1] at this
    exact this
  rw [div_le_iff₀ (by positivity)]
  refine h'.trans (le_of_eq ?_)
  have : (1 - 1 / (Fintype.card A : ℚ)) = ((Fintype.card A : ℚ) - 1) / Fintype.card A := by
    field_simp
  rw [this, div_pow]
  field_simp

theorem parts_a (k : ℕ) :
    (∀ j : ℕ,
      ((univ.filter (fun a : Fin k → A => hits a = j)).card : ℚ) / (Fintype.card A)^k =
      (∑ c ∈ univ.filter (fun c : Profile A => stateHits c=j), (weight k c : ℚ)) /
        (Fintype.card A)^k) ∧
    (∑ a : Fin k → A, (hits a : ℚ)) / (Fintype.card A)^k = transferMean A k ∧
    (let μ := (∑ a : Fin k → A, (hits a : ℚ)) / (Fintype.card A)^k
     (∑ a : Fin k → A, ((hits a : ℚ)-μ)^2) / (Fintype.card A)^k =
      (∑ c : Profile A, (weight k c : ℚ)*((stateHits c : ℚ)-transferMean A k)^2) /
        (Fintype.card A)^k) ∧
    (((univ.filter (fun a : Fin k → A => hits a < Fintype.card A)).card : ℚ) /
      (Fintype.card A)^k ≤ (Fintype.card A : ℚ)*(1-1/(Fintype.card A : ℚ))^k) := by
  have hmean : (∑ a : Fin k → A, (hits a : ℚ)) = ∑ c : Profile A, (weight k c : ℚ) * stateHits c := by
    simp only [hits_eq]
    exact sum_profile (fun c : Profile A => (stateHits c : ℚ))
  have hmean' : (∑ a : Fin k → A, (hits a : ℚ)) / (Fintype.card A)^k = transferMean A k := by
    rw [hmean]; rfl
  refine ⟨?_, hmean', ?_, bound_rat k⟩
  · intro j
    congr 1
    have := sum_profile (k := k) (fun c : Profile A => if stateHits c = j then (1 : ℚ) else 0)
    simp only [← hits_eq] at this
    rw [Finset.sum_boole] at this
    rw [this, Finset.sum_filter]
    refine Finset.sum_congr rfl fun c _ => ?_
    split_ifs <;> simp
  · intro μ
    have hμ : μ = transferMean A k := hmean'
    rw [hμ]
    simp only [hits_eq]
    rw [sum_profile (fun c : Profile A => ((stateHits c : ℚ) - transferMean A k)^2)]

end Transfer


section Group
variable {G : Type*} [Group G] [Fintype G] [DecidableEq G]

lemma pair_matches (k : ℕ) (u v : Fin k → Bool) (h : u ≠ v) :
    SubsetGroup.pairMatches (G := G) u v * Fintype.card G = (Fintype.card G) ^ k := by
  induction k with
  | zero => exact absurd (Subsingleton.elim u v) h
  | succ k ih =>
    obtain ⟨u', tu, rfl⟩ : ∃ u' tu, u = Fin.snoc u' tu :=
      ⟨Fin.init u, u (Fin.last _), (Fin.snoc_init_self u).symm⟩
    obtain ⟨v', tv, rfl⟩ : ∃ v' tv, v = Fin.snoc v' tv :=
      ⟨Fin.init v, v (Fin.last _), (Fin.snoc_init_self v).symm⟩
    have e : ∀ (t : G) (y : Fin k → G),
        (Fin.snocEquiv fun _ : Fin (k+1) => G) (t, y) = (Fin.snoc y t : Fin (k+1) → G) :=
      fun _ _ => rfl
    unfold SubsetGroup.pairMatches
    rw [← (Fin.snocEquiv (fun _ => G)).sum_comp, Fintype.sum_prod_type]
    simp only [e, wp_snoc]
    by_cases ht : tu = tv
    · subst ht
      have hne : u' ≠ v' := by
        rintro rfl; exact h rfl
      have := ih u' v' hne
      unfold SubsetGroup.pairMatches at this
      cases tu
      · simp only [Bool.false_eq_true, if_false]
        rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
        simp only [pow_succ]
        rw [mul_comm (Fintype.card G ^ k), ← this]
        ring
      · simp only [if_true, mul_left_inj]
        rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
        simp only [pow_succ]
        rw [mul_comm (Fintype.card G ^ k), ← this]
        ring
    · have key : ∀ a : Fin k → G, (∑ g : G, if (if tu = true then wordProduct a u' * g
          else wordProduct a u') = (if tv = true then wordProduct a v' * g
          else wordProduct a v') then 1 else 0) = 1 := by
        intro a
        cases tu <;> cases tv <;> simp only [ne_eq, not_true_eq_false, not_false_eq_true,
          Bool.false_eq_true, if_true, if_false] at ht ⊢
        · have : ∀ g : G, (wordProduct a u' = wordProduct a v' * g) ↔
              (g = (wordProduct a v')⁻¹ * wordProduct a u') := by
            intro g; rw [eq_inv_mul_iff_mul_eq, eq_comm]
          simp_rw [this]
          simp
        · have : ∀ g : G, (wordProduct a u' * g = wordProduct a v') ↔
              (g = (wordProduct a u')⁻¹ * wordProduct a v') := by
            intro g; rw [eq_inv_mul_iff_mul_eq]
          simp_rw [this]
          simp
      rw [Finset.sum_comm]
      simp only [key]
      simp [pow_succ]

end Group

section Rank
variable {F : Type*} [Field F] [Fintype F] {n : ℕ}

lemma G_eq (n : ℕ) : G F n = ∏ j : Fin n, (Fintype.card F ^ n - Fintype.card F ^ j.val) := by
  unfold MatrixCollisionCounts.G
  exact Matrix.card_GL_field n

lemma rankRec_eq (w : ℕ → ℕ) (t : ℕ) :
    ∀ W : Submodule F (Fin n → F), rankRec (Fintype.card F) n w t (Module.finrank F W) =
      ∑ v : Fin t → (Fin n → F),
        w (Module.finrank F (W ⊔ Submodule.span F (Set.range v) : Submodule F (Fin n → F))) := by
  classical
  induction t with
  | zero =>
    intro W
    simp only [rankRec]
    rw [Fintype.sum_unique, Set.range_eq_empty, Submodule.span_empty, sup_bot_eq]
  | succ t ih =>
    intro W
    rw [← (Fin.consEquiv (fun _ => (Fin n → F))).sum_comp, Fintype.sum_prod_type]
    change _ = ∑ x : Fin n → F, ∑ y : Fin t → (Fin n → F), w (Module.finrank F
      (W ⊔ Submodule.span F (Set.range (Fin.cons x y : Fin (t+1) → (Fin n → F))) :
        Submodule F (Fin n → F)))
    have e3 : ∀ (x : Fin n → F) (y : Fin t → (Fin n → F)),
        (W ⊔ Submodule.span F (Set.range (Fin.cons x y : Fin (t+1) → (Fin n → F))) :
          Submodule F (Fin n → F)) = (W ⊔ Submodule.span F {x}) ⊔ Submodule.span F (Set.range y) := by
      intro x y
      rw [Fin.range_cons, Submodule.span_insert, ← sup_assoc]
    rw [Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by rw [e3 x y]]
    have h2 : ∀ x : Fin n → F, (∑ v : Fin t → (Fin n → F),
        w (Module.finrank F ((W ⊔ Submodule.span F {x}) ⊔ Submodule.span F (Set.range v) :
          Submodule F (Fin n → F)))) =
        if x ∈ W then rankRec (Fintype.card F) n w t (Module.finrank F W)
        else rankRec (Fintype.card F) n w t (Module.finrank F W + 1) := by
      intro x
      split_ifs with hx
      · rw [sup_eq_left.2 (by rwa [Submodule.span_singleton_le_iff_mem])]
        exact (ih W).symm
      · rw [← Submodule.finrank_sup_span_singleton hx]
        exact (ih _).symm
    simp only [h2]
    rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, smul_eq_mul, smul_eq_mul]
    simp only [rankRec]
    congr 2
    · rw [← Fintype.card_subtype, ← Module.card_eq_pow_finrank]
    · rw [Finset.filter_not, Finset.card_sdiff_of_subset (Finset.filter_subset _ _)]
      rw [← Fintype.card_subtype, ← Module.card_eq_pow_finrank, Finset.card_univ,
        Module.card_eq_pow_finrank (K := F) (V := Fin n → F)]
      simp


lemma card_right_zero (x : Mat F n) :
    Nat.card {y : Mat F n // x * y = 0} = Fintype.card F ^ (n * (n - x.rank)) := by
  classical
  let f := Matrix.mulVecLin x
  have e : {y : Mat F n // x * y = 0} ≃ (Fin n → LinearMap.ker f) :=
    { toFun := fun y j => ⟨fun i => y.1 i j, by
        rw [LinearMap.mem_ker, Matrix.mulVecLin_apply]
        ext i
        have := congrFun (congrFun y.2 i) j
        simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct] using this⟩
      invFun := fun g => ⟨Matrix.of fun i j => (g j).1 i, by
        ext i j
        have := (g j).2
        rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at this
        have := congrFun this i
        simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct] using this⟩
      left_inv := fun y => by ext; rfl
      right_inv := fun g => by ext; rfl }
  rw [Nat.card_congr e, Nat.card_fun, Nat.card_eq_fintype_card (α := Fin n), Fintype.card_fin,
    Module.natCard_eq_pow_finrank (K := F), ← pow_mul, Nat.card_eq_fintype_card (α := F)]
  have := LinearMap.finrank_range_add_finrank_ker f
  have hr : x.rank = Module.finrank F (LinearMap.range f) := rfl
  simp only [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at this
  rw [mul_comm, hr]
  congr 2
  omega


lemma T_eq (n : ℕ) : T F n = rankRec (Fintype.card F) n (fun r => Fintype.card F ^ (n * (n - r))) n 0 := by
  classical
  have h1 : T F n = ∑ x : Mat F n, Nat.card {y : Mat F n // x * y = 0} := by
    unfold MatrixCollisionCounts.T
    rw [← Nat.card_sigma]
    refine Nat.card_congr
      { toFun := fun p => ⟨p.1.1, p.1.2, p.2⟩
        invFun := fun p => ⟨(p.1, p.2.1), p.2.2⟩
        left_inv := fun p => rfl
        right_inv := fun p => rfl }
  have h2 := rankRec_eq (F := F) (n := n) (fun r => Fintype.card F ^ (n * (n - r))) n ⊥
  rw [finrank_bot] at h2
  rw [h1, h2]
  refine Fintype.sum_congr _ _ fun x => ?_
  rw [card_right_zero, Matrix.rank_eq_finrank_span_row]
  rw [bot_sup_eq]
  rfl

end Rank

section Pair
variable {A : Type*} [Monoid A] [Fintype A] [DecidableEq A]

def iv (p : Prop) [Decidable p] : ℚ := if p then 1 else 0

lemma mult_pair (x y z : A) :
    SubsetProductTransfer.multiplicity ![x, y] z =
      (if 1 = z then 1 else 0) + (if x = z then 1 else 0) + (if y = z then 1 else 0)
        + (if x * y = z then 1 else 0) := by
  unfold SubsetProductTransfer.multiplicity
  have : (Finset.univ : Finset (Fin 2 → Bool)) =
      {![false,false], ![false,true], ![true,false], ![true,true]} := by decide
  rw [this, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton]
  simp [wordProduct, Fin.init, Fin.last]
  ring


lemma pt (p1 p2 p3 p4 : Prop) [Decidable p1] [Decidable p2] [Decidable p3] [Decidable p4] :
    (if 2 ≤ ((if p1 then 1 else 0) + (if p2 then 1 else 0) + (if p3 then 1 else 0)
        + (if p4 then 1 else 0) : ℕ) then (1 : ℚ) else 0) =
      iv (p1 ∧ p2) + iv (p1 ∧ p3) + iv (p1 ∧ p4) + iv (p2 ∧ p3) + iv (p2 ∧ p4) + iv (p3 ∧ p4)
      - 2 * (iv (p1 ∧ p2 ∧ p3) + iv (p1 ∧ p2 ∧ p4) + iv (p1 ∧ p3 ∧ p4) + iv (p2 ∧ p3 ∧ p4))
      + 3 * iv (p1 ∧ p2 ∧ p3 ∧ p4) := by
  by_cases h1 : p1 <;> by_cases h2 : p2 <;> by_cases h3 : p3 <;> by_cases h4 : p4 <;>
    simp [iv, h1, h2, h3, h4] <;> norm_num

lemma sum_iv (a : A) (Q : A → Prop) [DecidablePred Q] :
    ∑ z : A, iv (a = z ∧ Q z) = iv (Q a) := by
  rw [Finset.sum_eq_single a]
  · simp [iv]
  · intro b _ hb
    simp [iv, Ne.symm hb]
  · simp


lemma hits_formula (x y : A) :
    (hits ![x, y] : ℚ) = iv (1 = x) + iv (1 = y) + iv (1 = x * y) + iv (x = y) + iv (x = x * y)
      + iv (y = x * y) - 2 * iv (x = y ∧ x = x * y) - 3 * iv (x = 1 ∧ y = 1) := by
  unfold hits
  rw [Finset.card_filter]
  push_cast
  simp only [mult_pair, pt]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, sum_iv]
  by_cases hx : x = 1
  · subst hx
    by_cases hy : y = 1
    · subst hy; simp [iv]; norm_num
    · have h1 : (1 : A) ≠ y := fun h => hy h.symm
      simp [iv, hy, h1]
  · by_cases hy : y = 1
    · subst hy
      have h1 : (1 : A) ≠ x := fun h => hx h.symm
      simp [iv, hx, h1]
    · by_cases h3 : x * y = 1
      · have h1 : (1 : A) ≠ x := fun h => hx h.symm
        have h2 : (1 : A) ≠ y := fun h => hy h.symm
        simp [iv, hx, hy, h1, h2, h3, eq_comm]
      · have h1 : (1 : A) ≠ x := fun h => hx h.symm
        have h2 : (1 : A) ≠ y := fun h => hy h.symm
        have h3' : (1 : A) ≠ x * y := fun h => h3 h.symm
        by_cases h4 : x = y
        · subst h4
          by_cases h5 : x * x = x
          · simp [iv, hx, h1, h3, h3', h5]
          · have h5' : x ≠ x * x := fun h => h5 h.symm
            simp [iv, hx, h1, h3, h3', h5, h5']
        · have h4' : y ≠ x := Ne.symm h4
          by_cases h5 : x * y = x
          · have h6 : x * y ≠ y := fun h => h4 (h5.symm.trans h)
            have h6' : y ≠ x * y := Ne.symm h6
            simp [iv, hx, hy, h1, h2, h3, h3', h4, h4', h5, h6, h6']
          · have h5' : x ≠ x * y := Ne.symm h5
            by_cases h6 : x * y = y
            · simp [iv, hx, hy, h1, h2, h3, h3', h4, h4', h5, h5', h6]
            · have h6' : y ≠ x * y := Ne.symm h6
              simp [iv, hx, hy, h1, h2, h3, h3', h4, h4', h5, h5', h6, h6']


lemma hits_sq_formula (x y : A) :
    (hits ![x, y] : ℚ)^2 = (hits ![x, y] : ℚ) +
      2 * (iv (x = 1) + iv (y = 1) + iv (x = y ∧ x * y = 1)) - 6 * iv (x = 1 ∧ y = 1) := by
  rw [hits_formula]
  by_cases hx : x = 1
  · subst hx
    by_cases hy : y = 1
    · subst hy; simp [iv]; norm_num
    · have h1 : (1 : A) ≠ y := fun h => hy h.symm
      simp [iv, hy, h1] <;> norm_num
  · by_cases hy : y = 1
    · subst hy
      have h1 : (1 : A) ≠ x := fun h => hx h.symm
      simp [iv, hx, h1] <;> norm_num
    · by_cases h3 : x * y = 1
      · have h1 : (1 : A) ≠ x := fun h => hx h.symm
        have h2 : (1 : A) ≠ y := fun h => hy h.symm
        by_cases h4 : x = y
        · subst h4
          have h5 : x * x = x ↔ False := by
            constructor
            · intro h; rw [h] at h3; exact hx h3
            · exact False.elim
          simp [iv, hx, h1, h3, h5] <;> norm_num
        · have h4' : y ≠ x := Ne.symm h4
          have h5 : x * y ≠ x := fun h => hx (h3 ▸ h.symm)
          have h6 : x * y ≠ y := fun h => hy (h3 ▸ h.symm)
          simp [iv, hx, hy, h1, h2, h3, h4, h4', h5, h6] <;> norm_num
      · have h1 : (1 : A) ≠ x := fun h => hx h.symm
        have h2 : (1 : A) ≠ y := fun h => hy h.symm
        have h3' : (1 : A) ≠ x * y := fun h => h3 h.symm
        by_cases h4 : x = y
        · subst h4
          by_cases h5 : x * x = x
          · simp [iv, hx, h1, h3, h3', h5] <;> norm_num
          · have h5' : x ≠ x * x := fun h => h5 h.symm
            simp [iv, hx, h1, h3, h3', h5, h5'] <;> norm_num
        · have h4' : y ≠ x := Ne.symm h4
          by_cases h5 : x * y = x
          · have h6 : x * y ≠ y := fun h => h4 (h5.symm.trans h)
            have h6' : y ≠ x * y := Ne.symm h6
            simp [iv, hx, hy, h1, h2, h3, h3', h4, h4', h5, h6, h6'] <;> norm_num
          · have h5' : x ≠ x * y := Ne.symm h5
            by_cases h6 : x * y = y
            · simp [iv, hx, hy, h1, h2, h3, h3', h4, h4', h5, h5', h6] <;> norm_num
            · have h6' : y ≠ x * y := Ne.symm h6
              simp [iv, hx, hy, h1, h2, h3, h3', h4, h4', h5, h5', h6, h6'] <;> norm_num

lemma sum_fin2 (f : (Fin 2 → A) → ℚ) : ∑ a : Fin 2 → A, f a = ∑ x : A, ∑ y : A, f ![x, y] := by
  rw [← (finTwoArrowEquiv A).symm.sum_comp, Fintype.sum_prod_type]
  rfl

lemma sum_pairs (P : A → A → Prop) [∀ x y, Decidable (P x y)] :
    ∑ x : A, ∑ y : A, iv (P x y) = Nat.card {p : A × A // P p.1 p.2} := by
  rw [← Fintype.sum_prod_type' (f := fun x y => iv (P x y))]
  simp only [iv]
  rw [Finset.sum_boole, Nat.card_eq_fintype_card, Fintype.card_subtype]

end Pair

section Counts
variable {A : Type*} [Ring A] [Fintype A] [DecidableEq A]

lemma cnt_T1 : ∑ x : A, ∑ y : A, iv (x = x * y) = Nat.card {p : A × A // p.1 * p.2 = 0} := by
  rw [sum_pairs (fun x y => x = x * y)]
  refine congrArg (Nat.cast : ℕ → ℚ) <| Nat.card_congr
    { toFun := fun p => ⟨(p.1.1, p.1.2 - 1), by simp [mul_sub, p.2.symm]⟩
      invFun := fun p => ⟨(p.1.1, p.1.2 + 1), by simpa [mul_add] using p.2⟩
      left_inv := fun p => by ext <;> simp
      right_inv := fun p => by ext <;> simp }

lemma cnt_T2 : ∑ x : A, ∑ y : A, iv (y = x * y) = Nat.card {p : A × A // p.1 * p.2 = 0} := by
  rw [sum_pairs (fun x y => y = x * y)]
  refine congrArg (Nat.cast : ℕ → ℚ) <| Nat.card_congr
    { toFun := fun p => ⟨(p.1.1 - 1, p.1.2), by simp [sub_mul, p.2.symm]⟩
      invFun := fun p => ⟨(p.1.1 + 1, p.1.2), by simpa [add_mul] using p.2⟩
      left_inv := fun p => by ext <;> simp
      right_inv := fun p => by ext <;> simp }

lemma cnt_G (hc : ∀ x y : A, x * y = 1 → y * x = 1) :
    ∑ x : A, ∑ y : A, iv (1 = x * y) = Nat.card Aˣ := by
  rw [sum_pairs (fun x y => 1 = x * y)]
  refine congrArg (Nat.cast : ℕ → ℚ) <| Nat.card_congr (Equiv.symm
    { toFun := fun u => ⟨((u : A), ((u⁻¹ : Aˣ) : A)), by simp⟩
      invFun := fun p => Units.mk p.1.1 p.1.2 p.2.symm (hc _ _ p.2.symm)
      left_inv := fun p => by ext <;> simp
      right_inv := fun p => by ext <;> simp })

lemma cnt_D : ∑ x : A, ∑ y : A, iv (x = y ∧ x = x * y) = Nat.card {x : A // x * x = x} := by
  have : ∀ x : A, ∑ y : A, iv (x = y ∧ x = x * y) = iv (x * x = x) := by
    intro x
    rw [sum_iv x (fun y => x = x * y)]
    simp only [iv]
    simp only [eq_comm (a := x)]
  simp only [this]
  simp only [iv]
  rw [Finset.sum_boole, Nat.card_eq_fintype_card, Fintype.card_subtype]

lemma cnt_J : ∑ x : A, ∑ y : A, iv (x = y ∧ x * y = 1) = Nat.card {x : A // x * x = 1} := by
  have : ∀ x : A, ∑ y : A, iv (x = y ∧ x * y = 1) = iv (x * x = 1) := by
    intro x
    exact sum_iv x (fun y => x * y = 1)
  simp only [this]
  simp only [iv]
  rw [Finset.sum_boole, Nat.card_eq_fintype_card, Fintype.card_subtype]

lemma cnt_one : ∑ x : A, ∑ y : A, iv (x = 1 ∧ y = 1) = 1 := by
  simp [iv, ite_and, Finset.sum_ite_eq']

lemma cnt_x : ∑ x : A, ∑ y : A, iv (1 = x) = Fintype.card A := by
  simp [iv, Finset.sum_ite_eq]

lemma cnt_y : ∑ x : A, ∑ y : A, iv (1 = y) = Fintype.card A := by
  simp [iv, Finset.sum_ite_eq, Finset.sum_comm (γ := A)]

lemma cnt_xy : ∑ x : A, ∑ y : A, iv (x = y) = Fintype.card A := by
  simp [iv, Finset.sum_ite_eq]

lemma cnt_x' : ∑ x : A, ∑ y : A, iv (x = 1) = Fintype.card A := by
  simp [iv, Finset.sum_ite_eq']

lemma cnt_y' : ∑ x : A, ∑ y : A, iv (y = 1) = Fintype.card A := by
  simp [iv, Finset.sum_ite_eq']

theorem k2_mean (hc : ∀ x y : A, x * y = 1 → y * x = 1) :
    ∑ a : Fin 2 → A, (hits a : ℚ) = 3 * Fintype.card A + Nat.card Aˣ
      + 2 * Nat.card {p : A × A // p.1 * p.2 = 0} - 2 * Nat.card {x : A // x * x = x} - 3 := by
  rw [sum_fin2 (fun a => (hits a : ℚ))]
  have e : ∀ x y : A, (fun a : Fin 2 → A => (hits a : ℚ)) ![x, y] = _ := hits_formula
  simp only [e]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [cnt_x, cnt_y, cnt_G hc, cnt_xy, cnt_T1, cnt_T2, cnt_D, cnt_one]
  ring

theorem k2_sq (hc : ∀ x y : A, x * y = 1 → y * x = 1) :
    ∑ a : Fin 2 → A, (hits a : ℚ)^2 = 7 * Fintype.card A + Nat.card Aˣ
      + 2 * Nat.card {x : A // x * x = 1}
      + 2 * Nat.card {p : A × A // p.1 * p.2 = 0} - 2 * Nat.card {x : A // x * x = x} - 9 := by
  rw [sum_fin2 (fun a => (hits a : ℚ)^2)]
  have e : ∀ x y : A, (fun a : Fin 2 → A => (hits a : ℚ)^2) ![x, y] = _ := hits_sq_formula
  simp only [e]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hits_formula]
  rw [cnt_x, cnt_y, cnt_G hc, cnt_xy, cnt_T1, cnt_T2, cnt_D, cnt_one, cnt_x', cnt_y', cnt_J]
  ring

end Counts

end MyProof

open Finset OMA.S_mo_420885 OMA.S_mo_420885.SubsetProductTransfer OMA.S_mo_420885.MatrixCollisionCounts

theorem OMA.solution : type_of% @OMA.S_mo_420885.main := by
  intro F _ _ _ n k A
  have hc : ∀ x y : Mat F n, x * y = 1 → y * x = 1 := fun x y h => mul_eq_one_comm.mp h
  obtain ⟨h1, h2, h3, h4⟩ := MyProof.parts_a (A := A) k
  refine ⟨h1, h2, h3, h4, ?_, ?_, ?_, ?_⟩
  · intro M μ
    have hN : (Fintype.card A : ℚ) = M := by
      show ((Fintype.card (Mat F n) : ℕ) : ℚ) = ((Fintype.card F : ℕ) : ℚ)^(n*n)
      rw [← Nat.cast_pow]
      congr 1
      rw [pow_mul]
      show Fintype.card (Fin n → Fin n → F) = _
      rw [Fintype.card_fun, Fintype.card_fun, Fintype.card_fin]
    have hs1 : ∑ a : Fin 2 → A, (hits a : ℚ) = 3*M + G F n + 2*T F n - 2*D F n - 3 := by
      rw [MyProof.k2_mean hc, hN]; rfl
    have hs2 : ∑ a : Fin 2 → A, (hits a : ℚ)^2 =
        7*M + G F n + 2*J F n + 2*T F n - 2*D F n - 9 := by
      rw [MyProof.k2_sq hc, hN]; rfl
    have hM0 : M ≠ 0 := by
      rw [← hN]
      exact_mod_cast (Fintype.card_pos (α := A)).ne'
    have hcard : ((Fintype.card (Fin 2 → A) : ℕ) : ℚ) = M^2 := by
      simp [Fintype.card_fun, hN]
    have hμ : (∑ a : Fin 2 → A, (hits a : ℚ)) / M^2 = μ := by
      rw [hs1]
    refine ⟨hμ, ?_⟩
    have hs1' : ∑ a : Fin 2 → A, (hits a : ℚ) = μ * M^2 := by
      rw [← hμ]; field_simp
    have hexp : ∑ a : Fin 2 → A, ((hits a : ℚ) - μ)^2 =
        (∑ a : Fin 2 → A, (hits a : ℚ)^2) - 2 * μ * (∑ a : Fin 2 → A, (hits a : ℚ))
          + M^2 * μ^2 := by
      simp only [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
        Finset.card_univ, hcard, nsmul_eq_mul, Finset.mul_sum, Finset.sum_mul]
      refine congrArg₂ _ (congrArg₂ _ rfl (Finset.sum_congr rfl fun a _ => by ring)) rfl
    rw [hexp, hs1', hs2]
    field_simp
    ring
  · exact MyProof.T_eq n
  · exact MyProof.G_eq n
  · intro u v huv
    exact MyProof.pair_matches k u v huv
