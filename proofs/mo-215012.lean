import OMAStatements.S_mo_215012
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset

open Finset
open OMA.S_mo_215012

namespace OMA.Mo215012

lemma avg_const (p c : ℝ) : avg p (fun _ => c) = c := by
  unfold avg
  ring

lemma variance_const (p c : ℝ) : variance p (fun _ => c) = 0 := by
  simp [variance, avg_const]

lemma avg_spike {p : ℝ} (hp : 0 < p) :
    avg p (fun b => if b then 2 / p else 0) = 2 := by
  simp [avg, mul_div_cancel₀, hp.ne']

lemma variance_spike {p : ℝ} (hp : 0 < p) :
    variance p (fun b => if b then 2 / p else 0) = 4 * (1 - p) / p := by
  rw [variance, avg_spike hp]
  simp only [Bool.false_eq_true, if_false, if_true]
  field_simp
  ring

lemma independent_of_constant_elsewhere {I : Type*} [Fintype I]
    (p : ℝ) (X : I → Bool → ℝ) (j : I)
    (hX : ∀ i, i ≠ j → ∀ b, X i b = X i false) : independent p X := by
  classical
  intro E
  by_cases h : ∀ i, i ≠ j → X i false ∈ E i
  · have hconst (i : I) (hi : i ≠ j) (b : Bool) : X i b ∈ E i :=
      hX i hi b ▸ h i hi
    have hall (b : Bool) : (∀ i, X i b ∈ E i) ↔ X j b ∈ E j := by
      refine ⟨fun hb => hb j, fun hj i => ?_⟩
      by_cases hi : i = j
      · subst i
        exact hj
      · exact hconst i hi b
    simp only [hall]
    symm
    apply Fintype.prod_eq_single j
    intro i hi
    simpa only [hconst i hi, if_true] using avg_const p 1
  · push Not at h
    obtain ⟨i, hi, hn⟩ := h
    have hmiss (b : Bool) : X i b ∉ E i := by simpa only [hX i hi b] using hn
    have hall (b : Bool) : ¬ ∀ k, X k b ∈ E k := fun hb => hmiss b (hb i)
    rw [Finset.prod_eq_zero (mem_univ i)]
    · simpa only [hall, if_false] using avg_const p 0
    · simpa only [hmiss, if_false] using avg_const p 0

lemma anchor_ge {p : ℝ} (hp : 0 < p) (hp1 : p ≤ 1) : 100 ≤ 100 / p :=
  (le_div_iff₀ hp).2 (by linarith)

lemma valid_pair {I : Type*} [Fintype I] [DecidableEq I]
    {p : ℝ} (hp : 0 < p) (hp1 : p ≤ 1) (X : I → Bool → ℝ)
    {a j : I} (haj : a ≠ j) {c : ℝ} (hc : 0 ≤ c)
    (ha : X a = fun _ => 100 / p) (hj : X j = fun b => if b then 2 / p else 0)
    (hother : ∀ i ∈ ({a, j} : Finset I)ᶜ, X i = fun _ => c)
    (hlight : (({a, j} : Finset I)ᶜ.card : ℝ) * c ≤ 1) :
    valid p X {a, j} := by
  have htotal : (∑ i ∈ ({a, j} : Finset I), avg p (X i)) = 100 / p + 2 := by
    rw [sum_insert (by simpa only [mem_singleton] using haj), sum_singleton,
      ha, hj, avg_const, avg_spike hp]
  have hA := anchor_ge hp hp1
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro i b
    by_cases hi : i = a
    · subst i
      rw [ha]
      exact div_nonneg (by norm_num) hp.le
    by_cases hji : i = j
    · subst i
      rw [hj]
      cases b
      · exact le_rfl
      · exact div_nonneg (by norm_num) hp.le
    rw [hother i (by simp [hi, hji])]
    exact hc
  · rw [htotal]
    linarith
  · calc
      (∑ i ∈ ({a, j} : Finset I)ᶜ, avg p (X i)) = ∑ _i ∈ ({a, j} : Finset I)ᶜ, c := by
        apply sum_congr rfl
        intro i hi
        rw [hother i hi, avg_const]
      _ ≤ 1 := by simpa only [sum_const, nsmul_eq_mul] using hlight
  · rw [htotal, sum_insert (by simpa only [mem_singleton] using haj), sum_singleton,
      ha, hj, variance_const, zero_add, variance_spike hp]
    calc
      4 * (1 - p) / p ≤ 100 / p :=
        div_le_div_of_nonneg_right (by linarith) hp.le
      _ ≤ (100 / p + 2) ^ 2 / 100 := by
        nlinarith [sq_nonneg (100 / p - 100)]
  · have hout : (∑ i ∈ ({a, j} : Finset I)ᶜ, variance p (X i)) = 0 := by
      apply sum_eq_zero
      intro i hi
      rw [hother i hi, variance_const]
    rw [hout]
    norm_num

lemma fixed_anchor (p : ℝ) : fixedFive p 0 = fun _ => 100 / p := by
  funext b
  simp [fixedFive]

lemma fixed_spike (p : ℝ) : fixedFive p 1 = fun b => if b then 2 / p else 0 := by
  funext b
  norm_num [fixedFive]

lemma fixed_other (p : ℝ) {i : Fin 5} (hi : i ≠ 0) (hj : i ≠ 1) :
    fixedFive p i = fun _ => 1 / 4 := by
  funext b
  simp [fixedFive, hi, hj]

lemma fixed_valid {p : ℝ} (hp : 0 < p) (hp1 : p ≤ 1) :
    valid p (fixedFive p) {0, 1} := by
  refine valid_pair hp hp1 _ (by decide) (c := 1 / 4) (by norm_num)
    (fixed_anchor p) (fixed_spike p) ?_ ?_
  · intro i hi
    have h : i ≠ 0 ∧ i ≠ 1 := by simpa using hi
    exact fixed_other p h.1 h.2
  · rw [card_compl, card_insert_of_notMem (by decide), card_singleton, Fintype.card_fin]
    norm_num

lemma fixed_topFour {p : ℝ} (hp : 0 < p) (hp1 : p ≤ 1) (b : Bool)
    {T : Finset (Fin 5)} (hT : IsTopFour (fun i => fixedFive p i b) T) :
    residual p (fixedFive p) T < 2 ↔ b = true := by
  have hc : Tᶜ.card = 1 := by rw [card_compl, Fintype.card_fin, hT.1]
  obtain ⟨i, hi⟩ := card_eq_one.mp hc
  have hiout : i ∉ T := by
    apply mem_compl.mp
    rw [hi]
    exact mem_singleton_self _
  have hin (k : Fin 5) (hk : k ≠ i) : k ∈ T := by
    by_contra h
    have : k ∈ Tᶜ := mem_compl.mpr h
    rw [hi, mem_singleton] at this
    exact hk this
  have hA := anchor_ge hp hp1
  have hB : (2 : ℝ) ≤ 2 / p := (le_div_iff₀ hp).2 (by linarith)
  unfold residual
  rw [hi, sum_singleton]
  cases b
  · have h : i = 1 := by
      by_contra hne
      have hle : fixedFive p i false ≤ fixedFive p 1 false :=
        hT.2 1 (hin 1 (Ne.symm hne)) i hiout
      rw [fixed_spike] at hle
      change fixedFive p i false ≤ 0 at hle
      by_cases h0 : i = 0
      · subst i
        rw [fixed_anchor] at hle
        linarith
      · rw [fixed_other p h0 hne] at hle
        norm_num at hle
    rw [h, fixed_spike, avg_spike hp]
    simp
  · have hsmall : fixedFive p 2 true = 1 / 4 := by rw [fixed_other p (by decide) (by decide)]
    have hn0 : i ≠ 0 := by
      rintro rfl
      have hle : fixedFive p 0 true ≤ fixedFive p 2 true :=
        hT.2 2 (hin 2 (by decide)) 0 hiout
      rw [fixed_anchor, hsmall] at hle
      linarith
    have hn1 : i ≠ 1 := by
      rintro rfl
      have hle : fixedFive p 1 true ≤ fixedFive p 2 true :=
        hT.2 2 (hin 2 (by decide)) 1 hiout
      rw [fixed_spike, hsmall] at hle
      change 2 / p ≤ 1 / 4 at hle
      linarith
    rw [fixed_other p hn0 hn1, avg_const]
    norm_num

lemma family_other {K : ℕ} (p : ℝ) {j : Fin K} {i : Option (Fin K)}
    (hn : i ≠ none) (hj : i ≠ some j) : family p j i = fun _ => 0 := by
  cases i with
  | none => exact (hn rfl).elim
  | some k =>
    have hk : k ≠ j := fun h => hj (congrArg some h)
    funext b
    simp [family, hk]

lemma family_spike {K : ℕ} (p : ℝ) (j : Fin K) :
    family p j (some j) = fun b => if b then 2 / p else 0 := by
  funext b
  simp [family]

lemma family_independent {K : ℕ} (p : ℝ) (j : Fin K) :
    independent p (family p j) := by
  apply independent_of_constant_elsewhere p (family p j) (some j)
  intro i hi b
  cases i with
  | none => rfl
  | some k => rw [family_other p (by simp) hi]

lemma family_valid {K : ℕ} {p : ℝ} (hp : 0 < p) (hp1 : p ≤ 1) (j : Fin K) :
    valid p (family p j) {none, some j} := by
  refine valid_pair hp hp1 _ (by simp) le_rfl rfl (family_spike p j) ?_ (by simp)
  intro i hi
  have h : i ≠ none ∧ i ≠ some j := by simpa using hi
  exact family_other p h.1 h.2

lemma family_success_mem {K : ℕ} {p : ℝ} (hp : 0 < p) (hp1 : p ≤ 1)
    (j : Fin K) (T : Finset (Option (Fin K))) (h : residual p (family p j) T < 2) :
    some j ∈ T := by
  by_contra hj
  have hs : avg p (family p j (some j)) = 2 := by rw [family_spike, avg_spike hp]
  have hn (i : Option (Fin K)) : 0 ≤ avg p (family p j i) := by
    have hnonneg := (family_valid hp hp1 j).1
    unfold avg
    exact add_nonneg (mul_nonneg (sub_nonneg.mpr hp1) (hnonneg i false))
      (mul_nonneg hp.le (hnonneg i true))
  have hle : avg p (family p j (some j)) ≤ residual p (family p j) T :=
    single_le_sum (fun i _ => hn i) (mem_compl.mpr hj)
  linarith

lemma inclusion_bound {r K : ℕ} (hK : 0 < K) {d : Rule r K}
    (hd : validRule d) (x : Fin r → Option (Fin K) → ℝ) :
    ∃ j : Fin K, (∑ T : Finset (Option (Fin K)), if some j ∈ T then d x T else 0)
      ≤ 4 / (K : ℝ) := by
  classical
  have hKreal : (0 : ℝ) < K := by exact_mod_cast hK
  have hcard (T : Finset (Option (Fin K))) :
      (univ.filter fun j : Fin K => some j ∈ T).card ≤ T.card :=
    card_le_card_of_injOn some
      (fun j hj => (mem_filter.mp (show j ∈ univ.filter (fun j => some j ∈ T) from hj)).2)
      (Option.some_injective (Fin K)).injOn
  have hterm (T : Finset (Option (Fin K))) :
      (∑ j : Fin K, if some j ∈ T then d x T else 0) ≤ 4 * d x T := by
    rw [← sum_filter, sum_const, nsmul_eq_mul]
    by_cases hT : T.card ≤ 4
    · exact mul_le_mul_of_nonneg_right (by exact_mod_cast (hcard T).trans hT) (hd.1 x T)
    · rw [hd.2.2 x T (lt_of_not_ge hT), mul_zero, mul_zero]
  -- Count each retained vertex once, then average over the hidden vertex.
  have hsum :
      (∑ j : Fin K, ∑ T : Finset (Option (Fin K)), if some j ∈ T then d x T else 0) ≤
        ∑ _j : Fin K, (4 / (K : ℝ)) := by
    rw [sum_comm, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_div_cancel₀ _ hKreal.ne']
    calc
      (∑ T : Finset (Option (Fin K)), ∑ j : Fin K, if some j ∈ T then d x T else 0) ≤
          ∑ T : Finset (Option (Fin K)), 4 * d x T := sum_le_sum fun T _ => hterm T
      _ = 4 := by rw [← mul_sum, hd.2.1 x, mul_one]
  have hne : (univ : Finset (Fin K)).Nonempty := ⟨⟨0, hK⟩, mem_univ _⟩
  obtain ⟨j, _, hj⟩ := exists_le_of_sum_le hne hsum
  exact ⟨j, hj⟩

lemma family_bound {r K : ℕ} (hK : 0 < K) {p : ℝ} (hp : 0 < p) (hp1 : p ≤ 1)
    {d : Rule r K} (hd : validRule d) :
    ∃ j : Fin K, independent p (family p j) ∧ valid p (family p j) {none, some j} ∧
      success d p (family p j) ≤ (r : ℝ) * p + 4 / (K : ℝ) := by
  classical
  -- Every hidden vertex gives this same array when all draws are false.
  let x : Fin r → Option (Fin K) → ℝ := fun _ i => if i = none then 100 / p else 0
  obtain ⟨j, hj⟩ := inclusion_bound hK hd x
  refine ⟨j, family_independent p j, family_valid hp hp1 j, ?_⟩
  let z : Fin r → Bool := fun _ => false
  let weight (bits : Fin r → Bool) := ∏ t, bern p (bits t)
  let score (bits : Fin r → Bool) := ∑ T : Finset (Option (Fin K)),
    if residual p (family p j) T < 2 then d (fun t i => family p j i (bits t)) T else 0
  let q := ∑ T : Finset (Option (Fin K)), if some j ∈ T then d x T else 0
  have hq : 0 ≤ q := sum_nonneg fun T _ => by split <;> simp [hd.1]
  have hweight (bits : Fin r → Bool) : 0 ≤ weight bits := by
    apply prod_nonneg
    intro t _
    cases bits t <;> simp [bern, hp.le, sub_nonneg.mpr hp1]
  have htotal : ∑ bits, weight bits = 1 := by
    dsimp only [weight]
    rw [← Fintype.prod_sum (fun (_ : Fin r) b => bern p b)]
    have hbern : ∑ b : Bool, bern p b = 1 := by rw [Fintype.sum_bool]; simp [bern]
    simp only [hbern, prod_const_one]
  have hscore (bits : Fin r → Bool) : score bits ≤ 1 := by
    unfold score
    rw [← hd.2.1 (fun t i => family p j i (bits t))]
    apply sum_le_sum
    intro T _
    split
    · exact le_rfl
    · exact hd.1 _ _
  have hx : (fun t i => family p j i (z t)) = x := by
    funext t i
    cases i <;> simp [x, z, family]
  have hscorez : score z ≤ q := by
    dsimp only [score, q]
    rw [hx]
    apply sum_le_sum
    intro T _
    by_cases h : residual p (family p j) T < 2
    · rw [if_pos h, if_pos (family_success_mem hp hp1 j T h)]
    · rw [if_neg h]
      split <;> simp [hd.1]
  have hwz : weight z ≤ 1 := by
    rw [← htotal]
    exact single_le_sum (fun b _ => hweight b) (mem_univ z)
  have hzmass : weight z = (1 - p) ^ r := by simp [weight, z, bern]
  have hbern := one_add_mul_sub_le_pow (a := 1 - p) (by linarith : -1 ≤ 1 - p) r
  -- The remaining samples have total probability at most r * p.
  have hrest : (∑ bits ∈ univ.erase z, weight bits) ≤ (r : ℝ) * p := by
    have heq := sum_erase_add univ weight (mem_univ z)
    rw [htotal, hzmass] at heq
    linarith
  change (∑ bits, weight bits * score bits) ≤ _
  rw [← sum_erase_add univ (fun bits => weight bits * score bits) (mem_univ z)]
  calc
    _ ≤ (∑ bits ∈ univ.erase z, weight bits) + q := by
      apply add_le_add
      · exact sum_le_sum fun bits _ => mul_le_of_le_one_right (hweight bits) (hscore bits)
      · exact (mul_le_mul_of_nonneg_left hscorez (hweight z)).trans (mul_le_of_le_one_left hq hwz)
    _ ≤ _ := add_le_add hrest hj

end OMA.Mo215012

open OMA.Mo215012

theorem OMA.solution : type_of% @OMA.S_mo_215012.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro p hp hp1
    refine ⟨?_, fixed_valid hp hp1, ?_⟩
    · apply independent_of_constant_elsewhere p (fixedFive p) 1
      intro i hi b
      by_cases h : i = 0
      · subst i
        rw [fixed_anchor]
      · rw [fixed_other p h hi]
    · intro select hselect
      simp only [Fintype.sum_bool, fixed_topFour hp hp1 _ (hselect _), bern,
        if_true, Bool.false_eq_true, if_false, add_zero]
  · intro K r p hK hp hp1 d hd
    exact family_bound hK hp hp1 hd
  · intro r ε hε
    obtain ⟨K, hK⟩ := exists_nat_gt (8 / ε)
    have hKpos : (0 : ℝ) < K := (div_pos (by norm_num) hε).trans hK
    have hKnat : 0 < K := by exact_mod_cast hKpos
    have hsmallK : 4 / (K : ℝ) < ε / 2 := by
      apply (div_lt_iff₀ hKpos).2
      have hk := (div_lt_iff₀ hε).1 hK
      linarith
    let p := min 1 (ε / (2 * ((r : ℝ) + 1)))
    have hr : (0 : ℝ) ≤ r := Nat.cast_nonneg _
    have hr1 : (0 : ℝ) < (r : ℝ) + 1 := by linarith
    have hp : 0 < p := lt_min (by norm_num) (div_pos hε (mul_pos (by norm_num) hr1))
    have hp1 : p ≤ 1 := min_le_left _ _
    have hsmallp : (r : ℝ) * p < ε / 2 := by
      have hle : p ≤ ε / (2 * ((r : ℝ) + 1)) := min_le_right _ _
      have hmul := (le_div_iff₀ (mul_pos (by norm_num : (0 : ℝ) < 2) hr1)).1 hle
      nlinarith
    refine ⟨K, p, hKnat, hp, hp1, ?_⟩
    intro d hd
    obtain ⟨j, hind, hvalid, hsuccess⟩ := family_bound hKnat hp hp1 hd
    exact ⟨j, hind, hvalid, hsuccess.trans_lt (by linarith)⟩
