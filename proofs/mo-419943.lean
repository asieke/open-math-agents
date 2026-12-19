import OMAStatements.S_mo_419943
import Mathlib

open OMA.S_mo_419943
open Finset
private def base (A B : Finset ℕ) : ℚ := 1 / ((A.card : ℚ) * B.card)

private lemma uniform (A B : Finset ℕ) (ha : A.Nonempty) (hb : B.Nonempty) :
    tables A B (fun _ _ => base A B) := by
  have ap : (0 : ℚ) < A.card := by exact_mod_cast card_pos.mpr ha
  have bp : (0 : ℚ) < B.card := by exact_mod_cast card_pos.mpr hb
  refine ⟨fun _ _ _ _ => by unfold base; positivity, ?_, ?_⟩
  · intro i _
    simp only [sum_const, nsmul_eq_mul, base]
    field_simp
  · intro i _
    simp only [sum_const, nsmul_eq_mul, base]
    field_simp

private lemma joint_uniform (A B : Finset ℕ) (x y : ℕ) :
    joint A B (fun _ _ => base A B) x y = tail A x * tail B y := by
  simp only [joint, base, sum_const, nsmul_eq_mul, tail, div_eq_mul_inv, mul_inv_rev]
  ring

private lemma factor_if_small {A B : Finset ℕ} (ha : A.Nonempty) (hb : B.Nonempty)
    {w : ℕ → ℕ → ℚ} (hw : tables A B w) (hs : A.card = 1 ∨ B.card = 1) (m : ℕ) :
    factors A B m w := by
  have h : ∀ i ∈ A, ∀ j ∈ B, w i j = base A B := by
    rcases hs with h|h
    · obtain ⟨a,rfl⟩ := card_eq_one.mp h
      intro i hi j hj
      obtain rfl := mem_singleton.mp hi
      simpa [base] using hw.2.2 j hj
    · obtain ⟨b,rfl⟩ := card_eq_one.mp h
      intro i hi j hj
      obtain rfl := mem_singleton.mp hj
      simpa [base] using hw.2.1 i hi
  intro x y
  rw [← mul_pow, ← joint_uniform]
  congr 1
  exact sum_congr rfl fun i hi => sum_congr rfl fun j hj =>
    h i (mem_filter.mp hi).1 j (mem_filter.mp hj).1

private def signAt (a b i : ℕ) : ℚ :=
  (if i = b then 1 else 0) - (if i = a then 1 else 0)

private lemma balanced {A : Finset ℕ} (hc : 2 ≤ A.card) :
    ∃ (s : ℕ → ℚ) (x : ℕ), (∀ i, s i = 0 ∨ s i = 1 ∨ s i = -1) ∧
    (∑ i ∈ A, s i) = 0 ∧ (∑ i ∈ above A x, s i) = 1 := by
  obtain ⟨a,ha,b,hb,hab⟩ := one_lt_card.mp hc
  obtain ⟨a,ha,b,hb,hab⟩ : ∃ a ∈ A, ∃ b ∈ A, a < b := by
    rcases lt_or_gt_of_ne hab with h|h
    · exact ⟨a,ha,b,hb,h⟩
    · exact ⟨b,hb,a,ha,h⟩
  refine ⟨signAt a b, a, ?_, ?_, ?_⟩
  · intro i
    unfold signAt
    split_ifs <;> norm_num
  · simp [signAt, sum_sub_distrib, ha, hb]
  · simp [signAt, sum_sub_distrib, above, hb, hab]

private lemma dependent {A B : Finset ℕ} (ha : 2 ≤ A.card) (hb : 2 ≤ B.card) (m : ℕ) :
    ∃ w, tables A B w ∧ ¬factors A B (m+1) w := by
  obtain ⟨s,x,hs,sa,sx⟩ := balanced ha
  obtain ⟨t,y,ht,tb,ty⟩ := balanced hb
  have ap : 0 < A.card := by omega
  have bp : 0 < B.card := by omega
  have pos : 0 < base A B := by unfold base; positivity
  have hu := uniform A B (card_pos.mp ap) (card_pos.mp bp)
  let w := fun i j => base A B + (s i * t j) * base A B
  refine ⟨w, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro i _ j _
    rcases hs i with h|h|h <;> rcases ht j with k|k|k <;>
      simp [w, h, k] <;> linarith
  · intro i hi
    simpa only [w, sum_add_distrib, ← sum_mul, ← mul_sum, tb, mul_zero, zero_mul, add_zero]
      using hu.2.1 i hi
  · intro j hj
    simpa only [w, sum_add_distrib, ← sum_mul, sa, zero_mul, add_zero] using hu.2.2 j hj
  · intro hf
    have e : joint A B w x y = tail A x * tail B y + base A B := by
      rw [← joint_uniform]
      simp only [joint, w, sum_add_distrib, ← sum_mul, ← mul_sum, sx, ty, one_mul]
    have he := hf x y
    rw [e, ← mul_pow] at he
    exact (pow_lt_pow_left₀ (lt_add_of_pos_right (tail A x * tail B y) pos)
      (by unfold tail; positivity) (Nat.succ_ne_zero m)).ne' he

private lemma next_spec (p : ℕ) : p + 1 ≤ next p ∧ (next p).Prime :=
  Nat.find_spec (Nat.exists_infinite_primes (p+1))

private lemma min_support (p : ℕ) (hp : 3 ≤ p) :
    next p ∈ support (primorial p) ∧ ∀ i ∈ support (primorial p), next p ≤ i := by
  have lower : ∀ i, 1 < i → Nat.Coprime i (primorial p) → next p ≤ i := by
    intro i hi hcop
    have hf := Nat.minFac_prime (show i ≠ 1 by omega)
    have hnd := hf.coprime_iff_not_dvd.mp (hcop.of_dvd_left (Nat.minFac_dvd i))
    have hlt := lt_of_not_ge (mt hf.dvd_primorial_iff.mpr hnd)
    exact le_trans (Nat.find_min' (Nat.exists_infinite_primes (p+1)) ⟨hlt,hf⟩)
      (Nat.minFac_le (by omega))
  have hn : 3 ≤ primorial p :=
    Nat.le_of_dvd (primorial_pos p) (Nat.prime_three.dvd_primorial_iff.mpr hp)
  have hle := lower (primorial p - 1) (by omega)
    ((Nat.coprime_self_sub_left (by omega : 1 ≤ primorial p)).mpr (Nat.coprime_one_left _))
  obtain ⟨hlt,hq⟩ := next_spec p
  refine ⟨mem_filter.mpr ⟨mem_range.mpr (by omega), hq.one_lt, ?_⟩, ?_⟩
  · rw [hq.coprime_iff_not_dvd, hq.dvd_primorial_iff]
    omega
  · intro i hi
    exact lower i (mem_filter.mp hi).2.1 (mem_filter.mp hi).2.2

private lemma card_draw (A : Finset ℕ) (m : ℕ) :
    (draws A m).card = A.card ^ (m+1) := by
  simp [draws, Fintype.card_piFinset]

private lemma mean_bounds (N q m : ℕ) (hq : q ∈ support N)
    (hmin : ∀ i ∈ support N, q ≤ i) :
    (q : ℚ) ≤ mean N m ∧ mean N m ≤ q + tolerance N m := by
  let A := support N
  let D := draws A m
  let E := draws (A.erase q) m
  have hp : 0 < A.card := card_pos.mpr ⟨q,hq⟩
  have hden : 0 < (A.card : ℚ)^(m+1) := by positivity
  have cd : (D.card : ℚ) = (A.card : ℚ)^(m+1) := by exact_mod_cast card_draw A m
  have ce : (E.card : ℚ) = ((A.card - 1 : ℕ) : ℚ)^(m+1) := by
    exact_mod_cast (card_draw (A.erase q) m).trans (by rw [card_erase_of_mem hq])
  have he : E ⊆ D := by
    intro f hf
    exact Fintype.mem_piFinset.mpr fun i => (mem_erase.mp (Fintype.mem_piFinset.mp hf i)).2
  have hsum : (∑ f ∈ D, (q : ℚ)) = q * (A.card : ℚ)^(m+1) := by
    rw [sum_const, nsmul_eq_mul, cd, mul_comm]
  constructor
  · apply (le_div_iff₀ hden).mpr
    rw [← hsum]
    refine sum_le_sum fun f hf => ?_
    exact_mod_cast (show q ≤ low f from le_inf' _ _ fun i _ =>
      hmin _ (Fintype.mem_piFinset.mp hf i))
  · apply (div_le_iff₀ hden).mpr
    calc
      _ ≤ ∑ f ∈ D, ((q : ℚ) + if f ∈ E then (N : ℚ) else 0) := by
        refine sum_le_sum fun f hf => ?_
        have hd : ∀ i, f i ∈ A := Fintype.mem_piFinset.mp hf
        have hl : ∀ i, low f ≤ f i := fun i => inf'_le f (mem_univ i)
        split
        · have hN := mem_range.mp (mem_filter.mp (hd 0)).1
          have : low f ≤ N := Nat.le_of_lt_succ (lt_of_le_of_lt (hl 0) hN)
          exact le_add_of_nonneg_of_le (by positivity) (by exact_mod_cast this)
        · next hn =>
          have : low f ≤ q := by
            by_contra! h
            exact hn (Fintype.mem_piFinset.mpr fun i =>
              mem_erase.mpr ⟨(h.trans_le (hl i)).ne', hd i⟩)
          rw [add_zero]
          exact_mod_cast this
      _ = _ := by
        have hf : D.filter (fun f => f ∈ E) = E := by
          ext f
          exact mem_filter.trans ⟨And.right, fun h => ⟨he h,h⟩⟩
        rw [sum_add_distrib, hsum, ← sum_filter, hf, sum_const, nsmul_eq_mul, ce]
        change _ = ((q : ℚ) + N * ((((A.card-1 : ℕ) : ℚ)/A.card)^(m+1))) * _
        rw [div_pow]
        field_simp

theorem OMA.solution : type_of% @OMA.S_mo_419943.main := by
  constructor
  · intro p q _ _ hp hq _ m
    let A := support (primorial p)
    let B := support (primorial q)
    have ha : A.Nonempty := ⟨_, (min_support p hp).1⟩
    have hb : B.Nonempty := ⟨_, (min_support q hq).1⟩
    refine ⟨⟨_, uniform A B ha hb, fun x y => ?_⟩, ?_, fun h => dependent h.1 h.2 m⟩
    · rw [joint_uniform, mul_pow]
    · rintro ⟨w,hw,hf⟩
      change 2 ≤ A.card ∧ 2 ≤ B.card
      have := card_pos.mpr ha
      have := card_pos.mpr hb
      by_contra h
      exact hf (factor_if_small ha hb hw (by omega) _)
  · intro p _ hp m
    have hq : 3 ≤ next p := le_trans hp (Nat.le_of_succ_le (next_spec p).1)
    have h := mean_bounds _ _ m (min_support p hp).1 (min_support p hp).2
    have k := mean_bounds _ _ m (min_support _ hq).1 (min_support _ hq).2
    dsimp only
    constructor <;> linarith
