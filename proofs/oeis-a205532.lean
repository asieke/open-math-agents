import OMAStatements.S_oeis_a205532

namespace OMAH

open Polynomial
open OMA.S_oeis_a205532

theorem frob (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (c : ZMod p) (hD : ¬ IsSquare (c ^ 2 - 4)) :
    ((X + 2 : (ZMod p)[X]) ^ (p + 1)) %ₘ (X ^ 2 - C c * X + 1) = C (5 + 2 * c) := by
  set f : (ZMod p)[X] := X ^ 2 - C c * X + 1 with hf
  have hmon : f.Monic := by rw [hf]; monicity!
  have hdeg : f.degree = 2 := by rw [hf]; compute_degree!
  have hdeg0 : f.degree ≠ 0 := by rw [hdeg]; norm_num
  have hodd : Odd p := (Fact.out : p.Prime).odd_of_ne_two hp2
  obtain ⟨k, hk⟩ := hodd
  have hpk : p / 2 = k := by omega
  have hD0 : c ^ 2 - 4 ≠ 0 := fun h => hD (by rw [h]; exact ⟨0, by simp⟩)
  have hEuler : (c ^ 2 - 4) ^ k = -1 := by
    rw [← hpk]
    rcases ZMod.pow_div_two_eq_neg_one_or_one p hD0 with h | h
    · exact absurd ((ZMod.euler_criterion p hD0).2 h) hD
    · exact h
  have key : ((X + 2 : (ZMod p)[X]) ^ (p + 1)) %ₘ f = C (5 + 2 * c) %ₘ f := by
    apply modByMonic_eq_of_dvd_sub hmon
    rw [← AdjoinRoot.mk_eq_mk]
    have hinj : Function.Injective (algebraMap (ZMod p) (AdjoinRoot f)) :=
      AdjoinRoot.of.injective_of_degree_ne_zero hdeg0
    have hchar : CharP (AdjoinRoot f) p := charP_of_injective_algebraMap hinj p
    set R := AdjoinRoot f
    set r : R := AdjoinRoot.root f with hrdef
    have hr : r ^ 2 = algebraMap (ZMod p) R c * r - 1 := by
      have := AdjoinRoot.eval₂_root f
      simp only [hf, eval₂_add, eval₂_sub, eval₂_pow, eval₂_X, eval₂_mul, eval₂_C, eval₂_one] at this
      rw [AdjoinRoot.algebraMap_eq]
      linear_combination this
    have h2 : (2 : R) = algebraMap (ZMod p) R 2 := (map_ofNat _ 2).symm
    have h2u : IsUnit (2 : R) := by
      rw [h2]
      refine (isUnit_iff_ne_zero.2 ?_).map _
      intro h
      have : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h
      rw [ZMod.natCast_eq_zero_iff] at this
      have := Nat.le_of_dvd (by norm_num) this
      have := (Fact.out : p.Prime).two_le
      omega
    -- delta
    have hdel2 : (2 * r - algebraMap (ZMod p) R c) ^ 2 = algebraMap (ZMod p) R (c ^ 2 - 4) := by
      simp only [map_sub, map_pow, map_ofNat]
      linear_combination 4 * hr
    have hdelp : (2 * r - algebraMap (ZMod p) R c) ^ p = - (2 * r - algebraMap (ZMod p) R c) := by
      have e : ∀ z : R, z ^ p = (z ^ 2) ^ k * z := fun z => by
        rw [← pow_mul, ← pow_succ, ← hk]
      rw [e, hdel2, ← map_pow, hEuler]
      simp only [map_neg, map_one]
      ring
    have hfrob : (2 * r - algebraMap (ZMod p) R c) ^ p = 2 * r ^ p - algebraMap (ZMod p) R c := by
      rw [sub_pow_char, mul_pow, h2, ← map_pow, ← map_pow, ZMod.pow_card, ZMod.pow_card, ← h2]
    have hrp : r ^ p = algebraMap (ZMod p) R c - r := by
      have h3 : (2 : R) * r ^ p = 2 * (algebraMap (ZMod p) R c - r) := by
        rw [hfrob] at hdelp
        linear_combination hdelp
      exact h2u.mul_left_cancel h3
    have hmain : (r + 2) ^ (p + 1) = algebraMap (ZMod p) R (5 + 2 * c) := by
      rw [pow_succ]
      have : (r + 2) ^ p = r ^ p + 2 := by
        rw [add_pow_char, h2, ← map_pow, ZMod.pow_card]
      rw [this, hrp]
      simp only [map_add, map_mul, map_ofNat]
      linear_combination (-1 : R) * hr
    calc AdjoinRoot.mk f ((X + 2 : (ZMod p)[X]) ^ (p + 1)) = (r + 2) ^ (p + 1) := by
          simp only [map_pow, map_add, AdjoinRoot.mk_X, hrdef, map_ofNat]
      _ = algebraMap (ZMod p) R (5 + 2 * c) := hmain
      _ = AdjoinRoot.mk f (C (5 + 2 * c)) := by
          rw [AdjoinRoot.algebraMap_eq]; simp
  rw [key, (modByMonic_eq_self_iff hmon).2]
  rw [hdeg]
  exact lt_of_le_of_lt degree_C_le (by norm_num)


theorem jac_neg_iff (p : ℕ) [Fact p.Prime] (D : ℤ) :
    jacobiSym D p = -1 ↔ ¬ IsSquare (D : ZMod p) := by
  rw [← jacobiSym.legendreSym.to_jacobiSym, legendreSym.eq_neg_one_iff]

theorem test_iff (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (y : ℕ) :
    test p y ↔ jacobiSym ((y : ℤ) ^ 2 - 4) p = -1 := by
  have hk : ∀ D : ℤ, kron D p = jacobiSym D p := fun D => by simp [kron, hp2]
  constructor
  · intro h
    rw [← hk]; exact h.1
  · intro h
    have hns : ¬ IsSquare (((y : ZMod p)) ^ 2 - 4) := by
      have := (jac_neg_iff p _).1 h
      simpa using this
    refine ⟨by rw [hk]; exact h, frob p hp2 _ hns, ?_⟩
    have hns' : ¬ IsSquare (((-(y : ZMod p))) ^ 2 - 4) := by
      simpa using hns
    have := frob p hp2 _ hns'
    simpa [sub_eq_add_neg, C_neg, mul_comm] using this

theorem a_eq_of (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (y : ℕ) (hy : y ≤ p)
    (hj : jacobiSym ((y : ℤ) ^ 2 - 4) p = -1)
    (hmin : ∀ z : ℕ, z < y → jacobiSym ((z : ℤ) ^ 2 - 4) p ≠ -1) :
    a205535 p = (y : ℤ) := by
  letI : DecidablePred (fun n => n ≤ p ∧ test p n) := fun a => Classical.propDecidable _
  have hex : ∃ y : ℕ, y ≤ p ∧ test p y := ⟨y, hy, (test_iff p hp2 y).2 hj⟩
  unfold a205535
  rw [dif_pos hex]
  congr 1
  refine le_antisymm (Nat.find_min' hex ⟨hy, (test_iff p hp2 y).2 hj⟩) ?_
  by_contra hlt
  rw [not_le] at hlt
  exact hmin _ hlt ((test_iff p hp2 _).1 (Nat.find_spec hex).2)

theorem a_le (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (y : ℕ) (hy : y ≤ p)
    (hj : jacobiSym ((y : ℤ) ^ 2 - 4) p = -1) : a205535 p ≤ y := by
  letI : DecidablePred (fun n => n ≤ p ∧ test p n) := fun a => Classical.propDecidable _
  have hex : ∃ y : ℕ, y ≤ p ∧ test p y := ⟨y, hy, (test_iff p hp2 y).2 hj⟩
  unfold a205535
  rw [dif_pos hex]
  exact_mod_cast Nat.find_min' hex ⟨hy, (test_iff p hp2 y).2 hj⟩

theorem a_le_p (p : ℕ) : a205535 p ≤ p := by
  letI : DecidablePred (fun n => n ≤ p ∧ test p n) := fun a => Classical.propDecidable _
  unfold a205535
  split_ifs with h
  · exact_mod_cast (Nat.find_spec h).1
  · omega


theorem modC {R : Type*} [CommRing R] [Nontrivial R] (f : R[X]) (hmon : f.Monic)
    (hdeg : 0 < f.degree) (c : R) : C c %ₘ f = C c :=
  (modByMonic_eq_self_iff hmon).2 (lt_of_le_of_lt degree_C_le hdeg)

theorem test_two_one : test 2 1 := by
  refine ⟨?_, ?_, ?_⟩
  · unfold kron
    simp only [if_true]
    decide +kernel
  · have h2 : (2 : (ZMod 2)[X]) = 0 := by
      have := CharP.cast_eq_zero ((ZMod 2)[X]) 2
      simpa using this
    have h7 : (5 + 2 * ((1 : ℕ) : ZMod 2)) = 1 := by decide
    have hmon : (X ^ 2 - C ((1 : ℕ) : ZMod 2) * X + 1 : (ZMod 2)[X]).Monic := by monicity!
    rw [modByMonic_eq_of_dvd_sub hmon (p₂ := C (5 + 2 * ((1 : ℕ) : ZMod 2)))
      ⟨X + 1, by
        rw [h7]
        simp only [Nat.cast_one, C_1]
        rw [h2]
        linear_combination (-1 : (ZMod 2)[X]) * h2⟩]
    have hd : (X ^ 2 - C ((1 : ℕ) : ZMod 2) * X + 1 : (ZMod 2)[X]).degree = 2 := by compute_degree!
    exact modC _ hmon (by rw [hd]; norm_num) _
  · have h2 : (2 : (ZMod 2)[X]) = 0 := by
      have := CharP.cast_eq_zero ((ZMod 2)[X]) 2
      simpa using this
    have h7 : (5 - 2 * ((1 : ℕ) : ZMod 2)) = 1 := by decide
    have hmon : (X ^ 2 + C ((1 : ℕ) : ZMod 2) * X + 1 : (ZMod 2)[X]).Monic := by monicity!
    rw [modByMonic_eq_of_dvd_sub hmon (p₂ := C (5 - 2 * ((1 : ℕ) : ZMod 2)))
      ⟨X - 1, by
        rw [h7]
        simp only [Nat.cast_one, C_1]
        rw [h2]
        ring⟩]
    have hd : (X ^ 2 + C ((1 : ℕ) : ZMod 2) * X + 1 : (ZMod 2)[X]).degree = 2 := by compute_degree!
    exact modC _ hmon (by rw [hd]; norm_num) _

theorem not_test_two_zero : ¬ test 2 0 := by
  intro h
  have := h.1
  unfold kron at this
  simp only [if_true] at this
  revert this
  decide +kernel


theorem jac_ne_zero (p : ℕ) [Fact p.Prime] (m : ℤ) (hm : m ≠ 0) (hlt : m.natAbs < p) :
    jacobiSym m p ≠ 0 := by
  rw [← jacobiSym.legendreSym.to_jacobiSym, Ne, legendreSym.eq_zero_iff,
    ZMod.intCast_zmod_eq_zero_iff_dvd]
  intro h
  have h1 : p ∣ m.natAbs := Int.natCast_dvd.1 h
  have := Nat.le_of_dvd (Int.natAbs_pos.2 hm) h1
  omega

theorem b_mem (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) :
    ∃ k : ℕ, 1 ≤ k ∧ k < p ∧ jacobiSym (k : ℤ) p = -1 := by
  have hch : ringChar (ZMod p) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; exact hp2
  obtain ⟨x, hx⟩ := FiniteField.exists_nonsquare hch
  refine ⟨x.val, ?_, ZMod.val_lt x, ?_⟩
  · rcases Nat.eq_zero_or_pos x.val with h | h
    · exfalso; apply hx
      have : x = 0 := (ZMod.val_eq_zero x).1 h
      rw [this]; exact ⟨0, by simp⟩
    · exact h
  · rw [jac_neg_iff]
    simpa using hx

/-- the leastNonres facts -/
theorem b_facts (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) :
    1 ≤ leastNonres p ∧ leastNonres p < p ∧
    (jacobiSym (leastNonres p : ℤ) p = -1 ∨ jacobiSym (-(leastNonres p : ℤ)) p = -1) ∧
    ∀ j : ℕ, 1 ≤ j → j < leastNonres p →
      jacobiSym (j : ℤ) p ≠ -1 ∧ jacobiSym (-(j : ℤ)) p ≠ -1 := by
  obtain ⟨k, hk1, hkp, hk⟩ := b_mem p hp2
  have hne : {k : ℕ | 1 ≤ k ∧ (jacobiSym (k : ℤ) p = -1 ∨ jacobiSym (-(k : ℤ)) p = -1)}.Nonempty :=
    ⟨k, hk1, Or.inl hk⟩
  have hmem := Nat.sInf_mem hne
  refine ⟨hmem.1, ?_, hmem.2, ?_⟩
  · exact lt_of_le_of_lt (Nat.sInf_le ⟨hk1, Or.inl hk⟩) hkp
  · intro j hj1 hjb
    have := Nat.notMem_of_lt_sInf (s := {k : ℕ | 1 ≤ k ∧ (jacobiSym (k : ℤ) p = -1 ∨ jacobiSym (-(k : ℤ)) p = -1)}) hjb
    simp only [Set.mem_setOf_eq, not_and, not_or] at this
    exact this hj1

theorem res_of_lt (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (m : ℤ) (hm : m ≠ 0)
    (hlt : m.natAbs < leastNonres p) : jacobiSym m p = 1 := by
  obtain ⟨hb1, hbp, -, hmin⟩ := b_facts p hp2
  have hne := jac_ne_zero p m hm (by omega)
  have h := hmin m.natAbs (Int.natAbs_pos.2 hm) hlt
  have hne1 : jacobiSym m p ≠ -1 := by
    rcases Int.natAbs_eq m with e | e
    · rw [e]; exact h.1
    · rw [e]; exact h.2
  rcases jacobiSym.trichotomy m p with h0 | h0 | h0
  · exact absurd h0 hne
  · exact h0
  · exact absurd h0 hne1

theorem a_of_b_ge5 (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (h5 : 5 ≤ leastNonres p) :
    a205535 p = ((leastNonres p : ℕ) : ℤ) - 2 := by
  obtain ⟨hb1, hbp, hN, hmin⟩ := b_facts p hp2
  set b := leastNonres p with hb
  have hm1 : jacobiSym (-1 : ℤ) p = 1 := res_of_lt p hp2 (-1) (by norm_num) (by simp; omega)
  have hJb : jacobiSym (b : ℤ) p = -1 := by
    rcases hN with h | h
    · exact h
    · rw [neg_eq_neg_one_mul, jacobiSym.mul_left, hm1, one_mul] at h; exact h
  have hy : ((b - 2 : ℕ) : ℤ) = (b : ℤ) - 2 := by omega
  have := a_eq_of p hp2 (b - 2) (by omega) ?_ ?_
  · rw [this, hy]
  · have e : (((b - 2 : ℕ) : ℤ)) ^ 2 - 4 = ((b : ℤ) - 4) * b := by rw [hy]; ring
    rw [e, jacobiSym.mul_left, hJb, res_of_lt p hp2 ((b : ℤ) - 4) (by omega) (by omega)]
    norm_num
  · intro z hz hJ
    have e : (z : ℤ) ^ 2 - 4 = ((z : ℤ) - 2) * ((z : ℤ) + 2) := by ring
    rw [e, jacobiSym.mul_left] at hJ
    have h2 := res_of_lt p hp2 ((z : ℤ) + 2) (by omega) (by omega)
    rw [h2, mul_one] at hJ
    by_cases hz2 : (z : ℤ) - 2 = 0
    · rw [hz2, jacobiSym.zero_left (by have := (Fact.out : p.Prime).two_le; omega)] at hJ
      norm_num at hJ
    · rw [res_of_lt p hp2 _ hz2 (by omega)] at hJ
      norm_num at hJ

theorem a_le6_of_b_le4 (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (h4 : leastNonres p ≤ 4) :
    a205535 p ≤ 6 := by
  obtain ⟨hb1, hbp, hN, hmin⟩ := b_facts p hp2
  have hp3 : 3 ≤ p := by
    have := (Fact.out : p.Prime).two_le; omega
  have hJ2ne := jac_ne_zero p 2 (by norm_num) (by simp; omega)
  have hsq : jacobiSym (2 : ℤ) p * jacobiSym (2 : ℤ) p = 1 := by
    rcases jacobiSym.trichotomy (2 : ℤ) p with h | h | h
    · exact absurd h hJ2ne
    · rw [h]; norm_num
    · rw [h]; norm_num
  have hm1ne := jac_ne_zero p (-1) (by norm_num) (by simp; omega)
  by_cases hA : jacobiSym (-1 : ℤ) p = -1
  · -- y = 0
    have := a_le p hp2 0 (by omega) (by
      have e : (((0 : ℕ) : ℤ)) ^ 2 - 4 = (-1) * (2 * 2) := by norm_num
      rw [e, jacobiSym.mul_left, jacobiSym.mul_left, hA, hsq]; norm_num)
    omega
  · have hm1 : jacobiSym (-1 : ℤ) p = 1 := by
      rcases jacobiSym.trichotomy (-1 : ℤ) p with h | h | h
      · exact absurd h hm1ne
      · exact h
      · exact absurd h hA
    by_cases hB : jacobiSym (3 : ℤ) p = -1
    · have := a_le p hp2 1 (by omega) (by
        have e : (((1 : ℕ) : ℤ)) ^ 2 - 4 = (-1) * 3 := by norm_num
        rw [e, jacobiSym.mul_left, hm1, hB]; norm_num)
      omega
    · have hJ2 : jacobiSym (2 : ℤ) p = -1 := by
        have hneg : ∀ j : ℤ, jacobiSym (-j) p = jacobiSym j p := fun j => by
          rw [neg_eq_neg_one_mul, jacobiSym.mul_left, hm1, one_mul]
        have h4' : jacobiSym ((4 : ℕ) : ℤ) p = 1 := by
          have : jacobiSym ((4 : ℕ) : ℤ) p = jacobiSym (2 : ℤ) p * jacobiSym (2 : ℤ) p := by
            rw [← jacobiSym.mul_left]; norm_num
          rw [this, hsq]
        have hN' : jacobiSym (leastNonres p : ℤ) p = -1 := by
          rcases hN with h | h
          · exact h
          · rw [hneg] at h; exact h
        interval_cases hbb : leastNonres p
        · norm_num at hN'
        · exact_mod_cast hN'
        · exact absurd (by exact_mod_cast hN') hB
        · rw [h4'] at hN'; norm_num at hN'
      by_cases h6 : 6 ≤ p
      · have := a_le p hp2 6 h6 (by
          have e : (((6 : ℕ) : ℤ)) ^ 2 - 4 = 2 ^ 5 := by norm_num
          rw [e, jacobiSym.pow_left, hJ2]; norm_num)
        omega
      · have := a_le_p p
        omega


theorem a_two : a205535 2 = 1 := by
  letI : DecidablePred (fun n => n ≤ 2 ∧ test 2 n) := fun a => Classical.propDecidable _
  have hex : ∃ y : ℕ, y ≤ 2 ∧ test 2 y := ⟨1, by norm_num, test_two_one⟩
  unfold a205535
  rw [dif_pos hex]
  have h1 : Nat.find hex ≤ 1 := Nat.find_min' hex ⟨by norm_num, test_two_one⟩
  have h0 : Nat.find hex ≠ 0 := by
    intro h
    have := (Nat.find_spec hex).2
    rw [h] at this
    exact not_test_two_zero this
  have : Nat.find hex = 1 := by omega
  rw [this]; rfl

theorem a_neg (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2)
    (h : ∀ y : ℕ, y ≤ p → jacobiSym ((y : ℤ) ^ 2 - 4) p ≠ -1) : a205535 p = -1 := by
  letI : DecidablePred (fun n => n ≤ p ∧ test p n) := fun a => Classical.propDecidable _
  unfold a205535
  have hex : ¬ ∃ y : ℕ, y ≤ p ∧ test p y := by
    rintro ⟨y, hy, ht⟩
    exact h y hy ((test_iff p hp2 y).1 ht)
  rw [dif_neg hex]

/-! computational layer -/

def nrB (p D : ℕ) : Bool := decide ((D % p) ^ (p / 2) % p = p - 1)

theorem nrB_iff (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (D : ℤ) (n : ℕ)
    (h : (D : ZMod p) = (n : ZMod p)) : jacobiSym D p = -1 ↔ nrB p n = true := by
  have hp3 : 3 ≤ p := by
    have := (Fact.out : p.Prime).two_le; omega
  haveI : Fact (2 < p) := ⟨by omega⟩
  rw [jac_neg_iff, h]
  unfold nrB
  rw [decide_eq_true_eq, ← Nat.pow_mod]
  have hcast : n ^ (p / 2) % p = p - 1 ↔ (n : ZMod p) ^ (p / 2) = -1 := by
    have : ((p - 1 : ℕ) : ZMod p) = -1 := by
      rw [Nat.cast_sub (by omega)]; simp
    rw [← this]
    have e : ((n : ZMod p) ^ (p / 2)) = ((n ^ (p / 2) : ℕ) : ZMod p) := by push_cast; rfl
    rw [e, ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt (show p - 1 < p by omega)]
  rw [hcast]
  by_cases hx : (n : ZMod p) = 0
  · rw [hx]
    have : (0 : ZMod p) ^ (p / 2) = 0 := zero_pow (by omega)
    rw [this]
    constructor
    · intro h'; exact absurd ⟨0, by simp⟩ h'
    · intro h'
      exact absurd h'.symm (neg_ne_zero.2 one_ne_zero)
  · rw [ZMod.euler_criterion p hx]
    rcases ZMod.pow_div_two_eq_neg_one_or_one p hx with h1 | h1
    · rw [h1]; simp only [not_true_eq_false, false_iff]
      exact fun h => ZMod.neg_one_ne_one h.symm
    · rw [h1]; simp only [eq_self_iff_true, iff_true]
      exact fun h => ZMod.neg_one_ne_one h


def IsP (p : ℕ) : Prop := 2 ≤ p ∧ ∀ m < 33, 2 ≤ m → m * m ≤ p → p % m ≠ 0

instance : DecidablePred IsP := fun p => by unfold IsP; infer_instance

theorem isP_iff (p : ℕ) (hp : p < 1089) : IsP p ↔ p.Prime := by
  rw [Nat.prime_def_le_sqrt]
  unfold IsP
  constructor
  · rintro ⟨h2, h⟩
    refine ⟨h2, fun m hm hmp hd => h m ?_ hm ?_ (Nat.mod_eq_zero_of_dvd hd)⟩
    · have := Nat.sqrt_le' p
      have : m * m ≤ p := Nat.le_trans (Nat.mul_le_mul hmp hmp) (Nat.sqrt_le p)
      by_contra hc
      have : 33 * 33 ≤ m * m := Nat.mul_le_mul (by omega) (by omega)
      omega
    · exact Nat.le_trans (Nat.mul_le_mul hmp hmp) (Nat.sqrt_le p)
  · rintro ⟨h2, h⟩
    exact ⟨h2, fun m _ hm2 hmp hmod => h m hm2 (Nat.le_sqrt.2 hmp) (Nat.dvd_of_mod_eq_zero hmod)⟩
def findFrom (P : ℕ → Bool) : ℕ → ℕ → Option ℕ
  | 0, _ => none
  | n + 1, s => if P s then some s else findFrom P n (s + 1)

theorem findFrom_some (P : ℕ → Bool) : ∀ n s z, findFrom P n s = some z →
    s ≤ z ∧ z < s + n ∧ P z = true ∧ ∀ w, s ≤ w → w < z → P w = false := by
  intro n
  induction n with
  | zero => intro s z h; simp [findFrom] at h
  | succ n ih =>
    intro s z h
    unfold findFrom at h
    by_cases hP : P s = true
    · rw [if_pos hP] at h
      cases h
      refine ⟨le_refl _, by omega, hP, ?_⟩
      intro w h1 h2; omega
    · rw [if_neg hP] at h
      obtain ⟨h1, h2, h3, h4⟩ := ih (s + 1) z h
      refine ⟨by omega, by omega, h3, ?_⟩
      intro w hw hwz
      rcases Nat.eq_or_lt_of_le hw with e | e
      · rw [← e]; simpa using hP
      · exact h4 w e hwz

theorem findFrom_none (P : ℕ → Bool) : ∀ n s, findFrom P n s = none →
    ∀ w, s ≤ w → w < s + n → P w = false := by
  intro n
  induction n with
  | zero => intro s h w h1 h2; omega
  | succ n ih =>
    intro s h w h1 h2
    unfold findFrom at h
    by_cases hP : P s = true
    · rw [if_pos hP] at h; cases h
    · rw [if_neg hP] at h
      rcases Nat.eq_or_lt_of_le h1 with e | e
      · rw [← e]; simpa using hP
      · exact ih (s + 1) h w e (by omega)

def af (p : ℕ) : ℤ :=
  if p = 2 then 1 else
    match findFrom (fun y => nrB p (y * y + 4 * (p - 1))) (p + 1) 0 with
    | some y => (y : ℤ)
    | none => -1

def bf (p : ℕ) : ℕ :=
  match findFrom (fun k => nrB p k || nrB p (p - k)) p 1 with
  | some k => k
  | none => 0

theorem jac_y (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (y : ℕ) :
    jacobiSym ((y : ℤ) ^ 2 - 4) p = -1 ↔ nrB p (y * y + 4 * (p - 1)) = true := by
  have hp1 : 1 ≤ p := (Fact.out : p.Prime).one_lt.le
  apply nrB_iff p hp2
  push_cast [Nat.cast_sub hp1]
  have : ((p : ℕ) : ZMod p) = 0 := ZMod.natCast_self p
  rw [this]; ring

theorem a_af (p : ℕ) (hp : p.Prime) : a205535 p = af p := by
  haveI : Fact p.Prime := ⟨hp⟩
  by_cases hp2 : p = 2
  · subst hp2; rw [a_two]; simp [af]
  · unfold af
    rw [if_neg hp2]
    split
    · rename_i y hy
      obtain ⟨h1, h2, h3, h4⟩ := findFrom_some _ _ _ _ hy
      apply a_eq_of p hp2 y (by omega) ((jac_y p hp2 y).2 h3)
      intro z hz hj
      have := h4 z (by omega) hz
      rw [jac_y p hp2 z] at hj
      rw [hj] at this
      exact absurd this (by simp)
    · rename_i hy
      apply a_neg p hp2
      intro y hy' hj
      rw [jac_y p hp2 y] at hj
      have := findFrom_none _ _ _ hy y (by omega) (by omega)
      rw [hj] at this
      exact absurd this (by simp)

theorem nr_k (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (k : ℕ) (hk : k ≤ p) :
    (jacobiSym (k : ℤ) p = -1 ∨ jacobiSym (-(k : ℤ)) p = -1) ↔
      (nrB p k || nrB p (p - k)) = true := by
  rw [Bool.or_eq_true]
  have h1 : jacobiSym (k : ℤ) p = -1 ↔ nrB p k = true := by
    apply nrB_iff p hp2; simp
  have h2 : jacobiSym (-(k : ℤ)) p = -1 ↔ nrB p (p - k) = true := by
    apply nrB_iff p hp2
    push_cast [Nat.cast_sub hk]
    simp
  rw [h1, h2]

theorem b_bf (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) : leastNonres p = bf p := by
  haveI : Fact p.Prime := ⟨hp⟩
  obtain ⟨hb1, hbp, hN, hmin⟩ := b_facts p hp2
  unfold bf
  split
  · rename_i k hk
    obtain ⟨h1, h2, h3, h4⟩ := findFrom_some _ _ _ _ hk
    have hNk : (jacobiSym (k : ℤ) p = -1 ∨ jacobiSym (-(k : ℤ)) p = -1) :=
      (nr_k p hp2 k (by omega)).2 h3
    have hle : leastNonres p ≤ k := by
      unfold leastNonres
      exact Nat.sInf_le ⟨h1, hNk⟩
    rcases Nat.eq_or_lt_of_le hle with e | e
    · exact e
    · exfalso
      have := h4 _ hb1 e
      have h5 := (nr_k p hp2 _ (by omega)).1 hN
      rw [this] at h5
      exact absurd h5 (by simp)
  · rename_i hk
    exfalso
    have := findFrom_none _ _ _ hk (leastNonres p) (le_refl _ |>.trans hb1 |> fun h => by omega) (by omega)
    have h5 := (nr_k p hp2 _ (by omega)).1 hN
    rw [this] at h5
    exact absurd h5 (by simp)


def primesL : List ℕ := (List.range 1010).filter (fun n => decide (IsP n))

theorem mem_primesL (p : ℕ) (h : p < 1010) : p ∈ primesL ↔ p.Prime := by
  unfold primesL
  rw [List.mem_filter, List.mem_range, decide_eq_true_eq, isP_iff p (by omega)]
  simp [h]

def prevS (p : ℕ) : ℕ := if p < 13 then 2 else if p < 61 then 13 else if p < 109 then 61 else 109

def prevB (p : ℕ) : ℕ := if p < 17 then 5 else if p < 73 then 17 else if p < 241 then 73 else 241

theorem CS1 : ∀ p ∈ [2, 13, 61, 109, 1009], ∀ q ∈ primesL, q < p → af q < af p := by
  decide +kernel

theorem CS2 : ∀ p ∈ primesL, p < 1009 → p ∉ [2, 13, 61, 109] → af p ≤ af (prevS p) := by
  decide +kernel

theorem CB1 : ∀ p ∈ [3, 5, 17, 73, 241, 1009], ∀ q ∈ primesL, q ≠ 2 → q < p → bf q < bf p := by
  decide +kernel

theorem CB2 : ∀ p ∈ primesL, p ≠ 2 → p < 1009 → p ∉ [3, 5, 17, 73, 241] → bf p ≤ bf (prevB p) := by
  decide +kernel

theorem CV : af 1009 = 9 ∧ bf 1009 = 11 := by decide +kernel


theorem count_shift (P Q : ℕ → Prop) [DecidablePred P] [DecidablePred Q] (n c : ℕ)
    (hP : Nat.count P n = c) (hQ : Nat.count Q n = c + 1)
    (hPQ : ∀ p, n ≤ p → (P p ↔ Q p)) :
    ∀ t, Nat.count Q (n + t) = Nat.count P (n + t) + 1 := by
  intro t
  induction t with
  | zero => simp [hP, hQ]
  | succ t ih =>
    rw [← add_assoc, Nat.count_succ, Nat.count_succ, ih]
    have := hPQ (n + t) (by omega)
    by_cases h : P (n + t)
    · rw [if_pos h, if_pos (this.1 h)]
    · rw [if_neg h, if_neg (fun h' => h (this.2 h'))]

theorem nth_shift (P Q : ℕ → Prop) (n c : ℕ) (hn : 1 ≤ n)
    (hP : (open Classical in Nat.count P n) = c) (hQ : (open Classical in Nat.count Q n) = c + 1)
    (hPQ : ∀ p, n ≤ p → (P p ↔ Q p)) (j : ℕ) :
    Nat.nth P (c + j) = Nat.nth Q (c + 1 + j) := by
  classical
  have K := count_shift P Q n c hP hQ hPQ
  have K' : ∀ p, n ≤ p → Nat.count Q p = Nat.count P p + 1 := by
    intro p hp
    obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hp
    exact K t
  by_cases h0 : Nat.nth P (c + j) = 0
  · rw [h0]
    by_contra h
    have hne : Nat.nth Q (c + 1 + j) ≠ 0 := fun e => h e.symm
    set p' := Nat.nth Q (c + 1 + j) with hp'
    have hQp' : Q p' := Nat.nth_mem_of_ne_zero hne
    have hcQ : Nat.count Q p' = c + 1 + j :=
      Nat.count_nth (fun hf => Nat.lt_card_toFinset_of_nth_ne_zero hne hf)
    have hnp : n ≤ p' := by
      by_contra hlt
      rw [not_le] at hlt
      have := Nat.count_strict_mono hQp' hlt
      omega
    have hPp' : P p' := (hPQ p' hnp).2 hQp'
    have hcP : Nat.count P p' = c + j := by
      have := K' p' hnp
      omega
    have := Nat.nth_count hPp'
    rw [hcP] at this
    omega
  · set p := Nat.nth P (c + j) with hp
    have hPp : P p := Nat.nth_mem_of_ne_zero h0
    have hcP : Nat.count P p = c + j :=
      Nat.count_nth (fun hf => Nat.lt_card_toFinset_of_nth_ne_zero h0 hf)
    have hnp : n ≤ p := by
      by_contra hlt
      rw [not_le] at hlt
      have := Nat.count_strict_mono hPp hlt
      omega
    have hQp : Q p := (hPQ p hnp).1 hPp
    have hcQ : Nat.count Q p = c + 1 + j := by
      have := K' p hnp
      omega
    have := Nat.nth_count hQp
    rw [hcQ] at this
    exact this.symm


theorem prime_mem (q : ℕ) (hq : q.Prime) (h : q < 1010) : q ∈ primesL :=
  (mem_primesL q h).2 hq

theorem S_small (p : ℕ) (hp : p < 1009) : IsRecord p ↔ p ∈ [2, 13, 61, 109] := by
  constructor
  · rintro ⟨hpr, hrec⟩
    by_contra hn
    have hmem : p ∈ primesL := prime_mem p hpr (by omega)
    have h2 := CS2 p hmem hp hn
    have hp2 := hpr.two_le
    have hq : (prevS p).Prime ∧ prevS p < p := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hn
      unfold prevS
      split_ifs <;> exact ⟨by norm_num, by omega⟩
    have := hrec _ hq.1 hq.2
    rw [a_af _ hq.1, a_af _ hpr] at this
    omega
  · intro h
    have hpr : p.Prime := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl | rfl <;> norm_num
    refine ⟨hpr, fun q hq hqp => ?_⟩
    rw [a_af q hq, a_af p hpr]
    refine CS1 p ?_ q (prime_mem q hq (by omega)) hqp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h ⊢
    omega

theorem S_1009 : IsRecord 1009 := by
  refine ⟨by norm_num, fun q hq hqp => ?_⟩
  rw [a_af q hq, a_af 1009 (by norm_num)]
  exact CS1 1009 (by simp) q (prime_mem q hq (by omega)) hqp

theorem S'_small (p : ℕ) (hp : p < 1009) : IsA102295 p ↔ p ∈ [3, 5, 17, 73, 241] := by
  constructor
  · rintro ⟨hpr, hp2, hrec⟩
    by_contra hn
    have hmem : p ∈ primesL := prime_mem p hpr (by omega)
    have h2 := CB2 p hmem hp2 hp hn
    have hp2' := hpr.two_le
    have h4 : p ≠ 4 := by rintro rfl; norm_num at hpr
    have hq : (prevB p).Prime ∧ prevB p < p ∧ prevB p ≠ 2 := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hn
      unfold prevB
      split_ifs <;> exact ⟨by norm_num, by omega, by omega⟩
    have := hrec _ hq.1 hq.2.2 hq.2.1
    rw [b_bf _ hq.1 hq.2.2, b_bf _ hpr hp2] at this
    omega
  · intro h
    have hpr : p.Prime := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl | rfl | rfl <;> norm_num
    have hp2 : p ≠ 2 := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      omega
    refine ⟨hpr, hp2, fun q hq hq2 hqp => ?_⟩
    rw [b_bf q hq hq2, b_bf p hpr hp2]
    refine CB1 p ?_ q (prime_mem q hq (by omega)) hq2 hqp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h ⊢
    omega

theorem S'_1009 : IsA102295 1009 := by
  refine ⟨by norm_num, by norm_num, fun q hq hq2 hqp => ?_⟩
  rw [b_bf q hq hq2, b_bf 1009 (by norm_num) (by norm_num)]
  exact CB1 1009 (by simp) q (prime_mem q hq (by omega)) hq2 hqp

theorem a_two_le : a205535 2 ≤ 2 := by
  have := a_le_p 2
  omega

theorem a_1009 : a205535 1009 = 9 := by
  rw [a_af _ (by norm_num)]; exact CV.1

theorem b_1009 : leastNonres 1009 = 11 := by
  rw [b_bf 1009 (by norm_num) (by norm_num)]; exact CV.2

theorem big_iff (p : ℕ) (hp : 1009 < p) : IsRecord p ↔ IsA102295 p := by
  constructor
  · rintro ⟨hpr, hrec⟩
    haveI : Fact p.Prime := ⟨hpr⟩
    have hp2 : p ≠ 2 := by omega
    have h9 : a205535 1009 < a205535 p := hrec 1009 (by norm_num) hp
    rw [a_1009] at h9
    have hb5 : 5 ≤ leastNonres p := by
      by_contra h
      have := a_le6_of_b_le4 p hp2 (by omega)
      omega
    have hap := a_of_b_ge5 p hp2 hb5
    refine ⟨hpr, hp2, fun q hq hq2 hqp => ?_⟩
    haveI : Fact q.Prime := ⟨hq⟩
    have hlt := hrec q hq hqp
    by_cases hbq : 5 ≤ leastNonres q
    · have := a_of_b_ge5 q hq2 hbq
      omega
    · omega
  · rintro ⟨hpr, hp2, hrec⟩
    haveI : Fact p.Prime := ⟨hpr⟩
    have h9 : leastNonres 1009 < leastNonres p := hrec 1009 (by norm_num) (by norm_num) hp
    rw [b_1009] at h9
    have hap := a_of_b_ge5 p hp2 (by omega)
    refine ⟨hpr, fun q hq hqp => ?_⟩
    by_cases hq2 : q = 2
    · subst hq2
      have := a_two_le
      omega
    · haveI : Fact q.Prime := ⟨hq⟩
      have hlt := hrec q hq hq2 hqp
      by_cases hbq : 5 ≤ leastNonres q
      · have := a_of_b_ge5 q hq2 hbq
        omega
      · have := a_le6_of_b_le4 q hq2 (by omega)
        omega

theorem S_iff (p : ℕ) (hp : 1009 ≤ p) : IsRecord p ↔ IsA102295 p := by
  rcases Nat.eq_or_lt_of_le hp with h | h
  · subst h; exact ⟨fun _ => S'_1009, fun _ => S_1009⟩
  · exact big_iff p h

theorem count_S : (open Classical in Nat.count IsRecord 1009) = 4 := by
  classical
  rw [Nat.count_eq_card_filter_range]
  have : (Finset.range 1009).filter IsRecord =
      (Finset.range 1009).filter (fun p => p ∈ [2, 13, 61, 109]) :=
    Finset.filter_congr (fun p hp => S_small p (Finset.mem_range.1 hp))
  rw [this]
  decide +kernel

theorem count_S' : (open Classical in Nat.count IsA102295 1009) = 4 + 1 := by
  classical
  rw [Nat.count_eq_card_filter_range]
  have : (Finset.range 1009).filter IsA102295 =
      (Finset.range 1009).filter (fun p => p ∈ [3, 5, 17, 73, 241]) :=
    Finset.filter_congr (fun p hp => S'_small p (Finset.mem_range.1 hp))
  rw [this]
  decide +kernel

theorem main_proof : ∀ k : ℕ, 4 ≤ k → Nat.nth IsRecord k = Nat.nth IsA102295 (k + 1) := by
  intro k hk
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hk
  have := nth_shift IsRecord IsA102295 1009 4 (by norm_num) count_S count_S' S_iff j
  rw [this]
  congr 1
  omega


end OMAH

theorem OMA.solution : type_of% @OMA.S_oeis_a205532.main := by
  intro k hk
  exact OMAH.main_proof k hk
