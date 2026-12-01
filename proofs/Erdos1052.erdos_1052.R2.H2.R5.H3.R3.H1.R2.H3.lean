import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R5_H3_R3_H1_R2

/-! Increasing divisibility paths covering the primes from their roots. -/

namespace Erdos1052ChainCover

def Step (q p : ℕ) : Prop := q < p ∧ q ∣ p + 1

lemma step_of_dvd {q p : ℕ} (hq : 3 ≤ q) (hp : 3 ≤ p)
    (qprime : q.Prime) (pprime : p.Prime) (hd : q ∣ p + 1) : Step q p := by
  refine ⟨?_, hd⟩
  obtain ⟨k, hk⟩ := pprime.odd_of_ne_two (by omega)
  rw [show p + 1 = 2 * (k + 1) by omega] at hd
  rcases qprime.dvd_mul.mp hd with h | h
  · have := Nat.le_of_dvd (by decide : 0 < 2) h
    omega
  · have := Nat.le_of_dvd (by omega : 0 < k + 1) h
    omega

lemma unique_successor {b u : ℕ} {S : Finset ℕ}
    (hS : ∀ p ∈ S, 3 ≤ p ∧ p.Prime ∧ ¬ p ∣ b)
    (E : u * (∏ p ∈ S, (1 + p)) = (2 * b) * ∏ p ∈ S, p)
    {q x y : ℕ} (hq : q ∈ S) (hx : x ∈ S) (hy : y ∈ S)
    (dx : q ∣ x + 1) (dy : q ∣ y + 1) : x = y := by
  classical
  by_contra hne
  obtain ⟨hq3, qp, hqb⟩ := hS q hq
  have hprod : q * q ∣ ∏ p ∈ S, (1 + p) := by
    rw [← Finset.mul_prod_erase S (fun p => 1 + p) hx]
    apply Nat.mul_dvd_mul (by simpa [Nat.add_comm] using dx)
    exact (show q ∣ 1 + y by simpa [Nat.add_comm] using dy).trans
      (Finset.dvd_prod_of_mem (fun p => 1 + p) (Finset.mem_erase.mpr ⟨Ne.symm hne, hy⟩))
  have htwice : q * q ∣ q * ((2 * b) * ∏ p ∈ S.erase q, p) := by
    calc
      q * q ∣ ∏ p ∈ S, (1 + p) := hprod
      _ ∣ u * (∏ p ∈ S, (1 + p)) := dvd_mul_left _ _
      _ = (2 * b) * ∏ p ∈ S, p := E
      _ = q * ((2 * b) * ∏ p ∈ S.erase q, p) := by
        rw [← Finset.mul_prod_erase S (fun p => p) hq]
        ac_rfl
  have hd := (Nat.mul_dvd_mul_iff_left qp.pos).mp htwice
  rcases qp.dvd_mul.mp hd with h | h
  · rcases qp.dvd_mul.mp h with h | h
    · have := Nat.le_of_dvd (by decide : 0 < 2) h
      omega
    · exact hqb h
  · obtain ⟨p, hp, hdvd⟩ := (qp.prime.dvd_finsetProd_iff (fun p : ℕ => p)).mp h
    obtain ⟨hpq, hpS⟩ := Finset.mem_erase.mp hp
    exact hpq ((Nat.prime_dvd_prime_iff_eq qp (hS p hpS).2.1).mp hdvd).symm

lemma path_from (U : Finset ℕ)
    (unique : ∀ q ∈ U, ∀ x ∈ U, ∀ y ∈ U, Step q x → Step q y → x = y)
    (r : ℕ) (hr : r ∈ U) :
    ∃ t : List ℕ, (∀ p ∈ r :: t, p ∈ U) ∧ (r :: t).IsChain Step ∧
      ∀ p ∈ r :: t, ∀ s ∈ U, Step p s → s ∈ r :: t := by
  classical
  induction hn : U.sup id - r using Nat.strong_induction_on generalizing r with
  | h n ih =>
    by_cases h : ∃ s ∈ U, Step r s
    · obtain ⟨s, hs, hrs⟩ := h
      have hle : s ≤ U.sup id := Finset.le_sup (f := id) hs
      have hlt := hrs.1
      obtain ⟨t, hmem, hchain, hclosed⟩ := ih (U.sup id - s) (by omega) s hs rfl
      refine ⟨s :: t, ?_, List.isChain_cons_cons.mpr ⟨hrs, hchain⟩, ?_⟩
      · intro p hp
        rcases List.mem_cons.mp hp with rfl | hp
        · exact hr
        · exact hmem p hp
      · intro p hp y hy hpy
        rcases List.mem_cons.mp hp with rfl | hp
        · have hys := unique p hr y hy s hs hpy hrs
          simp [hys]
        · exact List.mem_cons_of_mem _ (hclosed p hp y hy hpy)
    · refine ⟨[], ?_, List.IsChain.singleton _, ?_⟩
      · simpa using hr
      · intro p hp s hs hps
        have heq : p = r := by simpa using hp
        subst p
        exact (h ⟨s, hs, hps⟩).elim

end Erdos1052ChainCover

open Erdos1052ChainCover

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R5_H3_R3_H1_R2.H3 := by
  classical
  intro b u S U _ hsub hS E roots
  have unique : ∀ q ∈ U, ∀ x ∈ U, ∀ y ∈ U, Step q x → Step q y → x = y := by
    intro q hq x hx y hy dx dy
    exact unique_successor hS E (hsub hq) (hsub hx) (hsub hy) dx.2 dy.2
  let paths (r : ℕ) : List ℕ :=
    if hr : r ∈ U then r :: (path_from U unique r hr).choose else []
  have hpaths (r : ℕ) (hr : r ∈ U) :
      r ∈ paths r ∧ (∀ p ∈ paths r, p ∈ U) ∧ (paths r).IsChain Step ∧
      ∀ p ∈ paths r, ∀ s ∈ U, Step p s → s ∈ paths r := by
    simp only [paths, dif_pos hr]
    exact ⟨List.mem_cons_self, (path_from U unique r hr).choose_spec⟩
  refine ⟨paths, ?_, ?_⟩
  · intro x hx
    induction x using Nat.strong_induction_on with
    | h p ih =>
      by_cases h : ∃ q ∈ U, q ∣ p + 1
      · obtain ⟨q, hq, hd⟩ := h
        obtain ⟨hp3, pp, _⟩ := hS p (hsub hx)
        obtain ⟨hq3, qp, _⟩ := hS q (hsub hq)
        have edge := step_of_dvd hq3 hp3 qp pp hd
        obtain ⟨r, hr, hqr⟩ := Finset.mem_biUnion.mp (ih q edge.1 hq)
        have hrU : r ∈ U := (Finset.mem_filter.mp hr).1
        have hpr := (hpaths r hrU).2.2.2 q (List.mem_toFinset.mp hqr) p hx edge
        exact Finset.mem_biUnion.mpr ⟨r, hr, List.mem_toFinset.mpr hpr⟩
      · have hr : p ∈ roots :=
          Finset.mem_filter.mpr ⟨hx, fun q hq hd => h ⟨q, hq, hd⟩⟩
        exact Finset.mem_biUnion.mpr ⟨p, hr, List.mem_toFinset.mpr (hpaths p hx).1⟩
  · intro r hr
    have H := hpaths r (Finset.mem_filter.mp hr).1
    exact ⟨H.2.1, H.2.2.1⟩
