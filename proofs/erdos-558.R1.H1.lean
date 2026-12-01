import OMAReductions.R_erdos_558_R1
import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

open Finset

lemma largeFiber {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (f : α → β) (n : ℕ) (hn : 1 ≤ n)
    (h : (n - 1) * Fintype.card β < Fintype.card α) :
    ∃ y : β, n ≤ (Finset.univ.filter (fun x => f x = y)).card := by
  by_contra hc
  have hc : ∀ y : β, (Finset.univ.filter (fun x => f x = y)).card < n :=
    fun y => Nat.lt_of_not_ge (fun hge => hc ⟨y, hge⟩)
  have hsum : Fintype.card α = ∑ y : β, (Finset.univ.filter (fun x => f x = y)).card := by
    have hh := Finset.card_eq_sum_card_fiberwise (s := (Finset.univ : Finset α))
      (t := (Finset.univ : Finset β)) (f := f) (by intro x _; exact Finset.mem_univ _)
    simpa [Finset.card_univ, Finset.filter_univ_mem] using hh
  have hle : (∑ y : β, (Finset.univ.filter (fun x => f x = y)).card) ≤
      ∑ _y : β, (n - 1) := by
    apply Finset.sum_le_sum
    intro y _
    have hy := hc y
    omega
  have hconst : (∑ _y : β, (n - 1)) = Fintype.card β * (n - 1) := by
    simp [Finset.sum_const, Finset.card_univ]
  rw [← hsum] at hle
  rw [hconst] at hle
  rw [Nat.mul_comm] at h
  omega

lemma existsForcing : ∀ k s t : ℕ, 1 ≤ k → 1 ≤ s → 1 ≤ t →
    ∃ m : ℕ, OMA.S_erdos_558.Forces k s t m := by
  intro k s t hk hs ht
  classical
  set L : ℕ := k * (s - 1) + 1 with hL
  set Rr : ℕ := t * k ^ L with hRr
  refine ⟨L + Rr, ?_⟩
  intro c
  classical
  set g : Fin Rr → (Fin L → Fin k) :=
    fun w j => c s(Fin.castAdd Rr j, Fin.natAdd L w) with hg
  have hpow : 0 < k ^ L := pow_pos (by omega) L
  have hcard1 : (t - 1) * Fintype.card (Fin L → Fin k) < Fintype.card (Fin Rr) := by
    have e1 : Fintype.card (Fin L → Fin k) = k ^ L := by
      rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
    rw [e1, Fintype.card_fin, hRr]
    exact (Nat.mul_lt_mul_right hpow).mpr (by omega)
  obtain ⟨v0, hv0⟩ := largeFiber g t ht hcard1
  obtain ⟨T0, hT0sub, hT0card⟩ := Finset.exists_subset_card_eq hv0
  have hT0 : ∀ w ∈ T0, g w = v0 := by
    intro w hw
    have := hT0sub hw
    simpa [Finset.mem_filter] using this
  have hcard2 : (s - 1) * Fintype.card (Fin k) < Fintype.card (Fin L) := by
    rw [Fintype.card_fin, Fintype.card_fin, hL, Nat.mul_comm (s - 1) k]
    omega
  obtain ⟨i, hi⟩ := largeFiber v0 s hs hcard2
  obtain ⟨S0, hS0sub, hS0card⟩ := Finset.exists_subset_card_eq hi
  have hS0 : ∀ j ∈ S0, v0 j = i := by
    intro j hj
    have := hS0sub hj
    simpa [Finset.mem_filter] using this
  set S : Finset (Fin (L + Rr)) := S0.image (Fin.castAdd Rr) with hS
  set T : Finset (Fin (L + Rr)) := T0.image (Fin.natAdd L) with hT
  have hScard : S.card = s := by
    rw [hS, Finset.card_image_of_injective _ (Fin.castAdd_injective _ _), hS0card]
  have hTcard : T.card = t := by
    rw [hT, Finset.card_image_of_injective _ (Fin.natAdd_injective _ _), hT0card]
  have hdisj : Disjoint S T := by
    rw [Finset.disjoint_left]
    intro u hu hv
    rw [hS, Finset.mem_image] at hu
    rw [hT, Finset.mem_image] at hv
    obtain ⟨j, _, hju⟩ := hu
    obtain ⟨w, _, hwu⟩ := hv
    have heq : Fin.castAdd Rr j = Fin.natAdd L w := by rw [hju, hwu]
    have hval := congrArg Fin.val heq
    simp [Fin.castAdd, Fin.natAdd] at hval
    have hjlt : j.val < L := j.isLt
    omega
  refine ⟨i, S, T, hdisj, hScard, hTcard, ?_⟩
  intro u hu v hv
  rw [hS, Finset.mem_image] at hu
  rw [hT, Finset.mem_image] at hv
  obtain ⟨j, hjS, hju⟩ := hu
  obtain ⟨w, hwT, hwv⟩ := hv
  rw [← hju, ← hwv]
  have e1 : g w j = v0 j := by rw [hT0 w hwT]
  have e2 : v0 j = i := hS0 j hjS
  have e3 : c s(Fin.castAdd Rr j, Fin.natAdd L w) = g w j := rfl
  rw [e3, e1, e2]

theorem OMA.solution : OMA.R_erdos_558_R1.H1 := by
  intro k s t hk hs ht
  obtain ⟨m, hm⟩ := existsForcing k s t hk hs ht
  have hne : {m : ℕ | OMA.S_erdos_558.Forces k s t m}.Nonempty := ⟨m, hm⟩
  exact Nat.sInf_mem hne
