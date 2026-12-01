import OMAReductions.R_oeis_a374645_R1

open OMA.S_oeis_a374645

namespace OMA.A374645Injectivity

def HasFactor (l : List ℕ) : Prop :=
  ∃ t ∈ l.dropLast, 1 < Nat.gcd t (l.getLastD 0) ∧
    ∃ d : ℕ, 1 < d ∧ d ∣ t ∧ Nat.Coprime (l.getLastD 0) d

def candidates (l : List ℕ) : Set ℕ :=
  {m | 1 ≤ m ∧ m ∉ l ∧ Ok l m}

lemma candidates_nonempty {l : List ℕ} (h : HasFactor l) : (candidates l).Nonempty := by
  obtain ⟨t, ht, htx, d, hd, hdt, hxd⟩ := h
  let m := d ^ (l.sum + 1)
  have hlarge : l.sum + 1 < m := Nat.lt_pow_self hd
  have hpos : 0 < m := by omega
  have hdm : d ∣ m := dvd_pow_self d (Nat.succ_ne_zero _)
  refine ⟨m, hpos, ?_, hxd.pow_right _, t, ht, htx, ?_⟩
  · intro hm
    have := List.le_sum_of_mem hm
    omega
  · exact hd.trans_le (Nat.le_of_dvd (Nat.gcd_pos_of_pos_left t hpos) (Nat.dvd_gcd hdm hdt))

lemma hasFactor_append {l : List ℕ} {y : ℕ} (h : Ok l y) : HasFactor (l ++ [y]) := by
  obtain ⟨hxy, t, ht, htx, hyt⟩ := h
  rw [HasFactor, List.dropLast_concat, List.getLastD_concat]
  refine ⟨t, List.mem_of_mem_dropLast ht, ?_, Nat.gcd t (l.getLastD 0), htx,
    Nat.gcd_dvd_left _ _, ?_⟩
  · rwa [Nat.gcd_comm]
  · exact Nat.Coprime.of_dvd_right (Nat.gcd_dvd_right _ _) hxy.symm

lemma tab_properties (n : ℕ) : (tab n).Nodup ∧ HasFactor (tab n) := by
  induction n with
  | zero =>
    refine ⟨by decide, 6, ?_, ?_, 3, ?_, ?_, ?_⟩ <;> decide
  | succ n ih =>
    let y := sInf (candidates (tab n))
    have hy : y ∈ candidates (tab n) := Nat.sInf_mem (candidates_nonempty ih.2)
    change (tab n ++ [y]).Nodup ∧ HasFactor (tab n ++ [y])
    refine ⟨?_, hasFactor_append hy.2.2⟩
    rw [List.nodup_append_comm]
    exact List.nodup_cons.mpr ⟨hy.2.1, ih.1⟩

lemma tab_length (n : ℕ) : (tab n).length = n + 3 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [tab, ih, Nat.add_assoc]

lemma tab_getD (i n : ℕ) (h : i ≤ n) : (tab n).getD i 0 = (tab i).getD i 0 := by
  induction n, h using Nat.le_induction with
  | base => rfl
  | succ n hn ih =>
    rw [tab, List.getD_append _ _ _ _ (by rw [tab_length]; omega), ih]

end OMA.A374645Injectivity

open OMA.A374645Injectivity

theorem OMA.solution : OMA.R_oeis_a374645_R1.H1 := by
  intro i j hi hj hij
  have hi' : i - 1 < (tab (i + j)).length := by rw [tab_length]; omega
  have hj' : j - 1 < (tab (i + j)).length := by rw [tab_length]; omega
  rw [a, a, ← tab_getD (i - 1) (i + j) (by omega),
    ← tab_getD (j - 1) (i + j) (by omega),
    List.getD_eq_getElem _ _ hi', List.getD_eq_getElem _ _ hj'] at hij
  have := (tab_properties (i + j)).1.getElem_inj_iff.mp hij
  omega
