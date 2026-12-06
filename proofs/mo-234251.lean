import OMAStatements.S_mo_234251
import Mathlib.Algebra.Order.BigOperators.Group.Finset

namespace OMA.S_mo_234251_aux

noncomputable def lab (n : ℕ) (x : ℝ) : Fin (n + 1) :=
  ⟨min (⌊4 * ((n : ℝ) + 1) * min x (1 - x)⌋₊) n, by omega⟩

lemma lab_pt (n k : ℕ) (hk : k ≤ n) :
    lab n ((k : ℝ) / (4 * ((n : ℝ) + 1))) = ⟨k, by omega⟩ ∧
    lab n (1 - (k : ℝ) / (4 * ((n : ℝ) + 1))) = ⟨k, by omega⟩ := by
  have hpos : (0 : ℝ) < 4 * ((n : ℝ) + 1) := by positivity
  have hle : (k : ℝ) / (4 * ((n : ℝ) + 1)) ≤ 1 / 4 := by
    rw [div_le_iff₀ hpos]
    have : (k : ℝ) ≤ n := by exact_mod_cast hk
    nlinarith
  have hm1 : min ((k : ℝ) / (4 * ((n : ℝ) + 1))) (1 - (k : ℝ) / (4 * ((n : ℝ) + 1)))
      = (k : ℝ) / (4 * ((n : ℝ) + 1)) := min_eq_left (by linarith)
  have hm2 : min (1 - (k : ℝ) / (4 * ((n : ℝ) + 1))) (1 - (1 - (k : ℝ) / (4 * ((n : ℝ) + 1))))
      = (k : ℝ) / (4 * ((n : ℝ) + 1)) := by
    rw [sub_sub_cancel]; exact min_eq_right (by linarith)
  have hmul : 4 * ((n : ℝ) + 1) * ((k : ℝ) / (4 * ((n : ℝ) + 1))) = k := by
    field_simp
  constructor
  · unfold lab; apply Fin.ext; show min _ n = k
    rw [hm1, hmul, Nat.floor_natCast, min_eq_left hk]
  · unfold lab; apply Fin.ext; show min _ n = k
    rw [hm2, hmul, Nat.floor_natCast, min_eq_left hk]

end OMA.S_mo_234251_aux

open OMA.S_mo_234251_aux in
theorem OMA.solution : type_of% @OMA.S_mo_234251.main := by
  intro V
  obtain ⟨n, hn⟩ := exists_nat_gt (2 * V)
  refine ⟨n + 1, fun i => {x | x ∈ Set.Icc (0 : ℝ) 1 ∧ lab n x = i}, ?_, ?_⟩
  · have hpos : (0 : ℝ) < 4 * ((n : ℝ) + 1) := by positivity
    have memA : ∀ i : Fin (n + 1),
        ((i : ℕ) : ℝ) / (4 * ((n : ℝ) + 1)) ∈ Set.Icc (0 : ℝ) 1 := by
      intro i
      have : ((i : ℕ) : ℝ) ≤ n := by exact_mod_cast Nat.lt_succ_iff.mp i.2
      refine ⟨by positivity, ?_⟩
      rw [div_le_iff₀ hpos]; nlinarith
    refine ⟨fun i => ⟨_, memA i, ?_⟩, ?_, ?_⟩
    · have := (lab_pt n i (Nat.lt_succ_iff.mp i.2)).1
      simpa using this
    · intro i j hij
      rw [Set.disjoint_left]
      rintro x ⟨_, h1⟩ ⟨_, h2⟩
      exact hij (h1.symm.trans h2)
    · ext x
      simp only [Set.mem_iUnion, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨i, h, _⟩; exact h
      · intro h; exact ⟨_, h, rfl⟩
  · have hpos : (0 : ℝ) < 4 * ((n : ℝ) + 1) := by positivity
    have key : ∀ i : Fin (n + 1),
        (1 : ℝ) / 2 ≤ sSup {x | x ∈ Set.Icc (0 : ℝ) 1 ∧ lab n x = i}
          - sInf {x | x ∈ Set.Icc (0 : ℝ) 1 ∧ lab n x = i} := by
      intro i
      have hi : (i : ℕ) ≤ n := Nat.lt_succ_iff.mp i.2
      have hk : ((i : ℕ) : ℝ) ≤ n := by exact_mod_cast hi
      set a := ((i : ℕ) : ℝ) / (4 * ((n : ℝ) + 1)) with ha
      have ha0 : 0 ≤ a := by positivity
      have ha1 : a ≤ 1 / 4 := by
        rw [ha, div_le_iff₀ hpos]; nlinarith
      have hp := lab_pt n i hi
      have e1 : lab n a = i := by rw [hp.1]
      have e2 : lab n (1 - a) = i := by rw [hp.2]
      have bA : BddAbove {x | x ∈ Set.Icc (0 : ℝ) 1 ∧ lab n x = i} :=
        ⟨1, fun x hx => hx.1.2⟩
      have bB : BddBelow {x | x ∈ Set.Icc (0 : ℝ) 1 ∧ lab n x = i} :=
        ⟨0, fun x hx => hx.1.1⟩
      have s1 : 1 - a ≤ sSup {x | x ∈ Set.Icc (0 : ℝ) 1 ∧ lab n x = i} :=
        le_csSup bA ⟨⟨by linarith, by linarith⟩, e2⟩
      have s2 : sInf {x | x ∈ Set.Icc (0 : ℝ) 1 ∧ lab n x = i} ≤ a :=
        csInf_le bB ⟨⟨ha0, by linarith⟩, e1⟩
      linarith
    calc V < ((n : ℝ) + 1) * (1 / 2) := by linarith
      _ = ∑ _i : Fin (n + 1), (1 : ℝ) / 2 := by simp
      _ ≤ _ := Finset.sum_le_sum (fun i _ => key i)
