import OMAReductions.R_oeis_a370740_R1

open OMA.S_oeis_a370740

namespace OMA.A370740H4

lemma terms_length (n : ℕ) : (terms n).length = n + 1 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [terms, ih]

lemma term_at (n : ℕ) : a (n + 2) = next (terms n) := by
  change ((terms (n + 1)) ++ [next (terms (n + 1))]).getD (n + 1) 0 = _
  rw [List.getD_append _ _ _ _ (by rw [terms_length]; omega)]
  change (terms n ++ [next (terms n)]).getD (n + 1) 0 = _
  rw [List.getD_append_right _ _ _ _ (by rw [terms_length]), terms_length, Nat.sub_self]
  rfl

lemma terms_mem_mono {m n x : ℕ} (hmn : m ≤ n) (hx : x ∈ terms m) : x ∈ terms n := by
  induction hmn with
  | refl => exact hx
  | step _ ih => exact List.mem_append.mpr (Or.inl ih)

abbrev candidates (L : List ℕ) : Set ℕ :=
  {k | 0 < k ∧ k ∉ L ∧
    rad (k * L.getLastD 1) = sInf {q : ℕ | IsPrimorial q ∧ q ∉ L}}

lemma next_mem {L : List ℕ} (h : 0 < next L) : next L ∈ candidates L := by
  exact Nat.sInf_mem (Nat.nonempty_of_pos_sInf (s := candidates L) h)

lemma rad_power_mul {p e f : ℕ} (hp : p.Prime) (he : e ≠ 0) (hf : f ≠ 0) (x : ℕ) :
    rad (p ^ e * x) = rad (p ^ f * x) := by
  by_cases hx : x = 0
  · simp [hx]
  · simp only [rad, Nat.primeFactors_mul (pow_ne_zero _ hp.ne_zero) hx,
      Nat.primeFactors_pow p he, Nat.primeFactors_pow p hf]

end OMA.A370740H4

open OMA.A370740H4

theorem OMA.solution : OMA.R_oeis_a370740_R1.H4 := by
  intro p hp i j e f hi hij he hf hie hjf
  by_cases hfirst : i = 1
  · subst i
    rw [hjf]
    exact Nat.one_lt_pow (by omega : f ≠ 0) hp.one_lt
  obtain ⟨m, rfl⟩ : ∃ m, i = m + 2 := ⟨i - 2, by omega⟩
  obtain ⟨n, rfl⟩ : ∃ n, j = n + 2 := ⟨j - 2, by omega⟩
  rw [term_at] at hie hjf
  simp only [term_at]
  have hm := next_mem (L := terms m) (hie ▸ pow_pos hp.pos e)
  have hn := next_mem (L := terms n) (hjf ▸ pow_pos hp.pos f)
  have hlater : next (terms n) ∉ terms m :=
    fun h => hn.2.1 (terms_mem_mono (by omega : m ≤ n) h)
  have hearlier : next (terms m) ∈ terms n := by
    apply terms_mem_mono (by omega : m + 1 ≤ n)
    simp [terms]
  have hne : next (terms m) ≠ next (terms n) :=
    fun h => hn.2.1 (h ▸ hearlier)
  apply lt_of_le_of_ne _ hne
  apply Nat.sInf_le (s := candidates (terms m))
  refine ⟨hn.1, hlater, ?_⟩
  calc
    rad (next (terms n) * (terms m).getLastD 1) =
        rad (next (terms m) * (terms m).getLastD 1) := by
          rw [hjf, hie]
          exact rad_power_mul hp (by omega) (by omega) _
    _ = _ := hm.2.2
