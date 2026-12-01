import OMAReductions.R_arxiv_1807_00908_R1_H1_R1

namespace OMA.Orbit8192

open OMA.S_arxiv_1807_00908 OMA.R_arxiv_1807_00908_R1

-- A successful check certifies descent from the current affine iterate.
def checkOrbit (r : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, m, b => decide (m ≤ 8192 ∧ b < r)
  | fuel + 1, m, b =>
    if m ≤ 8192 ∧ b < r then true
    else if m % 2 = 0 ∧ b % 2 = 0 then checkOrbit r fuel (m / 2) (b / 2)
    else if m % 4 = 0 ∧ b % 4 = 1 then checkOrbit r fuel (7 * m) (7 * b + 1)
    else if m % 4 = 0 ∧ b % 4 = 3 then checkOrbit r fuel (7 * m) (7 * b - 1)
    else false

lemma prependStep {x y z : ℕ} (hstep : f x = y) (h : ∃ k : ℕ, f^[k] y < z) :
    ∃ k : ℕ, f^[k] x < z := by
  obtain ⟨k, hk⟩ := h
  exact ⟨k + 1, by rwa [Function.iterate_succ_apply, hstep]⟩

lemma below {m b r : ℕ} (t : ℕ) (h : m ≤ 8192 ∧ b < r) :
    ∃ k : ℕ, f^[k] (m * t + b) < 8192 * t + r :=
  ⟨0, Nat.add_lt_add_of_le_of_lt (Nat.mul_le_mul_right t h.1) h.2⟩

lemma sound (r t fuel m b : ℕ) (h : checkOrbit r fuel m b = true) :
    ∃ k : ℕ, f^[k] (m * t + b) < 8192 * t + r := by
  induction fuel generalizing m b with
  | zero =>
    exact below t (of_decide_eq_true h)
  | succ fuel ih =>
    unfold checkOrbit at h
    split at h
    next stop => exact below t stop
    next =>
      split at h
      next even =>
        apply prependStep _ (ih _ _ h)
        apply st
        right
        right
        obtain ⟨hm, hb⟩ := even
        have he : m * t = 2 * (m / 2 * t) := by
          rw [← Nat.mul_assoc, Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hm)]
        rw [he]
        constructor <;> omega
      next =>
        split at h
        next plus =>
          apply prependStep _ (ih _ _ h)
          apply st
          left
          obtain ⟨hm, hb⟩ := plus
          constructor
          · simp [Nat.add_mod, Nat.mul_mod, hm, hb]
          · rw [Nat.mul_assoc, Nat.mul_add]
            omega
        next =>
          split at h
          next minus =>
            apply prependStep _ (ih _ _ h)
            apply st
            right
            left
            obtain ⟨hm, hb⟩ := minus
            constructor
            · simp [Nat.add_mod, Nat.mul_mod, hm, hb]
            · rw [Nat.mul_assoc, Nat.mul_add]
              omega
          next => contradiction

lemma fromList {rs : List ℕ} {n : ℕ} (hr : n % 8192 ∈ rs)
    (hall : rs.all (fun r => checkOrbit r 16 8192 r) = true) :
    ∃ k : ℕ, f^[k] n < n := by
  have h := sound (n % 8192) (n / 8192) 16 8192 (n % 8192)
    (List.all_eq_true.mp hall _ hr)
  rwa [Nat.div_add_mod] at h

end OMA.Orbit8192

theorem OMA.solution : OMA.R_arxiv_1807_00908_R1_H1_R1.H1 := by
  intro n _ hr
  apply OMA.Orbit8192.fromList hr
  decide +kernel
