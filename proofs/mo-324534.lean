import OMAStatements.S_mo_324534
import Mathlib

namespace OMA.S_mo_324534

lemma per_sum (d : ℕ) (F : ℕ → ℤ) (hF : ∀ x, F (x + d) = F x) (i : ℕ) :
    ∑ x ∈ Finset.range d, F (i + x) = ∑ x ∈ Finset.range d, F x := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [← ih]
    have h1 := Finset.sum_range_succ' (fun x => F (i + x)) d
    have h2 := Finset.sum_range_succ (fun x => F (i + x)) d
    have h3 : F (i + d) = F (i + 0) := by rw [hF i]; rfl
    have h4 : ∑ x ∈ Finset.range d, F (i + 1 + x) = ∑ x ∈ Finset.range d, F (i + (x + 1)) := by
      apply Finset.sum_congr rfl; intro x _; congr 1; omega
    rw [h4]
    linarith

lemma blk_sum (d : ℕ) (F : ℕ → ℤ) (hF : ∀ x, F (x + d) = F x)
    (h0 : ∑ x ∈ Finset.range d, F x = 0) (i m : ℕ) :
    ∑ t ∈ Finset.range (d * m), F (i + t) = 0 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.mul_succ, Finset.sum_range_add, ih, zero_add]
    have : ∀ x, F (i + (d * m + x)) = F (i + d * m + x) := by intro x; congr 1; omega
    simp only [this]
    rw [per_sum d F hF, h0]

lemma inj_aux (n w i : ℕ) (hwn : w ≤ n) (t s : ℕ) (ht : t < w) (hs : s < w)
    (h : (i + t) % n = (i + s) % n) : t = s := by
  have h1 : i + t ≡ i + s [MOD n] := h
  have h2 : t ≡ s [MOD n] := Nat.ModEq.add_left_cancel' i h1
  exact Nat.ModEq.eq_of_lt_of_lt h2 (by omega) (by omega)

end OMA.S_mo_324534

theorem OMA.solution : type_of% @OMA.S_mo_324534.main := by
  intro n w hw2 hwn hg
  set d := Nat.gcd n w with hd
  have hdn : d ∣ n := Nat.gcd_dvd_left n w
  have hdw : d ∣ w := Nat.gcd_dvd_right n w
  obtain ⟨m, hm⟩ := hdw
  let F : ℕ → ℤ := fun x => if x % d = 0 then 1 else if x % d = 1 then -1 else 0
  have hF : ∀ x, F (x + d) = F x := by
    intro x; simp only [F, Nat.add_mod_right]
  have h0 : ∑ x ∈ Finset.range d, F x = 0 := by
    obtain ⟨e, he⟩ : ∃ e, d = e + 2 := ⟨d - 2, by omega⟩
    rw [he, Finset.sum_range_succ', Finset.sum_range_succ', Finset.sum_eq_zero]
    · simp [F, he]
    · intro x hx
      have : x < e := by simpa using hx
      have h5 : (x + 1 + 1) % d = x + 2 := by rw [he]; exact Nat.mod_eq_of_lt (by omega)
      simp only [F]
      rw [h5]
      have n0 : x + 2 ≠ 0 := by omega
      have n1 : x + 2 ≠ 1 := by omega
      simp [n0, n1]
  have hn0 : 0 < n := by omega
  rw [← Matrix.exists_mulVec_eq_zero_iff]
  refine ⟨fun j => F j.val, ?_, ?_⟩
  · intro h
    have h1 := congrFun h ⟨0, hn0⟩
    have a0 : F 0 = 1 := by simp [F]
    simp [a0] at h1
  · ext i
    simp only [Matrix.mulVec, dotProduct, Pi.zero_apply, OMA.S_mo_324534.cyclicBand,
      Matrix.of_apply, ite_mul, one_mul, zero_mul]
    rw [← Finset.sum_filter]
    have hset : Finset.univ.filter (fun j : Fin n => ∃ t < w, (i.val + t) % n = j.val) =
        (Finset.range w).image
          (fun t => (⟨(i.val + t) % n, Nat.mod_lt _ hn0⟩ : Fin n)) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
        Finset.mem_range, Fin.ext_iff]
    rw [hset, Finset.sum_image]
    · have hmod : ∀ t, F ((i.val + t) % n) = F (i.val + t) := by
        intro t
        simp only [F, Nat.mod_mod_of_dvd _ hdn]
      simp only [hmod]
      rw [hm]
      exact OMA.S_mo_324534.blk_sum d F hF h0 i.val m
    · intro t ht s hs h
      exact OMA.S_mo_324534.inj_aux n w i.val hwn t s (by simpa using ht) (by simpa using hs)
        (by simpa [Fin.ext_iff] using h)
