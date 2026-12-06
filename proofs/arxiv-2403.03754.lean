import OMAStatements.S_arxiv_2403_03754

open Polynomial OMA.S_arxiv_2403_03754

namespace OMA.BurauAux

/-- The effect of right multiplication by the generator `sigma n k` on a row vector `f`
(with `x` playing the role of the variable). -/
def stp {R : Type} [CommRing R] (x : R) (k : ℕ) (f : ℕ → R) (j : ℕ) : R :=
  if j + 1 = k then (1 - x) * f j + f k else if j = k then x * f (k - 1) else f j

theorem vecMul_sigma (n k : ℕ) (hk1 : 1 ≤ k) (hkn : k < n) (f : ℕ → ℤ[X]) (j : Fin n) :
    Matrix.vecMul (fun l : Fin n => f l) (sigma n k) j = stp (X : ℤ[X]) k f j := by
  simp only [Matrix.vecMul, dotProduct, stp]
  by_cases h1 : (j : ℕ) + 1 = k
  · rw [if_pos h1]
    have hne : j ≠ (⟨k, hkn⟩ : Fin n) := by
      intro h; rw [Fin.ext_iff] at h; simp at h; omega
    rw [Finset.sum_eq_add j (⟨k, hkn⟩ : Fin n) hne]
    · simp only [sigma]
      rw [if_pos ⟨h1, h1⟩]
      simp [h1]
      ring
    · intro c _ hc
      have hc1 : (c : ℕ) ≠ j := fun h => hc.1 (Fin.ext h)
      have hc2 : (c : ℕ) ≠ k := fun h => hc.2 (Fin.ext h)
      have hc3 : ¬ ((c : ℕ) + 1 = k) := by omega
      simp [sigma, hc1, hc2, hc3]
    · intro h; exact absurd (Finset.mem_univ _) h
    · intro h; exact absurd (Finset.mem_univ _) h
  · rw [if_neg h1]
    by_cases h2 : (j : ℕ) = k
    · rw [if_pos h2]
      have hk' : k - 1 < n := by omega
      rw [Finset.sum_eq_single (⟨k - 1, hk'⟩ : Fin n)]
      · have e1 : k - 1 + 1 = k := by omega
        simp [sigma, h2, e1]
        ring
      · intro c _ hc
        have hc1 : ¬ ((c : ℕ) + 1 = k) := by
          intro h; apply hc; apply Fin.ext; simp; omega
        by_cases hc2 : (c : ℕ) = k <;> simp [sigma, hc1, hc2, h2]
      · intro h; exact absurd (Finset.mem_univ _) h
    · rw [if_neg h2]
      rw [Finset.sum_eq_single j]
      · simp [sigma, h1, h2]
      · intro c _ hc
        have hc1 : (c : ℕ) ≠ j := fun h => hc (Fin.ext h)
        simp [sigma, hc1, h1, h2]
      · intro h; exact absurd (Finset.mem_univ _) h

/-- Entry `(i, j)` of the product `σ₁ ⋯ σ_m` of the first `m` generators: row `0` is
`((1 - x), (1 - x) x, …, (1 - x) x^(m-1), x^m, 0, …)`, row `i` with `1 ≤ i ≤ m` is the basis
vector `e_(i-1)`, and the remaining rows are those of the identity. -/
def Qf {R : Type} [CommRing R] (x : R) (m i j : ℕ) : R :=
  if i = 0 then (if j < m then (1 - x) * x ^ j else if j = m then x ^ m else 0)
  else if i ≤ m then (if j + 1 = i then 1 else 0)
  else (if j = i then 1 else 0)

theorem stp_Qf (m i j : ℕ) :
    stp (X : ℤ[X]) (m + 1) (Qf (X : ℤ[X]) m i) j = Qf (X : ℤ[X]) (m + 1) i j := by
  simp only [stp, Qf, Nat.add_sub_cancel]
  split_ifs <;> first | omega | (subst_vars; ring)

/-- The rows of `σ₁ ⋯ σ_m` for `m < n`. -/
theorem Qm_row (n m : ℕ) (hm : m < n) (i : Fin n) :
    ((List.range m).map (fun k => sigma n (k + 1))).prod i =
      fun j : Fin n => Qf (X : ℤ[X]) m i j := by
  induction m with
  | zero =>
    funext j
    simp only [List.range_zero, List.map_nil, List.prod_nil, Matrix.one_apply, Qf,
      Fin.ext_iff]
    split_ifs <;> first | omega | simp
  | succ m ih =>
    have e : ((List.range (m + 1)).map (fun k => sigma n (k + 1))).prod =
        ((List.range m).map (fun k => sigma n (k + 1))).prod * sigma n (m + 1) := by
      simp [List.range_succ]
    rw [e, Matrix.mul_apply_eq_vecMul, ih (by omega)]
    funext j
    rw [vecMul_sigma n (m + 1) (by omega) hm]
    exact stp_Qf m i j

theorem stp_r (k : ℕ) (hk : 1 ≤ k) (j : ℕ) :
    stp (X : ℤ[X]) k (fun l => (X : ℤ[X]) ^ l) j = X ^ j := by
  simp only [stp]
  split_ifs with h1 h2
  · subst h1; ring
  · subst h2
    obtain ⟨t, rfl⟩ : ∃ t, j = t + 1 := ⟨j - 1, by omega⟩
    simp only [Nat.add_sub_cancel]
    ring
  · rfl

theorem vecMul_prod_fix (n : ℕ) (L : List (Matrix (Fin n) (Fin n) ℤ[X])) (v : Fin n → ℤ[X])
    (h : ∀ M ∈ L, Matrix.vecMul v M = v) : Matrix.vecMul v L.prod = v := by
  induction L with
  | nil => simp
  | cons A L ih =>
    rw [List.prod_cons, ← Matrix.vecMul_vecMul, h A (by simp),
      ih (fun M hM => h M (by simp [hM]))]

/-- The row vector `(1, X, …, X^(n-1))` is fixed by `σ₁ ⋯ σ_m`. -/
theorem r_Qm (n m : ℕ) (hm : m < n) :
    Matrix.vecMul (fun l : Fin n => (X : ℤ[X]) ^ (l : ℕ))
        ((List.range m).map (fun k => sigma n (k + 1))).prod =
      fun l : Fin n => (X : ℤ[X]) ^ (l : ℕ) := by
  apply vecMul_prod_fix
  intro M hM
  rw [List.mem_map] at hM
  obtain ⟨k, hk, rfl⟩ := hM
  rw [List.mem_range] at hk
  funext j
  rw [vecMul_sigma n (k + 1) (by omega) (by omega) (fun l => (X : ℤ[X]) ^ l) j]
  exact stp_r (k + 1) (by omega) j

/-- Entry `(i, j)` of the `k`-th power of `σ₁ ⋯ σ_(n-1)`, for `k ≤ n`: row `i` is `e_(i-k)` when
`k ≤ i`, and `(1 - x) (1, x, …, x^(n-1)) + x^n e_(n+i-k)` otherwise. -/
def rowf {R : Type} [CommRing R] (x : R) (n k i j : ℕ) : R :=
  if k ≤ i then (if j + k = i then 1 else 0)
  else (1 - x) * x ^ j + (if j + k = n + i then x ^ n else 0)

theorem ind_vecMul (n a : ℕ) (ha : a < n) (M : Matrix (Fin n) (Fin n) ℤ[X]) (c : ℤ[X]) :
    Matrix.vecMul (fun l : Fin n => if (l : ℕ) = a then c else 0) M =
      fun j => c * M ⟨a, ha⟩ j := by
  funext j
  simp only [Matrix.vecMul, dotProduct]
  rw [Finset.sum_eq_single (⟨a, ha⟩ : Fin n)]
  · simp
  · intro b _ hb
    have : (b : ℕ) ≠ a := fun h => hb (Fin.ext h)
    simp [this]
  · intro h; exact absurd (Finset.mem_univ _) h

theorem Qf_case1 (n k i j : ℕ) (hki : k ≤ i) (hi : i < n) (hj : j < n) :
    Qf (X : ℤ[X]) (n - 1) (i - k) j = rowf (X : ℤ[X]) n (k + 1) i j := by
  obtain ⟨t, rfl⟩ : ∃ t, n = t + 1 := ⟨n - 1, by omega⟩
  simp only [Qf, rowf, Nat.add_sub_cancel]
  split_ifs <;> first | omega | (subst_vars; ring)

theorem Qf_case2 (n k i j : ℕ) (hki : ¬ k ≤ i) (hk : k + 1 ≤ n) :
    (1 - X) * X ^ j + X ^ n * Qf (X : ℤ[X]) (n - 1) (n + i - k) j =
      rowf (X : ℤ[X]) n (k + 1) i j := by
  simp only [Qf, rowf]
  split_ifs <;> first | omega | ring

/-- The rows of `(σ₁ ⋯ σ_(n-1)) ^ k` for `k ≤ n`. -/
theorem pow_row (n k : ℕ) (hk : k ≤ n) (i : Fin n) :
    (((List.range (n - 1)).map (fun k => sigma n (k + 1))).prod ^ k) i =
      fun j : Fin n => rowf (X : ℤ[X]) n k i j := by
  induction k with
  | zero =>
    funext j
    simp only [pow_zero, Matrix.one_apply, rowf, Fin.ext_iff]
    split_ifs <;> first | omega | rfl
  | succ k ih =>
    have hi := i.isLt
    have hn : n - 1 < n := by omega
    rw [pow_succ, Matrix.mul_apply_eq_vecMul, ih (by omega)]
    by_cases hki : k ≤ (i : ℕ)
    · have hik : (i : ℕ) - k < n := by omega
      have e : (fun l : Fin n => rowf (X : ℤ[X]) n k i l) =
          fun l : Fin n => if (l : ℕ) = (i : ℕ) - k then (1 : ℤ[X]) else 0 := by
        funext l
        simp only [rowf, if_pos hki]
        split_ifs <;> first | omega | rfl
      rw [e, ind_vecMul n _ hik, Qm_row n (n - 1) hn]
      funext j
      simp only [one_mul]
      exact Qf_case1 n k i j hki hi j.isLt
    · have hik : n + (i : ℕ) - k < n := by omega
      have e : (fun l : Fin n => rowf (X : ℤ[X]) n k i l) =
          (1 - X : ℤ[X]) • (fun l : Fin n => (X : ℤ[X]) ^ (l : ℕ)) +
            fun l : Fin n => if (l : ℕ) = n + (i : ℕ) - k then (X : ℤ[X]) ^ n else 0 := by
        funext l
        have hl := l.isLt
        simp only [rowf, if_neg hki, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        split_ifs <;> first | omega | rfl
      rw [e, Matrix.add_vecMul, Matrix.smul_vecMul, r_Qm n (n - 1) hn, ind_vecMul n _ hik,
        Qm_row n (n - 1) hn]
      funext j
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      exact Qf_case2 n k i j hki (by omega)

end OMA.BurauAux

theorem OMA.solution : type_of% @OMA.S_arxiv_2403_03754.main := by
  intro n hn i j
  have h := congrFun (OMA.BurauAux.pow_row n n le_rfl i) j
  have e : fullTwist n = ((List.range (n - 1)).map (fun k => sigma n (k + 1))).prod ^ n := rfl
  rw [e, h]
  simp only [OMA.BurauAux.rowf]
  have hi := i.isLt
  rw [if_neg (by omega)]
  by_cases hij : i = j
  · subst hij
    rw [if_pos rfl, if_pos (by omega), Finset.sum_erase_eq_sub (Finset.mem_univ i)]
    have h1 : ∑ m : Fin n, (X : ℤ[X]) ^ (m : ℕ) = ∑ m ∈ Finset.range n, (X : ℤ[X]) ^ m :=
      Fin.sum_univ_eq_sum_range (fun m => (X : ℤ[X]) ^ m) n
    have h2 := mul_neg_geom_sum (X : ℤ[X]) n
    rw [h1]
    linear_combination h2
  · rw [if_neg hij, if_neg (by intro h; apply hij; ext; omega)]
    ring
