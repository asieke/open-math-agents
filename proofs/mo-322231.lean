import OMAStatements.S_mo_322231

namespace OMA.P_mo_322231

open OMA.S_mo_322231

lemma bound_aux (x y : ℤ) (k : ℤ) (hk : 1 ≤ k) (n : ℕ) (h : x ^ 2 + k * y ^ 2 = n) :
    x ∈ Set.Icc (-(n : ℤ)) n := by
  have h1 := Int.le_self_sq x
  have h2 := Int.le_self_sq (-x)
  have h3 : 0 ≤ k * y ^ 2 := mul_nonneg (by omega) (sq_nonneg y)
  rw [neg_sq] at h2
  constructor <;> linarith

lemma bound_aux2 (x y : ℤ) (k : ℤ) (hk : 1 ≤ k) (n : ℕ) (h : x ^ 2 + k * y ^ 2 = n) :
    y ∈ Set.Icc (-(n : ℤ)) n := by
  have h1 := Int.le_self_sq y
  have h2 := Int.le_self_sq (-y)
  have h3 : 0 ≤ x ^ 2 := sq_nonneg x
  rw [neg_sq] at h2
  have : y ^ 2 ≤ k * y ^ 2 := by nlinarith [sq_nonneg y]
  constructor <;> linarith

lemma R25_sub (n : ℕ) : R25 n ⊆ Set.Icc (-(n : ℤ)) n ×ˢ Set.Icc (-(n : ℤ)) n := by
  rintro ⟨x, y⟩ h
  simp only [R25, Set.mem_ofPred_eq] at h
  exact ⟨bound_aux x y 25 (by norm_num) n h, bound_aux2 x y 25 (by norm_num) n h⟩

lemma R2_sub (n : ℕ) : R2 n ⊆ Set.Icc (-(n : ℤ)) n ×ˢ Set.Icc (-(n : ℤ)) n := by
  rintro ⟨x, y⟩ h
  simp only [R2, Set.mem_ofPred_eq] at h
  have h' : x ^ 2 + 1 * y ^ 2 = n := by rw [one_mul]; exact h
  exact ⟨bound_aux x y 1 le_rfl n h', bound_aux2 x y 1 le_rfl n h'⟩

lemma R25_fin (n : ℕ) : (R25 n).Finite :=
  ((Set.finite_Icc _ _).prod (Set.finite_Icc _ _)).subset (R25_sub n)

lemma R2_fin (n : ℕ) : (R2 n).Finite :=
  ((Set.finite_Icc _ _).prod (Set.finite_Icc _ _)).subset (R2_sub n)

lemma zmod25_key : ∀ a : ZMod 25, ∀ r : Fin 25, a ^ 2 = ((r.val : ℕ) : ZMod 25) →
    (r.val % 5 = 0 ∨ r.val % 5 = 1 ∨ r.val % 5 = 4) ∧ (r.val % 5 = 0 → r.val = 0) := by
  decide +kernel

lemma zmod5_key : ∀ a b : ZMod 5, (a ^ 2 + b ^ 2 = 1 ∨ a ^ 2 + b ^ 2 = 4) → a = 0 ∨ b = 0 := by
  decide +kernel

lemma R25_res (n : ℕ) (x y : ℤ) (h : x ^ 2 + 25 * y ^ 2 = n) :
    (n % 25 % 5 = 0 ∨ n % 25 % 5 = 1 ∨ n % 25 % 5 = 4) ∧ (n % 25 % 5 = 0 → n % 25 = 0) := by
  have h1 : ((x ^ 2 + 25 * y ^ 2 : ℤ) : ZMod 25) = ((n : ℤ) : ZMod 25) := by rw [h]
  have h25 : (25 : ZMod 25) = 0 := by decide
  push_cast at h1
  rw [h25, zero_mul, add_zero, ← ZMod.natCast_mod n 25] at h1
  have := zmod25_key (x : ZMod 25) ⟨n % 25, Nat.mod_lt _ (by norm_num)⟩ h1
  exact this

lemma five_dvd_sum (n : ℕ) (hn : n % 5 = 1 ∨ n % 5 = 4) (a b : ℤ) (h : a ^ 2 + b ^ 2 = n) :
    (5 : ℤ) ∣ a ∨ (5 : ℤ) ∣ b := by
  have h1 : ((a ^ 2 + b ^ 2 : ℤ) : ZMod 5) = ((n : ℤ) : ZMod 5) := by rw [h]
  push_cast at h1
  rw [← ZMod.natCast_mod n 5] at h1
  have key : (a : ZMod 5) = 0 ∨ (b : ZMod 5) = 0 := by
    apply zmod5_key
    rcases hn with hn | hn <;> rw [hn] at h1
    · left; rw [h1]; rfl
    · right; rw [h1]; rfl
  rcases key with k | k
  · left
    have := (ZMod.intCast_zmod_eq_zero_iff_dvd a 5).mp k
    exact_mod_cast this
  · right
    have := (ZMod.intCast_zmod_eq_zero_iff_dvd b 5).mp k
    exact_mod_cast this

lemma part3 (n : ℕ) (hn : n % 5 = 1 ∨ n % 5 = 4) : 2 * (R25 n).ncard = (R2 n).ncard := by
  let f : ℤ × ℤ → ℤ × ℤ := fun p => (p.1, 5 * p.2)
  let g : ℤ × ℤ → ℤ × ℤ := fun p => (5 * p.2, p.1)
  have hf : Function.Injective f := by
    rintro ⟨a, b⟩ ⟨c, d⟩ h
    simp only [f, Prod.mk.injEq] at h
    obtain ⟨h1, h2⟩ := h
    ext <;> simp <;> omega
  have hg : Function.Injective g := by
    rintro ⟨a, b⟩ ⟨c, d⟩ h
    simp only [g, Prod.mk.injEq] at h
    obtain ⟨h1, h2⟩ := h
    ext <;> simp <;> omega
  have heq : R2 n = f '' R25 n ∪ g '' R25 n := by
    ext ⟨a, b⟩
    simp only [R2, R25, Set.mem_ofPred_eq, Set.mem_union, Set.mem_image, Prod.exists, f, g,
      Prod.mk.injEq]
    constructor
    · intro h
      rcases five_dvd_sum n hn a b h with ⟨c, hc⟩ | ⟨c, hc⟩
      · right
        refine ⟨b, c, ?_, ?_, rfl⟩
        · rw [← h, hc]; ring
        · rw [hc]
      · left
        refine ⟨a, c, ?_, rfl, ?_⟩
        · rw [← h, hc]; ring
        · rw [hc]
    · rintro (⟨x, y, h, rfl, rfl⟩ | ⟨x, y, h, rfl, rfl⟩)
      · rw [← h]; ring
      · rw [← h]; ring
  have hdisj : Disjoint (f '' R25 n) (g '' R25 n) := by
    rw [Set.disjoint_left]
    rintro _ ⟨⟨x, y⟩, hp, rfl⟩ ⟨⟨u, v⟩, hq, he⟩
    simp only [R25, Set.mem_ofPred_eq] at hp hq
    simp only [f, g, Prod.mk.injEq] at he
    obtain ⟨h1, h2⟩ := he
    have : (n : ℤ) = 25 * (v ^ 2 + y ^ 2) := by rw [← hp, ← h1]; ring
    have h5 : ((n : ℤ)) % 5 = 0 := by rw [this]; omega
    omega
  rw [heq, Set.ncard_union_eq hdisj ((R25_fin n).image f) ((R25_fin n).image g),
    Set.ncard_image_of_injective _ hf, Set.ncard_image_of_injective _ hg]
  ring

lemma part6 (n : ℕ) (hn : 25 ∣ n) : (R25 n).ncard = (R2 (n / 25)).ncard := by
  let h : ℤ × ℤ → ℤ × ℤ := fun p => (5 * p.1, p.2)
  have hi : Function.Injective h := by
    rintro ⟨a, b⟩ ⟨c, d⟩ e
    simp only [h, Prod.mk.injEq] at e
    obtain ⟨h1, h2⟩ := e
    ext <;> simp <;> omega
  obtain ⟨m, rfl⟩ := hn
  have hm : 25 * m / 25 = m := by omega
  have heq : R25 (25 * m) = h '' R2 m := by
    ext ⟨a, b⟩
    simp only [R2, R25, Set.mem_ofPred_eq, Set.mem_image, Prod.exists, h, Prod.mk.injEq]
    constructor
    · intro e
      have hd : (5 : ℤ) ∣ a ^ 2 := ⟨5 * m - 5 * b ^ 2, by push_cast at e; linear_combination e⟩
      have hd' : ((5 : ℕ) : ℤ) ∣ a ^ 2 := by exact_mod_cast hd
      obtain ⟨c, hc⟩ := Int.Prime.dvd_pow' (by norm_num) hd'
      refine ⟨c, b, ?_, ?_, rfl⟩
      · subst hc; push_cast at e ⊢; nlinarith
      · rw [hc]; norm_num
    · rintro ⟨x, y, e, rfl, rfl⟩
      push_cast; rw [← e]; ring
  rw [hm, heq, Set.ncard_image_of_injective _ hi]

end OMA.P_mo_322231

theorem OMA.solution : type_of% @OMA.S_mo_322231.main := by
  intro n
  refine ⟨OMA.P_mo_322231.R25_fin n, OMA.P_mo_322231.R2_fin n, OMA.P_mo_322231.part3 n, ?_, ?_, OMA.P_mo_322231.part6 n⟩
  · intro hn
    ext ⟨x, y⟩
    simp only [OMA.S_mo_322231.R25, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    intro h
    have := OMA.P_mo_322231.R25_res n x y h
    omega
  · intro h5 h25
    ext ⟨x, y⟩
    simp only [OMA.S_mo_322231.R25, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    intro h
    have := OMA.P_mo_322231.R25_res n x y h
    omega
