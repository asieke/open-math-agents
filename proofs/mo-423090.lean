import OMAStatements.S_mo_423090

namespace OMAProof423090
open Finset OMA.S_mo_423090

abbrev P (n : ℕ) := Equiv.Perm (Fin n)

lemma sum_mulLeft {n : ℕ} (τ : P n) (f : P n → ℝ) : ∑ σ, f (τ * σ) = ∑ σ, f σ :=
  Fintype.sum_equiv (Equiv.mulLeft τ) _ _ (fun _ => rfl)

lemma cardP_pos (n : ℕ) : (0:ℝ) < Fintype.card (P n) := by
  exact_mod_cast Fintype.card_pos

lemma cnt1 {n : ℕ} (i l : Fin n) :
    ∑ σ : P n, (if σ i = l then (1:ℝ) else 0) = (Fintype.card (P n) : ℝ) / n := by
  have hconst : ∀ l', ∑ σ : P n, (if σ i = l' then (1:ℝ) else 0)
      = ∑ σ : P n, (if σ i = l then (1:ℝ) else 0) := by
    intro l'
    rw [← sum_mulLeft (Equiv.swap l l')]
    apply Finset.sum_congr rfl
    intro σ _
    simp [Equiv.Perm.mul_apply, Equiv.swap_apply_eq_iff]
  have htot : ∑ l', ∑ σ : P n, (if σ i = l' then (1:ℝ) else 0) = Fintype.card (P n) := by
    rw [Finset.sum_comm]; simp
  rw [Finset.sum_congr rfl (fun l' _ => hconst l')] at htot
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_fin] at htot
  have hn : (n:ℝ) ≠ 0 := by
    have : 0 < n := Fin.pos i
    positivity
  rw [eq_div_iff hn]
  linarith

lemma cnt2 {n : ℕ} (i j l k : Fin n) (hij : i ≠ j) (hlk : l ≠ k) :
    ∑ σ : P n, (if σ i = l ∧ σ j = k then (1:ℝ) else 0)
      = (Fintype.card (P n) : ℝ) / (n * (n - 1)) := by
  set G : Fin n → ℝ := fun k => ∑ σ : P n, (if σ i = l ∧ σ j = k then (1:ℝ) else 0) with hG
  have hconst : ∀ k', k' ≠ l → G k' = G k := by
    intro k' hk'
    simp only [hG]
    rw [← sum_mulLeft (Equiv.swap k k')]
    apply Finset.sum_congr rfl
    intro σ _
    have h1 : Equiv.swap k k' l = l := Equiv.swap_apply_of_ne_of_ne hlk (Ne.symm hk')
    simp [Equiv.Perm.mul_apply, Equiv.swap_apply_eq_iff, h1]
  have hl : G l = 0 := by
    simp only [hG]
    apply Finset.sum_eq_zero
    intro σ _
    rw [if_neg]
    rintro ⟨h1, h2⟩
    exact hij (σ.injective (h1.trans h2.symm))
  have htot : ∑ k', G k' = (Fintype.card (P n) : ℝ) / n := by
    simp only [hG]
    rw [Finset.sum_comm, ← cnt1 i l]
    apply Finset.sum_congr rfl
    intro σ _
    by_cases h : σ i = l
    · simp [h]
    · simp [h]
  have h2 : ∑ k', G k' = ∑ k', (if k' = l then (0:ℝ) else G k) := by
    apply Finset.sum_congr rfl
    intro k' _
    by_cases h : k' = l
    · simp [h, hl]
    · simp [h, hconst k' h]
  rw [h2, Finset.sum_ite] at htot
  simp only [Finset.sum_const_zero, Finset.sum_const, zero_add, nsmul_eq_mul] at htot
  have hcard : ((Finset.univ.filter (fun k' : Fin n => ¬ k' = l)).card : ℝ) = n - 1 := by
    rw [Finset.filter_ne' Finset.univ l, Finset.card_erase_of_mem (Finset.mem_univ _)]
    simp
    rw [Nat.cast_sub (Fin.pos i)]
    simp
  rw [hcard] at htot
  have hn : (n:ℝ) ≠ 0 := by
    have : 0 < n := Fin.pos i
    positivity
  have hn1 : (n:ℝ) - 1 ≠ 0 := by
    intro h
    have : (n:ℝ) = 1 := by linarith
    have : n = 1 := by exact_mod_cast this
    subst this
    exact hij (Subsingleton.elim _ _)
  show G k = _
  rw [eq_div_iff hn] at htot
  rw [eq_div_iff (mul_ne_zero hn hn1)]
  linear_combination htot

lemma ind_sum {n : ℕ} (a : Fin n) (h : Fin n → ℝ) :
    h a = ∑ k, (if a = k then (1:ℝ) else 0) * h k := by
  simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]

lemma sum_app {n : ℕ} (j : Fin n) (h : Fin n → ℝ) :
    ∑ σ : P n, h (σ j) = (Fintype.card (P n) : ℝ) / n * ∑ k, h k := by
  rw [Finset.sum_congr rfl (fun σ _ => ind_sum (σ j) h)]
  rw [Finset.sum_comm, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [← Finset.sum_mul, cnt1]

lemma cnt2' {n : ℕ} (i j l k : Fin n) (hij : i ≠ j) :
    ∑ σ : P n, (if σ i = l ∧ σ j = k then (1:ℝ) else 0)
      = if k = l then 0 else (Fintype.card (P n) : ℝ) / (n * (n - 1)) := by
  by_cases h : k = l
  · rw [if_pos h]
    apply Finset.sum_eq_zero
    intro σ _
    rw [if_neg]
    rintro ⟨h1, h2⟩
    exact hij (σ.injective (h1.trans (h2.trans h).symm))
  · rw [if_neg h, cnt2 i j l k hij (Ne.symm h)]

lemma sum_app2 {n : ℕ} (i j l : Fin n) (hij : i ≠ j) (h : Fin n → ℝ) :
    ∑ σ : P n, (if σ i = l then (1:ℝ) else 0) * h (σ j)
      = (Fintype.card (P n) : ℝ) / (n * (n - 1)) * (∑ k, h k - h l) := by
  have e1 : ∀ σ : P n, (if σ i = l then (1:ℝ) else 0) * h (σ j)
      = ∑ k, (if σ i = l ∧ σ j = k then (1:ℝ) else 0) * h k := by
    intro σ
    rw [ind_sum (σ j) h, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    by_cases h1 : σ i = l <;> by_cases h2 : σ j = k <;> simp [h1, h2]
  simp_rw [e1]
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_mul, cnt2' i j l _ hij]
  have : ∀ k, (if k = l then (0:ℝ) else (Fintype.card (P n) : ℝ) / (n * (n - 1))) * h k
      = (Fintype.card (P n) : ℝ) / (n * (n - 1)) * h k
        - (if l = k then (Fintype.card (P n) : ℝ) / (n * (n - 1)) * h k else 0) := by
    intro k
    by_cases hk : k = l
    · subst hk; simp
    · rw [if_neg hk, if_neg (Ne.symm hk)]; ring
  simp_rw [this]
  rw [Finset.sum_sub_distrib, Finset.sum_ite_eq, if_pos (Finset.mem_univ _), ← Finset.mul_sum]
  ring

lemma S0 {n : ℕ} (H : Fin n → Fin n → ℝ) (hrow : ∀ j, ∑ k, H j k = 0) :
    ∑ σ : P n, PermEntries.score H σ = 0 := by
  unfold PermEntries.score
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro j _
  rw [sum_app j (H j), hrow]
  simp

lemma S1 {n : ℕ} (hn : 2 ≤ n) (H : Fin n → Fin n → ℝ) (hrow : ∀ j, ∑ k, H j k = 0)
    (hcol : ∀ k, ∑ j, H j k = 0) (i l : Fin n) :
    ∑ σ : P n, (if σ i = l then (1:ℝ) else 0) * PermEntries.score H σ
      = (Fintype.card (P n) : ℝ) / (n - 1) * H i l := by
  unfold PermEntries.score
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  set F := (Fintype.card (P n) : ℝ)
  have hn2 : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (n:ℝ) ≠ 0 := by linarith
  have hn1 : (n:ℝ) - 1 ≠ 0 := by linarith
  have key : ∀ j, ∑ σ : P n, (if σ i = l then (1:ℝ) else 0) * H j (σ j)
      = (F / n + F / (n * (n - 1))) * (if i = j then H j l else 0)
        - F / (n * (n - 1)) * H j l := by
    intro j
    by_cases hij : i = j
    · subst hij
      have : ∀ σ : P n, (if σ i = l then (1:ℝ) else 0) * H i (σ i)
          = (if σ i = l then (1:ℝ) else 0) * H i l := by
        intro σ; by_cases h : σ i = l <;> simp [h]
      simp_rw [this, ← Finset.sum_mul, cnt1]
      simp; ring
    · rw [sum_app2 i j l hij (H j), hrow, if_neg hij]
      ring
  simp_rw [key]
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_ite_eq,
    if_pos (Finset.mem_univ _), hcol]
  field_simp
  ring

lemma sum_inv_mul {n : ℕ} (a : P n) (g : P n → ℝ) : ∑ b : P n, g (b⁻¹ * a) = ∑ b, g b :=
  Fintype.sum_equiv ((Equiv.inv _).trans (Equiv.mulRight a)) _ _ (fun _ => rfl)

lemma sum_const_P {n : ℕ} (x : ℝ) : ∑ _b : P n, x = (Fintype.card (P n) : ℝ) * x := by
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

lemma sum_ch {n : ℕ} (c : Fin 3) (f : P n → ℝ) :
    ∑ u : P n × P n, f (PermJoint.channel c u) = (Fintype.card (P n) : ℝ) * ∑ σ, f σ := by
  rw [Fintype.sum_prod_type]
  fin_cases c
  · show ∑ a : P n, ∑ _b : P n, f a = _
    simp only [sum_const_P, Finset.mul_sum]
  · show ∑ _a : P n, ∑ b : P n, f b = _
    rw [sum_const_P]
  · show ∑ a : P n, ∑ b : P n, f (b⁻¹ * a) = _
    rw [Finset.sum_comm]
    simp only [fun b : P n => sum_mulLeft b⁻¹ f, sum_const_P]

lemma sum_ch_pair {n : ℕ} (c c' : Fin 3) (h : c ≠ c') (f g : P n → ℝ) :
    ∑ u : P n × P n, f (PermJoint.channel c u) * g (PermJoint.channel c' u)
      = (∑ σ, f σ) * ∑ σ, g σ := by
  rw [Fintype.sum_prod_type]
  fin_cases c <;> fin_cases c' <;> simp at h
  · show ∑ a : P n, ∑ b : P n, f a * g b = _
    rw [Finset.sum_mul_sum]
  · show ∑ a : P n, ∑ b : P n, f a * g (b⁻¹ * a) = _
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro a _
    rw [← Finset.mul_sum, sum_inv_mul a g]
  · show ∑ a : P n, ∑ b : P n, f b * g a = _
    rw [Finset.sum_mul_sum, Finset.sum_comm]
  · show ∑ a : P n, ∑ b : P n, f b * g (b⁻¹ * a) = _
    rw [Finset.sum_comm, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro b _
    rw [← Finset.mul_sum, sum_mulLeft b⁻¹ g]
  · show ∑ a : P n, ∑ b : P n, f (b⁻¹ * a) * g a = _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro a _
    rw [← Finset.sum_mul, sum_inv_mul a f]
  · show ∑ a : P n, ∑ b : P n, f (b⁻¹ * a) * g b = _
    rw [Finset.sum_comm, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro b _
    rw [← Finset.sum_mul, sum_mulLeft b⁻¹ f]

lemma cen_row {n : ℕ} (A : Fin 3 → Fin n → Fin n → ℝ) (hA : ∀ c, PermTensor.Balanced (A c))
    (c : Fin 3) (j : Fin n) : ∑ k, PermJoint.center A c j k = 0 := by
  have hn : (n:ℝ) ≠ 0 := by have : 0 < n := Fin.pos j
                            positivity
  unfold PermJoint.center
  rw [Finset.sum_sub_distrib, (hA c).row j]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [mul_one_div_cancel hn]; ring

lemma cen_col {n : ℕ} (A : Fin 3 → Fin n → Fin n → ℝ) (hA : ∀ c, PermTensor.Balanced (A c))
    (c : Fin 3) (k : Fin n) : ∑ j, PermJoint.center A c j k = 0 := by
  have hn : (n:ℝ) ≠ 0 := by have : 0 < n := Fin.pos k
                            positivity
  unfold PermJoint.center
  rw [Finset.sum_sub_distrib, (hA c).col k]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [mul_one_div_cancel hn]; ring

lemma card_pair (n : ℕ) : (Fintype.card (P n × P n) : ℝ)
    = (Fintype.card (P n) : ℝ) * (Fintype.card (P n) : ℝ) := by
  rw [Fintype.card_prod]; push_cast; ring

lemma sum_density {n : ℕ} (hn : 2 ≤ n) (A : Fin 3 → Fin n → Fin n → ℝ)
    (hA : ∀ c, PermTensor.Balanced (A c)) :
    ∑ u : P n × P n, PermJoint.density A u
      = (Fintype.card (P n) : ℝ) * (Fintype.card (P n) : ℝ) := by
  unfold PermJoint.density
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_comm]
  have : ∀ c : Fin 3, ∑ u : P n × P n, PermEntries.score (PermJoint.center A c)
      (PermJoint.channel c u) = 0 := by
    intro c
    have h := sum_ch c (fun σ => PermEntries.score (PermJoint.center A c) σ)
    rw [h, S0 _ (cen_row A hA c)]; ring
  simp only [this, Finset.sum_const_zero, mul_zero, add_zero, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul, mul_one, card_pair]

lemma mixed {n : ℕ} (hn : 2 ≤ n) (A : Fin 3 → Fin n → Fin n → ℝ)
    (hA : ∀ c, PermTensor.Balanced (A c)) (c c' : Fin 3) (i l : Fin n) :
    ∑ u : P n × P n, (if PermJoint.channel c u i = l then (1:ℝ) else 0) *
        PermEntries.score (PermJoint.center A c') (PermJoint.channel c' u)
      = if c' = c then (Fintype.card (P n) : ℝ) *
          ((Fintype.card (P n) : ℝ) / (n - 1) * PermJoint.center A c i l) else 0 := by
  by_cases h : c' = c
  · subst h
    rw [if_pos rfl]
    have h2 := sum_ch c' (fun σ => (if σ i = l then (1:ℝ) else 0) *
      PermEntries.score (PermJoint.center A c') σ)
    rw [h2, S1 hn _ (cen_row A hA c') (cen_col A hA c')]
  · rw [if_neg h]
    have h2 := sum_ch_pair c c' (Ne.symm h) (fun σ => (if σ i = l then (1:ℝ) else 0))
      (fun σ => PermEntries.score (PermJoint.center A c') σ)
    rw [h2, S0 _ (cen_row A hA c')]; ring

lemma sum_ind_density {n : ℕ} (hn : 2 ≤ n) (A : Fin 3 → Fin n → Fin n → ℝ)
    (hA : ∀ c, PermTensor.Balanced (A c)) (c : Fin 3) (i l : Fin n) :
    ∑ u : P n × P n, (if PermJoint.channel c u i = l then (1:ℝ) else 0) * PermJoint.density A u
      = (Fintype.card (P n) : ℝ) * (Fintype.card (P n) : ℝ) * A c i l := by
  have hn2 : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (n:ℝ) ≠ 0 := by linarith
  have hn1 : (n:ℝ) - 1 ≠ 0 := by linarith
  have hpt : ∀ u : P n × P n, (if PermJoint.channel c u i = l then (1:ℝ) else 0) *
      PermJoint.density A u = (if PermJoint.channel c u i = l then (1:ℝ) else 0) +
        ((n:ℝ) - 1) * ∑ c', (if PermJoint.channel c u i = l then (1:ℝ) else 0) *
          PermEntries.score (PermJoint.center A c') (PermJoint.channel c' u) := by
    intro u
    unfold PermJoint.density
    rw [← Finset.mul_sum]; ring
  rw [Finset.sum_congr rfl (fun u _ => hpt u), Finset.sum_add_distrib, ← Finset.mul_sum,
    Finset.sum_comm]
  simp_rw [mixed hn A hA c _ i l]
  rw [Finset.sum_ite_eq' Finset.univ c, if_pos (Finset.mem_univ _)]
  have h3 := sum_ch c (fun σ => (if σ i = l then (1:ℝ) else 0))
  rw [h3, cnt1]
  unfold PermJoint.center
  field_simp
  ring

lemma fits_weight {n : ℕ} (hn : 2 ≤ n) (A : Fin 3 → Fin n → Fin n → ℝ)
    (hA : ∀ c, PermTensor.Balanced (A c)) :
    PermSupport.Fits PermModel.feature (PermModel.rhs A) (PermJoint.weight A) := by
  have hF := cardP_pos n
  constructor
  · unfold PermJoint.weight
    rw [← Finset.sum_div, sum_density hn A hA, card_pair]
    field_simp
  · rintro ⟨c, i, l⟩
    unfold PermJoint.weight PermModel.feature PermModel.rhs
    simp only
    have : ∀ u : P n × P n, PermJoint.density A u / (Fintype.card (P n × P n) : ℝ) *
        (if PermJoint.channel c u i = l then (1:ℝ) else 0)
        = (if PermJoint.channel c u i = l then (1:ℝ) else 0) * PermJoint.density A u /
          (Fintype.card (P n × P n) : ℝ) := by intro u; ring
    simp_rw [this]
    rw [← Finset.sum_div, sum_ind_density hn A hA, card_pair]
    field_simp

lemma pair_count {n : ℕ} (x j l b : Fin n) :
    ∑ τ : P n, (if τ x = l then (1:ℝ) else 0) * (if τ j = b then (1:ℝ) else 0)
      = (if b = l then 0 else (Fintype.card (P n) : ℝ) / (n * (n - 1)))
        + ((if l = b then (Fintype.card (P n) : ℝ) / n else 0)
          - (if b = l then 0 else (Fintype.card (P n) : ℝ) / (n * (n - 1))))
          * (if x = j then 1 else 0) := by
  by_cases hxj : x = j
  · subst hxj
    rw [if_pos rfl]
    by_cases hlb : l = b
    · subst hlb
      rw [if_pos (rfl : l = l), if_pos (rfl : l = l)]
      simp only [mul_one, sub_zero, zero_add]
      rw [← cnt1 x l]
      apply Finset.sum_congr rfl
      intro τ _
      by_cases h : τ x = l <;> simp [h]
    · rw [if_neg hlb, if_neg (Ne.symm hlb)]
      simp only [zero_sub, mul_one, add_neg_cancel]
      apply Finset.sum_eq_zero
      intro τ _
      by_cases h : τ x = l
      · rw [if_pos h, if_neg]; simp
        rw [h]; exact hlb
      · simp [h]
  · rw [if_neg hxj, mul_zero, add_zero, ← cnt2' x j l b hxj]
    apply Finset.sum_congr rfl
    intro τ _
    by_cases h1 : τ x = l <;> by_cases h2 : τ j = b <;> simp [h1, h2]

lemma joint {n : ℕ} (hn : 2 ≤ n) (A : Fin 3 → Fin n → Fin n → ℝ)
    (hA : ∀ c, PermTensor.Balanced (A c)) (i l j b : Fin n) :
    ∑ u : P n × P n, (if u.1 i = l ∧ u.2 j = b then PermJoint.weight A u else 0)
      = PermTensor.canonical (A 0) (A 1) (A 2) i l j b := by
  have hn2 : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (n:ℝ) ≠ 0 := by linarith
  have hn1 : (n:ℝ) - 1 ≠ 0 := by linarith
  set F := (Fintype.card (P n) : ℝ) with hFdef
  have hF : 0 < F := cardP_pos n
  set I1 : P n → ℝ := fun a => if a i = l then 1 else 0 with hI1
  set I2 : P n → ℝ := fun a => if a j = b then 1 else 0 with hI2
  set s0 : P n → ℝ := fun a => PermEntries.score (PermJoint.center A 0) a with hs0
  set s1 : P n → ℝ := fun a => PermEntries.score (PermJoint.center A 1) a with hs1
  set s2 : P n → ℝ := fun a => PermEntries.score (PermJoint.center A 2) a with hs2
  have hpt : ∀ u : P n × P n, (if u.1 i = l ∧ u.2 j = b then PermJoint.weight A u else 0)
      = (I1 u.1 * I2 u.2 + ((n:ℝ) - 1) * (I1 u.1 * s0 u.1 * I2 u.2 + I1 u.1 * (I2 u.2 * s1 u.2)
          + I1 u.1 * I2 u.2 * s2 (u.2⁻¹ * u.1))) / (F * F) := by
    intro u
    unfold PermJoint.weight PermJoint.density
    rw [Fin.sum_univ_three, card_pair]
    simp only [hI1, hI2, hs0, hs1, hs2]
    by_cases h1 : u.1 i = l <;> by_cases h2 : u.2 j = b <;> simp [h1, h2] <;> rfl
  rw [Finset.sum_congr rfl (fun u _ => hpt u), ← Finset.sum_div, Fintype.sum_prod_type]
  simp only
  have hT0 : ∑ a : P n, ∑ c : P n, I1 a * I2 c = F / n * (F / n) := by
    rw [← Finset.sum_mul_sum, cnt1, cnt1]
  have hT1 : ∑ a : P n, ∑ c : P n, I1 a * s0 a * I2 c
      = (F / (n - 1) * PermJoint.center A 0 i l) * (F / n) := by
    rw [← Finset.sum_mul_sum, cnt1, S1 hn _ (cen_row A hA 0) (cen_col A hA 0)]
  have hT2 : ∑ a : P n, ∑ c : P n, I1 a * (I2 c * s1 c)
      = (F / n) * (F / (n - 1) * PermJoint.center A 1 j b) := by
    rw [← Finset.sum_mul_sum, cnt1, S1 hn _ (cen_row A hA 1) (cen_col A hA 1)]
  set β : ℝ := (if b = l then 0 else F / (n * (n - 1))) with hβ
  set α : ℝ := (if l = b then F / n else 0) - β with hα
  have hT3 : ∑ a : P n, ∑ c : P n, I1 a * I2 c * s2 (c⁻¹ * a)
      = α * (F / (n - 1) * PermJoint.center A 2 i j) := by
    rw [Finset.sum_comm]
    have e1 : ∀ c : P n, ∑ a : P n, I1 a * I2 c * s2 (c⁻¹ * a)
        = ∑ π : P n, I1 (c * π) * I2 c * s2 π := by
      intro c
      rw [← sum_mulLeft c]
      simp only [inv_mul_cancel_left]
    rw [Finset.sum_congr rfl (fun c _ => e1 c), Finset.sum_comm]
    have e2 : ∀ π : P n, ∑ c : P n, I1 (c * π) * I2 c * s2 π
        = β * s2 π + α * ((if π i = j then (1:ℝ) else 0) * s2 π) := by
      intro π
      rw [← Finset.sum_mul]
      have h3 : ∑ c : P n, I1 (c * π) * I2 c = β + α * (if π i = j then (1:ℝ) else 0) :=
        pair_count (π i) j l b
      rw [h3]
      ring
    rw [Finset.sum_congr rfl (fun π _ => e2 π), Finset.sum_add_distrib, ← Finset.mul_sum,
      ← Finset.mul_sum, S0 _ (cen_row A hA 2), S1 hn _ (cen_row A hA 2) (cen_col A hA 2)]
    ring
  have hsplit : ∑ a : P n, ∑ c : P n, (I1 a * I2 c + ((n:ℝ) - 1) * (I1 a * s0 a * I2 c
      + I1 a * (I2 c * s1 c) + I1 a * I2 c * s2 (c⁻¹ * a)))
      = ∑ a : P n, ∑ c : P n, I1 a * I2 c + ((n:ℝ) - 1) * (∑ a : P n, ∑ c : P n, I1 a * s0 a * I2 c
        + ∑ a : P n, ∑ c : P n, I1 a * (I2 c * s1 c)
        + ∑ a : P n, ∑ c : P n, I1 a * I2 c * s2 (c⁻¹ * a)) := by
    simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
  rw [hsplit, hT0, hT1, hT2, hT3]
  unfold PermTensor.canonical PermTensor.center PermTensor.kernel PermJoint.center
  rw [hα, hβ]
  by_cases hlb : l = b
  · rw [if_pos hlb, if_pos hlb.symm, if_pos hlb]
    field_simp
    ring
  · rw [if_neg hlb, if_neg (Ne.symm hlb), if_neg hlb]
    field_simp
    ring

lemma sum_p_density {n : ℕ} (A : Fin 3 → Fin n → Fin n → ℝ) (p : P n × P n → ℝ)
    (hp : PermSupport.Fits PermModel.feature (PermModel.rhs A) p) :
    ∑ u, p u * PermJoint.density A u
      = 1 + ((n:ℝ) - 1) * ∑ c : Fin 3, ∑ j, ∑ k, PermJoint.center A c j k * A c j k := by
  have hX : ∀ u, p u * PermJoint.density A u = p u + ((n:ℝ) - 1) *
      ∑ c : Fin 3, ∑ j, ∑ k, PermJoint.center A c j k *
        (p u * PermModel.feature u (c, j, k)) := by
    intro u
    unfold PermJoint.density
    rw [mul_add, mul_one, mul_left_comm, Finset.mul_sum]
    congr 2
    apply Finset.sum_congr rfl; intro c _
    unfold PermEntries.score
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro j _
    rw [ind_sum (PermJoint.channel c u j) (PermJoint.center A c j), Finset.mul_sum]
    apply Finset.sum_congr rfl; intro k _
    simp only [PermModel.feature]
    ring
  rw [Finset.sum_congr rfl (fun u _ => hX u), Finset.sum_add_distrib, hp.1, ← Finset.mul_sum]
  congr 2
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro c _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro j _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro k _
  rw [← Finset.mul_sum, hp.2 (c, j, k)]
  rfl

lemma weight_min {n : ℕ} (hn : 2 ≤ n) (A : Fin 3 → Fin n → Fin n → ℝ)
    (hA : ∀ c, PermTensor.Balanced (A c)) (p : P n × P n → ℝ)
    (hp : PermSupport.Fits PermModel.feature (PermModel.rhs A) p) :
    (∑ u, PermJoint.weight A u ^ 2) ≤ ∑ u, p u ^ 2 ∧
      ((∑ u, PermJoint.weight A u ^ 2) = ∑ u, p u ^ 2 ↔ p = PermJoint.weight A) := by
  have hw := fits_weight hn A hA
  have e : ∀ q : P n × P n → ℝ, ∑ u, PermJoint.weight A u * q u
      = (∑ u, q u * PermJoint.density A u) / (Fintype.card (P n × P n) : ℝ) := by
    intro q; unfold PermJoint.weight; rw [Finset.sum_div]
    apply Finset.sum_congr rfl; intro u _; ring
  have hcross : ∑ u, PermJoint.weight A u * p u = ∑ u, PermJoint.weight A u ^ 2 := by
    have : ∑ u, PermJoint.weight A u ^ 2 = ∑ u, PermJoint.weight A u * PermJoint.weight A u := by
      apply Finset.sum_congr rfl; intro u _; ring
    rw [this, e p, e (PermJoint.weight A), sum_p_density A p hp,
      sum_p_density A _ hw]
  have hdiff : ∑ u, (p u - PermJoint.weight A u) ^ 2
      = ∑ u, p u ^ 2 - ∑ u, PermJoint.weight A u ^ 2 := by
    have : ∀ u, (p u - PermJoint.weight A u) ^ 2
        = p u ^ 2 - 2 * (PermJoint.weight A u * p u) + PermJoint.weight A u ^ 2 := by
      intro u; ring
    rw [Finset.sum_congr rfl (fun u _ => this u), Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, hcross]
    ring
  have hnn : 0 ≤ ∑ u, (p u - PermJoint.weight A u) ^ 2 :=
    Finset.sum_nonneg (fun u _ => sq_nonneg _)
  refine ⟨by linarith, ?_⟩
  constructor
  · intro h
    have h0 : ∑ u, (p u - PermJoint.weight A u) ^ 2 = 0 := by linarith
    rw [Finset.sum_eq_zero_iff_of_nonneg (fun u _ => sq_nonneg _)] at h0
    funext u
    have := h0 u (Finset.mem_univ _)
    have := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp this
    linarith
  · intro h; rw [h]

lemma weight_pos {n : ℕ} (hn : 2 ≤ n) (A : Fin 3 → Fin n → Fin n → ℝ) (ε : ℝ)
    (hε : ((n:ℝ) - 1) * 3 * n * ε < 1) (hc : ∀ c i l, -ε ≤ PermJoint.center A c i l)
    (u : P n × P n) : 0 < PermJoint.weight A u := by
  have hn2 : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hsc : ∀ c : Fin 3, -((n:ℝ) * ε) ≤
      PermEntries.score (PermJoint.center A c) (PermJoint.channel c u) := by
    intro c
    unfold PermEntries.score
    have : ∑ _j : Fin n, (-ε) = -((n:ℝ) * ε) := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
    rw [← this]
    exact Finset.sum_le_sum (fun j _ => hc c j _)
  have hS : -(3 * ((n:ℝ) * ε)) ≤ ∑ c : Fin 3,
      PermEntries.score (PermJoint.center A c) (PermJoint.channel c u) := by
    rw [Fin.sum_univ_three]
    have := hsc 0; have := hsc 1; have := hsc 2
    linarith
  have hd : 0 < PermJoint.density A u := by
    unfold PermJoint.density
    have h1 : ((n:ℝ) - 1) * (-(3 * ((n:ℝ) * ε))) ≤ ((n:ℝ) - 1) * ∑ c : Fin 3,
        PermEntries.score (PermJoint.center A c) (PermJoint.channel c u) :=
      mul_le_mul_of_nonneg_left hS (by linarith)
    nlinarith
  unfold PermJoint.weight
  apply div_pos hd
  exact_mod_cast Fintype.card_pos

lemma thin_clause {n : ℕ} (hn : 2 ≤ n) (ε : ℝ) :
    PermTensor.Balanced (PermModel.thin n ε) ∧
      PermJoint.density (fun _ => PermModel.thin n ε) ((1, 1) : P n × P n)
        = 1 - ((n:ℝ) - 1) * 3 * n * ε := by
  have hn2 : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (n:ℝ) ≠ 0 := by linarith
  have hn1 : (n:ℝ) - 1 ≠ 0 := by linarith
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro i
    unfold PermModel.thin
    rw [Finset.sum_sub_distrib, Finset.sum_ite_eq]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      Finset.mem_univ, if_true]
    field_simp
    ring
  · intro l
    unfold PermModel.thin
    rw [Finset.sum_sub_distrib, Finset.sum_ite_eq']
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      Finset.mem_univ, if_true]
    field_simp
    ring
  · unfold PermJoint.density
    have hch : ∀ c : Fin 3, PermJoint.channel c ((1, 1) : P n × P n) = 1 := by
      intro c; fin_cases c <;> simp [PermJoint.channel]
    simp only [hch]
    unfold PermEntries.score PermJoint.center PermModel.thin
    simp only [Equiv.Perm.one_apply, if_true, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    field_simp
    ring

lemma canon_margins {n : ℕ} (hn : 2 ≤ n) (A B C : Fin n → Fin n → ℝ)
    (hA : PermTensor.Balanced A) (hB : PermTensor.Balanced B) (hC : PermTensor.Balanced C) :
    PermTensor.HasMargins A B C (PermTensor.canonical A B C) := by
  have hn2 : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (n:ℝ) ≠ 0 := by linarith
  have hn1 : (n:ℝ) - 1 ≠ 0 := by linarith
  have rA := hA.row; have cA := hA.col
  have rB := hB.row; have cB := hB.col
  have rC := hC.row; have cC := hC.col
  constructor
  · intro l j b
    simp only [PermTensor.canonical, PermTensor.center, PermTensor.kernel,
      Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_div, Finset.sum_sub_distrib,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, cA, cC]
    field_simp
    ring
  · intro i j b
    simp only [PermTensor.canonical, PermTensor.center, PermTensor.kernel,
      Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum, Finset.sum_sub_distrib,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, rA,
      Finset.sum_ite_eq', Finset.mem_univ, if_true]
    field_simp
    ring
  · intro i l b
    simp only [PermTensor.canonical, PermTensor.center, PermTensor.kernel,
      Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_div, ← Finset.mul_sum,
      Finset.sum_sub_distrib,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, cB, rC]
    field_simp
    ring
  · intro i l j
    simp only [PermTensor.canonical, PermTensor.center, PermTensor.kernel,
      Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum, Finset.sum_sub_distrib,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, rB,
      Finset.sum_ite_eq, Finset.mem_univ, if_true]
    field_simp
    ring
  · intro i j
    simp only [PermTensor.canonical, PermTensor.center, PermTensor.kernel,
      Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum, Finset.sum_sub_distrib,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, rA, rB,
      if_true]
    field_simp
    ring

lemma ortho {n : ℕ} (X : Fin n → Fin n → Fin n → ℝ) (Y Z : Fin n → Fin n → ℝ)
    (D : Fin n → Fin n → Fin n → Fin n → ℝ)
    (h1 : ∀ l j b, ∑ i, D i l j b = 0) (h4 : ∀ i l j, ∑ b, D i l j b = 0)
    (h5 : ∀ i j, ∑ l, D i l j l = 0) :
    ∑ i, ∑ j, ∑ l, ∑ b, (X i l j + Y j b + Z i j * (if l = b then 1 else 0)) * D i l j b = 0 := by
  have hX : ∑ i, ∑ j, ∑ l, ∑ b, X i l j * D i l j b = 0 := by
    simp only [← Finset.mul_sum, h4, mul_zero, Finset.sum_const_zero]
  have hZ : ∑ i, ∑ j, ∑ l, ∑ b, Z i j * (if l = b then 1 else 0) * D i l j b = 0 := by
    have : ∀ i j l, ∑ b, Z i j * (if l = b then (1:ℝ) else 0) * D i l j b = Z i j * D i l j l := by
      intro i j l
      simp only [mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq,
        Finset.mem_univ, if_true]
    simp only [this, ← Finset.mul_sum, h5, mul_zero, Finset.sum_const_zero]
  have hY : ∑ i, ∑ j, ∑ l, ∑ b, Y j b * D i l j b = 0 := by
    rw [Finset.sum_comm]
    apply Finset.sum_eq_zero; intro j _
    rw [Finset.sum_comm]
    apply Finset.sum_eq_zero; intro l _
    rw [Finset.sum_comm]
    apply Finset.sum_eq_zero; intro b _
    rw [← Finset.mul_sum, h1]; simp
  simp only [add_mul, Finset.sum_add_distrib]
  rw [hX, hY, hZ]; ring

lemma sum4_sq_zero {n : ℕ} (D : Fin n → Fin n → Fin n → Fin n → ℝ)
    (h : ∑ i, ∑ j, ∑ l, ∑ b, D i l j b ^ 2 = 0) : ∀ i l j b, D i l j b = 0 := by
  intro i l j b
  have e1 := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => by positivity)).mp h i
    (Finset.mem_univ _)
  have e2 := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => by positivity)).mp e1 j
    (Finset.mem_univ _)
  have e3 := (Finset.sum_eq_zero_iff_of_nonneg (fun l _ => by positivity)).mp e2 l
    (Finset.mem_univ _)
  have e4 := (Finset.sum_eq_zero_iff_of_nonneg (fun b _ => by positivity)).mp e3 b
    (Finset.mem_univ _)
  exact pow_eq_zero_iff (n := 2) (by norm_num) |>.mp e4

lemma energy_min {n : ℕ} (hn : 2 ≤ n) (A B C : Fin n → Fin n → ℝ)
    (hA : PermTensor.Balanced A) (hB : PermTensor.Balanced B) (hC : PermTensor.Balanced C)
    (U : PermTensor.Tensor n) (hU : PermTensor.HasMargins A B C U) :
    PermTensor.energy (PermTensor.canonical A B C) ≤ PermTensor.energy U ∧
      (PermTensor.energy U = PermTensor.energy (PermTensor.canonical A B C) ↔
        U = PermTensor.canonical A B C) := by
  have hQ := canon_margins hn A B C hA hB hC
  set Q := PermTensor.canonical A B C with hQdef
  have h1 : ∀ l j b, ∑ i, (U i l j b - Q i l j b) = 0 := by
    intro l j b; rw [Finset.sum_sub_distrib, hU.sum_first, hQ.sum_first]; ring
  have h4 : ∀ i l j, ∑ b, (U i l j b - Q i l j b) = 0 := by
    intro i l j; rw [Finset.sum_sub_distrib, hU.sum_fourth, hQ.sum_fourth]; ring
  have h5 : ∀ i j, ∑ l, (U i l j l - Q i l j l) = 0 := by
    intro i j; rw [Finset.sum_sub_distrib, hU.diagonal, hQ.diagonal]; ring
  have hO := ortho (fun i l j => ((n:ℝ)⁻¹) ^ 2 + PermTensor.center A i l * (n:ℝ)⁻¹
      - PermTensor.center C i j / (n - 1) * (n:ℝ)⁻¹)
    (fun j b => PermTensor.center B j b * (n:ℝ)⁻¹)
    (fun i j => PermTensor.center C i j / (n - 1))
    (fun i l j b => U i l j b - Q i l j b) h1 h4 h5
  have hQe : ∀ i l j b, Q i l j b = ((n:ℝ)⁻¹) ^ 2 + PermTensor.center A i l * (n:ℝ)⁻¹
      - PermTensor.center C i j / (n - 1) * (n:ℝ)⁻¹ + PermTensor.center B j b * (n:ℝ)⁻¹
      + PermTensor.center C i j / (n - 1) * (if l = b then 1 else 0) := by
    intro i l j b
    simp only [hQdef, PermTensor.canonical, PermTensor.kernel]
    ring
  simp only [← hQe] at hO
  have hsplit : PermTensor.energy U = PermTensor.energy Q
      + 2 * (∑ i, ∑ j, ∑ l, ∑ b, Q i l j b * (U i l j b - Q i l j b))
      + ∑ i, ∑ j, ∑ l, ∑ b, (U i l j b - Q i l j b) ^ 2 := by
    have hpt : ∀ i l j b, U i l j b ^ 2 = Q i l j b ^ 2
        + 2 * (Q i l j b * (U i l j b - Q i l j b)) + (U i l j b - Q i l j b) ^ 2 := by
      intro i l j b; ring
    unfold PermTensor.energy
    simp only [hpt, Finset.sum_add_distrib, Finset.mul_sum]
  rw [hO, mul_zero, add_zero] at hsplit
  have hnn : 0 ≤ ∑ i, ∑ j, ∑ l, ∑ b, (U i l j b - Q i l j b) ^ 2 :=
    Finset.sum_nonneg (fun i _ => Finset.sum_nonneg (fun j _ => Finset.sum_nonneg
      (fun l _ => Finset.sum_nonneg (fun b _ => sq_nonneg _))))
  refine ⟨by linarith, ?_⟩
  constructor
  · intro h
    have h0 : ∑ i, ∑ j, ∑ l, ∑ b, (U i l j b - Q i l j b) ^ 2 = 0 := by linarith
    have := sum4_sq_zero (fun i l j b => U i l j b - Q i l j b) h0
    funext i l j b
    have := this i l j b
    linarith
  · intro h; rw [h]

section Support
variable {Ω J : Type*} [Fintype Ω]

lemma lift_law {D : Ω → J → ℝ} {b : J → ℝ} {x z : Ω → ℝ} {t : ℝ}
    (h : PermSupport.Lift D b x z t) : PermSupport.Law D b (fun w => x w / t) := by
  obtain ⟨ht, hsum, hD, hz⟩ := h
  have htpos : 0 < t := by linarith
  refine ⟨fun w => div_nonneg (le_trans (hz w).1 (hz w).2.2) htpos.le, ?_, ?_⟩
  · rw [← Finset.sum_div, hsum, div_self htpos.ne']
  · intro j
    have : ∑ w, x w / t * D w j = (∑ w, x w * D w j) / t := by
      rw [Finset.sum_div]; apply Finset.sum_congr rfl; intro w _; ring
    rw [this, hD j]; field_simp

lemma lift_pos_viable {D : Ω → J → ℝ} {b : J → ℝ} {x z : Ω → ℝ} {t : ℝ}
    (h : PermSupport.Lift D b x z t) (w : Ω) (hw : 0 < x w) : PermSupport.viable D b w := by
  refine ⟨_, lift_law h, ?_⟩
  have : 0 < t := by linarith [h.1]
  exact div_pos hw this

lemma lift_z_le {D : Ω → J → ℝ} {b : J → ℝ} {x z : Ω → ℝ} {t : ℝ}
    (h : PermSupport.Lift D b x z t) (w : Ω) :
    z w ≤ (by classical exact if PermSupport.viable D b w then 1 else 0) := by
  classical
  by_cases hv : PermSupport.viable D b w
  · simp only [hv, if_true]; exact (h.2.2.2 w).2.1
  · simp only [hv, if_false]
    by_contra hc
    exact hv (lift_pos_viable h w (lt_of_lt_of_le (not_le.mp hc) (h.2.2.2 w).2.2))

lemma full_law (D : Ω → J → ℝ) (b : J → ℝ) (hex : ∃ p, PermSupport.Law D b p) :
    ∃ q, PermSupport.Law D b q ∧ ∀ w, PermSupport.viable D b w → 0 < q w := by
  classical
  obtain ⟨p0, hp0⟩ := hex
  let Pf : Ω → Ω → ℝ := fun w => if h : PermSupport.viable D b w then Classical.choose h else p0
  have hPf : ∀ w, PermSupport.Law D b (Pf w) := by
    intro w
    by_cases h : PermSupport.viable D b w
    · simp only [Pf, h, dif_pos]; exact (Classical.choose_spec h).1
    · simp only [Pf, h, dif_neg, not_false_eq_true]; exact hp0
  have hPpos : ∀ w, PermSupport.viable D b w → 0 < Pf w w := by
    intro w h
    simp only [Pf, h, dif_pos]; exact (Classical.choose_spec h).2
  have hne : Nonempty Ω := by
    by_contra hc
    rw [not_nonempty_iff] at hc
    have := hp0.2.1
    rw [Finset.univ_eq_empty, Finset.sum_empty] at this
    norm_num at this
  have hN : (0:ℝ) < Fintype.card Ω := by exact_mod_cast Fintype.card_pos
  refine ⟨fun v => (∑ w, Pf w v) / (Fintype.card Ω : ℝ), ⟨?_, ?_, ?_⟩, ?_⟩
  · intro v
    exact div_nonneg (Finset.sum_nonneg (fun w _ => (hPf w).1 v)) hN.le
  · rw [← Finset.sum_div, Finset.sum_comm]
    simp only [fun w => (hPf w).2.1, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
    field_simp
  · intro j
    have : ∑ v, (∑ w, Pf w v) / (Fintype.card Ω : ℝ) * D v j
        = (∑ w, ∑ v, Pf w v * D v j) / (Fintype.card Ω : ℝ) := by
      rw [Finset.sum_comm, Finset.sum_div]
      apply Finset.sum_congr rfl; intro v _
      rw [div_mul_eq_mul_div, Finset.sum_mul]
    rw [this]
    simp only [fun w => (hPf w).2.2 j, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    field_simp
  · intro w hw
    apply div_pos _ hN
    calc (0:ℝ) < Pf w w := hPpos w hw
      _ ≤ ∑ w', Pf w' w :=
        Finset.single_le_sum (f := fun w' => Pf w' w) (fun w' _ => (hPf w').1 w)
          (Finset.mem_univ w)

lemma part2 (D : Ω → J → ℝ) (b : J → ℝ) (hex : ∃ p, PermSupport.Law D b p) :
    (∃ x z t, PermSupport.Lift D b x z t ∧
        (∀ w, (z w = 1 ↔ PermSupport.viable D b w) ∧ (z w = 0 ↔ ¬PermSupport.viable D b w)) ∧
        ∀ x' z' t', PermSupport.Lift D b x' z' t' → ∀ w, z' w ≤ z w) ∧
      (∀ x z t, PermSupport.Lift D b x z t →
        (∀ x' z' t', PermSupport.Lift D b x' z' t' → (∑ w, z' w) ≤ ∑ w, z w) →
        PermSupport.Law D b (fun w => x w / t) ∧
          ∀ w, (0 < x w / t ↔ PermSupport.viable D b w) ∧ (z w = 1 ↔ PermSupport.viable D b w)) := by
  classical
  obtain ⟨q, hq, hqpos⟩ := full_law D b hex
  let zs : Ω → ℝ := fun w => if PermSupport.viable D b w then 1 else 0
  let t : ℝ := 1 + ∑ w, (if PermSupport.viable D b w then 1 / q w else 0)
  have hterm : ∀ w, 0 ≤ (if PermSupport.viable D b w then 1 / q w else 0) := by
    intro w
    by_cases hv : PermSupport.viable D b w
    · simp only [hv, if_true]; exact (one_div_pos.mpr (hqpos w hv)).le
    · simp only [hv, if_false]; exact le_refl _
  have ht1 : 1 ≤ t := by
    have := Finset.sum_nonneg (fun w (_ : w ∈ Finset.univ) => hterm w)
    simp only [t]; linarith
  have hlift : PermSupport.Lift D b (fun w => t * q w) zs t := by
    refine ⟨ht1, ?_, ?_, ?_⟩
    · rw [← Finset.mul_sum, hq.2.1, mul_one]
    · intro j
      have : ∑ w, t * q w * D w j = t * ∑ w, q w * D w j := by
        rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro w _; ring
      rw [this, hq.2.2 j]
    · intro w
      by_cases hv : PermSupport.viable D b w
      · simp only [zs, hv, if_true]
        refine ⟨by norm_num, le_refl _, ?_⟩
        have hqw := hqpos w hv
        have hle : 1 / q w ≤ t := by
          have := Finset.single_le_sum (f := fun w => if PermSupport.viable D b w then 1 / q w else 0)
            (fun w _ => hterm w) (Finset.mem_univ w)
          simp only [hv, if_true] at this
          simp only [t]; linarith
        have := mul_le_mul_of_nonneg_right hle hqw.le
        rw [one_div, inv_mul_cancel₀ hqw.ne'] at this
        exact this
      · simp only [zs, hv, if_false]
        refine ⟨le_refl _, by norm_num, ?_⟩
        exact mul_nonneg (by linarith) (hq.1 w)
  have hzs_max : ∀ x' z' t', PermSupport.Lift D b x' z' t' → ∀ w, z' w ≤ zs w := by
    intro x' z' t' h w
    exact lift_z_le h w
  have hzs_prop : ∀ w, (zs w = 1 ↔ PermSupport.viable D b w) ∧
      (zs w = 0 ↔ ¬PermSupport.viable D b w) := by
    intro w
    by_cases hv : PermSupport.viable D b w <;> simp [zs, hv]
  refine ⟨⟨_, zs, t, hlift, hzs_prop, hzs_max⟩, ?_⟩
  intro x z t' hl hmax
  have hle : ∀ w, z w ≤ zs w := fun w => hzs_max x z t' hl w
  have hsum := hmax _ _ _ hlift
  have heq : ∀ w, z w = zs w := by
    have h0 : ∑ w, (zs w - z w) = 0 := by
      apply le_antisymm
      · rw [Finset.sum_sub_distrib]; linarith
      · exact Finset.sum_nonneg (fun w _ => by linarith [hle w])
    rw [Finset.sum_eq_zero_iff_of_nonneg (fun w _ => by linarith [hle w])] at h0
    intro w; linarith [h0 w (Finset.mem_univ _)]
  refine ⟨lift_law hl, fun w => ⟨?_, ?_⟩⟩
  · constructor
    · intro hpos
      exact ⟨_, lift_law hl, hpos⟩
    · intro hv
      have hz1 : z w = 1 := by rw [heq w]; exact (hzs_prop w).1.mpr hv
      have hx : 1 ≤ x w := by rw [← hz1]; exact (hl.2.2.2 w).2.2
      have : 0 < t' := by linarith [hl.1]
      exact div_pos (by linarith) this
  · rw [heq w]; exact (hzs_prop w).1

end Support

section Network

def Rt {v n : ℕ} (τ : P n) (c : Fin v) (g : Fin v → P n) : Fin v → P n :=
  Function.update g c (g c * τ)

def RtE {v n : ℕ} (τ : P n) (c : Fin v) : (Fin v → P n) ≃ (Fin v → P n) where
  toFun := Rt τ c
  invFun := Rt τ⁻¹ c
  left_inv := by
    intro g; funext x
    by_cases hx : x = c
    · subst hx; simp [Rt]
    · simp [Rt, Function.update_of_ne hx]
  right_inv := by
    intro g; funext x
    by_cases hx : x = c
    · subst hx; simp [Rt]
    · simp [Rt, Function.update_of_ne hx]

lemma sum_Rt {v n : ℕ} (τ : P n) (c : Fin v) (X : (Fin v → P n) → ℝ) :
    ∑ g, X (Rt τ c g) = ∑ g, X g :=
  Fintype.sum_equiv (RtE τ c) _ _ (fun _ => rfl)

lemma sum_avg {v n : ℕ} (c : Fin v) (X : (Fin v → P n) → ℝ) :
    (Fintype.card (P n) : ℝ) * ∑ g, X g = ∑ g, ∑ τ : P n, X (Rt τ c g) := by
  rw [Finset.sum_comm]
  simp only [sum_Rt, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

lemma rel_Rt_fst {v n : ℕ} (τ : P n) (g : Fin v → P n) (e : PermNetwork.Edge v) :
    PermNetwork.relative (Rt τ e.1.1 g) e = PermNetwork.relative g e * τ := by
  have hne : e.1.2 ≠ e.1.1 := ne_of_gt e.2
  simp [PermNetwork.relative, Rt, Function.update_of_ne hne, mul_assoc]

lemma rel_Rt_snd {v n : ℕ} (τ : P n) (g : Fin v → P n) (e : PermNetwork.Edge v) :
    PermNetwork.relative (Rt τ e.1.2 g) e = τ⁻¹ * PermNetwork.relative g e := by
  have hne : e.1.1 ≠ e.1.2 := ne_of_lt e.2
  simp [PermNetwork.relative, Rt, Function.update_of_ne hne, mul_assoc]

lemma rel_Rt_other {v n : ℕ} (τ : P n) (g : Fin v → P n) (e : PermNetwork.Edge v) (c : Fin v)
    (h1 : e.1.1 ≠ c) (h2 : e.1.2 ≠ c) :
    PermNetwork.relative (Rt τ c g) e = PermNetwork.relative g e := by
  simp [PermNetwork.relative, Rt, Function.update_of_ne h1, Function.update_of_ne h2]

lemma net_sum1 {v n : ℕ} (e : PermNetwork.Edge v) (f : P n → ℝ) :
    ∑ g : Fin v → P n, f (PermNetwork.relative g e)
      = (Fintype.card (Fin v → P n) : ℝ) / (Fintype.card (P n) : ℝ) * ∑ σ, f σ := by
  have hF := cardP_pos n
  have h := sum_avg e.1.1 (fun g => f (PermNetwork.relative g e))
  simp only [rel_Rt_fst, sum_mulLeft (f := f)] at h
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h
  field_simp
  linarith

lemma net_pair0 {v n : ℕ} (e e' : PermNetwork.Edge v) (hee : e' ≠ e) (φ ψ : P n → ℝ)
    (hψ : ∑ σ, ψ σ = 0) :
    ∑ g : Fin v → P n, φ (PermNetwork.relative g e) * ψ (PermNetwork.relative g e') = 0 := by
  have hF := cardP_pos n
  by_cases hc : e.1.1 ≠ e'.1.1 ∧ e.1.2 ≠ e'.1.1
  · have h := sum_avg e'.1.1 (fun g => φ (PermNetwork.relative g e) * ψ (PermNetwork.relative g e'))
    simp only [rel_Rt_fst, rel_Rt_other _ _ e _ hc.1 hc.2] at h
    simp only [← Finset.mul_sum, sum_mulLeft (f := ψ), hψ, mul_zero,
      Finset.sum_const_zero] at h
    rcases mul_eq_zero.mp h with h | h
    · linarith
    · exact h
  · by_cases hd : e.1.1 ≠ e'.1.2 ∧ e.1.2 ≠ e'.1.2
    · have h := sum_avg e'.1.2
        (fun g => φ (PermNetwork.relative g e) * ψ (PermNetwork.relative g e'))
      simp only [rel_Rt_snd, rel_Rt_other _ _ e _ hd.1 hd.2] at h
      simp only [← Finset.mul_sum] at h
      have hs : ∀ ρ : P n, ∑ τ : P n, ψ (τ⁻¹ * ρ) = 0 := by
        intro ρ; rw [sum_inv_mul ρ ψ, hψ]
      simp only [hs, mul_zero, Finset.sum_const_zero] at h
      rcases mul_eq_zero.mp h with h | h
      · linarith
      · exact h
    · exfalso
      apply hee
      have h1 := e.2
      have h2 := e'.2
      rw [not_and_or, not_not, not_not] at hc hd
      apply Subtype.ext
      apply Prod.ext
      · rcases hc with hc | hc <;> rcases hd with hd | hd
        · rw [← hc, ← hd] at h2; exact absurd h2 (lt_irrefl _)
        · exact hc.symm
        · rw [← hc, ← hd] at h2; exact absurd (h1.trans h2) (lt_irrefl _)
        · rw [← hc, ← hd] at h2; exact absurd h2 (lt_irrefl _)
      · rcases hc with hc | hc <;> rcases hd with hd | hd
        · rw [← hc, ← hd] at h2; exact absurd h2 (lt_irrefl _)
        · exact hd.symm
        · rw [← hc, ← hd] at h2; exact absurd (h1.trans h2) (lt_irrefl _)
        · rw [← hc, ← hd] at h2; exact absurd h2 (lt_irrefl _)

lemma part3 (v n : ℕ) (hn : 2 ≤ n) (S : Finset (PermNetwork.Edge v))
    (H : PermNetwork.Edge v → Fin n → Fin n → ℝ)
    (hr : ∀ e ∈ S, ∀ i, ∑ l, H e i l = 0) (hc : ∀ e ∈ S, ∀ l, ∑ i, H e i l = 0) :
    PermEntries.mean (PermNetwork.density S H) = 1 ∧
      (∀ e ∈ S, ∀ i l, PermEntries.mean (fun g : Fin v → P n =>
        if (PermNetwork.relative g e) i = l then PermNetwork.density S H g else 0)
          = 1 / (n:ℝ) + H e i l) ∧
      (∀ δ : PermNetwork.Edge v → ℝ, (∀ e ∈ S, ∀ i l, -δ e ≤ H e i l) →
        (n:ℝ) * ((n:ℝ) - 1) * (∑ e ∈ S, δ e) < 1 → ∀ g, 0 < PermNetwork.density S H g) := by
  have hn2 : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (n:ℝ) ≠ 0 := by linarith
  have hn1 : (n:ℝ) - 1 ≠ 0 := by linarith
  have hF := cardP_pos n
  have hG : (0:ℝ) < Fintype.card (Fin v → P n) := by exact_mod_cast Fintype.card_pos
  have hS0 : ∀ e ∈ S, ∑ σ : P n, PermEntries.score (H e) σ = 0 :=
    fun e he => S0 _ (hr e he)
  refine ⟨?_, ?_, ?_⟩
  · unfold PermEntries.mean PermNetwork.density
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_comm]
    have : ∀ e ∈ S, ∑ g : Fin v → P n, PermEntries.score (H e) (PermNetwork.relative g e) = 0 := by
      intro e he
      rw [net_sum1 e (fun σ => PermEntries.score (H e) σ), hS0 e he, mul_zero]
    rw [Finset.sum_eq_zero this]
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, mul_zero, add_zero]
    field_simp
  · intro e he i l
    unfold PermEntries.mean
    have hpt : ∀ g : Fin v → P n, (if (PermNetwork.relative g e) i = l then
        PermNetwork.density S H g else 0)
        = (if (PermNetwork.relative g e) i = l then (1:ℝ) else 0) + ((n:ℝ) - 1) *
          ∑ e' ∈ S, (if (PermNetwork.relative g e) i = l then (1:ℝ) else 0) *
            PermEntries.score (H e') (PermNetwork.relative g e') := by
      intro g
      unfold PermNetwork.density
      rw [← Finset.mul_sum]
      by_cases h : (PermNetwork.relative g e) i = l <;> simp [h]
    rw [Finset.sum_congr rfl (fun g _ => hpt g), Finset.sum_add_distrib, ← Finset.mul_sum,
      Finset.sum_comm]
    have hX : ∀ e' ∈ S, ∑ g : Fin v → P n, (if (PermNetwork.relative g e) i = l then (1:ℝ) else 0) *
        PermEntries.score (H e') (PermNetwork.relative g e')
        = if e' = e then (Fintype.card (Fin v → P n) : ℝ) / (Fintype.card (P n) : ℝ) *
          ((Fintype.card (P n) : ℝ) / (n - 1) * H e i l) else 0 := by
      intro e' he'
      by_cases hee : e' = e
      · subst hee
        rw [if_pos rfl]
        rw [net_sum1 e' (fun σ => (if σ i = l then (1:ℝ) else 0) * PermEntries.score (H e') σ),
          S1 hn _ (hr e' he') (hc e' he')]
      · rw [if_neg hee]
        exact net_pair0 e e' hee (fun σ => if σ i = l then (1:ℝ) else 0) _ (hS0 e' he')
    rw [Finset.sum_congr rfl hX, Finset.sum_ite_eq' S e, if_pos he,
      net_sum1 e (fun σ => if σ i = l then (1:ℝ) else 0), cnt1]
    field_simp
  · intro δ hδ hsum g
    unfold PermNetwork.density
    have hsc : ∀ e ∈ S, -((n:ℝ) * δ e) ≤ PermEntries.score (H e) (PermNetwork.relative g e) := by
      intro e he
      unfold PermEntries.score
      have : ∑ _j : Fin n, (-δ e) = -((n:ℝ) * δ e) := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
      rw [← this]
      exact Finset.sum_le_sum (fun j _ => hδ e he j _)
    have hS : -((n:ℝ) * ∑ e ∈ S, δ e) ≤ ∑ e ∈ S,
        PermEntries.score (H e) (PermNetwork.relative g e) := by
      rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
      exact Finset.sum_le_sum hsc
    have h1 : ((n:ℝ) - 1) * (-((n:ℝ) * ∑ e ∈ S, δ e)) ≤ ((n:ℝ) - 1) * ∑ e ∈ S,
        PermEntries.score (H e) (PermNetwork.relative g e) :=
      mul_le_mul_of_nonneg_left hS (by linarith)
    nlinarith

end Network

end OMAProof423090

theorem OMA.solution : type_of% @OMA.S_mo_423090.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro n hn A hA Q
    exact ⟨OMAProof423090.canon_margins hn _ _ _ (hA 0) (hA 1) (hA 2),
      fun U hU => OMAProof423090.energy_min hn _ _ _ (hA 0) (hA 1) (hA 2) U hU,
      OMAProof423090.fits_weight hn A hA,
      fun i l j b => OMAProof423090.joint hn A hA i l j b,
      fun p hp => OMAProof423090.weight_min hn A hA p hp,
      fun ε hε hc u => OMAProof423090.weight_pos hn A ε hε hc u,
      fun ε => OMAProof423090.thin_clause hn ε⟩
  · intro n A hex
    exact OMAProof423090.part2 _ _ hex
  · intro v n hn S H hr hc
    exact OMAProof423090.part3 v n hn S H hr hc
