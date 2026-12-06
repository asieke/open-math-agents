import OMAStatements.S_mo_350917

open Matrix Polynomial

namespace Mo350917

variable {ι : Type} [Fintype ι] [DecidableEq ι]

def tv (i j : ι) (h : i ≠ j) (c : ℝ) : SpecialLinearGroup ι ℝ :=
  ⟨transvection i j c, det_transvection_of_ne i j h c⟩

lemma sl_ext (A B : SpecialLinearGroup ι ℝ) (h : (A : Matrix ι ι ℝ) = (B : Matrix ι ι ℝ)) :
    A = B := Subtype.ext h

lemma tv_val (i j : ι) (h : i ≠ j) (c : ℝ) :
    ((tv i j h c : SpecialLinearGroup ι ℝ) : Matrix ι ι ℝ) = transvection i j c := rfl

lemma tv_add (i j : ι) (h : i ≠ j) (s t : ℝ) : tv i j h (s + t) = tv i j h s * tv i j h t := by
  apply sl_ext
  rw [Matrix.SpecialLinearGroup.coe_mul, tv_val, tv_val, tv_val, transvection_mul_transvection_same i j h]

lemma tv_zero (i j : ι) (h : i ≠ j) : tv i j h 0 = 1 := by
  apply sl_ext
  rw [tv_val, transvection_zero, Matrix.SpecialLinearGroup.coe_one]

lemma continuous_tv (i j : ι) (h : i ≠ j) : Continuous (tv i j h) := by
  apply Continuous.subtype_mk
  apply continuous_matrix
  intro x y
  simp only [transvection, Matrix.add_apply, Matrix.single_apply, Matrix.one_apply]
  split_ifs <;> fun_prop

lemma torus_conj (i j : ι) (h : i ≠ j) (s : ℝ) (hs : 0 < s) :
    ∃ g : SpecialLinearGroup ι ℝ, g * tv i j h 1 = tv i j h s * g := by
  obtain ⟨a, ha, ha2⟩ : ∃ a : ℝ, a ≠ 0 ∧ a * a = s :=
    ⟨Real.sqrt s, (Real.sqrt_pos.2 hs).ne', Real.mul_self_sqrt hs.le⟩
  let d : ι → ℝ := fun k => (if k = i then a else 1) * (if k = j then a⁻¹ else 1)
  have hdet : det (diagonal d) = 1 := by
    rw [det_diagonal, Finset.prod_mul_distrib]
    simp [ha]
  obtain ⟨g, hg⟩ : ∃ g : SpecialLinearGroup ι ℝ, (g : Matrix ι ι ℝ) = diagonal d :=
    ⟨⟨diagonal d, hdet⟩, rfl⟩
  refine ⟨g, ?_⟩
  apply sl_ext
  rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul, tv_val, tv_val, hg]
  clear hg hdet
  ext x y
  rw [Matrix.diagonal_mul, Matrix.mul_diagonal]
  simp only [transvection, Matrix.add_apply, Matrix.one_apply, Matrix.single_apply, d]
  by_cases hxy : x = y
  · subst hxy
    have hc : ¬ (i = x ∧ j = x) := fun hc => h (hc.1.trans hc.2.symm)
    simp [hc]
  · by_cases hc : i = x ∧ j = y
    · obtain ⟨rfl, rfl⟩ := hc
      simp [h, h.symm]
      field_simp
      linarith
    · simp [hc, hxy]


/-! polynomial along arithmetic progressions + continuity -/

lemma frechet_aux (f : ℝ → ℝ) (hf : Continuous f)
    (H : ∀ x : ℝ, ∀ h : ℝ, 0 < h → ∃ p : ℝ[X], ∀ k : ℕ, f (x + k * h) = p.eval (k : ℝ)) (x : ℝ) :
    ∃ P : ℝ[X], ∀ t, x ≤ t → f t = P.eval t := by
  obtain ⟨p1, hp1⟩ := H x 1 one_pos
  have key : ∀ q : ℕ, 0 < q → ∀ j : ℕ, f (x + (j : ℝ) / (q : ℝ)) = p1.eval ((j : ℝ) / (q : ℝ)) := by
    intro q hq j
    have hq' : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hq.ne'
    obtain ⟨pq, hpq⟩ := H x (1 / (q : ℝ)) (by positivity)
    have hcomp : pq.comp (C (q : ℝ) * X) = p1 := by
      apply Polynomial.eq_of_infinite_eval_eq
      apply Set.Infinite.mono _ (Set.infinite_range_of_injective (Nat.cast_injective (R := ℝ)))
      rintro _ ⟨k, rfl⟩
      show eval (k : ℝ) (pq.comp (C (q : ℝ) * X)) = eval (k : ℝ) p1
      simp only [eval_comp, eval_mul, eval_C, eval_X]
      have h1 := hpq (q * k)
      have h2 := hp1 k
      rw [Nat.cast_mul] at h1
      rw [← h1, ← h2]
      congr 1
      field_simp
    have h1 := hpq j
    have e1 : (q : ℝ) * ((j : ℝ) / (q : ℝ)) = (j : ℝ) := by field_simp
    have e2 : x + (j : ℝ) / (q : ℝ) = x + (j : ℝ) * (1 / (q : ℝ)) := by ring
    rw [← hcomp, eval_comp, eval_mul, eval_C, eval_X, e1, e2]
    exact h1
  refine ⟨p1.comp (X - C x), fun t ht => ?_⟩
  have hs : 0 ≤ t - x := sub_nonneg.2 ht
  have hlim : Filter.Tendsto (fun n : ℕ => ((⌊(t - x) * (n : ℝ)⌋₊ : ℝ)) / (n : ℝ)) Filter.atTop
      (nhds (t - x)) :=
    (tendsto_nat_floor_mul_div_atTop hs).comp tendsto_natCast_atTop_atTop
  have h1 : Filter.Tendsto (fun n : ℕ => f (x + ((⌊(t - x) * (n : ℝ)⌋₊ : ℝ)) / (n : ℝ)))
      Filter.atTop (nhds (f (x + (t - x)))) :=
    (hf.tendsto _).comp (tendsto_const_nhds.add hlim)
  have h2 : Filter.Tendsto (fun n : ℕ => p1.eval (((⌊(t - x) * (n : ℝ)⌋₊ : ℝ)) / (n : ℝ)))
      Filter.atTop (nhds (p1.eval (t - x))) :=
    (p1.continuous.tendsto _).comp hlim
  have h3 : (fun n : ℕ => f (x + ((⌊(t - x) * (n : ℝ)⌋₊ : ℝ)) / (n : ℝ))) =ᶠ[Filter.atTop]
      (fun n : ℕ => p1.eval (((⌊(t - x) * (n : ℝ)⌋₊ : ℝ)) / (n : ℝ))) := by
    filter_upwards [Filter.eventually_gt_atTop 0] with n hn
    exact key n hn _
  have h4 := tendsto_nhds_unique (h1.congr' h3) h2
  simp only [eval_comp, eval_sub, eval_X, eval_C]
  rw [← h4]
  congr 1
  ring

lemma frechet (f : ℝ → ℝ) (hf : Continuous f)
    (H : ∀ x : ℝ, ∀ h : ℝ, 0 < h → ∃ p : ℝ[X], ∀ k : ℕ, f (x + k * h) = p.eval (k : ℝ)) :
    ∃ P : ℝ[X], ∀ t, f t = P.eval t := by
  obtain ⟨P0, hP0⟩ := frechet_aux f hf H 0
  refine ⟨P0, fun t => ?_⟩
  obtain ⟨K, hK⟩ := exists_nat_ge (-t)
  obtain ⟨P1, hP1⟩ := frechet_aux f hf H (-(K : ℝ))
  have hEq : P1 = P0 := by
    apply Polynomial.eq_of_infinite_eval_eq
    apply Set.Infinite.mono _ (Set.Ici_infinite (0 : ℝ))
    intro y hy
    have hy' : (0 : ℝ) ≤ y := hy
    show eval y P1 = eval y P0
    rw [← hP0 y hy', ← hP1 y (by have : (0 : ℝ) ≤ (K : ℝ) := Nat.cast_nonneg K; linarith)]
  rw [← hEq]
  exact hP1 t (by linarith)

/-! unipotent matrices: powers are polynomial in the exponent -/

lemma unipotent_pow_poly {m : ℕ} (A M : Matrix (Fin m) (Fin m) ℝ) (hA : (A - 1) ^ m = 0)
    (a b : Fin m) : ∃ p : ℝ[X], ∀ k : ℕ, (M * A ^ k) a b = p.eval (k : ℝ) := by
  set N := A - 1 with hN
  have hAN : A = N + 1 := by rw [hN]; abel
  have hpow : ∀ k : ℕ, A ^ k = ∑ l ∈ Finset.range m, ((k.choose l : ℝ)) • N ^ l := by
    intro k
    rw [hAN, (Commute.one_right N).add_pow]
    have e1 : ∑ l ∈ Finset.range (k + 1), N ^ l * 1 ^ (k - l) * ((k.choose l : ℕ) : Matrix (Fin m) (Fin m) ℝ)
        = ∑ l ∈ Finset.range (k + 1 + m), ((k.choose l : ℝ)) • N ^ l := by
      rw [Finset.sum_subset (Finset.range_subset_range.2 (Nat.le_add_right _ _))]
      · apply Finset.sum_congr rfl
        intro l _
        rw [one_pow, mul_one, Nat.cast_smul_eq_nsmul ℝ, nsmul_eq_mul]
        exact (Nat.cast_commute _ _).eq.symm
      · intro l _ hl
        have : k < l := by
          simp only [Finset.mem_range, not_lt] at hl
          omega
        rw [Nat.choose_eq_zero_of_lt this]
        simp
    have e2 : ∑ l ∈ Finset.range m, ((k.choose l : ℝ)) • N ^ l
        = ∑ l ∈ Finset.range (k + 1 + m), ((k.choose l : ℝ)) • N ^ l := by
      apply Finset.sum_subset (Finset.range_subset_range.2 (Nat.le_add_left _ _))
      intro l _ hl
      have : m ≤ l := by
        simp only [Finset.mem_range, not_lt] at hl
        exact hl
      rw [pow_eq_zero_of_le this hA, smul_zero]
    rw [e1, e2]
  refine ⟨∑ l ∈ Finset.range m, C ((M * N ^ l) a b / (l.factorial : ℝ)) * descPochhammer ℝ l,
    fun k => ?_⟩
  rw [hpow k, Matrix.mul_sum, Matrix.sum_apply, eval_finsetSum]
  apply Finset.sum_congr rfl
  intro l _
  rw [Matrix.mul_smul, Matrix.smul_apply, eval_mul, eval_C, Nat.cast_choose_eq_descPochhammer_div,
    smul_eq_mul]
  ring


/-! the representation as a matrix-valued function -/

variable {m : ℕ}

def rep (ρ : SpecialLinearGroup ι ℝ →* GL (Fin m) ℝ) (g : SpecialLinearGroup ι ℝ) :
    Matrix (Fin m) (Fin m) ℝ := ((ρ g : GL (Fin m) ℝ) : Matrix (Fin m) (Fin m) ℝ)

lemma rep_mul (ρ : SpecialLinearGroup ι ℝ →* GL (Fin m) ℝ) (g h : SpecialLinearGroup ι ℝ) :
    rep ρ (g * h) = rep ρ g * rep ρ h := by
  unfold rep
  rw [map_mul, Units.val_mul]

lemma rep_one (ρ : SpecialLinearGroup ι ℝ →* GL (Fin m) ℝ) : rep ρ 1 = 1 := by
  unfold rep
  rw [map_one, Units.val_one]

lemma rep_pow (ρ : SpecialLinearGroup ι ℝ →* GL (Fin m) ℝ) (g : SpecialLinearGroup ι ℝ) (k : ℕ) :
    rep ρ (g ^ k) = rep ρ g ^ k := by
  unfold rep
  rw [map_pow, Units.val_pow_eq_pow_val]

lemma tv_nat_mul (i j : ι) (h : i ≠ j) (k : ℕ) (t : ℝ) :
    tv i j h ((k : ℝ) * t) = tv i j h t ^ k := by
  induction k with
  | zero => rw [Nat.cast_zero, zero_mul, tv_zero, pow_zero]
  | succ k ih => rw [Nat.cast_succ, add_mul, one_mul, tv_add, ih, pow_succ]

lemma charpoly_tv (ρ : SpecialLinearGroup ι ℝ →* GL (Fin m) ℝ)
    (hρ : Continuous (rep ρ)) (i j : ι) (h : i ≠ j) (s : ℝ) (hs : 0 < s) :
    (rep ρ (tv i j h s)).charpoly = (X - C 1) ^ m := by
  have hconj : ∀ s : ℝ, 0 < s →
      (rep ρ (tv i j h s)).charpoly = (rep ρ (tv i j h 1)).charpoly := by
    intro s hs
    obtain ⟨g, hg⟩ := torus_conj i j h s hs
    have h1 : ρ (tv i j h s) = ρ g * ρ (tv i j h 1) * (ρ g)⁻¹ := by
      rw [← map_mul, hg, map_mul, mul_inv_cancel_right]
    unfold rep
    rw [h1, Units.val_mul, Units.val_mul, Matrix.coe_units_inv, Matrix.charpoly_units_conj]
  have h1 : (rep ρ (tv i j h 1)).charpoly = (X - C 1) ^ m := by
    apply Polynomial.funext
    intro x
    have hcont : Continuous (fun s : ℝ =>
        (Matrix.scalar (Fin m) x - rep ρ (tv i j h s)).det) :=
      (continuous_const.sub (hρ.comp (continuous_tv i j h))).matrix_det
    have hF : ∀ s : ℝ, 0 < s → (Matrix.scalar (Fin m) x - rep ρ (tv i j h s)).det
        = eval x (rep ρ (tv i j h 1)).charpoly := by
      intro s hs
      rw [← Matrix.eval_charpoly, hconj s hs]
    have h0 : (Matrix.scalar (Fin m) x - rep ρ (tv i j h 0)).det = eval x ((X - C 1) ^ m) := by
      rw [tv_zero, rep_one, ← Matrix.eval_charpoly, Matrix.charpoly_one]
      simp
    have ht1 : Filter.Tendsto (fun s : ℝ => (Matrix.scalar (Fin m) x - rep ρ (tv i j h s)).det)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (eval x ((X - C 1) ^ m))) := by
      rw [← h0]
      exact (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
    have ht2 : Filter.Tendsto (fun s : ℝ => (Matrix.scalar (Fin m) x - rep ρ (tv i j h s)).det)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (eval x (rep ρ (tv i j h 1)).charpoly)) := by
      apply tendsto_const_nhds.congr'
      filter_upwards [self_mem_nhdsWithin] with s hs
      exact (hF s hs).symm
    exact tendsto_nhds_unique ht2 ht1
  rw [hconj s hs, h1]

lemma unipotent_tv (ρ : SpecialLinearGroup ι ℝ →* GL (Fin m) ℝ)
    (hρ : Continuous (rep ρ)) (i j : ι) (h : i ≠ j) (s : ℝ) (hs : 0 < s) :
    (rep ρ (tv i j h s) - 1) ^ m = 0 := by
  have h1 := Matrix.aeval_self_charpoly (rep ρ (tv i j h s))
  rw [charpoly_tv ρ hρ i j h s hs] at h1
  simpa using h1

theorem partA (ρ : SpecialLinearGroup ι ℝ →* GL (Fin m) ℝ)
    (hρ : Continuous (rep ρ)) (i j : ι) (h : i ≠ j) (a b : Fin m) :
    ∃ p : ℝ[X], ∀ t : ℝ, rep ρ (tv i j h t) a b = p.eval t := by
  apply frechet (fun t => rep ρ (tv i j h t) a b)
  · exact (hρ.comp (continuous_tv i j h)).matrix_elem a b
  · intro x hh hpos
    obtain ⟨p, hp⟩ := unipotent_pow_poly (rep ρ (tv i j h hh)) (rep ρ (tv i j h x))
      (unipotent_tv ρ hρ i j h hh hpos) a b
    refine ⟨p, fun k => ?_⟩
    show rep ρ (tv i j h (x + (k : ℝ) * hh)) a b = eval (k : ℝ) p
    rw [tv_add, rep_mul, tv_nat_mul, rep_pow]
    exact hp k


/-! localized polynomial functions on subsets of SL -/

def pt (g : SpecialLinearGroup ι ℝ) : ι × ι → ℝ := fun q => (g : Matrix ι ι ℝ) q.1 q.2

lemma eval_pt_X (g : SpecialLinearGroup ι ℝ) (x y : ι) :
    MvPolynomial.eval (pt g) (MvPolynomial.X (x, y)) = (g : Matrix ι ι ℝ) x y := by
  rw [MvPolynomial.eval_X]
  rfl

def LocPoly (Q : MvPolynomial (ι × ι) ℝ) (T : Set (SpecialLinearGroup ι ℝ))
    (f : SpecialLinearGroup ι ℝ → ℝ) : Prop :=
  ∃ (N : ℕ) (P : MvPolynomial (ι × ι) ℝ), ∀ g ∈ T, MvPolynomial.eval (pt g) Q ≠ 0 →
    MvPolynomial.eval (pt g) Q ^ N * f g = MvPolynomial.eval (pt g) P

section loc

variable {Q : MvPolynomial (ι × ι) ℝ} {T : Set (SpecialLinearGroup ι ℝ)}

lemma locPoly_const (Q : MvPolynomial (ι × ι) ℝ) (T : Set (SpecialLinearGroup ι ℝ)) (c : ℝ) :
    LocPoly Q T (fun _ => c) :=
  ⟨0, MvPolynomial.C c, fun g _ _ => by rw [pow_zero, one_mul, MvPolynomial.eval_C]⟩

lemma locPoly_entry (Q : MvPolynomial (ι × ι) ℝ) (T : Set (SpecialLinearGroup ι ℝ)) (x y : ι) :
    LocPoly Q T (fun g => (g : Matrix ι ι ℝ) x y) :=
  ⟨0, MvPolynomial.X (x, y), fun g _ _ => by rw [pow_zero, one_mul, eval_pt_X]⟩

lemma locPoly_add {f f' : SpecialLinearGroup ι ℝ → ℝ} (hf : LocPoly Q T f)
    (hf' : LocPoly Q T f') : LocPoly Q T (fun g => f g + f' g) := by
  obtain ⟨N, P, h⟩ := hf
  obtain ⟨N', P', h'⟩ := hf'
  refine ⟨N + N', Q ^ N' * P + Q ^ N * P', fun g hg hq => ?_⟩
  rw [map_add, map_mul, map_mul, map_pow, map_pow, ← h g hg hq, ← h' g hg hq]
  ring

lemma locPoly_mul {f f' : SpecialLinearGroup ι ℝ → ℝ} (hf : LocPoly Q T f)
    (hf' : LocPoly Q T f') : LocPoly Q T (fun g => f g * f' g) := by
  obtain ⟨N, P, h⟩ := hf
  obtain ⟨N', P', h'⟩ := hf'
  refine ⟨N + N', P * P', fun g hg hq => ?_⟩
  rw [map_mul, ← h g hg hq, ← h' g hg hq]
  ring

lemma locPoly_congr {f f' : SpecialLinearGroup ι ℝ → ℝ}
    (h : ∀ g ∈ T, MvPolynomial.eval (pt g) Q ≠ 0 → f g = f' g) (hf' : LocPoly Q T f') :
    LocPoly Q T f := by
  obtain ⟨N, P, hP⟩ := hf'
  exact ⟨N, P, fun g hg hq => by rw [h g hg hq]; exact hP g hg hq⟩

lemma locPoly_neg {f : SpecialLinearGroup ι ℝ → ℝ} (hf : LocPoly Q T f) :
    LocPoly Q T (fun g => -(f g)) := by
  refine locPoly_congr (fun g _ _ => ?_) (locPoly_mul (locPoly_const Q T (-1)) hf)
  ring

lemma locPoly_sum {α : Type} (s : Finset α) (F : α → SpecialLinearGroup ι ℝ → ℝ)
    (h : ∀ c ∈ s, LocPoly Q T (F c)) : LocPoly Q T (fun g => ∑ c ∈ s, F c g) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using locPoly_const Q T 0
  | insert c s hc ih =>
    simp only [Finset.sum_insert hc]
    exact locPoly_add (h c (Finset.mem_insert_self c s))
      (ih (fun c' hc' => h c' (Finset.mem_insert_of_mem hc')))

lemma locPoly_inv (Q : MvPolynomial (ι × ι) ℝ) (T : Set (SpecialLinearGroup ι ℝ)) :
    LocPoly Q T (fun g => (MvPolynomial.eval (pt g) Q)⁻¹) :=
  ⟨1, 1, fun g _ hq => by rw [pow_one, mul_inv_cancel₀ hq, map_one]⟩

lemma locPoly_polyEval {f : SpecialLinearGroup ι ℝ → ℝ} (hf : LocPoly Q T f) (p : ℝ[X]) :
    LocPoly Q T (fun g => Polynomial.eval (f g) p) := by
  induction p using Polynomial.induction_on with
  | C a => simpa using locPoly_const Q T a
  | add p q hp hq => simpa using locPoly_add hp hq
  | monomial n a ih =>
    refine locPoly_congr (fun g _ _ => ?_) (locPoly_mul ih hf)
    simp only [eval_mul, eval_C, eval_pow, eval_X]
    ring

lemma locPoly_mvEval (φ : SpecialLinearGroup ι ℝ → SpecialLinearGroup ι ℝ)
    (hφ : ∀ x y, LocPoly Q T (fun g => (φ g : Matrix ι ι ℝ) x y)) (P : MvPolynomial (ι × ι) ℝ) :
    LocPoly Q T (fun g => MvPolynomial.eval (pt (φ g)) P) := by
  induction P using MvPolynomial.induction_on with
  | C a => simpa using locPoly_const Q T a
  | add p q hp hq => simpa using locPoly_add hp hq
  | mul_X p n ih =>
    refine locPoly_congr (fun g _ _ => ?_) (locPoly_mul ih (hφ n.1 n.2))
    rw [map_mul, MvPolynomial.eval_X]
    rfl

lemma locPoly_total {f : SpecialLinearGroup ι ℝ → ℝ} (hf : LocPoly Q T f) :
    ∃ (N : ℕ) (P : MvPolynomial (ι × ι) ℝ), ∀ g ∈ T,
      MvPolynomial.eval (pt g) Q ^ N * f g = MvPolynomial.eval (pt g) P := by
  obtain ⟨N, P, h⟩ := hf
  refine ⟨N + 1, Q * P, fun g hg => ?_⟩
  by_cases hq : MvPolynomial.eval (pt g) Q = 0
  · rw [map_mul, hq, zero_pow (Nat.succ_ne_zero N), zero_mul, zero_mul]
  · rw [map_mul, ← h g hg hq]
    ring

/-- matrix valued version -/
def MLoc (Q : MvPolynomial (ι × ι) ℝ) (T : Set (SpecialLinearGroup ι ℝ))
    (F : SpecialLinearGroup ι ℝ → Matrix (Fin m) (Fin m) ℝ) : Prop :=
  ∀ a b, LocPoly Q T (fun g => F g a b)

lemma mloc_mul {F F' : SpecialLinearGroup ι ℝ → Matrix (Fin m) (Fin m) ℝ}
    (hF : MLoc Q T F) (hF' : MLoc Q T F') : MLoc Q T (fun g => F g * F' g) := by
  intro a b
  simp only [Matrix.mul_apply]
  exact locPoly_sum _ _ (fun c _ => locPoly_mul (hF a c) (hF' c b))

end loc

/-- the hypothesis produced by part A -/
def EP (ρ : SpecialLinearGroup ι ℝ →* GL (Fin m) ℝ) : Prop :=
  ∀ (i j : ι) (h : i ≠ j) (a b : Fin m), ∃ p : ℝ[X], ∀ t : ℝ,
    rep ρ (tv i j h t) a b = Polynomial.eval t p

def MPoly (ρ : SpecialLinearGroup ι ℝ →* GL (Fin m) ℝ) (T : Set (SpecialLinearGroup ι ℝ)) : Prop :=
  ∀ a b, ∃ P : MvPolynomial (ι × ι) ℝ, ∀ g ∈ T, rep ρ g a b = MvPolynomial.eval (pt g) P

lemma MPoly_mono {ρ : SpecialLinearGroup ι ℝ →* GL (Fin m) ℝ}
    {T T' : Set (SpecialLinearGroup ι ℝ)} (hTT : T ⊆ T') (h : MPoly ρ T') : MPoly ρ T := by
  intro a b
  obtain ⟨P, hP⟩ := h a b
  exact ⟨P, fun g hg => hP g (hTT hg)⟩

lemma mloc_one_mpoly {ρ : SpecialLinearGroup ι ℝ →* GL (Fin m) ℝ}
    {T : Set (SpecialLinearGroup ι ℝ)} (h : MLoc 1 T (rep ρ)) : MPoly ρ T := by
  intro a b
  obtain ⟨N, P, hP⟩ := h a b
  refine ⟨P, fun g hg => ?_⟩
  have := hP g hg (by rw [map_one]; exact one_ne_zero)
  rw [map_one, one_pow, one_mul] at this
  exact this

lemma mloc_tv {ρ : SpecialLinearGroup ι ℝ →* GL (Fin m) ℝ} (hEP : EP ρ)
    {Q : MvPolynomial (ι × ι) ℝ} {T : Set (SpecialLinearGroup ι ℝ)} (i j : ι) (h : i ≠ j)
    {r : SpecialLinearGroup ι ℝ → ℝ} (hr : LocPoly Q T r) :
    MLoc Q T (fun g => rep ρ (tv i j h (r g))) := by
  intro a b
  obtain ⟨p, hp⟩ := hEP i j h a b
  simp only [hp]
  exact locPoly_polyEval hr p

lemma tv_mul_apply (i j : ι) (h : i ≠ j) (c : ℝ) (g : SpecialLinearGroup ι ℝ) (x y : ι) :
    ((tv i j h c * g : SpecialLinearGroup ι ℝ) : Matrix ι ι ℝ) x y
      = (g : Matrix ι ι ℝ) x y + if x = i then c * (g : Matrix ι ι ℝ) j y else 0 := by
  rw [Matrix.SpecialLinearGroup.coe_mul, tv_val]
  by_cases hx : x = i
  · subst hx
    rw [transvection_mul_apply_same, if_pos rfl]
  · rw [transvection_mul_apply_of_ne _ _ _ _ hx, if_neg hx, add_zero]

lemma mul_tv_apply (i j : ι) (h : i ≠ j) (c : ℝ) (g : SpecialLinearGroup ι ℝ) (x y : ι) :
    ((g * tv i j h c : SpecialLinearGroup ι ℝ) : Matrix ι ι ℝ) x y
      = (g : Matrix ι ι ℝ) x y + if y = j then c * (g : Matrix ι ι ℝ) x i else 0 := by
  rw [Matrix.SpecialLinearGroup.coe_mul, tv_val]
  by_cases hy : y = j
  · subst hy
    rw [mul_transvection_apply_same, if_pos rfl]
  · rw [mul_transvection_apply_of_ne _ _ _ _ hy, if_neg hy, add_zero]

lemma transfer_row {ρ : SpecialLinearGroup ι ℝ →* GL (Fin m) ℝ} (hEP : EP ρ)
    (Q : MvPolynomial (ι × ι) ℝ) (T T' : Set (SpecialLinearGroup ι ℝ)) (i j : ι) (h : i ≠ j)
    (r : SpecialLinearGroup ι ℝ → ℝ) (hr : LocPoly Q T r)
    (hmem : ∀ g ∈ T, MvPolynomial.eval (pt g) Q ≠ 0 → tv i j h (r g) * g ∈ T')
    (hT' : MPoly ρ T') : MLoc Q T (rep ρ) := by
  have h1 : MLoc Q T (fun g => rep ρ (tv i j h (-(r g)))) := mloc_tv hEP i j h (locPoly_neg hr)
  have h2 : MLoc Q T (fun g => rep ρ (tv i j h (r g) * g)) := by
    intro a b
    obtain ⟨P, hP⟩ := hT' a b
    refine locPoly_congr (fun g hg hq => hP _ (hmem g hg hq)) ?_
    apply locPoly_mvEval (fun g => tv i j h (r g) * g)
    intro x y
    simp only [tv_mul_apply]
    by_cases hx : x = i
    · simp only [if_pos hx]
      exact locPoly_add (locPoly_entry Q T x y) (locPoly_mul hr (locPoly_entry Q T j y))
    · simp only [if_neg hx, add_zero]
      exact locPoly_entry Q T x y
  intro a b
  refine locPoly_congr (fun g _ _ => ?_) (mloc_mul h1 h2 a b)
  show rep ρ g a b = (rep ρ (tv i j h (-(r g))) * rep ρ (tv i j h (r g) * g)) a b
  rw [← rep_mul, ← mul_assoc, ← tv_add, neg_add_cancel, tv_zero, one_mul]

lemma transfer_col {ρ : SpecialLinearGroup ι ℝ →* GL (Fin m) ℝ} (hEP : EP ρ)
    (Q : MvPolynomial (ι × ι) ℝ) (T T' : Set (SpecialLinearGroup ι ℝ)) (i j : ι) (h : i ≠ j)
    (r : SpecialLinearGroup ι ℝ → ℝ) (hr : LocPoly Q T r)
    (hmem : ∀ g ∈ T, MvPolynomial.eval (pt g) Q ≠ 0 → g * tv i j h (r g) ∈ T')
    (hT' : MPoly ρ T') : MLoc Q T (rep ρ) := by
  have h1 : MLoc Q T (fun g => rep ρ (tv i j h (-(r g)))) := mloc_tv hEP i j h (locPoly_neg hr)
  have h2 : MLoc Q T (fun g => rep ρ (g * tv i j h (r g))) := by
    intro a b
    obtain ⟨P, hP⟩ := hT' a b
    refine locPoly_congr (fun g hg hq => hP _ (hmem g hg hq)) ?_
    apply locPoly_mvEval (fun g => g * tv i j h (r g))
    intro x y
    simp only [mul_tv_apply]
    by_cases hy : y = j
    · simp only [if_pos hy]
      exact locPoly_add (locPoly_entry Q T x y) (locPoly_mul hr (locPoly_entry Q T x i))
    · simp only [if_neg hy, add_zero]
      exact locPoly_entry Q T x y
  intro a b
  refine locPoly_congr (fun g _ _ => ?_) (mloc_mul h2 h1 a b)
  show rep ρ g a b = (rep ρ (g * tv i j h (r g)) * rep ρ (tv i j h (-(r g)))) a b
  rw [← rep_mul, mul_assoc, ← tv_add, add_neg_cancel, tv_zero, mul_one]


/-! the filtration by block size and the clearing steps -/

/-- matrices equal to the identity outside the `K × K` block -/
def SK (K : Finset ι) : Set (SpecialLinearGroup ι ℝ) :=
  {g | ∀ x y, (x ∉ K ∨ y ∉ K) → (g : Matrix ι ι ℝ) x y = (1 : Matrix ι ι ℝ) x y}

/-- matrices of the `insert p K` block with pivot `1` at `(p,p)` and column `p` cleared outside
`Wr`, row `p` cleared outside `Wc` -/
def DK (K : Finset ι) (p : ι) (Wr Wc : Finset ι) : Set (SpecialLinearGroup ι ℝ) :=
  {g | g ∈ SK (insert p K) ∧ (g : Matrix ι ι ℝ) p p = 1 ∧
    (∀ x, x ∉ Wr → x ≠ p → (g : Matrix ι ι ℝ) x p = 0) ∧
    (∀ y, y ∉ Wc → y ≠ p → (g : Matrix ι ι ℝ) p y = 0)}

lemma row_step {ρ : SpecialLinearGroup ι ℝ →* GL (Fin m) ℝ} (hEP : EP ρ)
    (K : Finset ι) (p : ι) (Wr Wc : Finset ι) (i : ι)
    (hT : MPoly ρ (DK K p Wr Wc)) : MPoly ρ (DK K p (insert i Wr) Wc) := by
  by_cases hip : i = p
  · apply MPoly_mono _ hT
    rintro g ⟨h1, h2, h3, h4⟩
    exact ⟨h1, h2, fun x hx hxp => h3 x
      (fun hm => (Finset.mem_insert.1 hm).elim (fun e => hxp (e.trans hip)) hx) hxp, h4⟩
  · apply mloc_one_mpoly
    apply transfer_row hEP 1 _ (DK K p Wr Wc) i p hip (fun g => -((g : Matrix ι ι ℝ) i p))
      (locPoly_neg (locPoly_entry _ _ i p)) _ hT
    rintro g ⟨h1, h2, h3, h4⟩ -
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro x y hxy
      rw [tv_mul_apply]
      by_cases hx : x = i
      · subst hx
        rw [if_pos rfl]
        have hz : (g : Matrix ι ι ℝ) x p * (g : Matrix ι ι ℝ) p y = 0 := by
          rcases hxy with hx' | hy'
          · rw [h1 x p (Or.inl hx'), Matrix.one_apply_ne hip, zero_mul]
          · have hyp : p ≠ y := by
              rintro rfl
              exact hy' (Finset.mem_insert_self _ _)
            rw [h1 p y (Or.inr hy'), Matrix.one_apply_ne hyp, mul_zero]
        rw [neg_mul, hz, neg_zero, add_zero]
        exact h1 x y hxy
      · rw [if_neg hx, add_zero]
        exact h1 x y hxy
    · rw [tv_mul_apply, if_neg (Ne.symm hip), add_zero]
      exact h2
    · intro x hx hxp
      rw [tv_mul_apply]
      by_cases hxi : x = i
      · subst hxi
        rw [if_pos rfl, h2]
        ring
      · rw [if_neg hxi, add_zero]
        exact h3 x (fun hm => (Finset.mem_insert.1 hm).elim hxi hx) hxp
    · intro y hy hyp
      rw [tv_mul_apply, if_neg (Ne.symm hip), add_zero]
      exact h4 y hy hyp

lemma col_step {ρ : SpecialLinearGroup ι ℝ →* GL (Fin m) ℝ} (hEP : EP ρ)
    (K : Finset ι) (p : ι) (Wr Wc : Finset ι) (i : ι)
    (hT : MPoly ρ (DK K p Wr Wc)) : MPoly ρ (DK K p Wr (insert i Wc)) := by
  by_cases hip : i = p
  · apply MPoly_mono _ hT
    rintro g ⟨h1, h2, h3, h4⟩
    exact ⟨h1, h2, h3, fun y hy hyp => h4 y
      (fun hm => (Finset.mem_insert.1 hm).elim (fun e => hyp (e.trans hip)) hy) hyp⟩
  · apply mloc_one_mpoly
    apply transfer_col hEP 1 _ (DK K p Wr Wc) p i (Ne.symm hip)
      (fun g => -((g : Matrix ι ι ℝ) p i)) (locPoly_neg (locPoly_entry _ _ p i)) _ hT
    rintro g ⟨h1, h2, h3, h4⟩ -
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro x y hxy
      rw [mul_tv_apply]
      by_cases hy : y = i
      · subst hy
        rw [if_pos rfl]
        have hz : (g : Matrix ι ι ℝ) p y * (g : Matrix ι ι ℝ) x p = 0 := by
          rcases hxy with hx' | hy'
          · have hxp : x ≠ p := by
              rintro rfl
              exact hx' (Finset.mem_insert_self _ _)
            rw [h1 x p (Or.inl hx'), Matrix.one_apply_ne hxp, mul_zero]
          · rw [h1 p y (Or.inr hy'), Matrix.one_apply_ne (Ne.symm hip), zero_mul]
        rw [neg_mul, hz, neg_zero, add_zero]
        exact h1 x y hxy
      · rw [if_neg hy, add_zero]
        exact h1 x y hxy
    · rw [mul_tv_apply, if_neg (Ne.symm hip), add_zero]
      exact h2
    · intro x hx hxp
      rw [mul_tv_apply, if_neg (Ne.symm hip), add_zero]
      exact h3 x hx hxp
    · intro y hy hyp
      rw [mul_tv_apply]
      by_cases hyi : y = i
      · subst hyi
        rw [if_pos rfl, h2]
        ring
      · rw [if_neg hyi, add_zero]
        exact h4 y (fun hm => (Finset.mem_insert.1 hm).elim hyi hy) hyp

/-- a chart: where the `(s,p)` entry is invertible, one row operation makes the `(r,p)` entry 1 -/
lemma chart {ρ : SpecialLinearGroup ι ℝ →* GL (Fin m) ℝ} (hEP : EP ρ)
    (K : Finset ι) (p r s : ι) (hrs : r ≠ s) (hr : r ∈ insert p K) (hs : s ∈ insert p K)
    (hT : MPoly ρ {g | g ∈ SK (insert p K) ∧ (g : Matrix ι ι ℝ) r p = 1}) :
    MLoc (MvPolynomial.X (s, p)) (SK (insert p K)) (rep ρ) := by
  apply transfer_row hEP _ _ {g | g ∈ SK (insert p K) ∧ (g : Matrix ι ι ℝ) r p = 1} r s hrs
    (fun g => (1 + -((g : Matrix ι ι ℝ) r p)) * (MvPolynomial.eval (pt g) (MvPolynomial.X (s, p)))⁻¹)
    (locPoly_mul (locPoly_add (locPoly_const _ _ 1) (locPoly_neg (locPoly_entry _ _ r p)))
      (locPoly_inv _ _)) _ hT
  intro g hg hq
  rw [eval_pt_X] at hq
  refine ⟨?_, ?_⟩
  · intro x y hxy
    rw [tv_mul_apply]
    by_cases hx : x = r
    · subst hx
      have hy : y ∉ insert p K := hxy.resolve_left (not_not.2 hr)
      have hsy : s ≠ y := by
        rintro rfl
        exact hy hs
      rw [if_pos rfl, hg s y (Or.inr hy), Matrix.one_apply_ne hsy, mul_zero, add_zero]
      exact hg x y hxy
    · rw [if_neg hx, add_zero]
      exact hg x y hxy
  · rw [tv_mul_apply, if_pos rfl, eval_pt_X]
    field_simp
    ring

lemma SK_singleton (p : ι) (g : SpecialLinearGroup ι ℝ) (hg : g ∈ SK ({p} : Finset ι)) :
    g = 1 := by
  have hne : ∀ x y : ι, x ≠ y → x ∉ ({p} : Finset ι) ∨ y ∉ ({p} : Finset ι) := by
    intro x y hxy
    by_contra hcon
    have hcon' := not_or.1 hcon
    have e1 : x = p := Finset.mem_singleton.1 (not_not.1 hcon'.1)
    have e2 : y = p := Finset.mem_singleton.1 (not_not.1 hcon'.2)
    exact hxy (e1.trans e2.symm)
  have hpp : (g : Matrix ι ι ℝ) p p = 1 := by
    have hdiag : (g : Matrix ι ι ℝ) = Matrix.diagonal (fun x => (g : Matrix ι ι ℝ) x x) := by
      ext x y
      by_cases hxy : x = y
      · subst hxy
        rw [Matrix.diagonal_apply_eq]
      · rw [Matrix.diagonal_apply_ne _ hxy, hg x y (hne x y hxy), Matrix.one_apply_ne hxy]
    have hdet : (g : Matrix ι ι ℝ).det = 1 := g.2
    rw [hdiag, Matrix.det_diagonal, Finset.prod_eq_single p] at hdet
    · exact hdet
    · intro x _ hx
      rw [hg x x (Or.inl (by rwa [Finset.mem_singleton])), Matrix.one_apply_eq]
    · intro h
      exact absurd (Finset.mem_univ p) h
  apply sl_ext
  ext x y
  rw [Matrix.SpecialLinearGroup.coe_one]
  by_cases hc : x ∉ ({p} : Finset ι) ∨ y ∉ ({p} : Finset ι)
  · exact hg x y hc
  · have hc' := not_or.1 hc
    have e1 : x = p := Finset.mem_singleton.1 (not_not.1 hc'.1)
    have e2 : y = p := Finset.mem_singleton.1 (not_not.1 hc'.2)
    rw [e1, e2, hpp, Matrix.one_apply_eq]

lemma denomIdeal (T : Set (SpecialLinearGroup ι ℝ)) (f : SpecialLinearGroup ι ℝ → ℝ) :
    ∃ I : Ideal (MvPolynomial (ι × ι) ℝ), ∀ q, q ∈ I ↔
      ∃ P : MvPolynomial (ι × ι) ℝ, ∀ g ∈ T,
        MvPolynomial.eval (pt g) q * f g = MvPolynomial.eval (pt g) P := by
  refine ⟨{ carrier := {q | ∃ P : MvPolynomial (ι × ι) ℝ, ∀ g ∈ T,
              MvPolynomial.eval (pt g) q * f g = MvPolynomial.eval (pt g) P}
            add_mem' := ?_
            zero_mem' := ?_
            smul_mem' := ?_ }, fun q => Iff.rfl⟩
  · rintro q q' ⟨P, hP⟩ ⟨P', hP'⟩
    exact ⟨P + P', fun g hg => by rw [map_add, map_add, add_mul, hP g hg, hP' g hg]⟩
  · exact ⟨0, fun g _ => by rw [map_zero, zero_mul]⟩
  · rintro c q ⟨P, hP⟩
    exact ⟨c * P, fun g hg => by rw [smul_eq_mul, map_mul, map_mul, mul_assoc, hP g hg]⟩

lemma eval_pt_det (g : SpecialLinearGroup ι ℝ) :
    MvPolynomial.eval (pt g) (Matrix.mvPolynomialX ι ι ℝ).det = 1 := by
  rw [Matrix.eval_det_mvPolynomialX]
  exact g.2

lemma step {ρ : SpecialLinearGroup ι ℝ →* GL (Fin m) ℝ} (hEP : EP ρ)
    (K : Finset ι) (p : ι) (hp : p ∉ K) (hK : MPoly ρ (SK K)) : MPoly ρ (SK (insert p K)) := by
  rcases K.eq_empty_or_nonempty with rfl | ⟨p', hp'⟩
  · intro a b
    refine ⟨MvPolynomial.C ((1 : Matrix (Fin m) (Fin m) ℝ) a b), fun g hg => ?_⟩
    have hg1 : g = 1 := SK_singleton p g hg
    rw [hg1, rep_one, MvPolynomial.eval_C]
  · have hpp' : p' ≠ p := by
      rintro rfl
      exact hp hp'
    have hD0 : MPoly ρ (DK K p ∅ ∅) := by
      apply MPoly_mono _ hK
      rintro g ⟨h1, h2, h3, h4⟩ x y hxy
      by_cases hx : x = p
      · subst hx
        by_cases hy : y = x
        · subst hy
          rw [h2, Matrix.one_apply_eq]
        · rw [h4 y (Finset.notMem_empty y) hy, Matrix.one_apply_ne (Ne.symm hy)]
      · by_cases hy : y = p
        · subst hy
          rw [h3 x (Finset.notMem_empty x) hx, Matrix.one_apply_ne hx]
        · apply h1 x y
          rcases hxy with hx' | hy'
          · exact Or.inl (fun hm => (Finset.mem_insert.1 hm).elim hx hx')
          · exact Or.inr (fun hm => (Finset.mem_insert.1 hm).elim hy hy')
    have hDr : ∀ Wr : Finset ι, MPoly ρ (DK K p Wr ∅) := by
      intro Wr
      induction Wr using Finset.induction_on with
      | empty => exact hD0
      | insert i W _ ih => exact row_step hEP K p W ∅ i ih
    have hDc : ∀ Wc : Finset ι, MPoly ρ (DK K p Finset.univ Wc) := by
      intro Wc
      induction Wc using Finset.induction_on with
      | empty => exact hDr Finset.univ
      | insert i W _ ih => exact col_step hEP K p Finset.univ W i ih
    have hD : MPoly ρ {g | g ∈ SK (insert p K) ∧ (g : Matrix ι ι ℝ) p p = 1} := by
      apply MPoly_mono _ (hDc Finset.univ)
      rintro g ⟨h1, h2⟩
      exact ⟨h1, h2, fun x hx => absurd (Finset.mem_univ x) hx,
        fun y hy => absurd (Finset.mem_univ y) hy⟩
    have hchartK : ∀ i ∈ K, MLoc (MvPolynomial.X (i, p)) (SK (insert p K)) (rep ρ) := by
      intro i hi
      have hpi : p ≠ i := by
        rintro rfl
        exact hp hi
      exact chart hEP K p p i hpi (Finset.mem_insert_self _ _) (Finset.mem_insert_of_mem hi) hD
    have hD' : MPoly ρ {g | g ∈ SK (insert p K) ∧ (g : Matrix ι ι ℝ) p' p = 1} := by
      intro a b
      obtain ⟨N, P, h⟩ := hchartK p' hp' a b
      refine ⟨P, fun g hg => ?_⟩
      have h1 := h g hg.1 (by rw [eval_pt_X, hg.2]; exact one_ne_zero)
      rw [eval_pt_X, hg.2, one_pow, one_mul] at h1
      exact h1
    have hchartp : MLoc (MvPolynomial.X (p, p)) (SK (insert p K)) (rep ρ) :=
      chart hEP K p p' p hpp' (Finset.mem_insert_of_mem hp') (Finset.mem_insert_self _ _) hD'
    intro a b
    obtain ⟨I, hI⟩ := denomIdeal (SK (insert p K)) (fun g => rep ρ g a b)
    have hX : ∀ x : ι, MvPolynomial.X (x, p) ∈ I.radical := by
      intro x
      by_cases hx : x ∈ insert p K
      · have hloc : LocPoly (MvPolynomial.X (x, p)) (SK (insert p K)) (fun g => rep ρ g a b) := by
          rcases Finset.mem_insert.1 hx with rfl | hxK
          · exact hchartp a b
          · exact hchartK x hxK a b
        obtain ⟨N, P, h⟩ := locPoly_total hloc
        refine Ideal.mem_radical_iff.2 ⟨N, (hI _).2 ⟨P, fun g hg => ?_⟩⟩
        rw [map_pow]
        exact h g hg
      · apply Ideal.le_radical
        refine (hI _).2 ⟨0, fun g hg => ?_⟩
        have hxp : x ≠ p := by
          rintro rfl
          exact hx (Finset.mem_insert_self _ _)
        rw [eval_pt_X, hg x p (Or.inl hx), Matrix.one_apply_ne hxp, zero_mul, map_zero]
    have hdet : (Matrix.mvPolynomialX ι ι ℝ).det ∈ I.radical := by
      rw [Matrix.det_apply']
      apply Ideal.sum_mem
      intro σ _
      apply Ideal.mul_mem_left
      have hdvd : (Matrix.mvPolynomialX ι ι ℝ) (σ p) p ∣
          ∏ i, (Matrix.mvPolynomialX ι ι ℝ) (σ i) i :=
        Finset.dvd_prod_of_mem _ (Finset.mem_univ p)
      rw [Matrix.mvPolynomialX_apply] at hdvd
      exact Ideal.mem_of_dvd _ hdvd (hX (σ p))
    obtain ⟨n, hn⟩ := Ideal.mem_radical_iff.1 hdet
    obtain ⟨P, hP⟩ := (hI _).1 hn
    refine ⟨P, fun g hg => ?_⟩
    have h1 := hP g hg
    rw [map_pow, eval_pt_det, one_pow, one_mul] at h1
    exact h1

theorem partB {ρ : SpecialLinearGroup ι ℝ →* GL (Fin m) ℝ} (hEP : EP ρ) (a b : Fin m) :
    ∃ P : MvPolynomial (ι × ι) ℝ, ∀ g : SpecialLinearGroup ι ℝ,
      rep ρ g a b = MvPolynomial.eval (pt g) P := by
  have hall : ∀ K : Finset ι, MPoly ρ (SK K) := by
    intro K
    induction K using Finset.induction_on with
    | empty =>
      intro a b
      refine ⟨MvPolynomial.C ((1 : Matrix (Fin m) (Fin m) ℝ) a b), fun g hg => ?_⟩
      have hg1 : g = 1 := by
        apply sl_ext
        ext x y
        rw [Matrix.SpecialLinearGroup.coe_one]
        exact hg x y (Or.inl (Finset.notMem_empty x))
      rw [hg1, rep_one, MvPolynomial.eval_C]
    | insert p K hp ih => exact step hEP K p hp ih
  obtain ⟨P, hP⟩ := hall Finset.univ a b
  exact ⟨P, fun g => hP g (fun x y hxy => by
    rcases hxy with h | h
    · exact absurd (Finset.mem_univ x) h
    · exact absurd (Finset.mem_univ y) h)⟩


end Mo350917

theorem OMA.solution : type_of% @OMA.S_mo_350917.main := by
  intro n m ρ hρ i j
  have hEP : Mo350917.EP ρ := fun i' j' h a b => Mo350917.partA ρ hρ i' j' h a b
  exact Mo350917.partB hEP i j
