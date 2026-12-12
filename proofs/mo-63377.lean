import OMAStatements.S_mo_63377

/-!
# Nonperiodic cell-mass approximation of the negative norm

Source: https://mathoverflow.net/questions/63377
Credit: @asieke. See the statement for the Neumann convention and
the cosine-transform reference. The proof uses a quadratic residual
to bound the Fourier tail and estimates finitely many noisy moments
by telescoping real cosine products.
-/

open Filter Topology MeasureTheory
open scoped Real ENNReal
open OMA.S_mo_63377
noncomputable section
namespace CellEnergy

variable {d m N : ℕ} {f : Point d → ℝ} {k : Mode d} {x y : Point d}
  {B C h ε : ℝ} {cell : Point d → Fin N} {p : Fin N → Point d} {b : Fin N → ℝ}

lemma cube_pi (d : ℕ) :
    cube d = Measure.pi (fun _ : Fin d => volume.restrict (Set.Icc (0:ℝ) 1)) := by
  rw [← Measure.restrict_pi_pi]
  have he : Set.univ.pi (fun _ : Fin d => Set.Icc (0:ℝ) 1) =
      Set.Icc (0:Point d) 1 := by
    ext x
    simp [Set.mem_Icc, Pi.le_def]
  rw [he]
  rfl

lemma cube_prob (d : ℕ) : IsProbabilityMeasure (cube d) := by
  constructor
  rw [cube_pi, Measure.pi_univ]
  simp [Real.volume_Icc]

lemma l1 (hf : MemLp f 2 (cube d)) : Integrable f (cube d) := by
  have := cube_prob d
  exact hf.integrable (by norm_num)

lemma phi_cont (k : Mode d) : Continuous (phi k) := by
  unfold phi atom
  fun_prop

lemma factor_bound (j : ℕ) : |if j = 0 then 1 else Real.sqrt 2| ≤ 2 := by
  split
  · norm_num
  · rw [abs_of_nonneg (Real.sqrt_nonneg _), Real.sqrt_le_iff]
    norm_num

lemma atom_bound (j : ℕ) (t : ℝ) : |atom j t| ≤ 2 := by
  rw [atom, abs_mul]
  exact (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)).trans (factor_bound j)

lemma partial_bound (s : Finset (Fin d)) (k : Mode d) (x : Point d) :
    |∏ i ∈ s, atom (k i) (x i)| ≤ 2^s.card := by
  rw [Finset.abs_prod]
  simpa using Finset.prod_le_prod (s := s) (fun i _ => abs_nonneg (atom (k i) (x i)))
    (fun i _ => atom_bound (k i) (x i))

lemma phi_bound (k : Mode d) (x : Point d) : |phi k x| ≤ 2^d := by
  simpa [phi] using partial_bound Finset.univ k x

lemma phi_mem (k : Mode d) : MemLp (phi k) 2 (cube d) := by
  have := cube_prob d
  exact (memLp_const ((2:ℝ)^d)).mono' (phi_cont k).aestronglyMeasurable
    (Eventually.of_forall fun x => phi_bound k x)

lemma cosine_integral (j : ℤ) :
    (∫ x in (0:ℝ)..1, Real.cos (x * ((j:ℝ) * π))) = if j = 0 then 1 else 0 := by
  by_cases hj : j = 0
  · simp [hj]
  have hn := mul_ne_zero (Int.cast_ne_zero.mpr hj : (j:ℝ) ≠ 0) Real.pi_ne_zero
  rw [intervalIntegral.integral_comp_mul_right Real.cos hn, integral_cos, if_neg hj,
    one_mul, zero_mul, Real.sin_int_mul_pi, Real.sin_zero, sub_zero, smul_zero]

lemma cos_pair (j k : ℕ) :
    (∫ x in (0:ℝ)..1, Real.cos (x*((j:ℝ)*π)) * Real.cos (x*((k:ℝ)*π))) =
      (1/2) * ((if (j:ℤ)+k = 0 then 1 else 0) + (if (j:ℤ)-k = 0 then 1 else 0)) := by
  have he (x : ℝ) : Real.cos (x*((j:ℝ)*π)) * Real.cos (x*((k:ℝ)*π)) =
      (1/2) * (Real.cos (x*((((j:ℤ)+k:ℤ):ℝ)*π)) +
        Real.cos (x*((((j:ℤ)-k:ℤ):ℝ)*π))) := by
    push_cast
    rw [add_mul, sub_mul, mul_add x, mul_sub x, Real.cos_add, Real.cos_sub]
    ring
  simp_rw [he]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add,
    cosine_integral, cosine_integral]
  all_goals exact (show Continuous _ by fun_prop).intervalIntegrable _ _

lemma atom_ortho (j k : ℕ) :
    (∫ x in Set.Icc (0:ℝ) 1, atom j x * atom k x) = if j = k then 1 else 0 := by
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
  have he (x : ℝ) : atom j x * atom k x =
      ((if j = 0 then 1 else Real.sqrt 2) * (if k = 0 then 1 else Real.sqrt 2)) *
        (Real.cos (x*((j:ℝ)*π)) * Real.cos (x*((k:ℝ)*π))) := by unfold atom; ring
  simp_rw [he]
  rw [intervalIntegral.integral_const_mul, cos_pair]
  by_cases h : j = k
  · subst k
    by_cases hj : j = 0
    · simp [hj]; norm_num
    · rw [if_neg hj, if_neg (by omega : (j:ℤ)+j ≠ 0), Real.mul_self_sqrt (by norm_num)]
      norm_num
  rw [if_neg h, if_neg (by omega : (j:ℤ)+k ≠ 0), if_neg (by omega : (j:ℤ)-k ≠ 0)]
  ring

lemma orthogonal (j k : Mode d) :
    (∫ x, phi j x * phi k x ∂cube d) = if j = k then 1 else 0 := by
  rw [cube_pi]
  simp only [phi, ← Finset.prod_mul_distrib]
  rw [integral_fintype_prod_eq_prod (fun i t => atom (j i) t * atom (k i) t)]
  simp_rw [atom_ortho]
  split_ifs with h
  · simp [h]
  obtain ⟨i, hi⟩ := Function.ne_iff.mp h
  exact Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)

lemma component (k : Mode d) (i : Fin d) : (k i : ℝ)*π ≤ freq k := by
  rw [freq, mul_comm]
  apply mul_le_mul_of_nonneg_left _ Real.pi_pos.le
  exact Real.le_sqrt_of_sq_le (Finset.single_le_sum (f := fun j => (k j : ℝ)^2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ i))

lemma freq_zero (d : ℕ) : freq (0 : Mode d) = 0 := by simp [freq]

lemma freq_lower (hk : k ≠ 0) : π ≤ freq k := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hk
  change k i ≠ 0 at hi
  have h : (1:ℝ) ≤ k i := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hi
  exact (le_mul_of_one_le_left Real.pi_pos.le h).trans (component k i)

lemma high_freq (hk : k ∉ radiusBox d m) : π * (m:ℝ)^2 ≤ freq k := by
  simp only [radiusBox, Fintype.mem_piFinset, Finset.mem_range] at hk
  push Not at hk
  obtain ⟨i, hi⟩ := hk
  rw [mul_comm]
  exact (mul_le_mul_of_nonneg_right (by exact_mod_cast hi : (m:ℝ)^2 ≤ k i)
    Real.pi_pos.le).trans (component k i)

lemma count_modes (d m : ℕ) : (radiusBox d m).card = (m^2)^d := by
  simp [radiusBox, Fintype.card_piFinset]

lemma phi_zero (d : ℕ) (x : Point d) : phi 0 x = 1 := by simp [phi, atom]

def combo (s : Finset (Mode d)) (a : Mode d → ℝ) (x : Point d) :=
  ∑ k ∈ s, a k * phi k x

lemma combo_mem (s : Finset (Mode d)) (a : Mode d → ℝ) : MemLp (combo s a) 2 (cube d) :=
  memLp_finsetSum _ (fun k _ => (phi_mem k).const_mul (a k))

lemma combo_coeff (hf : MemLp f 2 (cube d)) (s : Finset (Mode d)) (a : Mode d → ℝ) :
    (∫ x, f x * combo s a x ∂cube d) = ∑ k ∈ s, a k * coeff f k := by
  have hi (k : Mode d) (_ : k ∈ s) :
      Integrable (fun x => f x * (a k * phi k x)) (cube d) :=
    hf.integrable_mul ((phi_mem k).const_mul _)
  simp only [combo, Finset.mul_sum]
  rw [integral_finsetSum _ hi]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp_rw [mul_left_comm (f _) (a k)]
  rw [integral_const_mul]
  rfl

lemma coeff_combo {s : Finset (Mode d)} (hk : k ∈ s) (a : Mode d → ℝ) :
    coeff (combo s a) k = a k := by
  rw [coeff]
  simp_rw [mul_comm (combo s a _)]
  rw [combo_coeff (phi_mem k)]
  simp [coeff, orthogonal, hk]

lemma bessel (hf : MemLp f 2 (cube d)) (s : Finset (Mode d)) :
    (∑ k ∈ s, coeff f k ^ 2) ≤ ∫ x, f x ^ 2 ∂cube d := by
  let g := combo s (coeff f)
  have hg : MemLp g 2 (cube d) := combo_mem _ _
  have hi : Integrable (fun x => f x * g x) (cube d) := hf.integrable_mul hg
  have h₁ : (∫ x, f x * g x ∂cube d) = ∑ k ∈ s, coeff f k ^ 2 := by
    rw [show g = combo s (coeff f) by rfl, combo_coeff hf]
    simp only [sq]
  have h₂ : (∫ x, g x ^ 2 ∂cube d) = ∑ k ∈ s, coeff f k ^ 2 := by
    simp only [sq]
    rw [combo_coeff hg s (coeff f)]
    exact Finset.sum_congr rfl (fun k hk => by rw [show coeff g k = _ from coeff_combo hk _])
  have hn : 0 ≤ ∫ x, f x^2 - 2 * (f x * g x) + g x^2 ∂cube d := by
    apply integral_nonneg
    intro x
    change 0 ≤ f x^2 - 2 * (f x * g x) + g x^2
    nlinarith [sq_nonneg (f x - g x)]
  have hdiff : Integrable (fun x => f x^2 - 2 * (f x * g x)) (cube d) :=
    hf.integrable_sq.sub (hi.const_mul 2)
  rw [integral_add hdiff hg.integrable_sq,
    integral_sub hf.integrable_sq (hi.const_mul _), integral_const_mul, h₁, h₂] at hn
  linarith

def weighted (f : Point d → ℝ) (k : Mode d) := coeff f k / freq k

lemma weighted_zero (f : Point d → ℝ) : weighted f 0 = 0 := by simp [weighted, freq_zero]

lemma weighted_sq_le (f : Point d → ℝ) (k : Mode d) :
    weighted f k ^ 2 ≤ coeff f k ^ 2 := by
  by_cases hk : k = 0
  · rw [hk, weighted_zero, sq, zero_mul]
    exact sq_nonneg _
  have h₁ : 1 ≤ freq k := (by linarith [Real.pi_gt_three] : 1 ≤ π).trans (freq_lower hk)
  rw [weighted, div_pow]
  exact div_le_self (sq_nonneg _) (one_le_pow₀ h₁)

lemma weighted_summable (hf : MemLp f 2 (cube d)) :
    Summable (fun k => weighted f k ^ 2) := by
  refine summable_of_sum_le (c := ∫ x, f x^2 ∂cube d) (fun _ => sq_nonneg _) fun s => ?_
  exact (Finset.sum_le_sum fun k _ => weighted_sq_le f k).trans (bessel hf s)

def finiteNorm {ι : Type} (s : Finset ι) (a : ι → ℝ) := Real.sqrt (∑ k ∈ s, a k ^ 2)

lemma finite_nonneg {ι : Type} (s : Finset ι) (a : ι → ℝ) : 0 ≤ finiteNorm s a :=
  Real.sqrt_nonneg _

lemma finite_sq {ι : Type} (s : Finset ι) (a : ι → ℝ) :
    finiteNorm s a ^ 2 = ∑ k ∈ s, a k ^ 2 :=
  Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)

lemma finite_cauchy {ι : Type} (s : Finset ι) (a b : ι → ℝ) :
    |∑ k ∈ s, a k * b k| ≤ finiteNorm s a * finiteNorm s b := by
  apply le_of_sq_le_sq _ (mul_nonneg (finite_nonneg _ _) (finite_nonneg _ _))
  rw [sq_abs, mul_pow, finite_sq, finite_sq]
  exact Finset.sum_mul_sq_le_sq_mul_sq _ _ _

lemma finite_le_neg (hf : MemLp f 2 (cube d)) (s : Finset (Mode d)) :
    finiteNorm s (weighted f) ≤ negNorm f :=
  Real.sqrt_le_sqrt ((weighted_summable hf).sum_le_tsum s (fun _ _ => sq_nonneg _))

lemma neg_le_of_finite (hC : 0 ≤ C)
    (h : ∀ s : Finset (Mode d), finiteNorm s (weighted f) ≤ C) : negNorm f ≤ C := by
  apply (Real.sqrt_le_left hC).mpr
  apply Real.tsum_le_of_sum_le (fun _ => sq_nonneg _)
  intro s
  exact (Real.sqrt_le_left hC).mp (h s)

lemma recover_coeff (hz : (∫ x, f x ∂cube d) = 0) (k : Mode d) :
    weighted f k * freq k = coeff f k := by
  by_cases hk : k = 0
  · simp [hk, coeff, phi_zero, hz, freq_zero]
  exact div_mul_cancel₀ _ (Real.pi_pos.trans_le (freq_lower hk)).ne'

lemma recover_weighted (f : Point d → ℝ) (k : Mode d) :
    freq k * (weighted f k / freq k) = weighted f k := by
  by_cases hk : k = 0
  · simp [hk, weighted_zero]
  exact mul_div_cancel₀ _ (Real.pi_pos.trans_le (freq_lower hk)).ne'

lemma dual (hf : MemLp f 2 (cube d)) (hz : (∫ x, f x ∂cube d) = 0) (hC : 0 ≤ C) :
    negNorm f ≤ C ↔ ∀ (s : Finset (Mode d)) (a : Mode d → ℝ),
      |∫ x, f x * (∑ k ∈ s, a k * phi k x) ∂cube d| ≤
        C * Real.sqrt (∑ k ∈ s, (freq k * a k)^2) := by
  have hid (s : Finset (Mode d)) (a : Mode d → ℝ) :
      (∫ x, f x * (∑ k ∈ s, a k * phi k x) ∂cube d) =
        ∑ k ∈ s, weighted f k * (freq k * a k) := by
    refine (combo_coeff hf s a).trans (Finset.sum_congr rfl fun k _ => ?_)
    rw [← recover_coeff hz k]
    ring
  simp_rw [hid]
  constructor
  · intro hc s a
    exact (finite_cauchy s (weighted f) (fun k => freq k * a k)).trans
      (mul_le_mul_of_nonneg_right ((finite_le_neg hf s).trans hc) (finite_nonneg _ _))
  intro h
  apply neg_le_of_finite hC
  intro s
  specialize h s (fun k => weighted f k / freq k)
  simp only [recover_weighted, ← sq] at h
  change |∑ k ∈ s, weighted f k ^ 2| ≤ C * finiteNorm s (weighted f) at h
  rw [← finite_sq s (weighted f)] at h
  have he : finiteNorm s (weighted f)^2 ≤ C * finiteNorm s (weighted f) :=
    (le_abs_self _).trans h
  by_contra! hc
  nlinarith

lemma finite_triangle {ι : Type} (s : Finset ι) (a b : ι → ℝ) :
    finiteNorm s (fun k => a k + b k) ≤ finiteNorm s a + finiteNorm s b := by
  apply le_of_sq_le_sq _ (add_nonneg (finite_nonneg _ _) (finite_nonneg _ _))
  rw [finite_sq, add_sq, finite_sq, finite_sq]
  simp only [add_sq, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]
  linarith [(le_abs_self _).trans (finite_cauchy s a b)]

lemma finite_variation {ι : Type} (s : Finset ι) (a b : ι → ℝ) :
    |finiteNorm s a - finiteNorm s b| ≤ finiteNorm s (fun k => a k - b k) := by
  apply abs_sub_le_iff.mpr
  have h₁ := finite_triangle s (fun k => a k - b k) b
  have h₂ := finite_triangle s (fun k => b k - a k) a
  simp only [sub_add_cancel] at h₁ h₂
  have he : finiteNorm s (fun k => b k - a k) = finiteNorm s (fun k => a k - b k) := by
    simp only [finiteNorm, sub_sq_comm (b _) (a _)]
  rw [he] at h₂
  constructor <;> linarith

lemma tail_bound (hf : MemLp f 2 (cube d)) (hB : 0 ≤ B)
    (hb : (∫ x, f x^2 ∂cube d) ≤ B^2) (hm : 0 < m) :
    |finiteNorm (radiusBox d m) (weighted f) - negNorm f| ≤ B/(π*(m:ℝ)^2) := by
  let R := radiusBox d m
  let L := π * (m:ℝ)^2
  have hL : 0 < L := by unfold L; positivity
  have hbL : 0 ≤ B/L := div_nonneg hB hL.le
  have hq := finite_nonneg R (weighted f)
  rw [abs_of_nonpos (sub_nonpos.mpr (finite_le_neg hf _)), neg_sub, sub_le_iff_le_add]
  apply neg_le_of_finite (add_nonneg hbL hq)
  intro s
  apply le_of_sq_le_sq _ (add_nonneg hbL hq)
  rw [finite_sq]
  calc
    _ ≤ ∑ k ∈ s, (coeff f k ^ 2 / L^2 +
        if k ∈ R then weighted f k ^ 2 else 0) := by
      apply Finset.sum_le_sum
      intro k _
      by_cases hk : k ∈ R
      · rw [if_pos hk]
        exact le_add_of_nonneg_left (by positivity)
      rw [if_neg hk, add_zero, weighted, div_pow]
      exact div_le_div_of_nonneg_left (sq_nonneg _) (by positivity)
        (pow_le_pow_left₀ hL.le (high_freq hk) 2)
    _ ≤ B^2 / L^2 + ∑ k ∈ R, weighted f k ^ 2 := by
      rw [Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.sum_filter]
      apply add_le_add
      · exact div_le_div_of_nonneg_right ((bessel hf s).trans hb) (sq_nonneg _)
      exact Finset.sum_le_sum_of_subset_of_nonneg
        (fun k hk => (Finset.mem_filter.mp hk).2) (fun _ _ _ => sq_nonneg _)
    _ ≤ (B / L + finiteNorm R (weighted f)) ^ 2 := by
      rw [← div_pow, ← finite_sq R (weighted f), add_sq]
      nlinarith

lemma atom_variation (k : Mode d) (i : Fin d)
    (hi : |x i - y i| ≤ h) :
    |atom (k i) (x i) - atom (k i) (y i)| ≤ 2 * (freq k * h) := by
  rw [atom, atom, ← mul_sub, abs_mul]
  apply mul_le_mul (factor_bound _) _ (abs_nonneg _) (by norm_num)
  apply (Real.abs_cos_sub_cos_le _ _).trans
  rw [← sub_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (k i : ℝ)*π), mul_comm]
  exact mul_le_mul (component k i) hi (abs_nonneg _) (by unfold freq; positivity)

lemma partial_variation (s : Finset (Fin d)) (hh : 0 ≤ h) (k : Mode d)
    (hi : ∀ i, |x i - y i| ≤ h) :
    |(∏ i ∈ s, atom (k i) (x i)) - (∏ i ∈ s, atom (k i) (y i))| ≤
      (2:ℝ)^s.card * s.card * (freq k * h) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s his ih =>
    let X := ∏ j ∈ s, atom (k j) (x j)
    let Y := ∏ j ∈ s, atom (k j) (y j)
    rw [Finset.prod_insert his, Finset.prod_insert his, Finset.card_insert_of_notMem his]
    have hF : 0 ≤ freq k := by unfold freq; positivity
    have he : atom (k i) (x i) * X - atom (k i) (y i) * Y =
        atom (k i) (x i) * (X - Y) + (atom (k i) (x i) - atom (k i) (y i)) * Y := by ring
    rw [he]
    apply (abs_add_le _ _).trans
    rw [abs_mul, abs_mul]
    refine (add_le_add (mul_le_mul (atom_bound _ _) ih (abs_nonneg _) (by norm_num))
      (mul_le_mul (atom_variation k i (hi i)) (partial_bound s k y)
        (abs_nonneg _) (by positivity))).trans ?_
    rw [pow_succ, Nat.cast_add, Nat.cast_one]
    exact le_of_eq (by ring)

lemma phi_variation (hh : 0 ≤ h) (k : Mode d) (hi : ∀ i, |x i - y i| ≤ h) :
    |phi k x - phi k y| ≤ 2^d * (d:ℝ) * (freq k * h) := by
  simpa [phi] using partial_variation Finset.univ hh k hi

lemma cauchy {α : Type} [MeasurableSpace α] {μ : Measure α} {p q : α → ℝ}
    (hp : MemLp p 2 μ) (hq : MemLp q 2 μ) :
    (∫ x, p x * q x ∂μ)^2 ≤ (∫ x, p x^2 ∂μ) * (∫ x, q x^2 ∂μ) := by
  have ha : MemLp (fun x => |p x|) (ENNReal.ofReal 2) μ := by simpa using! hp.abs
  have hb : MemLp (fun x => |q x|) (ENNReal.ofReal 2) μ := by simpa using! hq.abs
  have he := integral_mul_le_Lp_mul_Lq_of_nonneg (Real.HolderConjugate.two_two)
    (Eventually.of_forall fun _ => abs_nonneg _) (Eventually.of_forall fun _ => abs_nonneg _)
    ha hb
  simp only [Real.rpow_two, sq_abs, ← Real.sqrt_eq_rpow] at he
  have hi : |∫ x, p x * q x ∂μ| ≤ ∫ x, |p x| * |q x| ∂μ := by
    simpa only [Real.norm_eq_abs, abs_mul] using
      norm_integral_le_integral_norm (μ := μ) (fun x => p x * q x)
  have h := pow_le_pow_left₀ (abs_nonneg _) (hi.trans he) 2
  rwa [sq_abs, mul_pow, Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _),
    Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)] at h

lemma integral_abs_le (hf : MemLp f 2 (cube d)) (hB : 0 ≤ B)
    (hb : (∫ x, f x^2 ∂cube d) ≤ B^2) : (∫ x, |f x| ∂cube d) ≤ B := by
  have := cube_prob d
  apply le_of_sq_le_sq _ hB
  have he := cauchy (memLp_const (μ := cube d) (p := 2) (1:ℝ))
    (show MemLp (fun x => |f x|) 2 (cube d) from hf.abs)
  simp only [one_mul, one_pow, sq_abs, integral_const, probReal_univ, one_smul] at he
  exact he.trans hb

lemma cell_moment (hf : MemLp f 2 (cube d)) (hc : Measurable cell)
    (p : Fin N → Point d) (k : Mode d) :
    Integrable (fun x => f x * phi k (p (cell x))) (cube d) ∧
    sample p (exactMass f cell) k = ∫ x, f x * phi k (p (cell x)) ∂cube d := by
  let g (j : Fin N) := {x | cell x = j}.indicator (fun x => f x * phi k (p j))
  have hm (j : Fin N) : MeasurableSet {x | cell x = j} :=
    hc (measurableSet_singleton j)
  have hi (j : Fin N) (_ : j ∈ Finset.univ) : Integrable (g j) (cube d) :=
    ((l1 hf).mul_const _).indicator (hm j)
  have he : (fun x => f x * phi k (p (cell x))) = (fun x => ∑ j, g j x) := by
    funext x
    rw [Finset.sum_eq_single (cell x)]
    · simp [g]
    · intro j _ hj
      exact Set.indicator_of_notMem (show x ∉ {z | cell z = j} from Ne.symm hj) _
    simp
  rw [he]
  refine ⟨integrable_finsetSum _ hi, ?_⟩
  rw [integral_finsetSum _ hi, sample]
  apply Finset.sum_congr rfl
  intro j _
  unfold g
  rw [integral_indicator (hm j), integral_mul_const]
  rfl

lemma exact_error (hf : MemLp f 2 (cube d)) (hB : 0 ≤ B)
    (hb : (∫ x, f x^2 ∂cube d) ≤ B^2) (hc : Measurable cell)
    (hh : 0 ≤ h) (hp : ∀ᵐ x ∂cube d, ∀ i, |p (cell x) i - x i| ≤ h)
    (k : Mode d) :
    |sample p (exactMass f cell) k - coeff f k| ≤ 2^d * d * (freq k * h) * B := by
  obtain ⟨hi, he⟩ := cell_moment hf hc p k
  have hi' : Integrable (fun x => f x * phi k x) (cube d) :=
    hf.integrable_mul (phi_mem k)
  rw [he, coeff, ← integral_sub hi hi']
  apply abs_integral_le_integral_abs.trans
  refine (integral_mono_ae (hi.sub hi').abs
    ((l1 hf).abs.const_mul (2^d * (d:ℝ) * (freq k * h))) ?_).trans ?_
  swap
  · rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left (integral_abs_le hf hB hb) (by unfold freq; positivity)
  filter_upwards [hp] with x hx
  change |f x * phi k (p (cell x)) - f x * phi k x| ≤ _ * |f x|
  rw [← mul_sub, abs_mul, mul_comm]
  exact mul_le_mul_of_nonneg_right (phi_variation hh k hx) (abs_nonneg _)

lemma noise (hn : (∑ j, |b j - exactMass f cell j|) ≤ ε) (p : Fin N → Point d)
    (k : Mode d) :
    |sample p b k - sample p (exactMass f cell) k| ≤ (2:ℝ)^d * ε := by
  rw [sample, sample, ← Finset.sum_sub_distrib]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply le_trans _ (mul_le_mul_of_nonneg_left hn (by positivity : 0 ≤ (2:ℝ)^d))
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j _
  rw [← sub_mul, abs_mul, mul_comm]
  exact mul_le_mul_of_nonneg_right (phi_bound _ _) (abs_nonneg _)

lemma moment_error (hf : MemLp f 2 (cube d)) (hB : 0 ≤ B)
    (hb : (∫ x, f x^2 ∂cube d) ≤ B^2) (hc : Measurable cell)
    (hh : 0 ≤ h) (hε : 0 ≤ ε) (hp : ∀ᵐ x ∂cube d, ∀ i, |p (cell x) i - x i| ≤ h)
    (hn : (∑ j, |b j - exactMass f cell j|) ≤ ε) (k : Mode d) :
    |sample p b k / freq k - weighted f k| ≤ (2:ℝ)^d * (d*h*B + ε/π) := by
  by_cases hk : k = 0
  · rw [hk, freq_zero, div_zero, weighted_zero, sub_zero, abs_zero]
    positivity
  have hi := Real.pi_pos.trans_le (freq_lower hk)
  rw [weighted, ← sub_div, abs_div, abs_of_pos hi]
  refine (div_le_div_of_nonneg_right
    ((abs_sub_le (sample p b k) (sample p (exactMass f cell) k) (coeff f k)).trans
      (add_le_add (noise hn p k) (exact_error hf hB hb hc hh hp k))) hi.le).trans ?_
  rw [add_div]
  have he : (2:ℝ)^d * d * (freq k * h) * B / freq k = 2^d * (d*h*B) := by
    field_simp
  rw [he, mul_add, add_comm]
  apply add_le_add le_rfl
  rw [← mul_div_assoc]
  exact div_le_div_of_nonneg_left (by positivity) Real.pi_pos (freq_lower hk)

lemma estimate_error (hf : MemLp f 2 (cube d)) (hB : 0 ≤ B)
    (hb : (∫ x, f x^2 ∂cube d) ≤ B^2) (hm : 0 < m) (hc : Measurable cell)
    (hh : 0 ≤ h) (hε : 0 ≤ ε) (hp : ∀ᵐ x ∂cube d, ∀ i, |p (cell x) i - x i| ≤ h)
    (hn : (∑ j, |b j - exactMass f cell j|) ≤ ε) :
    |estimate m p b - negNorm f| ≤
      B / (π * (m:ℝ)^2) + (m:ℝ)^d * 2^d * (d*h*B + ε/π) := by
  let a := fun k => sample p b k / freq k
  let R := radiusBox d m
  let K := (2:ℝ)^d * (d*h*B + ε/π)
  change |finiteNorm R a - negNorm f| ≤ _
  rw [add_comm (B / _)]
  apply (abs_sub_le _ (finiteNorm R (weighted f)) _).trans
  refine add_le_add ((finite_variation R a (weighted f)).trans ?_) (tail_bound hf hB hb hm)
  rw [mul_assoc]
  change _ ≤ (m:ℝ)^d * K
  apply le_of_sq_le_sq _ (by unfold K; positivity)
  rw [finite_sq, mul_pow]
  calc
    _ ≤ ∑ _k ∈ R, K ^ 2 := by
      apply Finset.sum_le_sum
      intro k _
      have hk : |a k - weighted f k| ≤ K := moment_error hf hB hb hc hh hε hp hn k
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) hk 2
    _ = _ := by
      rw [Finset.sum_const, nsmul_eq_mul, count_modes]
      push_cast
      rw [← pow_mul, Nat.mul_comm 2 d, pow_mul]

lemma rate_bound (d : ℕ) (hm : 0 < m) (hB : 0 ≤ B) (hε : 0 ≤ ε)
    (h₀ : h ≤ 1/(m:ℝ)^(d+2)) (h₁ : ε ≤ B/(m:ℝ)^(d+2)) :
    B / (π * (m:ℝ)^2) + (m:ℝ)^d * 2^d * (d*h*B + ε/π) ≤
      (1 + 2^d*((d:ℝ)+1)) * B / (m:ℝ)^2 := by
  have hπ : 1 ≤ π := by linarith [Real.pi_gt_three]
  have hm' : 0 < (m:ℝ) := by positivity
  calc
    _ ≤ B / (m:ℝ)^2 + (m:ℝ)^d * 2^d * (d*(1/(m:ℝ)^(d+2))*B + B/(m:ℝ)^(d+2)) := by
      apply add_le_add
      · exact div_le_div_of_nonneg_left hB (by positivity)
          (le_mul_of_one_le_left (sq_nonneg _) hπ)
      exact mul_le_mul_of_nonneg_left (add_le_add
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h₀ (by positivity)) hB)
        ((div_le_self hε hπ).trans h₁)) (by positivity)
    _ = _ := by rw [pow_add]; field_simp

lemma work_bound (hn : m^(d*(d+2)) ≤ N) :
    (N * (radiusBox d m).card)^(d+2) ≤ N^(d+4) := by
  have he : ((m^2)^d)^(d+2) = (m^(d*(d+2)))^2 := by
    rw [← pow_mul, ← pow_mul, ← pow_mul, Nat.mul_comm 2]
  rw [count_modes, mul_pow, he, show d+4 = d+2+2 by omega, pow_add N (d+2)]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hn _)


end CellEnergy
end

open CellEnergy

theorem OMA.solution : type_of% @OMA.S_mo_63377.main := by
  intro d _ f hf hz
  refine ⟨fun _ hC => dual hf hz hC, ?_⟩
  intro B hB hb N m hm cell hc p b h ε hh hε hp hn
  have he := estimate_error hf hB hb hm hc hh hε hp hn
  refine ⟨he, fun h₀ h₁ h₂ => ⟨he.trans (rate_bound d hm hB hε h₀ h₁), work_bound h₂⟩⟩
