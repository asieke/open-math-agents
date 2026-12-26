import OMAStatements.S_harmonic_energy_on_higher_dimensional_spheres

open OMA.S_harmonic_energy_on_higher_dimensional_spheres
open Filter Set
open scoped Topology RealInnerProductSpace

/-!
The squared chord test uses the arithmetic mean of the two squared
row norms and a subtraction of 100 before rescaling. This compensates
for radial error, so that normalizing the two rows realizes at least
the certified distance. For the opposite estimate, rounding along
the sign of the first variation of the entire sum controls all pairs
in aggregate. The remaining error is quadratic without stationarity
or an assumption on the symmetry of an optimizer.
-/

namespace OMAHarm

abbrev Cloud := Fin 48 → Point

noncomputable def point {m : ℕ} (Y : Row m) : Point :=
  WithLp.toLp 2 (fun j => (coord Y j : ℝ) / m)

noncomputable def unit (x : Point) : Point := ‖x‖⁻¹ • x

def shell {m : ℕ} (Y : Row m) : Prop :=
  ((m : ℤ) - 5) ^ 2 ≤ sizeSq Y ∧ sizeSq Y ≤ ((m : ℤ) + 5) ^ 2

def meets {m : ℕ} (Y Z : Row m) (j : ℕ) : Prop :=
  (j : ℤ) ^ 2 * (sizeSq Y + sizeSq Z) + 200 * (m : ℤ) ^ 4 ≤
    2 * (m : ℤ) ^ 4 * sepSq Y Z

noncomputable def linA (x y h k : Point) : ℝ :=
  2 * inner ℝ (x - y) (h - k) / ‖x - y‖ ^ 2

noncomputable def linB (x y h k : Point) : ℝ :=
  inner ℝ x h + inner ℝ y k

noncomputable def form (x y h k : Point) : ℝ :=
  linA x y h k - linB x y h k

noncomputable def variation (X H : Cloud) : ℝ :=
  ∑ p ∈ pairs, (1 / ‖X p.1 - X p.2‖) ^ 15 *
    form (X p.1) (X p.2) (H p.1) (H p.2)

def refFirst (i : Fin 48) : Fin 17 := ⟨i.val / 7, by omega⟩

def refSecond (i : Fin 48) : Fin 17 := ⟨i.val % 7 + 7, by omega⟩

lemma ref_disjoint (i j : Fin 48) : refFirst i ≠ refSecond j := by
  simp only [refFirst, refSecond, ne_eq, Fin.mk.injEq]
  omega

noncomputable def refAxis (a : Fin 17) : Point :=
  EuclideanSpace.single a (Real.sqrt (1 / 2))

noncomputable def refCloud (i : Fin 48) : Point :=
  refAxis (refFirst i) + refAxis (refSecond i)

lemma ref_axis_inner (a b : Fin 17) :
    inner ℝ (refAxis a) (refAxis b) = if a = b then 1 / 2 else 0 := by
  unfold refAxis
  rw [EuclideanSpace.inner_single_left, PiLp.single_apply, conj_trivial]
  split
  · exact Real.mul_self_sqrt (by norm_num)
  · exact mul_zero _

-- Each shared coordinate contributes exactly one half.
lemma ref_inner (i j : Fin 48) :
    inner ℝ (refCloud i) (refCloud j) =
      (if refFirst i = refFirst j then 1 / 2 else 0) +
      (if refSecond i = refSecond j then 1 / 2 else 0) := by
  simp only [refCloud, inner_add_left, inner_add_right, ref_axis_inner,
    if_neg (ref_disjoint i j), if_neg (ref_disjoint j i).symm, add_zero, zero_add]

lemma ref_norm (i : Fin 48) : ‖refCloud i‖ = 1 := by
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
  rw [← real_inner_self_eq_norm_sq, ref_inner]
  norm_num

lemma ref_dist {i j : Fin 48} (h : i ≠ j) : 1 ≤ ‖refCloud i - refCloud j‖ := by
  have hdiff : refFirst i ≠ refFirst j ∨ refSecond i ≠ refSecond j := by
    simp only [refFirst, refSecond, ne_eq, Fin.mk.injEq]
    omega
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [norm_sub_sq_real, ref_norm, ref_norm, ref_inner]
  rcases hdiff with hd | hd <;> rw [if_neg hd] <;> split <;> norm_num

theorem ref_example : ∃ X : Cloud, valid X ∧ energy X ≤ 4096 := by
  refine ⟨refCloud, ⟨ref_norm, ?_⟩, ?_⟩
  · intro i j hij
    by_contra h
    have hd := ref_dist h
    rw [hij, sub_self, norm_zero] at hd
    exact not_le_of_gt zero_lt_one hd
  · have hc : pairs.card ≤ 48 * 48 := by
      simpa only [Fintype.card_prod, Fintype.card_fin] using Finset.card_le_univ pairs
    calc
      energy refCloud ≤ ∑ _p ∈ pairs, (1 : ℝ) := by
        apply Finset.sum_le_sum
        intro p hp
        have hd := ref_dist (ne_of_lt (Finset.mem_filter.mp hp).2)
        apply pow_le_one₀ (by positivity)
        simpa using one_div_le_one_div_of_le zero_lt_one hd
      _ = (pairs.card : ℝ) := by simp
      _ ≤ ((48 * 48 : ℕ) : ℝ) := by exact_mod_cast hc
      _ ≤ 4096 := by norm_num

theorem ref_nonneg (X : Cloud) : 0 ≤ energy X := by
  exact Finset.sum_nonneg fun _ _ => by positivity

theorem ref_sep (X : Cloud) (hv : valid X) (he : energy X ≤ 4096)
    (p : Fin 48 × Fin 48) (hp : p ∈ pairs) :
    1/2 ≤ ‖X p.1 - X p.2‖ := by
  have hpos : 0 < ‖X p.1 - X p.2‖ :=
    norm_pos_iff.mpr (sub_ne_zero.mpr (hv.2.ne (ne_of_lt (Finset.mem_filter.mp hp).2)))
  have hterm := Finset.single_le_sum (s := pairs) (a := p)
    (f := fun q : Fin 48 × Fin 48 => (1 / ‖X q.1 - X q.2‖) ^ 15)
    (fun _ _ => by positivity) hp
  by_contra! h
  have hinv := one_div_le_one_div_of_le hpos h.le
  have hbad := (pow_le_pow_left₀ (by positivity) hinv 15).trans (hterm.trans he)
  norm_num at hbad

lemma cast_sizeSq {m : ℕ} (hm : 0 < (m : ℝ)) (Y : Row m) :
    (sizeSq Y : ℝ) = (m : ℝ) ^ 2 * ‖point Y‖ ^ 2 := by
  rw [sizeSq, Int.cast_sum, EuclideanSpace.norm_sq_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Int.cast_pow, Real.norm_eq_abs, sq_abs, ← mul_pow,
    point, PiLp.toLp_apply, mul_div_cancel₀ _ hm.ne']

lemma cast_sepSq {m : ℕ} (hm : 0 < (m : ℝ)) (Y Z : Row m) :
    (sepSq Y Z : ℝ) = (m : ℝ) ^ 2 * ‖point Y - point Z‖ ^ 2 := by
  rw [sepSq, Int.cast_sum, EuclideanSpace.norm_sq_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Int.cast_pow, Int.cast_sub, Real.norm_eq_abs, sq_abs, ← mul_pow,
    PiLp.sub_apply, point, point, PiLp.toLp_apply, PiLp.toLp_apply,
    ← sub_div, mul_div_cancel₀ _ hm.ne']

theorem cast_shell {m : ℕ} (hm : 1024 ≤ m) (Y : Row m) :
    shell Y ↔ |‖point Y‖ - 1| ≤ 5 / (m : ℝ) := by
  have h5 : (5 : ℝ) ≤ m := by exact_mod_cast (show 5 ≤ m by omega)
  have hp : 0 < (m : ℝ) := lt_of_lt_of_le (by norm_num) h5
  rw [shell, ← Int.cast_le (R := ℝ), ← Int.cast_le (R := ℝ)]
  push_cast
  rw [cast_sizeSq hp, ← mul_pow, sq_le_sq₀ (sub_nonneg.mpr h5) (by positivity),
    sq_le_sq₀ (by positivity) (by positivity)]
  conv_rhs =>
    rw [abs_le, ← neg_div, div_le_iff₀ hp, le_div_iff₀ hp, sub_mul, one_mul,
      mul_comm ‖point Y‖, le_sub_iff_add_le', sub_le_iff_le_add', ← sub_eq_add_neg]

theorem cast_meets {m : ℕ} (hm : 1024 ≤ m) (Y Z : Row m) (j : ℕ) :
    meets Y Z j ↔
    ((j : ℝ) / (m : ℝ) ^ 2) ^ 2 * ((‖point Y‖ ^ 2 + ‖point Z‖ ^ 2) / 2) ≤
      ‖point Y - point Z‖ ^ 2 - 4 * (5 / (m : ℝ)) ^ 2 := by
  have hp : 0 < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  rw [meets, ← Int.cast_le (R := ℝ)]
  push_cast
  rw [cast_sizeSq hp, cast_sizeSq hp, cast_sepSq hp, le_sub_iff_add_le]
  conv_rhs =>
    rw [← mul_le_mul_iff_right₀ (show 0 < 2 * (m : ℝ) ^ 6 by positivity)]
  apply Iff.of_eq
  congr 1
  · field_simp
    ring
  · ring

theorem proximity_terms (x y h k : Point) (hx : ‖x‖ = 1) (hy : ‖y‖ = 1)
    (u : ℝ) (hu : 0 < u) (hh : ‖h‖ ≤ u) (hk : ‖k‖ ≤ u)
    (hd : 1/2 ≤ ‖x - y‖) :
    |linA x y h k| ≤ 8 * u ∧ |linB x y h k| ≤ 2 * u ∧
    (1 + linA x y h k - 16 * u ^ 2) * ‖x - y‖ ^ 2 ≤
      ‖(x + h) - (y + k)‖ ^ 2 - 4 * u ^ 2 ∧
    (‖x + h‖ ^ 2 + ‖y + k‖ ^ 2) / 2 ≤ 1 + linB x y h k + u ^ 2 := by
  have hdpos : 0 < ‖x - y‖ := lt_of_lt_of_le (by norm_num) hd
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hdiff : ‖h - k‖ ≤ 2 * u := by
      rw [two_mul]
      exact (norm_sub_le h k).trans (add_le_add hh hk)
    rw [linA, abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
      abs_of_pos (pow_pos hdpos 2), div_le_iff₀ (pow_pos hdpos 2)]
    calc
      _ ≤ 2 * (‖x - y‖ * (2 * u)) :=
        mul_le_mul_of_nonneg_left ((abs_real_inner_le_norm _ _).trans
          (mul_le_mul_of_nonneg_left hdiff hdpos.le)) (by norm_num)
      _ ≤ 8 * u * ‖x - y‖ ^ 2 := by
        linarith only [mul_le_mul_of_nonneg_right hd (mul_nonneg hu.le hdpos.le)]
  · have hxh := abs_real_inner_le_norm x h
    have hyk := abs_real_inner_le_norm y k
    rw [hx, one_mul] at hxh
    rw [hy, one_mul] at hyk
    rw [linB, two_mul]
    exact (abs_add_le _ _).trans (add_le_add (hxh.trans hh) (hyk.trans hk))
  · rw [add_sub_add_comm x h y k, norm_add_sq_real, sub_mul, add_mul, linA,
      div_mul_cancel₀ _ (pow_pos hdpos 2).ne']
    have hsq := pow_le_pow_left₀ (by norm_num) hd 2
    linarith only [mul_le_mul_of_nonneg_right hsq (sq_nonneg u), sq_nonneg ‖h - k‖]
  · rw [norm_add_sq_real, norm_add_sq_real, hx, hy, linB]
    linarith only [pow_le_pow_left₀ (norm_nonneg h) hh 2, pow_le_pow_left₀ (norm_nonneg k) hk 2]

lemma scalar_shift {l u c : ℝ} (hl : |l| ≤ 10 * u) (hu2 : u ^ 2 ≤ u / 200)
    (hc : 0 ≤ c) (hc' : c ≤ 200) : |l / 2 - c * u ^ 2| ≤ 6 * u := by
  have h₁ := mul_nonneg hc (sq_nonneg u)
  have h₂ := mul_le_mul_of_nonneg_right hc' (sq_nonneg u)
  obtain ⟨hl₁, hl₂⟩ := abs_le.mp hl
  exact abs_le.mpr ⟨by linarith only [hl₁, h₂, hu2], by linarith only [hl₂, h₁, hu2, sq_nonneg u]⟩

lemma scalar_sq {x u : ℝ} (hx : |x| ≤ 6 * u) : x ^ 2 ≤ 36 * u ^ 2 := by
  calc
    x ^ 2 ≤ (6 * u) ^ 2 := sq_le_sq.mpr (hx.trans (le_abs_self _))
    _ = 36 * u ^ 2 := by ring

lemma scalar_product {a b u t : ℝ} (hu : 0 < u) (hu' : u ≤ 1 / 200)
    (hu2 : u ^ 2 ≤ u / 200) (hl : |a - b| ≤ 10 * u) (hb : |b| ≤ 2 * u)
    (ht : |t| ≤ 6 * u) (he : t = (a - b) / 2 - 50 * u ^ 2) :
    (1 + t) ^ 2 * (1 + b + u ^ 2) ≤ 1 + a - 16 * u ^ 2 := by
  have hB : 99 / 100 ≤ 1 + b + u ^ 2 := by
    linarith only [(abs_le.mp hb).1, hu', sq_nonneg u]
  have hb' : |b + u ^ 2| ≤ 21 / 10 * u := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_of_nonneg (sq_nonneg u)]
    linarith only [hb, hu2, hu]
  have hcross : (b + u ^ 2) * (a - b) ≤ 21 * u ^ 2 := by
    calc
      _ ≤ |(b + u ^ 2) * (a - b)| := le_abs_self _
      _ = |b + u ^ 2| * |a - b| := abs_mul _ _
      _ ≤ (21 / 10 * u) * (10 * u) := mul_le_mul hb' hl (abs_nonneg _) (by positivity)
      _ = 21 * u ^ 2 := by ring
  have hsq : (1 + t) ^ 2 ≤ 1 + (a - b) - 40 * u ^ 2 := by
    linarith only [scalar_sq ht, he, sq_nonneg u]
  refine (mul_le_mul_of_nonneg_right hsq (show 0 ≤ 1 + b + u ^ 2 by linarith only [hB])).trans ?_
  linarith only [hcross, mul_le_mul_of_nonneg_right hB (sq_nonneg u), sq_nonneg u]

lemma scalar_recip {s : ℝ} (hs : 1 / 2 ≤ 1 + 15 * s) :
    (1 / (1 + s)) ^ 15 ≤ 1 - 15 * s + 450 * s ^ 2 := by
  have hpow : 1 + 15 * s ≤ (1 + s) ^ 15 := by
    simpa only [Nat.cast_ofNat] using one_add_mul_le_pow (show -2 ≤ s by linarith only [hs]) 15
  have hp : 0 < 1 + 15 * s := by linarith only [hs]
  rw [div_pow, one_pow]
  refine (one_div_le_one_div_of_le hp hpow).trans ((div_le_iff₀ hp).mpr ?_)
  linarith only [mul_le_mul_of_nonneg_right hs (sq_nonneg s)]

theorem scalar_ineq (a b u : ℝ) (hu : 0 < u) (hu' : u ≤ 1/200)
    (ha : |a| ≤ 8 * u) (hb : |b| ≤ 2 * u) :
    let t := (a - b) / 2 - 50 * u ^ 2
    let s := (a - b) / 2 - 51 * u ^ 2
    |t| ≤ 6 * u ∧ |s| ≤ 6 * u ∧
    (1 + t) ^ 2 * (1 + b + u ^ 2) ≤ 1 + a - 16 * u ^ 2 ∧
    (1 / (1 + s)) ^ 15 ≤ 1 - 15 / 2 * (a - b) + 17000 * u ^ 2 := by
  intro t s
  have hu2 : u ^ 2 ≤ u / 200 := by
    linarith only [mul_le_mul_of_nonneg_right hu' hu.le]
  have hl : |a - b| ≤ 10 * u := (abs_sub a b).trans (by linarith only [ha, hb])
  have ht : |t| ≤ 6 * u := scalar_shift hl hu2 (by norm_num) (by norm_num)
  have hs : |s| ≤ 6 * u := scalar_shift hl hu2 (by norm_num) (by norm_num)
  refine ⟨ht, hs, scalar_product hu hu' hu2 hl hb ht rfl, ?_⟩
  have hden : 1 / 2 ≤ 1 + 15 * s := by linarith only [(abs_le.mp hs).1, hu']
  refine (scalar_recip hden).trans ?_
  have he : s = (a - b) / 2 - 51 * u ^ 2 := rfl
  linarith only [he, scalar_sq hs, sq_nonneg u]

theorem integer_chord {m : ℕ} (_hm : 1024 ≤ m) (Y Z : Row m) (hp : 0 < chord Y Z) :
    meets Y Z (chord Y Z) := by
  -- Positivity alone rules out the default search result.
  let _ : DecidablePred (meets Y Z) := fun j => by unfold meets; infer_instance
  exact Nat.findGreatest_of_ne_zero (P := meets Y Z) (n := 3 * m ^ 2) rfl hp.ne'

theorem integer_raise {m : ℕ} (hm : 1024 ≤ m) (Y Z : Row m) (d t s : ℝ)
    (hd : 1/2 ≤ d) (hd' : d ≤ 2) (ht : |t| ≤ 6 * (5 / (m : ℝ)))
    (hs : s = t - (5 / (m : ℝ)) ^ 2)
    (h : ∀ j : ℕ, (j : ℝ) / (m : ℝ) ^ 2 ≤ d * (1 + t) → meets Y Z j) :
    d * (1 + s) ≤ (chord Y Z : ℝ) / (m : ℝ) ^ 2 := by
  have hmR : (1024 : ℝ) ≤ m := by exact_mod_cast hm
  have hm0 : 0 < (m : ℝ) := by linarith only [hmR]
  have hm2 := pow_pos hm0 2
  have hsmall : 5 / (m : ℝ) ≤ 1 / 12 := by
    apply (div_le_iff₀ hm0).2
    linarith only [hmR]
  have ht' : 1 + t ≤ 3 / 2 := by
    linarith only [(le_abs_self t).trans ht, hsmall]
  have hcap : d * (1 + t) ≤ 3 := calc
    _ ≤ d * (3 / 2) := mul_le_mul_of_nonneg_left ht' (by linarith only [hd])
    _ ≤ 3 := by linarith only [hd']
  have hgap : d * (1 + s) * (m : ℝ) ^ 2 + 25 * d = d * (1 + t) * (m : ℝ) ^ 2 := by
    rw [hs]
    field_simp
    ring
  by_contra! hlt
  have hnext : ((chord Y Z + 1 : ℕ) : ℝ) ≤ d * (1 + t) * (m : ℝ) ^ 2 := by
    rw [Nat.cast_add, Nat.cast_one]
    linarith only [(div_lt_iff₀ hm2).mp hlt, hgap, hd]
  have hbound : chord Y Z + 1 ≤ 3 * m ^ 2 := by
    exact_mod_cast hnext.trans (mul_le_mul_of_nonneg_right hcap hm2.le)
  let _ : DecidablePred (meets Y Z) := fun j => by unfold meets; infer_instance
  exact Nat.findGreatest_is_greatest (P := meets Y Z) (Nat.lt_succ_self (chord Y Z))
    hbound (h _ ((div_le_iff₀ hm2).2 hnext))

lemma round_integer (m : ℕ) (t c : ℝ) (ht : |t| ≤ (m : ℝ)) :
    ∃ z : ℤ, -(m : ℤ) ≤ z ∧ z ≤ m ∧ |(z : ℝ) - t| ≤ 1 ∧ 0 ≤ ((z : ℝ) - t) * c := by
  obtain ⟨hl, hu⟩ := abs_le.mp ht
  have hf : -(m : ℤ) ≤ ⌊t⌋ := Int.le_floor.mpr (by simpa using hl)
  have hg : ⌈t⌉ ≤ (m : ℤ) := Int.ceil_le.mpr (by simpa using hu)
  rcases le_total 0 c with hc | hc
  · have hd := sub_nonneg.mpr (Int.le_ceil t)
    refine ⟨⌈t⌉, hf.trans (Int.floor_le_ceil t), hg, ?_, mul_nonneg hd hc⟩
    rw [abs_of_nonneg hd]
    exact sub_le_iff_le_add'.mpr (Int.ceil_lt_add_one t).le
  · have hd := sub_nonpos.mpr (Int.floor_le t)
    refine ⟨⌊t⌋, hf, (Int.floor_le_ceil t).trans hg, ?_, mul_nonneg_of_nonpos_of_nonpos hd hc⟩
    rw [abs_of_nonpos hd, neg_sub]
    exact sub_le_iff_le_add'.mpr (Int.lt_floor_add_one t).le

lemma round_norm {m : ℝ} (hm : 0 < m) (v : Point) (h : ∀ j, |v j| ≤ 1 / m) :
    ‖v‖ ≤ 5 / m := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [EuclideanSpace.real_norm_sq_eq]
  calc
    _ ≤ ∑ _j : Fin 17, (1 / m) ^ 2 := by
      refine Finset.sum_le_sum fun j _ => ?_
      rw [← sq_abs (v j)]
      exact pow_le_pow_left₀ (abs_nonneg _) (h j) 2
    _ = 17 * (1 / m) ^ 2 := by simp
    _ ≤ 25 * (1 / m) ^ 2 := mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg _)
    _ = (5 / m) ^ 2 := by ring

lemma round_nonneg (F : Cloud →ₗ[ℝ] ℝ) (H : Cloud)
    (h : ∀ i j, 0 ≤ H i j * F (Pi.single i (EuclideanSpace.single j 1))) :
    0 ≤ F H := by
  rw [← Finset.univ_sum_single H, map_sum]
  refine Finset.sum_nonneg fun i _ => ?_
  let f := F.comp (LinearMap.single ℝ (fun _ : Fin 48 => Point) i)
  change 0 ≤ f (H i)
  rw [← (EuclideanSpace.basisFun (Fin 17) ℝ).sum_repr (H i), map_sum]
  refine Finset.sum_nonneg fun j _ => ?_
  rw [map_smul, smul_eq_mul, EuclideanSpace.basisFun_apply, EuclideanSpace.basisFun_repr]
  exact h i j

theorem round_linear (m : ℕ) (hm : 1024 ≤ m) (X : Cloud) (hx : valid X)
    (F : Cloud →ₗ[ℝ] ℝ) :
    ∃ Y : Grid m,
      (∀ i, ‖point (Y i) - X i‖ ≤ 5 / (m : ℝ)) ∧
        0 ≤ F (fun i => point (Y i) - X i) := by
  have hm' : 0 < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  have hbound (i : Fin 48) (j : Fin 17) : |(m : ℝ) * X i j| ≤ m := by
    rw [abs_mul, abs_of_pos hm', ← Real.norm_eq_abs]
    exact mul_le_of_le_one_right hm'.le ((PiLp.norm_apply_le (X i) j).trans_eq (hx.1 i))
  choose Z hl hu he hs using fun i j =>
    round_integer m _ (F (Pi.single i (EuclideanSpace.single j 1))) (hbound i j)
  let Y : Grid m := fun i j => ⟨(Z i j + m).toNat, by
    have := hu i j
    omega⟩
  have herr (i : Fin 48) (j : Fin 17) :
      (point (Y i) - X i) j = ((Z i j : ℝ) - m * X i j) / m := by
    have hz : coord (Y i) j = Z i j := by
      have := hl i j
      simp only [coord, Y]
      omega
    change (coord (Y i) j : ℝ) / m - X i j = _
    rw [hz, div_sub' hm'.ne']
  refine ⟨Y, fun i => round_norm hm' _ ?_, round_nonneg F _ ?_⟩
  · intro j
    rw [herr, abs_div, abs_of_pos hm']
    exact div_le_div_of_nonneg_right (he i j) hm'.le
  · intro i j
    rw [herr, div_mul_eq_mul_div]
    exact div_nonneg (hs i j) hm'.le

theorem variation_grid (m : ℕ) (hm : 1024 ≤ m) (X : Cloud) (hx : valid X) :
    ∃ Y : Grid m,
      (∀ i, ‖point (Y i) - X i‖ ≤ 5 / (m : ℝ)) ∧
        0 ≤ variation X (fun i => point (Y i) - X i) := by
  let F : Cloud →ₗ[ℝ] ℝ :=
    { toFun := variation X
      map_add' := by
        intro H K
        unfold variation
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro p _
        simp only [Pi.add_apply, form, linA, linB, inner_sub_right, inner_add_right]
        ring
      map_smul' := by
        intro r H
        change variation X (r • H) = r * variation X H
        unfold variation
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro p _
        simp only [Pi.smul_apply, form, linA, linB, inner_sub_right, real_inner_smul_right]
        ring }
  exact round_linear m hm X hx F

lemma unit_point_norm_pos {m : ℕ} (hm : 1024 ≤ m) (Y : Row m) (h : shell Y) :
    0 < ‖point Y‖ := by
  have hm' : (1024 : ℝ) ≤ m := by exact_mod_cast hm
  have hu : 5 / (m : ℝ) < 1 := (div_lt_one (by linarith)).2 (by linarith)
  have hlo := (abs_le.mp ((cast_shell hm Y).mp h)).1
  linarith only [hlo, hu]

theorem unit_norm {m : ℕ} (hm : 1024 ≤ m) (Y : Row m) (h : shell Y) :
    ‖unit (point Y)‖ = 1 := by
  exact NormedSpace.norm_normalize (norm_pos_iff.mp (unit_point_norm_pos hm Y h))

lemma unit_sub_sq (x y : Point) (hx : ‖unit x‖ = 1) (hy : ‖unit y‖ = 1) :
    ‖x - y‖ ^ 2 = ‖x‖ * ‖y‖ * ‖unit x - unit y‖ ^ 2 + (‖x‖ - ‖y‖) ^ 2 := by
  have h (z : Point) : ‖z‖ • unit z = z := NormedSpace.norm_smul_normalize z
  have hxy : inner ℝ (‖x‖ • unit x) (‖y‖ • unit y) = inner ℝ x y := by rw [h, h]
  rw [real_inner_smul_left, real_inner_smul_right] at hxy
  rw [norm_sub_sq_real, norm_sub_sq_real, hx, hy, ← hxy]
  ring

lemma unit_chord_bound {r s u q d : ℝ} (hr : 0 < r) (hs : 0 < s)
    (hr' : |r - 1| ≤ u) (hs' : |s - 1| ≤ u) (hd : 0 ≤ d)
    (h : q ^ 2 * ((r ^ 2 + s ^ 2) / 2) ≤ r * s * d ^ 2 + (r - s) ^ 2 - 4 * u ^ 2) :
    q ≤ d := by
  obtain ⟨hrlo, hrhi⟩ := abs_le.mp hr'
  obtain ⟨hslo, hshi⟩ := abs_le.mp hs'
  have hdiff : (r - s) ^ 2 ≤ 4 * u ^ 2 := by
    calc
      _ ≤ (2 * u) ^ 2 :=
        sq_le_sq' (by linarith only [hrlo, hshi]) (by linarith only [hrhi, hslo])
      _ = _ := by ring
  have hmean : r * s ≤ (r ^ 2 + s ^ 2) / 2 := by linarith only [sq_nonneg (r - s)]
  apply le_of_sq_le_sq _ hd
  apply le_of_mul_le_mul_right _ (mul_pos hr hs)
  calc
    q ^ 2 * (r * s) ≤ q ^ 2 * ((r ^ 2 + s ^ 2) / 2) :=
      mul_le_mul_of_nonneg_left hmean (sq_nonneg q)
    _ ≤ r * s * d ^ 2 + (r - s) ^ 2 - 4 * u ^ 2 := h
    _ ≤ d ^ 2 * (r * s) := by linarith only [hdiff]

theorem unit_chord {m : ℕ} (hm : 1024 ≤ m) (Y Z : Row m) (hY : shell Y) (hZ : shell Z)
    (hp : 0 < chord Y Z) :
    unit (point Y) ≠ unit (point Z) ∧
      (1 / ‖unit (point Y) - unit (point Z)‖) ^ 15 ≤
        ((m : ℝ) ^ 2 / (chord Y Z : ℝ)) ^ 15 := by
  have h := (cast_meets hm Y Z _).mp (integer_chord hm Y Z hp)
  rw [unit_sub_sq _ _ (unit_norm hm Y hY) (unit_norm hm Z hZ)] at h
  have hle := unit_chord_bound (unit_point_norm_pos hm Y hY) (unit_point_norm_pos hm Z hZ)
    ((cast_shell hm Y).mp hY) ((cast_shell hm Z).mp hZ) (norm_nonneg _) h
  have hm0 : 0 < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  have hq : 0 < (chord Y Z : ℝ) / (m : ℝ) ^ 2 := by positivity
  refine ⟨sub_ne_zero.mp (norm_pos_iff.mp (hq.trans_le hle)), ?_⟩
  apply pow_le_pow_left₀ (by positivity)
  simpa only [one_div_div] using one_div_le_one_div_of_le hq hle

theorem upperpair_shell {m : ℕ} (hm : 1024 ≤ m) (x : Point) (hx : ‖x‖ = 1) (Y : Row m)
    (h : ‖point Y - x‖ ≤ 5 / (m : ℝ)) : shell Y := by
  apply (cast_shell hm Y).mpr
  simpa only [hx] using (abs_norm_sub_norm_le (point Y) x).trans h

theorem upperpair_cost {m : ℕ} (hm : 1024 ≤ m) (x y : Point) (hx : ‖x‖ = 1)
    (hy : ‖y‖ = 1) (hd : 1/2 ≤ ‖x - y‖) (Y Z : Row m)
    (hY : ‖point Y - x‖ ≤ 5 / (m : ℝ)) (hZ : ‖point Z - y‖ ≤ 5 / (m : ℝ)) :
    0 < chord Y Z ∧
    ((m : ℝ) ^ 2 / (chord Y Z : ℝ)) ^ 15 ≤ (1 / ‖x - y‖) ^ 15 *
      (1 - 15 / 2 * form x y (point Y - x) (point Z - y) + 17000 * (5 / (m : ℝ)) ^ 2) := by
  let u := 5 / (m : ℝ)
  let a := linA x y (point Y - x) (point Z - y)
  let b := linB x y (point Y - x) (point Z - y)
  let t := (a - b) / 2 - 50 * u ^ 2
  let s := (a - b) / 2 - 51 * u ^ 2
  have hm' : (1024 : ℝ) ≤ m := by exact_mod_cast hm
  have hmpos : 0 < (m : ℝ) := lt_of_lt_of_le (by norm_num) hm'
  have hu : 0 < u := div_pos (by norm_num) hmpos
  have hu' : u ≤ 1 / 200 := (div_le_iff₀ hmpos).mpr (by linarith only [hm'])
  have hd' : ‖x - y‖ ≤ 2 := by
    calc
      _ ≤ ‖x‖ + ‖y‖ := norm_sub_le x y
      _ = 2 := by rw [hx, hy, one_add_one_eq_two]
  obtain ⟨ha, hb, hsep, hsize⟩ :=
    proximity_terms x y (point Y - x) (point Z - y) hx hy u hu hY hZ hd
  have hpointY : x + (point Y - x) = point Y := by rw [add_comm, sub_add_cancel]
  have hpointZ : y + (point Z - y) = point Z := by rw [add_comm, sub_add_cancel]
  rw [hpointY, hpointZ] at hsep hsize
  obtain ⟨ht, hs, hsq, hpow⟩ := scalar_ineq a b u hu hu' ha hb
  have hch : ‖x - y‖ * (1 + s) ≤ (chord Y Z : ℝ) / (m : ℝ) ^ 2 := by
    refine integer_raise hm Y Z ‖x - y‖ t s hd hd' ht ?_ ?_
    · dsimp only [s, t, u]
      ring
    intro j hj
    apply (cast_meets hm Y Z j).mpr
    have htest := (mul_le_mul_of_nonneg_left hsize (sq_nonneg (1 + t))).trans hsq
    refine le_trans ?_ ((mul_le_mul_of_nonneg_right htest (sq_nonneg ‖x - y‖)).trans hsep)
    rw [mul_comm _ (‖x - y‖ ^ 2), ← mul_assoc, ← mul_pow]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hj 2) (by positivity)
  have hdpos : 0 < ‖x - y‖ := lt_of_lt_of_le (by norm_num) hd
  have hspos : 0 < 1 + s := by
    change |s| ≤ 6 * u at hs
    linarith only [(abs_le.mp hs).1, hu']
  have hpos := mul_pos hdpos hspos
  have hcpos : 0 < (chord Y Z : ℝ) :=
    (div_pos_iff_of_pos_right (pow_pos hmpos 2)).mp (hpos.trans_le hch)
  refine ⟨by exact_mod_cast hcpos, ?_⟩
  calc
    _ ≤ (1 / (‖x - y‖ * (1 + s))) ^ 15 := by
      apply pow_le_pow_left₀ (by positivity)
      simpa only [one_div, inv_div] using one_div_le_one_div_of_le hpos hch
    _ = (1 / ‖x - y‖) ^ 15 * (1 / (1 + s)) ^ 15 := by
      rw [← mul_pow, div_mul_div_comm, one_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_left hpow (by positivity)

theorem lower_cost {m : ℕ} (hm : 1024 ≤ m) (Y : Grid m) :
    ∃ X : Cloud, valid X ∧ energy X ≤ (cost Y : ℝ) := by
  unfold cost
  split_ifs with h
  · have hpair (p : Fin 48 × Fin 48) (hp : p ∈ pairs) :=
      unit_chord hm (Y p.1) (Y p.2) (h.1 p.1) (h.1 p.2) (h.2 p hp)
    refine ⟨fun i => unit (point (Y i)), ⟨fun i => unit_norm hm (Y i) (h.1 i), ?_⟩, ?_⟩
    · have hne (i j : Fin 48) (hij : i < j) :=
        (hpair (i, j) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij⟩)).1
      intro i j heq
      rcases lt_trichotomy i j with hij | hij | hji
      · exact (hne i j hij heq).elim
      · exact hij
      · exact (hne j i hji heq.symm).elim
    · unfold energy
      push_cast
      exact Finset.sum_le_sum fun p hp => (hpair p hp).2
  · push_cast
    exact ref_example

theorem lower_grid (m : ℕ) (hm : 1024 ≤ m) :
    ∃ X : Cloud, valid X ∧ energy X ≤ (approx m : ℝ) := by
  obtain ⟨Y, -, hY⟩ :=
    Finset.exists_mem_eq_inf' Finset.univ_nonempty (fun Y : Grid m => cost Y)
  unfold approx
  rw [hY]
  rcases le_total 4096 (cost Y) with h | h
  · rw [min_eq_left h]
    push_cast
    exact ref_example
  · rw [min_eq_right h]
    exact lower_cost hm Y

lemma upper_approx_sum {m : ℕ} (Y : Grid m) (hs : ∀ i, shell (Y i))
    (hc : ∀ p ∈ pairs, 0 < chord (Y p.1) (Y p.2)) :
    (approx m : ℝ) ≤ ∑ p ∈ pairs, ((m : ℝ) ^ 2 / chord (Y p.1) (Y p.2)) ^ 15 := by
  have hcost : approx m ≤ cost Y := by
    unfold approx
    exact (min_le_right _ _).trans (Finset.inf'_le _ (Finset.mem_univ Y))
  refine ((Rat.cast_le (K := ℝ)).mpr hcost).trans_eq ?_
  unfold shell at hs
  unfold cost
  rw [if_pos ⟨hs, hc⟩]
  push_cast
  rfl

lemma upper_scalar (m e f : ℝ) :
    e * (1 - 15 / 2 * f + 17000 * (5 / m) ^ 2) =
      (1 + 425000 / m ^ 2) * e - 15 / 2 * (e * f) := by
  ring

theorem upper_grid (m : ℕ) (hm : 1024 ≤ m) (X : Cloud) (hx : valid X) :
    (approx m : ℝ) ≤ (1 + 425000 / (m : ℝ) ^ 2) * energy X := by
  rcases le_total (4096 : ℝ) (energy X) with he | he
  · have hcap : approx m ≤ 4096 := min_le_left _ _
    calc
      (approx m : ℝ) ≤ 4096 := by exact_mod_cast hcap
      _ ≤ energy X := he
      _ ≤ _ := le_mul_of_one_le_left (ref_nonneg X) (le_add_of_nonneg_right (by positivity))
  obtain ⟨Y, hclose, hvar⟩ := variation_grid m hm X hx
  have hs (i : Fin 48) : shell (Y i) :=
    upperpair_shell hm (X i) (hx.1 i) (Y i) (hclose i)
  have hpair (p : Fin 48 × Fin 48) (hp : p ∈ pairs) :=
    upperpair_cost hm (X p.1) (X p.2) (hx.1 p.1) (hx.1 p.2) (ref_sep X hx he p hp)
      (Y p.1) (Y p.2) (hclose p.1) (hclose p.2)
  refine (upper_approx_sum Y hs (fun p hp => (hpair p hp).1)).trans ?_
  refine le_trans ?_ (sub_le_self _ (mul_nonneg (by norm_num : (0 : ℝ) ≤ 15 / 2) hvar))
  unfold energy variation
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  exact Finset.sum_le_sum fun p hp => (hpair p hp).2.trans_eq (upper_scalar _ _ _)

private theorem seriesBounds {v : ℝ}
    (hv : IsGLB {e : ℝ | ∃ X : Cloud, valid X ∧ energy X = e} v)
    (m : ℕ) (hm : 1024 ≤ m) :
    v ≤ (approx m : ℝ) ∧ (approx m : ℝ) ≤ (1 + 425000 / (m : ℝ) ^ 2) * v := by
  obtain ⟨X, hx, hle⟩ := lower_grid m hm
  refine ⟨(hv.1 ⟨X, hx, rfl⟩).trans hle, ?_⟩
  have hpos : 0 < 1 + 425000 / (m : ℝ) ^ 2 := by positivity
  apply (div_le_iff₀' hpos).mp
  apply hv.2
  rintro _ ⟨Y, hy, rfl⟩
  exact (div_le_iff₀' hpos).mpr (upper_grid m hm Y hy)

private theorem seriesErrorsSummable {v : ℝ}
    (hv : IsGLB {e : ℝ | ∃ X : Cloud, valid X ∧ energy X = e} v) :
    Summable (fun j : ℕ => (approx (2 ^ (j + 10)) : ℝ) - v) := by
  have hg : Summable (fun j : ℕ => 425000 / ((2 ^ j : ℕ) : ℝ) ^ 2 * v) := by
    have h : Summable (fun j : ℕ => ((2 : ℝ)⁻¹ ^ 2) ^ j) :=
      summable_geometric_of_lt_one (by norm_num) (by norm_num)
    simp only [Nat.cast_pow, Nat.cast_ofNat, pow_right_comm (2 : ℝ) _ 2,
      div_eq_mul_inv, ← inv_pow]
    exact (h.mul_left 425000).mul_right v
  have hb (j : ℕ) := seriesBounds hv (2 ^ (j + 10))
    (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_add_left 10 j))
  refine Summable.of_nonneg_of_le (fun j => sub_nonneg.mpr (hb j).1) ?_
    ((summable_nat_add_iff 10).mpr hg)
  intro j
  have hu := (hb j).2
  rw [add_mul, one_mul] at hu
  exact sub_le_iff_le_add'.mpr hu

private theorem seriesTelescope {e : ℕ → ℝ} (he : Summable e) :
    HasSum (fun j => e (j + 1) - e j) (-e 0) := by
  have hs := he.hasSum.sub ((summable_nat_add_iff 1).mpr he).hasSum
  rw [he.tsum_eq_zero_add, add_sub_cancel_right] at hs
  simpa only [neg_sub] using hs.neg

end OMAHarm
open OMAHarm

theorem OMA.solution : type_of% @OMA.S_harmonic_energy_on_higher_dimensional_spheres.main := by
  let s := {e : ℝ | ∃ X : Cloud, valid X ∧ energy X = e}
  have hv : IsGLB s (sInf s) := by
    obtain ⟨X, hx, _⟩ := ref_example
    refine isGLB_csInf ⟨energy X, X, hx, rfl⟩ ⟨0, ?_⟩
    rintro _ ⟨Y, _, rfl⟩
    exact ref_nonneg Y
  have hs : HasSum (fun j : ℕ =>
      (approx (2 ^ (j + 11)) : ℝ) - (approx (2 ^ (j + 10)) : ℝ))
      (sInf s - (approx 1024 : ℝ)) := by
    have h := seriesTelescope (seriesErrorsSummable hv)
    simp only [sub_sub_sub_cancel_right, neg_sub] at h
    exact h
  have heq : value = sInf s := by
    rw [value, hs.tsum_eq, add_comm, sub_add_cancel]
  rw [heq]
  exact ⟨hv, hs.summable.abs, seriesBounds hv⟩
