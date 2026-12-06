import OMAStatements.S_mo_324627

namespace OMA.P324627

noncomputable section

section tower
open Polynomial


abbrev K0 := RatFunc ℂ

def gam : Fin 3 → ℂ := ![Complex.I, 2 * Complex.I, 3 * Complex.I]

def pp (j : Fin 3) : ℂ[X] := (X - C (gam j)) * (X + C (gam j))

def PP (j : Fin 3) : K0 := algebraMap ℂ[X] K0 (pp j)

lemma nonsq (A B : ℂ[X]) (g : ℂ) (hA : A = (X - C g) * B) (hB : B.eval g ≠ 0) (w : K0) :
    w ^ 2 ≠ algebraMap ℂ[X] K0 A := by
  intro h
  have hd := RatFunc.denom_ne_zero w
  have hw := RatFunc.num_div_denom w
  have hB0 : B ≠ 0 := by rintro rfl; simp at hB
  have hA0 : A ≠ 0 := by rw [hA]; exact mul_ne_zero (X_sub_C_ne_zero g) hB0
  have key : w.num ^ 2 = A * w.denom ^ 2 := by
    apply RatFunc.algebraMap_injective ℂ
    rw [← hw] at h
    have hd' : algebraMap ℂ[X] K0 w.denom ≠ 0 := by
      rwa [Ne, map_eq_zero_iff _ (RatFunc.algebraMap_injective ℂ)]
    rw [div_pow, div_eq_iff (pow_ne_zero 2 hd')] at h
    simpa [map_mul, map_pow] using h
  have hn : w.num ≠ 0 := by
    intro h0; rw [h0] at key; simp at key
    rcases key with h1 | h1
    · exact hA0 h1
    · exact hd h1
  have hAm : rootMultiplicity g A = 1 := by
    rw [hA, rootMultiplicity_mul (hA ▸ hA0), rootMultiplicity_X_sub_C_self,
      rootMultiplicity_eq_zero (by simpa [IsRoot] using hB)]
  have e1 := congrArg (rootMultiplicity g) key
  rw [pow_two, pow_two, rootMultiplicity_mul (mul_ne_zero hn hn),
    rootMultiplicity_mul (mul_ne_zero hA0 (mul_ne_zero hd hd)),
    rootMultiplicity_mul (mul_ne_zero hd hd), hAm] at e1
  omega

lemma L1 {K : Type*} [CommRing K] [IsDomain K] (h2 : (2 : K) ≠ 0) (a c : K)
    (r : QuadraticAlgebra K a 0) (h : r ^ 2 = ⟨c, 0⟩) :
    (∃ u : K, u ^ 2 = c) ∨ (∃ v : K, v ^ 2 = a * c) := by
  have hre := congrArg QuadraticAlgebra.re h
  have him := congrArg QuadraticAlgebra.im h
  simp only [pow_two, QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul] at hre him
  have : (2 * r.re) * r.im = 0 := by linear_combination him
  rcases mul_eq_zero.1 this with h0 | h0
  · right
    have : r.re = 0 := by
      rcases mul_eq_zero.1 h0 with h | h
      · exact absurd h h2
      · exact h
    refine ⟨a * r.im, ?_⟩
    rw [this] at hre
    linear_combination a * hre
  · left
    refine ⟨r.re, ?_⟩
    rw [h0] at hre
    linear_combination hre

lemma pp_eval (j : Fin 3) : pp j = X ^ 2 + (![1, 4, 9] : Fin 3 → ℂ[X]) j := by
  have hI : C Complex.I * C Complex.I = (-1 : ℂ[X]) := by
    rw [← C_mul, Complex.I_mul_I, C_neg, C_1]
  fin_cases j <;> simp [pp, gam, map_ofNat] <;> first
    | linear_combination (-1 : ℂ[X]) * hI
    | linear_combination (-4 : ℂ[X]) * hI
    | linear_combination (-9 : ℂ[X]) * hI

lemma evI (B : ℂ[X]) (g : ℂ) (h : B.eval g ≠ 0) : B.eval g ≠ 0 := h

lemma ns0 (w : K0) : w ^ 2 ≠ PP 0 :=
  nonsq (pp 0) (X + C Complex.I) Complex.I (by simp [pp, gam]) (by simp) w

lemma ns1 (w : K0) : w ^ 2 ≠ PP 1 :=
  nonsq (pp 1) (X + C (2 * Complex.I)) (2 * Complex.I) (by simp [pp, gam]) (by simp) w

lemma ns2 (w : K0) : w ^ 2 ≠ PP 2 :=
  nonsq (pp 2) (X + C (3 * Complex.I)) (3 * Complex.I) (by simp [pp, gam]) (by simp) w

lemma ns01 (w : K0) : w ^ 2 ≠ PP 0 * PP 1 := by
  rw [PP, PP, ← map_mul]
  refine nonsq _ ((X + C Complex.I) * pp 1) Complex.I (by simp [pp, gam]; ring) ?_ w
  simp [pp, gam]; ring_nf; simp [Complex.ext_iff]

lemma ns02 (w : K0) : w ^ 2 ≠ PP 0 * PP 2 := by
  rw [PP, PP, ← map_mul]
  refine nonsq _ ((X + C Complex.I) * pp 2) Complex.I (by simp [pp, gam]; ring) ?_ w
  simp [pp, gam]; ring_nf; simp [Complex.ext_iff]

lemma ns12 (w : K0) : w ^ 2 ≠ PP 1 * PP 2 := by
  rw [PP, PP, ← map_mul]
  refine nonsq _ ((X + C (2 * Complex.I)) * pp 2) (2 * Complex.I) (by simp [pp, gam]; ring) ?_ w
  simp [pp, gam]; ring_nf; simp [Complex.ext_iff]

lemma ns012 (w : K0) : w ^ 2 ≠ PP 0 * PP 1 * PP 2 := by
  rw [PP, PP, PP, ← map_mul, ← map_mul]
  refine nonsq _ ((X + C Complex.I) * pp 1 * pp 2) Complex.I (by simp [pp, gam]; ring) ?_ w
  simp [pp, gam]; ring_nf; simp [Complex.ext_iff]

abbrev K1 := QuadraticAlgebra K0 (PP 0) 0

instance f1 : Fact (∀ r : K0, r ^ 2 ≠ PP 0 + 0 * r) := ⟨fun r => by simpa using ns0 r⟩

abbrev K2 := QuadraticAlgebra K1 ⟨PP 1, 0⟩ 0

lemma two0 : (2 : K0) ≠ 0 := two_ne_zero

instance f2 : Fact (∀ r : K1, r ^ 2 ≠ ⟨PP 1, 0⟩ + 0 * r) := ⟨fun r h => by
  rw [zero_mul, add_zero] at h
  rcases L1 two0 (PP 0) (PP 1) r h with ⟨u, hu⟩ | ⟨v, hv⟩
  exacts [ns1 u hu, ns01 v hv]⟩

abbrev K3 := QuadraticAlgebra K2 ⟨⟨PP 2, 0⟩, 0⟩ 0

instance f3 : Fact (∀ r : K2, r ^ 2 ≠ ⟨⟨PP 2, 0⟩, 0⟩ + 0 * r) := ⟨fun r h => by
  rw [zero_mul, add_zero] at h
  rcases L1 two_ne_zero (⟨PP 1, 0⟩ : K1) ⟨PP 2, 0⟩ r h with ⟨u, hu⟩ | ⟨v, hv⟩
  · rcases L1 two0 (PP 0) (PP 2) u hu with ⟨u', hu'⟩ | ⟨v', hv'⟩
    exacts [ns2 u' hu', ns02 v' hv']
  · have : (⟨PP 1, 0⟩ * ⟨PP 2, 0⟩ : K1) = ⟨PP 1 * PP 2, 0⟩ := by ext <;> simp
    rw [this] at hv
    rcases L1 two0 (PP 0) (PP 1 * PP 2) v hv with ⟨u', hu'⟩ | ⟨v', hv'⟩
    exacts [ns12 u' hu', ns012 v' (by rw [hv']; ring)]⟩

def ρ0 : K3 := ⟨⟨⟨0, 1⟩, 0⟩, 0⟩
def ρ1 : K3 := ⟨⟨0, 1⟩, 0⟩
def ρ2 : K3 := ⟨0, 1⟩

lemma alg3 (c : K0) : algebraMap K0 K3 c = ⟨⟨⟨c, 0⟩, 0⟩, 0⟩ := rfl

lemma ρ0sq : ρ0 ^ 2 = algebraMap K0 K3 (PP 0) := by
  rw [alg3, ρ0]; ext <;> simp [pow_two]
lemma ρ1sq : ρ1 ^ 2 = algebraMap K0 K3 (PP 1) := by
  rw [alg3, ρ1]; ext <;> simp [pow_two]
lemma ρ2sq : ρ2 ^ 2 = algebraMap K0 K3 (PP 2) := by
  rw [alg3, ρ2]; ext <;> simp [pow_two]

lemma t111 : ρ0 * ρ1 * ρ2 = ⟨0, ⟨0, ⟨0, 1⟩⟩⟩ := by
  ext <;> simp [ρ0, ρ1, ρ2, QuadraticAlgebra.re_one, QuadraticAlgebra.im_one]
lemma t110 : ρ0 * ρ1 = ⟨⟨0, ⟨0, 1⟩⟩, 0⟩ := by
  ext <;> simp [ρ0, ρ1, QuadraticAlgebra.re_one, QuadraticAlgebra.im_one]
lemma t101 : ρ0 * ρ2 = ⟨0, ⟨⟨0, 1⟩, 0⟩⟩ := by
  ext <;> simp [ρ0, ρ2, QuadraticAlgebra.re_one, QuadraticAlgebra.im_one]
lemma t011 : ρ1 * ρ2 = ⟨0, ⟨0, 1⟩⟩ := by
  ext <;> simp [ρ1, ρ2, QuadraticAlgebra.re_one, QuadraticAlgebra.im_one]

lemma sum8 (d : Fin 2 → Fin 2 → Fin 2 → K0) :
    ∑ a : Fin 2, ∑ b : Fin 2, ∑ c : Fin 2,
      ρ0 ^ (a : ℕ) * ρ1 ^ (b : ℕ) * ρ2 ^ (c : ℕ) * algebraMap K0 K3 (d a b c) =
    ⟨⟨⟨d 0 0 0, d 1 0 0⟩, ⟨d 0 1 0, d 1 1 0⟩⟩, ⟨⟨d 0 0 1, d 1 0 1⟩, ⟨d 0 1 1, d 1 1 1⟩⟩⟩ := by
  simp only [Fin.sum_univ_two, Fin.isValue, Fin.val_zero, Fin.val_one, pow_zero, pow_one,
    one_mul, mul_one, t111, t110, t101, t011]
  ext <;> simp [alg3, ρ0, ρ1, ρ2, QuadraticAlgebra.re_one, QuadraticAlgebra.im_one]

lemma indep (d : Fin 2 → Fin 2 → Fin 2 → K0)
    (h : ∑ a : Fin 2, ∑ b : Fin 2, ∑ c : Fin 2,
      ρ0 ^ (a : ℕ) * ρ1 ^ (b : ℕ) * ρ2 ^ (c : ℕ) * algebraMap K0 K3 (d a b c) = 0)
    (a b c : Fin 2) : d a b c = 0 := by
  rw [sum8] at h
  have h1 := congrArg (fun z : K3 => z.re.re.re) h
  have h2 := congrArg (fun z : K3 => z.re.re.im) h
  have h3 := congrArg (fun z : K3 => z.re.im.re) h
  have h4 := congrArg (fun z : K3 => z.re.im.im) h
  have h5 := congrArg (fun z : K3 => z.im.re.re) h
  have h6 := congrArg (fun z : K3 => z.im.re.im) h
  have h7 := congrArg (fun z : K3 => z.im.im.re) h
  have h8 := congrArg (fun z : K3 => z.im.im.im) h
  simp only [QuadraticAlgebra.re_zero, QuadraticAlgebra.im_zero] at h1 h2 h3 h4 h5 h6 h7 h8
  fin_cases a <;> fin_cases b <;> fin_cases c <;> assumption

end tower

open MvPolynomial Matrix


abbrev Fm := MvPolynomial (Fin 5) ℂ

def q0 : Fm := X 0 ^ 2 - (X 3 ^ 2 + X 4 ^ 2)
def q1 : Fm := X 1 ^ 2 - (X 3 ^ 2 + C 4 * X 4 ^ 2)
def q2 : Fm := X 2 ^ 2 - (X 3 ^ 2 + C 9 * X 4 ^ 2)

def FF : Fm := q0 ^ 2 + q1 ^ 2 + q2 ^ 2

def CC : Set (Fin 5 → ℂ) :=
  {x | x 0 ^ 2 = x 3 ^ 2 + x 4 ^ 2 ∧ x 1 ^ 2 = x 3 ^ 2 + 4 * x 4 ^ 2 ∧
    x 2 ^ 2 = x 3 ^ 2 + 9 * x 4 ^ 2}

def GG (x : Fin 5 → ℂ) : Matrix (Fin 3) (Fin 5) ℂ :=
  !![2 * x 0, 0, 0, -2 * x 3, -2 * x 4;
     0, 2 * x 1, 0, -2 * x 3, -8 * x 4;
     0, 0, 2 * x 2, -2 * x 3, -18 * x 4]

lemma pderiv_sq (i j : Fin 5) (p : Fm) :
    pderiv i (pderiv j (p ^ 2)) = 2 * (pderiv i p * pderiv j p + p * pderiv i (pderiv j p)) := by
  simp only [pow_two, pderiv_mul, map_add]
  ring

lemma hess_eq (x : Fin 5 → ℂ) (hx : x ∈ CC) :
    OMA.S_mo_324627.hessianAt FF x = (GG x)ᵀ * ((2 : ℂ) • GG x) := by
  obtain ⟨h0, h1, h2⟩ := hx
  have e0 : eval x q0 = 0 := by simp [q0]; linear_combination h0
  have e1 : eval x q1 = 0 := by simp [q1]; linear_combination h1
  have e2 : eval x q2 = 0 := by simp [q2]; linear_combination h2
  ext i j
  simp only [OMA.S_mo_324627.hessianAt, Matrix.of_apply, FF, map_add, pderiv_sq, map_mul,
    e0, e1, e2, zero_mul, add_zero]
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply, Fin.sum_univ_three]
  fin_cases i <;> fin_cases j <;> simp [GG, q0, q1, q2, pderiv_X] <;> ring

lemma rank_ge (A : Matrix (Fin 5) (Fin 5) ℂ) (f : Fin 3 → Fin 5)
    (h : (A.submatrix f f).det ≠ 0) : 3 ≤ A.rank := by
  have h1 := Matrix.rank_submatrix_le A f f
  have h2 : (A.submatrix f f).rank = 3 := by
    rw [Matrix.rank_of_isUnit _ ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr h))]
    simp
  omega

lemma zero_of (x : Fin 5 → ℂ) (hx : x ∈ CC) (h3 : x 3 ^ 2 = 0) (h4 : x 4 ^ 2 = 0) : x = 0 := by
  obtain ⟨h0, h1, h2⟩ := hx
  funext k
  fin_cases k
  · simpa using (show x 0 ^ 2 = 0 by rw [h0, h3, h4]; ring)
  · simpa using (show x 1 ^ 2 = 0 by rw [h1, h3, h4]; ring)
  · simpa using (show x 2 ^ 2 = 0 by rw [h2, h3, h4]; ring)
  · simpa using h3
  · simpa using h4

lemma hess_rank (x : Fin 5 → ℂ) (hx : x ∈ CC) (hne : x ≠ 0) :
    (OMA.S_mo_324627.hessianAt FF x).rank = 3 := by
  rw [hess_eq x hx]
  apply le_antisymm
  · exact (Matrix.rank_mul_le_right _ _).trans (Matrix.rank_le_height _)
  · have key : ∀ f : Fin 3 → Fin 5, ((GG x).submatrix id f).det ≠ 0 →
        3 ≤ ((GG x)ᵀ * ((2 : ℂ) • GG x)).rank := by
      intro f hf
      apply rank_ge
      have : ((GG x)ᵀ * ((2 : ℂ) • GG x)).submatrix f f =
          ((GG x).submatrix id f)ᵀ * ((2 : ℂ) • (GG x).submatrix id f) := by
        ext i j
        simp [Matrix.mul_apply, Finset.mul_sum, mul_left_comm]
      rw [this, Matrix.det_mul, Matrix.det_transpose, Matrix.det_smul]
      simp [hf]
    obtain ⟨h0, h1, h2⟩ := hx
    by_cases a0 : x 0 = 0
    · apply key ![1, 2, 3]
      have b3 : x 3 ≠ 0 := by
        intro h; apply hne; apply zero_of x ⟨h0, h1, h2⟩ (by simp [h])
        have : x 4 ^ 2 = 0 := by rw [a0, h] at h0; linear_combination -h0
        exact this
      have b1 : x 1 ≠ 0 := by
        intro h; apply b3
        have : x 3 ^ 2 = 0 := by rw [a0] at h0; rw [h] at h1; linear_combination (-4/3) * h0 + h1/3
        simpa using this
      have b2 : x 2 ≠ 0 := by
        intro h; apply b3
        have : x 3 ^ 2 = 0 := by rw [a0] at h0; rw [h] at h2; linear_combination (-9/8) * h0 + h2/8
        simpa using this
      simp [Matrix.det_fin_three, GG, a0, b1, b2, b3]
    by_cases a1 : x 1 = 0
    · apply key ![0, 2, 3]
      have b3 : x 3 ≠ 0 := by
        intro h; apply hne; apply zero_of x ⟨h0, h1, h2⟩ (by simp [h])
        have : x 4 ^ 2 = 0 := by rw [a1, h] at h1; linear_combination -h1/4
        exact this
      have b2 : x 2 ≠ 0 := by
        intro h; apply b3
        have : x 3 ^ 2 = 0 := by rw [a1] at h1; rw [h] at h2; linear_combination (-9/5) * h1 + (4/5) * h2
        simpa using this
      simp [Matrix.det_fin_three, GG, a0, b2, b3]
    by_cases a2 : x 2 = 0
    · apply key ![0, 1, 3]
      have b3 : x 3 ≠ 0 := by
        intro h; apply hne; apply zero_of x ⟨h0, h1, h2⟩ (by simp [h])
        have : x 4 ^ 2 = 0 := by rw [a2, h] at h2; linear_combination -h2/9
        exact this
      simp [Matrix.det_fin_three, GG, a0, a1, b3]
    · apply key ![0, 1, 2]
      simp [Matrix.det_fin_three, GG, a0, a1, a2]

def ι2 : Fin 2 → Fin 5 := ![3, 4]
def cc : Fin 3 → ℂ := ![1, 4, 9]
def ell (j : Fin 3) : MvPolynomial (Fin 2) ℂ := X 0 ^ 2 + C (cc j) * X 1 ^ 2

def NF (P : Fin 2 → Fin 2 → Fin 2 → MvPolynomial (Fin 2) ℂ) : Fm :=
  ∑ a : Fin 2, ∑ b : Fin 2, ∑ c : Fin 2,
    X 0 ^ (a : ℕ) * X 1 ^ (b : ℕ) * X 2 ^ (c : ℕ) * rename ι2 (P a b c)

def II : Ideal Fm := Ideal.span {q0, q1, q2}

lemma shift (P : Fin 2 → Fin 2 → Fin 2 → MvPolynomial (Fin 2) ℂ) (i : Fin 5) :
    ∃ P', NF P * X i - NF P' ∈ II := by
  fin_cases i
  · show ∃ P', NF P * X 0 - NF P' ∈ II
    refine ⟨fun a b c => if a = 0 then ell 0 * P 1 b c else P 0 b c, ?_⟩
    have : NF P * X 0 - NF (fun a b c => if a = 0 then ell 0 * P 1 b c else P 0 b c) =
        q0 * (∑ b : Fin 2, ∑ c : Fin 2, X 1 ^ (b : ℕ) * X 2 ^ (c : ℕ) * rename ι2 (P 1 b c)) := by
      simp [NF, Fin.sum_univ_two, q0, ell, ι2, cc]; ring
    rw [this]; exact Ideal.mul_mem_right _ _ (Ideal.subset_span (by simp))
  · show ∃ P', NF P * X 1 - NF P' ∈ II
    refine ⟨fun a b c => if b = 0 then ell 1 * P a 1 c else P a 0 c, ?_⟩
    have : NF P * X 1 - NF (fun a b c => if b = 0 then ell 1 * P a 1 c else P a 0 c) =
        q1 * (∑ a : Fin 2, ∑ c : Fin 2, X 0 ^ (a : ℕ) * X 2 ^ (c : ℕ) * rename ι2 (P a 1 c)) := by
      simp [NF, Fin.sum_univ_two, q1, ell, ι2, cc]; ring
    rw [this]; exact Ideal.mul_mem_right _ _ (Ideal.subset_span (by simp))
  · show ∃ P', NF P * X 2 - NF P' ∈ II
    refine ⟨fun a b c => if c = 0 then ell 2 * P a b 1 else P a b 0, ?_⟩
    have : NF P * X 2 - NF (fun a b c => if c = 0 then ell 2 * P a b 1 else P a b 0) =
        q2 * (∑ a : Fin 2, ∑ b : Fin 2, X 0 ^ (a : ℕ) * X 1 ^ (b : ℕ) * rename ι2 (P a b 1)) := by
      simp [NF, Fin.sum_univ_two, q2, ell, ι2, cc]; ring
    rw [this]; exact Ideal.mul_mem_right _ _ (Ideal.subset_span (by simp))
  · show ∃ P', NF P * X 3 - NF P' ∈ II
    refine ⟨fun a b c => X 0 * P a b c, ?_⟩
    have : NF P * X 3 - NF (fun a b c => X 0 * P a b c) = 0 := by
      simp [NF, Fin.sum_univ_two, ι2]; ring
    rw [this]; exact zero_mem _
  · show ∃ P', NF P * X 4 - NF P' ∈ II
    refine ⟨fun a b c => X 1 * P a b c, ?_⟩
    have : NF P * X 4 - NF (fun a b c => X 1 * P a b c) = 0 := by
      simp [NF, Fin.sum_univ_two, ι2]; ring
    rw [this]; exact zero_mem _

lemma nf_exists (f : Fm) : ∃ P, f - NF P ∈ II := by
  induction f using MvPolynomial.induction_on with
  | C a =>
    refine ⟨fun a' b c => if a' = 0 ∧ b = 0 ∧ c = 0 then C a else 0, ?_⟩
    have : NF (fun a' b c => if a' = 0 ∧ b = 0 ∧ c = 0 then C a else 0) = C a := by
      simp [NF, Fin.sum_univ_two]
    rw [this, sub_self]; exact zero_mem _
  | add p q hp hq =>
    obtain ⟨P, hP⟩ := hp
    obtain ⟨Q, hQ⟩ := hq
    refine ⟨P + Q, ?_⟩
    have : NF (P + Q) = NF P + NF Q := by
      simp [NF, Finset.sum_add_distrib, mul_add]
    rw [this]; convert add_mem hP hQ using 1; ring
  | mul_X p i hp =>
    obtain ⟨P, hP⟩ := hp
    obtain ⟨P', hP'⟩ := shift P i
    refine ⟨P', ?_⟩
    convert add_mem (Ideal.mul_mem_right (X i) _ hP) hP' using 1; ring

lemma evalNF (P : Fin 2 → Fin 2 → Fin 2 → MvPolynomial (Fin 2) ℂ) (x : Fin 5 → ℂ) :
    eval x (NF P) = ∑ a : Fin 2, ∑ b : Fin 2, ∑ c : Fin 2,
      x 0 ^ (a : ℕ) * x 1 ^ (b : ℕ) * x 2 ^ (c : ℕ) * eval ![x 3, x 4] (P a b c) := by
  have : x ∘ ι2 = ![x 3, x 4] := by funext k; fin_cases k <;> rfl
  simp [NF, eval_rename, this]

lemma vanish (P : Fin 2 → Fin 2 → Fin 2 → MvPolynomial (Fin 2) ℂ)
    (h : ∀ x ∈ CC, eval x (NF P) = 0) (a b c : Fin 2) : P a b c = 0 := by
  set D : MvPolynomial (Fin 2) ℂ := ell 0 * ell 1 * ell 2 with hDdef
  have hD : D ≠ 0 := by
    intro h0; have := congrArg (eval ![0, 1]) h0; simp [D, ell, cc] at this
  have key : D * P a b c = 0 := by
    apply MvPolynomial.funext; intro y
    simp only [map_mul, map_zero]
    by_cases hy : eval y D = 0
    · rw [hy, zero_mul]
    · obtain ⟨r0, hr0⟩ := IsAlgClosed.exists_pow_nat_eq (eval y (ell 0)) two_pos
      obtain ⟨r1, hr1⟩ := IsAlgClosed.exists_pow_nat_eq (eval y (ell 1)) two_pos
      obtain ⟨r2, hr2⟩ := IsAlgClosed.exists_pow_nat_eq (eval y (ell 2)) two_pos
      have hy' : eval y (ell 0) * eval y (ell 1) * eval y (ell 2) ≠ 0 := by
        simpa [D] using hy
      have n0 : r0 ≠ 0 := by rintro rfl; apply hy'; rw [← hr0]; ring
      have n1 : r1 ≠ 0 := by rintro rfl; apply hy'; rw [← hr1]; ring
      have n2 : r2 ≠ 0 := by rintro rfl; apply hy'; rw [← hr2]; ring
      have y01 : ![y 0, y 1] = y := by funext k; fin_cases k <;> rfl
      have E : ∀ s0 s1 s2 : ℂ, s0 ^ 2 = 1 → s1 ^ 2 = 1 → s2 ^ 2 = 1 →
          ∑ a : Fin 2, ∑ b : Fin 2, ∑ c : Fin 2,
            (s0 * r0) ^ (a : ℕ) * (s1 * r1) ^ (b : ℕ) * (s2 * r2) ^ (c : ℕ) *
              eval y (P a b c) = 0 := by
        intro s0 s1 s2 e0 e1 e2
        have hx : (![s0 * r0, s1 * r1, s2 * r2, y 0, y 1] : Fin 5 → ℂ) ∈ CC := by
          simp only [CC, Set.mem_setOf_eq]
          simp [mul_pow, e0, e1, e2, hr0, hr1, hr2, ell, cc]
        have := h _ hx
        rw [evalNF] at this
        simpa [y01] using this
      have goal : r0 ^ (a : ℕ) * r1 ^ (b : ℕ) * r2 ^ (c : ℕ) * eval y (P a b c) = 0 := by
        have hppp := E 1 1 1 (by norm_num) (by norm_num) (by norm_num)
        have hppm := E 1 1 (-1) (by norm_num) (by norm_num) (by norm_num)
        have hpmp := E 1 (-1) 1 (by norm_num) (by norm_num) (by norm_num)
        have hpmm := E 1 (-1) (-1) (by norm_num) (by norm_num) (by norm_num)
        have hmpp := E (-1) 1 1 (by norm_num) (by norm_num) (by norm_num)
        have hmpm := E (-1) 1 (-1) (by norm_num) (by norm_num) (by norm_num)
        have hmmp := E (-1) (-1) 1 (by norm_num) (by norm_num) (by norm_num)
        have hmmm := E (-1) (-1) (-1) (by norm_num) (by norm_num) (by norm_num)
        simp only [Fin.sum_univ_two, Fin.isValue, Fin.val_zero, Fin.val_one, pow_zero, pow_one] at hppp hppm hpmp hpmm hmpp hmpm hmmp hmmm
        fin_cases a <;> fin_cases b <;> fin_cases c <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, Fin.val_zero, Fin.val_one, pow_zero, pow_one, one_mul] at hppp ⊢
        · linear_combination (1/8 : ℂ) * (hppp + hppm + hpmp + hpmm + hmpp + hmpm + hmmp + hmmm)
        · linear_combination (1/8 : ℂ) * (hppp - hppm + hpmp - hpmm + hmpp - hmpm + hmmp - hmmm)
        · linear_combination (1/8 : ℂ) * (hppp + hppm - hpmp - hpmm + hmpp + hmpm - hmmp - hmmm)
        · linear_combination (1/8 : ℂ) * (hppp - hppm - hpmp + hpmm + hmpp - hmpm - hmmp + hmmm)
        · linear_combination (1/8 : ℂ) * (hppp + hppm + hpmp + hpmm - hmpp - hmpm - hmmp - hmmm)
        · linear_combination (1/8 : ℂ) * (hppp - hppm + hpmp - hpmm - hmpp + hmpm - hmmp + hmmm)
        · linear_combination (1/8 : ℂ) * (hppp + hppm - hpmp - hpmm - hmpp - hmpm + hmmp + hmmm)
        · linear_combination (1/8 : ℂ) * (hppp - hppm - hpmp + hpmm - hmpp + hmpm + hmmp - hmmm)
      rcases mul_eq_zero.1 goal with h1 | h1
      · exfalso; revert h1; simp [n0, n1, n2]
      · rw [h1, mul_zero]
  rcases mul_eq_zero.1 key with h1 | h1
  · exact absurd h1 hD
  · exact h1

@[simp] lemma rh4 {A B : Type*} [Semiring A] [Semiring B] (f : A →+* B) : f 4 = 4 := by
  rw [show (4 : A) = ((4 : ℕ) : A) by norm_num, map_natCast]; norm_num

@[simp] lemma rh9 {A B : Type*} [Semiring A] [Semiring B] (f : A →+* B) : f 9 = 9 := by
  rw [show (9 : A) = ((9 : ℕ) : A) by norm_num, map_natCast]; norm_num

def zz : K3 := algebraMap K0 K3 RatFunc.X

def gΨ : Fin 5 → Polynomial K3 :=
  ![Polynomial.C ρ0 * Polynomial.X, Polynomial.C ρ1 * Polynomial.X,
    Polynomial.C ρ2 * Polynomial.X, Polynomial.C zz * Polynomial.X, Polynomial.X]

def bΨ : ℂ →+* Polynomial K3 := Polynomial.C.comp ((algebraMap K0 K3).comp (algebraMap ℂ K0))

def Ψ : Fm →+* Polynomial K3 := eval₂Hom bΨ gΨ

lemma PPz (j : Fin 3) :
    algebraMap K0 K3 (PP j) = zz ^ 2 + (![1, 4, 9] : Fin 3 → K3) j := by
  fin_cases j <;> simp [PP, pp_eval, zz]

lemma Ψq0 : Ψ q0 = 0 := by
  have h0 : ρ0 ^ 2 = zz ^ 2 + 1 := by rw [ρ0sq, PPz]; simp
  have hC : Polynomial.C ρ0 ^ 2 = Polynomial.C zz ^ 2 + 1 := by
    rw [← Polynomial.C_pow, h0, Polynomial.C_add, Polynomial.C_pow, Polynomial.C_1]
  simp [Ψ, gΨ, q0, mul_pow]
  linear_combination Polynomial.X ^ 2 * hC

lemma Ψq1 : Ψ q1 = 0 := by
  have h0 : ρ1 ^ 2 = zz ^ 2 + 4 := by rw [ρ1sq, PPz]; simp
  have hC : Polynomial.C ρ1 ^ 2 = Polynomial.C zz ^ 2 + 4 := by
    rw [← Polynomial.C_pow, h0, Polynomial.C_add, Polynomial.C_pow]; simp
  simp [Ψ, gΨ, q1, mul_pow, bΨ]
  linear_combination Polynomial.X ^ 2 * hC

lemma Ψq2 : Ψ q2 = 0 := by
  have h0 : ρ2 ^ 2 = zz ^ 2 + 9 := by rw [ρ2sq, PPz]; simp
  have hC : Polynomial.C ρ2 ^ 2 = Polynomial.C zz ^ 2 + 9 := by
    rw [← Polynomial.C_pow, h0, Polynomial.C_add, Polynomial.C_pow]; simp
  simp [Ψ, gΨ, q2, mul_pow, bΨ]
  linear_combination Polynomial.X ^ 2 * hC

lemma II_le_ker : II ≤ RingHom.ker Ψ := by
  rw [II, Ideal.span_le]
  intro f hf
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hf
  rcases hf with rfl | rfl | rfl
  · exact Ψq0
  · exact Ψq1
  · exact Ψq2

lemma II_vanish (f : Fm) (hf : f ∈ II) (x : Fin 5 → ℂ) (hx : x ∈ CC) : eval x f = 0 := by
  obtain ⟨h0, h1, h2⟩ := hx
  have : II ≤ RingHom.ker (eval x) := by
    rw [II, Ideal.span_le]
    intro f hf
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hf
    rcases hf with rfl | rfl | rfl
    · simp [q0]; linear_combination h0
    · simp [q1]; linear_combination h1
    · simp [q2]; linear_combination h2
  exact this hf

def T0 : MvPolynomial (Fin 2) ℂ →+* Polynomial K0 :=
  eval₂Hom (Polynomial.C.comp (algebraMap ℂ K0)) ![Polynomial.C RatFunc.X * Polynomial.X, Polynomial.X]

def T00 : MvPolynomial (Fin 2) ℂ →+* Polynomial (Polynomial ℂ) :=
  eval₂Hom (Polynomial.C.comp Polynomial.C) ![Polynomial.C Polynomial.X * Polynomial.X, Polynomial.X]

lemma Ψren (Q : MvPolynomial (Fin 2) ℂ) :
    Ψ (rename ι2 Q) = Polynomial.map (algebraMap K0 K3) (T0 Q) := by
  rw [Ψ, coe_eval₂Hom, eval₂_rename, T0, coe_eval₂Hom, ← Polynomial.coe_mapRingHom,
    MvPolynomial.eval₂_comp_left]
  congr 1
  · exact RingHom.ext fun c => by simp [bΨ]
  · funext k; fin_cases k <;> simp [gΨ, ι2, zz]

lemma T0_eq (Q : MvPolynomial (Fin 2) ℂ) :
    T0 Q = Polynomial.map (algebraMap (Polynomial ℂ) K0) (T00 Q) := by
  rw [T0, coe_eval₂Hom, T00, coe_eval₂Hom, ← Polynomial.coe_mapRingHom,
    MvPolynomial.eval₂_comp_left]
  congr 1
  · exact RingHom.ext fun c => by simp [RatFunc.algebraMap_C]
  · funext k; fin_cases k <;> simp

lemma T00_eval (Q : MvPolynomial (Fin 2) ℂ) (a b : ℂ) :
    Polynomial.eval b (Polynomial.map (Polynomial.evalRingHom a) (T00 Q)) = eval ![a * b, b] Q := by
  have : Polynomial.eval b (Polynomial.map (Polynomial.evalRingHom a) (T00 Q)) =
      ((Polynomial.evalRingHom b).comp (Polynomial.mapRingHom (Polynomial.evalRingHom a)))
        (T00 Q) := rfl
  rw [this, T00, coe_eval₂Hom, MvPolynomial.eval₂_comp_left]
  show _ = eval₂ (RingHom.id ℂ) _ Q
  congr 1
  · exact RingHom.ext fun c => by
      simp only [RingHom.comp_apply, Polynomial.coe_mapRingHom, Polynomial.map_C,
        Polynomial.coe_evalRingHom, Polynomial.eval_C, RingHom.id_apply]
  · funext k; fin_cases k <;> simp <;> ring

lemma T0_inj (Q : MvPolynomial (Fin 2) ℂ) (h : T0 Q = 0) : Q = 0 := by
  rw [T0_eq] at h
  have h1 : T00 Q = 0 := by
    have := Polynomial.map_injective _ (RatFunc.algebraMap_injective ℂ)
    exact this (by rw [h, Polynomial.map_zero])
  have h2 : X 1 * Q = 0 := by
    apply MvPolynomial.funext
    intro y
    simp only [map_mul, eval_X, map_zero]
    by_cases hy : y 1 = 0
    · rw [hy, zero_mul]
    · have e := T00_eval Q (y 0 / y 1) (y 1)
      rw [h1, Polynomial.map_zero, Polynomial.eval_zero] at e
      have : (![y 0 / y 1 * y 1, y 1] : Fin 2 → ℂ) = y := by
        funext k; fin_cases k <;> simp [div_mul_cancel₀ _ hy]
      rw [this] at e
      rw [← e, mul_zero]
  rcases mul_eq_zero.1 h2 with h3 | h3
  · exact absurd h3 (X_ne_zero 1)
  · exact h3

lemma ΨX0 : Ψ (X 0) = Polynomial.C ρ0 * Polynomial.X := by
  rw [Ψ, eval₂Hom_X']; rfl
lemma ΨX1 : Ψ (X 1) = Polynomial.C ρ1 * Polynomial.X := by
  rw [Ψ, eval₂Hom_X']; rfl
lemma ΨX2 : Ψ (X 2) = Polynomial.C ρ2 * Polynomial.X := by
  rw [Ψ, eval₂Hom_X']; rfl

set_option maxHeartbeats 2000000 in
lemma Wlem (P : Fin 2 → Fin 2 → Fin 2 → MvPolynomial (Fin 2) ℂ) (hz : Ψ (NF P) = 0)
    (a b c : Fin 2) : P a b c = 0 := by
  have hs : Ψ (NF P) = ∑ a : Fin 2, ∑ b : Fin 2, ∑ c : Fin 2,
      Polynomial.C (ρ0 ^ (a : ℕ) * ρ1 ^ (b : ℕ) * ρ2 ^ (c : ℕ)) *
        Polynomial.map (algebraMap K0 K3)
          (Polynomial.X ^ ((a : ℕ) + b + c) * T0 (P a b c)) := by
    simp only [NF, map_sum, map_mul, map_pow, Ψren]
    refine Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl
      (fun b _ => Finset.sum_congr rfl (fun c _ => ?_)))
    simp only [ΨX0, ΨX1, ΨX2, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X,
      Polynomial.C_mul, Polynomial.C_pow, mul_pow, pow_add]
    ring
  have hc : ∀ n, ∀ a b c : Fin 2,
      (Polynomial.X ^ ((a : ℕ) + b + c) * T0 (P a b c)).coeff n = 0 := by
    intro n
    have := congrArg (fun p => Polynomial.coeff p n) (hs.symm.trans hz)
    simp only [Polynomial.finset_sum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_map,
      Polynomial.coeff_zero] at this
    exact indep _ this
  have h1 : Polynomial.X ^ ((a : ℕ) + b + c) * T0 (P a b c) = 0 :=
    Polynomial.ext (fun n => by rw [hc n a b c, Polynomial.coeff_zero])
  rcases mul_eq_zero.1 h1 with h2 | h2
  · exact absurd h2 (pow_ne_zero _ Polynomial.X_ne_zero)
  · exact T0_inj _ h2

lemma evalOn_apply (S : Set (Fin 5 → ℂ)) (f : Fm) (x : S) :
    OMA.S_mo_324627.evaluationOn S f x = eval x.1 f := by
  induction f using MvPolynomial.induction_on with
  | C a => simp [OMA.S_mo_324627.evaluationOn]
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => rw [map_mul, Pi.mul_apply, hp]; simp [OMA.S_mo_324627.evaluationOn]

lemma ker_eq : RingHom.ker (OMA.S_mo_324627.evaluationOn CC).toRingHom = RingHom.ker Ψ := by
  ext f
  rw [RingHom.mem_ker, RingHom.mem_ker]
  change OMA.S_mo_324627.evaluationOn CC f = 0 ↔ _
  obtain ⟨P, hP⟩ := nf_exists f
  constructor
  · intro hf
    have hv : ∀ x ∈ CC, eval x (NF P) = 0 := by
      intro x hx
      have h1 : eval x f = 0 := by
        have := congrFun hf ⟨x, hx⟩; rwa [evalOn_apply] at this
      have h2 : eval x (f - NF P) = 0 := II_vanish _ hP x hx
      rw [map_sub, h1] at h2; linear_combination -h2
    have h0 := vanish P hv
    have : NF P = 0 := by simp [NF, h0]
    rw [this, sub_zero] at hP
    exact II_le_ker hP
  · intro hf
    have hz : Ψ (NF P) = 0 := by
      have := II_le_ker hP; rw [RingHom.mem_ker, map_sub, hf] at this; linear_combination -this
    have h0 := Wlem P hz
    have : NF P = 0 := by simp [NF, h0]
    rw [this, sub_zero] at hP
    funext ⟨x, hx⟩; rw [evalOn_apply]; exact II_vanish _ hP x hx

lemma prime_ker : (RingHom.ker (OMA.S_mo_324627.evaluationOn CC).toRingHom).IsPrime := by
  rw [ker_eq]; exact RingHom.ker_isPrime Ψ

@[simp] lemma pd4 {n : ℕ} (i : Fin n) : pderiv i (4 : MvPolynomial (Fin n) ℂ) = 0 := by
  rw [← rh4 (C : ℂ →+* MvPolynomial (Fin n) ℂ), pderiv_C]

@[simp] lemma pd9 {n : ℕ} (i : Fin n) : pderiv i (9 : MvPolynomial (Fin n) ℂ) = 0 := by
  rw [← rh9 (C : ℂ →+* MvPolynomial (Fin n) ℂ), pderiv_C]

lemma evalF (x : Fin 5 → ℂ) : eval x FF =
    (x 0 ^ 2 - (x 3 ^ 2 + x 4 ^ 2)) ^ 2 + (x 1 ^ 2 - (x 3 ^ 2 + 4 * x 4 ^ 2)) ^ 2
      + (x 2 ^ 2 - (x 3 ^ 2 + 9 * x 4 ^ 2)) ^ 2 := by
  simp [FF, q0, q1, q2]

lemma evalD (x : Fin 5 → ℂ) (i : Fin 5) : eval x (pderiv i FF) =
    ![4 * x 0 * (x 0 ^ 2 - (x 3 ^ 2 + x 4 ^ 2)),
      4 * x 1 * (x 1 ^ 2 - (x 3 ^ 2 + 4 * x 4 ^ 2)),
      4 * x 2 * (x 2 ^ 2 - (x 3 ^ 2 + 9 * x 4 ^ 2)),
      -4 * x 3 * ((x 0 ^ 2 - (x 3 ^ 2 + x 4 ^ 2)) + (x 1 ^ 2 - (x 3 ^ 2 + 4 * x 4 ^ 2))
        + (x 2 ^ 2 - (x 3 ^ 2 + 9 * x 4 ^ 2))),
      -4 * x 4 * ((x 0 ^ 2 - (x 3 ^ 2 + x 4 ^ 2)) + 4 * (x 1 ^ 2 - (x 3 ^ 2 + 4 * x 4 ^ 2))
        + 9 * (x 2 ^ 2 - (x 3 ^ 2 + 9 * x 4 ^ 2)))] i := by
  fin_cases i <;> simp [FF, q0, q1, q2, pderiv_X] <;> ring

@[simp] lemma rh2 {A B : Type*} [Semiring A] [Semiring B] (f : A →+* B) : f 2 = 2 := by
  rw [show (2 : A) = ((2 : ℕ) : A) by norm_num, map_natCast]; norm_num

lemma key (a b c d e : ℂ) (h0 : a * (a ^ 2 - (d ^ 2 + e ^ 2)) = 0)
    (h1 : b * (b ^ 2 - (d ^ 2 + 4 * e ^ 2)) = 0) (h2 : c * (c ^ 2 - (d ^ 2 + 9 * e ^ 2)) = 0)
    (h3 : d * ((a ^ 2 - (d ^ 2 + e ^ 2)) + (b ^ 2 - (d ^ 2 + 4 * e ^ 2))
        + (c ^ 2 - (d ^ 2 + 9 * e ^ 2))) = 0)
    (h4 : e * ((a ^ 2 - (d ^ 2 + e ^ 2)) + 4 * (b ^ 2 - (d ^ 2 + 4 * e ^ 2))
        + 9 * (c ^ 2 - (d ^ 2 + 9 * e ^ 2))) = 0) :
    a ^ 2 - (d ^ 2 + e ^ 2) = 0 ∧ b ^ 2 - (d ^ 2 + 4 * e ^ 2) = 0 ∧
      c ^ 2 - (d ^ 2 + 9 * e ^ 2) = 0 := by
  rcases mul_eq_zero.1 h0 with h0 | h0 <;> rcases mul_eq_zero.1 h1 with h1 | h1 <;>
  rcases mul_eq_zero.1 h2 with h2 | h2 <;> rcases mul_eq_zero.1 h3 with h3 | h3 <;>
  rcases mul_eq_zero.1 h4 with h4 | h4
  · refine ⟨?_, ?_, ?_⟩
    · linear_combination (1) * a * h0 + (-1) * d * h3 + (-1) * e * h4
    · linear_combination (1) * b * h1 + (-1) * d * h3 + (-4) * e * h4
    · linear_combination (1) * c * h2 + (-1) * d * h3 + (-9) * e * h4
  · refine ⟨?_, ?_, ?_⟩
    · linear_combination (97/98) * a * h0 + (-2/49) * b * h1 + (-9/98) * c * h2 + (-6/7) * d * h3 + (1/98) * h4
    · linear_combination (-2/49) * a * h0 + (41/49) * b * h1 + (-18/49) * c * h2 + (-3/7) * d * h3 + (2/49) * h4
    · linear_combination (-9/98) * a * h0 + (-18/49) * b * h1 + (17/98) * c * h2 + (2/7) * d * h3 + (9/98) * h4
  · refine ⟨?_, ?_, ?_⟩
    · linear_combination (2/3) * a * h0 + (-1/3) * b * h1 + (-1/3) * c * h2 + (1/3) * h3 + (11/3) * e * h4
    · linear_combination (-1/3) * a * h0 + (2/3) * b * h1 + (-1/3) * c * h2 + (1/3) * h3 + (2/3) * e * h4
    · linear_combination (-1/3) * a * h0 + (-1/3) * b * h1 + (2/3) * c * h2 + (1/3) * h3 + (-13/3) * e * h4
  · refine ⟨?_, ?_, ?_⟩
    · linear_combination (25/98) * a * h0 + (-20/49) * b * h1 + (15/98) * c * h2 + (6/7) * h3 + (-11/98) * h4
    · linear_combination (-20/49) * a * h0 + (32/49) * b * h1 + (-12/49) * c * h2 + (3/7) * h3 + (-1/49) * h4
    · linear_combination (15/98) * a * h0 + (-12/49) * b * h1 + (9/98) * c * h2 + (-2/7) * h3 + (13/98) * h4
  · refine ⟨?_, ?_, ?_⟩
    · linear_combination (1) * a * h0 + (-1) * d * h3 + (-1) * e * h4
    · linear_combination (1) * b * h1 + (-1) * d * h3 + (-4) * e * h4
    · linear_combination (1) * h2
  · refine ⟨?_, ?_, ?_⟩
    · linear_combination (16/17) * a * h0 + (-4/17) * b * h1 + (-9/17) * h2 + (-12/17) * d * h3 + (1/17) * h4
    · linear_combination (-4/17) * a * h0 + (1/17) * b * h1 + (-36/17) * h2 + (3/17) * d * h3 + (4/17) * h4
    · linear_combination (1) * h2
  · refine ⟨?_, ?_, ?_⟩
    · linear_combination (1/2) * a * h0 + (-1/2) * b * h1 + (-1/2) * h2 + (1/2) * h3 + (3/2) * e * h4
    · linear_combination (-1/2) * a * h0 + (1/2) * b * h1 + (-1/2) * h2 + (1/2) * h3 + (-3/2) * e * h4
    · linear_combination (1) * h2
  · refine ⟨?_, ?_, ?_⟩
    · linear_combination (5/3) * h2 + (4/3) * h3 + (-1/3) * h4
    · linear_combination (-8/3) * h2 + (-1/3) * h3 + (1/3) * h4
    · linear_combination (1) * h2
  · refine ⟨?_, ?_, ?_⟩
    · linear_combination (1) * a * h0 + (-1) * d * h3 + (-1) * e * h4
    · linear_combination (1) * h1
    · linear_combination (1) * c * h2 + (-1) * d * h3 + (-9) * e * h4
  · refine ⟨?_, ?_, ?_⟩
    · linear_combination (81/82) * a * h0 + (-2/41) * h1 + (-9/82) * c * h2 + (-36/41) * d * h3 + (1/82) * h4
    · linear_combination (1) * h1
    · linear_combination (-9/82) * a * h0 + (-18/41) * h1 + (1/82) * c * h2 + (4/41) * d * h3 + (9/82) * h4
  · refine ⟨?_, ?_, ?_⟩
    · linear_combination (1/2) * a * h0 + (-1/2) * h1 + (-1/2) * c * h2 + (1/2) * h3 + (4) * e * h4
    · linear_combination (1) * h1
    · linear_combination (-1/2) * a * h0 + (-1/2) * h1 + (1/2) * c * h2 + (1/2) * h3 + (-4) * e * h4
  · refine ⟨?_, ?_, ?_⟩
    · linear_combination (-5/8) * h1 + (9/8) * h3 + (-1/8) * h4
    · linear_combination (1) * h1
    · linear_combination (-3/8) * h1 + (-1/8) * h3 + (1/8) * h4
  · refine ⟨?_, ?_, ?_⟩
    · linear_combination (1) * a * h0 + (-1) * d * h3 + (-1) * e * h4
    · linear_combination (1) * h1
    · linear_combination (1) * h2
  · refine ⟨?_, ?_, ?_⟩
    · linear_combination (-4) * h1 + (-9) * h2 + (1) * h4
    · linear_combination (1) * h1
    · linear_combination (1) * h2
  · refine ⟨?_, ?_, ?_⟩
    · linear_combination (-1) * h1 + (-1) * h2 + (1) * h3
    · linear_combination (1) * h1
    · linear_combination (1) * h2
  · refine ⟨?_, ?_, ?_⟩
    · linear_combination (-1) * h1 + (-1) * h2 + (1) * h3
    · linear_combination (1) * h1
    · linear_combination (1) * h2
  · refine ⟨?_, ?_, ?_⟩
    · linear_combination (1) * h0
    · linear_combination (1) * b * h1 + (-1) * d * h3 + (-4) * e * h4
    · linear_combination (1) * c * h2 + (-1) * d * h3 + (-9) * e * h4
  · refine ⟨?_, ?_, ?_⟩
    · linear_combination (1) * h0
    · linear_combination (-4/97) * h0 + (81/97) * b * h1 + (-36/97) * c * h2 + (-45/97) * d * h3 + (4/97) * h4
    · linear_combination (-9/97) * h0 + (-36/97) * b * h1 + (16/97) * c * h2 + (20/97) * d * h3 + (9/97) * h4
  · refine ⟨?_, ?_, ?_⟩
    · linear_combination (1) * h0
    · linear_combination (-1/2) * h0 + (1/2) * b * h1 + (-1/2) * c * h2 + (1/2) * h3 + (5/2) * e * h4
    · linear_combination (-1/2) * h0 + (-1/2) * b * h1 + (1/2) * c * h2 + (1/2) * h3 + (-5/2) * e * h4
  · refine ⟨?_, ?_, ?_⟩
    · linear_combination (1) * h0
    · linear_combination (-8/5) * h0 + (9/5) * h3 + (-1/5) * h4
    · linear_combination (3/5) * h0 + (-4/5) * h3 + (1/5) * h4
  · refine ⟨?_, ?_, ?_⟩
    · linear_combination (1) * h0
    · linear_combination (1) * b * h1 + (-1) * d * h3 + (-4) * e * h4
    · linear_combination (1) * h2
  · refine ⟨?_, ?_, ?_⟩
    · linear_combination (1) * h0
    · linear_combination (-1/4) * h0 + (-9/4) * h2 + (1/4) * h4
    · linear_combination (1) * h2
  · refine ⟨?_, ?_, ?_⟩
    · linear_combination (1) * h0
    · linear_combination (-1) * h0 + (-1) * h2 + (1) * h3
    · linear_combination (1) * h2
  · refine ⟨?_, ?_, ?_⟩
    · linear_combination (1) * h0
    · linear_combination (-1) * h0 + (-1) * h2 + (1) * h3
    · linear_combination (1) * h2
  · refine ⟨?_, ?_, ?_⟩
    · linear_combination (1) * h0
    · linear_combination (1) * h1
    · linear_combination (1) * c * h2 + (-1) * d * h3 + (-9) * e * h4
  · refine ⟨?_, ?_, ?_⟩
    · linear_combination (1) * h0
    · linear_combination (1) * h1
    · linear_combination (-1/9) * h0 + (-4/9) * h1 + (1/9) * h4
  · refine ⟨?_, ?_, ?_⟩
    · linear_combination (1) * h0
    · linear_combination (1) * h1
    · linear_combination (-1) * h0 + (-1) * h1 + (1) * h3
  · refine ⟨?_, ?_, ?_⟩
    · linear_combination (1) * h0
    · linear_combination (1) * h1
    · linear_combination (-1) * h0 + (-1) * h1 + (1) * h3
  · refine ⟨?_, ?_, ?_⟩
    · linear_combination (1) * h0
    · linear_combination (1) * h1
    · linear_combination (1) * h2
  · refine ⟨?_, ?_, ?_⟩
    · linear_combination (1) * h0
    · linear_combination (1) * h1
    · linear_combination (1) * h2
  · refine ⟨?_, ?_, ?_⟩
    · linear_combination (1) * h0
    · linear_combination (1) * h1
    · linear_combination (1) * h2
  · refine ⟨?_, ?_, ?_⟩
    · linear_combination (1) * h0
    · linear_combination (1) * h1
    · linear_combination (1) * h2


lemma sing_eq : OMA.S_mo_324627.singularCone FF = CC := by
  ext x
  simp only [OMA.S_mo_324627.singularCone, Set.mem_setOf_eq]
  constructor
  · rintro ⟨_, hd⟩
    have h0 := hd 0
    have h1 := hd 1
    have h2 := hd 2
    have h3 := hd 3
    have h4 := hd 4
    rw [evalD] at h0 h1 h2 h3 h4
    simp only [Fin.isValue, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1 h2 h3 h4
    obtain ⟨e0, e1, e2⟩ := key (x 0) (x 1) (x 2) (x 3) (x 4) (by linear_combination h0 / 4)
      (by linear_combination h1 / 4) (by linear_combination h2 / 4)
      (by linear_combination h3 / (-4)) (by linear_combination h4 / (-4))
    exact ⟨by linear_combination e0, by linear_combination e1, by linear_combination e2⟩
  · rintro ⟨h0, h1, h2⟩
    refine ⟨?_, fun i => ?_⟩
    · rw [evalF, h0, h1, h2]; ring
    · rw [evalD]
      fin_cases i <;> simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
        Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one]
      · linear_combination 4 * x 0 * h0
      · linear_combination 4 * x 1 * h1
      · linear_combination 4 * x 2 * h2
      · linear_combination (-4 * x 3) * (h0 + h1 + h2)
      · linear_combination (-4 * x 4) * (h0 + 4 * h1 + 9 * h2)

lemma homq (j : Fin 5) (c : ℂ) (i : Fin 5) :
    (X i ^ 2 - (X 3 ^ 2 + C c * X 4 ^ 2) : Fm).IsHomogeneous 2 := by
  have hx : ∀ k : Fin 5, (X k ^ 2 : Fm).IsHomogeneous 2 := fun k => (isHomogeneous_X ℂ k).pow 2
  exact (hx i).sub ((hx 3).add ((hx 4).C_mul c))

lemma homF : FF.IsHomogeneous 4 := by
  have e0 : q0 = X 0 ^ 2 - (X 3 ^ 2 + C 1 * X 4 ^ 2) := by simp [q0]
  have h0 : q0.IsHomogeneous 2 := by rw [e0]; exact homq 0 1 0
  have h1 : q1.IsHomogeneous 2 := homq 0 4 1
  have h2 : q2.IsHomogeneous 2 := homq 0 9 2
  exact ((h0.pow 2).add (h1.pow 2)).add (h2.pow 2)

def L0 : MvPolynomial (Fin 4) ℂ := X 2 ^ 2 + X 3 ^ 2
def R1 : MvPolynomial (Fin 4) ℂ := X 0 ^ 2 - (X 2 ^ 2 + C 4 * X 3 ^ 2)
def R2 : MvPolynomial (Fin 4) ℂ := X 1 ^ 2 - (X 2 ^ 2 + C 9 * X 3 ^ 2)
def a0 : MvPolynomial (Fin 4) ℂ := L0 ^ 2 + R1 ^ 2 + R2 ^ 2

def GE : Polynomial (MvPolynomial (Fin 4) ℂ) :=
  Polynomial.X ^ 4 - Polynomial.C (2 * L0) * Polynomial.X ^ 2 + Polynomial.C a0

lemma fse : finSuccEquiv ℂ 4 FF = GE := by
  have e0 : finSuccEquiv ℂ 4 (X 0) = Polynomial.X := finSuccEquiv_X_zero
  have e1 : finSuccEquiv ℂ 4 (X 1) = Polynomial.C (X 0) := finSuccEquiv_X_succ (j := 0)
  have e2 : finSuccEquiv ℂ 4 (X 2) = Polynomial.C (X 1) := finSuccEquiv_X_succ (j := 1)
  have e3 : finSuccEquiv ℂ 4 (X 3) = Polynomial.C (X 2) := finSuccEquiv_X_succ (j := 2)
  have e4 : finSuccEquiv ℂ 4 (X 4) = Polynomial.C (X 3) := finSuccEquiv_X_succ (j := 3)
  have eC : ∀ c : ℂ, finSuccEquiv ℂ 4 (C c) = Polynomial.C (C c) := fun c =>
    (finSuccEquiv ℂ 4).commutes c
  simp only [FF, q0, q1, q2, map_add, map_sub, map_pow, map_mul, e0, e1, e2, e3, e4, eC]
  simp only [GE, a0, L0, R1, R2, Polynomial.C_add, Polynomial.C_mul, Polynomial.C_pow,
    Polynomial.C_sub, rh2]
  ring

def ptE : Fin 4 → ℂ := ![-2 + Complex.I, 2, Complex.I, 1]

lemma sq_mem (f : MvPolynomial (Fin 4) ℂ) (hf : f ∈ (RingHom.ker (eval ptE)) ^ 2) :
    eval ptE (pderiv 1 f) = 0 := by
  rw [pow_two] at hf
  refine Submodule.mul_induction_on hf ?_ ?_
  · intro a ha b hb
    rw [RingHom.mem_ker] at ha hb
    simp [pderiv_mul, ha, hb]
  · intro x y hx hy
    simp [hx, hy]

lemma GE_monic : GE.Monic := by
  unfold GE; monicity!

lemma GE_deg : GE.natDegree = 4 := by
  unfold GE; compute_degree!

lemma evL0 : eval ptE L0 = 0 := by simp [L0, ptE]

lemma eva0 : eval ptE a0 = 0 := by
  simp [a0, L0, R1, R2, ptE, Complex.ext_iff, pow_two]; norm_num

lemma evd : eval ptE (pderiv 1 a0) ≠ 0 := by
  simp [a0, L0, R1, R2, ptE, pderiv_X, Complex.ext_iff, pow_two]; norm_num

lemma GE_irr : Irreducible GE := by
  have hP : (RingHom.ker (eval ptE)).IsPrime := RingHom.ker_isPrime _
  refine Polynomial.IsEisensteinAt.irreducible ?_ hP GE_monic.isPrimitive (by rw [GE_deg]; norm_num)
  have hI : Complex.I ^ 2 = -1 := Complex.I_sq
  refine ⟨?_, ?_, ?_⟩
  · rw [GE_monic.leadingCoeff, RingHom.mem_ker]; simp
  · intro n hn
    rw [GE_deg] at hn
    rw [RingHom.mem_ker]
    interval_cases n
    all_goals simp only [GE, Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_X_pow,
      Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_C]
    all_goals norm_num
    all_goals first | exact eva0 | exact evL0 | (rw [evL0]; ring) | skip
  · intro h
    have h' : GE.coeff 0 = a0 := by
      simp only [GE, Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_X_pow,
        Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_C]
      norm_num
    rw [h'] at h
    exact evd (sq_mem _ h)

lemma irrF : Irreducible FF := by
  have := GE_irr
  rw [← fse] at this
  exact (MulEquiv.irreducible_iff (f := (finSuccEquiv ℂ 4).toRingEquiv.toMulEquiv)).1 this

def wt (t : Fin 2 × Fin 2 × Fin 2) : ℕ := (t.1 : ℕ) + t.2.1 + t.2.2

abbrev TT (m : ℕ) := Σ t : Fin 2 × Fin 2 × Fin 2, Fin (m - wt t + 1)

def BB (m : ℕ) : TT m → (CC → ℂ) := fun i x =>
  x.1 0 ^ (i.1.1 : ℕ) * x.1 1 ^ (i.1.2.1 : ℕ) * x.1 2 ^ (i.1.2.2 : ℕ) * x.1 3 ^ (i.2 : ℕ) *
    x.1 4 ^ (m - wt i.1 - i.2)

def mon5 (a b c u v : ℕ) : CC → ℂ := fun x =>
  x.1 0 ^ a * x.1 1 ^ b * x.1 2 ^ c * x.1 3 ^ u * x.1 4 ^ v

lemma red (m : ℕ) (n : ℕ) : ∀ a b c u v : ℕ, a + b + c ≤ n → a + b + c + u + v = m →
    mon5 a b c u v ∈ Submodule.span ℂ (Set.range (BB m)) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro a b c u v hn hs
  by_cases ha : 2 ≤ a
  · obtain ⟨k, rfl⟩ : ∃ k, a = k + 2 := ⟨a - 2, by omega⟩
    have e : mon5 (k + 2) b c u v = mon5 k b c (u + 2) v + mon5 k b c u (v + 2) := by
      funext x; obtain ⟨h0, h1, h2⟩ := x.2
      simp only [mon5, Pi.add_apply]; rw [pow_add, h0]; ring
    rw [e]
    exact add_mem (ih (k + b + c) (by omega) _ _ _ _ _ le_rfl (by omega))
      (ih (k + b + c) (by omega) _ _ _ _ _ le_rfl (by omega))
  by_cases hb : 2 ≤ b
  · obtain ⟨k, rfl⟩ : ∃ k, b = k + 2 := ⟨b - 2, by omega⟩
    have e : mon5 a (k + 2) c u v = mon5 a k c (u + 2) v + (4 : ℂ) • mon5 a k c u (v + 2) := by
      funext x; obtain ⟨h0, h1, h2⟩ := x.2
      simp only [mon5, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; rw [pow_add, h1]; ring
    rw [e]
    exact add_mem (ih (a + k + c) (by omega) _ _ _ _ _ le_rfl (by omega))
      (Submodule.smul_mem _ _ (ih (a + k + c) (by omega) _ _ _ _ _ le_rfl (by omega)))
  by_cases hc : 2 ≤ c
  · obtain ⟨k, rfl⟩ : ∃ k, c = k + 2 := ⟨c - 2, by omega⟩
    have e : mon5 a b (k + 2) u v = mon5 a b k (u + 2) v + (9 : ℂ) • mon5 a b k u (v + 2) := by
      funext x; obtain ⟨h0, h1, h2⟩ := x.2
      simp only [mon5, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; rw [pow_add, h2]; ring
    rw [e]
    exact add_mem (ih (a + b + k) (by omega) _ _ _ _ _ le_rfl (by omega))
      (Submodule.smul_mem _ _ (ih (a + b + k) (by omega) _ _ _ _ _ le_rfl (by omega)))
  have ha' : a < 2 := by omega
  have hb' : b < 2 := by omega
  have hc' : c < 2 := by omega
  have hu' : u < m - (a + b + c) + 1 := by omega
  have hv : v = m - (a + b + c) - u := by omega
  rw [hv]
  apply Submodule.subset_span
  exact ⟨⟨(⟨a, ha'⟩, ⟨b, hb'⟩, ⟨c, hc'⟩), ⟨u, hu'⟩⟩, rfl⟩

lemma evOn_mono (d : Fin 5 →₀ ℕ) (r : ℂ) :
    OMA.S_mo_324627.evaluationOn CC (monomial d r) = r • mon5 (d 0) (d 1) (d 2) (d 3) (d 4) := by
  funext x
  rw [evalOn_apply]
  simp [eval_monomial, Finsupp.prod_fintype, Fin.prod_univ_five, mon5]

lemma range_eq (m : ℕ) (hm : 3 ≤ m) :
    LinearMap.range ((OMA.S_mo_324627.evaluationOn CC).toLinearMap ∘ₗ
      (homogeneousSubmodule (Fin 5) ℂ m).subtype) = Submodule.span ℂ (Set.range (BB m)) := by
  apply le_antisymm
  · rintro _ ⟨⟨f, hf⟩, rfl⟩
    simp only [LinearMap.comp_apply, Submodule.subtype_apply, AlgHom.toLinearMap_apply]
    rw [← f.support_sum_monomial_coeff, map_sum]
    refine Submodule.sum_mem _ (fun d hd => ?_)
    have hdeg : d.degree = m := by
      have := hf (mem_support_iff.1 hd)
      rw [Finsupp.degree_eq_weight_one]; exact this
    rw [evOn_mono]
    refine Submodule.smul_mem _ _ (red m _ _ _ _ _ _ le_rfl ?_)
    rw [Finsupp.degree_eq_sum, Fin.sum_univ_five] at hdeg
    omega
  · rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    have h1 : (i.1.1 : ℕ) < 2 := i.1.1.isLt
    have h2 : (i.1.2.1 : ℕ) < 2 := i.1.2.1.isLt
    have h3 : (i.1.2.2 : ℕ) < 2 := i.1.2.2.isLt
    have h4 : (i.2 : ℕ) < m - wt i.1 + 1 := i.2.isLt
    have hx : ∀ (k : Fin 5) (e : ℕ), (X k ^ e : Fm).IsHomogeneous e := fun k e => by
      simpa using (isHomogeneous_X ℂ k).pow e
    have hH := ((((hx 0 (i.1.1 : ℕ)).mul (hx 1 (i.1.2.1 : ℕ))).mul (hx 2 (i.1.2.2 : ℕ))).mul
      (hx 3 (i.2 : ℕ))).mul (hx 4 (m - wt i.1 - i.2))
    rw [show (i.1.1 : ℕ) + i.1.2.1 + i.1.2.2 + i.2 + (m - wt i.1 - i.2) = m by
      simp only [wt] at h4 ⊢; omega] at hH
    refine ⟨⟨_, hH⟩, ?_⟩
    funext x
    simp only [LinearMap.comp_apply, Submodule.subtype_apply, AlgHom.toLinearMap_apply]
    rw [evalOn_apply]
    simp [BB]

lemma mono2 (u v : ℕ) (r : ℂ) :
    C r * (X 0 : MvPolynomial (Fin 2) ℂ) ^ u * X 1 ^ v =
      monomial (Finsupp.single 0 u + Finsupp.single 1 v) r := by
  rw [X_pow_eq_monomial, X_pow_eq_monomial, mul_assoc, monomial_mul, C_mul_monomial, one_mul,
    mul_one]

lemma lin_ind (m : ℕ) : LinearIndependent ℂ (BB m) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg i
  let P : Fin 2 → Fin 2 → Fin 2 → MvPolynomial (Fin 2) ℂ := fun a b c =>
    ∑ u : Fin (m - wt (a, b, c) + 1),
      C (g ⟨(a, b, c), u⟩) * X 0 ^ (u : ℕ) * X 1 ^ (m - wt (a, b, c) - u)
  have hP : ∀ x ∈ CC, eval x (NF P) = 0 := by
    intro x hx
    have := congrFun hg ⟨x, hx⟩
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at this
    rw [evalNF, ← this, Fintype.sum_sigma, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl (fun a _ => ?_)
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl (fun b _ => Finset.sum_congr rfl (fun c _ => ?_))
    simp only [P, map_sum, map_mul, map_pow, eval_C, eval_X, Finset.mul_sum, BB]
    refine Finset.sum_congr rfl (fun u _ => ?_)
    simp
    ring
  have h0 := vanish P hP
  obtain ⟨⟨a, b, c⟩, u⟩ := i
  have hz := congrArg (coeff (Finsupp.single 0 (u : ℕ) + Finsupp.single 1 (m - wt (a, b, c) - u)))
    (h0 a b c)
  simp only [P, mono2, coeff_sum, coeff_monomial, coeff_zero] at hz
  rw [Finset.sum_eq_single u] at hz
  · simpa using hz
  · intro u' _ hne
    rw [if_neg]
    intro heq
    apply hne
    have := congrArg (fun f => f 0) heq
    simp at this
    exact Fin.ext this
  · intro h; exact absurd (Finset.mem_univ u) h

lemma card_TT (m : ℕ) (hm : 3 ≤ m) : Fintype.card (TT m) = 8 * m - 4 := by
  rw [Fintype.card_sigma]
  simp only [Fintype.card_fin]
  simp [Fintype.sum_prod_type, Fin.sum_univ_two, wt]
  omega

lemma hilb (m : ℕ) (hm : 3 ≤ m) : OMA.S_mo_324627.hilbertFunction CC m = 8 * m - 4 := by
  unfold OMA.S_mo_324627.hilbertFunction
  rw [range_eq m hm, finrank_span_eq_card (lin_ind m), card_TT m hm]

end

end OMA.P324627

theorem OMA.solution : type_of% @OMA.S_mo_324627.main := by
  refine ⟨4, OMA.P324627.FF, Or.inr rfl, OMA.P324627.homF, OMA.P324627.irrF, ?_⟩
  dsimp only
  rw [OMA.P324627.sing_eq]
  refine ⟨OMA.P324627.prime_ker, fun x hx hne => OMA.P324627.hess_rank x hx hne, 8, 5, 3,
    by norm_num, by norm_num, fun m hm => ?_⟩
  rw [OMA.P324627.hilb m hm]
  omega
