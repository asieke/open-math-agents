import OMAStatements.S_mo_50940

/-!
Disproof: for a = 0, b = 1, c = 3 the curves branchModel 0 1 3 t are quadratic twists
with c4 = 112 t^2 and c6 = 640 t^3. An isomorphism between the models for t and s forces
t / s to be a rational square, so the primes give infinitely many distinct classes.
-/

namespace OMA.S_mo_50940.Aux

lemma c4_eq (t : ℚˣ) : (branchModel 0 1 3 t).c₄ = 112 * (t : ℚ) ^ 2 := by
  simp only [branchModel, WeierstrassCurve.c₄, WeierstrassCurve.b₂, WeierstrassCurve.b₄]; ring

lemma c6_eq (t : ℚˣ) : (branchModel 0 1 3 t).c₆ = 640 * (t : ℚ) ^ 3 := by
  simp only [branchModel, WeierstrassCurve.c₆, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆]; ring

lemma Δ_eq (t : ℚˣ) : (branchModel 0 1 3 t).Δ = 576 * (t : ℚ) ^ 6 := by
  simp only [branchModel, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, WeierstrassCurve.b₈]; ring

lemma isElliptic (t : ℚˣ) : (branchModel 0 1 3 t).IsElliptic := by
  constructor
  rw [Δ_eq]
  exact isUnit_iff_ne_zero.mpr (mul_ne_zero (by norm_num) (pow_ne_zero _ t.ne_zero))

def primeUnit (p : ℕ) (hp : p.Prime) : ℚˣ :=
  Units.mk0 (p : ℚ) (by exact_mod_cast hp.ne_zero)

lemma ratio_square {t s : ℚˣ}
    (h : curveClass (branchModel 0 1 3 t) = curveClass (branchModel 0 1 3 s)) :
    ∃ w : ℚ, (t : ℚ) = w ^ 2 * s := by
  have h' := Quotient.exact h
  obtain ⟨C, hC⟩ := (MulAction.orbitRel_apply).mp h'
  have h4 := congrArg WeierstrassCurve.c₄ hC
  have h6 := congrArg WeierstrassCurve.c₆ hC
  simp only at h4 h6
  rw [WeierstrassCurve.variableChange_c₄, c4_eq, c4_eq] at h4
  rw [WeierstrassCurve.variableChange_c₆, c6_eq, c6_eq] at h6
  refine ⟨((C.u⁻¹ : ℚˣ) : ℚ), ?_⟩
  set v : ℚ := ((C.u⁻¹ : ℚˣ) : ℚ)
  have hs : (s : ℚ) ≠ 0 := s.ne_zero
  have hv : v ^ 4 * s ^ 2 = t ^ 2 := by push_cast [v] at h4 ⊢; linarith
  have hv6 : v ^ 6 * s ^ 3 = t ^ 3 := by push_cast [v] at h6 ⊢; linarith
  have : (t : ℚ) ^ 2 * (t - v ^ 2 * s) = 0 := by
    linear_combination (v ^ 2 * s) * hv - hv6
  rcases mul_eq_zero.mp this with h0 | h0
  · exact absurd (pow_eq_zero_iff (by norm_num) |>.mp h0) t.ne_zero
  · linarith

lemma prime_inj {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (w : ℚ)
    (h : (q : ℚ) = w ^ 2 * p) : q = p := by
  by_contra hne
  have := Fact.mk hp
  have hw : w ≠ 0 := by
    rintro rfl
    simp at h
    exact hq.ne_zero h
  have h1 := congrArg (padicValRat p) h
  rw [padicValRat.mul (pow_ne_zero _ hw) (by exact_mod_cast hp.ne_zero), padicValRat.pow,
    padicValRat.self hp.one_lt, padicValRat.of_nat] at h1
  have : padicValNat p q = 0 := by
    rw [padicValNat.eq_zero_iff]
    right; right
    intro hd
    exact hne ((Nat.prime_dvd_prime_iff_eq hp hq).mp hd).symm
  rw [this] at h1
  push_cast at h1
  omega

end OMA.S_mo_50940.Aux

open OMA.S_mo_50940 OMA.S_mo_50940.Aux

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_50940.main) := by
  intro hmain
  have hfin := hmain 0 1 3 (by norm_num) (by norm_num) (by norm_num)
  let f : ℕ → CurveClass := fun p =>
    if hp : p.Prime then curveClass (branchModel 0 1 3 (primeUnit p hp))
    else curveClass (branchModel 0 1 3 1)
  have hsub : f '' {p | p.Prime} ⊆ fixedBranchClasses 0 1 3 := by
    rintro _ ⟨p, hp, rfl⟩
    exact ⟨primeUnit p hp, isElliptic _, by simp only [f, dif_pos (show p.Prime from hp)]⟩
  have hinj : Set.InjOn f {p | p.Prime} := by
    intro p hp q hq hpq
    simp only [f, dif_pos (show p.Prime from hp), dif_pos (show q.Prime from hq)] at hpq
    obtain ⟨w, hw⟩ := ratio_square hpq
    exact prime_inj hq hp w (by simpa [primeUnit] using hw)
  exact Nat.infinite_setOfPred_prime ((hfin.subset hsub).of_finite_image hinj)
