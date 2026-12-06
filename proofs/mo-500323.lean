import OMAStatements.S_mo_500323

namespace OMA.P_mo_500323
open OMA.S_mo_500323 Real

lemma coneDist_nonneg {Y : Type} (d : Y → Y → ℝ) (p q : ConePt Y) : 0 ≤ coneDist d p q := by
  cases p <;> cases q <;> simp only [coneDist] <;> first | exact le_refl _ | exact sqrt_nonneg _ | linarith

lemma pt_eq {Y : Type} {x x' : Y} {r r' : ℝ} (h : 0 < r) (h' : 0 < r') (ex : x = x') (e : r = r') :
    ConePt.pt x r h = ConePt.pt x' r' h' := by subst e; subst ex; rfl

lemma mid_eq {Y : Type} {x : Y} {a b : ℝ} (h : 0 < a ∧ a < π) (h' : 0 < b ∧ b < π) (e : a = b) :
    SuspPt.mid x a h = SuspPt.mid x b h' := by subst e; rfl

noncomputable def fwd {Y : Type} : ConePt (SuspPt Y) → ℝ × ConePt Y
  | .apex => (0, .apex)
  | .pt .north r _ => (r, .apex)
  | .pt .south r _ => (-r, .apex)
  | .pt (.mid y θ hθ) r hr =>
      (r * cos θ, .pt y (r * sin θ) (mul_pos hr (sin_pos_of_pos_of_lt_pi hθ.1 hθ.2)))

lemma abs_lt_R (t s : ℝ) (hs : 0 < s) : |t| < sqrt (t ^ 2 + s ^ 2) := by
  rw [Real.lt_sqrt (abs_nonneg t), sq_abs]; nlinarith

lemma R_pos (t s : ℝ) (hs : 0 < s) : 0 < sqrt (t ^ 2 + s ^ 2) :=
  lt_of_le_of_lt (abs_nonneg t) (abs_lt_R t s hs)

lemma ratio_bounds (t s : ℝ) (hs : 0 < s) :
    -1 < t / sqrt (t ^ 2 + s ^ 2) ∧ t / sqrt (t ^ 2 + s ^ 2) < 1 := by
  have hR := R_pos t s hs
  have h := abs_lt_R t s hs
  rw [abs_lt] at h
  constructor
  · rw [lt_div_iff₀ hR]; linarith
  · rw [div_lt_one hR]; linarith

lemma angle_bounds (t s : ℝ) (hs : 0 < s) :
    0 < arccos (t / sqrt (t ^ 2 + s ^ 2)) ∧ arccos (t / sqrt (t ^ 2 + s ^ 2)) < π :=
  ⟨arccos_pos.2 (ratio_bounds t s hs).2, arccos_lt_pi.2 (ratio_bounds t s hs).1⟩

noncomputable def bwd {Y : Type} : ℝ × ConePt Y → ConePt (SuspPt Y)
  | (t, .apex) =>
      if h : 0 < t then .pt .north t h
      else if h' : t < 0 then .pt .south (-t) (by linarith) else .apex
  | (t, .pt y s hs) =>
      .pt (.mid y (arccos (t / sqrt (t ^ 2 + s ^ 2))) (angle_bounds t s hs))
        (sqrt (t ^ 2 + s ^ 2)) (R_pos t s hs)

noncomputable def stepE (Y : Type) : ConePt (SuspPt Y) ≃ ℝ × ConePt Y where
  toFun := fwd
  invFun := bwd
  left_inv := by
    intro p
    rcases p with _ | ⟨_ | _ | ⟨y, θ, hθ⟩, r, hr⟩
    · simp [fwd, bwd]
    · simp [fwd, bwd, hr]
    · have : ¬ (0 < -r) := by linarith
      simp only [fwd, bwd, this, dite_false, neg_lt_zero, hr, dite_true, neg_neg]
    · have hs := sin_pos_of_pos_of_lt_pi hθ.1 hθ.2
      have hR : sqrt ((r * cos θ) ^ 2 + (r * sin θ) ^ 2) = r := by
        rw [show (r * cos θ) ^ 2 + (r * sin θ) ^ 2 = r ^ 2 by
          linear_combination r ^ 2 * cos_sq_add_sin_sq θ]
        exact sqrt_sq hr.le
      simp only [fwd, bwd]
      apply pt_eq _ _ _ hR
      apply mid_eq
      rw [hR, mul_div_cancel_left₀ _ hr.ne', arccos_cos hθ.1.le hθ.2.le]
  right_inv := by
    rintro ⟨t, _ | ⟨y, s, hs⟩⟩
    · simp only [bwd]
      by_cases h : 0 < t
      · simp [h, fwd]
      · by_cases h' : t < 0
        · simp [h, h', fwd]
        · have : t = 0 := by linarith
          subst this
          simp [fwd]
    · simp only [bwd, fwd]
      have hR := R_pos t s hs
      have hb := ratio_bounds t s hs
      have hR2 : sqrt (t ^ 2 + s ^ 2) ^ 2 = t ^ 2 + s ^ 2 := sq_sqrt (by positivity)
      rw [Prod.mk.injEq]
      constructor
      · rw [cos_arccos hb.1.le hb.2.le]; field_simp
      · apply pt_eq _ _ rfl
        rw [sin_arccos]
        have hin : 0 ≤ 1 - (t / sqrt (t ^ 2 + s ^ 2)) ^ 2 := by nlinarith
        have h1 : (sqrt (t ^ 2 + s ^ 2) * sqrt (1 - (t / sqrt (t ^ 2 + s ^ 2)) ^ 2)) ^ 2 = s ^ 2 := by
          rw [mul_pow, sq_sqrt hin, div_pow, hR2]
          field_simp
          ring
        have h2 : 0 ≤ sqrt (t ^ 2 + s ^ 2) * sqrt (1 - (t / sqrt (t ^ 2 + s ^ 2)) ^ 2) := by
          positivity
        nlinarith [sq_nonneg (sqrt (t ^ 2 + s ^ 2) * sqrt (1 - (t / sqrt (t ^ 2 + s ^ 2)) ^ 2) - s),
          sq_nonneg (sqrt (t ^ 2 + s ^ 2) * sqrt (1 - (t / sqrt (t ^ 2 + s ^ 2)) ^ 2) + s)]


lemma C_bounds (a b c : ℝ) (ha : 0 < a ∧ a < π) (hb : 0 < b ∧ b < π) :
    -1 ≤ cos a * cos b + sin a * sin b * cos c ∧ cos a * cos b + sin a * sin b * cos c ≤ 1 := by
  have sa := sin_pos_of_pos_of_lt_pi ha.1 ha.2
  have sb := sin_pos_of_pos_of_lt_pi hb.1 hb.2
  have h1 := cos_le_one c
  have h2 := neg_one_le_cos c
  have pa := sin_sq_add_cos_sq a
  have pb := sin_sq_add_cos_sq b
  have sab := mul_pos sa sb
  constructor
  · nlinarith [sq_nonneg (cos a + cos b), sq_nonneg (sin a - sin b), mul_le_mul_of_nonneg_left h2 sab.le]
  · nlinarith [sq_nonneg (cos a - cos b), sq_nonneg (sin a - sin b), mul_le_mul_of_nonneg_left h1 sab.le]

lemma sqrt_self_sq (r : ℝ) (hr : 0 < r) : r = sqrt (r ^ 2) := (sqrt_sq hr.le).symm

lemma inner_nonneg (r s m : ℝ) (hr : 0 < r) (hs : 0 < s) : 0 ≤ r ^ 2 + s ^ 2 - 2 * r * s * cos m := by
  nlinarith [cos_le_one m, mul_pos hr hs, sq_nonneg (r - s)]

lemma step_dist {Y : Type} (d : Y → Y → ℝ) (p q : ConePt (SuspPt Y)) :
    coneDist (suspDist d) p q =
      sqrt (((fwd p).1 - (fwd q).1) ^ 2 + coneDist d (fwd p).2 (fwd q).2 ^ 2) := by
  have hpi := pi_pos
  rcases p with _ | ⟨_ | _ | ⟨x, α, hα⟩, r, hr⟩ <;>
    rcases q with _ | ⟨_ | _ | ⟨y, β, hβ⟩, s, hs⟩ <;>
    simp only [fwd, coneDist, suspDist]
  · simp
  · conv_lhs => rw [sqrt_self_sq s hs]
    congr 1; ring
  · conv_lhs => rw [sqrt_self_sq s hs]
    congr 1; ring
  · conv_lhs => rw [sqrt_self_sq s hs]
    congr 1; linear_combination (-s ^ 2) * sin_sq_add_cos_sq β
  · conv_lhs => rw [sqrt_self_sq r hr]
    congr 1; ring
  · rw [min_eq_left hpi.le, cos_zero]; congr 1; ring
  · rw [min_self, cos_pi]; congr 1; ring
  · rw [min_eq_left hβ.2.le]; congr 1; linear_combination (-s ^ 2) * sin_sq_add_cos_sq β
  · conv_lhs => rw [sqrt_self_sq r hr]
    congr 1; ring
  · rw [min_self, cos_pi]; congr 1; ring
  · rw [min_eq_left hpi.le, cos_zero]; congr 1; ring
  · rw [min_eq_left (by linarith [hβ.1]), cos_pi_sub]; congr 1
    linear_combination (-s ^ 2) * sin_sq_add_cos_sq β
  · conv_lhs => rw [sqrt_self_sq r hr]
    congr 1; linear_combination (-r ^ 2) * sin_sq_add_cos_sq α
  · rw [min_eq_left hα.2.le]; congr 1; linear_combination (-r ^ 2) * sin_sq_add_cos_sq α
  · rw [min_eq_left (by linarith [hα.1]), cos_pi_sub]; congr 1
    linear_combination (-r ^ 2) * sin_sq_add_cos_sq α
  · have hC := C_bounds α β (min (d x y) π) hα hβ
    have sa := sin_pos_of_pos_of_lt_pi hα.1 hα.2
    have sb := sin_pos_of_pos_of_lt_pi hβ.1 hβ.2
    rw [min_eq_left (arccos_le_pi _), cos_arccos hC.1 hC.2,
      sq_sqrt (inner_nonneg _ _ _ (mul_pos hr sa) (mul_pos hs sb))]
    congr 1
    linear_combination (-r ^ 2) * sin_sq_add_cos_sq α - s ^ 2 * sin_sq_add_cos_sq β


noncomputable def consE (k : ℕ) : ℝ × EuclideanSpace ℝ (Fin k) ≃ EuclideanSpace ℝ (Fin (k + 1)) where
  toFun p := WithLp.toLp 2 (Fin.cons p.1 p.2.ofLp)
  invFun x := (x.ofLp 0, WithLp.toLp 2 (Fin.tail x.ofLp))
  left_inv := by
    rintro ⟨a, u⟩
    simp
  right_inv := by
    intro x
    simp

lemma consE_dist (k : ℕ) (a b : ℝ) (u v : EuclideanSpace ℝ (Fin k)) :
    dist (consE k (a, u)) (consE k (b, v)) ^ 2 = (a - b) ^ 2 + dist u v ^ 2 := by
  rw [EuclideanSpace.dist_sq_eq, EuclideanSpace.dist_sq_eq, Fin.sum_univ_succ]
  simp [consE, Real.dist_eq, sq_abs]

lemma base_case (X : Type) (d : X → X → ℝ) :
    ∃ e : ConePt X ≃ EuclideanSpace ℝ (Fin 0) × ConePt X,
      ∀ p q : ConePt X,
        coneDist d p q = Real.sqrt (dist (e p).1 (e q).1 ^ 2 + coneDist d (e p).2 (e q).2 ^ 2) := by
  refine ⟨⟨fun p => (0, p), fun x => x.2, fun p => rfl, ?_⟩, ?_⟩
  · rintro ⟨u, p⟩
    simp only [Prod.mk.injEq, and_true]
    exact Subsingleton.elim _ _
  · intro p q
    show coneDist d p q = sqrt (dist (0 : EuclideanSpace ℝ (Fin 0)) 0 ^ 2 + coneDist d p q ^ 2)
    rw [dist_self, sq, zero_mul, zero_add, sqrt_sq (coneDist_nonneg _ _ _)]

lemma succ_case (X Y : Type) (dX : X → X → ℝ) (d : Y → Y → ℝ) (k : ℕ)
    (e : ConePt Y ≃ EuclideanSpace ℝ (Fin k) × ConePt X)
    (he : ∀ p q : ConePt Y,
      coneDist d p q = Real.sqrt (dist (e p).1 (e q).1 ^ 2 + coneDist dX (e p).2 (e q).2 ^ 2)) :
    ∃ E : ConePt (SuspPt Y) ≃ EuclideanSpace ℝ (Fin (k + 1)) × ConePt X,
      ∀ p q : ConePt (SuspPt Y),
        coneDist (suspDist d) p q =
          Real.sqrt (dist (E p).1 (E q).1 ^ 2 + coneDist dX (E p).2 (E q).2 ^ 2) := by
  refine ⟨(stepE Y).trans (((Equiv.prodCongr (Equiv.refl ℝ) e).trans
        (Equiv.prodAssoc _ _ _).symm).trans (Equiv.prodCongr (consE k) (Equiv.refl _))), ?_⟩
  intro p q
  rw [step_dist, he, sq_sqrt (by positivity)]
  have h1 : (stepE Y) p = fwd p := rfl
  have h2 : (stepE Y) q = fwd q := rfl
  simp only [Equiv.trans_apply, Equiv.prodCongr_apply, Equiv.coe_refl, Prod.map,
    id, Equiv.prodAssoc_symm_apply, h1, h2]
  rw [consE_dist]
  congr 1; ring

theorem mainP :
    ∀ (k : ℕ) (X : Type) [MetricSpace X],
      ∃ e : ConePt (IterSusp k X) ≃ EuclideanSpace ℝ (Fin k) × ConePt X,
        ∀ p q : ConePt (IterSusp k X),
          coneDist (iterSuspDist k dist) p q =
            Real.sqrt (dist (e p).1 (e q).1 ^ 2 + coneDist dist (e p).2 (e q).2 ^ 2) := by
  intro k X _
  induction k with
  | zero => exact base_case X dist
  | succ k ih =>
    obtain ⟨e, he⟩ := ih
    exact succ_case X (IterSusp k X) dist (iterSuspDist k dist) k e he

end OMA.P_mo_500323

theorem OMA.solution : type_of% @OMA.S_mo_500323.main := by
  exact OMA.P_mo_500323.mainP
