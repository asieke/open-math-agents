import OMAStatements.S_mo_383826

namespace OMA.Mo383826

open OMA.S_mo_383826
open scoped ContDiff

abbrev Plane := Fin 2 → ℝ

def cubic (p : Plane) : ℝ :=
  p 0 * p 1 * (p 0 - p 1)

def field (c : ℝ) (p : Plane) : Plane :=
  ![c, cubic p]

lemma field_smooth (c : ℝ) : ContDiff ℝ ∞ (field c) := by
  apply contDiff_pi.mpr
  intro i
  fin_cases i
  · change ContDiff ℝ ∞ (fun _ : Plane => c)
    exact contDiff_const
  · change ContDiff ℝ ∞ cubic
    unfold cubic
    fun_prop

def slope (p v : Plane) : ℝ :=
  p 0 * p 1 * (v 0 - v 1) + (p 0 - p 1) * (p 0 * v 1 + p 1 * v 0)

lemma cubic_derivative (p v : Plane) :
    fderiv ℝ cubic p v = slope p v := by
  have hx := hasFDerivAt_apply (𝕜 := ℝ) (0 : Fin 2) p
  have hy := hasFDerivAt_apply (𝕜 := ℝ) (1 : Fin 2) p
  have h := (hx.mul hy).mul (hx.sub hy)
  change HasFDerivAt cubic _ p at h
  rw [h.fderiv]
  simp [slope, smul_eq_mul, mul_add]

lemma field_derivative (c : ℝ) (p v : Plane) :
    fderiv ℝ (field c) p v = ![0, slope p v] := by
  have h : DifferentiableAt ℝ (field c) p :=
    ((field_smooth c).differentiable (by simp)).differentiableAt
  have component (i : Fin 2) :
      fderiv ℝ (field c) p v i = fderiv ℝ (fun q => field c q i) p v :=
    (congrArg (fun D : Plane →L[ℝ] ℝ => D v) (fderiv_apply h i)).symm
  funext i
  rw [component]
  fin_cases i
  · change fderiv ℝ (fun _ : Plane => c) p v = 0
    simp
  · exact cubic_derivative p v

lemma inner_vertical (g : Plane → Matrix (Fin 2) (Fin 2) ℝ) (p : Plane) (a b : ℝ) :
    riemannianInner g p ![0, a] ![0, b] = g p 1 1 * a * b := by
  simp [riemannianInner, Fin.sum_univ_two]

lemma origin_product {V : Fin 2 → Plane → Plane}
    (hV : ∀ a, Continuous (V a)) (d : Plane) {L : Plane → ℝ} (hL : Continuous L)
    (h : ∀ t : ℝ, t ≠ 0 → L (V 0 (t • d)) * L (V 1 (t • d)) = 0) :
    L (V 0 0) * L (V 1 0) = 0 := by
  have hd : Continuous (fun t : ℝ => t • d) := continuous_id.smul continuous_const
  have h0 := hL.comp ((hV 0).comp hd)
  have h1 := hL.comp ((hV 1).comp hd)
  have he := Continuous.ext_on (dense_compl_singleton (0 : ℝ)) (h0.mul h1)
    (g := fun _ => (0 : ℝ)) continuous_const (fun t ht => h t ht)
  simpa only [Pi.mul_apply, Function.comp_apply, zero_smul] using congrFun he 0

lemma obstruction {g : Plane → Matrix (Fin 2) (Fin 2) ℝ} {c : ℝ}
    (hg : ∀ p, g p 1 1 ≠ 0)
    (hcov : ∀ p v, cubic p = 0 → covDeriv g (field c) p v = fderiv ℝ (field c) p v)
    {V : Fin 2 → Plane → Plane}
    (hV : IsGlobalOrthonormalFrame g V) (hOrth : MapsFrameToSasakianOrth g (field c) V) :
    False := by
  have product_at (p : Plane) (hp : cubic p = 0) :
      slope p (V 0 p) * slope p (V 1 p) = 0 := by
    have h01 : (0 : Fin 2) ≠ 1 := by decide
    have he := hOrth p 0 1 h01
    unfold sasakianInnerDX at he
    rw [hV.2 p 0 1, if_neg h01, zero_add, hcov p _ hp, hcov p _ hp,
      field_derivative, field_derivative, inner_vertical, mul_assoc] at he
    exact (mul_eq_zero.mp he).resolve_left (hg p)
  -- Extend the vanishing product on each punctured line to the origin.
  have on_line (d : Plane) {L : Plane → ℝ} (hL : Continuous L)
      (hP : ∀ t : ℝ, cubic (t • d) = 0)
      (hD : ∀ (t : ℝ) v, slope (t • d) v = (t * t) * L v) :
      L (V 0 0) * L (V 1 0) = 0 := by
    apply origin_product (fun a => (hV.1 a).continuous) d hL
    intro t ht
    have h := product_at (t • d) (hP t)
    rw [hD, hD, mul_mul_mul_comm] at h
    have ht' : t * t ≠ 0 := mul_ne_zero ht ht
    exact (mul_eq_zero.mp h).resolve_left (mul_ne_zero ht' ht')
  have hy : V 0 0 1 * V 1 0 1 = 0 := by
    apply on_line ![1, 0] (continuous_apply 1)
    · intro t
      simp [cubic, Pi.smul_apply]
    · intro t v
      simp [slope, Pi.smul_apply]
      ring
  have hx : V 0 0 0 * V 1 0 0 = 0 := by
    have h := on_line ![0, 1] (L := fun v => -v 0) (continuous_apply 0).neg
      (by intro t; simp [cubic, Pi.smul_apply])
      (by intro t v; simp [slope, Pi.smul_apply]; ring)
    simpa only [neg_mul_neg] using h
  have hd : (V 0 0 0 - V 0 0 1) * (V 1 0 0 - V 1 0 1) = 0 := by
    apply on_line ![1, 1] ((continuous_apply 0).sub (continuous_apply 1))
    · intro t
      simp [cubic, Pi.smul_apply]
    · intro t v
      simp [slope, Pi.smul_apply]
  -- The three vanishing products force one frame vector at the origin to be zero.
  have nonzero (a : Fin 2) (hx : V a 0 0 = 0) (hy : V a 0 1 = 0) : False := by
    have hv : V a 0 = 0 := by
      funext i
      fin_cases i
      · exact hx
      · exact hy
    have hn := hV.2 0 a a
    simp [hv, riemannianInner] at hn
  rcases mul_eq_zero.mp hx with hx | hx <;> rcases mul_eq_zero.mp hy with hy | hy
  · exact nonzero 0 hx hy
  · rcases mul_eq_zero.mp hd with h | h
    · exact nonzero 0 hx (by linarith)
    · exact nonzero 1 (by linarith) hy
  · rcases mul_eq_zero.mp hd with h | h
    · exact nonzero 0 (by linarith) hy
    · exact nonzero 1 hx (by linarith)
  · exact nonzero 1 hx hy

lemma zero_field_cov (g : Plane → Matrix (Fin 2) (Fin 2) ℝ) (p v : Plane)
    (hp : cubic p = 0) :
    covDeriv g (field 0) p v = fderiv ℝ (field 0) p v := by
  have h : field 0 p = 0 := by
    funext i
    fin_cases i
    · rfl
    · exact hp
  funext k
  simp [covDeriv, h]

lemma flat_field_cov (p v : Plane) :
    covDeriv (fun _ => (1 : Matrix (Fin 2) (Fin 2) ℝ)) (field 1) p v =
      fderiv ℝ (field 1) p v := by
  funext k
  simp [covDeriv, christoffel, fderiv_const_apply]

end OMA.Mo383826

open OMA.S_mo_383826 OMA.Mo383826

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_383826.main) := by
  intro h
  rcases h with h | h
  · obtain ⟨g, hg, V, hV, hOrth⟩ := h (field 0) (field_smooth 0)
    apply obstruction (g := g) (c := 0) _ (zero_field_cov g) hV hOrth
    intro p
    have he : (![0, 1] : Plane) ≠ 0 := by
      intro he
      have h1 : (1 : ℝ) = 0 := congrFun he (1 : Fin 2)
      exact one_ne_zero h1
    have hpos := hg.2.2 p ![0, 1] he
    rw [inner_vertical, mul_one, mul_one] at hpos
    exact ne_of_gt hpos
  · have hnonzero (p : Plane) : field 1 p ≠ 0 := by
      intro he
      have h0 : (1 : ℝ) = 0 := congrFun he (0 : Fin 2)
      exact one_ne_zero h0
    obtain ⟨V, hV, hOrth⟩ := h (field 1) (field_smooth 1) hnonzero
    exact obstruction (fun _ => by simp) (fun p v _ => flat_field_cov p v) hV hOrth
