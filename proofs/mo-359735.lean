import OMAStatements.S_mo_359735

namespace OMA.S_mo_359735_pf
open MeasureTheory Set OMA.S_mo_359735

lemma sqge (t m : ℝ) (ht : 0 ≤ t) (h : m^2 ≤ t^2) : m ≤ t := by
  by_contra hc
  push Not at hc
  have := mul_self_lt_mul_self ht hc
  have e1 := sq t
  have e2 := sq m
  linarith

lemma lemA0 (s1 s2 L : ℝ) (g1 : 0 ≤ s1) (g2 : 0 ≤ s2) (hL : 0 < L)
    (hdiff : (s1-s2)^2 < L^2) :
    s1 + s2 ≤ L ↔ 0 ≤ (L^2 - (s1+s2)^2)*(L^2 - (s1-s2)^2) := by
  constructor
  · intro h
    have a0 : (s1+s2)^2 ≤ L^2 := pow_le_pow_left₀ (by linarith) h 2
    exact mul_nonneg (by linarith) (by linarith)
  · intro hp
    have a1 : 0 ≤ L^2 - (s1+s2)^2 := by
      by_contra hc
      push Not at hc
      have := mul_neg_of_neg_of_pos hc (sub_pos.mpr hdiff)
      linarith
    exact sqge L (s1+s2) hL.le (by linarith)

lemma lemA (X Y hx hy L : ℝ) (hL : 0 < L) (hK : 0 < L^2 - hx^2 - hy^2) :
    Real.sqrt ((X + hx/2)^2 + (Y + hy/2)^2) + Real.sqrt ((X - hx/2)^2 + (Y - hy/2)^2) ≤ L ↔
    L^2*(X^2+Y^2) - (X*hx+Y*hy)^2 ≤ L^2*(L^2-hx^2-hy^2)/4 := by
  have hP1 : 0 ≤ (X + hx/2)^2 + (Y + hy/2)^2 := by positivity
  have hP2 : 0 ≤ (X - hx/2)^2 + (Y - hy/2)^2 := by positivity
  have h1 := Real.sq_sqrt hP1
  have h2 := Real.sq_sqrt hP2
  have g1 := Real.sqrt_nonneg ((X + hx/2)^2 + (Y + hy/2)^2)
  have g2 := Real.sqrt_nonneg ((X - hx/2)^2 + (Y - hy/2)^2)
  generalize Real.sqrt ((X + hx/2)^2 + (Y + hy/2)^2) = s1 at *
  generalize Real.sqrt ((X - hx/2)^2 + (Y - hy/2)^2) = s2 at *
  have iden : L^2*(L^2-hx^2-hy^2) - 4*(L^2*(X^2+Y^2) - (X*hx+Y*hy)^2)
      = (L^2 - (s1+s2)^2)*(L^2 - (s1-s2)^2) := by
    have e1 : (L^2 - (s1+s2)^2)*(L^2 - (s1-s2)^2)
        = L^4 - 2*L^2*(s1^2+s2^2) + (s1^2-s2^2)^2 := by ring
    rw [e1, h1, h2]; ring
  have hm : (X^2+Y^2) - (hx^2+hy^2)/4 ≤ s1*s2 := by
    apply sqge _ _ (mul_nonneg g1 g2)
    have e : (s1*s2)^2 - ((X^2+Y^2) - (hx^2+hy^2)/4)^2 = (X*hy - Y*hx)^2 := by
      rw [mul_pow, h1, h2]; ring
    linarith [sq_nonneg (X*hy - Y*hx)]
  have hdiff : (s1-s2)^2 < L^2 := by
    have e : (s1-s2)^2 = s1^2 + s2^2 - 2*(s1*s2) := by ring
    rw [e, h1, h2]
    linarith
  rw [lemA0 s1 s2 L g1 g2 hL hdiff, ← iden]
  constructor <;> intro h <;> linarith

lemma key (mx my hx hy L x y : ℝ) (hL : 0 < L) (hK : 0 < L^2 - hx^2 - hy^2) :
    filled ⟨mx,my,hx,hy,L⟩ (x,y) ↔
      (bounds ⟨mx,my,hx,hy,L⟩ x).1 ≤ y ∧ y ≤ (bounds ⟨mx,my,hx,hy,L⟩ x).2 := by
  simp only [filled, bounds]
  rw [lemA (x - mx) (y - my) hx hy L hL hK]
  have hA : 0 < L^2 - hy^2 := by nlinarith [sq_nonneg hx]
  set X := x - mx
  obtain ⟨Y, rfl⟩ : ∃ Y, y = my + Y := ⟨y - my, by ring⟩
  have hY : my + Y - my = Y := by ring
  rw [hY]
  set A := L^2 - hy^2
  set D := L^2*(L^2-hx^2-hy^2)*(A/4-X^2)
  have iden : A*(L^2*(L^2-hx^2-hy^2)/4 - (L^2*(X^2+Y^2) - (X*hx+Y*hy)^2))
      = D - (A*Y - hx*hy*X)^2 := by simp only [D, A]; ring
  split_ifs with hD
  · simp only [not_and, not_le]
    constructor
    · intro _
      by_contra hc
      push Not at hc
      have : 0 ≤ A*(L^2*(L^2-hx^2-hy^2)/4 - (L^2*(X^2+Y^2) - (X*hx+Y*hy)^2)) :=
        mul_nonneg hA.le (by linarith)
      nlinarith [sq_nonneg (A*Y - hx*hy*X)]
    · intro h; nlinarith
  · push Not at hD
    have hs := Real.sq_sqrt hD
    have hs0 := Real.sqrt_nonneg D
    rw [add_le_add_iff_left, add_le_add_iff_left, div_le_iff₀ hA, le_div_iff₀ hA]
    constructor
    · intro h
      have : 0 ≤ A*(L^2*(L^2-hx^2-hy^2)/4 - (L^2*(X^2+Y^2) - (X*hx+Y*hy)^2)) :=
        mul_nonneg hA.le (by linarith)
      have hab : |A*Y - hx*hy*X| ≤ Real.sqrt D := Real.abs_le_sqrt (by nlinarith)
      rw [abs_le] at hab
      constructor <;> nlinarith
    · rintro ⟨h1, h2⟩
      have : (A*Y - hx*hy*X)^2 ≤ D := by nlinarith
      have h3 : 0 ≤ A*(L^2*(L^2-hx^2-hy^2)/4 - (L^2*(X^2+Y^2) - (X*hx+Y*hy)^2)) := by
        rw [iden]; linarith
      have := (mul_nonneg_iff_of_pos_left hA).mp h3
      linarith

lemma key' (e : Oval) (hL : 0 < e.major) (hK : 0 < e.major^2 - e.hx^2 - e.hy^2) (x y : ℝ) :
    filled e (x,y) ↔ (bounds e x).1 ≤ y ∧ y ≤ (bounds e x).2 := by
  obtain ⟨mx, my, hx, hy, L⟩ := e
  exact key mx my hx hy L x y hL hK

lemma filled_closed (e : Oval) : IsClosed {p : Pt | filled e p} := by
  unfold filled
  exact isClosed_le (by fun_prop) continuous_const

lemma vol_eq (e f g : Oval) (he : 0 < e.major ∧ 0 < e.major^2 - e.hx^2 - e.hy^2)
    (hf : 0 < f.major ∧ 0 < f.major^2 - f.hx^2 - f.hy^2)
    (hg : 0 < g.major ∧ 0 < g.major^2 - g.hx^2 - g.hy^2) :
    volume (common e f g) = ∫⁻ x : ℝ, width e f g x := by
  have hm : MeasurableSet (common e f g) := by
    have : common e f g = {p | filled e p} ∩ ({p | filled f p} ∩ {p | filled g p}) := rfl
    rw [this]
    exact ((filled_closed e).inter ((filled_closed f).inter (filled_closed g))).measurableSet
  rw [Measure.volume_eq_prod, Measure.prod_apply hm]
  apply lintegral_congr
  intro x
  have hs : Prod.mk x ⁻¹' common e f g = Icc (max (bounds e x).1 (max (bounds f x).1 (bounds g x).1))
      (min (bounds e x).2 (min (bounds f x).2 (bounds g x).2)) := by
    ext y
    simp only [common, mem_preimage, mem_ofPred_eq, mem_Icc, max_le_iff, le_min_iff,
      key' e he.1 he.2, key' f hf.1 hf.2, key' g hg.1 hg.2]
    tauto
  rw [hs, Real.volume_Icc]
  rfl

theorem mainpf : ∀ a b c : ℝ, 0 < a → 0 < b → 0 < c → c < a+b → a < b+c → b < c+a →
    volume (common (abOval a b c) (bcOval a b c) (caOval a b c)) = areaFromSides a b c := by
  intro a b c ha hb hc h1 h2 h3
  have hX : apexX a b c ^ 2 ≤ b^2 := by
    unfold apexX
    rw [div_pow, div_le_iff₀ (by positivity)]
    nlinarith [mul_pos (mul_pos (sub_pos.mpr h1) (sub_pos.mpr h2)) (mul_pos (sub_pos.mpr h3)
      (show 0 < a + b + c by linarith))]
  have hY : apexY a b c ^ 2 = b^2 - apexX a b c ^ 2 := Real.sq_sqrt (by linarith)
  have hXc : 2 * c * apexX a b c = b^2 + c^2 - a^2 := by
    unfold apexX; field_simp
  apply vol_eq
  · simp only [abOval, oval]
    constructor
    · linarith
    · nlinarith
  · simp only [bcOval, oval]
    constructor
    · linarith
    · nlinarith
  · simp only [caOval, oval]
    constructor
    · linarith
    · nlinarith

end OMA.S_mo_359735_pf

theorem OMA.solution : type_of% @OMA.S_mo_359735.main := by
  exact OMA.S_mo_359735_pf.mainpf
