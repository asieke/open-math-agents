import OMAStatements.S_mo_508711

open Set Real MeasureTheory
open scoped ENNReal ComplexConjugate

namespace OMA.S_mo_508711

section

/-! ## Quantitative curvature on the quarter-circle -/

lemma cos_dist (x y : ℝ) :
    |cos x - cos y| ≤ |x+y| * |x-y| / 2 := by
  rw [cos_sub_cos,abs_mul,abs_mul]
  calc
    _ ≤ |(-2:ℝ)| * |(x+y)/2| * |(x-y)/2| := by
      exact mul_le_mul (mul_le_mul_of_nonneg_left abs_sin_le_abs (abs_nonneg _))
        abs_sin_le_abs (abs_nonneg _) (by positivity)
    _ = _ := by rw [abs_div,abs_div]; norm_num; ring

lemma cos_one (x : ℝ) : |cos x - 1| ≤ x^2 / 2 := by
  simpa [sq] using cos_dist x 0

lemma sin_low {x : ℝ} (hx : |x| ≤ π/2) : |x|/2 ≤ |sin x| := by
  have he : 1/2 ≤ 2 / π := (le_div_iff₀ pi_pos).mpr (by linarith [pi_le_four])
  have hm := mul_le_sin (abs_nonneg x) hx
  have ht : |x|/2 ≤ sin |x| :=
    le_trans (by nlinarith [abs_nonneg x] : |x|/2 ≤ 2 / π * |x|) hm
  rcases le_total 0 x with h|h
  · rw [abs_of_nonneg h] at ht ⊢
    exact ht.trans (le_abs_self _)
  · rw [abs_of_nonpos h,sin_neg] at ht
    rw [abs_of_nonpos h]
    exact ht.trans (neg_le_abs _)

lemma cos_gap {x y : ℝ} (hx : x ∈ Icc 0 (π/2)) (hy : y ∈ Icc 0 (π/2)) :
    (x+y)*|x-y| ≤ 8 * |cos x - cos y| := by
  obtain ⟨ha,hb⟩ := hx
  obtain ⟨hc,hd⟩ := hy
  have hu := sin_low (show |(x+y)/2| ≤ π/2 by rw [abs_le]; constructor <;> linarith)
  have hv := sin_low (show |(x-y)/2| ≤ π/2 by rw [abs_le]; constructor <;> linarith)
  rw [cos_sub_cos,abs_mul,abs_mul]
  rw [abs_div,abs_of_nonneg (by linarith : 0 ≤ x+y)] at hu
  rw [abs_div] at hv
  norm_num at hu hv ⊢
  nlinarith [mul_le_mul hu hv (by positivity) (abs_nonneg _)]

end

section

@[simp] lemma ray_norm (u : ℝ) : ‖ray u‖ = 1 := Complex.norm_exp_ofReal_mul_I _

@[simp] lemma ray_zero : ray 0 = 1 := by simp [ray]

lemma ray_add (u v : ℝ) : ray (u+v) = ray u * ray v := by
  simp only [ray,Complex.ofReal_add,add_mul,Complex.exp_add]

lemma proj (u v : ℝ) : (ray u * conj (ray v)).re = cos (u-v) := by
  simp [Complex.mul_re, ray, Complex.exp_ofReal_mul_I_re,
    Complex.exp_ofReal_mul_I_im, Real.cos_sub]

lemma ray_gap (u v : ℝ) : ‖ray u - ray v‖ = 2 * |sin ((u-v)/2)| := by
  have he := cos_two_mul' ((u-v)/2)
  rw [show 2*((u-v)/2) = u-v by ring] at he
  apply (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [Complex.sq_norm, Complex.normSq_sub, proj, ← Complex.sq_norm, ← Complex.sq_norm,
    ray_norm, ray_norm, he,mul_pow, sq_abs]
  linarith [sin_sq_add_cos_sq ((u-v)/2)]

lemma ray_lip (u v : ℝ) : ‖ray u - ray v‖ ≤ |u-v| := by
  rw [ray_gap]
  have h := Real.abs_sin_le_abs (x := (u-v)/2)
  rw [abs_div] at h
  norm_num at h
  linarith

lemma ray_inv {u v : ℝ} (hu : u ∈ Icc 0 (π/2)) (hv : v ∈ Icc 0 (π/2)) :
    |u-v| ≤ 2 * ‖ray u - ray v‖ := by
  obtain ⟨ha,hb⟩ := hu
  obtain ⟨hc,hd⟩ := hv
  have h := sin_low (show |(u-v)/2| ≤ π/2 by rw [abs_le]; constructor <;> linarith)
  rw [abs_div] at h
  norm_num at h
  rw [ray_gap]
  linarith

end

section

lemma center_norm (r s u v : ℝ) :
    ‖center r s u v‖^2 = (r+s)^2 + 2*r*s*(cos (v-u)-1) := by
  have he : ((r • ray u) * conj (s • ray v)).re = (r*s) * cos (u-v) := by
    rw [← proj]
    simp only [Complex.real_smul, map_mul, Complex.conj_ofReal]
    have hm : ((r:ℂ) * ray u) * ((s:ℂ) * conj (ray v)) =
        ((r*s:ℝ):ℂ) * (ray u * conj (ray v)) := by push_cast; ring
    rw [hm, Complex.re_ofReal_mul]
  rw [center, Complex.sq_norm,Complex.normSq_add,he,
    ← Complex.sq_norm,← Complex.sq_norm,norm_smul,norm_smul,
    ray_norm,ray_norm,Real.norm_eq_abs, Real.norm_eq_abs,
    mul_one,mul_one,sq_abs,sq_abs,← Real.cos_neg (u-v),neg_sub]
  ring

lemma center_factor (r s u v : ℝ) :
    center r s u v = ray u * ((r:ℂ) + (s:ℂ) * ray (v-u)) := by
  have he : ray v = ray u * ray (v-u) := by rw [← ray_add]; ring_nf
  rw [center,he,Complex.real_smul,Complex.real_smul]
  ring

lemma near_err {z : Point} {h r s u v : ℝ} (w : Near h z r s u v) :
    ‖z.1-center r s u v‖ ≤ 2*h^2 ∧ |z.2-(r+s)| ≤ 2*h^2 := by
  unfold Near at w
  constructor
  · nlinarith [sq_nonneg (z.2-(r+s))]
  · nlinarith [sq_abs (z.2-(r+s)), sq_nonneg ‖z.1-center r s u v‖]

end

section

structure Data (h a b : ℝ) (m : ℕ) (z : Point) (p : Label) where
  r : ℝ
  s : ℝ
  u : ℝ
  v : ℝ
  left : Sector h a p.1 r u
  right : Sector h b (upper m p) s v
  near : Near h z r s u v
  gap : p.2 < m
  width : h ∈ Ioc 0 1
  low : a ∈ Icc 1 2
  high : b ∈ Icc 1 2

variable {h a b : ℝ} {m N : ℕ} {z : Point} {p q : Label}

lemma mem_hits : p ∈ hits h a b N m z ↔ (p.1 < N ∧ p.2 < m) ∧ Meets h a b m p z := by
  classical
  simp [hits,labels]

lemma data_of (hw : h ∈ Ioc 0 1) (ha : a ∈ Icc 1 2) (hb : b ∈ Icc 1 2)
    (hp : p ∈ hits h a b N m z) : Nonempty (Data h a b m z p) := by
  obtain ⟨⟨_,hg⟩,r,s,u,v,hr,hs,hn⟩ := mem_hits.mp hp
  exact ⟨⟨r,s,u,v,hr,hs,hn,hg,hw,ha,hb⟩⟩

variable (D : Data h a b m z p)

noncomputable def Data.delta (D : Data h a b m z p) := D.v - D.u

lemma Data.r_bd : D.r ∈ Icc 1 3 :=
  ⟨D.low.1.trans D.left.1,D.left.2.1.trans (by linarith [D.low.2,D.width.2])⟩

lemma Data.s_bd : D.s ∈ Icc 1 3 :=
  ⟨D.high.1.trans D.right.1,D.right.2.1.trans (by linarith [D.high.2,D.width.2])⟩

lemma Data.u_bd : D.u ∈ Icc 0 (π/2) :=
  ⟨(mul_nonneg (Nat.cast_nonneg _) D.width.1.le).trans D.left.2.2.1,
    D.left.2.2.2.1.trans D.left.2.2.2.2⟩

lemma Data.v_bd : D.v ∈ Icc 0 (π/2) :=
  ⟨(mul_nonneg (Nat.cast_nonneg _) D.width.1.le).trans D.right.2.2.1,
    D.right.2.2.2.1.trans D.right.2.2.2.2⟩

lemma Data.d_scale :
    ((m:ℝ)-1)*h ≤ D.delta ∧ D.delta ≤ 2*m*h := by
  have h1 := D.left.2.2.1
  have h2 := D.left.2.2.2.1
  have h3 := D.right.2.2.1
  have h4 := D.right.2.2.2.1
  simp only [upper,Nat.cast_add] at h3 h4
  have h5 : (p.2:ℝ)+1 ≤ m := by exact_mod_cast D.gap
  unfold Data.delta
  constructor <;> nlinarith [D.width.1, Nat.cast_nonneg (α := ℝ) p.2]

lemma Data.d_bd : D.delta ∈ Icc 0 (π/2) := by
  have hm : 1 ≤ (m:ℝ) := by exact_mod_cast (show 1 ≤ m by have := D.gap; omega)
  exact ⟨(mul_nonneg (sub_nonneg.mpr hm) D.width.1.le).trans D.d_scale.1,
    (sub_le_self _ D.u_bd.1).trans D.v_bd.2⟩

end

section

variable {h a b : ℝ} {m N : ℕ} {z : Point} {p q : Label}
  (D : Data h a b m z p) (E : Data h a b m z q)

noncomputable def Data.Z (D : Data h a b m z p) := center D.r D.s D.u D.v

lemma Data.Z_bd : ‖D.Z‖ ≤ 6 := by
  rw [Data.Z,center]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul,norm_smul,ray_norm,ray_norm,Real.norm_eq_abs,Real.norm_eq_abs,
    abs_of_nonneg (by linarith [D.r_bd.1] : 0 ≤ D.r),
    abs_of_nonneg (by linarith [D.s_bd.1] : 0 ≤ D.s)]
  linarith [D.r_bd.2,D.s_bd.2]

lemma Data.factor_bd : 1 ≤ ‖(D.r:ℂ) + (D.s:ℂ) * ray D.delta‖ := by
  refine le_trans ?_ (Complex.re_le_norm _)
  rw [Complex.add_re, Complex.ofReal_re,Complex.re_ofReal_mul,ray,
    Complex.exp_ofReal_mul_I_re]
  have hu := Real.cos_nonneg_of_mem_Icc
    (show D.delta ∈ Icc (-(π/2)) (π/2) from ⟨by linarith [D.d_bd.1,pi_pos],D.d_bd.2⟩)
  exact D.r_bd.1.trans (le_add_of_nonneg_right (mul_nonneg (by linarith [D.s_bd.1]) hu))

lemma Data.center_close : ‖D.Z - E.Z‖ ≤ 4*h^2 := by
  refine (norm_sub_le_norm_sub_add_norm_sub D.Z z.1 E.Z).trans ?_
  rw [norm_sub_rev D.Z]
  unfold Data.Z
  linarith [(near_err D.near).1,(near_err E.near).1]

lemma Data.time_close : |D.r+D.s-(E.r+E.s)| ≤ 4*h^2 := by
  have h1 := abs_le.mp (near_err D.near).2
  have h2 := abs_le.mp (near_err E.near).2
  rw [abs_le]
  constructor <;> linarith

lemma Data.rad_close : |D.r-E.r| ≤ h ∧ |D.s-E.s| ≤ h := by
  simp only [abs_le]
  refine ⟨⟨?_,?_⟩,?_,?_⟩ <;>
    linarith [D.left.1,D.left.2.1,E.left.1,E.left.2.1,D.right.1,
      D.right.2.1,E.right.1,E.right.2.1]

end

section

variable {h a b : ℝ} {m N : ℕ} {z : Point} {p q : Label}
  (D : Data h a b m z p) (E : Data h a b m z q)

lemma sq_close {x y t : ℝ} (hx : x ∈ Icc 0 6) (hy : y ∈ Icc 0 6)
    (h : |x-y| ≤ 4*t^2) : |x^2-y^2| ≤ 48*t^2 := by
  rw [sq_sub_sq,abs_mul]
  have hu : |x+y| ≤ 12 := abs_le.mpr (by
    constructor <;> linarith [hx.1,hx.2,hy.1,hy.2])
  nlinarith [mul_le_mul h hu (abs_nonneg _) (by positivity)]

lemma Data.prod_close : |D.r*D.s-E.r*E.s| ≤ 6*h := by
  rw [show D.r*D.s-E.r*E.s = (D.r-E.r)*D.s + E.r*(D.s-E.s) by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul,abs_of_nonneg (by linarith [D.s_bd.1] : 0 ≤ D.s),
    abs_of_nonneg (by linarith [E.r_bd.1] : 0 ≤ E.r)]
  nlinarith [mul_le_mul (D.rad_close E).1 D.s_bd.2 (by linarith [D.s_bd.1]) D.width.1.le,
    mul_le_mul E.r_bd.2 (D.rad_close E).2 (abs_nonneg _) (by norm_num)]

lemma Data.time_bd : D.r+D.s ∈ Icc (0:ℝ) 6 := by
  constructor <;> linarith [D.r_bd.1,D.r_bd.2,D.s_bd.1,D.s_bd.2]

lemma Data.curvature :
    |D.r*D.s*(cos D.delta-1)-E.r*E.s*(cos E.delta-1)| ≤ 48*h^2 := by
  have h1 := sq_close D.time_bd E.time_bd (D.time_close E)
  have h2 := sq_close ⟨norm_nonneg _, D.Z_bd⟩ ⟨norm_nonneg _,E.Z_bd⟩
    ((abs_norm_sub_norm_le _ _).trans (D.center_close E))
  rw [Data.Z, Data.Z, center_norm, center_norm] at h2
  unfold Data.delta
  rw [abs_le] at h1 h2 ⊢
  constructor <;> linarith

end

section

variable {h a b : ℝ} {m N : ℕ} {z : Point} {p q : Label}
  (D : Data h a b m z p) (E : Data h a b m z q)

lemma Data.cos_close : |cos D.delta - cos E.delta| ≤ 48*h^2 + 3*h*E.delta^2 := by
  have h1 : 1 ≤ D.r*D.s := one_le_mul_of_one_le_of_one_le D.r_bd.1 D.s_bd.1
  have h2 : |(D.r*D.s-E.r*E.s)*(cos E.delta-1)| ≤ 3*h*E.delta^2 := by
    rw [abs_mul]
    have := mul_le_mul (D.prod_close E) (cos_one E.delta) (abs_nonneg _)
      (show 0 ≤ 6*h by linarith [D.width.1])
    linarith
  calc
    _ ≤ D.r*D.s*|cos D.delta-cos E.delta| :=
      le_mul_of_one_le_left (abs_nonneg _) h1
    _ = |D.r*D.s*(cos D.delta-1)-E.r*E.s*(cos E.delta-1)
        - (D.r*D.s-E.r*E.s)*(cos E.delta-1)| := by
      conv_lhs => rw [← abs_of_nonneg (by linarith : 0 ≤ D.r*D.s),← abs_mul]
      congr 1
      ring
    _ ≤ _ := (abs_sub _ _).trans (add_le_add (D.curvature E) h2)

lemma Data.separation :
    (D.delta+E.delta)*|D.delta-E.delta| ≤ 384*h^2 + 24*h*E.delta^2 := by
  linarith [cos_gap D.d_bd E.d_bd,D.cos_close E]

lemma Data.sep_uniform : |D.delta-E.delta| ≤ 500*h := by
  have hs := D.separation E
  have ht : E.delta ≤ 2 := by linarith [E.d_bd.2,pi_le_four]
  have hu := D.d_bd.1
  have hv := E.d_bd.1
  have hw := D.width.1
  by_cases hg : D.delta+E.delta ≤ h
  · rw [abs_le]
    constructor <;> linarith
  apply le_of_mul_le_mul_left _ (by linarith : 0 < D.delta+E.delta)
  have he : E.delta^2 ≤ 2*(D.delta+E.delta) := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_left he hw.le]

end

section

variable {h a b : ℝ} {m N : ℕ} {z : Point} {p q : Label}
  (D : Data h a b m z p) (E : Data h a b m z q)

noncomputable def Data.factor (D : Data h a b m z p) : ℂ :=
  D.r + (D.s:ℂ) * ray D.delta

lemma Data.factor_close :
    ‖D.factor-E.factor‖ ≤ 4*h^2 + h*E.delta + 3*|D.delta-E.delta| := by
  have ht : ‖((D.r+D.s-(E.r+E.s):ℝ):ℂ)‖ ≤ 4*h^2 := by
    rw [Complex.norm_real,Real.norm_eq_abs]
    exact D.time_close E
  have hu : ‖((D.s-E.s:ℝ):ℂ) * (ray E.delta-1)‖ ≤ h * E.delta := by
    rw [norm_mul, Complex.norm_real,Real.norm_eq_abs]
    exact mul_le_mul (D.rad_close E).2
      (by simpa [abs_of_nonneg E.d_bd.1] using ray_lip E.delta 0)
      (norm_nonneg _) D.width.1.le
  have hv : ‖(D.s:ℂ)*(ray D.delta - ray E.delta)‖ ≤ 3*|D.delta-E.delta| := by
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by linarith [D.s_bd.1])]
    exact mul_le_mul D.s_bd.2 (ray_lip _ _) (norm_nonneg _) (by norm_num)
  have he : D.factor-E.factor =
      ((D.r+D.s-(E.r+E.s):ℝ):ℂ) + ((D.s-E.s:ℝ):ℂ) * (ray E.delta-1)
      + (D.s:ℂ)*(ray D.delta - ray E.delta) := by
    unfold Data.factor
    push_cast
    ring
  rw [he]
  exact (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add ht hu)) hv)

lemma Data.direction :
    |D.u-E.u| ≤ 2*(8*h^2 + h*E.delta + 3*|D.delta-E.delta|) := by
  have he : (ray D.u-ray E.u)*D.factor =
      (D.Z-E.Z) + ray E.u*(E.factor-D.factor) := by
    simp only [Data.Z,center_factor,Data.factor,Data.delta]
    ring
  refine (ray_inv D.u_bd E.u_bd).trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
  calc
    _ ≤ ‖(ray D.u-ray E.u)*D.factor‖ := by
      rw [norm_mul]
      exact le_mul_of_one_le_right (norm_nonneg _) D.factor_bd
    _ ≤ _ := by
      rw [he]
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul,ray_norm,one_mul,norm_sub_rev E.factor]
      linarith [D.center_close E,D.factor_close E]

end

section

variable {h a b : ℝ} {m N : ℕ} {z : Point} {p q : Label}
  (D : Data h a b m z p) (E : Data h a b m z q)

lemma Data.uniform_angles : |D.u-E.u| ≤ 4000*h ∧ |D.v-E.v| ≤ 4000*h := by
  have hw := D.width.1
  have he : h*E.delta ≤ 2*h := by nlinarith [E.d_bd.2,pi_le_four]
  have hp : h^2 ≤ h := by nlinarith [D.width.2]
  have hu := D.direction E
  have hd := D.sep_uniform E
  constructor
  · linarith
  · have hb : |D.u-E.u| ≤ 3200*h := by linarith
    unfold Data.delta at hd
    rw [abs_le] at hd hb ⊢
    constructor <;> linarith

lemma index_le {i j : ℕ} {r s u v : ℝ}
    (hw : 0 < h) (ha : Sector h a i r u) (hb : Sector h a j s v)
    (he : |u-v| ≤ 4000*h) : i ≤ j + 4001 := by
  have hv := (abs_le.mp he).2
  have ht : (i:ℝ) ≤ j + 4001 := by
    exact le_of_mul_le_mul_right (by linarith [ha.2.2.1,hb.2.2.2.1]) hw
  exact_mod_cast ht

lemma Data.index_upper (D : Data h a b m z p) (E : Data h a b m z q) : p.1 ≤ q.1 + 4001 ∧ p.2 ≤ q.2 + 8002 := by
  obtain ⟨hu,hv⟩ := D.uniform_angles E
  have ha := index_le D.width.1 D.left E.left hu
  rw [abs_sub_comm] at hu
  have hb := index_le D.width.1 E.left D.left hu
  have hc := index_le D.width.1 D.right E.right hv
  unfold upper at hc
  omega

end

section

lemma cone_overlap {h a b : ℝ} (hw : h ∈ Ioc 0 1) (ha : a ∈ Icc 1 2)
    (hb : b ∈ Icc 1 2) (N m : ℕ) (z : Point) :
    F h a b N m z ≤ 10^10 := by
  by_cases he : (hits h a b N m z).Nonempty
  · obtain ⟨q,hq⟩ := he
    obtain ⟨E⟩ := data_of hw ha hb hq
    have hs : hits h a b N m z ⊆ Finset.Icc (q.1-4001) (q.1+4001) ×ˢ
        Finset.Icc (q.2-8002) (q.2+8002) := by
      intro p hp
      have D := Classical.choice (data_of hw ha hb hp)
      have hup := D.index_upper E
      have hlo := E.index_upper D
      simp only [Finset.mem_product,Finset.mem_Icc]
      omega
    apply (Finset.card_le_card hs).trans
    simp only [Finset.card_product,Nat.card_Icc]
    exact (Nat.mul_le_mul (show q.1+4001+1-(q.1-4001) ≤ 8003 by omega)
      (show q.2+8002+1-(q.2-8002) ≤ 16005 by omega)).trans (by norm_num)
  · simp [F,Finset.not_nonempty_iff_eq_empty.mp he]

/-! ## Sharper localization at intermediate separations -/

variable {m : ℕ}

lemma scale_bd (hm : 4 ≤ m) : scale m ∈ Ioc (0:ℝ) (1/4) := by
  have h : (4:ℝ) ≤ m := by exact_mod_cast hm
  unfold scale
  exact ⟨by positivity,one_div_le_one_div_of_le (by norm_num) h⟩

lemma scale_mul (hm : 4 ≤ m) : (m:ℝ) * scale m = 1 := by
  have h : (m:ℝ) ≠ 0 := by exact_mod_cast (show m ≠ 0 by omega)
  unfold scale
  field_simp

lemma fine_width (hm : 4 ≤ m) : scale m ^ 2 ∈ Ioc (0:ℝ) 1 := by
  obtain ⟨ha,hb⟩ := scale_bd hm
  exact ⟨by positivity,by nlinarith⟩

end

section

variable {m : ℕ} {z : Point} {p q : Label}
  (D : Data (scale m ^ 2) 1 1 m z p) (E : Data (scale m ^ 2) 1 1 m z q)

lemma Data.fine_sep (hm : 4 ≤ m) :
    scale m / 2 ≤ D.delta ∧ D.delta ≤ 2 * scale m := by
  have ht : (m:ℝ) * scale m ^ 2 = scale m := by
    rw [sq,← mul_assoc,scale_mul hm,one_mul]
  obtain ⟨ha,hb⟩ := scale_bd hm
  constructor <;> nlinarith [D.d_scale]

lemma Data.fine_gap (hm : 4 ≤ m) :
    |D.delta-E.delta| ≤ 1000 * scale m ^ 3 := by
  have h0 := (scale_bd hm).1
  have ht : E.delta^2 ≤ 4 * scale m ^ 2 := by
    nlinarith [E.d_bd.1, (E.fine_sep hm).2]
  have hp := mul_le_mul_of_nonneg_left ht (sq_nonneg (scale m))
  have hq : scale m / 2 ≤ D.delta+E.delta := by linarith [D.d_bd.1, (E.fine_sep hm).1]
  have h := D.separation E
  apply le_of_mul_le_mul_left _ (show 0 < scale m / 2 by positivity)
  nlinarith [mul_le_mul_of_nonneg_right hq (abs_nonneg (D.delta-E.delta)),
    show 0 ≤ scale m ^ 4 by positivity]

lemma Data.fine_angles (hm : 4 ≤ m) :
    |D.u-E.u| ≤ 8000*scale m^3 ∧ |D.v-E.v| ≤ 8000*scale m^3 := by
  obtain ⟨ha,hb⟩ := scale_bd hm
  have ht := mul_le_mul_of_nonneg_left (E.fine_sep hm).2 (sq_nonneg (scale m))
  have h := D.direction E
  have hd := D.fine_gap E hm
  have hu : |D.u-E.u| ≤ 7000*scale m^3 := by
    nlinarith [mul_le_mul_of_nonneg_left hb (show 0 ≤ scale m ^ 3 by positivity)]
  constructor
  · linarith [show 0 ≤ scale m^3 by positivity]
  · unfold Data.delta at hd
    rw [abs_le] at hd hu ⊢
    constructor <;> linarith

end

section

/-! ## Slabs containing the double overlaps -/

def slab (d t w : ℝ) : Set Point :=
  {z | ‖z.1-(ray t+ray w)‖ ≤ 6*d^2 ∧
    |(z.1 * conj (ray w)).re - z.2 - (cos (t-w)-1)| ≤ 30000*d^4}

lemma ray_approx {r u t d : ℝ} (hr : r ∈ Icc 1 (1+d^2)) (hu : |u-t| ≤ d^2) :
    ‖r • ray u - ray t‖ ≤ 2*d^2 := by
  have he : r • ray u - ray t = (r-1) • ray u + (ray u-ray t) := by
    rw [sub_smul,one_smul]
    abel
  rw [he]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul,Real.norm_eq_abs,ray_norm,mul_one,abs_of_nonneg (sub_nonneg.mpr hr.1)]
  linarith [ray_lip u t, hr.2]

lemma proj_close {d r s u v w : ℝ} {z : Point} (hn : Near (d^2) z r s u v) :
    |(z.1 * conj (ray w)).re - z.2
      - (r*(cos (u-w)-1) + s*(cos (v-w)-1))| ≤ 4*d^4 := by
  have hp : ((z.1 - center r s u v) * conj (ray w)).re =
      (z.1 * conj (ray w)).re - (r*cos (u-w) + s*cos (v-w)) := by
    simp only [center,sub_mul,add_mul,smul_mul_assoc,Complex.sub_re,Complex.add_re,
      Complex.smul_re,smul_eq_mul,proj]
  have hu := Complex.abs_re_le_norm ((z.1 - center r s u v) * conj (ray w))
  rw [hp,norm_mul,Complex.norm_conj,ray_norm,mul_one] at hu
  have hh := hu.trans (near_err hn).1
  have ht := (near_err hn).2
  rw [abs_le] at hh ht ⊢
  constructor <;> linarith

end

section

variable {r s d u v t w : ℝ}

lemma small_projection (hd : d ∈ Ioc (0:ℝ) (1/4))
    (hs : s ∈ Icc 1 (1+d^2)) (hv : |v-w| ≤ d^2) :
    |s*(cos (v-w)-1)| ≤ d^4 := by
  obtain ⟨h0,h1⟩ := hd
  have hu := cos_one (v-w)
  have hw : (v-w)^2 ≤ d^4 := by nlinarith [sq_abs (v-w),abs_nonneg (v-w)]
  rw [abs_mul]
  have hs' : |s| ≤ 2 := by rw [abs_le]; constructor <;> nlinarith [hs.1,hs.2]
  nlinarith [mul_le_mul hs' hu (abs_nonneg _) (by norm_num)]

lemma edge_projection (hd : d ∈ Ioc (0:ℝ) (1/4))
    (hr : r ∈ Icc 1 (1+d^2)) (hu : |u-t| ≤ d^2) (hv : |v-w| ≤ d^2)
    (hg : |v-u| ≤ 2*d) (he : |u-t| ≤ 8000*d^3) :
    |r*(cos (u-w)-1) - (cos (t-w)-1)| ≤ 25000*d^4 := by
  obtain ⟨h0,h1⟩ := hd
  rw [abs_le] at hg hu hv
  have hh : d^2 ≤ d/4 := by nlinarith
  have ha : |u-w + (t-w)| ≤ 6*d := abs_le.mpr (by constructor <;> linarith)
  have hb : |u-w - (t-w)| ≤ 8000*d^3 := by
    rwa [sub_sub_sub_cancel_right]
  have hcos : |cos (u-w)-cos (t-w)| ≤ 24000*d^4 := by
    have hh' := mul_le_mul ha hb (abs_nonneg _) (by positivity)
    linarith [cos_dist (u-w) (t-w)]
  have hx : (u-w)^2 ≤ 9*d^2 := by
    have hl : 0 ≤ 3*d-(u-w) := by linarith
    have hk : 0 ≤ 3*d+(u-w) := by linarith
    nlinarith [mul_nonneg hl hk]
  have hy : |r-1| ≤ d^2 := by rw [abs_le]; constructor <;> linarith [hr.1,hr.2]
  have hz := mul_le_mul hy ((cos_one (u-w)).trans (div_le_div_of_nonneg_right hx
    (by norm_num : (0:ℝ) ≤ 2))) (abs_nonneg _) (sq_nonneg _)
  rw [← abs_mul] at hz
  rw [abs_le] at hz hcos ⊢
  constructor <;> linarith [show 0 ≤ d^4 by positivity]

end

section

lemma in_slab {r s d u v t w : ℝ} {z : Point} (hd : d ∈ Ioc (0:ℝ) (1/4))
    (hn : Near (d^2) z r s u v) (hr : r ∈ Icc 1 (1+d^2)) (hs : s ∈ Icc 1 (1+d^2))
    (hu : |u-t| ≤ d^2) (hv : |v-w| ≤ d^2) (hg : |v-u| ≤ 2*d)
    (he : |u-t| ≤ 8000*d^3) :
    z ∈ slab d t w := by
  constructor
  · refine (norm_sub_le_norm_sub_add_norm_sub z.1 (center r s u v) _).trans ?_
    have hh : ‖center r s u v - (ray t + ray w)‖ ≤ 4*d^2 := by
      rw [center, add_sub_add_comm]
      exact (norm_add_le _ _).trans (by linarith [ray_approx hr hu, ray_approx hs hv])
    have hd2 : d^2 ≤ 1 := by nlinarith [hd.1,hd.2]
    nlinarith [mul_le_mul_of_nonneg_right hd2 (sq_nonneg d), (near_err hn).1]
  · have h1 := edge_projection hd hr hu hv hg he
    have h2 := small_projection hd hs hv
    have h3 := proj_close (w := w) hn
    rw [abs_le] at h1 h2 h3 ⊢
    constructor <;> linarith [show 0 ≤ d^4 by positivity]

def edge (h : ℝ) (i : ℕ) (e : Bool) := ((i:ℝ) + if e then 1 else 0) * h

lemma Sector.edge_dist {h a r u : ℝ} {i : ℕ} (hu : Sector h a i r u)
    (e : Bool) : |u - edge h i e| ≤ h := by
  have h1 := hu.2.2.1
  have h2 := hu.2.2.2.1
  cases e <;> simp only [edge, Bool.false_eq_true, ↓reduceIte,abs_le] <;>
    constructor <;> linarith

lemma edge_hit {h a r s u v t : ℝ} {i j : ℕ} (hh : 0 < h)
    (hu : Sector h a i r u) (hv : Sector h a j s v) (hij : i ≠ j)
    (he : |u-v| ≤ t) : ∃ e, |u - edge h i e| ≤ t := by
  rw [abs_le] at he
  rcases lt_or_gt_of_ne hij with hlt|hlt
  · have h0 : (i:ℝ)+1 ≤ j := by exact_mod_cast hlt
    refine ⟨true,abs_le.mpr ?_⟩
    simp only [edge,↓reduceIte]
    constructor <;> linarith [mul_le_mul_of_nonneg_right h0 hh.le,hu.2.2.2.1,hv.2.2.1]
  · have h0 : (j:ℝ)+1 ≤ i := by exact_mod_cast hlt
    refine ⟨false,abs_le.mpr ?_⟩
    simp only [edge,Bool.false_eq_true,↓reduceIte]
    constructor <;> linarith [mul_le_mul_of_nonneg_right h0 hh.le,hu.2.2.1,hv.2.2.2.1]

end

section

def cell (m : ℕ) (p : Label) (k : Bool × Bool) : Set Point :=
  let i := if k.1 then p.1 else upper m p
  let j := if k.1 then upper m p else p.1
  slab (scale m) (edge (scale m^2) i k.2) (edge (scale m^2) j false)

lemma double_cell {m : ℕ} {z : Point} {p q : Label} (hm : 4 ≤ m)
    (D : Data (scale m ^ 2) 1 1 m z p) (E : Data (scale m ^ 2) 1 1 m z q)
    (hpq : p ≠ q) : ∃ k, z ∈ cell m p k := by
  have hu := D.left
  have hv := D.right
  have hr : D.r ∈ Icc 1 (1+scale m^2) := ⟨hu.1,hu.2.1⟩
  have hs : D.s ∈ Icc 1 (1+scale m^2) := ⟨hv.1,hv.2.1⟩
  have hd := scale_bd hm
  have hg : |D.v-D.u| ≤ 2*scale m := by
    change |D.delta| ≤ _
    rw [abs_of_nonneg D.d_bd.1]
    exact (D.fine_sep hm).2
  by_cases he : p.1 = q.1
  · have hj : upper m p ≠ upper m q := by
      intro hj
      unfold upper at hj
      exact hpq (Prod.ext he (by omega))
    obtain ⟨e,he⟩ := edge_hit (fine_width hm).1 hv E.right hj (D.fine_angles E hm).2
    have hn : Near (scale m^2) z D.s D.r D.v D.u := by
      simpa only [Near, center, add_comm D.r, add_comm (D.r • ray D.u)] using D.near
    rw [abs_sub_comm] at hg
    exact ⟨(false,e),in_slab hd hn hs hr (hv.edge_dist e) (hu.edge_dist false) hg he⟩
  · obtain ⟨e,he⟩ := edge_hit (fine_width hm).1 hu E.left he (D.fine_angles E hm).1
    exact ⟨(true,e),in_slab hd D.near hr hs (hu.edge_dist e) (hv.edge_dist false) hg he⟩

end

section

open Metric

lemma slab_m (d t w : ℝ) : MeasurableSet (slab d t w) := by
  unfold slab
  rw [Set.ofPred_and]
  exact (measurableSet_le (by fun_prop) measurable_const).inter
    (measurableSet_le (by fun_prop) measurable_const)

lemma slab_volume (d t w : ℝ) :
    volume (slab d t w) ≤ ENNReal.ofReal (10^7*d^8) := by
  let B := closedBall (ray t+ray w) (6*d^2)
  let R := 30000*d^4
  have hm : MeasurableSet B := isClosed_closedBall.measurableSet
  rw [Measure.volume_eq_prod ℂ ℝ, Measure.prod_apply (slab_m _ _ _)]
  calc
    _ ≤ ∫⁻ x : ℂ, B.indicator (fun _ => ENNReal.ofReal (2*R)) x := by
      apply lintegral_mono
      intro x
      by_cases hx : x ∈ B
      · rw [indicator_of_mem hx,← Real.volume_closedBall
          ((x * conj (ray w)).re - (cos (t-w)-1)) R]
        apply measure_mono
        intro y hy
        have he : |(x * conj (ray w)).re - y - (cos (t-w)-1)| ≤ R := hy.2
        rw [mem_closedBall,Real.dist_eq,abs_le]
        rw [abs_le] at he
        constructor <;> linarith
      · rw [indicator_of_notMem hx]
        have he : Prod.mk x ⁻¹' slab d t w = ∅ := eq_empty_of_forall_notMem
          (fun _ hy => hx (by rw [show B = closedBall _ _ from rfl,mem_closedBall,dist_eq_norm]
                              exact hy.1))
        simp only [he,measure_empty,le_refl]
    _ ≤ _ := by
      rw [lintegral_indicator_const hm]
      unfold B R
      rw [Complex.volume_closedBall]
      have hp : (NNReal.pi:ℝ≥0∞) ≤ ENNReal.ofReal 4 := by
        rw [ENNReal.ofReal]
        exact ENNReal.coe_le_coe.mpr (by
          change Real.pi ≤ ((Real.toNNReal 4 : NNReal) : ℝ)
          rw [Real.coe_toNNReal _ (by norm_num)]
          exact Real.pi_le_four)
      refine le_trans (mul_le_mul_right (mul_le_mul_right hp _) _) ?_
      rw [← ENNReal.ofReal_pow (by positivity),
        ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
      apply ENNReal.ofReal_le_ofReal
      nlinarith [show 0 ≤ d^8 by positivity]

end

section

def four : Finset Label := {(0,1),(0,2),(1,0),(1,1)}

lemma four_spec {m : ℕ} (hm : 4 ≤ m) {p : Label} (hp : p ∈ four) :
    p.1 ≤ 1 ∧ p.2 < m ∧ m+1 ≤ upper m p ∧ upper m p ≤ m+2 := by
  simp only [four,Finset.mem_insert,Finset.mem_singleton] at hp
  rcases hp with rfl|rfl|rfl|rfl <;> simp [upper] <;> omega

lemma four_hits {m : ℕ} (hm : 4 ≤ m) {z : Point}
    (hz : Near (scale m^2) z 1 1 (scale m^2) (((m:ℝ)+2)*scale m^2)) :
    4 ≤ height m z := by
  have hcard : four.card = 4 := by decide
  unfold height F
  rw [← hcard]
  apply Finset.card_le_card
  intro p hp
  obtain ⟨h1,h2,h3,h4⟩ := four_spec hm hp
  have h1' : (p.1:ℝ) ≤ 1 := by exact_mod_cast h1
  have h3' : (m:ℝ)+1 ≤ upper m p := by exact_mod_cast h3
  have h4' : (upper m p:ℝ) ≤ m+2 := by exact_mod_cast h4
  have hh := sq_nonneg (scale m)
  have hs : ((m:ℝ)+3)*scale m^2 ≤ π/2 := by
    have ht : (m:ℝ)*scale m^2 = scale m := by rw [sq,← mul_assoc,scale_mul hm,one_mul]
    obtain ⟨ha,hb⟩ := scale_bd hm
    nlinarith [pi_gt_three]
  refine mem_hits.mpr ⟨⟨by nlinarith,h2⟩,1,1,_,_,?_,?_,hz⟩
  · refine ⟨le_rfl,by linarith,?_,?_,?_⟩ <;>
      nlinarith [Nat.cast_nonneg (α := ℝ) p.1, mul_le_mul_of_nonneg_right h1' hh,
        (fine_width hm).2, (scale_bd hm).1, (scale_bd hm).2, pi_gt_three]
  · refine ⟨le_rfl,by linarith,?_,?_,?_⟩ <;>
      linarith [mul_le_mul_of_nonneg_right h3' hh,mul_le_mul_of_nonneg_right h4' hh]

end

section

lemma peak_lower {m : ℕ} (hm : 4 ≤ m) : 4 ≤ peak m := by
  have hh := fine_width hm
  have he : ∀ᵐ z ∂volume, height m z ≤ peak m := by
    apply Nat.sInf_mem (s := {q : ℕ | ∀ᵐ z ∂volume, height m z ≤ q})
    exact ⟨10^10,ae_of_all _ (fun z => cone_overlap hh (by exact ⟨le_rfl, by norm_num⟩)
      (by exact ⟨le_rfl, by norm_num⟩) _ _ z)⟩
  let h := scale m^2
  let v := ((m:ℝ)+2)*h
  let c := center 1 1 h v
  let O := {z : Point | ‖z.1-c‖^2 + (z.2-(1+1))^2 < (2*h^2)^2}
  have hO : IsOpen O := isOpen_lt (by fun_prop) continuous_const
  have hne : O.Nonempty := by
    refine ⟨(c,1+1),?_⟩
    have hh' : 0 < h := hh.1
    simp [O]
    positivity
  have hz : (volume : Measure Point) O ≠ 0 := (hO.measure_pos volume hne).ne'
  by_contra! hbad
  refine hz (measure_mono_null ?_ (ae_iff.mp he))
  intro z hzo
  exact not_le.mpr (hbad.trans_le (four_hits hm (le_of_lt hzo)))

lemma omega_cover {m : ℕ} (hm : 4 ≤ m) :
    Omega m ⊆ ⋃ p ∈ labels (2*m^2) m, ⋃ k : Bool × Bool, cell m p k := by
  intro z hz
  change peak m ≤ 2 * height m z at hz
  have h : 1 < height m z := by have := peak_lower hm; omega
  obtain ⟨p,hp,q,hq,hpq⟩ := Finset.one_lt_card.mp h
  have hb : (1:ℝ) ∈ Icc 1 2 := ⟨le_rfl,by norm_num⟩
  obtain ⟨D⟩ := data_of (fine_width hm) hb hb hp
  obtain ⟨E⟩ := data_of (fine_width hm) hb hb hq
  obtain ⟨k,hk⟩ := double_cell hm D E hpq
  exact mem_iUnion.mpr ⟨p,mem_iUnion.mpr ⟨by
    simpa [labels] using (mem_hits.mp hp).1, mem_iUnion.mpr ⟨k,hk⟩⟩⟩

end

lemma omega_volume {m : ℕ} (hm : 4 ≤ m) :
    volume (Omega m) ≤ ENNReal.ofReal (10^12 * scale m ^ 5) := by
  refine (measure_mono (omega_cover hm)).trans ?_
  refine (measure_biUnion_finset_le _ _).trans ?_
  let c := ENNReal.ofReal (10^7 * scale m ^ 8)
  calc
    _ ≤ ∑ _p ∈ labels (2*m^2) m, ∑ _k : Bool × Bool, c := by
      refine Finset.sum_le_sum fun p _ => ?_
      refine (measure_iUnion_fintype_le volume (cell m p)).trans ?_
      exact Finset.sum_le_sum fun k _ => slab_volume _ _ _
    _ = ENNReal.ofReal (8 * 10^7 * scale m ^ 5) := by
      simp only [labels,Finset.sum_const, Finset.card_product, Finset.card_range,
        Finset.card_univ,Fintype.card_prod,Fintype.card_bool,nsmul_eq_mul,c]
      rw [← ENNReal.ofReal_natCast,← ENNReal.ofReal_natCast,
        ← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_mul (by positivity)]
      congr 1
      push_cast
      calc
        _ = 8 * 10^7 * scale m ^ 5 * ((m:ℝ)*scale m)^3 := by ring
        _ = _ := by rw [scale_mul hm]; ring
    _ ≤ _ := ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (by norm_num) (by
      have := (scale_bd hm).1
      positivity))

end OMA.S_mo_508711

open OMA.S_mo_508711

theorem OMA.solution : type_of% @OMA.S_mo_508711.main := by
  exact ⟨fun _ _ _ h0 h1 ha hb N m _ z => cone_overlap ⟨h0,h1⟩ ha hb N m z,
    fun _ hm => ⟨peak_lower hm,omega_volume hm⟩⟩
