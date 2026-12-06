import OMAStatements.S_mo_336522

namespace MoAux

open OMA.S_mo_336522
open scoped RealInnerProductSpace

abbrev v3 (x y z : ℝ) : E3 := !₂[x, y, z]

theorem inner_v3 (a b c x y z : ℝ) : ⟪v3 a b c, v3 x y z⟫ = a * x + b * y + c * z := by
  simp [inner, Fin.sum_univ_three]
  ring

theorem cross_v3 (a b c x y z : ℝ) :
    cross (v3 a b c) (v3 x y z) = v3 (b*z - c*y) (c*x - a*z) (a*y - b*x) := by
  ext i
  fin_cases i <;> simp [cross, crossProduct]

@[simp] theorem v3_ext (a b c x y z : ℝ) : v3 a b c = v3 x y z ↔ a = x ∧ b = y ∧ c = z := by
  constructor
  · intro h
    have h0 := congrArg (fun p : E3 => p 0) h
    have h1 := congrArg (fun p : E3 => p 1) h
    have h2 := congrArg (fun p : E3 => p 2) h
    simp at h0 h1 h2
    exact ⟨h0, h1, h2⟩
  · rintro ⟨rfl, rfl, rfl⟩; rfl

theorem v3_add (a b c x y z : ℝ) : v3 a b c + v3 x y z = v3 (a+x) (b+y) (c+z) := by
  ext i; fin_cases i <;> simp
theorem v3_smul (t a b c : ℝ) : t • v3 a b c = v3 (t*a) (t*b) (t*c) := by
  ext i; fin_cases i <;> simp
theorem v3_sub (a b c x y z : ℝ) : v3 a b c - v3 x y z = v3 (a-x) (b-y) (c-z) := by
  ext i; fin_cases i <;> simp

theorem v3_eta (p : E3) : p = v3 (p 0) (p 1) (p 2) := by
  ext i; fin_cases i <;> simp

theorem norm_v3 (x y z : ℝ) : ‖v3 x y z‖ = √(x^2 + y^2 + z^2) := by
  rw [EuclideanSpace.norm_eq]
  simp [Fin.sum_univ_three]

theorem cos_tt : Real.cos (2 * Real.pi / 3) = -1/2 := by
  have : 2 * Real.pi / 3 = Real.pi - Real.pi / 3 := by ring
  rw [this, Real.cos_pi_sub, Real.cos_pi_div_three]; norm_num
theorem sin_tt : Real.sin (2 * Real.pi / 3) = √3/2 := by
  have : 2 * Real.pi / 3 = Real.pi - Real.pi / 3 := by ring
  rw [this, Real.sin_pi_sub, Real.sin_pi_div_three]

theorem rotAbout_v3 (c1 c2 c3 e1 e2 e3 x y z : ℝ) :
   rotAbout (v3 c1 c2 c3) ((√3)⁻¹ • v3 e1 e2 e3) (2 * Real.pi / 3) (v3 x y z) =
    v3 (c1 + (-1/2) * (x-c1) + (1/2) * (e2*(z-c3) - e3*(y-c2)) + (1/2) * (e1*(x-c1)+e2*(y-c2)+e3*(z-c3)) * e1)
       (c2 + (-1/2) * (y-c2) + (1/2) * (e3*(x-c1) - e1*(z-c3)) + (1/2) * (e1*(x-c1)+e2*(y-c2)+e3*(z-c3)) * e2)
       (c3 + (-1/2) * (z-c3) + (1/2) * (e1*(y-c2) - e2*(x-c1)) + (1/2) * (e1*(x-c1)+e2*(y-c2)+e3*(z-c3)) * e3) := by
  have h3 : (√3)^2 = 3 := Real.sq_sqrt (by norm_num)
  have h3p : 0 < √3 := by positivity
  unfold rotAbout rotAxis
  rw [v3_sub, cos_tt, sin_tt, v3_smul, v3_smul, cross_v3, inner_v3, v3_smul]
  simp only [v3_add, v3_smul, v3_sub]
  rw [v3_ext]
  have key : (√3)⁻¹ * (√3) = 1 := by field_simp
  refine ⟨?_, ?_, ?_⟩
  · field_simp
    simp only [h3]; ring
  · field_simp
    simp only [h3]; ring
  · field_simp
    simp only [h3]; ring

theorem collinear_hull_of {A : Set E3} (h : Collinear ℝ A) : Collinear ℝ (convexHull ℝ A) := by
  rw [collinear_iff_exists_forall_eq_smul_vadd] at h ⊢
  obtain ⟨p0, v, hv⟩ := h
  refine ⟨p0, v, ?_⟩
  have hc : Convex ℝ {x : E3 | ∃ r : ℝ, x = r • v +ᵥ p0} := by
    intro x hx y hy a b ha hb hab
    obtain ⟨r, rfl⟩ := hx
    obtain ⟨s, rfl⟩ := hy
    refine ⟨a * r + b * s, ?_⟩
    have : p0 = (a + b) • p0 := by rw [hab, one_smul]
    simp only [vadd_eq_add]
    calc a • (r • v + p0) + b • (s • v + p0) = (a * r + b * s) • v + (a + b) • p0 := by module
      _ = _ := by rw [← this]
  exact fun p hp => convexHull_min (fun x hx => hv x hx) hc hp

theorem inner_isLinear (w : E3) : IsLinearMap ℝ (fun y : E3 => ⟪y, w⟫) :=
  ⟨fun x y => inner_add_left x y w, fun c x => real_inner_smul_left x w c⟩

theorem face_hull_eq {S A B : Set E3} (w : E3) (M : ℝ) (hS : S = A ∪ B)
    (hA : ∀ s ∈ A, ⟪s, w⟫ = M) (hB : ∀ s ∈ B, ⟪s, w⟫ < M) (hne : A.Nonempty) :
    face (convexHull ℝ S) w = convexHull ℝ A := by
  have hle : ∀ y ∈ convexHull ℝ S, ⟪y, w⟫ ≤ M := by
    intro y hy
    have hconv : Convex ℝ {y : E3 | ⟪y, w⟫ ≤ M} := convex_halfSpace_le (inner_isLinear w) M
    refine convexHull_min ?_ hconv hy
    intro s hs
    rw [hS] at hs
    rcases hs with hs | hs
    · exact (hA s hs).le
    · exact (hB s hs).le
  have hAS : convexHull ℝ A ⊆ convexHull ℝ S := convexHull_mono (by rw [hS]; exact Set.subset_union_left)
  have hconvEq : Convex ℝ {y : E3 | ⟪y, w⟫ = M} := convex_hyperplane (inner_isLinear w) M
  ext x
  constructor
  · rintro ⟨hxS, hx⟩
    obtain ⟨s0, hs0⟩ := hne
    have h1 : M ≤ ⟪x, w⟫ := by
      rw [← hA s0 hs0]; exact hx s0 (hAS (subset_convexHull ℝ A hs0))
    have h2 := hle x hxS
    have hxM : ⟪x, w⟫ = M := le_antisymm h2 h1
    rcases Set.eq_empty_or_nonempty B with hB0 | hBne
    · subst hB0
      simpa [hS] using hxS
    · rw [hS, convexHull_union ⟨s0, hs0⟩ hBne] at hxS
      simp only [convexJoin, Set.mem_iUnion, exists_prop] at hxS
      obtain ⟨a, ha, b, hb, hxab⟩ := hxS
      have hbB : ⟪b, w⟫ < M := by
        have hconv : Convex ℝ {y : E3 | ⟪y, w⟫ < M} := convex_halfSpace_lt (inner_isLinear w) M
        exact convexHull_min hB hconv hb
      have haA : ⟪a, w⟫ = M := convexHull_min hA hconvEq ha
      obtain ⟨p, q, hp, hq, hpq, hxe⟩ := hxab
      have hin : ⟪x, w⟫ = p * ⟪a, w⟫ + q * ⟪b, w⟫ := by
        rw [← hxe, inner_add_left, real_inner_smul_left, real_inner_smul_left]
      have hq0 : q = 0 := by
        rw [haA, hxM] at hin
        have hp' : p = 1 - q := by linarith
        rw [hp'] at hin
        have : q * (M - ⟪b, w⟫) = 0 := by linarith
        rcases mul_eq_zero.1 this with h | h
        · exact h
        · linarith
      have hp1 : p = 1 := by linarith
      subst hq0; subst hp1
      simpa [← hxe] using ha
  · intro hx
    refine ⟨hAS hx, fun y hy => ?_⟩
    have := convexHull_min hA hconvEq hx
    have this : ⟪x, w⟫ = M := this
    rw [this]; exact hle y hy

theorem face_smul (P : Set E3) (w : E3) (t : ℝ) (ht : 0 < t) : face P (t • w) = face P w := by
  ext x
  constructor
  · rintro ⟨hx, h⟩
    refine ⟨hx, fun y hy => ?_⟩
    have := h y hy
    rw [real_inner_smul_right, real_inner_smul_right] at this
    exact le_of_mul_le_mul_left this ht
  · rintro ⟨hx, h⟩
    refine ⟨hx, fun y hy => ?_⟩
    rw [real_inner_smul_right, real_inner_smul_right]
    exact mul_le_mul_of_nonneg_left (h y hy) ht.le

end MoAux

namespace MoAux

open OMA.S_mo_336522
open scoped RealInnerProductSpace

def vx : ℕ → ℝ
  | 0 => 3 | 1 => 3 | 2 => (-3) | 3 => (-3) | 4 => 1 | 5 => 1 | 6 => (-1) | 7 => (-1) | 8 => 1 | 9 => 1 | 10 => (-1) | _ => (-1)
def vy : ℕ → ℝ
  | 0 => 1 | 1 => (-1) | 2 => 1 | 3 => (-1) | 4 => 3 | 5 => (-3) | 6 => 3 | 7 => (-3) | 8 => 1 | 9 => (-1) | 10 => 1 | _ => (-1)
def vz : ℕ → ℝ
  | 0 => 1 | 1 => (-1) | 2 => (-1) | 3 => 1 | 4 => 1 | 5 => (-1) | 6 => (-1) | 7 => 1 | 8 => 3 | 9 => (-3) | 10 => (-3) | _ => 3

def V (n : ℕ) : E3 := v3 (vx n) (vy n) (vz n)

def Sset : Set E3 :=
  {v3 3 1 1, v3 3 (-1) (-1), v3 (-3) 1 (-1), v3 (-3) (-1) 1, v3 1 3 1, v3 1 (-3) (-1),
   v3 (-1) 3 (-1), v3 (-1) (-3) 1, v3 1 1 3, v3 1 (-1) (-3), v3 (-1) 1 (-3), v3 (-1) (-1) 3}

def P0 : Set E3 := convexHull ℝ Sset

theorem Sset_iff (x : E3) : x ∈ Sset ↔ ∃ n < 12, x = V n := by
  constructor
  · intro h
    simp only [Sset, Set.mem_insert_iff, Set.mem_singleton_iff] at h
    rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact ⟨0, by norm_num, by simp [V, vx, vy, vz]⟩
    · exact ⟨1, by norm_num, by simp [V, vx, vy, vz]⟩
    · exact ⟨2, by norm_num, by simp [V, vx, vy, vz]⟩
    · exact ⟨3, by norm_num, by simp [V, vx, vy, vz]⟩
    · exact ⟨4, by norm_num, by simp [V, vx, vy, vz]⟩
    · exact ⟨5, by norm_num, by simp [V, vx, vy, vz]⟩
    · exact ⟨6, by norm_num, by simp [V, vx, vy, vz]⟩
    · exact ⟨7, by norm_num, by simp [V, vx, vy, vz]⟩
    · exact ⟨8, by norm_num, by simp [V, vx, vy, vz]⟩
    · exact ⟨9, by norm_num, by simp [V, vx, vy, vz]⟩
    · exact ⟨10, by norm_num, by simp [V, vx, vy, vz]⟩
    · exact ⟨11, by norm_num, by simp [V, vx, vy, vz]⟩
  · rintro ⟨n, hn, rfl⟩
    interval_cases n <;> simp [Sset, V, vx, vy, vz]

theorem inner_v3_left (x y z : ℝ) (u : E3) : ⟪v3 x y z, u⟫ = x * u 0 + y * u 1 + z * u 2 := by
  simp [inner, Fin.sum_univ_three]
  ring

theorem inner_V (n : ℕ) (u : E3) : ⟪V n, u⟫ = vx n * u 0 + vy n * u 1 + vz n * u 2 :=
  inner_v3_left _ _ _ _

set_option maxHeartbeats 8000000 in
theorem key (a b c M : ℝ) (hmax : ∀ t < 12, vx t * a + vy t * b + vz t * c ≤ M)
    (i j k : ℕ) (hij : i < j) (hjk : j < k) (hk12 : k < 12)
    (hi : vx i * a + vy i * b + vz i * c = M) (hj : vx j * a + vy j * b + vz j * c = M)
    (hk : vx k * a + vy k * b + vz k * c = M) : a ^ 2 = b ^ 2 ∧ b ^ 2 = c ^ 2 := by
  have h0 := hmax 0 (by norm_num)
  have h1 := hmax 1 (by norm_num)
  have h2 := hmax 2 (by norm_num)
  have h3 := hmax 3 (by norm_num)
  have h4 := hmax 4 (by norm_num)
  have h5 := hmax 5 (by norm_num)
  have h6 := hmax 6 (by norm_num)
  have h7 := hmax 7 (by norm_num)
  have h8 := hmax 8 (by norm_num)
  have h9 := hmax 9 (by norm_num)
  have h10 := hmax 10 (by norm_num)
  have h11 := hmax 11 (by norm_num)
  simp only [vx, vy, vz] at h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11
  clear hmax
  have hj12 : j < 12 := by omega
  have hi12 : i < 12 := by omega
  interval_cases i <;> interval_cases j <;> interval_cases k <;>
    simp only [vx, vy, vz] at hi hj hk
  all_goals first
    | (have e1 : a = 0 := by linarith
       have e2 : b = 0 := by linarith
       have e3 : c = 0 := by linarith
       subst e1 e2 e3; norm_num)
    | (have e1 : b = a := by linarith
       have e2 : c = a := by linarith
       subst e1 e2; norm_num)
    | (have e1 : b = a := by linarith
       have e2 : c = -a := by linarith
       subst e1 e2; norm_num)
    | (have e1 : b = -a := by linarith
       have e2 : c = a := by linarith
       subst e1 e2; norm_num)
    | (have e1 : b = -a := by linarith
       have e2 : c = -a := by linarith
       subst e1 e2; norm_num)


theorem key_sym (a b c M : ℝ) (hmax : ∀ t < 12, vx t * a + vy t * b + vz t * c ≤ M)
    (i j k : ℕ) (hi12 : i < 12) (hj12 : j < 12) (hk12 : k < 12)
    (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k)
    (hi : vx i * a + vy i * b + vz i * c = M) (hj : vx j * a + vy j * b + vz j * c = M)
    (hk : vx k * a + vy k * b + vz k * c = M) : a ^ 2 = b ^ 2 ∧ b ^ 2 = c ^ 2 := by
  rcases lt_or_gt_of_ne hij with h1 | h1 <;> rcases lt_or_gt_of_ne hjk with h2 | h2 <;>
    rcases lt_or_gt_of_ne hik with h3 | h3
  · exact key a b c M hmax i j k h1 h2 hk12 hi hj hk
  · omega
  · exact key a b c M hmax i k j h3 h2 hj12 hi hk hj
  · exact key a b c M hmax k i j h3 h1 hj12 hk hi hj
  · exact key a b c M hmax j i k h1 h3 hk12 hj hi hk
  · exact key a b c M hmax j k i h2 h3 hi12 hj hk hi
  · omega
  · exact key a b c M hmax k j i h2 h1 hi12 hk hj hi

theorem classify (u : E3) (hnc : ¬ Collinear ℝ (face P0 u)) :
    u 0 ^ 2 = u 1 ^ 2 ∧ u 1 ^ 2 = u 2 ^ 2 := by
  obtain ⟨i0, hi0, hmax0⟩ := Finset.exists_max_image (Finset.range 12) (fun n => ⟪V n, u⟫)
    ⟨0, by simp⟩
  have hi0' : i0 < 12 := by simpa using hi0
  have hmax : ∀ n < 12, ⟪V n, u⟫ ≤ ⟪V i0, u⟫ := fun n hn => hmax0 n (by simpa using hn)
  set M := ⟪V i0, u⟫ with hM
  let A : Set E3 := {p | ∃ n < 12, V n = p ∧ ⟪V n, u⟫ = M}
  let B : Set E3 := {p | ∃ n < 12, V n = p ∧ ⟪V n, u⟫ < M}
  have hS : Sset = A ∪ B := by
    ext p
    rw [Sset_iff]
    constructor
    · rintro ⟨n, hn, rfl⟩
      rcases (hmax n hn).eq_or_lt with h | h
      · exact Or.inl ⟨n, hn, rfl, h⟩
      · exact Or.inr ⟨n, hn, rfl, h⟩
    · rintro (⟨n, hn, rfl, _⟩ | ⟨n, hn, rfl, _⟩)
      · exact ⟨n, hn, rfl⟩
      · exact ⟨n, hn, rfl⟩
  have hface : face P0 u = convexHull ℝ A :=
    face_hull_eq u M hS (fun s ⟨n, _, hn, h⟩ => hn ▸ h) (fun s ⟨n, _, hn, h⟩ => hn ▸ h)
      ⟨V i0, i0, hi0', rfl, rfl⟩
  rw [hface] at hnc
  have hAnc : ¬ Collinear ℝ A := fun h => hnc (collinear_hull_of h)
  have h3 : ∃ p ∈ A, ∃ q ∈ A, ∃ r ∈ A, p ≠ q ∧ q ≠ r ∧ p ≠ r := by
    by_contra hcon
    push_neg at hcon
    apply hAnc
    rcases A.eq_empty_or_nonempty with h | ⟨p, hp⟩
    · rw [h]; exact collinear_empty ℝ E3
    · by_cases hall : ∀ r ∈ A, r = p
      · exact (collinear_singleton ℝ p).subset (fun r hr => hall r hr)
      · push_neg at hall
        obtain ⟨q, hq, hqp⟩ := hall
        refine (collinear_pair ℝ p q).subset (fun r hr => ?_)
        by_contra hr'
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hr'
        have := hcon p hp q hq r hr (Ne.symm hqp) (Ne.symm hr'.2)
        exact hr'.1 this.symm
  obtain ⟨p, ⟨i, hi, rfl, hiM⟩, q, ⟨j, hj, rfl, hjM⟩, r, ⟨k, hk, rfl, hkM⟩, hpq, hqr, hpr⟩ := h3
  have hij : i ≠ j := fun h => hpq (by rw [h])
  have hjk : j ≠ k := fun h => hqr (by rw [h])
  have hik : i ≠ k := fun h => hpr (by rw [h])
  simp only [inner_V] at hmax hiM hjM hkM
  exact key_sym (u 0) (u 1) (u 2) M (fun t ht => hmax t ht) i j k hi hj hk hij hjk hik hiM hjM hkM

end MoAux

namespace MoAux

open OMA.S_mo_336522
open scoped RealInnerProductSpace

noncomputable def uvec (e1 e2 e3 : ℝ) : E3 := (√3)⁻¹ • v3 e1 e2 e3

noncomputable def thet : ℝ := 2 * Real.pi / 3

theorem rot_isometry (c1 c2 c3 e1 e2 e3 : ℝ) (he : e1^2 + e2^2 + e3^2 = 3) :
    Isometry (rotAbout (v3 c1 c2 c3) (uvec e1 e2 e3) thet) := by
  apply Isometry.of_dist_eq
  intro x y
  rw [dist_eq_norm, dist_eq_norm]
  rw [v3_eta x, v3_eta y]
  unfold thet uvec
  rw [rotAbout_v3, rotAbout_v3, v3_sub, v3_sub, norm_v3, norm_v3]
  congr 1
  linear_combination (1/4 * ((x 0 - y 0)^2 + (x 1 - y 1)^2 + (x 2 - y 2)^2)
    + 1/4 * (e1 * (x 0 - y 0) + e2 * (x 1 - y 1) + e3 * (x 2 - y 2))^2) * he

noncomputable def refl (e1 e2 e3 M : ℝ) (x : E3) : E3 :=
  v3 (x 0 - (2/3) * (e1 * x 0 + e2 * x 1 + e3 * x 2 - M) * e1)
     (x 1 - (2/3) * (e1 * x 0 + e2 * x 1 + e3 * x 2 - M) * e2)
     (x 2 - (2/3) * (e1 * x 0 + e2 * x 1 + e3 * x 2 - M) * e3)

theorem refl_isometry (e1 e2 e3 M : ℝ) (he : e1^2 + e2^2 + e3^2 = 3) :
    Isometry (refl e1 e2 e3 M) := by
  apply Isometry.of_dist_eq
  intro x y
  rw [dist_eq_norm, dist_eq_norm]
  have hxy : x - y = v3 (x 0 - y 0) (x 1 - y 1) (x 2 - y 2) := by
    ext i; fin_cases i <;> simp
  rw [hxy, norm_v3]
  unfold refl
  rw [v3_sub, norm_v3]
  congr 1
  linear_combination (4/9 * (e1 * (x 0 - y 0) + e2 * (x 1 - y 1) + e3 * (x 2 - y 2))^2) * he

theorem rotAxis_add (u : E3) (θ : ℝ) (x y : E3) :
    rotAxis u θ (x + y) = rotAxis u θ x + rotAxis u θ y := by
  ext i
  fin_cases i <;> simp [rotAxis, cross, crossProduct, inner, Fin.sum_univ_three] <;> ring

theorem rotAxis_smul (u : E3) (θ : ℝ) (t : ℝ) (x : E3) :
    rotAxis u θ (t • x) = t • rotAxis u θ x := by
  ext i
  fin_cases i <;> simp [rotAxis, cross, crossProduct, inner, Fin.sum_univ_three] <;> ring

theorem rotAbout_image_hull (c u : E3) (θ : ℝ) (A : Set E3) :
    rotAbout c u θ '' convexHull ℝ A = convexHull ℝ (rotAbout c u θ '' A) := by
  let L : E3 →ₗ[ℝ] E3 := { toFun := rotAxis u θ, map_add' := rotAxis_add u θ, map_smul' := rotAxis_smul u θ }
  let f : E3 →ᵃ[ℝ] E3 := (AffineEquiv.constVAdd ℝ E3 (c - L c)).toAffineMap.comp L.toAffineMap
  have hf : ∀ x, f x = rotAbout c u θ x := by
    intro x
    have : L (x - c) = L x - L c := map_sub L x c
    show (c - L c) +ᵥ L x = c + rotAxis u θ (x - c)
    have h2 : rotAxis u θ (x - c) = L x - L c := this
    rw [h2]
    simp only [vadd_eq_add]
    abel
  have hfe : (fun x => rotAbout c u θ x) = f := funext fun x => (hf x).symm
  have := AffineMap.image_convexHull f A
  simpa [hfe] using this

end MoAux

namespace MoAux

open OMA.S_mo_336522
open scoped RealInnerProductSpace

theorem Sset_finite : Sset.Finite := by
  unfold Sset
  exact Set.toFinite _

theorem P0_interior : (interior P0).Nonempty := by
  unfold P0
  rw [interior_convexHull_nonempty_iff_affineSpan_eq_top]
  have hne : Sset.Nonempty := ⟨v3 3 1 1, by simp [Sset]⟩
  rw [AffineSubspace.affineSpan_eq_top_iff_vectorSpan_eq_top_of_nonempty ℝ E3 E3 hne]
  have hd1 : v3 0 (-2) (-2) ∈ vectorSpan ℝ Sset := by
    have := vsub_mem_vectorSpan ℝ (s := Sset) (p₁ := v3 3 (-1) (-1)) (p₂ := v3 3 1 1)
      (by simp [Sset]) (by simp [Sset])
    convert this using 1
    rw [vsub_eq_sub, v3_sub]; norm_num
  have hd2 : v3 (-6) 0 (-2) ∈ vectorSpan ℝ Sset := by
    have := vsub_mem_vectorSpan ℝ (s := Sset) (p₁ := v3 (-3) 1 (-1)) (p₂ := v3 3 1 1)
      (by simp [Sset]) (by simp [Sset])
    convert this using 1
    rw [vsub_eq_sub, v3_sub]; norm_num
  have hd3 : v3 (-6) (-2) 0 ∈ vectorSpan ℝ Sset := by
    have := vsub_mem_vectorSpan ℝ (s := Sset) (p₁ := v3 (-3) (-1) 1) (p₂ := v3 3 1 1)
      (by simp [Sset]) (by simp [Sset])
    convert this using 1
    rw [vsub_eq_sub, v3_sub]; norm_num
  rw [Submodule.eq_top_iff']
  intro x
  have hx : x = (x 0 / 12 - (x 1 + x 2) / 4) • v3 0 (-2) (-2)
      + (-(x 2) / 2 - (x 0 / 12 - (x 1 + x 2) / 4)) • v3 (-6) 0 (-2)
      + (-(x 1) / 2 - (x 0 / 12 - (x 1 + x 2) / 4)) • v3 (-6) (-2) 0 := by
    rw [v3_smul, v3_smul, v3_smul, v3_add, v3_add]
    conv_lhs => rw [v3_eta x]
    rw [v3_ext]
    refine ⟨?_, ?_, ?_⟩ <;> ring
  rw [hx]
  exact Submodule.add_mem _ (Submodule.add_mem _ (Submodule.smul_mem _ _ hd1)
    (Submodule.smul_mem _ _ hd2)) (Submodule.smul_mem _ _ hd3)

theorem P0_poly : IsConvexPolyhedron P0 := by
  refine ⟨Sset_finite.toFinset, ?_, P0_interior⟩
  rw [Set.Finite.coe_toFinset]
  rfl

end MoAux

namespace MoAux

open OMA.S_mo_336522
open scoped RealInnerProductSpace

theorem nc_v3 (a b c d e f g h i : ℝ)
    (hm : (d-a)*(h-b) - (e-b)*(g-a) ≠ 0 ∨ (e-b)*(i-c) - (f-c)*(h-b) ≠ 0 ∨
      (d-a)*(i-c) - (f-c)*(g-a) ≠ 0) :
    ¬ Collinear ℝ {v3 a b c, v3 d e f, v3 g h i} := by
  intro hcol
  rw [collinear_iff_of_mem (p₀ := v3 a b c) (by simp)] at hcol
  obtain ⟨v, hv⟩ := hcol
  obtain ⟨t1, ht1⟩ := hv (v3 d e f) (by simp)
  obtain ⟨t2, ht2⟩ := hv (v3 g h i) (by simp)
  have k0 := congrArg (fun p : E3 => p 0) ht1
  have k1 := congrArg (fun p : E3 => p 1) ht1
  have k2 := congrArg (fun p : E3 => p 2) ht1
  have l0 := congrArg (fun p : E3 => p 0) ht2
  have l1 := congrArg (fun p : E3 => p 1) ht2
  have l2 := congrArg (fun p : E3 => p 2) ht2
  simp at k0 k1 k2 l0 l1 l2
  rcases hm with hm | hm | hm
  · apply hm
    have e1 : d - a = t1 * v 0 := by linarith
    have e2 : e - b = t1 * v 1 := by linarith
    have e3 : g - a = t2 * v 0 := by linarith
    have e4 : h - b = t2 * v 1 := by linarith
    rw [e1, e2, e3, e4]; ring
  · apply hm
    have e1 : e - b = t1 * v 1 := by linarith
    have e2 : f - c = t1 * v 2 := by linarith
    have e3 : h - b = t2 * v 1 := by linarith
    have e4 : i - c = t2 * v 2 := by linarith
    rw [e1, e2, e3, e4]; ring
  · apply hm
    have e1 : d - a = t1 * v 0 := by linarith
    have e2 : f - c = t1 * v 2 := by linarith
    have e3 : g - a = t2 * v 0 := by linarith
    have e4 : i - c = t2 * v 2 := by linarith
    rw [e1, e2, e3, e4]; ring

theorem facet_abstract (e1 e2 e3 : ℝ) (he : e1^2 + e2^2 + e3^2 = 3) (A : Set E3) (M c1 c2 c3 : ℝ)
    (hface : face P0 (uvec e1 e2 e3) = convexHull ℝ A)
    (hA : ∀ s ∈ A, ⟪s, v3 e1 e2 e3⟫ = M)
    (hc : e1 * c1 + e2 * c2 + e3 * c3 = M)
    (hrot : rotAbout (v3 c1 c2 c3) (uvec e1 e2 e3) thet '' A = A)
    (p q r : E3) (hp : p ∈ A) (hq : q ∈ A) (hr : r ∈ A) (hnc : ¬ Collinear ℝ {p, q, r}) :
    IsFaceNormal P0 (uvec e1 e2 e3) ∧ ∀ cen : Set E3 → E3, IsCentreRule cen →
      rotAbout (cen (face P0 (uvec e1 e2 e3))) (uvec e1 e2 e3) thet '' face P0 (uvec e1 e2 e3)
        = face P0 (uvec e1 e2 e3) := by
  have hfn : IsFaceNormal P0 (uvec e1 e2 e3) := by
    constructor
    · unfold uvec
      rw [norm_smul, norm_v3, he, norm_inv, Real.norm_of_nonneg (Real.sqrt_nonneg 3)]
      have : (0:ℝ) < √3 := by positivity
      field_simp
    · rw [hface]
      intro hcol
      apply hnc
      refine hcol.subset ?_
      intro x hx
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl | rfl
      · exact subset_convexHull ℝ A hp
      · exact subset_convexHull ℝ A hq
      · exact subset_convexHull ℝ A hr
  refine ⟨hfn, fun cen hcen => ?_⟩
  have hfixF : ∀ x ∈ face P0 (uvec e1 e2 e3), e1 * x 0 + e2 * x 1 + e3 * x 2 = M := by
    intro x hx
    rw [hface] at hx
    have := convexHull_min hA (convex_hyperplane (inner_isLinear (v3 e1 e2 e3)) M) hx
    have h' : ⟪x, v3 e1 e2 e3⟫ = M := this
    rw [real_inner_comm, inner_v3_left] at h'
    exact h'
  have himg : rotAbout (v3 c1 c2 c3) (uvec e1 e2 e3) thet '' face P0 (uvec e1 e2 e3)
      = face P0 (uvec e1 e2 e3) := by
    rw [hface, rotAbout_image_hull, hrot]
  set y := cen (face P0 (uvec e1 e2 e3)) with hy
  have hrefl : refl e1 e2 e3 M '' face P0 (uvec e1 e2 e3) = face P0 (uvec e1 e2 e3) := by
    have hfix : ∀ x ∈ face P0 (uvec e1 e2 e3), refl e1 e2 e3 M x = id x := by
      intro x hx
      have := hfixF x hx
      unfold refl
      rw [this]
      simp only [sub_self, mul_zero, zero_mul, sub_zero, id]
      exact (v3_eta x).symm
    rw [Set.image_congr hfix, Set.image_id]
  have h1 := hcen P0 (uvec e1 e2 e3) P0_poly hfn (refl e1 e2 e3 M) (refl_isometry e1 e2 e3 M he) hrefl
  have h2 := hcen P0 (uvec e1 e2 e3) P0_poly hfn _ (rot_isometry c1 c2 c3 e1 e2 e3 he) himg
  rw [← hy] at h1 h2
  have hplane : e1 * y 0 + e2 * y 1 + e3 * y 2 = M := by
    have a0 : y 0 - (2/3) * (e1 * y 0 + e2 * y 1 + e3 * y 2 - M) * e1 = y 0 :=
      congrArg (fun p : E3 => p 0) h1
    have a1 : y 1 - (2/3) * (e1 * y 0 + e2 * y 1 + e3 * y 2 - M) * e2 = y 1 :=
      congrArg (fun p : E3 => p 1) h1
    have a2 : y 2 - (2/3) * (e1 * y 0 + e2 * y 1 + e3 * y 2 - M) * e3 = y 2 :=
      congrArg (fun p : E3 => p 2) h1
    have : (e1 * y 0 + e2 * y 1 + e3 * y 2 - M) * 3 = 0 := by
      linear_combination (-3/2 : ℝ) * (e1 * a0 + e2 * a1 + e3 * a2)
        - (e1 * y 0 + e2 * y 1 + e3 * y 2 - M) * he
    linarith
  have hyeq : y = v3 c1 c2 c3 := by
    rw [v3_eta y] at h2
    unfold uvec thet at h2
    rw [rotAbout_v3, v3_ext] at h2
    obtain ⟨E1, E2, E3'⟩ := h2
    have hed : e1 * (y 0 - c1) + e2 * (y 1 - c2) + e3 * (y 2 - c3) = 0 := by linarith
    have F1 : 3 * (y 0 - c1) = e2 * (y 2 - c3) - e3 * (y 1 - c2) := by
      linear_combination (-2:ℝ) * E1 + e1 * hed
    have F2 : 3 * (y 1 - c2) = e3 * (y 0 - c1) - e1 * (y 2 - c3) := by
      linear_combination (-2:ℝ) * E2 + e2 * hed
    have F3 : 3 * (y 2 - c3) = e1 * (y 1 - c2) - e2 * (y 0 - c1) := by
      linear_combination (-2:ℝ) * E3' + e3 * hed
    have hd : (y 0 - c1)^2 + (y 1 - c2)^2 + (y 2 - c3)^2 = 0 := by
      linear_combination ((y 0 - c1)/3) * F1 + ((y 1 - c2)/3) * F2 + ((y 2 - c3)/3) * F3
    have d0 : y 0 = c1 := by
      have h0 : (y 0 - c1)^2 = 0 := by
        linarith [sq_nonneg (y 0 - c1), sq_nonneg (y 1 - c2), sq_nonneg (y 2 - c3)]
      have := pow_eq_zero_iff (two_ne_zero) |>.1 h0
      linarith
    have d1 : y 1 = c2 := by
      have h0 : (y 1 - c2)^2 = 0 := by
        linarith [sq_nonneg (y 0 - c1), sq_nonneg (y 1 - c2), sq_nonneg (y 2 - c3)]
      have := pow_eq_zero_iff (two_ne_zero) |>.1 h0
      linarith
    have d2 : y 2 = c3 := by
      have h0 : (y 2 - c3)^2 = 0 := by
        linarith [sq_nonneg (y 0 - c1), sq_nonneg (y 1 - c2), sq_nonneg (y 2 - c3)]
      have := pow_eq_zero_iff (two_ne_zero) |>.1 h0
      linarith
    rw [v3_eta y, v3_ext]
    exact ⟨d0, d1, d2⟩
  rw [hyeq]
  exact himg

end MoAux

namespace MoAux

open OMA.S_mo_336522
open scoped RealInnerProductSpace

def Aset_ppp : Set E3 := {v3 3 1 1, v3 1 3 1, v3 1 1 3}

def Bset_ppp : Set E3 := {v3 3 (-1) (-1), v3 (-3) 1 (-1), v3 (-3) (-1) 1, v3 1 (-3) (-1), v3 (-1) 3 (-1), v3 (-1) (-3) 1, v3 1 (-1) (-3), v3 (-1) 1 (-3), v3 (-1) (-1) 3}

theorem facet_ppp :
    face P0 (uvec 1 1 1) = convexHull ℝ Aset_ppp ∧
    IsFaceNormal P0 (uvec 1 1 1) ∧ ∀ cen : Set E3 → E3, IsCentreRule cen →
      rotAbout (cen (face P0 (uvec 1 1 1))) (uvec 1 1 1) thet
        '' face P0 (uvec 1 1 1) = face P0 (uvec 1 1 1) := by
  have hS : Sset = Aset_ppp ∪ Bset_ppp := by
    ext x
    simp only [Sset, Aset_ppp, Bset_ppp, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_union]
    tauto
  have hA : ∀ s ∈ Aset_ppp, ⟪s, v3 1 1 1⟫ = 5 := by
    intro s hs
    simp only [Aset_ppp, Set.mem_insert_iff, Set.mem_singleton_iff] at hs
    rcases hs with rfl | rfl | rfl <;> simp only [inner_v3] <;> norm_num
  have hB : ∀ s ∈ Bset_ppp, ⟪s, v3 1 1 1⟫ < 5 := by
    intro s hs
    simp only [Bset_ppp, Set.mem_insert_iff, Set.mem_singleton_iff] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [inner_v3] <;> norm_num
  have hface : face P0 (uvec 1 1 1) = convexHull ℝ Aset_ppp := by
    unfold uvec P0
    rw [face_smul _ _ _ (by positivity)]
    exact face_hull_eq (v3 1 1 1) 5 hS hA hB ⟨v3 3 1 1, by simp [Aset_ppp]⟩
  have hrot : rotAbout (v3 (5/3) (5/3) (5/3)) (uvec 1 1 1) thet '' Aset_ppp = Aset_ppp := by
    unfold uvec thet Aset_ppp
    simp only [Set.image_insert_eq, Set.image_singleton, rotAbout_v3]
    ext x
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    norm_num
    tauto
  have hnc : ¬ Collinear ℝ {v3 3 1 1, v3 1 3 1, v3 1 1 3} :=
    nc_v3 _ _ _ _ _ _ _ _ _ (by norm_num)
  have := facet_abstract 1 1 1 (by norm_num) Aset_ppp 5 (5/3) (5/3) (5/3) hface hA (by norm_num) hrot
    (v3 3 1 1) (v3 1 3 1) (v3 1 1 3) (by simp [Aset_ppp]) (by simp [Aset_ppp]) (by simp [Aset_ppp]) hnc
  exact ⟨hface, this⟩

def Aset_ppm : Set E3 := {v3 3 1 1, v3 3 (-1) (-1), v3 1 3 1, v3 (-1) 3 (-1), v3 1 (-1) (-3), v3 (-1) 1 (-3)}

def Bset_ppm : Set E3 := {v3 (-3) 1 (-1), v3 (-3) (-1) 1, v3 1 (-3) (-1), v3 (-1) (-3) 1, v3 1 1 3, v3 (-1) (-1) 3}

theorem facet_ppm :
    face P0 (uvec 1 1 (-1)) = convexHull ℝ Aset_ppm ∧
    IsFaceNormal P0 (uvec 1 1 (-1)) ∧ ∀ cen : Set E3 → E3, IsCentreRule cen →
      rotAbout (cen (face P0 (uvec 1 1 (-1)))) (uvec 1 1 (-1)) thet
        '' face P0 (uvec 1 1 (-1)) = face P0 (uvec 1 1 (-1)) := by
  have hS : Sset = Aset_ppm ∪ Bset_ppm := by
    ext x
    simp only [Sset, Aset_ppm, Bset_ppm, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_union]
    tauto
  have hA : ∀ s ∈ Aset_ppm, ⟪s, v3 1 1 (-1)⟫ = 3 := by
    intro s hs
    simp only [Aset_ppm, Set.mem_insert_iff, Set.mem_singleton_iff] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [inner_v3] <;> norm_num
  have hB : ∀ s ∈ Bset_ppm, ⟪s, v3 1 1 (-1)⟫ < 3 := by
    intro s hs
    simp only [Bset_ppm, Set.mem_insert_iff, Set.mem_singleton_iff] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [inner_v3] <;> norm_num
  have hface : face P0 (uvec 1 1 (-1)) = convexHull ℝ Aset_ppm := by
    unfold uvec P0
    rw [face_smul _ _ _ (by positivity)]
    exact face_hull_eq (v3 1 1 (-1)) 3 hS hA hB ⟨v3 3 1 1, by simp [Aset_ppm]⟩
  have hrot : rotAbout (v3 1 1 (-1)) (uvec 1 1 (-1)) thet '' Aset_ppm = Aset_ppm := by
    unfold uvec thet Aset_ppm
    simp only [Set.image_insert_eq, Set.image_singleton, rotAbout_v3]
    ext x
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    norm_num
    tauto
  have hnc : ¬ Collinear ℝ {v3 3 1 1, v3 3 (-1) (-1), v3 1 3 1} :=
    nc_v3 _ _ _ _ _ _ _ _ _ (by norm_num)
  have := facet_abstract 1 1 (-1) (by norm_num) Aset_ppm 3 1 1 (-1) hface hA (by norm_num) hrot
    (v3 3 1 1) (v3 3 (-1) (-1)) (v3 1 3 1) (by simp [Aset_ppm]) (by simp [Aset_ppm]) (by simp [Aset_ppm]) hnc
  exact ⟨hface, this⟩

def Aset_pmp : Set E3 := {v3 3 1 1, v3 3 (-1) (-1), v3 1 (-3) (-1), v3 (-1) (-3) 1, v3 1 1 3, v3 (-1) (-1) 3}

def Bset_pmp : Set E3 := {v3 (-3) 1 (-1), v3 (-3) (-1) 1, v3 1 3 1, v3 (-1) 3 (-1), v3 1 (-1) (-3), v3 (-1) 1 (-3)}

theorem facet_pmp :
    face P0 (uvec 1 (-1) 1) = convexHull ℝ Aset_pmp ∧
    IsFaceNormal P0 (uvec 1 (-1) 1) ∧ ∀ cen : Set E3 → E3, IsCentreRule cen →
      rotAbout (cen (face P0 (uvec 1 (-1) 1))) (uvec 1 (-1) 1) thet
        '' face P0 (uvec 1 (-1) 1) = face P0 (uvec 1 (-1) 1) := by
  have hS : Sset = Aset_pmp ∪ Bset_pmp := by
    ext x
    simp only [Sset, Aset_pmp, Bset_pmp, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_union]
    tauto
  have hA : ∀ s ∈ Aset_pmp, ⟪s, v3 1 (-1) 1⟫ = 3 := by
    intro s hs
    simp only [Aset_pmp, Set.mem_insert_iff, Set.mem_singleton_iff] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [inner_v3] <;> norm_num
  have hB : ∀ s ∈ Bset_pmp, ⟪s, v3 1 (-1) 1⟫ < 3 := by
    intro s hs
    simp only [Bset_pmp, Set.mem_insert_iff, Set.mem_singleton_iff] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [inner_v3] <;> norm_num
  have hface : face P0 (uvec 1 (-1) 1) = convexHull ℝ Aset_pmp := by
    unfold uvec P0
    rw [face_smul _ _ _ (by positivity)]
    exact face_hull_eq (v3 1 (-1) 1) 3 hS hA hB ⟨v3 3 1 1, by simp [Aset_pmp]⟩
  have hrot : rotAbout (v3 1 (-1) 1) (uvec 1 (-1) 1) thet '' Aset_pmp = Aset_pmp := by
    unfold uvec thet Aset_pmp
    simp only [Set.image_insert_eq, Set.image_singleton, rotAbout_v3]
    ext x
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    norm_num
    tauto
  have hnc : ¬ Collinear ℝ {v3 3 1 1, v3 3 (-1) (-1), v3 1 (-3) (-1)} :=
    nc_v3 _ _ _ _ _ _ _ _ _ (by norm_num)
  have := facet_abstract 1 (-1) 1 (by norm_num) Aset_pmp 3 1 (-1) 1 hface hA (by norm_num) hrot
    (v3 3 1 1) (v3 3 (-1) (-1)) (v3 1 (-3) (-1)) (by simp [Aset_pmp]) (by simp [Aset_pmp]) (by simp [Aset_pmp]) hnc
  exact ⟨hface, this⟩

def Aset_pmm : Set E3 := {v3 3 (-1) (-1), v3 1 (-3) (-1), v3 1 (-1) (-3)}

def Bset_pmm : Set E3 := {v3 3 1 1, v3 (-3) 1 (-1), v3 (-3) (-1) 1, v3 1 3 1, v3 (-1) 3 (-1), v3 (-1) (-3) 1, v3 1 1 3, v3 (-1) 1 (-3), v3 (-1) (-1) 3}

theorem facet_pmm :
    face P0 (uvec 1 (-1) (-1)) = convexHull ℝ Aset_pmm ∧
    IsFaceNormal P0 (uvec 1 (-1) (-1)) ∧ ∀ cen : Set E3 → E3, IsCentreRule cen →
      rotAbout (cen (face P0 (uvec 1 (-1) (-1)))) (uvec 1 (-1) (-1)) thet
        '' face P0 (uvec 1 (-1) (-1)) = face P0 (uvec 1 (-1) (-1)) := by
  have hS : Sset = Aset_pmm ∪ Bset_pmm := by
    ext x
    simp only [Sset, Aset_pmm, Bset_pmm, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_union]
    tauto
  have hA : ∀ s ∈ Aset_pmm, ⟪s, v3 1 (-1) (-1)⟫ = 5 := by
    intro s hs
    simp only [Aset_pmm, Set.mem_insert_iff, Set.mem_singleton_iff] at hs
    rcases hs with rfl | rfl | rfl <;> simp only [inner_v3] <;> norm_num
  have hB : ∀ s ∈ Bset_pmm, ⟪s, v3 1 (-1) (-1)⟫ < 5 := by
    intro s hs
    simp only [Bset_pmm, Set.mem_insert_iff, Set.mem_singleton_iff] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [inner_v3] <;> norm_num
  have hface : face P0 (uvec 1 (-1) (-1)) = convexHull ℝ Aset_pmm := by
    unfold uvec P0
    rw [face_smul _ _ _ (by positivity)]
    exact face_hull_eq (v3 1 (-1) (-1)) 5 hS hA hB ⟨v3 3 (-1) (-1), by simp [Aset_pmm]⟩
  have hrot : rotAbout (v3 (5/3) (-5/3) (-5/3)) (uvec 1 (-1) (-1)) thet '' Aset_pmm = Aset_pmm := by
    unfold uvec thet Aset_pmm
    simp only [Set.image_insert_eq, Set.image_singleton, rotAbout_v3]
    ext x
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    norm_num
    tauto
  have hnc : ¬ Collinear ℝ {v3 3 (-1) (-1), v3 1 (-3) (-1), v3 1 (-1) (-3)} :=
    nc_v3 _ _ _ _ _ _ _ _ _ (by norm_num)
  have := facet_abstract 1 (-1) (-1) (by norm_num) Aset_pmm 5 (5/3) (-5/3) (-5/3) hface hA (by norm_num) hrot
    (v3 3 (-1) (-1)) (v3 1 (-3) (-1)) (v3 1 (-1) (-3)) (by simp [Aset_pmm]) (by simp [Aset_pmm]) (by simp [Aset_pmm]) hnc
  exact ⟨hface, this⟩

def Aset_mpp : Set E3 := {v3 (-3) 1 (-1), v3 (-3) (-1) 1, v3 1 3 1, v3 (-1) 3 (-1), v3 1 1 3, v3 (-1) (-1) 3}

def Bset_mpp : Set E3 := {v3 3 1 1, v3 3 (-1) (-1), v3 1 (-3) (-1), v3 (-1) (-3) 1, v3 1 (-1) (-3), v3 (-1) 1 (-3)}

theorem facet_mpp :
    face P0 (uvec (-1) 1 1) = convexHull ℝ Aset_mpp ∧
    IsFaceNormal P0 (uvec (-1) 1 1) ∧ ∀ cen : Set E3 → E3, IsCentreRule cen →
      rotAbout (cen (face P0 (uvec (-1) 1 1))) (uvec (-1) 1 1) thet
        '' face P0 (uvec (-1) 1 1) = face P0 (uvec (-1) 1 1) := by
  have hS : Sset = Aset_mpp ∪ Bset_mpp := by
    ext x
    simp only [Sset, Aset_mpp, Bset_mpp, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_union]
    tauto
  have hA : ∀ s ∈ Aset_mpp, ⟪s, v3 (-1) 1 1⟫ = 3 := by
    intro s hs
    simp only [Aset_mpp, Set.mem_insert_iff, Set.mem_singleton_iff] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [inner_v3] <;> norm_num
  have hB : ∀ s ∈ Bset_mpp, ⟪s, v3 (-1) 1 1⟫ < 3 := by
    intro s hs
    simp only [Bset_mpp, Set.mem_insert_iff, Set.mem_singleton_iff] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [inner_v3] <;> norm_num
  have hface : face P0 (uvec (-1) 1 1) = convexHull ℝ Aset_mpp := by
    unfold uvec P0
    rw [face_smul _ _ _ (by positivity)]
    exact face_hull_eq (v3 (-1) 1 1) 3 hS hA hB ⟨v3 (-3) 1 (-1), by simp [Aset_mpp]⟩
  have hrot : rotAbout (v3 (-1) 1 1) (uvec (-1) 1 1) thet '' Aset_mpp = Aset_mpp := by
    unfold uvec thet Aset_mpp
    simp only [Set.image_insert_eq, Set.image_singleton, rotAbout_v3]
    ext x
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    norm_num
    tauto
  have hnc : ¬ Collinear ℝ {v3 (-3) 1 (-1), v3 (-3) (-1) 1, v3 1 3 1} :=
    nc_v3 _ _ _ _ _ _ _ _ _ (by norm_num)
  have := facet_abstract (-1) 1 1 (by norm_num) Aset_mpp 3 (-1) 1 1 hface hA (by norm_num) hrot
    (v3 (-3) 1 (-1)) (v3 (-3) (-1) 1) (v3 1 3 1) (by simp [Aset_mpp]) (by simp [Aset_mpp]) (by simp [Aset_mpp]) hnc
  exact ⟨hface, this⟩

def Aset_mpm : Set E3 := {v3 (-3) 1 (-1), v3 (-1) 3 (-1), v3 (-1) 1 (-3)}

def Bset_mpm : Set E3 := {v3 3 1 1, v3 3 (-1) (-1), v3 (-3) (-1) 1, v3 1 3 1, v3 1 (-3) (-1), v3 (-1) (-3) 1, v3 1 1 3, v3 1 (-1) (-3), v3 (-1) (-1) 3}

theorem facet_mpm :
    face P0 (uvec (-1) 1 (-1)) = convexHull ℝ Aset_mpm ∧
    IsFaceNormal P0 (uvec (-1) 1 (-1)) ∧ ∀ cen : Set E3 → E3, IsCentreRule cen →
      rotAbout (cen (face P0 (uvec (-1) 1 (-1)))) (uvec (-1) 1 (-1)) thet
        '' face P0 (uvec (-1) 1 (-1)) = face P0 (uvec (-1) 1 (-1)) := by
  have hS : Sset = Aset_mpm ∪ Bset_mpm := by
    ext x
    simp only [Sset, Aset_mpm, Bset_mpm, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_union]
    tauto
  have hA : ∀ s ∈ Aset_mpm, ⟪s, v3 (-1) 1 (-1)⟫ = 5 := by
    intro s hs
    simp only [Aset_mpm, Set.mem_insert_iff, Set.mem_singleton_iff] at hs
    rcases hs with rfl | rfl | rfl <;> simp only [inner_v3] <;> norm_num
  have hB : ∀ s ∈ Bset_mpm, ⟪s, v3 (-1) 1 (-1)⟫ < 5 := by
    intro s hs
    simp only [Bset_mpm, Set.mem_insert_iff, Set.mem_singleton_iff] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [inner_v3] <;> norm_num
  have hface : face P0 (uvec (-1) 1 (-1)) = convexHull ℝ Aset_mpm := by
    unfold uvec P0
    rw [face_smul _ _ _ (by positivity)]
    exact face_hull_eq (v3 (-1) 1 (-1)) 5 hS hA hB ⟨v3 (-3) 1 (-1), by simp [Aset_mpm]⟩
  have hrot : rotAbout (v3 (-5/3) (5/3) (-5/3)) (uvec (-1) 1 (-1)) thet '' Aset_mpm = Aset_mpm := by
    unfold uvec thet Aset_mpm
    simp only [Set.image_insert_eq, Set.image_singleton, rotAbout_v3]
    ext x
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    norm_num
    tauto
  have hnc : ¬ Collinear ℝ {v3 (-3) 1 (-1), v3 (-1) 3 (-1), v3 (-1) 1 (-3)} :=
    nc_v3 _ _ _ _ _ _ _ _ _ (by norm_num)
  have := facet_abstract (-1) 1 (-1) (by norm_num) Aset_mpm 5 (-5/3) (5/3) (-5/3) hface hA (by norm_num) hrot
    (v3 (-3) 1 (-1)) (v3 (-1) 3 (-1)) (v3 (-1) 1 (-3)) (by simp [Aset_mpm]) (by simp [Aset_mpm]) (by simp [Aset_mpm]) hnc
  exact ⟨hface, this⟩

def Aset_mmp : Set E3 := {v3 (-3) (-1) 1, v3 (-1) (-3) 1, v3 (-1) (-1) 3}

def Bset_mmp : Set E3 := {v3 3 1 1, v3 3 (-1) (-1), v3 (-3) 1 (-1), v3 1 3 1, v3 1 (-3) (-1), v3 (-1) 3 (-1), v3 1 1 3, v3 1 (-1) (-3), v3 (-1) 1 (-3)}

theorem facet_mmp :
    face P0 (uvec (-1) (-1) 1) = convexHull ℝ Aset_mmp ∧
    IsFaceNormal P0 (uvec (-1) (-1) 1) ∧ ∀ cen : Set E3 → E3, IsCentreRule cen →
      rotAbout (cen (face P0 (uvec (-1) (-1) 1))) (uvec (-1) (-1) 1) thet
        '' face P0 (uvec (-1) (-1) 1) = face P0 (uvec (-1) (-1) 1) := by
  have hS : Sset = Aset_mmp ∪ Bset_mmp := by
    ext x
    simp only [Sset, Aset_mmp, Bset_mmp, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_union]
    tauto
  have hA : ∀ s ∈ Aset_mmp, ⟪s, v3 (-1) (-1) 1⟫ = 5 := by
    intro s hs
    simp only [Aset_mmp, Set.mem_insert_iff, Set.mem_singleton_iff] at hs
    rcases hs with rfl | rfl | rfl <;> simp only [inner_v3] <;> norm_num
  have hB : ∀ s ∈ Bset_mmp, ⟪s, v3 (-1) (-1) 1⟫ < 5 := by
    intro s hs
    simp only [Bset_mmp, Set.mem_insert_iff, Set.mem_singleton_iff] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [inner_v3] <;> norm_num
  have hface : face P0 (uvec (-1) (-1) 1) = convexHull ℝ Aset_mmp := by
    unfold uvec P0
    rw [face_smul _ _ _ (by positivity)]
    exact face_hull_eq (v3 (-1) (-1) 1) 5 hS hA hB ⟨v3 (-3) (-1) 1, by simp [Aset_mmp]⟩
  have hrot : rotAbout (v3 (-5/3) (-5/3) (5/3)) (uvec (-1) (-1) 1) thet '' Aset_mmp = Aset_mmp := by
    unfold uvec thet Aset_mmp
    simp only [Set.image_insert_eq, Set.image_singleton, rotAbout_v3]
    ext x
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    norm_num
    tauto
  have hnc : ¬ Collinear ℝ {v3 (-3) (-1) 1, v3 (-1) (-3) 1, v3 (-1) (-1) 3} :=
    nc_v3 _ _ _ _ _ _ _ _ _ (by norm_num)
  have := facet_abstract (-1) (-1) 1 (by norm_num) Aset_mmp 5 (-5/3) (-5/3) (5/3) hface hA (by norm_num) hrot
    (v3 (-3) (-1) 1) (v3 (-1) (-3) 1) (v3 (-1) (-1) 3) (by simp [Aset_mmp]) (by simp [Aset_mmp]) (by simp [Aset_mmp]) hnc
  exact ⟨hface, this⟩

def Aset_mmm : Set E3 := {v3 (-3) 1 (-1), v3 (-3) (-1) 1, v3 1 (-3) (-1), v3 (-1) (-3) 1, v3 1 (-1) (-3), v3 (-1) 1 (-3)}

def Bset_mmm : Set E3 := {v3 3 1 1, v3 3 (-1) (-1), v3 1 3 1, v3 (-1) 3 (-1), v3 1 1 3, v3 (-1) (-1) 3}

theorem facet_mmm :
    face P0 (uvec (-1) (-1) (-1)) = convexHull ℝ Aset_mmm ∧
    IsFaceNormal P0 (uvec (-1) (-1) (-1)) ∧ ∀ cen : Set E3 → E3, IsCentreRule cen →
      rotAbout (cen (face P0 (uvec (-1) (-1) (-1)))) (uvec (-1) (-1) (-1)) thet
        '' face P0 (uvec (-1) (-1) (-1)) = face P0 (uvec (-1) (-1) (-1)) := by
  have hS : Sset = Aset_mmm ∪ Bset_mmm := by
    ext x
    simp only [Sset, Aset_mmm, Bset_mmm, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_union]
    tauto
  have hA : ∀ s ∈ Aset_mmm, ⟪s, v3 (-1) (-1) (-1)⟫ = 3 := by
    intro s hs
    simp only [Aset_mmm, Set.mem_insert_iff, Set.mem_singleton_iff] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [inner_v3] <;> norm_num
  have hB : ∀ s ∈ Bset_mmm, ⟪s, v3 (-1) (-1) (-1)⟫ < 3 := by
    intro s hs
    simp only [Bset_mmm, Set.mem_insert_iff, Set.mem_singleton_iff] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [inner_v3] <;> norm_num
  have hface : face P0 (uvec (-1) (-1) (-1)) = convexHull ℝ Aset_mmm := by
    unfold uvec P0
    rw [face_smul _ _ _ (by positivity)]
    exact face_hull_eq (v3 (-1) (-1) (-1)) 3 hS hA hB ⟨v3 (-3) 1 (-1), by simp [Aset_mmm]⟩
  have hrot : rotAbout (v3 (-1) (-1) (-1)) (uvec (-1) (-1) (-1)) thet '' Aset_mmm = Aset_mmm := by
    unfold uvec thet Aset_mmm
    simp only [Set.image_insert_eq, Set.image_singleton, rotAbout_v3]
    ext x
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    norm_num
    tauto
  have hnc : ¬ Collinear ℝ {v3 (-3) 1 (-1), v3 (-3) (-1) 1, v3 1 (-3) (-1)} :=
    nc_v3 _ _ _ _ _ _ _ _ _ (by norm_num)
  have := facet_abstract (-1) (-1) (-1) (by norm_num) Aset_mmm 3 (-1) (-1) (-1) hface hA (by norm_num) hrot
    (v3 (-3) 1 (-1)) (v3 (-3) (-1) 1) (v3 1 (-3) (-1)) (by simp [Aset_mmm]) (by simp [Aset_mmm]) (by simp [Aset_mmm]) hnc
  exact ⟨hface, this⟩

end MoAux

namespace MoAux

open OMA.S_mo_336522
open scoped RealInnerProductSpace

theorem vertex_extreme (A : Set E3) (s : E3) (hs : s ∈ A)
    (hlt : ∀ t ∈ A, t ≠ s → ⟪t, s⟫ < ⟪s, s⟫) : s ∈ (convexHull ℝ A).extremePoints ℝ := by
  apply exposedPoints_subset_extremePoints
  rw [mem_exposedPoints_iff_exposed_singleton]
  intro _
  refine ⟨innerSL ℝ s, ?_⟩
  have hS : A = {s} ∪ (A \ {s}) := (Set.union_diff_cancel (Set.singleton_subset_iff.2 hs)).symm
  have hf := face_hull_eq (S := A) (A := {s}) (B := A \ {s}) s (⟪s, s⟫) hS
    (fun x hx => by rw [Set.mem_singleton_iff] at hx; rw [hx])
    (fun x hx => hlt x hx.1 hx.2) ⟨s, rfl⟩
  rw [convexHull_singleton] at hf
  rw [← hf]
  ext x
  constructor
  · rintro ⟨hx, h⟩
    refine ⟨hx, fun y hy => ?_⟩
    have := h y hy
    simpa [real_inner_comm] using this
  · rintro ⟨hx, h⟩
    refine ⟨hx, fun y hy => ?_⟩
    have := h y hy
    simpa [real_inner_comm] using this

theorem hex_lt : ∀ s ∈ Aset_mmm, ∀ t ∈ Aset_mmm, t ≠ s → ⟪t, s⟫ < ⟪s, s⟫ := by
  intro s hs t ht hne
  simp only [Aset_mmm, Set.mem_insert_iff, Set.mem_singleton_iff] at hs ht
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl <;>
    first | exact absurd rfl hne | (simp only [inner_v3]; norm_num)

theorem pigeon4 {α : Type*} (s1 s2 s3 s4 a b c : α)
    (h1 : s1 = a ∨ s1 = b ∨ s1 = c) (h2 : s2 = a ∨ s2 = b ∨ s2 = c)
    (h3 : s3 = a ∨ s3 = b ∨ s3 = c) (h4 : s4 = a ∨ s4 = b ∨ s4 = c)
    (d12 : s1 ≠ s2) (d13 : s1 ≠ s3) (d14 : s1 ≠ s4) (d23 : s2 ≠ s3) (d24 : s2 ≠ s4)
    (d34 : s3 ≠ s4) : False := by
  rcases h1 with h1 | h1 | h1 <;> rcases h2 with h2 | h2 | h2 <;>
    rcases h3 with h3 | h3 | h3 <;> rcases h4 with h4 | h4 | h4 <;> simp_all

theorem not_delta : ¬ IsDeltahedron P0 := by
  intro h
  obtain ⟨hface, hfn, -⟩ := facet_mmm
  obtain ⟨a, b, c, hf, -⟩ := h _ hfn
  have hH : convexHull ℝ Aset_mmm = convexHull ℝ {a, b, c} := hface.symm.trans hf
  have hext : ∀ s ∈ Aset_mmm, s = a ∨ s = b ∨ s = c := by
    intro s hs
    have h1 := vertex_extreme _ s hs (hex_lt s hs)
    rw [hH] at h1
    have h2 := extremePoints_convexHull_subset h1
    simpa using h2
  exact pigeon4 (v3 (-3) 1 (-1)) (v3 (-3) (-1) 1) (v3 1 (-3) (-1)) (v3 (-1) (-3) 1) a b c
    (hext _ (by simp [Aset_mmm])) (hext _ (by simp [Aset_mmm]))
    (hext _ (by simp [Aset_mmm])) (hext _ (by simp [Aset_mmm]))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

end MoAux

namespace MoAux

open OMA.S_mo_336522
open scoped RealInnerProductSpace

theorem sign_cases (u : E3) (h : u 0 ^ 2 = u 1 ^ 2 ∧ u 1 ^ 2 = u 2 ^ 2) (hn : ‖u‖ = 1) :
    ∃ e1 e2 e3 : ℝ, (e1 = 1 ∨ e1 = -1) ∧ (e2 = 1 ∨ e2 = -1) ∧ (e3 = 1 ∨ e3 = -1) ∧
      u = uvec e1 e2 e3 := by
  have hsum : u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 = 1 := by
    have h1 : ‖u‖ ^ 2 = 1 := by rw [hn]; norm_num
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity)] at h1
    simpa [Fin.sum_univ_three] using h1
  have h3 : (0:ℝ) < √3 := by positivity
  have ht2 : ((√3)⁻¹) ^ 2 = 1 / 3 := by
    rw [inv_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have hcoord : ∀ x : ℝ, x ^ 2 = 1 / 3 → ∃ e : ℝ, (e = 1 ∨ e = -1) ∧ x = (√3)⁻¹ * e := by
    intro x hx
    have : x ^ 2 = ((√3)⁻¹) ^ 2 := by rw [hx, ht2]
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 this with h | h
    · exact ⟨1, Or.inl rfl, by rw [h]; ring⟩
    · exact ⟨-1, Or.inr rfl, by rw [h]; ring⟩
  obtain ⟨e1, he1, k1⟩ := hcoord (u 0) (by linarith [h.1, h.2])
  obtain ⟨e2, he2, k2⟩ := hcoord (u 1) (by linarith [h.1, h.2])
  obtain ⟨e3, he3, k3⟩ := hcoord (u 2) (by linarith [h.1, h.2])
  refine ⟨e1, e2, e3, he1, he2, he3, ?_⟩
  unfold uvec
  rw [v3_smul]
  conv_lhs => rw [v3_eta u]
  rw [v3_ext]
  exact ⟨k1, k2, k3⟩

theorem twist_P0 (cen : Set E3 → E3) (hcen : IsCentreRule cen) :
    twist cen (2 * Real.pi / 3) P0 = P0 := by
  have hall : ∀ u, IsFaceNormal P0 u →
      rotAbout (cen (face P0 u)) u (2 * Real.pi / 3) '' face P0 u = face P0 u := by
    intro u hu
    obtain ⟨e1, e2, e3, h1, h2, h3, rfl⟩ := sign_cases u (classify u hu.2) hu.1
    rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl <;> rcases h3 with rfl | rfl
    · exact facet_ppp.2.2 cen hcen
    · exact facet_ppm.2.2 cen hcen
    · exact facet_pmp.2.2 cen hcen
    · exact facet_pmm.2.2 cen hcen
    · exact facet_mpp.2.2 cen hcen
    · exact facet_mpm.2.2 cen hcen
    · exact facet_mmp.2.2 cen hcen
    · exact facet_mmm.2.2 cen hcen
  have hconv : Convex ℝ P0 := convex_convexHull ℝ _
  have hcover : ∀ u, IsFaceNormal P0 u → ∀ s ∈ face P0 u,
      s ∈ (⋃ (u : E3) (_ : IsFaceNormal P0 u),
        rotAbout (cen (face P0 u)) u (2 * Real.pi / 3) '' face P0 u) := by
    intro u hu s hs
    refine Set.mem_iUnion.2 ⟨u, Set.mem_iUnion.2 ⟨hu, ?_⟩⟩
    rw [hall u hu]
    exact hs
  unfold twist
  apply Set.Subset.antisymm
  · refine convexHull_min ?_ hconv
    refine Set.iUnion_subset fun u => Set.iUnion_subset fun hu => ?_
    rw [hall u hu]
    exact fun y hy => hy.1
  · refine convexHull_min ?_ (convex_convexHull ℝ _)
    intro s hs
    apply subset_convexHull
    simp only [Sset, Set.mem_insert_iff, Set.mem_singleton_iff] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    first
    | (refine hcover _ facet_ppp.2.1 _ ?_; rw [facet_ppp.1]; refine subset_convexHull ℝ _ ?_; simp [Aset_ppp]; done)
    | (refine hcover _ facet_pmm.2.1 _ ?_; rw [facet_pmm.1]; refine subset_convexHull ℝ _ ?_; simp [Aset_pmm]; done)
    | (refine hcover _ facet_mpm.2.1 _ ?_; rw [facet_mpm.1]; refine subset_convexHull ℝ _ ?_; simp [Aset_mpm]; done)
    | (refine hcover _ facet_mmp.2.1 _ ?_; rw [facet_mmp.1]; refine subset_convexHull ℝ _ ?_; simp [Aset_mmp]; done)

theorem main_proof :
    ∃ P₀ : Set E3, IsConvexPolyhedron P₀ ∧ ¬ IsDeltahedron P₀ ∧
      ∀ cen : Set E3 → E3, IsCentreRule cen →
        ∃ k : ℕ, 1 ≤ k ∧ IsSimilar P₀ ((twist cen (2 * Real.pi / 3))^[k] P₀) := by
  refine ⟨P0, P0_poly, not_delta, fun cen hcen => ⟨1, le_refl 1, ?_⟩⟩
  rw [Function.iterate_one, twist_P0 cen hcen]
  refine ⟨1, one_pos, AffineIsometryEquiv.refl ℝ E3, ?_, ?_⟩
  · simp
  · simp

end MoAux

open MoAux

theorem OMA.solution : type_of% @OMA.S_mo_336522.main := by
  exact main_proof

