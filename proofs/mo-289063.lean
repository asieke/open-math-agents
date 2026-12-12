import OMAStatements.S_mo_289063

/-!
# Stacked fundamental rectangles

Source https://mathoverflow.net/questions/289063

Kuperberg's comment on the question explains how finite stages of
Kyncl's planar construction give unboundedly many positions when
repetitions are allowed. For the sharpened three-dimensional question
we use different rectangular fundamental regions of the *same* square
lattice. They have equal side lengths, with distinct long directions.
Stacking them one per layer permits every positive number of positions.
-/

open Set Metric Filter Topology OMA.S_mo_289063
namespace Layers
noncomputable section

def det (u v : V) := u.1*v.2-u.2*v.1
def prim (u : V) : Prop := ∃ w : V, det u w = 1

variable {u v w : V} {D : ℤ}

theorem expansion (hw : det u w = 1) (v : V) :
    v = det v w • u + det u v • w := by
  unfold det at *
  apply Prod.ext
  · simp only [Prod.fst_add,Prod.smul_fst,smul_eq_mul]
    linear_combination -v.1 * hw
  · simp only [Prod.snd_add,Prod.smul_snd,smul_eq_mul]
    linear_combination -v.2 * hw

theorem parallel (hu : prim u) (he : det u v = 0) : ∃ j : ℤ, v = j • u := by
  obtain ⟨w,hw⟩ := hu
  refine ⟨det v w,?_⟩
  simpa only [he,zero_smul,add_zero] using expansion hw v

def plus (D : ℤ) (u : V) : V := (3*D*u.1-u.2,u.1+3*D*u.2)
def minus (D : ℤ) (u : V) : V := (3*D*u.1+u.2,3*D*u.2-u.1)

theorem norm_plus (h : sqLen u = D) : sqLen (plus D u) = (9*D^2+1)*D := by
  unfold sqLen at *
  simp only [plus]
  linear_combination (9*D^2+1)*h

theorem norm_minus (h : sqLen u = D) : sqLen (minus D u) = (9*D^2+1)*D := by
  unfold sqLen at *
  simp only [minus]
  linear_combination (9*D^2+1)*h

theorem prim_plus (h : sqLen u = D) (hp : prim u) : prim (plus D u) := by
  obtain ⟨w,hw⟩ := hp
  refine ⟨plus D w + (9*D) • u,?_⟩
  unfold sqLen at h
  unfold det at *
  simp only [plus,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
  linear_combination (9*D^2+1)*hw - 9*D*h

theorem prim_minus (h : sqLen u = D) (hp : prim u) : prim (minus D u) := by
  obtain ⟨w,hw⟩ := hp
  refine ⟨minus D w - (9*D) • u,?_⟩
  unfold sqLen at h
  unfold det at *
  simp only [minus,Prod.fst_sub,Prod.snd_sub,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
  linear_combination (9*D^2+1)*hw - 9*D*h

theorem det_plus (D : ℤ) (u v : V) :
    det (plus D u) (plus D v) = (9*D^2+1)*det u v := by
  simp only [plus,det]
  ring

theorem mixed (hD : 1 < D) (hu : sqLen u = D) (hv : sqLen v = D) (hp : prim v) :
    det (minus D u) (plus D v) ≠ 0 := by
  intro he
  have e : det (plus D v) (minus D u) = 0 := by
    unfold det at he ⊢
    linear_combination -he
  obtain ⟨j,hj⟩ := parallel (prim_plus hv hp) e
  have h1 : det (plus D u) (minus D u) = -(6*D^2) := by
    simp only [det,plus,minus]
    unfold sqLen at hu
    linear_combination -6*D*hu
  have h2 : det (plus D u) (minus D u) = (9*D^2+1) * (j * det u v) := by
    rw [hj, mul_left_comm _ j, ← det_plus]
    simp only [det,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
    ring
  have hd : 9*D^2+1 ∣ 6*D^2 := by
    rw [← dvd_neg,← h1,h2]
    exact dvd_mul_right _ _
  have := Int.le_of_dvd (by nlinarith : (0:ℤ) < 6*D^2) hd
  nlinarith

end

/-! ## Growing a family of primitive vectors -/

noncomputable section
variable {n : ℕ} {D : ℤ} {u v : V}

structure Family (D : ℤ) (U : Fin n → V) : Prop where
  large : 1 < D
  norm : ∀ i, sqLen (U i) = D
  primitive : ∀ i, prim (U i)
  separated : Pairwise (fun i j => det (U i) (U j) ≠ 0)

theorem grow (hn : 0 < n) {U : Fin n → V} (h : Family D U) :
    ∃ U' : Fin (n+1) → V, Family ((9*D^2+1)*D) U' := by
  let i0 : Fin n := ⟨0,hn⟩
  let f : Fin (n+1) → V := Fin.cons (minus D (U i0)) (fun i => plus D (U i))
  refine ⟨f,?_,?_,?_,?_⟩
  · have he : 0 ≤ 9*D^2*D := by have := h.large; positivity
    nlinarith [h.large]
  · intro i
    cases i using Fin.cases with
    | zero => exact norm_minus (h.norm _)
    | succ i => simpa [f] using norm_plus (h.norm i)
  · intro i
    cases i using Fin.cases with
    | zero => exact prim_minus (h.norm _) (h.primitive _)
    | succ i => simpa [f] using prim_plus (h.norm i) (h.primitive i)
  · intro i j hij
    cases i using Fin.cases <;> cases j using Fin.cases
    · exact (hij rfl).elim
    · rename_i j
      simpa [f] using mixed h.large (h.norm i0) (h.norm j) (h.primitive j)
    · rename_i i
      have he := mixed h.large (h.norm i0) (h.norm i) (h.primitive i)
      simp only [f,Fin.cons_zero,Fin.cons_succ]
      intro e
      apply he
      unfold det at e ⊢
      linear_combination -e
    · rename_i i j
      simp only [f,Fin.cons_succ,det_plus]
      exact mul_ne_zero (by positivity) (h.separated (fun he => hij (congrArg Fin.succ he)))

theorem many (n : ℕ) (hn : 0 < n) : ∃ D U, Family (n := n) D U := by
  induction n,hn using Nat.le_induction with
  | base =>
    refine ⟨5,fun _ => (2,1),by decide,fun _ => by norm_num [sqLen],?_,?_⟩
    · intro _
      exact ⟨(1,1),by norm_num [det]⟩
    · intro i j hij
      exact (hij (Subsingleton.elim _ _)).elim
  | succ n hn ih =>
    obtain ⟨d,U,h⟩ := ih
    exact ⟨_,grow hn h⟩

theorem det_big (hd : 1 < D) (hu : sqLen u = D) (hv : sqLen v = D)
    (he : det u v ≠ 0) : 1 < |det u v| := by
  let b := u.1*v.1 + u.2*v.2
  have hi : b^2 + det u v ^ 2 = D^2 := by
    calc
      _ = sqLen u * sqLen v := by unfold b det sqLen; ring
      _ = _ := by rw [hu,hv,sq]
  by_contra! h
  have hp := abs_pos.mpr he
  have hw : |det u v| = 1 := by omega
  have hd' : det u v ^ 2 = 1 := by rw [← sq_abs,hw,one_pow]
  rw [hd',← sq_abs b] at hi
  by_cases hb : D ≤ |b|
  · nlinarith
  · have := show |b| ≤ D-1 by omega
    nlinarith [abs_nonneg b]

end

/-! ## Euclidean congruence -/

noncomputable section

def vec (a b c : ℝ) : E := WithLp.toLp 2 ![a,b,c]

@[simp] theorem vec_zero (a b c : ℝ) : vec a b c 0 = a := rfl
@[simp] theorem vec_one (a b c : ℝ) : vec a b c 1 = b := rfl
@[simp] theorem vec_two (a b c : ℝ) : vec a b c 2 = c := rfl

theorem ext3 {p q : E} (h0 : p 0 = q 0) (h1 : p 1 = q 1) (h2 : p 2 = q 2) : p=q := by
  apply PiLp.ext
  intro i
  fin_cases i <;> assumption

def put (u : V) (a b c : ℝ) :=
  vec ((u.1*a-u.2*b) / sqLen u) ((u.2*a+u.1*b) / sqLen u) c

variable {u v : V}

theorem norm_cast (u : V) : (sqLen u : ℝ) = (u.1:ℝ)^2+(u.2:ℝ)^2 := by
  unfold sqLen
  push_cast
  rfl

theorem put_along (h : 0 < sqLen u) (a b c : ℝ) : along u (put u a b c) = a := by
  have hn : (sqLen u:ℝ) ≠ 0 := by exact_mod_cast h.ne'
  simp only [along,put,vec_zero,vec_one]
  field_simp
  rw [norm_cast]
  ring

theorem put_across (h : 0 < sqLen u) (a b c : ℝ) : across u (put u a b c) = b := by
  have hn : (sqLen u:ℝ) ≠ 0 := by exact_mod_cast h.ne'
  simp only [across,put,vec_zero,vec_one]
  field_simp
  rw [norm_cast]
  ring

theorem put_back (h : 0 < sqLen u) (p : E) :
    put u (along u p) (across u p) (p 2) = p := by
  have hn : (sqLen u:ℝ) ≠ 0 := by exact_mod_cast h.ne'
  apply ext3
  · simp only [put,vec_zero,along,across]
    field_simp
    rw [norm_cast]
    ring
  · simp only [put,vec_one,along,across]
    field_simp
    rw [norm_cast]
    ring
  · rfl

theorem distance (u : V) (p q : E) :
    (sqLen u:ℝ) * dist p q ^ 2 =
      (along u p - along u q)^2 + (across u p - across u q)^2 +
        (sqLen u:ℝ)*(p 2 - q 2)^2 := by
  rw [dist_eq_norm, EuclideanSpace.norm_sq_eq,Fin.sum_univ_three]
  simp only [Real.norm_eq_abs,sq_abs, PiLp.sub_apply,norm_cast,along,across]
  ring

def turn (u v : V) (p : E) := put v (along u p) (across u p) (p 2)

theorem turn_bij (hu : 0 < sqLen u) (hv : 0 < sqLen v) (p : E) :
    turn u v (turn v u p) = p := by
  simp only [turn,put_along hu,put_across hu]
  exact put_back hv _

theorem turn_iso (hu : 0 < sqLen u) (he : sqLen u = sqLen v) : Isometry (turn u v) := by
  have hv : 0 < sqLen v := he ▸ hu
  apply isometry_iff_dist_eq.mpr
  intro p q
  apply (sq_eq_sq₀ (dist_nonneg) (dist_nonneg)).mp
  apply mul_left_cancel₀ (show (sqLen v:ℝ) ≠ 0 by exact_mod_cast hv.ne')
  rw [distance, ← he, distance u p q]
  simp only [turn,put_along hv,put_across hv]
  rfl

def rotation (hu : 0 < sqLen u) (he : sqLen u = sqLen v) : E ≃ᵢ E :=
  IsometryEquiv.mk' (turn u v) (turn v u) (turn_bij hu (he ▸ hu)) (turn_iso hu he)

theorem turn_box (hu : 0 < sqLen u) (he : sqLen u = sqLen v) :
    rotation hu he '' brick u = brick v := by
  have hv : 0 < sqLen v := he ▸ hu
  ext q
  obtain ⟨p,rfl⟩ := (rotation hu he).surjective q
  simp only [Set.mem_image, (rotation hu he).injective.eq_iff, exists_eq_right]
  change p ∈ brick u ↔ turn u v p ∈ brick v
  simp only [brick,Set.mem_ofPred,turn,put_along hv,put_across hv,he]
  rfl

end

/-! ## The geometry of a closed box -/

noncomputable section
variable {u : V}

theorem mem_shift {p z : E} {B : Set E} : p ∈ shift z B ↔ p-z ∈ B := by
  constructor
  · rintro ⟨x,hx,rfl⟩
    rwa [add_sub_cancel_left]
  · intro h
    exact ⟨p-z,h,add_sub_cancel _ _⟩

theorem compact_brick (hu : 0 < sqLen u) : IsCompact (brick u) := by
  let a := (sqLen u:ℝ)/2
  let R := Icc (-a) a ×ˢ Icc (-(1/2:ℝ)) (1/2) ×ˢ Icc (-(1/2:ℝ)) (1/2)
  let f : ℝ × ℝ × ℝ → E := fun x => put u x.1 x.2.1 x.2.2
  have he : f '' R = brick u := by
    ext p
    constructor
    · rintro ⟨⟨x,y,z⟩,⟨hx,hy,hz⟩,rfl⟩
      simp only [f,brick,mem_ofPred_eq,put_along hu,put_across hu]
      exact ⟨abs_le.mpr hx,abs_le.mpr hy,abs_le.mpr hz⟩
    · rintro ⟨hx,hy,hz⟩
      exact ⟨(along u p,across u p,p 2),
        ⟨abs_le.mp hx,abs_le.mp hy,abs_le.mp hz⟩,put_back hu p⟩
  rw [← he]
  apply (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)).image
  apply (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp
    (f := fun x : ℝ × ℝ × ℝ => (f x).ofLp)
  apply continuous_pi
  intro i
  fin_cases i <;> simp [f,put,vec] <;> fun_prop

theorem combo {a b x y c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a+b=1)
    (hx : |x| ≤ c) (hy : |y| ≤ c) : |a*x + b*y| ≤ c := by
  calc
    _ ≤ |a*x|+|b*y| := abs_add_le _ _
    _ = a*|x|+b*|y| := by rw [abs_mul,abs_mul, abs_of_nonneg ha,abs_of_nonneg hb]
    _ ≤ a*c+b*c := by gcongr
    _ = c := by rw [← add_mul,hab,one_mul]

theorem convex_brick (u : V) : Convex ℝ (brick u) := by
  rintro p ⟨h1,h2,h3⟩ q ⟨k1,k2,k3⟩ a b ha hb hab
  have h := combo ha hb hab h1 k1
  have k := combo ha hb hab h2 k2
  unfold brick
  simp only [mem_ofPred_eq]
  rw [show along u (a • p + b • q) = a*along u p + b*along u q by
    simp only [along,PiLp.add_apply,PiLp.smul_apply,smul_eq_mul]; ring]
  exact ⟨h,by
    rw [show across u (a • p + b • q) = a*across u p + b*across u q by
      simp only [across,PiLp.add_apply,PiLp.smul_apply,smul_eq_mul]; ring]
    exact k, combo ha hb hab h3 k3⟩

theorem inner (z : E) (hu : 0 < sqLen u) : z ∈ interior (shift z (brick u)) := by
  let S := {p : E | |along u (p-z)| < sqLen u / (2:ℝ)} ∩
    {p : E | |across u (p-z)| < 1/2} ∩ {p : E | |(p-z) 2| < 1/2}
  have ho : IsOpen S := by
    apply IsOpen.inter (IsOpen.inter _ _) <;>
      apply isOpen_lt _ continuous_const <;> (try simp only [along,across]) <;> fun_prop
  have hz : z ∈ S := by
    have : (0:ℝ) < sqLen u := by exact_mod_cast hu
    simp [S,along,across]
    all_goals positivity
  apply mem_interior_iff_mem_nhds.mpr
  apply Filter.mem_of_superset (ho.mem_nhds hz)
  rintro p ⟨⟨h,k⟩,l⟩
  exact mem_shift.mpr ⟨h.le,k.le,l.le⟩

theorem strict_scale {M x t : ℝ} (hM : 0 < M) (ht : 1 < t) (hx : |t*x| ≤ M) :
    x ∈ Ico (-M) M := by
  rw [abs_mul,abs_of_pos (by linarith : 0 < t)] at hx
  have : |x| < M := by nlinarith
  exact ⟨(abs_lt.mp this).1.le,(abs_lt.mp this).2⟩

theorem includes_interior (z : E) (hu : 0 < sqLen u) :
    interior (shift z (brick u)) ⊆ shift z (half u) := by
  intro p hp
  let f := fun t : ℝ => z + t • (p-z)
  have hf : Continuous f := by unfold f; fun_prop
  have hm : shift z (brick u) ∈ 𝓝 (f 1) := by
    simpa [f] using mem_interior_iff_mem_nhds.mp hp
  obtain ⟨l,r,⟨hl,hr⟩,hs⟩ := mem_nhds_iff_exists_Ioo_subset.mp
    ((hf.continuousAt (x := 1)).preimage_mem_nhds hm)
  obtain ⟨t,ht,ht'⟩ := exists_between hr
  have hb : z + t • (p-z) ∈ shift z (brick u) := hs ⟨hl.trans ht,ht'⟩
  rw [mem_shift,add_sub_cancel_left] at hb
  obtain ⟨h,k,m⟩ := hb
  rw [show along u (t • (p-z)) = t*along u (p-z) by
    simp only [along,PiLp.smul_apply,smul_eq_mul]; ring] at h
  rw [show across u (t • (p-z)) = t*across u (p-z) by
    simp only [across,PiLp.smul_apply,smul_eq_mul]; ring] at k
  apply mem_shift.mpr
  unfold half
  simp only [mem_ofPred_eq,neg_div]
  exact ⟨strict_scale (by positivity) ht h,strict_scale (by norm_num) ht k,
    strict_scale (by norm_num) ht m⟩

theorem inside (z : E) (u : V) : shift z (half u) ⊆ shift z (brick u) := by
  intro p hp
  rw [mem_shift,half,mem_ofPred_eq,neg_div,neg_div] at hp
  obtain ⟨⟨a,b⟩,⟨c,d⟩,e,f⟩ := hp
  exact mem_shift.mpr ⟨abs_le.mpr ⟨a,b.le⟩,abs_le.mpr ⟨c,d.le⟩,abs_le.mpr ⟨e,f.le⟩⟩

end

/-! ## Half-open fundamental rectangles -/

noncomputable section
variable {u : V}

def dotZ (u v : V) := u.1*v.1 + u.2*v.2

def planar (u : V) (p : E) (k : V) : Prop :=
  along u p - dotZ u k ∈ Ico (-(sqLen u:ℝ)/2) (sqLen u / (2:ℝ)) ∧
  across u p - det u k ∈ Ico (-1/2) (1/2)

/-- A centered interval closed at the lower end fixes ties at half-integers. -/
theorem nearest (a L : ℝ) (hL : 0 < L) :
    ∃ m : ℤ, a - m*L ∈ Ico (-L/2) (L/2) := by
  let m := ⌊a/L+1/2⌋
  have h₁ : (m:ℝ) ≤ a/L+1/2 := Int.floor_le _
  have h₂ : a/L+1/2 < (m:ℝ)+1 := Int.lt_floor_add_one _
  have h₃ := mul_le_mul_of_nonneg_right h₁ hL.le
  have h₄ := mul_lt_mul_of_pos_right h₂ hL
  rw [add_mul,div_mul_cancel₀ _ hL.ne'] at h₃ h₄
  exact ⟨m,by linarith,by linarith⟩

theorem unique_step {a b c L : ℝ} (hL : 0 < L)
    (hb : a-b ∈ Ico (-L/2) (L/2)) (hc : a-c ∈ Ico (-L/2) (L/2))
    {m : ℤ} (he : b-c = m*L) : m = 0 := by
  obtain ⟨b₁,b₂⟩ := hb
  obtain ⟨c₁,c₂⟩ := hc
  have hu : (m:ℝ) < 1 := (mul_lt_mul_iff_left₀ hL).mp (by linarith)
  have hl : (-1:ℝ) < m := (mul_lt_mul_iff_left₀ hL).mp (by linarith)
  have : m < 1 := by exact_mod_cast hu
  have : -1 < m := by exact_mod_cast hl
  omega

theorem unit_step {a : ℝ} {b c : ℤ}
    (hb : a-b ∈ Ico (-1/2) (1/2)) (hc : a-c ∈ Ico (-1/2) (1/2)) : b = c := by
  apply sub_eq_zero.mp
  exact unique_step (a := a) (L := 1) (by norm_num) hb hc (by simp)

theorem planar_tiles (hu : 0 < sqLen u) (hp : prim u) (p : E) : ∃! k, planar u p k := by
  have hd : (0:ℝ) < sqLen u := by exact_mod_cast hu
  obtain ⟨w,hw⟩ := hp
  obtain ⟨b,hb⟩ := nearest (across u p) 1 (by norm_num)
  obtain ⟨a,ha⟩ := nearest (along u p - b * (dotZ u w:ℝ)) (sqLen u) hd
  let k : V := a • u + b • w
  have k₁ : dotZ u k = a * sqLen u + b * dotZ u w := by
    simp only [k,dotZ,sqLen,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
    ring
  have k₂ : det u k = b := by
    simp only [k,det,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
    unfold det at hw
    linear_combination b*hw
  have hk : planar u p k := by
    constructor
    · rw [k₁,Int.cast_add,Int.cast_mul,Int.cast_mul,sub_add_eq_sub_sub_swap]
      exact ha
    · rw [k₂]
      simpa only [mul_one] using hb
  refine ⟨k,hk,?_⟩
  intro j hj
  have e : det u (j-k) = 0 := by
    rw [show det u (j-k) = det u j - det u k by
      simp only [det,Prod.fst_sub,Prod.snd_sub]; ring,unit_step hj.2 hk.2,sub_self]
  obtain ⟨m,hm⟩ := parallel ⟨w,hw⟩ e
  have d : dotZ u j - dotZ u k = m * sqLen u := by
    rw [show dotZ u j - dotZ u k = dotZ u (j-k) by
      simp only [dotZ,Prod.fst_sub,Prod.snd_sub]; ring,hm]
    simp only [dotZ,Prod.smul_fst,Prod.smul_snd,smul_eq_mul,sqLen]
    ring
  have h0 : m = 0 := unique_step hd hj.1 hk.1 (by exact_mod_cast d)
  exact sub_eq_zero.mp (hm.trans (by rw [h0,zero_smul]))

end

/-! ## The vertical coordinate and unique ownership -/

noncomputable section
variable {n : ℕ} {U : Fin n → V} {D : ℤ}

theorem Family.pos (h : Family D U) (i : Fin n) : 0 < sqLen (U i) :=
  (h.norm i).symm ▸ lt_trans (by decide) h.large

def level (i : Fin n) (b : ℤ) := (i.val:ℤ) + n*b

theorem level_repr (hn : 0 < n) (l : ℤ) : ∃ i : Fin n, ∃ b, level i b = l := by
  have h : (0:ℤ) < n := by exact_mod_cast hn
  have hlo := Int.emod_nonneg l h.ne'
  have hhi := Int.emod_lt_of_pos l h
  refine ⟨⟨(l%n).toNat,by omega⟩,l/n,?_⟩
  change (((l%n).toNat:ℤ) + (n:ℤ)*(l/n)) = l
  rw [Int.toNat_of_nonneg hlo,Int.emod_add_mul_ediv]

theorem level_inj {i j : Fin n} {b c : ℤ} (h : level i b = level j c) : i=j ∧ b=c := by
  have m := congrArg (fun a : ℤ => a % n) h
  simp only [level,Int.add_mul_emod_self_left] at m
  rw [Int.emod_eq_of_lt (by omega) (by omega),Int.emod_eq_of_lt (by omega) (by omega)] at m
  have hij : i=j := by omega
  subst j
  exact ⟨rfl,mul_left_cancel₀ (by omega : (n:ℤ) ≠ 0) (add_left_cancel h)⟩

theorem center_vec (i : Fin n) (k : Lattice) :
    center i k = vec k.1.1 k.1.2 (level i k.2) := by
  apply ext3
  · change (k.1.1:ℝ) + 0 = _
    rw [add_zero,vec_zero]
  · change (k.1.2:ℝ) + 0 = _
    rw [add_zero,vec_one]
  · change (n:ℝ)*k.2 + i.val = _
    rw [vec_two,level]
    push_cast
    ring

theorem owned_iff (U : Fin n → V) (p : E) (i : Fin n) (k : V) (b : ℤ) :
    p ∈ owned U (i,k,b) ↔ planar (U i) p k ∧ p 2 - level i b ∈ Ico (-1/2) (1/2) := by
  change p ∈ shift (center i (k,b)) (half (U i)) ↔ _
  have e : along (U i) (p-center i (k,b)) = along (U i) p - dotZ (U i) k := by
    simp only [along,center_vec,PiLp.sub_apply,vec_zero,vec_one,dotZ]
    push_cast
    ring
  have d : across (U i) (p-center i (k,b)) = across (U i) p - det (U i) k := by
    simp only [across,center_vec,PiLp.sub_apply,vec_zero,vec_one,det]
    push_cast
    ring
  rw [mem_shift,half,mem_ofPred_eq,e,d,PiLp.sub_apply,center_vec,vec_two,planar,and_assoc]

theorem tiling (hn : 0 < n) (h : Family D U) (p : E) : ∃! s, p ∈ owned U s := by
  obtain ⟨l,hl⟩ := nearest (p 2) 1 (by norm_num)
  rw [mul_one] at hl
  obtain ⟨i,b,rfl⟩ := level_repr hn l
  obtain ⟨k,hk,hu⟩ := planar_tiles (h.pos i) (h.primitive i) p
  refine ⟨(i,k,b),(owned_iff ..).mpr ⟨hk,hl⟩,?_⟩
  rintro ⟨j,v,c⟩ h'
  rw [owned_iff] at h'
  obtain ⟨rfl,rfl⟩ := level_inj (unit_step h'.2 hl)
  rw [hu v h'.1]

end

/-! ## Distinct positions and the full group of periods -/

noncomputable section
variable {n : ℕ} {U : Fin n → V} {D : ℤ}

theorem zero_brick (u : V) : (0:E) ∈ brick u := by
  have hs : (0:ℝ) ≤ sqLen u := by rw [norm_cast]; positivity
  simp [brick,along,across]
  all_goals positivity

theorem shift_trivial {B : Set E} (hc : IsCompact B) (hn : B.Nonempty)
    {z : E} (h : shift z B = B) : z = 0 := by
  apply PiLp.ext
  intro i
  have hf : Continuous (fun p : E => p i) := PiLp.continuous_apply _ _ _
  obtain ⟨p,hp,hmax⟩ := hc.exists_isMaxOn hn hf.continuousOn
  have hm : z+p ∈ B := h ▸ (show z+p ∈ shift z B from ⟨p,hp,rfl⟩)
  have h' := hp
  rw [← h,mem_shift] at h'
  have h₁ : (z+p) i ≤ p i := hmax hm
  have h₂ : (p-z) i ≤ p i := hmax h'
  change z i = 0
  rw [PiLp.add_apply] at h₁
  rw [PiLp.sub_apply] at h₂
  linarith

theorem tips (u : V) {t : ℝ} (ht : |t| ≤ 1/2) :
    vec (t*u.1) (t*u.2) 0 ∈ brick u := by
  have hs : (0:ℝ) ≤ sqLen u := by rw [norm_cast]; positivity
  refine ⟨?_,?_,by norm_num⟩
  · rw [show along u (vec (t*u.1) (t*u.2) 0) = t*sqLen u by
      simp only [along,vec_zero,vec_one,norm_cast]; ring, abs_mul,abs_of_nonneg hs]
    linarith [mul_le_mul_of_nonneg_right ht hs]
  · rw [show across u (vec (t*u.1) (t*u.2) 0) = 0 by
      simp only [across,vec_zero,vec_one]; ring]
    norm_num

theorem positions (h : Family D U) (i j : Fin n) (z : E)
    (he : shift z (brick (U i)) = brick (U j)) : i=j ∧ z=0 := by
  have hk (t : ℝ) (ht : |t| ≤ 1/2) :
      |across (U j) z + t*det (U j) (U i)| ≤ 1/2 := by
    let p := vec (t*(U i).1) (t*(U i).2) 0
    have hm : z+p ∈ brick (U j) := by
      rw [← he]
      exact ⟨p,tips (U i) ht,rfl⟩
    rw [show across (U j) z + t*det (U j) (U i) = across (U j) (z+p) by
      simp only [p,across,det,PiLp.add_apply,vec_zero,vec_one]; push_cast; ring]
    exact hm.2.1
  have hij : i=j := by
    by_contra hij
    have h₁ := abs_le.mp (hk (1/2) (by norm_num))
    have h₂ := abs_le.mp (hk (-1/2) (by norm_num))
    have hd : |(det (U j) (U i):ℝ)| ≤ 1 := abs_le.mpr ⟨by linarith,by linarith⟩
    exact (det_big h.large (h.norm j) (h.norm i) (h.separated (Ne.symm hij))).not_ge
      (by exact_mod_cast hd)
  subst j
  exact ⟨rfl,shift_trivial (compact_brick (h.pos i)) ⟨0,zero_brick _⟩ he⟩

theorem shifts (x y : E) (B : Set E) : shift x (shift y B) = shift (x+y) B := by
  simp only [shift,image_image,add_assoc]

theorem shift_zero (B : Set E) : shift 0 B = B := by
  ext p
  rw [mem_shift,sub_zero]

theorem congruent (h : Family D U) (s t : Index n) :
    ∃ f : E ≃ᵢ E, f '' tile U s = tile U t := by
  let x := center s.1 s.2
  let y := center t.1 t.2
  let g := rotation (h.pos s.1) ((h.norm s.1).trans (h.norm t.1).symm)
  refine ⟨((IsometryEquiv.addLeft (-x)).trans g).trans (IsometryEquiv.addLeft y),?_⟩
  change (fun p => y + g (-x+p)) '' shift x (brick (U s.1)) = shift y (brick (U t.1))
  rw [← turn_box (h.pos s.1) ((h.norm s.1).trans (h.norm t.1).symm)]
  simp only [shift,image_image,neg_add_cancel_left]
  rfl

theorem period_zero (n : ℕ) : period n 0 = 0 := by
  change vec (↑(0:ℤ)) (↑(0:ℤ)) ((n:ℝ)*(↑(0:ℤ))) = 0
  apply ext3 <;> simp

theorem center_plus (i : Fin n) (a b : Lattice) :
    period n a + center i b = center i (a+b) := by
  rw [center_vec,center_vec]
  change vec a.1.1 a.1.2 ((n:ℝ)*a.2) + _ = _
  apply ext3 <;> simp [level]
  ring

theorem periods (hn : 0 < n) (h : Family D U) (z : E) :
    (∀ s, ∃ t, shift z (tile U s) = tile U t) ↔ z ∈ range (period n) := by
  constructor
  · intro hz
    let i : Fin n := ⟨0,hn⟩
    obtain ⟨⟨j,k⟩,he⟩ := hz (i,0)
    change shift z (shift (center i 0) (brick (U i))) =
      shift (center j k) (brick (U j)) at he
    have ht := congrArg (shift (-center j k)) he
    simp only [shifts,neg_add_cancel,shift_zero] at ht
    obtain ⟨rfl,h0⟩ := positions h i j _ ht
    unfold OMA.S_mo_289063.center at h0
    rw [period_zero,zero_add] at h0
    refine ⟨k,?_⟩
    linear_combination (norm := abel) -h0
  · rintro ⟨k,rfl⟩ ⟨i,b⟩
    refine ⟨(i,k+b),?_⟩
    simp only [tile,shifts,center_plus]

end

/-! ## A connected fundamental cluster -/

noncomputable section
variable {n : ℕ} {U : Fin n → V} {D : ℤ}

theorem line_mem (U : Fin n → V) (i : Fin n) {x : ℝ} (hx : |x-i.val| ≤ 1/2) :
    vec 0 0 x ∈ tile U (i,0) := by
  have h : (0:ℝ) ≤ sqLen (U i) := by rw [norm_cast]; positivity
  change vec 0 0 x ∈ shift (center i 0) (brick (U i))
  rw [mem_shift,center_vec]
  have hc : level i 0 = (i.val:ℤ) := by simp [level]
  change vec 0 0 x - vec (↑(0:ℤ)) (↑(0:ℤ)) (level i 0) ∈ brick (U i)
  rw [hc,Int.cast_natCast,Int.cast_zero]
  refine ⟨?_,?_,hx⟩
  · simp [along]
    all_goals positivity
  · simp [across]

theorem meet (U : Fin n → V) (i : Fin n) :
    (tile U (i,0) ∩ tile U (Order.succ i,0)).Nonempty := by
  have he : i ≤ Order.succ i := Order.le_succ i
  have hb : (Order.succ i).val ≤ i.val + 1 := by
    by_cases hl : i.val + 1 < n
    · exact Fin.le_def.mp (Order.succ_le_of_lt (show i < (⟨i.val+1,hl⟩ : Fin n) from Nat.lt_succ_self _))
    · omega
  have h1 : (i.val:ℝ) ≤ (Order.succ i).val := by exact_mod_cast (Fin.le_def.mp he)
  have h2 : ((Order.succ i).val:ℝ) ≤ (i.val:ℝ)+1 := by exact_mod_cast hb
  refine ⟨vec 0 0 (i.val+1/2),line_mem U i ?_,line_mem U (Order.succ i) ?_⟩ <;>
    rw [abs_le] <;> constructor <;> linarith

theorem compact_tile (h : Family D U) (s : Index n) : IsCompact (tile U s) :=
  (compact_brick (h.pos s.1)).image (continuous_const.add continuous_id)

theorem convex_tile (U : Fin n → V) (s : Index n) : Convex ℝ (tile U s) :=
  (convex_brick (U s.1)).translate _

theorem connected (U : Fin n → V) (hn : 0 < n) : IsConnected (cluster U) := by
  refine ⟨?_,IsPreconnected.iUnion_of_chain
    (s := fun i => tile U (i,0)) (fun i => (convex_tile U _).isPreconnected) (meet U)⟩
  let i : Fin n := ⟨0,hn⟩
  exact ⟨_,mem_iUnion.mpr ⟨i,line_mem U i (x := i.val) (by norm_num)⟩⟩

end
end Layers

open Layers

theorem OMA.solution : type_of% @OMA.S_mo_289063.main := by
  intro n hn
  obtain ⟨D,U,h⟩ := many n hn
  refine ⟨D,U,h.large,h.norm,?_,tiling hn h,congruent h,positions h,?_,
    connected U hn,periods hn h⟩
  · intro s
    exact ⟨compact_tile h s,convex_tile U s,⟨_,inner _ (h.pos _)⟩,
      includes_interior _ (h.pos _),inside _ _⟩
  · exact isCompact_iUnion (fun i => compact_tile h (i,0))
