import OMAStatements.S_mo_423396

namespace Windows423
open OMA.S_mo_423396 Matrix Finset
open scoped Matrix Classical
noncomputable section

section

variable {k m : ℕ} (g : Mat k m)

lemma at_entry (i : Fin k) (j : Fin m) : entry g i.val j.val = g i j := by
  simp [entry]

@[simp] lemma zero_west (i r : ℕ) : shape g i 0 r = 0 := by cases i <;> rw [shape]
@[simp] lemma zero_north (j r : ℕ) : shape g 0 j r = 0 := by rw [shape]

lemma bounds (hg : ∀ i j, 0 ≤ g i j) (i j : ℕ) :
    ∀ r, 0 ≤ shape g i j r ∧
      shape g (i-1) j r ≤ shape g i j r ∧
      shape g i (j-1) r ≤ shape g i j r ∧
      (min i j ≤ r → shape g i j r = 0) := by
  intro r
  cases i with
  | zero => simp
  | succ i =>
    cases j with
    | zero => simp
    | succ j =>
      have up := bounds hg i (j+1)
      have left := bounds hg (i+1) j
      have nw := bounds hg i j
      simp only [Nat.add_sub_cancel] at up left ⊢
      cases r with
      | zero =>
        have he : 0 ≤ entry g i j := by
          unfold entry
          split <;> [split; skip] <;> first | exact hg _ _ | exact le_rfl
        rw [shape]
        have := (up 0).1
        omega
      | succ r =>
        have u := up (r+1)
        have l := left (r+1)
        have a := up r
        have b := left r
        have c := nw r
        rw [shape]
        refine ⟨by omega, by omega, by omega, fun h => ?_⟩
        rcases le_total i j with h'|h'
        · rw [u.2.2.2 (by omega), l.2.2.2 (by omega), a.2.2.2 (by omega),
            c.2.2.2 (by omega)]
          omega
        · rw [u.2.2.2 (by omega), l.2.2.2 (by omega), b.2.2.2 (by omega),
            c.2.2.2 (by omega)]
          omega
termination_by i+j

lemma recover (hg : ∀ i j, 0 ≤ g i j) (i : ℕ) (hi : i ≤ k)
    (j : ℕ) (hj : j ≤ m) (r : ℕ) : expand (gt g) i j r = shape g i j r := by
  rw [expand]
  split
  · next h =>
    rw [recover hg i hi (j+1) h.2, recover hg (i+1) h.1 j hj,
      recover hg i hi (j+1) h.2, recover hg (i+1) h.1 j hj,
      recover hg (i+1) h.1 (j+1) h.2, shape.eq_4]
    omega
  · split
    · have u : i-(r+1) < k := by omega
      have v : j-(r+1) < m := by omega
      have t : min (k-(i-(r+1)+1)) (m-(j-(r+1)+1)) = r := by omega
      simp only [entry, u, v, dif_pos, gt, pack, Matrix.of_apply]
      rw [t, show i-(r+1)+1+r=i by omega, show j-(r+1)+1+r=j by omega]
    · exact ((bounds g hg i j r).2.2.2 (by omega)).symm
termination_by (k-i)+(m-j)
decreasing_by all_goals omega

end

section

variable {k m : ℕ} (g : Mat k m)

def rect (i j : ℕ) := ∑ b ∈ range j, ∑ a ∈ range i, entry g a b

lemma rect_next (i j : ℕ) :
    rect g (i+1) (j+1) + rect g i j =
      rect g i (j+1) + rect g (i+1) j + entry g i j := by
  unfold rect
  rw [sum_range_succ, sum_range_succ (f := fun b => ∑ a ∈ range i, entry g a b) j]
  rw [sum_range_succ (f := fun a => entry g a j) i]
  ring

lemma cut {n : ℕ} (i : Fin n) (f : ℕ → ℤ) :
    (∑ a : Fin n, if a ≤ i then f a.val else 0) = ∑ a ∈ range (i.val+1), f a := by
  rw [← sum_filter]
  apply sum_bij (fun a _ => a.val)
  · intro a ha
    exact mem_range.mpr (Nat.lt_succ_of_le (mem_filter.mp ha).2)
  · exact fun _ _ _ _ => Fin.ext
  · intro a ha
    have t := mem_range.mp ha
    exact ⟨⟨a, by omega⟩, mem_filter.mpr ⟨mem_univ _, Nat.le_of_lt_succ t⟩, rfl⟩
  · exact fun _ _ => rfl

lemma rectangle (i : Fin k) (j : Fin m) :
    (P k * g * (P m)ᵀ) i j = rect g (i.val+1) (j.val+1) := by
  rw [mul_apply, rect, ← cut j]
  refine sum_congr rfl fun b _ => ?_
  simp only [transpose_apply, P, of_apply, mul_ite, mul_one, mul_zero]
  split
  · rw [mul_apply, ← cut i]
    simp [at_entry, ite_mul]
  · rfl

lemma telescope (i j N : ℕ) :
    (∑ r ∈ range (N+1), (shape g (i+1) (j+1) r + shape g i j r -
      shape g i (j+1) r - shape g (i+1) j r)) =
      entry g i j + shape g i j N - min (shape g i (j+1) N) (shape g (i+1) j N) := by
  induction N with
  | zero =>
    rw [sum_range_one, shape.eq_3]
    omega
  | succ N ih =>
    rw [sum_range_succ, ih, shape.eq_4]
    omega

lemma count (hg : ∀ i j, 0 ≤ g i j) (i : ℕ) (hi : i ≤ k) (j : ℕ) (hj : j ≤ m) :
    (∑ r ∈ range (k+m+1), shape g i j r) = rect g i j := by
  cases i with
  | zero => simp [rect]
  | succ i =>
    cases j with
    | zero => simp [rect]
    | succ j =>
      have t := telescope g i j (k+m)
      rw [sum_sub_distrib, sum_sub_distrib, sum_add_distrib,
        count hg i (by omega) j (by omega),
        count hg i (by omega) (j+1) hj, count hg (i+1) hi j (by omega),
        (bounds g hg i j (k+m)).2.2.2 (by omega),
        (bounds g hg i (j+1) (k+m)).2.2.2 (by omega),
        (bounds g hg (i+1) j (k+m)).2.2.2 (by omega)] at t
      have u := rect_next g i j
      omega
termination_by i+j

lemma sizes_eq (hg : ∀ i j, 0 ≤ g i j) : sizes (gt g) = P k * g * (P m)ᵀ := by
  ext i j
  rw [sizes, of_apply, rectangle, ← count g hg (i.val+1) i.isLt (j.val+1) j.isLt]
  exact sum_congr rfl (fun r _ => recover g hg _ i.isLt _ j.isLt r)

lemma flow_base (i : ℕ) (hi : i ≤ k) (j : ℕ) (hj : j ≤ m) :
    flow (P k * g * (P m)ᵀ) i j 0 = rect g i j := by
  cases i with
  | zero => rw [flow]; simp [rect]
  | succ i =>
    cases j with
    | zero => rw [flow]; simp [rect]
    | succ j =>
      rw [flow, at_entry _ ⟨i,hi⟩ ⟨j,hj⟩, rectangle]

lemma flow_rows (i : ℕ) (hi : i ≤ k) (j : ℕ) (hj : j ≤ m) (r : ℕ) :
    shape g i j r = readRows (P k * g * (P m)ᵀ) i j r := by
  cases i with
  | zero => rw [shape, readRows, flow, flow, sub_self]
  | succ i =>
    cases j with
    | zero => rw [shape, readRows, flow, flow, sub_self]
    | succ j =>
      have up : i ≤ k := by omega
      have left : j ≤ m := by omega
      cases r with
      | zero =>
        rw [shape.eq_3, flow_rows i up (j+1) hj 0, flow_rows (i+1) hi j left 0]
        unfold readRows
        rw [flow.eq_4, flow_base g _ up _ hj, flow_base g _ hi _ left,
          flow_base g _ hi _ hj, flow_base g _ up _ left]
        have := rect_next g i j
        omega
      | succ r =>
        rw [shape.eq_4, flow_rows i up (j+1) hj (r+1), flow_rows (i+1) hi j left (r+1),
          flow_rows i up (j+1) hj r, flow_rows (i+1) hi j left r, flow_rows i up j left r]
        unfold readRows
        rw [flow.eq_4, flow.eq_4]
        omega
termination_by i+j

end

section

variable {k m : ℕ}

lemma detP (n : ℕ) : (P n).det = 1 := by
  rw [det_of_isLowerTriangular]
  · simp [P]
  · intro i j hij
    have h : i < j := hij
    simp [P, not_le.mpr h]

lemma undo (n : ℕ) : (P n).adjugate * P n = 1 := by
  rw [adjugate_mul, detP, one_smul]

lemma unright (n : ℕ) : (P n)ᵀ * (P n).adjugateᵀ = 1 := by
  rw [← transpose_mul, undo, transpose_one]

/-! The matrix determinant lemma over the integers, without inverting
the initial block. Updating other columns never changes a determinant
already having the common vector in one specified position. -/

variable (a : Mat k k) (u v : Fin k → ℤ)

def addCols (s : Finset (Fin k)) : Mat k k :=
  of fun i j => if j ∈ s then a i j + v j * u i else a i j

lemma step_cols (s : Finset (Fin k)) (j : Fin k) (hj : j ∉ s) :
    addCols a u v (insert j s) =
      (addCols a u v s).updateCol j ((fun i => addCols a u v s i j) + v j • u) := by
  ext i t
  by_cases h : t = j
  · subst t
    simp [addCols, hj]
  · simp [addCols, h]

lemma keep_col (s : Finset (Fin k)) (t : Fin k) :
    ((addCols a u v s).updateCol t u).det = (a.updateCol t u).det := by
  induction s using Finset.induction_on with
  | empty =>
    rw [show addCols a u v ∅ = a by ext; simp [addCols]]
  | @insert j s hj ih =>
    rw [step_cols a u v s j hj, ← ih]
    generalize addCols a u v s = d
    by_cases h : j = t
    · subst j
      congr 1
      ext i j
      by_cases hj : j = t <;> simp [hj]
    · have e :
          (d.updateCol j ((fun i => d i j) + v j • u)).updateCol t u =
          (d.updateCol t u).updateCol j
            (fun i => d.updateCol t u i j + v j • d.updateCol t u i t) := by
        ext i b
        by_cases hb : b = t
        · subst b
          simp [updateCol_ne (Ne.symm h)]
        · simp [updateCol_apply, hb, h]
      rw [e, det_updateCol_add_smul_self _ h]

lemma cols_det (s : Finset (Fin k)) :
    (addCols a u v s).det = a.det + ∑ t ∈ s, v t * (a.updateCol t u).det := by
  induction s using Finset.induction_on with
  | empty =>
    rw [show addCols a u v ∅ = a by ext; simp [addCols]]
    simp
  | @insert j s hj ih =>
    rw [step_cols a u v s j hj, det_updateCol_add, updateCol_eq_self,
      det_updateCol_smul, keep_col, ih, sum_insert hj]
    ring

lemma rank_one :
    (a + vecMulVec u v).det - a.det = v ⬝ᵥ (a.adjugate *ᵥ u) := by
  have e : a + vecMulVec u v = addCols a u v univ := by
    ext i j
    simp [addCols, vecMulVec_apply, mul_comm]
  rw [e, cols_det, add_sub_cancel_left, ← cramer_eq_adjugate_mulVec]
  exact sum_congr rfl fun j _ => by rw [cramer_apply]

end

section

variable {k m : ℕ} (g : Mat k m)

/-- Consecutive windows commute with any common left multiplication if
we move the test columns as well. -/
lemma covariant (a e l : Mat k k) (z : ℕ) (b : Fin k) :
    window (a*e) (a*l) (a*g) z b = a * window e l g z b := by
  ext i t
  simp only [window, of_apply, mul_apply]
  by_cases h : t.val+1 = k
  · simp [h]
  · let w := (z+(m+1)+t.val) % (k+m)
    by_cases s : w < k
    · simp [h, show (z+(m+1)+t.val) % (k+m) < k from s]
    · have u : w < k+m := Nat.mod_lt _ (by omega)
      have v : (z+(m+1)+t.val) % (k+m) - k < m := show w-k < m by omega
      simp [h, show ¬(z+(m+1)+t.val) % (k+m) < k from s, entry, v, mul_apply]

lemma windows_same (z : ℕ) (b : Fin k) :
    cross (P k) (P k * anti k) (P k * g) z b = cross 1 (anti k) g z b := by
  have h := covariant g (P k) 1 (anti k) z b
  rw [Matrix.mul_one] at h
  rw [cross, h, det_mul, detP, one_mul]
  rfl

lemma decode :
    twist g = anti k * ((front 1 (anti k) g).adjugate * back 1 (anti k) g) := by
  ext i j
  rw [mul_apply]
  simp only [anti, of_apply, ite_mul, zero_mul, sum_ite_eq', mem_univ, if_true]
  unfold twist
  dsimp only [of_apply]
  rw [← cramer_apply, cramer_eq_adjugate_mulVec]
  rfl

lemma changes_eq (hg : ∀ i j, 0 ≤ g i j) :
    changes (sizes (gt g)) = P k * twist g * (P m)ᵀ := by
  have a : front (P k) (P k * anti k) (P k * g) = front 1 (anti k) g :=
    Matrix.ext fun b t => windows_same g _ b
  have c : back (P k) (P k * anti k) (P k * g) = back 1 (anti k) g :=
    Matrix.ext fun b t => windows_same g _ b
  rw [sizes_eq g hg, changes]
  rw [Matrix.mul_assoc (P k * g), unright, Matrix.mul_one, a, c, decode]
  rw [← Matrix.mul_assoc (P k) (anti k), Matrix.mul_assoc (P k * anti k),
    Matrix.mul_assoc (front 1 (anti k) g).adjugate]
  ext i j
  rw [of_apply, rank_one]
  rfl

end

section

variable {r k m : ℕ}

/-! Cauchy–Binet. We sort the intermediate tuples, recovering both signs
by the same permutation. For another Lean proof over ℚ in a different
setting, see cauchy_binet_strict in the proof for OEIS A181199. -/

def inc (r k : ℕ) : Finset (Fin r → Fin k) := univ.filter StrictMono

lemma inc_iff {x : Fin r → Fin k} : x ∈ inc r k ↔ StrictMono x := by
  simp only [inc, mem_filter, mem_univ, true_and]

lemma sort_undo (x : Fin r → Fin k) (hx : StrictMono x) (s : Equiv.Perm (Fin r)) :
    (x ∘ s) ∘ Tuple.sort (x ∘ s) = x := by
  rw [Tuple.comp_perm_comp_sort_eq_comp_sort,
    Tuple.sort_eq_refl_iff_monotone.mpr hx.monotone]
  rfl

lemma group_tuples (F : (Fin r → Fin k) → ℤ)
    (hz : ∀ x, ¬Function.Injective x → F x = 0) :
    ∑ x, F x = ∑ x ∈ inc r k, ∑ s : Equiv.Perm (Fin r), F (x ∘ s) := by
  rw [← sum_filter_of_ne (p := Function.Injective)
    (fun x _ hx => by_contra fun h => hx (hz x h))]
  symm
  rw [← sum_product']
  apply sum_bij (fun w _ => w.1 ∘ w.2)
  · rintro ⟨x,s⟩ h
    have hx : StrictMono x := inc_iff.mp (mem_product.mp h).1
    exact mem_filter.mpr ⟨mem_univ _, hx.injective.comp s.injective⟩
  · rintro ⟨x,s⟩ hx ⟨y,t⟩ hy he
    have a : StrictMono x := inc_iff.mp (mem_product.mp hx).1
    have b : StrictMono y := inc_iff.mp (mem_product.mp hy).1
    change x ∘ s = y ∘ t at he
    have hxy : x = y := by
      rw [← sort_undo _ a s, he, sort_undo _ b t]
    subst y
    exact Prod.ext rfl (Equiv.ext (fun i => a.injective (congrFun he i)))
  · intro x hx
    have h := (mem_filter.mp hx).2
    let s := Tuple.sort x
    have hs : StrictMono (x ∘ s) := (Tuple.monotone_sort x).strictMono_of_injective
      (h.comp s.injective)
    refine ⟨(x ∘ s, s.symm), mem_product.mpr ⟨inc_iff.mpr hs, mem_univ _⟩, ?_⟩
    funext i
    exact congrArg x (s.apply_symm_apply i)
  · exact fun _ _ => rfl

lemma unpack (A B : Mat k r) :
    (Aᵀ * B).det = ∑ x : Fin r → Fin k,
      (A.submatrix x id).det * ∏ i, B (x i) i := by
  rw [det_apply]
  simp only [mul_apply, transpose_apply, Fintype.prod_sum, prod_mul_distrib,
    Units.smul_def, zsmul_eq_mul, Int.cast_id, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  rw [← det_transpose, det_apply, sum_mul]
  refine sum_congr rfl fun s _ => ?_
  simp only [transpose_apply, submatrix_apply, id_eq, Units.smul_def, zsmul_eq_mul,
    Int.cast_id, mul_assoc]

lemma binet (A B : Mat k r) :
    (Aᵀ * B).det = ∑ x ∈ inc r k, (A.submatrix x id).det * (B.submatrix x id).det := by
  rw [unpack, group_tuples]
  · refine sum_congr rfl fun x _ => ?_
    rw [det_apply (B.submatrix x id), mul_sum]
    refine sum_congr rfl fun s _ => ?_
    have h : A.submatrix (x ∘ s) id = (A.submatrix x id).submatrix s id := rfl
    rw [h, det_permute]
    simp only [submatrix_apply, id_eq, Units.smul_def, zsmul_eq_mul, Int.cast_id,
      Function.comp_apply]
    ring
  · intro x h
    unfold Function.Injective at h
    push Not at h
    obtain ⟨i,j,he,hne⟩ := h
    have e : A.submatrix x id i = A.submatrix x id j := by
      funext b
      rw [submatrix_apply, submatrix_apply, he]
    rw [det_zero_of_row_eq hne e, zero_mul]

end

section

variable {r k m : ℕ}

def supp (x : Fin r → Fin k) := univ.image x

lemma supp_card (x : Fin r → Fin k) (hx : StrictMono x) : (supp x).card = r := by
  simp [supp, card_image_of_injective _ hx.injective]

lemma rigid (x y : Fin r → Fin k) (hx : StrictMono x) (hy : StrictMono y)
    (he : supp x ⊆ supp y) : x = y := by
  have hc := supp_card y hy
  have ex := orderEmbOfFin_unique hc (f := x)
    (fun i => he (mem_image_of_mem x (mem_univ i))) hx
  have ey := orderEmbOfFin_unique hc (f := y)
    (fun i => mem_image_of_mem y (mem_univ i)) hy
  exact ex.trans ey.symm

def weight (u : Fin k → ℤ) (x : Fin r → Fin k) := ∏ i ∈ supp x, u i

/-- Coefficient extraction by successive slopes. The hypothesis on
integers of arbitrary size needs neither limits nor zero test weights. -/
lemma extract (c : (Fin r → Fin k) → ℤ)
    (h : ∀ u : Fin k → ℤ, (∀ i, 0 < u i) → 0 ≤ ∑ x ∈ inc r k, weight u x * c x)
    (a : Fin r → Fin k) (ha : StrictMono a) : 0 ≤ c a := by
  have H : ∀ s : Finset (Fin k), ∀ u : Fin k → ℤ, (∀ i, 0 < u i) →
      0 ≤ ∑ x ∈ inc r k with s ⊆ supp x, weight u x * c x := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      intro u hu
      simpa using h u hu
    | @insert i s hi ih =>
      intro u hu
      let f := fun x : Fin r → Fin k => weight u x * c x
      let t := (∑ x ∈ inc r k with s ⊆ supp x, f x) + 2
      have zero : 0 ≤ ∑ x ∈ inc r k with s ⊆ supp x, f x := ih u hu
      have pos : 0 < t := by unfold t; omega
      let v := fun j => u j * (if i = j then t else 1)
      have hv : ∀ j, 0 < v j := fun j => mul_pos (hu j) (by split <;> omega)
      have ht := ih v hv
      have e : (∑ x ∈ inc r k with s ⊆ supp x, weight v x * c x) =
          (∑ x ∈ inc r k with s ⊆ supp x, f x) +
          (t-1) * ∑ x ∈ inc r k with insert i s ⊆ supp x, f x := by
        rw [mul_sum, sum_filter, sum_filter, sum_filter, ← sum_add_distrib]
        apply sum_congr rfl
        intro x _
        have w : weight v x = weight u x * (if i ∈ supp x then t else 1) := by
          unfold weight v
          rw [prod_mul_distrib, prod_ite_eq]
        simp only [w, insert_subset_iff]
        by_cases hi' : i ∈ supp x <;> by_cases hs : s ⊆ supp x <;>
          simp [hi', hs, f]
        all_goals ring
      rw [e] at ht
      change 0 ≤ ∑ x ∈ inc r k with insert i s ⊆ supp x, f x
      by_contra! bad
      have neg : (∑ x ∈ inc r k with insert i s ⊆ supp x, f x) ≤ -1 := by omega
      have cp := mul_le_mul_of_nonneg_left neg (show 0 ≤ t-1 by omega)
      rw [mul_neg, mul_one] at cp
      unfold t at ht cp
      omega
  have s : (inc r k).filter (fun x => supp a ⊆ supp x) = {a} := by
    ext b
    rw [mem_filter, mem_singleton, inc_iff]
    exact ⟨fun h' => (rigid a b ha h'.1 h'.2).symm, fun e => by subst b; exact ⟨ha, le_rfl⟩⟩
  have C := H (supp a) (fun _ => 1) (fun _ => by decide)
  rw [s, sum_singleton] at C
  simpa [weight] using C

end

section

variable {r k m : ℕ}

def vander (x : Fin r → Fin k) := (vandermonde fun j => ((x j).val:ℤ) + 1).det

lemma vander_pos (x : Fin r → Fin k) (h : StrictMono x) : 0 < vander x := by
  rw [vander, det_vandermonde]
  refine prod_pos fun i _ => prod_pos fun j hj => ?_
  have e : (x i).val < (x j).val := h (mem_Ioi.mp hj)
  omega

lemma powers (u : Fin k → ℤ) (x : Fin r → Fin k) (h : StrictMono x) :
    ((moments r u).submatrix x id).det = weight u x * vander x := by
  rw [weight, supp, prod_image h.injective.injOn, vander]
  exact det_mul_column (fun i => u (x i)) (vandermonde (fun j => ((x j).val:ℤ) + 1))

lemma project (A : Mat k r) :
    (∀ u : Fin k → ℤ, (∀ i, 0 < u i) → 0 ≤ ((moments r u)ᵀ * A).det) ↔
      ∀ x : Fin r → Fin k, StrictMono x → 0 ≤ (A.submatrix x id).det := by
  constructor
  · intro h x hx
    let c := fun y : Fin r → Fin k => vander y * (A.submatrix y id).det
    have n : 0 ≤ c x := by
      apply extract c _ x hx
      intro u hu
      have e := h u hu
      rw [binet] at e
      convert e using 1
      apply sum_congr rfl
      intro y hy
      rw [powers _ _ (inc_iff.mp hy), mul_assoc]
    exact nonneg_of_mul_nonneg_right n (vander_pos x hx)
  · intro h u hu
    rw [binet]
    refine sum_nonneg fun x hx => ?_
    have i := inc_iff.mp hx
    rw [powers u x i]
    exact mul_nonneg (mul_pos (prod_pos fun b _ => hu b) (vander_pos x i)).le (h x i)

lemma second (g : Mat k m) (x : Fin r → Fin k) (v : Fin m → ℤ) :
    ((g * moments r v).submatrix x id).det =
      ((moments r v)ᵀ * (g.submatrix x id)ᵀ).det := by
  rw [← transpose_mul, det_transpose]
  rfl

lemma criterion (g : Mat k m) (hg : ∀ i j, 0 ≤ g i j) :
    TNN g ↔ Passes (gt g) := by
  have rule (r : ℕ) (u : Fin k → ℤ) (v : Fin m → ℤ) :
      probe r u * sizes (gt g) * (probe r v)ᵀ = (moments r u)ᵀ * (g * moments r v) := by
    rw [sizes_eq g hg, probe, probe, transpose_mul, transpose_transpose]
    simp only [Matrix.mul_assoc, ← Matrix.mul_assoc (P k).adjugate (P k), undo k,
      ← Matrix.mul_assoc (P m)ᵀ (P m).adjugateᵀ, unright m, Matrix.one_mul]
  constructor
  · intro h r u v hu hv
    rw [rule]
    apply (project _).mpr _ u hu
    intro x hx
    rw [second]
    apply (project _).mpr _ v hv
    intro y hy
    rw [← det_transpose]
    exact h _ x y hx hy
  · intro h r x y hx hy
    have n : 0 ≤ (((g.submatrix x id)ᵀ).submatrix y id).det := by
      apply (project _).mp _ y hy
      intro v hv
      rw [← second]
      apply (project _).mp _ x hx
      intro u hu
      rw [← rule]
      exact h _ u v hu hv
    rw [← det_transpose] at n
    exact n

end

section

variable {r k m : ℕ}

/-! The input content visible in a size minor. Each row of a prefix
minor is an initial interval. A nonsingular one must have every
nonempty interval length exactly once, in increasing order. -/

lemma full_prefix (x a : Fin r → Fin k) (hx : StrictMono x) (ha : StrictMono a)
    (h : ((P k).submatrix x a).det ≠ 0) : interlaces x a := by
  let S := fun i => univ.filter (fun j => a j ≤ x i)
  have mem (i j : Fin r) : j ∈ S i ↔ a j ≤ x i := by simp [S]
  have pos (i : Fin r) : 0 < (S i).card := by
    by_contra! t
    apply h
    apply det_eq_zero_of_row_eq_zero i
    intro j
    have ne : ¬a j ≤ x i := fun p =>
      (not_lt.mpr t) (card_pos.mpr ⟨j,(mem i j).mpr p⟩)
    simp [P, ne]
  have strict : StrictMono (fun i => (S i).card) := by
    intro i j hij
    apply card_lt_card
    rw [ssubset_iff_subset_ne]
    refine ⟨fun b hb => (mem j b).mpr (((mem i b).mp hb).trans (hx hij).le), ?_⟩
    intro e
    apply h
    apply det_zero_of_row_eq hij.ne
    funext b
    have same : a b ≤ x i ↔ a b ≤ x j := by rw [← mem, ← mem, e]
    simp [P, same]
  let c : Fin r → Fin r := fun i =>
    ⟨(S i).card - 1, by
      have h₁ := pos i
      have h₂ : (S i).card ≤ r := (card_le_univ _).trans_eq (Fintype.card_fin _)
      omega⟩
  have hc : StrictMono c := by
    intro i j hij
    change (S i).card-1 < (S j).card-1
    have h₁ : (S i).card < (S j).card := strict hij
    have h₂ := pos i
    omega
  have fixed : c = id := rigid c id hc strictMono_id (by simp [supp])
  intro i j
  have card : (S i).card = i.val+1 := by
    have eq : (S i).card-1 = i.val := congrArg Fin.val (congrFun fixed i)
    have t := pos i
    omega
  have yes : a i ≤ x i := by
    by_contra he
    have sub : S i ⊆ Iio i := fun b hb =>
      mem_Iio.mpr (ha.lt_iff_lt.mp (lt_of_le_of_lt ((mem i b).mp hb) (lt_of_not_ge he)))
    have le := card_le_card sub
    rw [Fin.card_Iio, card] at le
    omega
  have same : S i = Iic i := eq_of_superset_of_card_ge
    (fun b hb => (mem i b).mpr ((ha.monotone (mem_Iic.mp hb)).trans yes))
    (by rw [card, Fin.card_Iic])
  rw [← mem, same, mem_Iic]

lemma prefix_minor (x a : Fin r → Fin k) (hx : StrictMono x) (ha : StrictMono a) :
    ((P k).submatrix x a).det = if interlaces x a then 1 else 0 := by
  split
  · next h =>
    have e : (P k).submatrix x a = P r := by
      ext i j
      simp [P, h i j]
    rw [e, detP]
  · next h => exact by_contra fun hn => h (full_prefix x a hx ha hn)

lemma band_sum (x : Fin r → Fin k) (hx : StrictMono x) (B : Mat k r) :
    ((P k).submatrix x id * B).det =
      ∑ a ∈ band x, (B.submatrix a id).det := by
  have e : band x = (inc r k).filter (interlaces x) := by
    ext a
    simp [band, inc_iff]
  rw [← transpose_transpose ((P k).submatrix x id), binet, e, sum_filter]
  refine sum_congr rfl fun a ha => ?_
  have b : (((P k).submatrix x id)ᵀ).submatrix a id = ((P k).submatrix x a)ᵀ := rfl
  rw [b, det_transpose, prefix_minor x a hx (inc_iff.mp ha)]
  simp [ite_mul]

variable (g : Mat k m)

lemma minor_eq (hg : ∀ i j, 0 ≤ g i j) (x : Fin r → Fin k) (y : Fin r → Fin m)
    (hx : StrictMono x) (hy : StrictMono y) :
    ((sizes (gt g)).submatrix x y).det =
      ∑ a ∈ band x, ∑ b ∈ band y, (g.submatrix a b).det := by
  rw [sizes_eq g hg, Matrix.mul_assoc]
  change ((P k).submatrix x id * (g * ((P m).submatrix y id)ᵀ)).det = _
  rw [band_sum x hx]
  refine sum_congr rfl fun a _ => ?_
  change (g.submatrix a id * ((P m).submatrix y id)ᵀ).det = _
  rw [← det_transpose, transpose_mul, transpose_transpose, band_sum y hy]
  refine sum_congr rfl fun b _ => ?_
  exact det_transpose (g.submatrix a b)

lemma monotone_sizes (hg : ∀ i j, 0 ≤ g i j) (h : TNN g) : TNN (sizes (gt g)) := by
  intro r x y hx hy
  rw [minor_eq g hg x y hx hy]
  refine sum_nonneg fun a ha => sum_nonneg fun b hb => ?_
  exact h _ a b (mem_filter.mp ha).2.1 (mem_filter.mp hb).2.1

end

end
end Windows423

open Windows423 OMA.S_mo_423396

theorem OMA.solution : type_of% @OMA.S_mo_423396.main := by
  intro k m g hg
  have act : ∀ i ≤ k, ∀ j ≤ m, ∀ r,
      shape (twist g) i j r = readRows (changes (sizes (gt g))) i j r := by
    rw [changes_eq g hg]
    exact flow_rows (twist g)
  refine ⟨criterion g hg, monotone_sizes g hg, fun _ => minor_eq g hg,
    recover g hg, act, ?_⟩
  ext i j
  unfold gt pack
  simp only [Matrix.of_apply]
  apply act <;> omega
