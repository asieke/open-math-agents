import OMAStatements.S_mo_194888

/-!
On an edge with an allowed link the parent must lie in the upper tree.
On an edge with a forbidden link the child must lie in a lower tree.
These are single-bit constraints, so the remaining cut coordinates really
are independent. A highest-numbered vertex with no forbidden incoming edge
is free. Splitting at any free bit makes the cube the cone of the identity.
-/

namespace Links194
open OMA.S_mo_194888 Finset

lemma pairing (I : Type) [Fintype I] (A : I → I → Prop) (y : I → I → ℚ) :
    (∀ x : I → I → ℚ, (∀ i j, A i j → x i j = 0) →
      ∑ i, ∑ j, x i j * y i j = 0) ↔ ∀ i j, ¬ A i j → y i j = 0 := by
  classical
  constructor
  · intro h i j hij
    have r := h (fun k l => if k = i ∧ l = j then 1 else 0) (by
      intro k l hkl
      refine if_neg ?_
      rintro ⟨rfl,rfl⟩
      exact hij hkl)
    simpa [ite_and,ite_mul] using r
  · intro h x hx
    refine sum_eq_zero fun i _ => sum_eq_zero fun j _ => ?_
    by_cases hij : A i j
    · rw [hx i j hij,zero_mul]
    · rw [h i j hij,mul_zero]

variable {n : ℕ} {E A : Fin n → Fin n → Prop} {b : Bits n}

lemma pins : Cut E A b ↔
    ∀ i j, E i j → (A i j → b i = false) ∧ (¬ A i j → b j = true) := by
  constructor
  · intro h i j he
    obtain ⟨ht,hf⟩ := h i j he
    cases h₁ : b i <;> cases h₂ : b j <;> simp_all
  · intro h i j he
    obtain ⟨ht,hf⟩ := h i j he
    by_cases hl : A i j
    · simp [ht hl,hl]
    · simp [hf hl,hl]

lemma free_exists (hn : 0 < n) (he : ∀ i j, E i j → i < j)
    (hu : ∀ i j k, E i k → E j k → i = j) (A : Fin n → Fin n → Prop) :
    ∃ i, Free E A i := by
  classical
  let s := univ.filter fun i => ∀ j, E j i → A j i
  have hs : s.Nonempty := by
    refine ⟨⟨0,hn⟩,mem_filter.mpr ⟨mem_univ _,?_⟩⟩
    intro j h
    have := he _ _ h
    exact False.elim (Nat.not_lt_zero _ this)
  obtain ⟨v,hv,hm⟩ := exists_max_image s id hs
  refine ⟨v,(mem_filter.mp hv).2,?_⟩
  intro j hj h
  have hmem : j ∈ s := by
    refine mem_filter.mpr ⟨mem_univ _,fun i hi => ?_⟩
    rw [hu i v j hi hj]
    exact h
  exact (he _ _ hj).not_ge (hm _ hmem)

lemma cuts_cube (hex : ∃ b, Cut E A b) :
    Function.Bijective (fun c : {b // Cut E A b} => fun i : {i // Free E A i} => c.val i.val) := by
  classical
  constructor
  · intro x y h
    apply Subtype.ext
    funext i
    by_cases hfree : Free E A i
    · exact congrFun h ⟨i,hfree⟩
    unfold Free at hfree
    push Not at hfree
    by_cases hf : ∀ j, E j i → A j i
    · obtain ⟨j,hij,ha⟩ := hfree hf
      exact ((pins.mp x.property i j hij).1 ha).trans
        ((pins.mp y.property i j hij).1 ha).symm
    · push Not at hf
      obtain ⟨j,hji,ha⟩ := hf
      exact ((pins.mp x.property j i hji).2 ha).trans
        ((pins.mp y.property j i hji).2 ha).symm
  · intro f
    obtain ⟨b,hb⟩ := hex
    let c : Bits n := fun i => if h : Free E A i then f ⟨i,h⟩ else b i
    have hc : Cut E A c := by
      apply pins.mpr
      intro i j he
      constructor
      · intro ha
        have hn : ¬ Free E A i := fun h => h.2 j he ha
        simpa [c,hn] using (pins.mp hb i j he).1 ha
      · intro ha
        have hn : ¬ Free E A j := fun h => ha (h.1 i he)
        simpa [c,hn] using (pins.mp hb i j he).2 ha
    refine ⟨⟨c,hc⟩,?_⟩
    funext i
    simp [c,i.property]

lemma D_sub (n : ℕ) (f g : Bits n → ℚ) (b : Bits n) :
    D n (fun t => f t - g t) b = D n f b - D n g b := by
  induction n with
  | zero => simp [D]
  | succ n ih =>
    rw [D,D,D]
    split
    · rw [ih (fun t => f (Fin.cons true t)) (fun t => g (Fin.cons true t))]
      ring
    · exact ih (fun t => f (Fin.cons false t)) (fun t => g (Fin.cons false t)) _

lemma D_zero (n : ℕ) (b : Bits n) : D n (fun _ => (0 : ℚ)) b = 0 := by
  simpa using D_sub n (fun _ => 0) (fun _ => 0) b

lemma D_sq (n : ℕ) (f : Bits n → ℚ) : D n (D n f) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    funext b
    by_cases h : b 0 = true
    · simp only [D,h,if_true,Fin.cons_zero,Fin.tail_cons,Bool.false_eq_true,if_false,
        Pi.zero_apply]
      rw [D_sub n (fun t => f (Fin.cons false t)) (D n (fun t => f (Fin.cons true t))),
        ih,Pi.zero_apply,sub_zero,sub_self]
    · simp only [D,h,if_false,Fin.cons_zero,Fin.tail_cons,Bool.false_eq_true,Pi.zero_apply]
      exact congrFun (ih _) _

lemma contraction (n : ℕ) (f : Bits (n+1) → ℚ) :
    D (n+1) (H n f) + H n (D (n+1) f) = f := by
  funext b
  by_cases h : b 0 = true
  · simp only [Pi.add_apply,D,H,h,if_true,Fin.cons_zero,Fin.tail_cons,Bool.false_eq_true,if_false]
    rw [D_zero,sub_zero,add_zero,← h,Fin.cons_self_tail]
  · simp only [Pi.add_apply,D,H,h,if_false,Fin.cons_zero,Fin.tail_cons,if_true,
      Bool.false_eq_true]
    rw [add_sub_cancel,← Bool.eq_false_iff.mpr h,Fin.cons_self_tail]

end Links194

namespace Links194
open OMA.S_mo_194888 Finset PowerSeries
variable {I R : Type} [Fintype I] [Field R]
variable {b : Bool} {A : I → I → R} {w : I → R}
variable {Y Z : I → PowerSeries R} {P Q : PowerSeries R}

def Good (b : Bool) (Y : I → PowerSeries R) : Prop :=
  b = true → ∀ i, constantCoeff (Y i) = 0

noncomputable def grow (b : Bool) (A : I → I → R) (w : I → R)
    (P : PowerSeries R) (Y : I → PowerSeries R) (i : I) : PowerSeries R :=
  P + ∑ j, C (A i j) * node b (w j) (Y j)

lemma good_of (h : Branches b A w Y) : Good b Y := by
  rintro rfl i
  simpa [base] using h.1 i

lemma root_zero (h : Branches true A w Y) : constantCoeff (root true w Y) = 0 := by
  simp [root,base,node,good_of h rfl]

lemma node_coeff (c : R) (n : ℕ)
    (hp : b = true → constantCoeff P = 0) (hq : b = true → constantCoeff Q = 0)
    (he : ∀ k < n, coeff k P = coeff k Q) :
    coeff n (node b c P) = coeff n (node b c Q) := by
  cases b with
  | false =>
    cases n with
    | zero => simp [node,coeff_zero_eq_constantCoeff]
    | succ n =>
      simp only [node,Bool.false_eq_true,if_false,coeff_C_mul,coeff_succ_X_mul,he n n.lt_succ_self]
  | true =>
    simp only [node,if_true,coeff_C_mul]
    simp only [sq,coeff_mul]
    congr 1
    refine sum_congr rfl fun ij hij => ?_
    have := Finset.HasAntidiagonal.mem_antidiagonal.mp hij
    by_cases hl : ij.1 = 0
    · simp [hl,coeff_zero_eq_constantCoeff,hp rfl,hq rfl]
    by_cases hr : ij.2 = 0
    · simp [hr,coeff_zero_eq_constantCoeff,hp rfl,hq rfl]
    rw [he ij.1 (by omega),he ij.2 (by omega)]

lemma grow_coeff (A : I → I → R) (w : I → R) (P : PowerSeries R) (n : ℕ)
    (hy : Good b Y) (hz : Good b Z)
    (he : ∀ k < n, ∀ j, coeff k (Y j) = coeff k (Z j)) (i : I) :
    coeff n (grow b A w P Y i) = coeff n (grow b A w P Z i) := by
  simp only [grow,map_add,map_sum,coeff_C_mul]
  congr 1
  refine sum_congr rfl fun j _ => ?_
  rw [node_coeff (b:=b) (P:=Y j) (Q:=Z j) (w j) n
    (fun h => hy h j) (fun h => hz h j) (fun k hk => he k hk j)]

lemma unique (hy : Good b Y) (hz : Good b Z)
    (ey : ∀ i, Y i = grow b A w P Y i) (ez : ∀ i, Z i = grow b A w P Z i) :
    Y = Z := by
  have h (n : ℕ) (i : I) : coeff n (Y i) = coeff n (Z i) := by
    induction n using Nat.strong_induction_on generalizing i with
    | h n ih =>
      rw [ey i,ez i]
      exact grow_coeff A w P n hy hz ih i
  funext i
  ext n
  exact h n i

lemma existsUnique (b : Bool) (A : I → I → R) (w : I → R) :
    ∃! Y, Branches b A w Y := by
  let φ := grow b A w (base b)
  let U (n : ℕ) := φ^[n] (fun _ => base b)
  have hn (n : ℕ) (i : I) : U (n+1) i = grow b A w (base b) (U n) i := by
    unfold U
    rw [Function.iterate_succ_apply']
  have hc (n : ℕ) (i : I) :
      constantCoeff (U n i) = constantCoeff (base b : PowerSeries R) := by
    induction n generalizing i with
    | zero => rfl
    | succ n ih =>
      rw [hn]
      cases b <;> simp [grow,node,ih,base]
  have hu (n : ℕ) : Good b (U n) := by
    rintro rfl i
    simpa [base] using hc n i
  have stable (k : ℕ) (m : ℕ) (h : k ≤ m) (i : I) :
      coeff k (U k i) = coeff k (U m i) := by
    induction k using Nat.strong_induction_on generalizing m i with
    | h k ih =>
      cases k with
      | zero => simp [coeff_zero_eq_constantCoeff,hc]
      | succ k =>
        obtain ⟨l,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show m ≠ 0 by omega)
        rw [hn,hn]
        exact grow_coeff A w _ _ (hu k) (hu l)
          (fun j hj r => (ih j hj k (by omega) r).symm.trans (ih j hj l (by omega) r)) i
  let Y (i : I) : PowerSeries R := PowerSeries.mk fun n => coeff n (U n i)
  have cy (i : I) : constantCoeff (Y i) = constantCoeff (base b : PowerSeries R) := by
    rw [← coeff_zero_eq_constantCoeff]
    rw [show coeff 0 (Y i) = coeff 0 (U 0 i) from coeff_mk _ _,
      coeff_zero_eq_constantCoeff]
    exact hc 0 i
  have gy : Good b Y := by
    rintro rfl i
    simpa [base] using cy i
  have sy (i : I) : Y i = grow b A w (base b) Y i := by
    ext n
    rw [show coeff n (Y i) = coeff n (U n i) from coeff_mk _ _,stable n (n+1) (by omega),hn]
    exact grow_coeff A w _ n (hu n) gy (fun j hj r => by
      rw [show coeff j (Y r) = coeff j (U j r) from coeff_mk _ _]
      exact (stable j n hj.le r).symm) i
  refine ⟨Y,⟨cy,sy⟩,fun Z hz => ?_⟩
  exact unique (good_of hz) gy hz.2 sy

end Links194

namespace Links194
open OMA.S_mo_194888 Finset PowerSeries
variable {I R : Type} [Fintype I] [Field R]
variable {b : Bool} {A : I → I → R} {w : I → R}
variable {Y Z : I → PowerSeries R}

lemma node_neg (b : Bool) (c : R) (p : PowerSeries R) :
    node b (-c) p = -node b c p := by
  cases b <;> simp [node]

lemma root_neg (b : Bool) (w : I → R) (Z : I → PowerSeries R) :
    root b (-w) Z = base b - ∑ i, node b (w i) (Z i) := by
  simp [root,node_neg,sub_eq_add_neg]

/-- Complementing links changes the leaf term to the entire dual tree series. -/
lemma regrow (hz : Branches b (dual A) (-w) Z) (i : I) :
    Z i = grow b A w (root b (-w) Z) Z i := by
  rw [hz.2 i,grow,root_neg]
  simp only [dual,Pi.neg_apply,node_neg,map_sub,map_one,mul_neg,sub_mul,one_mul,
    neg_sub,sum_sub_distrib]
  abel

lemma words (hy : Branches false A w Y) (hz : Branches false (dual A) (-w) Z) :
    root false w Y * root false (-w) Z = 1 := by
  let g := root false (-w) Z
  let W (i : I) := Y i * g
  have he (i : I) : W i = grow false A w g W i := by
    unfold W
    rw [hy.2 i,grow,add_mul,sum_mul]
    simp only [node,base,Bool.false_eq_true,if_false,one_mul,mul_assoc]
  have hu : W = Z :=
    unique (by intro h; cases h) (good_of hz) he (regrow hz)
  have eq : root false w Y * g = g + ∑ i, node false (w i) (W i) := by
    rw [root,add_mul,sum_mul]
    simp only [W,node,base,Bool.false_eq_true,if_false,one_mul,mul_assoc]
  rw [hu] at eq
  exact eq.trans (by unfold g; rw [root_neg,sub_add_cancel]; rfl)

noncomputable def put {G : PowerSeries R} (h : constantCoeff G = 0) :
    PowerSeries R →ₐ[R] PowerSeries R :=
  PowerSeries.substAlgHom (HasSubst.of_constantCoeff_zero h)

lemma put_apply {G : PowerSeries R} (h : constantCoeff G = 0) (f : PowerSeries R) :
    put h f = f.subst G := by
  unfold put
  rw [coe_substAlgHom]

lemma put_C {G : PowerSeries R} (h : constantCoeff G = 0) (c : R) :
    put h (C c) = C c := by
  rw [put_apply,subst_C]
  rfl

lemma put_X {G : PowerSeries R} (h : constantCoeff G = 0) :
    put h X = G := by
  rw [put_apply,subst_X (R:=R) (HasSubst.of_constantCoeff_zero h)]

lemma trees (hy : Branches true A w Y) (hz : Branches true (dual A) (-w) Z) :
    (root true w Y).subst (root true (-w) Z) = X := by
  let g := root true (-w) Z
  have hg : constantCoeff g = 0 := root_zero hz
  let W (i : I) := put hg (Y i)
  have he (i : I) : W i = grow true A w g W i := by
    unfold W
    rw [hy.2 i,grow]
    simp only [node,base,if_true,map_add,map_sum,map_mul,map_pow,put_X,put_C]
  have hw : Good true W := by
    intro _ i
    unfold W
    rw [put_apply]
    exact constantCoeff_subst_eq_zero hg (Y i) (good_of hy rfl i)
  have hu : W = Z := unique hw (good_of hz) he (regrow hz)
  have eq : put hg (root true w Y) = g + ∑ i, node true (w i) (W i) := by
    simp only [W,root,node,base,if_true,map_add,map_sum,map_mul,map_pow,put_X,put_C]
  rw [hu,put_apply] at eq
  exact eq.trans (show _ = (X : PowerSeries R) by unfold g; rw [root_neg,sub_add_cancel]; rfl)

omit [Fintype I] in
lemma dual_dual (A : I → I → R) : dual (dual A) = A := by
  funext i j
  simp [dual]

end Links194

namespace Links194
open OMA.S_mo_194888 Finset PowerSeries
variable {I R : Type} [Fintype I] [Field R]
variable {A : I → I → R} {w : I → R} {Y : I → PowerSeries R}

lemma diff_C (w : R) (P : PowerSeries R) :
    derivative R (C w * P) = C w * derivative R P := by
  rw [Derivation.leibniz,derivative_C,smul_eq_mul,smul_zero,add_zero]

lemma diff_edge (hs : ∀ i j, A i j = A j i) (a : I → PowerSeries R) :
    derivative R (∑ i, ∑ j, C (A i j) * a i * a j) =
      2 * ∑ i, a i * (∑ j, C (A i j) * derivative R (a j)) := by
  let B (i j : I) := a i * (C (A i j) * derivative R (a j))
  have he (i j : I) : derivative R (C (A i j) * a i * a j) = B i j + B j i := by
    rw [Derivation.leibniz,diff_C]
    unfold B
    rw [hs j i,smul_eq_mul,smul_eq_mul]
    ring
  rw [two_mul]
  simp only [map_sum,he,sum_add_distrib,mul_sum]
  rw [sum_comm (f:=fun i j => B j i)]

lemma diff_vertex (c : R) (P : PowerSeries R) :
    derivative R (C c * P ^ 3) = 3 * (node true c P * derivative R P) := by
  rw [diff_C,Derivation.leibniz_pow]
  simp only [node,if_true,nsmul_eq_mul,smul_eq_mul]
  norm_num
  ring

lemma cyclic_zero (hy : Branches true A w Y) : constantCoeff (cyclic A w Y) = 0 := by
  simp [cyclic,node,good_of hy rfl]

variable [CharZero R]

lemma pointed (hs : ∀ i j, A i j = A j i) (hy : Branches true A w Y) :
    derivative R (cyclic A w Y) = root true w Y := by
  have h2 : C (1/2 : R) * (2 : PowerSeries R) = 1 := by
    calc
      _ = C ((1/2 : R)*2) := by rw [map_mul,map_ofNat]
      _ = 1 := by norm_num
  have h3 : C (1/3 : R) * (3 : PowerSeries R) = 1 := by
    calc
      _ = C ((1/3 : R)*3) := by rw [map_mul,map_ofNat]
      _ = 1 := by norm_num
  have hb (i : I) :
      ∑ j, C (A i j) * derivative R (node true (w j) (Y j)) = derivative R (Y i) - 1 := by
    exact eq_sub_of_add_eq' (by
      conv_rhs => rw [hy.2 i]
      simp only [base,if_true,map_add,derivative_X,map_sum,diff_C])
  have hx : derivative R ((X : PowerSeries R)^2) = 2 * X := by
    rw [sq,Derivation.leibniz,derivative_X,smul_eq_mul,two_mul,mul_one]
  rw [cyclic,map_sub,map_add,diff_C,hx,← mul_assoc,h2,one_mul,diff_C,diff_C,
    diff_edge hs (fun i => node true (w i) (Y i)),← mul_assoc,h2,one_mul,
    map_sum]
  simp only [diff_vertex,hb]
  rw [← mul_sum,← mul_assoc,h3,one_mul,root]
  simp only [mul_sub,mul_one,sum_sub_distrib,base,if_true]
  abel

lemma determined {P Q : PowerSeries R}
    (h0 : constantCoeff P = constantCoeff Q) (hd : derivative R P = derivative R Q) : P = Q := by
  ext n
  cases n with
  | zero => simpa only [coeff_zero_eq_constantCoeff] using h0
  | succ n =>
    have he := congrArg (coeff n) hd
    rw [coeff_derivative,coeff_derivative] at he
    exact mul_right_cancel₀ (by exact_mod_cast (show n+1 ≠ 0 by omega)) he

lemma legendre {F G P Q : PowerSeries R}
    (hf : constantCoeff F = 0) (hp : constantCoeff P = 0) (hq : constantCoeff Q = 0)
    (hpf : derivative R P = F) (hqg : derivative R Q = G) (hi : G.subst F = X) :
    P + Q.subst F = X * F := by
  apply determined
  · have he : constantCoeff (Q.subst F : PowerSeries R) = 0 :=
      constantCoeff_subst_eq_zero hf Q hq
    rw [map_add,hp,he,map_mul,constantCoeff_X,zero_mul,zero_add]
  · rw [map_add,hpf,derivative_subst (HasSubst.of_constantCoeff_zero hf),
      hqg,hi,Derivation.leibniz,derivative_X,smul_eq_mul,smul_eq_mul,mul_one,add_comm]

end Links194


open OMA.S_mo_194888 Links194 PowerSeries

theorem OMA.solution : type_of% @OMA.S_mo_194888.main := by
  refine ⟨pairing,fun _ hn _ A he hu hc => ⟨free_exists hn he hu A,cuts_cube hc⟩,
    fun n f => ⟨D_sq (n+1) f,contraction n f⟩,?_⟩
  intro I R _ _ _ A w
  refine ⟨fun b => Links194.existsUnique b A w,fun _ _ => words,?_⟩
  intro Y Z hy hz F G P Q
  have hf : F.subst G = X := trees hy hz
  have hg : G.subst F = X := by
    have h : Branches true (dual (dual A)) (- -w) Y := by
      rw [dual_dual,neg_neg]
      exact hy
    simpa only [neg_neg] using trees hz h
  refine ⟨hf,hg,fun hs => ?_⟩
  have hp : derivative R P = F := pointed hs hy
  have hq : derivative R Q = G :=
    pointed (fun i j => by simp only [dual,hs i j]) hz
  exact ⟨hp,hq,legendre (root_zero hy) (cyclic_zero hy) (cyclic_zero hz) hp hq hg,
    legendre (root_zero hz) (cyclic_zero hz) (cyclic_zero hy) hq hp hf⟩
