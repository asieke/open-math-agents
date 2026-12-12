import OMAStatements.S_mo_468311

/-! ## Colorings of cycles and the compatibility of rows -/

namespace Slot468
open OMA.S_mo_468311 Finset Equiv Matrix
open scoped Classical ComplexConjugate
noncomputable section

variable {n k r : ℕ} {I : Type}

lemma mem_move (p : Perm (Fin n)) (x : Layer n k) (a : Fin n) :
    a ∈ (move p x).val ↔ p.symm a ∈ x.val := by
  simp only [move,mem_map,Equiv.toEmbedding_apply]
  constructor
  · rintro ⟨b,hb,rfl⟩
    simpa using hb
  · exact fun h => ⟨_,h,p.apply_symm_apply _⟩

lemma subset_move (p : Perm (Fin n)) {j} (x : Layer n k) (y : Layer n j) :
    (move p x).val ⊆ (move p y).val ↔ x.val ⊆ y.val := by
  constructor
  · intro h a ha
    have t := (mem_move p y (p a)).mp (h ((mem_move p x _).mpr (by simpa)))
    simpa using t
  · intro h a ha
    exact (mem_move p _ _).mpr (h ((mem_move p _ _).mp ha))

lemma move_equiv (p q : Perm (Fin n)) (x y : Layer n k) :
    move p x = move q y ↔ ∀ a, a ∈ x.val ↔ q.symm (p a) ∈ y.val := by
  constructor
  · intro h a
    have t := mem_move p x (p a)
    rw [h,mem_move,p.symm_apply_apply] at t
    exact t.symm
  · intro h
    apply Subtype.ext
    ext a
    rw [mem_move,mem_move,h,p.apply_symm_apply]

variable (p : I → Perm (Fin n)) (σ : Perm (Fin r)) (q : Fin r → I × I)

def Fits (f : Fin r → Layer n k) :=
  ∀ b, move (p (q b).1) (f b) = move (p (q b).2) (f (σ b))

abbrev Colored (k : ℕ) := {u : Orbits p σ q → Bool // ∀ b : Fin r,
    (univ.filter fun a : Fin n => u (Quot.mk _ (b,a)) = true).card = k}

def palette (u : Colored p σ q k) (b : Fin r) : Layer n k :=
  ⟨univ.filter fun a => u.val (Quot.mk _ (b,a)) = true,u.property b⟩

lemma palette_fits (u : Colored p σ q k) : Fits p σ q (palette p σ q u) := by
  intro b
  rw [move_equiv]
  intro a
  have e : (Quot.mk _ (b,a) : Orbits p σ q) = Quot.mk _ (turn p σ q (b,a)) :=
    Quot.sound rfl
  simp only [palette,mem_filter,mem_univ,true_and]
  rw [e]
  rfl

def paint (f : Fin r → Layer n k) (h : Fits p σ q f) : Orbits p σ q → Bool :=
  Quot.lift (fun x : Fin r × Fin n => decide (x.2 ∈ (f x.1).val)) (by
    rintro ⟨b,a⟩ y e
    change turn p σ q (b,a) = y at e
    subst y
    exact decide_eq_decide.mpr ((move_equiv _ _ _ _).mp (h b) a))

lemma painted (f : Fin r → Layer n k) (h : Fits p σ q f) (b : Fin r) :
    (univ.filter fun a : Fin n => paint p σ q f h (Quot.mk _ (b,a)) = true) = (f b).val := by
  ext a
  simp [paint]

def orbitEquiv (k : ℕ) :
    Colored p σ q k ≃ {f : Fin r → Layer n k // Fits p σ q f} where
  toFun u := ⟨palette p σ q u,palette_fits p σ q u⟩
  invFun f := ⟨paint p σ q f.val f.property,fun b => by rw [painted,(f.val b).property]⟩
  left_inv u := by
    apply Subtype.ext
    funext x
    refine Quot.inductionOn x ?_
    rintro ⟨b,a⟩
    simp [paint,palette]
  right_inv f := by
    apply Subtype.ext
    funext b
    exact Subtype.ext (painted p σ q f.val f.property b)

lemma counting (k : ℕ) :
    (colors p k σ q : ℂ) =
      ∑ f : Fin r → Layer n k, if Fits p σ q f then (1:ℂ) else 0 := by
  unfold colors
  rw [Nat.card_congr (orbitEquiv p σ q k),Nat.card_eq_fintype_card]
  simp [Fintype.card_subtype]

end
end Slot468

/-! ## A nonnegative Gram test that allows repeated indices -/

namespace Slot468
open OMA.S_mo_468311 Finset Matrix Module
open scoped Classical ComplexOrder
noncomputable section

variable {X Y : Type} [Fintype X] [Fintype Y] {r : ℕ}

def minorSum (A : Matrix Y X ℂ) (r : ℕ) :=
  ∑ f : Fin r → X, ((Aᴴ * A).submatrix f f).det

lemma full_unit [DecidableEq X] (A : Matrix X X ℂ) (k : A.rank = Fintype.card X) :
    A.det ≠ 0 := by
  apply isUnit_iff_ne_zero.mp
  rw [← isUnit_iff_isUnit_det,mulVec_surjective_iff_isUnit.symm]
  change Function.Surjective A.mulVecLin
  apply LinearMap.range_eq_top.mp
  apply Submodule.eq_top_of_finrank_eq
  rw [finrank_pi]
  exact k

lemma witness (A : Matrix Y X ℂ) : ∃ f : Fin A.rank → X,
    ((Aᴴ * A).submatrix f f).det ≠ 0 := by
  obtain ⟨ι,b,hb,span,lin⟩ := exists_linearIndependent' ℂ A.col
  let : Finite ι := Finite.of_injective b hb
  let := Fintype.ofFinite ι
  have c : Fintype.card ι = A.rank := by
    rw [rank_eq_finrank_span_cols,← span,finrank_span_eq_card lin]
  let e : Fin A.rank ≃ ι := (Fintype.equivFinOfCardEq c).symm
  let f := b ∘ e
  have t : LinearIndependent ℂ (A.submatrix id f).col := lin.comp e e.injective
  refine ⟨f,full_unit _ ?_⟩
  rw [Matrix.submatrix_mul _ _ f id f Function.bijective_id,
    ← conjTranspose_submatrix,rank_conjTranspose_mul_self,rank_eq_finrank_span_cols,
    finrank_span_eq_card t]

lemma nonnegative (A : Matrix Y X ℂ) (f : Fin r → X) :
    0 ≤ ((Aᴴ * A).submatrix f f).det :=
  ((posSemidef_conjTranspose_mul_self A).submatrix f).det_nonneg

lemma witness_sum (A : Matrix Y X ℂ) : minorSum A A.rank ≠ 0 := by
  obtain ⟨f,z⟩ := witness A
  intro e
  exact z ((sum_eq_zero_iff_of_nonneg (s := univ) (fun i _ => nonnegative (r := A.rank) A i)).mp e
    f (mem_univ _))

lemma upper (A : Matrix Y X ℂ) (n : minorSum A r ≠ 0) : r ≤ A.rank := by
  by_contra! h
  apply n
  refine sum_eq_zero fun f _ => ?_
  by_contra ne
  have a := rank_submatrix_le (Aᴴ * A) f f
  rw [rank_of_det_ne_zero ne,rank_conjTranspose_mul_self,Fintype.card_fin] at a
  omega

end
end Slot468

/-! ## Expanding the test by rows gives the signed cycle formula -/

namespace Slot468
open OMA.S_mo_468311 Finset Equiv Matrix
open scoped Classical ComplexConjugate
noncomputable section

variable {n k r : ℕ} {I : Type} [Fintype I] (p : I → Perm (Fin n)) (c : I → ℂ)

def dotTerm (x y : Layer n k) (q : I × I) : ℂ :=
  if move (p q.1) x = move (p q.2) y then conj (c q.1) * c q.2 else 0

lemma gram_entry (x y : Layer n k) :
    ((tensor p c k)ᴴ * tensor p c k) x y = ∑ q, dotTerm p c x y q := by
  rw [mul_apply,Fintype.sum_prod_type]
  simp only [conjTranspose_apply,tensor,of_apply,star_sum,sum_mul,apply_ite star,star_zero,
    ite_mul,zero_mul]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_ite_eq _ (move (p i) x),if_pos (mem_univ _),mul_sum]
  apply sum_congr rfl
  intro j _
  simp [dotTerm,mul_ite,eq_comm]

omit [Fintype I] in
lemma row_product (σ : Perm (Fin r)) (q : Fin r → I × I) (f : Fin r → Layer n k) :
    ∏ b, dotTerm p c (f b) (f (σ b)) (q b) =
      weight c q * (if Fits p σ q f then (1:ℂ) else 0) := by
  by_cases h : Fits p σ q f
  · simp [weight,dotTerm,h,h _]
  rw [if_neg h,mul_zero]
  unfold Fits at h
  push Not at h
  obtain ⟨b,hb⟩ := h
  exact prod_eq_zero (mem_univ b) (by simp [dotTerm,hb])

lemma row_sum (k : ℕ) (σ : Perm (Fin r)) :
    (∑ f : Fin r → Layer n k,
      ∏ b, ((tensor p c k)ᴴ * tensor p c k) (f b) (f (σ b))) =
    ∑ q, weight c q * (colors p k σ q : ℂ) := by
  simp only [gram_entry,Fintype.prod_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro q _
  rw [counting,mul_sum]
  exact sum_congr rfl fun f _ => row_product p c σ q f

lemma signed_eq (k r : ℕ) : signed p c k r = minorSum (tensor p c k) r := by
  unfold signed minorSum
  have e (f : Fin r → Layer n k) :
      (((tensor p c k)ᴴ * tensor p c k).submatrix f f).det =
        ∑ σ : Perm (Fin r), ((Perm.sign σ : ℤ) : ℂ) *
          ∏ b, ((tensor p c k)ᴴ * tensor p c k) (f b) (f (σ b)) := by
    rw [← det_transpose,det_apply']
    rfl
  simp only [e]
  rw [sum_comm (s := univ) (t := univ) (f := fun f : Fin r → Layer n k =>
    fun σ : Perm (Fin r) => ((Perm.sign σ : ℤ) : ℂ) *
      ∏ b, ((tensor p c k)ᴴ * tensor p c k) (f b) (f (σ b)))]
  exact sum_congr rfl fun σ _ => by rw [← mul_sum,row_sum]

lemma size_eq (k : ℕ) : size p c k = (tensor p c k).rank := by
  let A := tensor p c k
  apply le_antisymm
  · apply Finset.sup_le
    intro r _
    split_ifs with h
    · exact upper A ((signed_eq p c k r) ▸ h)
    · exact Nat.zero_le _
  · have m : A.rank ∈ range (Fintype.card (Layer n k)+1) :=
      mem_range.mpr (Nat.lt_succ_of_le A.rank_le_card_width)
    have z : signed p c k A.rank ≠ 0 := by rw [signed_eq]; exact witness_sum A
    have low := Finset.le_sup (f := fun r => if signed p c k r ≠ 0 then r else 0) m
    rw [if_pos z] at low
    exact low

end
end Slot468

/-! ## Equivariance and the complement symmetry of the weight spaces -/

namespace Slot468
open OMA.S_mo_468311 Finset Equiv Matrix
open scoped Classical
noncomputable section

variable {n k r : ℕ} {I : Type}

lemma undo (p : Perm (Fin n)) (a : Layer n k) : move p.symm (move p a) = a := by
  apply Subtype.ext
  ext i
  rw [mem_move,mem_move]
  simp

lemma undo' (p : Perm (Fin n)) (a : Layer n k) : move p (move p.symm a) = a := undo p.symm a

lemma move_eq (p : Perm (Fin n)) (a b : Layer n k) :
    move p a = b ↔ move p.symm b = a := by
  constructor
  · rintro rfl
    exact undo p a
  · rintro rfl
    exact undo' p b

lemma move_subset (p : Perm (Fin n)) {j} (a : Layer n k) (b : Layer n j) :
    (move p.symm a).val ⊆ b.val ↔ a.val ⊆ (move p b).val := by
  rw [← subset_move p (move p.symm a) b,undo']

def opposite (h : k ≤ n) : Layer n k ≃ Layer n (n-k) where
  toFun a := ⟨a.valᶜ,by simp [Finset.card_compl,a.property]⟩
  invFun b := ⟨b.valᶜ,by simp [Finset.card_compl,b.property,Nat.sub_sub_self h]⟩
  left_inv a := Subtype.ext (compl_compl a.val)
  right_inv b := Subtype.ext (compl_compl b.val)

lemma move_opp (q : Perm (Fin n)) (h : k ≤ n) (a : Layer n k) :
    move q (opposite h a) = opposite h (move q a) := by
  apply Subtype.ext
  ext i
  simp only [mem_move,opposite,Equiv.coe_fn_mk,mem_compl]

variable [Fintype I] (p : I → Perm (Fin n)) (c : I → ℂ)

lemma reflected {k} (h : k ≤ n) :
    (tensor p c (n-k)).rank = (tensor p c k).rank := by
  have e : reindex (opposite h).symm (opposite h).symm (tensor p c (n-k)) =
      tensor p c k := by
    ext a b
    simp [reindex_apply,tensor,move_opp]
  rw [← e,rank_reindex]

lemma equivariant (k : ℕ) :
    raise n k * tensor p c (k+1) = tensor p c k * raise n k := by
  ext a b
  simp only [mul_apply,raise,tensor,of_apply,sum_mul,mul_sum]
  rw [sum_comm,sum_comm (s := univ) (t := univ) (f := fun z : Layer n k =>
    fun i : I => (if move (p i) z = a then c i else 0) * (if z.val ⊆ b.val then 1 else 0))]
  apply sum_congr rfl
  intro i _
  have eq (z : Layer n k) := move_eq (p i) z a
  simp only [eq,mul_ite,mul_zero,ite_mul,zero_mul]
  simp
  rw [sum_eq_single (move (p i).symm a)]
  · simp [move_subset]
  · intro z _ hz
    simp [Ne.symm hz]
  · simp

end
end Slot468

/-! ## Incidence matrices between adjacent layers of the Boolean lattice -/

namespace Slot468
open OMA.S_mo_468311 Finset Matrix Equiv
open scoped Classical ComplexOrder
noncomputable section

variable {n k : ℕ}

lemma below (s : Finset (Fin n)) (j : ℕ) :
    (univ.filter fun z : Layer n j => z.val ⊆ s).card = s.card.choose j := by
  rw [← card_powersetCard]
  apply card_bij (fun z _ => z.val)
  · exact fun z hz => mem_powersetCard.mpr ⟨(mem_filter.mp hz).2,z.property⟩
  · exact fun _ _ _ _ h => Subtype.ext h
  · intro z hz
    obtain ⟨u,v⟩ := mem_powersetCard.mp hz
    exact ⟨⟨z,v⟩,mem_filter.mpr ⟨mem_univ _,u⟩,rfl⟩

lemma above (s : Finset (Fin n)) {j : ℕ} (hj : j ≤ n) :
    (univ.filter fun z : Layer n j => s ⊆ z.val).card = (n-s.card).choose (n-j) := by
  have t := below sᶜ (n-j)
  rw [card_compl,Fintype.card_fin] at t
  rw [← t]
  apply card_bij (fun z _ => opposite hj z)
  · intro z hz
    exact mem_filter.mpr ⟨mem_univ _,compl_le_compl (mem_filter.mp hz).2⟩
  · exact fun _ _ _ _ eq => (opposite hj).injective eq
  · intro z hz
    refine ⟨(opposite hj).symm z,mem_filter.mpr ⟨mem_univ _,?_⟩,(opposite hj).apply_symm_apply z⟩
    change s ⊆ z.valᶜ
    have h := compl_le_compl (mem_filter.mp hz).2
    rw [compl_compl] at h
    exact h

lemma outgoing (a b : Layer n k) (h : k+1 ≤ n) :
    (raise n k * (raise n k)ᴴ) a b =
      (((n-(a.val ∪ b.val).card).choose (n-(k+1))) : ℂ) := by
  rw [mul_apply,← above _ h,card_filter]
  push_cast
  apply sum_congr rfl
  intro z hz
  simp only [conjTranspose_apply,raise,of_apply,union_subset_iff]
  split_ifs <;> simp_all

lemma incoming (a b : Layer n (k+1)) :
    ((raise n k)ᴴ * raise n k) a b = (((a.val ∩ b.val).card.choose k) : ℂ) := by
  rw [mul_apply,← below _ k,card_filter]
  push_cast
  apply sum_congr rfl
  intro z hz
  simp only [conjTranspose_apply,raise,of_apply,subset_inter_iff]
  split_ifs <;> simp_all

lemma degree (a : Layer n k) (h : k+1 ≤ n) :
    (raise n k * (raise n k)ᴴ) a a = ((n-k : ℕ) : ℂ) := by
  rw [outgoing a a h,union_idempotent,a.property,← Nat.sub_sub,
    Nat.choose_symm (by omega),Nat.choose_one_right]

lemma other {a b : Layer n (k+1)} (ne : a ≠ b) (h : k+1+1 ≤ n) :
    (raise n (k+1) * (raise n (k+1))ᴴ) a b = ((raise n k)ᴴ * raise n k) a b := by
  rw [outgoing a b h,incoming]
  have d := card_union_add_card_inter a.val b.val
  rw [a.property,b.property] at d
  have small : (a.val ∩ b.val).card ≤ k := by
    by_contra! large
    have l : a.val ∩ b.val = a.val :=
      eq_of_subset_of_card_le inter_subset_left (by rw [a.property]; omega)
    have r : a.val ∩ b.val = b.val :=
      eq_of_subset_of_card_le inter_subset_right (by rw [b.property]; omega)
    exact ne (Subtype.ext (l.symm.trans r))
  rcases small.eq_or_lt with e|e
  · rw [e,show (a.val ∪ b.val).card = k+1+1 by omega,Nat.choose_self,Nat.choose_self]
  · have bound := card_le_univ (a.val ∪ b.val)
    rw [Fintype.card_fin] at bound
    rw [Nat.choose_eq_zero_of_lt e,Nat.choose_eq_zero_of_lt (by omega)]

lemma split_raise (h : 2*(k+1) < n) :
    raise n (k+1) * (raise n (k+1))ᴴ =
    ((n-2*(k+1) : ℕ) : ℂ) • (1 : Matrix (Layer n (k+1)) (Layer n (k+1)) ℂ) +
      (raise n k)ᴴ * raise n k := by
  ext a b
  by_cases ne : a = b
  · subst b
    rw [degree a (by omega),Matrix.add_apply,Matrix.smul_apply,one_apply_eq,smul_eq_mul,mul_one,
      incoming,inter_self,a.property,Nat.choose_succ_self_right,← Nat.cast_add]
    congr 1
    omega
  · rw [other ne (by omega),Matrix.add_apply,Matrix.smul_apply,one_apply_ne ne,smul_zero,zero_add]

lemma split_zero (h : 0 < n) :
    raise n 0 * (raise n 0)ᴴ =
      (n : ℂ) • (1 : Matrix (Layer n 0) (Layer n 0) ℂ) := by
  ext a b
  have u : a = b := Subtype.ext ((card_eq_zero.mp a.property).trans
    (card_eq_zero.mp b.property).symm)
  subst b
  simp [degree a h]

lemma onto (h : 2*k < n) : Function.Surjective (raise n k).mulVecLin := by
  have diag {j : ℕ} (d : ℕ) (hd : 0 < d) :
      PosDef ((d:ℂ) • (1 : Matrix (Layer n j) (Layer n j) ℂ)) :=
    PosDef.one.smul (by exact_mod_cast hd)
  have pos : PosDef (raise n k * (raise n k)ᴴ) := by
    cases k with
    | zero =>
      rw [split_zero (by omega)]
      exact diag _ (by omega)
    | succ k =>
      rw [split_raise h]
      exact (diag _ (by omega)).add_posSemidef (posSemidef_conjTranspose_mul_self _)
  intro v
  obtain ⟨y,hy⟩ := (Matrix.mulVec_surjective_iff_isUnit.mpr pos.isUnit) v
  exact ⟨(raise n k)ᴴ *ᵥ y,by simpa [mulVec_mulVec] using hy⟩

end
end Slot468

/-! ## Highest vectors and the full torus character -/

namespace Slot468
open OMA.S_mo_468311 Finset Equiv Matrix Module
open scoped Classical
noncomputable section

variable {n k : ℕ} {I : Type} [Fintype I] (p : I → Perm (Fin n)) (c : I → ℂ)

lemma size_space (k : ℕ) : size p c k = finrank ℂ (space p c k) := size_eq p c k

lemma onto_space (h : 2*k < n) :
    Submodule.map (raise n k).mulVecLin (space p c (k+1)) = space p c k := by
  unfold space
  rw [← LinearMap.range_comp,← mulVecLin_mul,equivariant,mulVecLin_mul,LinearMap.range_comp,
    LinearMap.range_eq_top.mpr (onto h),Submodule.map_top]

lemma dimensions (h : 2*k < n) :
    size p c (k+1) = size p c k + highest p c (k+1) := by
  have d := ((raise n k).mulVecLin.domRestrict (space p c (k+1))).finrank_range_add_finrank_ker
  rw [LinearMap.range_domRestrict,onto_space p c h,LinearMap.ker_domRestrict,
    ← Submodule.finrank_map_subtype_eq,Submodule.map_comap_subtype] at d
  rw [size_space,size_space,highest]
  exact d.symm

lemma number (h : 2*k ≤ n) : highest p c k = copies p c k := by
  cases k with
  | zero => rw [copies,highest,size_space]
  | succ k => rw [copies,dimensions p c (k := k) (by omega)]; omega

lemma telescope (h : 2*k ≤ n) :
    (∑ j ∈ range (k+1), copies p c j) = size p c k := by
  induction k with
  | zero => simp [copies]
  | succ k ih =>
    rw [sum_range_succ,ih (by omega),dimensions p c (k := k) (by omega),number p c h]

lemma character (h : k ≤ n) :
    finrank ℂ (space p c k) = ∑ j ∈ range (min k (n-k)+1), copies p c j := by
  rw [telescope p c (by omega),← size_space]
  rcases le_total k (n-k) with d|d
  · rw [min_eq_left d]
  · rw [min_eq_right d,size_eq,size_eq,reflected p c h]

end
end Slot468

open OMA.S_mo_468311 Slot468

theorem OMA.solution : type_of% @OMA.S_mo_468311.main := by
  intro n I _ p c
  exact ⟨equivariant p c,fun _ h => number p c h,fun _ h => character p c h⟩
