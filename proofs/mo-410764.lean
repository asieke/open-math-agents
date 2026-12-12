import OMAStatements.S_mo_410764

namespace Colors410
open Matrix Equiv Finset OMA.S_mo_410764
open scoped Kronecker Classical
noncomputable section

variable {K X B : Type} [Field K] (A : Palette K) [Fintype X]

lemma permLeft [DecidableEq X] (s : Perm X) (N : Matrix (X → A.C) (X → A.C) K) (f g) :
    (places A s * N) f g = N (f ∘ s) g := by
  have rule (h : X → A.C) : f = h ∘ s.symm ↔ f ∘ s = h := by
    constructor
    · rintro rfl
      ext
      simp
    · rintro rfl
      ext
      simp
  rw [mul_apply]
  simp only [places, of_apply, rule, ite_mul, one_mul, zero_mul, sum_ite_eq, mem_univ, if_true]

lemma permRight (s : Perm X) (N : Matrix (X → A.C) (X → A.C) K) (f g) :
    (N * places A s) f g = N f (g ∘ s.symm) := by
  rw [mul_apply]
  simp only [places, of_apply, mul_ite, mul_one, mul_zero, sum_ite_eq', mem_univ, if_true]

lemma permOne : places A (1 : Perm X) = 1 := by
  ext f g
  rw [places, of_apply, one_apply]
  have e : g ∘ (1 : Perm X).symm = g := rfl
  by_cases h : f = g <;> simp [e,h]

lemma permMul (s t : Perm X) : places A (s*t) = places A s * places A t := by
  ext f g
  rw [permLeft, places, places, of_apply, of_apply]
  have rule : f = g ∘ (s*t).symm ↔ f ∘ s = g ∘ t.symm := by
    constructor
    · rintro rfl
      ext
      simp [Perm.mul_def]
    · intro e
      ext i
      simpa [Perm.mul_def] using congrFun e (s.symm i)
  by_cases h : f ∘ s = g ∘ t.symm
  · rw [if_pos (rule.mpr h), if_pos h]
  · rw [if_neg (mt rule.mp h), if_neg h]

lemma center_comm (s : Perm X) :
    places A s * wheel A X = wheel A X * places A s := by
  ext f g
  rw [permLeft, permRight, wheel, of_apply, of_apply]
  have rule : f ∘ s = A.rot ∘ g ↔ f = A.rot ∘ (g ∘ s.symm) := by
    constructor
    · intro h
      ext i
      simpa using congrFun h (s.symm i)
    · rintro rfl
      ext
      simp
  have re := s.symm.prod_comp (fun x => A.toll (g x))
  exact if_congr rule re.symm rfl

def reverseWheel (X : Type) [Fintype X] : Matrix (X → A.C) (X → A.C) K :=
  of fun f g => if g = A.rot ∘ f then (∏ x, A.toll (f x))⁻¹ else 0

lemma leftInverse : reverseWheel A X * wheel A X = 1 := by
  ext f g
  have inj : A.rot ∘ g = A.rot ∘ f ↔ f = g :=
    ⟨fun h => funext fun i => A.rot.injective (congrFun h.symm i), by rintro rfl; rfl⟩
  rw [mul_apply, one_apply]
  simp only [wheel, of_apply, mul_ite, mul_zero, sum_ite_eq', mem_univ, if_true]
  by_cases e : f = g
  · subst f
    have nz := prod_ne_zero_iff.mpr
      (fun i (_ : i ∈ (univ : Finset X)) => A.nz (g i))
    simp [reverseWheel, nz]
  · simp [reverseWheel, inj, e]

lemma laws : MapLaws A := by
  intro X B _ _ _
  refine ⟨one_kronecker_one, ?_⟩
  intro B' B'' _ M N
  unfold convertMap
  rw [← mul_kronecker_mul, Matrix.one_mul]

lemma lifted {G T : Type} [Monoid G] [Monoid T] (f : G →* T) (u : Tˣ)
    (h : ∀ s, Commute (f s) ↑u) :
    ∃ F : G × Multiplicative ℤ →* T,
      (∀ s, F (s,1) = f s) ∧ F (1,Multiplicative.ofAdd 1) = ↑u ∧
      ∀ s, F (s,Multiplicative.ofAdd 1) = f s * u := by
  let z := (Units.coeHom T).comp (zpowersHom Tˣ u)
  have e : z (Multiplicative.ofAdd 1) = ↑u := by
    change ↑(u^(1:ℤ)) = (u:T)
    rw [zpow_one]
  let F : G × Multiplicative ℤ →* T := {
    toFun := fun b => f b.1 * z b.2
    map_one' := by simp
    map_mul' := by
      rintro ⟨s,a⟩ ⟨t,b⟩
      have q : f t * z a = z a * f t := (h t).units_zpow_right a.toAdd
      simp only [Prod.mk_mul_mk, map_mul]
      rw [mul_assoc, ← mul_assoc (f t), q, mul_assoc, mul_assoc] }
  refine ⟨F, ?_, ?_, ?_⟩ <;> simp [F, e]

lemma functorial : Functorial A := by
  intro X B _ _ _ V
  constructor
  · let f : Perm X →* Matrix (B × (X → A.C)) (B × (X → A.C)) K := {
      toFun := fun s => moved A s (V s)
      map_one' := by rw [moved, map_one, permOne, one_kronecker_one]
      map_mul' := by
        intro s t
        rw [moved, map_mul, permMul, mul_kronecker_mul]
        rfl }
    let w := (1 : Matrix B B K) ⊗ₖ reverseWheel A X
    have inv : w * central A X B = 1 := by
      unfold w central
      rw [← mul_kronecker_mul, leftInverse, Matrix.one_mul, one_kronecker_one]
    let u : (Matrix (B × (X → A.C)) (B × (X → A.C)) K)ˣ :=
      ⟨central A X B, w, mul_eq_one_comm.mp inv, inv⟩
    apply lifted f u
    intro s
    change moved A s (V s) * central A X B = central A X B * moved A s (V s)
    unfold moved central
    rw [← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul, center_comm]
  · intro B' _ _ W M h
    constructor
    · intro s
      unfold moved convertMap
      rw [← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul, h]
    · unfold central convertMap
      rw [← mul_kronecker_mul, ← mul_kronecker_mul]
      simp only [Matrix.mul_one, Matrix.one_mul]

end
end Colors410


namespace Colors410
open Matrix Equiv Finset OMA.S_mo_410764
open scoped Kronecker Classical
noncomputable section

variable {K X Y : Type} [Field K] (A : Palette K)

lemma split_cond {p q t : Prop} [Decidable p] [Decidable q] [Decidable t]
    (h : p ↔ q ∧ t) (a b : K) :
    (if p then a*b else 0) = (if q then a else 0) * (if t then b else 0) := by
  by_cases hq : q <;> by_cases ht : t <;> simp [h, hq, ht]

lemma split_eq {C : Type} (f g : X ⊕ Y → C) :
    f = g ↔ (f ∘ Sum.inl = g ∘ Sum.inl ∧ f ∘ Sum.inr = g ∘ Sum.inr) := by
  refine ⟨by rintro rfl; exact ⟨rfl,rfl⟩, ?_⟩
  rintro ⟨h,p⟩
  funext z
  cases z with
  | inl x => exact congrFun h x
  | inr y => exact congrFun p y

lemma blocks : Blocks A := by
  intro X Y _ _ s t f g
  constructor
  · simp only [places, of_apply]
    have h : f = g ∘ (s.sumCongr t).symm ↔
        f ∘ Sum.inl = (g ∘ Sum.inl) ∘ s.symm ∧
        f ∘ Sum.inr = (g ∘ Sum.inr) ∘ t.symm := split_eq f _
    simp only [h]
    by_cases a : f ∘ Sum.inl = (g ∘ Sum.inl) ∘ s.symm <;>
      by_cases b : f ∘ Sum.inr = (g ∘ Sum.inr) ∘ t.symm <;> simp [a, b]
  · simp only [wheel, of_apply]
    rw [Fintype.prod_sum_type]
    apply split_cond
    exact split_eq f _

def ghost (n : ℕ) : K :=
  ∑ x : A.C, if A.rot^[n] x = x then ∏ i ∈ range n, A.toll (A.rot^[i] x) else 0

def loop (j : ℕ) : K :=
  ∑ f : Fin (j+1) → A.C, ∏ i,
    if f (i+1) = A.rot (f i) then A.toll (f i) else 0

open scoped Fin.CommRing in
lemma loop_sum (j : ℕ) : loop A j = ghost A (j+1) := by
  have walk (f : Fin (j+1) → A.C) (h : ∀ i, f (i+1) = A.rot (f i)) (i : ℕ) :
      f (Nat.cast i : Fin (j+1)) = A.rot^[i] (f 0) := by
    induction i with
    | zero => simp
    | succ i ih => rw [Nat.cast_succ, h, ih, Function.iterate_succ_apply']
  have get (i : Fin (j+1)) : (Nat.cast i.val : Fin (j+1)) = i := by
    apply Fin.ext
    rw [Fin.val_natCast, Nat.mod_eq_of_lt i.isLt]
  unfold loop ghost
  rw [← sum_filter]
  let S := univ.filter fun f : Fin (j+1) → A.C => ∀ i, f (i+1) = A.rot (f i)
  trans ∑ f ∈ S, ∏ i, A.toll (f i)
  · unfold S
    rw [sum_filter]
    apply sum_congr rfl
    intro f _
    rw [Fintype.prod_ite_zero]
    by_cases h : ∀ i, f (i+1) = A.rot (f i) <;> simp [h]
  apply sum_bij fun f _ => f 0
  · intro f hf
    have t := walk f (mem_filter.mp hf).2 (j+1)
    exact mem_filter.mpr ⟨mem_univ _, by rw [← t, Fin.natCast_self]⟩
  · intro f hf g hg e
    funext i
    rw [← get i, walk f (mem_filter.mp hf).2, walk g (mem_filter.mp hg).2, e]
  · intro x hx
    have h := (mem_filter.mp hx).2
    let f := fun i : Fin (j+1) => A.rot^[i.val] x
    refine ⟨f, mem_filter.mpr ⟨mem_univ _, ?_⟩, rfl⟩
    intro i
    unfold f
    rw [← Function.iterate_succ_apply' A.rot]
    have wrap : (i+1).val = i.val.succ % (j+1) := by
      conv_lhs => rw [← get i, ← Nat.cast_succ]
      rw [Fin.val_natCast]
    rw [wrap]
    by_cases e : i.val.succ < j+1
    · rw [Nat.mod_eq_of_lt e]
    · rw [show i.val.succ = j+1 by omega, Nat.mod_self, h]
      rfl
  · intro f hf
    rw [← Fin.prod_univ_eq_prod_range]
    refine prod_congr rfl fun i _ => ?_
    rw [← walk _ (mem_filter.mp hf).2, get]

end
end Colors410


namespace Colors410
open Matrix Equiv Finset OMA.S_mo_410764
open scoped Kronecker Classical
noncomputable section

variable {K X I : Type} [Field K] (A : Palette K)

lemma diagonal [Fintype X] [DecidableEq X] (s : Perm X) (f : X → A.C) :
    (places A s * wheel A X) f f =
      ∏ i : X, (if f (s i) = A.rot (f i) then A.toll (f i) else 0) := by
  rw [permLeft, wheel, of_apply, Fintype.prod_ite_zero]
  by_cases h : ∀ i, f (s i) = A.rot (f i)
  · rw [if_pos h, if_pos (show f ∘ s = A.rot ∘ f from funext h)]
  · rw [if_neg h, if_neg (show f ∘ s ≠ A.rot ∘ f from fun p => h (congrFun p))]

lemma cycles [Fintype I] (d : I → ℕ) :
    (places A (around d) * wheel A (Slots d)).trace = ∏ i, ghost A (d i+1) := by
  simp only [Matrix.trace, Matrix.diag_apply, ← loop_sum, loop]
  rw [Fintype.prod_sum]
  let e : (Slots d → A.C) ≃ (∀ i, Fin (d i+1) → A.C) :=
    Equiv.piCurry (fun i (_ : Fin (d i+1)) => A.C)
  refine Fintype.sum_equiv e _ _ (fun f => ?_)
  rw [diagonal A (around d) f, Fintype.prod_sigma]
  rfl

lemma char_rule (D : ℕ) (c : ℕ → K)
    (h : ∀ j, j < D → ghost A (j+1) = c (j+1)) :
    Character A D c := by
  intro I _ d hd B _ _ V
  rw [moved, central, ← mul_kronecker_mul, Matrix.mul_one, trace_kronecker, cycles]
  exact congrArg ((V (around d)).trace * ·) (prod_congr rfl fun i _ => h _ (hd i))

end
end Colors410


namespace Colors410
open Matrix Equiv Finset OMA.S_mo_410764
open scoped Kronecker Classical
noncomputable section

variable {K : Type} [Field K] (c : ℕ → K)

/-- Ring j has length j+1. Solve the ghost equations by length. -/
def coord (j : ℕ) : K :=
  (c (j+1) - ∑ i : Fin j, if i.val+1 ∣ j+1 then
    ((i.val+1:ℕ):K) * coord i.val ^ ((j+1)/(i.val+1)) else 0) / ((j+1:ℕ):K)
termination_by j

def piece (n i : ℕ) : K :=
  if i+1 ∣ n then ((i+1:ℕ):K) * coord c i ^ (n/(i+1)) else 0

lemma triangular [CharZero K] {D j : ℕ} (h : j < D) :
    ∑ i : Fin D, piece c (j+1) i.val = c (j+1) := by
  rw [Fin.sum_univ_eq_sum_range (piece c (j+1))]
  have vanish : ∑ i ∈ range D, piece c (j+1) i = ∑ i ∈ range (j+1), piece c (j+1) i := by
    symm
    apply sum_subset (range_mono h)
    intro i _ hi
    have hn : ¬ i+1 ∣ j+1 := fun z =>
      hi (mem_range.mpr (Nat.le_of_succ_le_succ (Nat.le_of_dvd (by omega) z) |>.trans_lt
        (Nat.lt_succ_self j)))
    rw [piece, if_neg hn]
  rw [vanish, sum_range_succ, ← Fin.sum_univ_eq_sum_range]
  rw [piece, if_pos (dvd_refl _), Nat.div_self (by omega), pow_one,
    coord.eq_def c j, mul_div_cancel₀ _ (by exact_mod_cast Nat.succ_ne_zero j)]
  unfold piece
  abel

abbrev Active (D : ℕ) := {i : Fin D // coord c i.val ≠ 0}
def size {D : ℕ} (a : Active c D) : ℕ := a.1.val

def rings (D : ℕ) : Palette K where
  C := Slots (@size K _ c D)
  rot := around _
  toll x := if x.2 = 0 then coord c x.1.1.val else 1
  nz x := by split; exact x.1.2; exact one_ne_zero

lemma nest (D E : ℕ) (h : D ≤ E) : Embeds (rings c D) (rings c E) := by
  let send : Active c D → Active c E := fun i => ⟨⟨i.1.val, lt_of_lt_of_le i.1.isLt h⟩, i.2⟩
  let F : Slots (@size K _ c D) → Slots (@size K _ c E) := fun x => ⟨send x.1,x.2⟩
  have inj : Function.Injective F := by
    rintro ⟨a,i⟩ ⟨b,j⟩ e
    have ab : a = b := Subtype.ext (Fin.ext (congrArg (fun z => z.1.1.val) e))
    subst b
    have ij : i = j := eq_of_heq (Sigma.mk.inj e).2
    rw [ij]
  exact ⟨⟨F,inj⟩,fun _ => ⟨rfl,rfl⟩⟩

lemma small (D : ℕ) : Fintype.card (rings c D).C ≤ ∑ j ∈ range D, (j+1) := by
  change Fintype.card (Slots (@size K _ c D)) ≤ _
  rw [Fintype.card_sigma, ← Fin.sum_univ_eq_sum_range]
  trans ∑ a : Active c D, (a.1.val+1)
  · exact le_of_eq (sum_congr rfl fun i _ => Fintype.card_fin (size c i+1))
  have he := Fintype.sum_subtype_add_sum_subtype (fun i : Fin D => coord c i.val ≠ 0)
    (fun i => i.val+1)
  exact Nat.le.intro he

end
end Colors410


namespace Colors410
open Matrix Equiv Finset OMA.S_mo_410764
open scoped Kronecker Classical Fin.CommRing
noncomputable section

variable {K : Type} [Field K] (c : ℕ → K) {D : ℕ} (a : Active c D) (y : Fin (size c a+1))

def bead : (rings c D).C := (⟨a,y⟩ : Slots (@size K _ c D))

lemma turn (n : ℕ) : (rings c D).rot^[n] (bead c a y) = bead c a (y+n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, Nat.cast_succ, ← add_assoc]
    rfl

lemma back (n : ℕ) :
    (rings c D).rot^[n] (bead c a y) = bead c a y ↔ size c a+1 ∣ n := by
  rw [turn]
  have inj : Function.Injective (bead c a) := fun _ _ h => eq_of_heq (Sigma.mk.inj h).2
  rw [inj.eq_iff, add_eq_left, Fin.natCast_eq_zero]

def trip (n : ℕ) : K := ∏ j ∈ range n, (rings c D).toll ((rings c D).rot^[j] (bead c a y))

lemma once : trip c a y (size c a+1) = coord c a.1.val := by
  unfold trip
  rw [← Fin.prod_univ_eq_prod_range]
  let f := fun j : Fin (size c a+1) => if j = 0 then coord c a.1.val else 1
  trans ∏ i, f ((Equiv.addLeft y) i)
  · apply prod_congr rfl
    intro i _
    have cast : (i.val : Fin (size c a+1)) = i := by
      ext
      rw [Fin.val_natCast, Nat.mod_eq_of_lt i.isLt]
    rw [turn, cast]
    rfl
  · rw [Equiv.prod_comp (Equiv.addLeft y) f]
    simp [f]

lemma trips (s : ℕ) : trip c a y (s * (size c a+1)) = coord c a.1.val ^ s := by
  induction s with
  | zero => simp [trip]
  | succ s ih =>
    rw [Nat.succ_mul, trip, prod_range_add, ← trip, ih, pow_succ, ← once c a y]
    congr 1
    unfold trip
    apply prod_congr rfl
    intro i _
    rw [Nat.add_comm, Function.iterate_add_apply, (back c a y _).mpr (dvd_mul_left _ _)]

lemma ring_ghost (n : ℕ) :
    (∑ i : Fin (size c a+1), if (rings c D).rot^[n] (bead c a i) = bead c a i then
      trip c a i n else 0) = piece c n a.1.val := by
  by_cases d : size c a+1 ∣ n
  · have ht (i) : trip c a i n = coord c a.1.val ^ (n/(size c a+1)) := by
      have h := trips c a i (n/(size c a+1))
      rw [Nat.div_mul_cancel d] at h
      exact h
    have k : a.1.val + 1 ∣ n := d
    simp_rw [back, if_pos d, ht]
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, piece, if_pos k]
    rfl
  · have k : ¬a.1.val + 1 ∣ n := d
    simp_rw [back, if_neg d]
    rw [sum_const_zero, piece, if_neg k]

lemma all_rings {n : ℕ} (hn : 0 < n) (D : ℕ) :
    ghost (rings c D) n = ∑ i : Fin D, piece c n i.val := by
  unfold ghost
  trans ∑ a : Active c D, piece c n a.1.val
  · change (∑ x : Slots (@size K _ c D), if (rings c D).rot^[n] x = x then
        ∏ i ∈ range n, (rings c D).toll ((rings c D).rot^[i] x) else 0) = _
    rw [Fintype.sum_sigma]
    exact sum_congr rfl (fun a _ => ring_ghost c a n)
  · have h := Fintype.sum_subtype_add_sum_subtype
      (fun i : Fin D => coord c i.val ≠ 0) (fun i => piece c n i.val)
    rw [← h]
    symm
    apply add_eq_left.mpr
    apply sum_eq_zero
    intro i _
    have hi : coord c i.1.val = 0 := not_not.mp i.2
    unfold piece
    split
    · next hd =>
      rw [hi, zero_pow (Nat.div_pos (Nat.le_of_dvd hn hd) (by omega)).ne', mul_zero]
    · rfl

end
end Colors410


namespace Colors410
open Matrix Equiv Finset OMA.S_mo_410764
open scoped Kronecker Classical
noncomputable section

/-! Full faithfulness for the crossed product. In one matrix entry use
the matrix unit sending a fixed coloring to the desired right color. -/

variable {K X C B H : Type} [Field K] [Fintype X] [Fintype C] [DecidableEq C]
  [Fintype B] [DecidableEq B] [Fintype H] [DecidableEq H]

lemma plain (o : C) (N : Matrix (B × C) (H × C) K)
    (h : ∀ U : Matrix C C K, ((1 : Matrix B B K) ⊗ₖ U) * N =
      N * ((1 : Matrix H H K) ⊗ₖ U)) :
    (of fun i j => N (i,o) (j,o)) ⊗ₖ (1 : Matrix C C K) = N := by
  ext ⟨i,x⟩ ⟨j,y⟩
  let U : Matrix C C K := of fun a b => if a = y then if b = o then 1 else 0 else 0
  have t := congrArg (fun M : Matrix (B × C) (H × C) K => M (i,x) (j,o)) (h U)
  by_cases hxy : x = y
  · subst x
    simpa [mul_apply, U, kronecker_apply, one_apply, Fintype.sum_prod_type, ite_mul, mul_ite] using t
  · simpa [mul_apply, U, kronecker_apply, one_apply, Fintype.sum_prod_type, ite_mul, mul_ite,
      hxy] using t

variable (A : Palette K)

lemma refineRep (V : Perm X →* Matrix B B K) (W : Perm X →* Matrix H H K)
    (v : A.C) (N : Matrix (B × (X → A.C)) (H × (X → A.C)) K) :
    (∀ s U, marked A s (V s) U * N = N * marked A s (W s) U) ↔
      ∃! M : Matrix B H K, convertMap A X M = N ∧ ∀ s, V s * M = M * W s := by
  let o := fun _ : X => v
  constructor
  · intro h
    let M : Matrix B H K := of fun i j => N (i,o) (j,o)
    have e : convertMap A X M = N := by
      apply plain o N
      intro U
      have t := h 1 U
      unfold marked at t
      rw [map_one, map_one, permOne, Matrix.mul_one] at t
      exact t
    refine ⟨M, ⟨e, ?_⟩, ?_⟩
    · intro s
      have t := h s 1
      rw [← e] at t
      unfold marked convertMap at t
      rw [← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul,
        Matrix.one_mul] at t
      have eq : o = o ∘ s.symm := rfl
      ext i j
      have b := congrArg (fun L : Matrix (B × (X → A.C)) (H × (X → A.C)) K =>
        L (i,o) (j,o)) t
      simpa only [kronecker_apply, places, of_apply, if_pos eq, mul_one] using b
    · intro L hL
      ext i j
      have b := congrArg (fun T : Matrix (B × (X → A.C)) (H × (X → A.C)) K =>
        T (i,o) (j,o)) hL.1
      simpa [convertMap, M, kronecker_apply] using b
  · rintro ⟨M,⟨rfl,e⟩,_⟩ s U
    unfold marked convertMap
    rw [← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul, e]

lemma crossed : Crossed A := by
  intro X B _ _ _ V
  refine ⟨?_, ?_, ?_⟩
  · intro s t U Z
    unfold marked
    rw [← mul_kronecker_mul, map_mul, permMul]
    rw [Matrix.mul_assoc _ (places A s.symm), ← Matrix.mul_assoc (places A s.symm),
      ← permMul, show s.symm * s = (1:Perm X) from inv_mul_cancel s, permOne, Matrix.one_mul]
    simp only [Matrix.mul_assoc]
  · intro s
    unfold marked moved central
    rw [← mul_kronecker_mul, Matrix.mul_one, center_comm]
  · rintro ⟨v⟩ H _ _ W N
    exact refineRep A V W v N

end
end Colors410


namespace Colors410
open Matrix Equiv Finset OMA.S_mo_410764
open scoped Kronecker Classical
noncomputable section

variable {K : Type} [Field K] (c : ℕ → K)

lemma specialize (h : ∀ n, 0 < n → c n = 1) (j : ℕ) :
    coord c j = if j = 0 then 1 else 0 := by
  induction j using Nat.strong_induction_on with
  | h j ih =>
    rw [coord, h _ (by omega)]
    by_cases e : j = 0
    · subst j
      simp
    let z : Fin j := ⟨0, by omega⟩
    rw [if_neg e, sum_eq_single z]
    · rw [ih _ z.isLt]
      simp [z]
    · intro i _ ne
      rw [ih _ i.isLt, if_neg (show i.val ≠ 0 from fun u => ne (Fin.ext u))]
      split
      · next d =>
        rw [zero_pow (Nat.div_pos (Nat.le_of_dvd (by omega) d) (by omega)).ne', mul_zero]
      · rfl
    · simp

lemma collapse (h : ∀ n, 0 < n → c n = 1) (D : ℕ) (hD : 0 < D) :
    Fintype.card (rings c D).C = 1 ∧ ∀ x, (rings c D).toll x = 1 := by
  let z : Active c D := ⟨⟨0,hD⟩, by simp [specialize c h]⟩
  have unique (a : Active c D) : a = z := by
    apply Subtype.ext
    apply Fin.ext
    by_contra hn
    exact a.2 ((specialize c h _).trans (if_neg hn))
  constructor
  · rw [Fintype.card_eq_one_iff]
    refine ⟨bead c z 0, ?_⟩
    rintro ⟨a,y⟩
    obtain rfl := unique a
    have e : y = 0 := Subsingleton.elim (α := Fin 1) y 0
    rw [e]
    rfl
  · rintro ⟨a,y⟩
    obtain rfl := unique a
    change (if y = 0 then coord c 0 else 1) = 1
    simp [specialize c h]

lemma realize [CharZero K] : Realizes K c := by
  have existsColor (D : ℕ) (hd : 0 < D) (hc : c 1 ≠ 0) : Nonempty (rings c D).C := by
    have hz : coord c 0 ≠ 0 := by rw [coord]; simpa using hc
    exact ⟨bead c (D:=D) ⟨⟨0,hd⟩,hz⟩ 0⟩
  refine ⟨rings c, ?_, fun D => ⟨crossed _, existsColor D⟩, nest c, collapse c⟩
  intro D
  refine ⟨functorial _, laws _, blocks _, char_rule _ _ _ ?_, small c D⟩
  intro j hj
  rw [all_rings _ (by omega), triangular _ hj]

end
end Colors410

open Colors410 OMA.S_mo_410764

theorem OMA.solution : type_of% @OMA.S_mo_410764.main := by
  intro K _ _
  refine ⟨?_, fun _ => realize _, fun _ _ _ => realize _, fun c => realize c⟩
  rintro z hz ⟨B, i, d, V, he⟩
  rw [map_one, Matrix.trace_one] at he
  exact hz _ he
