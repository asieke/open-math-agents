import OMAStatements.S_mo_462618

namespace Globe462
open Equiv Finset OMA.S_mo_462618
open scoped Fin.CommRing Classical
noncomputable section

variable {b p e D E : ℕ} {g h : Board b p e}

lemma turn_zero : turn (0 : Row p e → Col b) = 1 := by
  apply Prod.ext
  · funext i
    ext x <;> simp [turn,roll]
  · rfl

lemma turn_add (u v : Row p e → Col b) : turn (u+v) = turn u * turn v := by
  apply Prod.ext
  · funext i
    ext x <;> simp [turn, roll, add_comm, add_left_comm]
  · rfl

lemma turn_neg (u : Row p e → Col b) : turn (-u) = (turn u)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [← turn_add, neg_add_cancel, turn_zero]

lemma turn_nat (u : Row p e → Col b) (n : ℕ) : turn (n • u) = (turn u)^n := by
  induction n with
  | zero => rw [zero_smul,turn_zero,pow_zero]
  | succ n ih => rw [succ_nsmul,turn_add,ih,pow_succ]

lemma eval_half (s : Bool) (x : Pair b) : half b s x = reverseHalf s x := rfl

lemma half_sq (s : Bool) : half b s * half b s = 1 := by
  change half b s * (half b s)⁻¹ = 1
  rw [mul_inv_cancel]

lemma half_comm : half b false * half b true = half b true * half b false := by
  apply Perm.ext
  rintro ⟨r,j⟩
  simp only [Perm.mul_apply, eval_half]
  by_cases h : j.val ≤ b
  · have t : b-j.val ≤ b := by omega
    simp [reverseHalf, h, t]
  · have t : ¬ (3*b+2-j.val ≤ b) := by omega
    simp [reverseHalf, h, t]

lemma flip_sq (i : Fin (b+1)) (s : Bool) :
    (flip i s : Board b p e) * flip i s = 1 := by
  apply Prod.ext
  · funext j
    simp only [Prod.fst_mul, OMA.S_mo_462618.flip, Pi.mul_apply, Prod.fst_one, Pi.one_apply]
    generalize roll (b:=b) (fun _ => (i.val:Col b)) = u
    simp only [mul_assoc, inv_mul_cancel_left]
    rw [← mul_assoc (half b s), half_sq, one_mul, mul_inv_cancel]
  · simp [OMA.S_mo_462618.flip]

lemma flip_comm (i : Fin (b+1)) :
    (flip i false : Board b p e) * flip i true = flip i true * flip i false := by
  apply Prod.ext
  · funext j
    simp only [Prod.fst_mul, OMA.S_mo_462618.flip, Pi.mul_apply]
    generalize roll (b:=b) (fun _ => (i.val:Col b)) = u
    simp only [mul_assoc, inv_mul_cancel_left]
    rw [← mul_assoc (half b false), half_comm, mul_assoc]
  · rfl

lemma flip_inv (i : Fin (b+1)) (s : Bool) :
    (flip i s : Board b p e)⁻¹ = flip i s :=
  (eq_inv_of_mul_eq_one_left (flip_sq i s)).symm

lemma idle : Reach (1 : Board b p e) 0 :=
  ⟨[],by simp,rfl,le_rfl⟩

lemma longer (h : Reach g D) (le : D ≤ E) : Reach g E := by
  obtain ⟨w,k,a,s⟩ := h
  exact ⟨w,k,a,s.trans le⟩

lemma letter (q) (h : move q g) : Reach g 1 := by
  refine ⟨[g],?_,by simp,le_rfl⟩
  intro m hm
  obtain rfl := List.mem_singleton.mp hm
  exact ⟨q,h⟩

lemma join (a : Reach g D) (c : Reach h E) : Reach (g*h) (D+E) := by
  obtain ⟨u,hu,rfl,s⟩ := a
  obtain ⟨v,hv,rfl,t⟩ := c
  exact ⟨u++v, fun m h => (List.mem_append.mp h).elim (hu m) (hv m),
    List.prod_append, by rw [List.length_append]; omega⟩

lemma repeated (h : Reach g D) (n : ℕ) : Reach (g^n) (n*D) := by
  induction n with
  | zero => rw [pow_zero, zero_mul]; exact idle
  | succ n ih => rw [pow_succ, Nat.succ_mul n D]; exact join ih h

lemma rot (i : Row p e) : Reach (shift b i) 1 := letter none ⟨i,Or.inl rfl⟩
lemma unrot (i : Row p e) : Reach (shift b i)⁻¹ 1 := letter none ⟨i,Or.inr rfl⟩
lemma overturn (i : Fin (b+1)) (s : Bool) :
    Reach (flip i s : Board b p e) 1 := letter (some i) ⟨s,rfl⟩

lemma reverse_word (a : Reach g D) : Reach g⁻¹ D := by
  obtain ⟨w,hw,rfl,s⟩ := a
  refine longer ?_ s
  clear s
  induction w with
  | nil => simp; exact idle
  | cons m w ih =>
    obtain ⟨q,hq⟩ := hw m (by simp)
    have inv : Reach m⁻¹ 1 := by
      cases q with
      | none =>
        obtain ⟨i,rfl|rfl⟩ := hq
        · exact unrot i
        · rw [inv_inv]; exact rot i
      | some j =>
        obtain ⟨s,rfl⟩ := hq
        rw [flip_inv]; exact overturn j s
    rw [List.prod_cons, mul_inv_rev, List.length_cons]
    exact join (ih fun t ht => hw t (List.mem_cons_of_mem m ht)) inv

end
end Globe462


namespace Globe462
open Equiv Finset OMA.S_mo_462618
open scoped Fin.CommRing Classical
noncomputable section

variable {b : ℕ}

def endCol (b : ℕ) : Col b := Fin.last _
def midCol (b : ℕ) : Col b := ⟨b,by omega⟩

lemma prev (j : Col b) : (j-1).val = if j.val = 0 then 2*b+1 else j.val-1 := by
  by_cases t : j.val = 0
  · have z : j = 0 := Fin.ext t
    have a : j-1 = endCol b := sub_eq_iff_eq_add.mpr (z.trans (Fin.last_add_one _).symm)
    rw [a, if_pos t]
    rfl
  · rw [Fin.val_sub_one_of_ne_zero (fun q => t (congrArg Fin.val q)), if_neg t]

lemma nextCol (j : Col b) : (j+1).val = if j.val = 2*b+1 then 0 else j.val+1 := by
  rw [Fin.val_add_one]
  simp [Fin.ext_iff]

def spin (b : ℕ) (r : Bool) : Perm (Pair b) :=
  roll fun s => if s=r then 1 else 0

def doubleSwap (b : ℕ) :=
  let f := half b false
  let r := spin b false
  let s := spin b true
  f * s⁻¹ * f * s * r⁻¹ * f * r * f

lemma spin_apply (r s : Bool) (j : Col b) :
    spin b r (s,j) = (s, if s=r then j+1 else j) := by
  simp [spin, roll]
  split <;> simp

lemma spin_back (r s : Bool) (j : Col b) :
    (spin b r)⁻¹ (s,j) = (s, if s=r then j-1 else j) := by
  change (s, j - (if s=r then 1 else 0)) = _
  split <;> simp

lemma low_eval (r : Bool) (j : Col b) : half b false (r,j) =
    (if j.val ≤ b then !r else r,
      ⟨if j.val ≤ b then b-j.val else j.val,by split <;> omega⟩) := by
  by_cases h : j.val ≤ b <;> simp [eval_half, reverseHalf,h]

lemma spin_val (r s : Bool) (j : Col b) : spin b r (s,j) =
    (s,⟨if s=r then (j+1).val else j.val,by split; exact (j+1).isLt; exact j.isLt⟩) := by
  rw [spin_apply]
  split <;> rfl

lemma unspin_val (r s : Bool) (j : Col b) : (spin b r)⁻¹ (s,j) =
    (s,⟨if s=r then (j-1).val else j.val,by split; exact (j-1).isLt; exact j.isLt⟩) := by
  rw [spin_back]
  split <;> rfl

/- Scherphuis's double swap, including width two. -/
set_option maxHeartbeats 1500000 in
lemma double_apply (r : Bool) (j : Col b) :
    doubleSwap b (r,j) = (r, swap 0 (endCol b) j) := by
  have cases : j.val = 0 ∨ (0 < j.val ∧ j.val ≤ b) ∨
      (b < j.val ∧ j.val < 2*b+1) ∨ j.val = 2*b+1 := by omega
  cases r <;> rcases cases with h|h|h|h <;>
    simp (disch := omega) only [doubleSwap, Perm.mul_apply, low_eval, spin_val,
      unspin_val, nextCol, prev, Bool.not_true, Bool.not_false, Bool.true_eq_false,
      Bool.false_eq_true, ↓reduceIte, if_pos, if_neg, swap_apply_def, endCol, Fin.ext_iff,
      Fin.val_last, Fin.val_zero, Prod.mk.injEq, true_and] <;> omega

end
end Globe462


namespace Globe462
open Equiv Finset OMA.S_mo_462618
open scoped Fin.CommRing Classical
noncomputable section

variable {b : ℕ}

def cycleTop (b : ℕ) := spin b false * doubleSwap b

lemma on_zero : cycleTop b (false,0) = (false,0) := by
  simp [cycleTop,double_apply,spin_apply,endCol,Fin.last_add_one]

lemma on_succ (i : Fin (2*b+1)) :
    cycleTop b (false,i.succ) = (false,(i+1).succ) := by
  simp only [cycleTop, Perm.mul_apply, double_apply, spin_apply, if_true, Prod.mk.injEq, true_and]
  by_cases h : i.val = 2*b
  · have t : i.succ = endCol b := Fin.ext (by simp [endCol,h])
    rw [t, swap_apply_right]
    apply Fin.ext
    simp [Fin.val_add_one,Fin.ext_iff,h]
  · have t : i.succ ≠ endCol b := by simpa [endCol,Fin.ext_iff] using h
    rw [swap_apply_of_ne_of_ne (Fin.succ_ne_zero i) t]
    apply Fin.ext
    simp [Fin.val_add_one,Fin.ext_iff,h]

lemma iter_succ (n : ℕ) (i : Fin (2*b+1)) :
    (cycleTop b ^ n) (false,i.succ) = (false,(i+n).succ) := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ', Perm.mul_apply, ih, on_succ, Nat.cast_succ, add_assoc i]

lemma iter_zero (n : ℕ) :
    (cycleTop b ^ n) (false,0) = (false,0) := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ', Perm.mul_apply, ih, on_zero]

lemma on_bottom (j : Col b) :
    cycleTop b (true,j) = (true,swap 0 (endCol b) j) := by
  simp [cycleTop,double_apply,spin_apply]

lemma iter_bottom (n : ℕ) (j : Col b) :
    (cycleTop b ^ (2*n+1)) (true,j) = (true,swap 0 (endCol b) j) := by
  induction n with
  | zero => simpa using on_bottom j
  | succ n ih =>
    rw [show 2*(n+1)+1 = (2*n+1)+1+1 by omega, pow_succ', pow_succ', Perm.mul_apply,
      Perm.mul_apply, ih, on_bottom, on_bottom, ← Perm.mul_apply, swap_mul_self, Perm.one_apply]

/-- Composing with one more top turn cuts out column zero from the top cycle.
Raising to its remaining odd length kills that cycle and preserves the bottom swap. -/
lemma clean (b : ℕ) : cycleTop b ^ (2*b+1) =
    swap (true,0) (true,endCol b) := by
  apply Perm.ext
  rintro ⟨r,j⟩
  cases r
  · rw [swap_apply_of_ne_of_ne (by simp) (by simp)]
    refine Fin.cases ?_ (fun i => ?_) j
    · exact iter_zero _
    · rw [iter_succ, Fin.natCast_self, add_zero]
  · rw [iter_bottom]
    simp [swap_apply_def]
    split_ifs <;> rfl

end
end Globe462


namespace Globe462
open Equiv Finset OMA.S_mo_462618
open scoped Fin.CommRing Classical
noncomputable section

variable {b p e : ℕ}

def put (e : ℕ) (i : Fin p) (f : Perm (Pair b)) : Board b p e :=
  (fun j => if j = i then f else 1, 1)

lemma put_one (i : Fin p) : put (b:=b) e i 1 = 1 := by
  simp [put]
  rfl

lemma put_mul (i : Fin p) (f g : Perm (Pair b)) :
    put e i (f*g) = put e i f * put e i g := by
  apply Prod.ext
  · funext j
    by_cases h : j = i <;> simp [put,h]
  · simp [put]

lemma put_pow (i : Fin p) (f : Perm (Pair b)) (n : ℕ) :
    put e i (f^n) = put e i f ^ n := by
  induction n with
  | zero => rw [pow_zero,pow_zero,put_one]
  | succ n ih => rw [pow_succ,put_mul,ih,pow_succ]

lemma conjugate_swap (i : Fin p) (x y : Pair b) (g : Board b p e) :
    g * put e i (swap x y) * g⁻¹ = put e i (swap (g.1 i x) (g.1 i y)) := by
  apply Prod.ext
  · funext j
    by_cases h : j = i
    · subst j
      simp [put,mul_swap_eq_swap_mul]
    · simp [put,h]
  · simp [put]

lemma conjugate {D E : ℕ} {i : Fin p} {x y : Pair b} {g : Board b p e}
    (a : Reach g D) (c : Reach (put e i (swap x y)) E) :
    Reach (put e i (swap (g.1 i x) (g.1 i y))) (D+E+D) := by
  rw [← conjugate_swap]
  exact join (join a c) (reverse_word a)

lemma shift_pair (i j : Fin p) (r s : Bool) (x : Col b) (n : ℕ) :
    ((shift (e:=e) b (.inl (i,r)))^n).1 j (s,x) =
      (s, if j=i ∧ s=r then x+n else x) := by
  unfold shift
  rw [← turn_nat]
  simp [turn,roll,Pi.single_apply,nsmul_eq_mul]
  split_ifs <;> simp_all

lemma shift_other (j : Fin e) (r : Bool) (i : Fin p) :
    (shift b (.inl (i,r))).2 j = 1 := by
  simp [shift,turn,Pi.single_apply]

lemma shift_mid (j : Fin e) (n : ℕ) :
    (shift (p:=p) b (.inr j))^n =
      (1, fun k => if k=j then Multiplicative.ofAdd (n : Col b) else 1) := by
  unfold shift
  rw [← turn_nat]
  apply Prod.ext
  · funext i
    ext x <;> simp [turn,roll,Pi.single_apply]
  · funext k
    by_cases h : k=j <;> simp [turn,Pi.single_apply,nsmul_eq_mul,h]

lemma low_here (i : Fin p) :
    (flip (0 : Fin (b+1)) false : Board b p e).1 i = half b false := by
  have a : roll (b:=b) (fun _ => 0) = 1 := by ext x <;> simp [roll]
  simp [OMA.S_mo_462618.flip,a]

end
end Globe462


namespace Globe462
open Equiv Finset OMA.S_mo_462618
open scoped Fin.CommRing Classical
noncomputable section

variable {b p e : ℕ}

lemma at_pair (i : Fin p) (r : Bool) : shift (e:=e) b (.inl (i,r)) = put e i (spin b r) := by
  apply Prod.ext
  · funext j
    apply Perm.ext
    rintro ⟨s,x⟩
    have h := shift_pair (e:=e) i j r s x 1
    rw [pow_one, Nat.cast_one] at h
    rw [h]
    by_cases a : j=i <;> simp [put,a,spin_apply]
  · exact funext fun j => shift_other j r i

lemma double_word (i : Fin p) :
    Reach (put e i (doubleSwap b)) 8 := by
  let f : Board b p e := flip (0 : Fin (b+1)) false
  let r := shift (e:=e) b (.inl (i,false))
  let s := shift (e:=e) b (.inl (i,true))
  have F : Reach f 1 := overturn _ _
  have R : Reach r 1 := rot _
  have S : Reach s 1 := rot _
  have eq : f * s⁻¹ * f * s * r⁻¹ * f * r * f = put e i (doubleSwap b) := by
    dsimp [r,s,f]
    rw [at_pair,at_pair]
    apply Prod.ext
    · funext j
      by_cases h : j=i
      · subst j
        simp only [Prod.fst_mul, Prod.fst_inv, Pi.mul_apply, Pi.inv_apply,
          low_here, put, if_true, doubleSwap]
      · simp only [Prod.fst_mul, Prod.fst_inv, Pi.mul_apply, Pi.inv_apply,
          low_here, put, if_neg h, inv_one, mul_one, one_mul, half_sq]
    · simp [put, OMA.S_mo_462618.flip]
  rw [← eq]
  exact join (join (join (join (join (join (join F (reverse_word S)) F) S)
    (reverse_word R)) F) R) F

lemma bottom_word (i : Fin p) :
    Reach (put e i (swap (true,0) (true,endCol b))) (9*(2*b+1)) := by
  rw [← clean, put_pow, cycleTop, put_mul, ← at_pair, Nat.mul_comm 9]
  exact repeated (join (rot _) (double_word i)) _

/-- One low flip on either side transports just one endpoint of the bottom swap
into the opposite row. The action on every other pair still cancels. -/
lemma across (i : Fin p) :
    Reach (put e i (swap (false,midCol b) (true,endCol b))) (9*(2*b+1)+2) := by
  have h := conjugate (overturn (0 : Fin (b+1)) false) (bottom_word (e:=e) i)
  rw [low_here, show half b false (true,0) = (false,midCol b) by
    simp [midCol, eval_half, reverseHalf],
    show half b false (true,endCol b) = (true,endCol b) by
      simp [endCol,eval_half,reverseHalf,show ¬2*b+1 ≤ b by omega]] at h
  exact longer h (by omega)

lemma cast_col (x : Col b) : (x.val : Col b) = x :=
  Fin.ext ((Fin.val_natCast _ _).trans (Nat.mod_eq_of_lt x.isLt))

lemma cross_word (i : Fin p) (x y : Col b) :
    Reach (put e i (swap (false,x) (true,y))) (13*(2*b+1)+2) := by
  let u := x - midCol b
  let v := y - endCol b
  have h := conjugate (join (repeated (rot (.inl (i,false))) u.val)
    (repeated (rot (.inl (i,true))) v.val)) (across (e:=e) (b:=b) i)
  simp only [Prod.fst_mul, Pi.mul_apply, Perm.mul_apply, shift_pair, cast_col] at h
  simp [u,v] at h
  exact longer h (by have hu := u.isLt; have hv := v.isLt; dsimp [u,v] at *; omega)

end
end Globe462


namespace Globe462
open Equiv Finset OMA.S_mo_462618
open scoped Fin.CommRing Classical
noncomputable section

variable {b p e : ℕ}

lemma cross_rows (i : Fin p) {x y : Pair b} (h : x.1 ≠ y.1) :
    Reach (put e i (swap x y)) (13*(2*b+1)+2) := by
  rcases x with ⟨r,x⟩
  rcases y with ⟨s,y⟩
  cases r <;> cases s <;> try exact False.elim (h rfl)
  · exact cross_word i x y
  · rw [swap_comm]
    exact cross_word i y x

lemma any_swap (i : Fin p) (x z : Pair b) :
    Reach (put e i (swap x z)) (39*(2*b+1)+6) := by
  by_cases he : x=z
  · subst z
    rw [swap_self]
    change Reach (put (b:=b) e i 1) _
    rw [put_one]
    exact longer idle (Nat.zero_le _)
  by_cases hr : x.1 = z.1
  · let y : Pair b := (!x.1, 0)
    have hy : x.1 ≠ y.1 := by simp [y]
    have a := cross_rows (e:=e) i (x:=y) (y:=z) (hr ▸ Ne.symm hy)
    have c := cross_rows (e:=e) i (x:=x) (y:=y) hy
    rw [swap_comm, ← swap_mul_swap_mul_swap (show x ≠ y from fun h => hy (congrArg Prod.fst h)) he,
      put_mul, put_mul]
    exact longer (join (join a c) a) (by omega)
  · exact longer (cross_rows i hr) (by omega)

/-- Left multiplication by a suitable transposition fixes another letter.
This decreasing support argument does not require enumerating the permutation group. -/
lemma pair_cost (i : Fin p) (f : Perm (Pair b)) :
    Reach (put e i f) (f.support.card * (39*(2*b+1)+6)) := by
  by_cases t : f.support = ∅
  · rw [t, Perm.support_eq_empty_iff.mp t, put_one]
    exact longer idle (Nat.zero_le _)
  obtain ⟨x,hx⟩ := Finset.nonempty_iff_ne_empty.mpr t
  have smaller := Perm.card_support_swap_mul (Perm.mem_support.mp hx)
  have ih := pair_cost i (swap x (f x) * f)
  have h := join (any_swap i x (f x)) ih
  rw [← put_mul, ← mul_assoc, swap_mul_self, one_mul] at h
  refine longer h ?_
  rw [Nat.add_comm, ← Nat.succ_mul]
  exact Nat.mul_le_mul_right _ smaller
termination_by f.support.card

lemma card_pair (b : ℕ) : Fintype.card (Pair b) = 4*(b+1) := by
  simp [Pair, Col]
  omega

lemma only_pairs (f : Fin p → Perm (Pair b)) (s : Finset (Fin p)) :
    Reach (((fun i => if i ∈ s then f i else 1),1) : Board b p e)
      (s.card * (4*(b+1)) * (39*(2*b+1)+6)) := by
  induction s using Finset.induction_on with
  | empty =>
    simpa [Pi.one_def] using! (idle (b:=b) (p:=p) (e:=e))
  | @insert i s hi ih =>
    have a := pair_cost (e:=e) i (f i)
    have h := join ih a
    have eq : (((fun i => if i ∈ s then f i else 1),1) : Board b p e) * put e i (f i) =
        (((fun k => if k ∈ insert i s then f k else 1),1) : Board b p e) := by
      apply Prod.ext
      · funext k
        by_cases hk : k=i <;> simp [put,hk,hi]
      · simp [put]
    rw [eq] at h
    refine longer h ?_
    rw [card_insert_of_notMem hi,Nat.succ_mul s.card,Nat.add_mul (s.card*_)]
    exact Nat.add_le_add_left (Nat.mul_le_mul_right _ ((card_le_univ _).trans_eq (card_pair b))) _

lemma only_middles (f : Fin e → Multiplicative (Col b)) (s : Finset (Fin e)) :
    Reach ((1,(fun i => if i ∈ s then f i else 1)) : Board b p e) (s.card * (2*b+1)) := by
  induction s using Finset.induction_on with
  | empty => simpa [Pi.one_def] using! (idle (b:=b) (p:=p) (e:=e))
  | @insert i s hi ih =>
    have a := repeated (rot (b:=b) (p:=p) (e:=e) (.inr i)) (f i).toAdd.val
    rw [shift_mid, cast_col, show Multiplicative.ofAdd (f i).toAdd = f i by rfl] at a
    have h := join ih a
    have eq : ((1,fun i => if i ∈ s then f i else 1) : Board b p e) *
        (1, fun k => if k=i then f i else 1) =
        ((1, fun k => if k ∈ insert i s then f k else 1) : Board b p e) := by
      apply Prod.ext
      · simp
      · funext k
        by_cases hk : k=i <;> simp [hk,hi]
    rw [eq] at h
    refine longer h ?_
    rw [card_insert_of_notMem hi,Nat.succ_mul s.card,mul_one]
    exact Nat.add_le_add_left (Nat.le_of_lt_succ (f i).toAdd.isLt) _

lemma coversBound : Covers b p e (p*(4*(b+1))*(39*(2*b+1)+6) + e*(2*b+1)) := by
  rintro ⟨f,g⟩
  have h := join (only_pairs (e:=e) f univ) (only_middles (p:=p) g univ)
  simpa using h

end
end Globe462


namespace Globe462
open Equiv Finset OMA.S_mo_462618
open scoped Fin.CommRing Classical
noncomputable section

variable {b p e D : ℕ}

def Good (d : Board b p e → ℕ) (q : Option (Fin (b+1))) (g : Board b p e) :=
  ∀ m, move q m → ∀ y, m*y=g → d g ≤ d y

def growth (d : Board b p e → ℕ) (x : ℝ) := ∑ g, x ^ d g

def residual (d : Board b p e → ℕ) (x : ℝ) (q : Option (Fin (b+1))) :=
  ∑ g, if Good d q g then x ^ d g else 0

variable {α : Type} (d : Board b p e → ℕ) (q : Option (Fin (b+1)))

/-- Strip improving first letters in the same block until the residual word
is irreducible there. An alphabet with one-step cost control suffices even if
some normal forms represent the same element. -/
lemma peel (v : α → Board b p e) (w : α → ℕ)
    (start : ∃ a, v a = 1 ∧ w a = 0)
    (step : ∀ m, move q m → ∀ a, ∃ c, v c = m * v a ∧ w c ≤ w a + 1)
    (g : Board b p e) :
    ∃ a y, Good d q y ∧ v a * y = g ∧ w a + d y ≤ d g := by
  by_cases h : Good d q g
  · obtain ⟨a,i,z⟩ := start
    exact ⟨a,g,h,by rw [i,one_mul],by rw [z,zero_add]⟩
  unfold Good at h
  push Not at h
  obtain ⟨m,hm,y,eq,hlt⟩ := h
  obtain ⟨a,z,hz,t,k⟩ := peel v w start step y
  obtain ⟨c,l,u⟩ := step m hm a
  exact ⟨c,z,hz,by rw [l,mul_assoc,t,eq],by omega⟩
termination_by d g

/-- Assign each element its contribution at x. Since x ≤ 1 a compressed
representative contributes at least as much. Overcounting by all such
representatives gives the desired product estimate. -/
lemma compress [Fintype α] (v : α → Board b p e) (w : α → ℕ)
    (start : ∃ a, v a = 1 ∧ w a = 0)
    (step : ∀ m, move q m → ∀ a, ∃ c, v c = m * v a ∧ w c ≤ w a + 1)
    (x : ℝ) (hx : 0 < x) (ht : x ≤ 1) :
    growth d x ≤ (∑ a, x ^ w a) * residual d x q := by
  let f (g : Board b p e) (a : α) (y : Board b p e) :=
    if v a * y = g then x ^ w a * (if Good d q y then x ^ d y else 0) else 0
  have hn (g) (a) (y) : 0 ≤ f g a y := by
    unfold f
    split_ifs <;> positivity
  calc
    growth d x ≤ ∑ g, ∑ a, ∑ y, f g a y := by
      apply sum_le_sum
      intro g _
      obtain ⟨a,y,h,t,k⟩ := peel d q v w start step g
      refine le_trans ?_ (single_le_sum (f:=fun c => ∑ z, f g c z)
        (fun c _ => sum_nonneg (fun z _ => hn g c z)) (mem_univ a))
      refine le_trans ?_ (single_le_sum (f:=f g a) (fun z _ => hn g a z) (mem_univ y))
      simp only [f,if_pos t,if_pos h, ← pow_add]
      exact pow_le_pow_of_le_one hx.le ht k
    _ = _ := by
      rw [sum_comm, sum_mul]
      apply sum_congr rfl
      intro a _
      rw [sum_comm, residual, mul_sum]
      apply sum_congr rfl
      intro y _
      simp [f]

lemma exhausted (cov : Covers b p e D) :
    ∃ d : Board b p e → ℕ, (∀ g, d g ≤ D) ∧
      ∀ g, g ≠ 1 → ∃ q, ¬ Good d q g := by
  have h (g) : ∃ n, Reach g n := ⟨D,cov g⟩
  let dist g := Nat.find (h g)
  refine ⟨dist,fun g => Nat.find_min' (h g) (cov g),?_⟩
  intro g ne
  obtain ⟨w,hw,eq,le⟩ := Nat.find_spec (h g)
  cases w with
  | nil => exact False.elim (ne eq.symm)
  | cons m w =>
    obtain ⟨q,hq⟩ := hw m (by simp)
    refine ⟨q,fun good => ?_⟩
    have a := good m hq w.prod (by simpa using eq)
    have u : dist w.prod ≤ w.length := Nat.find_min' (h _)
      ⟨w,fun z hz => hw z (List.mem_cons_of_mem _ hz),rfl,le_rfl⟩
    change w.length + 1 ≤ dist g at le
    omega

/-- Every nonidentity element shortens in at least one block.
The union bound on this cover is the source of the reciprocal sum. -/
lemma partition (x : ℝ) (hx : 0 < x) (ht : x ≤ 1)
    (all_bad : ∀ g, g ≠ 1 → ∃ q, ¬ Good d q g) :
    growth d x ≤ 1 + ∑ i, (growth d x - residual d x i) := by
  let f (g : Board b p e) i := if Good d i g then (0:ℝ) else x ^ d g
  have hn (g i) : 0 ≤ f g i := by unfold f; split <;> positivity
  calc
    growth d x ≤ ∑ g, ((if g = 1 then 1 else 0) + ∑ i, f g i) := by
      apply sum_le_sum
      intro g _
      by_cases t : g=1
      · rw [if_pos t]
        exact le_add_of_le_of_nonneg (pow_le_one₀ hx.le ht)
          (sum_nonneg (fun i _ => hn g i))
      · rw [if_neg t, zero_add]
        obtain ⟨q,k⟩ := all_bad g t
        simpa [f,k] using single_le_sum (f:=f g) (fun i _ => hn g i) (mem_univ q)
    _ = _ := by
      rw [sum_add_distrib, sum_comm (f:=f)]
      simp only [sum_ite_eq', mem_univ, if_true]
      congr 1
      apply sum_congr rfl
      intro i _
      rw [growth,residual, ← sum_sub_distrib]
      apply sum_congr rfl
      intro g _
      unfold f
      split <;> simp

end
end Globe462


namespace Globe462
open Equiv Finset OMA.S_mo_462618
open scoped Fin.CommRing Classical
noncomputable section

variable {b p e D : ℕ}

def mass (u : Row p e → Col b) := ∑ i, rotCost (u i)

lemma mass_zero : mass (0 : Row p e → Col b) = 0 := by simp [mass,rotCost]

lemma mass_steps (i : Row p e) (z : Col b)
    (hz : z=1 ∨ z= -1) (u : Row p e → Col b) :
    mass (Pi.single i z + u) ≤ mass u + 1 := by
  have h (k : Row p e) :
      rotCost ((Pi.single i z + u : Row p e → Col b) k) ≤ rotCost (u k) + if i=k then 1 else 0 := by
    by_cases t : i = k
    · subst k
      simp only [Pi.add_apply,Pi.single_eq_same,if_true]
      rcases hz with rfl | rfl
      · rw [add_comm]
        simp only [rotCost,nextCol]
        split <;> omega
      · rw [add_comm, ← sub_eq_add_neg]
        simp only [rotCost,prev]
        split <;> omega
    · simp [t,Ne.symm t]
  simpa [mass, sum_add_distrib] using (sum_le_sum (s:=univ) (fun i _ => h i))

lemma torus_step (m : Board b p e) (hm : move none m) (u : Row p e → Col b) :
    ∃ v, turn v = m * turn u ∧ mass v ≤ mass u + 1 := by
  obtain ⟨i,rfl|rfl⟩ := hm
  · exact ⟨_,turn_add _ _,mass_steps i 1 (Or.inl rfl) u⟩
  · refine ⟨_,?_,mass_steps i (-1) (Or.inr rfl) u⟩
    have eq : (Pi.single i (-1) : Row p e → Col b) = -Pi.single i 1 := by
      funext k
      by_cases h : k=i <;> simp [h]
    rw [eq,turn_add,turn_neg,shift]

lemma torus_sum (x : ℝ) :
    (∑ u : Row p e → Col b, x ^ mass u) = torus b p e x := by
  unfold mass
  simp only [← Finset.prod_pow_eq_pow_sum]
  rw [← Fintype.prod_sum (fun (_ : Row p e) (j : Col b) => x ^ rotCost j)]
  simp [Row,torus,Nat.mul_comm]

def four (p e : ℕ) (i : Fin (b+1)) (a : Bool × Bool) : Board b p e :=
  (if a.1 then flip i false else 1) * (if a.2 then flip i true else 1)

def bits (a : Bool × Bool) := a.1.toNat + a.2.toNat

lemma opposite (i : Fin (b+1)) (m : Board b p e) (hm : move (some i) m) (a : Bool × Bool) :
    ∃ c, four p e i c = m * four p e i a ∧ bits c ≤ bits a + 1 := by
  obtain ⟨s,rfl⟩ := hm
  obtain ⟨u,v⟩ := a
  cases s
  · refine ⟨(!u,v),?_,?_⟩
    · cases u <;> cases v <;> simp [four,← mul_assoc,flip_sq]
    · cases u <;> cases v <;> decide
  · refine ⟨(u,!v),?_,?_⟩
    · cases u <;> cases v <;> simp [four,← mul_assoc,← flip_comm,flip_sq]
      rw [mul_assoc, flip_sq, mul_one]
    · cases u <;> cases v <;> decide

lemma four_sum (x : ℝ) : (∑ a, x ^ bits a) = (1+x)^2 := by
  simp [Fintype.sum_prod_type, bits]
  ring

lemma block_torus (d : Board b p e → ℕ) (x : ℝ) (hx : 0 < x) (ht : x ≤ 1) :
    growth d x ≤ torus b p e x * residual d x none := by
  rw [← torus_sum]
  exact compress d none turn mass ⟨0,turn_zero,mass_zero⟩ torus_step x hx ht

lemma block_flip (d : Board b p e → ℕ) (x : ℝ) (hx : 0 < x) (ht : x ≤ 1)
    (i : Fin (b+1)) :
    growth d x ≤ (1+x)^2 * residual d x (some i) := by
  rw [← four_sum]
  exact compress d (some i) (four p e i) bits ⟨(false,false),by simp [four],rfl⟩
    (opposite i) x hx ht

end
end Globe462


namespace Globe462
open Equiv Finset OMA.S_mo_462618
open scoped Fin.CommRing Classical
noncomputable section

variable {b p e D : ℕ}

lemma card_board (b p e : ℕ) :
    Fintype.card (Board b p e) = Nat.factorial (4*(b+1))^p * (2*b+2)^e := by
  rw [Fintype.card_prod,Fintype.card_fun,Fintype.card_fun,Fintype.card_perm,card_pair]
  simp [Col]

/-- The compressed growth functions give a lower estimate for each residual
sum. Rearranging the partition inequality bounds the product of the growth
function and the sum of reciprocals minus the number of flip blocks. Finally
every one of the |G| states contributes at least x^D. -/
lemma lower (cov : Covers b p e D) (x : ℝ) (hx : 0 < x) (ht : x ≤ 1) :
    (Nat.factorial (4*(b+1)) : ℝ)^p * ((2*b+2 : ℕ):ℝ)^e * x^D *
      (1 / torus b p e x + ((b+1:ℕ):ℝ) / (1+x)^2 - ((b+1:ℕ):ℝ)) ≤ 1 := by
  have ta : 0 < torus b p e x := by
    unfold torus
    exact pow_pos (sum_pos (fun _ _ => by positivity) univ_nonempty) _
  have tb : 0 < (1+x)^2 := by positivity
  obtain ⟨d,hd,bad⟩ := exhausted cov
  let z := growth d x
  let t := torus b p e x
  let v := (1+x)^2
  let n : ℝ := ((b+1:ℕ):ℝ)
  change _ * (1 / t + n / v - n) ≤ 1
  have c : (Nat.factorial (4*(b+1)) : ℝ)^p * ((2*b+2 : ℕ):ℝ)^e * x^D ≤ z := by
    calc
      _ = ∑ _g : Board b p e, x^D := by
        rw [sum_const, card_univ, nsmul_eq_mul, card_board]
        push_cast
        rfl
      _ ≤ _ := sum_le_sum fun g _ => pow_le_pow_of_le_one hx.le ht (hd g)
  have a : z / t ≤ residual d x none :=
    (div_le_iff₀ ta).mpr ((block_torus d x hx ht).trans_eq (mul_comm _ _))
  have u (i : Fin (b+1)) : z / v ≤ residual d x (some i) :=
    (div_le_iff₀ tb).mpr ((block_flip d x hx ht i).trans_eq (mul_comm _ _))
  have r : (∑ i, (z - residual d x (some i))) ≤ n * (z-z/v) := by
    calc
      _ ≤ ∑ _i : Fin (b+1), (z-z/v) :=
        sum_le_sum fun i _ => sub_le_sub_left (u i) z
      _ = _ := by rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  have g := partition d x hx ht bad
  rw [Fintype.sum_option] at g
  change z ≤ 1 + (z - residual d x none + ∑ i, (z - residual d x (some i))) at g
  by_cases h : 0 ≤ 1 / t + n / v - n
  · calc
      _ ≤ z * (1/t + n/v - n) := mul_le_mul_of_nonneg_right c h
      _ = z/t - n*(z-z/v) := by ring
      _ ≤ 1 := by linarith only [a,r,g]
  · exact (mul_nonpos_of_nonneg_of_nonpos (by positivity) (le_of_not_ge h)).trans zero_le_one

end
end Globe462


namespace Globe462
open Equiv Finset OMA.S_mo_462618
open scoped Classical
noncomputable section

variable {r c : ℕ}

def forms (o : Option (Letter r c)) : ℕ → Finset (List (Letter r c))
  | 0 => {[]}
  | k+1 => univ.biUnion fun y : Letter r c =>
      if canFollow o y then (forms (some y) k).image (List.cons y) else ∅

lemma form_count (o : Option (Letter r c)) (k : ℕ) :
    (forms o k).card ≤ wordBound r c o k := by
  induction k generalizing o with
  | zero => simp [forms,wordBound]
  | succ k ih =>
    rw [forms,wordBound]
    apply card_biUnion_le.trans
    apply sum_le_sum
    intro y _
    by_cases h : canFollow o y
    · rw [if_pos h,if_pos h]
      exact card_image_le.trans (ih _)
    · simp [h]

def links (o : Option (Letter r c)) : List (Letter r c) → Prop
  | [] => True
  | y::_ => canFollow o y

lemma detect (o : Option (Letter r c)) (w : List (Letter r c)) (hw : links o w) :
    w ∈ forms o w.length ∨
      ∃ u v x y, w = u ++ x::y::v ∧ ¬ canFollow (some x) y := by
  induction w generalizing o with
  | nil => left; simp [forms]
  | cons x w ih =>
    by_cases h : links (some x) w
    · rcases ih (some x) h with t | ⟨u,v,z,y,e,k⟩
      · left
        rw [List.length_cons,forms]
        refine mem_biUnion.mpr ⟨x,mem_univ _,?_⟩
        rw [if_pos (show canFollow o x from hw)]
        exact mem_image_of_mem _ t
      · right
        exact ⟨x::u,v,z,y,by rw [e]; rfl,k⟩
    · right
      cases w with
      | nil => exact False.elim (h trivial)
      | cons y v => exact ⟨[],v,x,y,rfl,h⟩

def digit (x : Letter r c) := c*x.1.val + x.2.val

def pressure : List (Letter r c) → ℕ
  | [] => 0
  | x::v => (v.length+1)*digit x + pressure v

lemma fall (u v : List (Letter r c)) (x y a b : Letter r c)
    (s : digit a + digit b = digit x + digit y) (h : digit a < digit x) :
    pressure (u ++ a::b::v) < pressure (u ++ x::y::v) := by
  induction u with
  | nil =>
    simp only [List.nil_append,pressure,List.length_cons]
    have z := congrArg ((v.length+1)*·) s
    nlinarith
  | cons i u ih =>
    simp only [List.cons_append, pressure]
    have eq : (u ++ a::b::v).length = (u ++ x::y::v).length := by simp
    rw [eq]
    exact Nat.add_lt_add_left ih _

lemma row_drop {i k : Fin r} (h : k < i) (l j : Fin c) :
    digit (k,l) < digit (i,j) := by
  have u := Nat.mul_le_mul_left c (show k.val + 1 ≤ i.val from h)
  rw [Nat.mul_succ] at u
  unfold digit
  dsimp
  omega

end
end Globe462


namespace Globe462
open Equiv Finset OMA.S_mo_462618
open scoped Classical
noncomputable section

variable {r c : ℕ}
variable (K : Type) [Field K] {A : Type} [Ring A] [Algebra K A] (a : Fin r → Fin c → A)

lemma split_word (u v : List (Letter r c)) (i k : Fin r) (j l : Fin c) :
    readWord a (u ++ (i,j)::(k,l)::v) = readWord a u * (a i j * a k l) * readWord a v := by
  simp [readWord,mul_assoc]

/-- The Manin relation replaces a forbidden transition by at most three
others. Their first letters have smaller digit and the sum of the two
digits is conserved, so each term lowers the position weighted sum. -/
lemma linear_straighten (h : AlgebraManin a) (k : ℕ) (w : List (Letter r c))
    (hk : w.length = k) :
    readWord a w ∈ Submodule.span K (↑((forms none k).image (readWord a)) : Set A) := by
  generalize he : pressure w = t
  induction t using Nat.strong_induction_on generalizing w with
  | h t ih =>
    have start : links none w := by cases w <;> exact trivial
    rcases detect none w start with h0 | ⟨u,v,⟨i,j⟩,⟨m,l⟩,rfl,z⟩
    · rw [hk] at h0
      exact Submodule.subset_span (mem_image_of_mem _ h0)
    simp only [canFollow,not_or,not_le,not_lt] at z
    have sub (x y : Letter r c)
        (s : digit x + digit y = digit (i,j) + digit (m,l))
        (lt : digit x < digit (i,j)) :
        readWord a (u ++ x::y::v) ∈ Submodule.span K
        (↑((forms none k).image (readWord a)) : Set A) := by
      exact ih _ ((fall u v (i,j) (m,l) x y s lt).trans_eq he) _ (by simpa using hk) rfl
    have first := sub (m,l) (i,j) (add_comm _ _) (row_drop z.1 l j)
    by_cases same : j=l
    · subst l
      rw [split_word a, (h.1 i m j).eq, ← split_word a]
      exact first
    have ss : l < j := lt_of_le_of_ne z.2 (Ne.symm same)
    have second := sub (m,j) (i,l) (by simp only [digit]; omega) (row_drop z.1 j j)
    have third := sub (i,l) (m,j) (by simp only [digit]; omega)
      (by simp only [digit]; exact Nat.add_lt_add_left ss _)
    have eq : a i j * a m l = a m l * a i j + a m j * a i l - a i l * a m j :=
      eq_sub_of_add_eq (h.2 i m j l)
    rw [split_word a, eq, mul_sub, sub_mul, mul_add, add_mul,
      ← split_word a, ← split_word a, ← split_word a]
    exact Submodule.sub_mem _ (Submodule.add_mem _ first second) third

lemma algebra_bound (h : AlgebraManin a) (k : ℕ) :
    Module.finrank K (Submodule.span K
      {z : A | ∃ w : List (Letter r c), w.length = k ∧ readWord a w = z}) ≤
    wordBound r c none k := by
  let f : Finset A := (forms none k).image (readWord a)
  have le : Submodule.span K
      {z : A | ∃ w : List (Letter r c), w.length = k ∧ readWord a w = z} ≤
      Submodule.span K (↑f : Set A) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨w,hw,rfl⟩
    exact linear_straighten K a h k w hw
  let := Module.Finite.span_of_finite K f.finite_toSet
  apply (Submodule.finrank_mono le).trans
  have t : Module.finrank K (Submodule.span K (↑f : Set A)) ≤ f.card := by
    simpa using (finrank_span_le_card (R:=K) (↑f : Set A))
  exact t.trans (card_image_le.trans (form_count _ _))

end
end Globe462


namespace Globe462
open Equiv Finset OMA.S_mo_462618
open scoped Classical
noncomputable section

variable {G : Type} [Group G] {r c : ℕ} (a : Fin r → Fin c → G)

def Nice (w : List (Fin r × Fin c)) := (w.map Prod.fst).Pairwise (· ≤ ·)

def Equivalent (v w : List (Fin r × Fin c)) :=
  readWord a v = readWord a w ∧
  (v.map Prod.fst).Perm (w.map Prod.fst) ∧
  (v.map Prod.snd).Perm (w.map Prod.snd)

lemma push (x : Fin r × Fin c) (v : List (Fin r × Fin c)) :
    readWord a (x::v) = a x.1 x.2 * readWord a v := rfl

/-- Equality in the integral group ring forces one of two rewrites
of the actual group product, by testing its own coefficient. -/
lemma interchange (h : Manin a) (i k : Fin r) (j l : Fin c) :
    ∃ b d, a i j * a k l = a k b * a i d ∧ [b,d].Perm [j,l] := by
  by_cases e : a i j * a k l = a k l * a i j
  · exact ⟨l,j,e,List.Perm.swap _ _ []⟩
  have t := h.2 i k j l (a i j * a k l)
  have f : a i j * a k l = a k j * a i l := by
    by_contra n
    simp [atom, Ne.symm e, Ne.symm n] at t
    split at t <;> omega
  exact ⟨j,l,f,List.Perm.refl _⟩

lemma insert_row (h : Manin a) (w : List (Fin r × Fin c)) (hw : Nice w)
    (i : Fin r) (j : Fin c) : ∃ v, Nice v ∧ Equivalent a v ((i,j)::w) := by
  induction w generalizing j with
  | nil => exact ⟨[(i,j)], by simp [Nice], by simp [Equivalent]⟩
  | cons x w ih =>
    obtain ⟨k,l⟩ := x
    by_cases ord : i ≤ k
    · refine ⟨(i,j)::(k,l)::w, ?_, by simp [Equivalent]⟩
      simp only [Nice,List.map_cons,List.pairwise_cons] at *
      exact ⟨by
        intro t ht
        rcases List.mem_cons.mp ht with rfl|ht
        · exact ord
        · exact ord.trans (hw.1 _ ht), hw⟩
    simp only [Nice,List.map_cons,List.pairwise_cons] at hw
    obtain ⟨b,d,e,p⟩ := interchange a h i k j l
    obtain ⟨v,hv,t,q,z⟩ := ih hw.2 d
    refine ⟨(k,b)::v, ?_, ?_, ?_, ?_⟩
    · refine List.pairwise_cons.mpr ⟨?_,hv⟩
      intro u hu
      rcases List.mem_cons.mp (q.subset hu) with rfl|hu
      · exact le_of_not_ge ord
      · exact hw.1 _ hu
    · rw [push, t, push, push, push, ← mul_assoc, ← mul_assoc, e]
    · exact (q.cons k).trans (List.Perm.swap _ _ _)
    · exact (z.cons b).trans (p.append_right (w.map Prod.snd))

lemma straighten (h : Manin a) (w : List (Fin r × Fin c)) :
    ∃ v, Nice v ∧ Equivalent a v w := by
  induction w with
  | nil => exact ⟨[], by simp [Nice], by simp [Equivalent]⟩
  | cons x w ih =>
    obtain ⟨v,hv,t,p,q⟩ := ih
    obtain ⟨u,hu,d,m,n⟩ := insert_row a h v hv x.1 x.2
    exact ⟨u,hu,d.trans (by rw [push, t, push]), m.trans (p.cons _), n.trans (q.cons _)⟩

abbrev Code (r c D : ℕ) := Σ k : Fin (D+1), Sym (Fin r) k.val × (Fin k.val → Fin c)

def decode {D : ℕ} (z : Code r c D) : G :=
  readWord a (((z.2.1 : Multiset (Fin r)).sort (· ≤ ·)).zip
    ((Equiv.vectorEquivFin (Fin c) z.1.val).symm z.2.2).toList)

lemma encode {D : ℕ} (v : List (Fin r × Fin c)) (hv : Nice v) (l : v.length ≤ D) :
    ∃ z : Code r c D, decode a z = readWord a v := by
  let s : Sym (Fin r) v.length := Sym.mk (v.map Prod.fst) (by simp)
  let u : List.Vector (Fin c) v.length := ⟨v.map Prod.snd, by simp⟩
  let k : Fin (D+1) := ⟨v.length, by omega⟩
  refine ⟨⟨k, s, Equiv.vectorEquivFin _ _ u⟩, ?_⟩
  have key : (s : Multiset (Fin r)).sort (· ≤ ·) = v.map Prod.fst := by
    change (↑(v.map Prod.fst) : Multiset (Fin r)).sort (· ≤ ·) = _
    rw [Multiset.coe_sort]
    apply List.mergeSort_of_pairwise
    simpa [Nice] using hv
  simp only [decode, k, Equiv.symm_apply_apply, key]
  exact congrArg (readWord a) (List.zip_of_prod rfl rfl).symm

lemma count [Fintype G] (h : Manin a) (D : ℕ) : (univ.filter (InBall a D)).card ≤
    ∑ k ∈ range (D+1), Nat.multichoose r k * c^k := by
  have sub : univ.filter (InBall a D) ⊆ (univ : Finset (Code r c D)).image (decode a) := by
    intro g hg
    obtain ⟨w,rfl,hw⟩ := (mem_filter.mp hg).2
    obtain ⟨v,hv,t,p,_⟩ := straighten a h w
    have l : v.length = w.length := by simpa using p.length_eq
    obtain ⟨z,e⟩ := encode a v hv (l.trans_le hw)
    exact mem_image.mpr ⟨z,mem_univ _,e.trans t⟩
  apply (card_le_card sub).trans
  apply card_image_le.trans
  rw [card_univ, Fintype.card_sigma]
  simp only [Fintype.card_prod, Sym.card_sym_eq_multichoose, Fintype.card_fun,
    Fintype.card_fin]
  exact (Fin.sum_univ_eq_sum_range (fun j => Nat.multichoose r j * c^j) _).le

end
end Globe462

open Globe462 OMA.S_mo_462618

theorem OMA.solution : type_of% @OMA.S_mo_462618.main := by
  refine ⟨fun _ _ _ => ⟨coversBound, fun _ => lower⟩,
    fun K _ _ _ _ _ _ a => algebra_bound K a, ?_⟩
  intro G _ _ r c a h
  refine ⟨?_, Globe462.count a h⟩
  intro w
  obtain ⟨v,hv,t,p,q⟩ := straighten a h w
  exact ⟨v,t,by simpa using p.length_eq,hv,p,q⟩
