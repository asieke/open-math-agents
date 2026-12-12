import OMAStatements.S_mo_412573

/-!
An arch starts a fresh region. A flat step increments the count for the
current region. This gives a family of equations for the generating series
with an initial count k. Substituting the shifted moment series into all the
equations at once gives an error recurrence divisible by X, at every k.
-/

namespace Region412

open OMA.S_mo_412573 OMA.S_mo_412573.Walk Finset PowerSeries

lemma enough {n : ℕ} {p : Walk} (h : len p ≤ n) : p ∈ bounded n := by
  induction n generalizing p with
  | zero => cases p <;> simp_all [len,bounded]
  | succ n ih =>
    cases p with
    | nil => simp [bounded]
    | flat q =>
      simp only [len,Nat.add_le_add_iff_right] at h
      exact mem_insert_of_mem (mem_union_left _ (mem_image_of_mem flat (ih h)))
    | arch p q =>
      simp only [len] at h
      have hp : p ∈ bounded n := ih (by omega)
      have hq : q ∈ bounded n := ih (by omega)
      exact mem_insert_of_mem (mem_union_right _
        (mem_image.mpr ⟨(p,q),mem_product.mpr ⟨hp,hq⟩,rfl⟩))

lemma path_iff (n : ℕ) (p : Walk) : p ∈ paths n ↔ len p = n :=
  ⟨fun h => (mem_filter.mp h).2,fun h => mem_filter.mpr ⟨enough h.le,h⟩⟩

lemma parts_data (p : Walk) (k : ℕ) :
    (∀ j ∈ parts k p, 0 < j) ∧ (parts k p).sum = len p + k + 1 ∧
      (parts k p).length = ups p + 1 := by
  induction p generalizing k with
  | nil => simp [parts,ups,len]
  | flat q ih =>
    obtain ⟨ha,hb,hc⟩ := ih (k+1)
    exact ⟨ha,by rw [parts,len,hb]; omega,hc⟩
  | arch p q ih jh =>
    obtain ⟨ha,hb,hc⟩ := ih 0
    obtain ⟨hd,he,hf⟩ := jh k
    refine ⟨?_,?_,?_⟩
    · intro j hj
      exact (List.mem_append.mp hj).elim (ha j) (hd j)
    · rw [parts,List.sum_append,hb,he,len]
      omega
    · rw [parts,List.length_append,hc,hf,ups]
      omega

lemma swap_nil_iff (p : Walk) : swap p = nil ↔ p = nil := by
  cases p with
  | arch p q => by_cases h : p = nil <;> simp [swap,h]
  | _ => simp [swap]

lemma transport (p : Walk) :
    swap (swap p) = p ∧ len (swap p) = len p ∧ ups (swap p) + peaks p = len p := by
  induction p with
  | nil => simp [swap,ups,peaks,len]
  | flat q ih =>
    obtain ⟨ha,hb,hc⟩ := ih
    simp only [swap,if_true,ha,len,ups,peaks,hb]
    simp
    omega
  | arch p q ih jh =>
    obtain ⟨ha,hb,hc⟩ := ih
    obtain ⟨hd,he,hf⟩ := jh
    by_cases hp : p = nil
    · subst p
      simp [swap,len,ups,peaks,hd,he]
      omega
    · have hn := (swap_nil_iff p).not.mpr hp
      simp only [swap,if_neg hp,if_neg hn,ha,hd,ups,peaks,len,hb,he]
      simp
      omega

set_option maxRecDepth 3000 in
lemma examples (f : Walk → Walk) (h : f = id ∨ f = swap) :
    ((paths 3).filter fun p => parts 0 (f p) = [2, 2]).card = 2 ∧
    ((paths 3).filter fun p => parts 0 (f p) = [1, 3] ∨
      parts 0 (f p) = [3, 1]).card = 4 := by
  rcases h with rfl|rfl <;> decide

end Region412

namespace Region412
open OMA.S_mo_412573 OMA.S_mo_412573.Walk Finset PowerSeries

def arches (ij : ℕ × ℕ) : Finset Walk :=
  (paths ij.1 ×ˢ paths ij.2).image fun a => arch a.1 a.2

lemma arch_mem (ij : ℕ × ℕ) (p q : Walk) :
    arch p q ∈ arches ij ↔ len p = ij.1 ∧ len q = ij.2 := by
  simp [arches,path_iff]

lemma uniqueIndex {ij : ℕ × ℕ} {p : Walk} (h : p ∈ arches ij) :
    ∃ a b, p = arch a b ∧ ij = (len a, len b) := by
  obtain ⟨⟨a,b⟩,hm,rfl⟩ := mem_image.mp h
  obtain ⟨ha,hb⟩ := mem_product.mp hm
  exact ⟨a,b,rfl,Prod.ext ((path_iff _ _).mp ha).symm ((path_iff _ _).mp hb).symm⟩

lemma decomp (n : ℕ) :
    paths (n+1) = (paths n).image flat ∪ (antidiagonal n).biUnion arches := by
  ext p
  rw [path_iff,mem_union,mem_image,mem_biUnion]
  cases p with
  | nil =>
    simp [len,arches]
  | flat q =>
    simp [len,arches,path_iff]
  | arch p q =>
    simp only [len,Nat.add_right_cancel_iff,reduceCtorEq,and_false,exists_false,false_or,
      arch_mem,Finset.HasAntidiagonal.mem_antidiagonal]
    exact ⟨fun h => ⟨(len p,len q),h,rfl,rfl⟩,
      fun ⟨_,h,hp,hq⟩ => by rw [hp,hq,h]⟩

lemma disj (n : ℕ) : Disjoint ((paths n).image flat) ((antidiagonal n).biUnion arches) := by
  rw [disjoint_left]
  intro p hf ha
  obtain ⟨q,_,rfl⟩ := mem_image.mp hf
  obtain ⟨_,_,ha⟩ := mem_biUnion.mp ha
  obtain ⟨_,_,he,_⟩ := uniqueIndex ha
  cases he

lemma disjArches (n : ℕ) :
    (↑(antidiagonal n) : Set (ℕ × ℕ)).PairwiseDisjoint arches := by
  intro i _ j _ hne
  rw [Function.onFun, disjoint_left]
  intro p hp hq
  obtain ⟨a,b,rfl,rfl⟩ := uniqueIndex hp
  obtain ⟨ha,hb⟩ := (arch_mem j a b).mp hq
  exact hne (Prod.ext ha hb)

variable {R : Type} [CommRing R]

def w (m : ℕ → R) (k : ℕ) (p : Walk) : R :=
  (-1) ^ ups p * ((parts k p).map m).prod

lemma w_arch (m : ℕ → R) (k : ℕ) (p q : Walk) :
    w m k (arch p q) = -(w m 0 p * w m k q) := by
  simp only [w,ups,parts,List.map_append,List.prod_append,pow_succ,pow_add]
  ring

noncomputable def S (m : ℕ → R) (k : ℕ) : PowerSeries R :=
  PowerSeries.mk fun n => ∑ p ∈ paths n, w m k p

lemma coeffS (m : ℕ → R) (k n : ℕ) :
    coeff n (S m k) = ∑ p ∈ paths n, w m k p := coeff_mk _ _

lemma sumArch (m : ℕ → R) (k : ℕ) (ij : ℕ × ℕ) :
    ∑ p ∈ arches ij, w m k p =
      -(coeff ij.1 (S m 0) * coeff ij.2 (S m k)) := by
  have hin : Function.Injective (fun a : Walk × Walk => arch a.1 a.2) := by
    intro a b h
    exact Prod.ext (arch.inj h).1 (arch.inj h).2
  rw [arches,sum_image hin.injOn,sum_product,coeffS,coeffS,sum_mul]
  simp only [w_arch,sum_neg_distrib,mul_sum]

lemma recur (m : ℕ → R) (k : ℕ) :
    K m id * S m k = C (m (k+1)) + X * S m (k+1) := by
  change (1 + X * S m 0) * S m k = _
  rw [add_mul,one_mul,mul_assoc]
  ext n
  cases n with
  | zero =>
    simp only [map_add,coeff_C,if_true,coeff_zero_eq_constantCoeff,map_mul,
      constantCoeff_X,zero_mul,add_zero]
    rw [← coeff_zero_eq_constantCoeff,coeffS]
    rw [show paths 0 = {nil} by decide]
    simp [w,parts,ups]
  | succ n =>
    rw [map_add,map_add,coeff_succ_X_mul,coeff_succ_X_mul,coeff_C,if_neg (by omega),
      zero_add,coeff_mul,coeffS,decomp,sum_union (disj n),sum_biUnion (disjArches n),
      sum_image (show Function.Injective flat from fun _ _ => flat.inj).injOn]
    simp only [sumArch,sum_neg_distrib]
    rw [add_assoc,neg_add_cancel,add_zero,coeffS]
    rfl

end Region412

namespace Region412
open OMA.S_mo_412573 OMA.S_mo_412573.Walk Finset PowerSeries

variable {R : Type} [CommRing R] (m : ℕ → R)

noncomputable def T (k : ℕ) : PowerSeries R :=
  PowerSeries.mk fun n => m (n+k+1)

lemma tail (k : ℕ) : T m k = C (m (k+1)) + X * T m (k+1) := by
  ext n
  rw [map_add,coeff_C]
  cases n with
  | zero =>
    rw [if_pos rfl]
    have h : coeff 0 (X * T m (k+1)) = 0 := by
      simp [coeff_zero_eq_constantCoeff]
    rw [h,add_zero,T,coeff_mk,zero_add]
  | succ n =>
    rw [if_neg (by omega),zero_add,coeff_succ_X_mul,T,T,coeff_mk,coeff_mk]
    congr 1
    omega

noncomputable def L (k : ℕ) : PowerSeries R :=
  (S m k).subst ((X : PowerSeries R) * M m)

noncomputable def err (k : ℕ) : PowerSeries R :=
  M m * L m k - T m k

lemma subrec (k : ℕ) :
    (K m id).subst ((X : PowerSeries R) * M m) * L m k =
      C (m (k+1)) + X * M m * L m (k+1) := by
  have h : HasSubst (X * M m) :=
    HasSubst.of_constantCoeff_zero (show constantCoeff (X * M m) = 0 by simp)
  have eq := congrArg (fun f : PowerSeries R => f.subst ((X : PowerSeries R) * M m))
    (recur m k)
  rw [subst_mul h,subst_add h,subst_C,subst_mul h,subst_X (R:=R) h] at eq
  exact eq

lemma deviation : (K m id).subst ((X : PowerSeries R) * M m) =
    M m + X * err m 0 := by
  have h : HasSubst (X * M m) :=
    HasSubst.of_constantCoeff_zero (show constantCoeff (X * M m) = 0 by simp)
  rw [show K m id = C (1 : R) + X * S m 0 by rw [map_one]; rfl]
  change (C (1 : R) + X * S m 0).subst ((X : PowerSeries R) * M m) = _
  rw [subst_add h,subst_mul h,subst_X (R:=R) h,subst_C,map_one]
  change 1 + X * M m * L m 0 = M m + X * (M m * L m 0 - T m 0)
  change 1 + X * M m * L m 0 = 1 + X * T m 0 + X * (M m * L m 0 - T m 0)
  ring

lemma err_rec (k : ℕ) : err m k = X * (err m (k+1) - err m 0 * L m k) := by
  have eq := subrec m k
  rw [deviation m] at eq
  change M m * L m k - T m k = X *
    ((M m * L m (k+1) - T m (k+1)) - err m 0 * L m k)
  rw [tail m k]
  linear_combination eq

lemma err_vanish (n k : ℕ) : coeff n (err m k) = 0 := by
  induction n using Nat.strong_induction_on generalizing k with
  | h n ih =>
    rw [err_rec m k]
    cases n with
    | zero => simp [coeff_zero_eq_constantCoeff]
    | succ n =>
      rw [coeff_succ_X_mul,map_sub,ih n (by omega),coeff_mul]
      apply sub_eq_zero.mpr
      symm
      apply sum_eq_zero
      intro ij hij
      have := Finset.HasAntidiagonal.mem_antidiagonal.mp hij
      rw [ih ij.1 (by omega),zero_mul]

lemma transform : (K m id).subst ((X : PowerSeries R) * M m) = M m := by
  have h : err m 0 = 0 := by
    ext n
    rw [err_vanish,map_zero]
  rw [deviation m,h,mul_zero,add_zero]

lemma inverse :
    ∃ O : PowerSeries R, constantCoeff O = 0 ∧
      ((X : PowerSeries R) * M m).subst O = X ∧
      O.subst ((X : PowerSeries R) * M m) = X ∧ O * K m id = X := by
  let P : PowerSeries R := X * M m
  have hc : constantCoeff P = 0 := by simp [P]
  have hu : IsUnit (coeff 1 P) := by
    have e : coeff 1 P = 1 := by
      rw [show P = X * M m from rfl,coeff_succ_X_mul]
      simp [coeff_zero_eq_constantCoeff,M]
    rw [e]
    exact isUnit_one
  let O := P.substInvOfIsUnit hu
  have ho : constantCoeff O = 0 := constantCoeff_substInvOfIsUnit P hu
  have hr : P.subst O = X := subst_substInvOfIsUnit_right P hc hu
  refine ⟨O,ho,hr,subst_substInvOfIsUnit_left P hc hu,?_⟩
  have ha := HasSubst.of_constantCoeff_zero ho
  have he := subst_comp_subst_apply (HasSubst.of_constantCoeff_zero hc) ha (K m id)
  rw [hr,X_subst,transform m] at he
  change ((X : PowerSeries R) * M m).subst O = X at hr
  rw [subst_mul ha,subst_X (R:=R) ha] at hr
  rw [he] at hr
  exact hr

lemma compareModels : K m id = K m swap := by
  let e : Walk ≃ Walk := ⟨swap,swap,fun p => (transport p).1,fun p => (transport p).1⟩
  have hs : ∀ n, ∑ p ∈ paths n, weight m (id p) =
      ∑ p ∈ paths n, weight m (swap p) := by
    intro n
    refine sum_equiv e (fun p => ?_) (fun p _ => ?_)
    · rw [path_iff,path_iff,show len (e p) = len p from (transport p).2.1]
    · exact congrArg (weight m) (transport p).1.symm
  simp only [K,hs]

end Region412

open OMA.S_mo_412573 Region412

theorem OMA.solution : type_of% @OMA.S_mo_412573.main := by
  refine ⟨path_iff,fun p => ?_,examples,fun A _ m =>
    ⟨compareModels m,transform m,inverse m⟩⟩
  obtain ⟨hs,hl,hu⟩ := transport p
  obtain ⟨hpos,hsum,hup⟩ := parts_data p 0
  have hp := (parts_data (swap p) 0).2.2
  exact ⟨hs,hl,hpos,hsum,hup,by omega⟩
