import OMAStatements.S_mo_157615

/-! ## Subsets and the previous letter under appending -/

namespace Zig157
open Finset OMA.S_mo_157615
open scoped Classical
noncomputable section

variable {m n : ℕ}

abbrev Word (m n : ℕ) := Fin m → Fin n

def seen (w : Word m n) (t : ℕ) := (univ.filter (fun i => i.val < t)).image w

def previous (w : Word m n) (t : ℕ) :=
  if h : 0 < t ∧ t ≤ m then some (w ⟨t-1,by omega⟩) else none

def state (w : Word m n) (t : ℕ) : Register n := (seen w t,previous w t)

lemma seen_iff {w : Word m n} {t : ℕ} {x : Fin n} :
    x ∈ seen w t ↔ ∃ i, i.val < t ∧ w i = x := by
  simp [seen]

lemma previous_iff {w : Word m n} {t : ℕ} {x : Fin n} :
    previous w t = some x ↔ ∃ i, i.val+1=t ∧ w i=x := by
  unfold previous
  split
  · next h =>
      simp only [Option.some.injEq]
      constructor
      · intro u
        exact ⟨⟨t-1,by omega⟩,by simp; omega,u⟩
      · rintro ⟨i,a,b⟩
        exact (congrArg w (Fin.ext (show t-1=i.val by omega))).trans b
  · next h =>
      simp only [reduceCtorEq,false_iff,not_exists,not_and]
      intros
      omega

lemma tick (w : Word m n) (i : Fin m) :
    state w (i.val+1) = advance (state w i.val) (w i) := by
  apply Prod.ext
  · change seen w (i.val+1) = insert (w i) (seen w i.val)
    ext x
    rw [mem_insert,seen_iff,seen_iff]
    constructor
    · rintro ⟨j,a,rfl⟩
      rcases lt_or_eq_of_le (Nat.le_of_lt_succ a) with t|t
      · exact Or.inr ⟨j,t,rfl⟩
      · exact Or.inl (congrArg w (Fin.ext t))
    · rintro (rfl|⟨j,a,rfl⟩)
      · exact ⟨i,Nat.lt_succ_self _,rfl⟩
      · exact ⟨j,Nat.lt_succ_of_lt a,rfl⟩
  · exact previous_iff.mpr ⟨i,rfl,rfl⟩

def append (w : Word m n) (x : Fin n) : Word (m+1) n :=
  Fin.snoc (α:=fun _ => Fin n) w x

lemma append_old (w : Word m n) (x : Fin n) (i : Fin m) :
    append w x i.castSucc = w i := Fin.snoc_castSucc _ _ _

lemma append_end (w : Word m n) (x : Fin n) :
    append w x (Fin.last m) = x := Fin.snoc_last _ _

lemma unchanged (w : Word m n) (x : Fin n) (t : ℕ) (h : t ≤ m) :
    state (append w x) t = state w t := by
  apply Prod.ext
  · change seen (append w x) t = seen w t
    ext a
    rw [seen_iff,seen_iff]
    constructor
    · rintro ⟨i,u,b⟩
      let j : Fin m := ⟨i.val,by omega⟩
      exact ⟨j,u,(append_old w x j).symm.trans b⟩
    · rintro ⟨i,u,b⟩
      exact ⟨i.castSucc,u,(append_old w x i).trans b⟩
  · change previous (append w x) t = previous w t
    by_cases u : 0<t
    · let i : Fin m := ⟨t-1,by omega⟩
      exact (previous_iff.mpr ⟨i.castSucc,by simp [i]; omega,append_old w x i⟩).trans
        (previous_iff.mpr ⟨i,by simp [i];omega,rfl⟩).symm
    · simp [previous,u]

lemma finish_append (w : Word m n) (x : Fin n) :
    state (append w x) (m+1) = advance (state w m) x := by
  have h := tick (append w x) (Fin.last m)
  rw [Fin.val_last,append_end,unchanged _ _ m le_rfl] at h
  exact h

variable (s : Setoid (Fin n)) (U : Finset ℕ) (a : Bool) (d : Option Bool) (q : ℚ)

def localWeight (r : Register n) (x : Fin n) :=
  if ok s U a d r x then q ^ gap r x else 0

def weight (w : Word m n) := ∏ i : Fin m, localWeight s U a d q (state w i.val) (w i)

lemma append_weight (w : Word m n) (x : Fin n) :
    weight s U a d q (append w x) =
      weight s U a d q w * localWeight s U a d q (state w m) x := by
  unfold weight
  rw [Fin.prod_univ_castSucc]
  simp only [Fin.val_last,append_end,unchanged w x m le_rfl,Fin.val_castSucc,append_old]
  congr 1
  exact prod_congr rfl fun i _ => by rw [unchanged w x i.val i.isLt.le]

end
end Zig157

/-! ## Powering the transfer matrix -/

namespace Zig157
open Finset OMA.S_mo_157615
open scoped Classical
noncomputable section

variable {n : ℕ}
variable (s : Setoid (Fin n)) (U : Finset ℕ) (a : Bool) (d : Option Bool) (q : ℚ)

lemma act (r : Register n) (f : Register n → ℚ) :
    ∑ t, kernel s U a d q r t * f t =
      ∑ x, localWeight s U a d q r x * f (advance r x) := by
  simp only [kernel,Matrix.of_apply,sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  by_cases e : ok s U a d r x
  · simp [e,localWeight,ite_mul]
  · simp [e,localWeight]

lemma compose (m : ℕ) (f : Register n → ℚ) :
    ∑ r, (kernel s U a d q ^ (m+1)) (∅,none) r * f r =
      ∑ t, (kernel s U a d q ^ m) (∅,none) t *
        ∑ x, localWeight s U a d q t x * f (advance t x) := by
  simp only [pow_succ,Matrix.mul_apply,sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro t _
  rw [← act s U a d q t f,mul_sum]
  exact sum_congr rfl fun _ _ => mul_assoc _ _ _

lemma walk (m : ℕ) (f : Register n → ℚ) :
    ∑ r, (kernel s U a d q ^ m) (∅,none) r * f r =
      ∑ w : Word m n, weight s U a d q w * f (state w m) := by
  induction m generalizing f with
  | zero =>
    simp [weight,Word,state,seen,previous,Matrix.one_apply,ite_mul]
  | succ m ih =>
    rw [compose,ih]
    let e := Fin.snocEquiv (n:=m) (fun _ => Fin n)
    rw [← e.sum_comp (fun w => weight s U a d q w * f (state w (m+1))),
      Fintype.sum_prod_type]
    simp only [mul_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro x _
    apply sum_congr rfl
    intro w _
    change _ = weight s U a d q (append w x) * f (state (append w x) (m+1))
    rw [append_weight,finish_append,mul_assoc]

lemma word_sum :
    transfer s U a d q = ∑ w : Word n n, weight s U a d q w := by
  simpa [transfer] using walk s U a d q n (fun _ => 1)

end
end Zig157

/-! ## Eliminating repeated-letter walks and tracking inversions -/

namespace Zig157
open Finset OMA.S_mo_157615
open scoped Classical
noncomputable section

variable {n : ℕ} {s : Setoid (Fin n)} {U : Finset ℕ} {a : Bool} {d : Option Bool}

def Valid (s : Setoid (Fin n)) (U : Finset ℕ) (a : Bool) (d : Option Bool) (w : Word n n) :=
  ∀ i, ok s U a d (state w i.val) (w i)

lemma valid_inj {w : Word n n} (h : Valid s U a d w) : Function.Injective w := by
  intro i j e
  rcases lt_trichotomy i j with z|z|z
  · exact False.elim ((h j).1 (seen_iff.mpr ⟨i,z,e⟩))
  · exact z
  · exact False.elim ((h i).1 (seen_iff.mpr ⟨j,z,e.symm⟩))

lemma weight_zero {w : Word n n} (h : ¬ Valid s U a d w) (q : ℚ) :
    weight s U a d q w = 0 := by
  obtain ⟨i,t⟩ := not_forall.mp h
  exact prod_eq_zero (mem_univ i) (if_neg t)

lemma pre_size (p : Sym n) (i : Fin n) :
    (state p i.val).1.card = i.val := by
  change (seen p i.val).card = _
  rw [seen,card_image_of_injective _ p.injective]
  have e : univ.filter (fun j : Fin n => j.val < i.val) = Iio i := by
    ext j
    simp only [mem_filter,mem_univ,true_and,mem_Iio,Fin.lt_def]
  rw [e,Fin.card_Iio]

lemma in_seen (p : Sym n) (i y : Fin n) :
    y ∈ (state p i.val).1 ↔ p.symm y < i := by
  rw [state]
  change y ∈ seen p i.val ↔ _
  rw [seen_iff]
  constructor
  · rintro ⟨j,t,rfl⟩
    rw [Equiv.symm_apply_apply]
    exact t
  · intro h
    exact ⟨_,h,p.apply_symm_apply _⟩

lemma gap_count (p : Sym n) (i : Fin n) :
    gap (state p i.val) (p i) = (univ.filter (fun j => j < i ∧ p i < p j)).card := by
  symm
  unfold gap
  apply card_bij (fun j _ => p j)
  · intro j hj
    obtain ⟨_,l,t⟩ := mem_filter.mp hj
    exact mem_filter.mpr ⟨(in_seen _ _ _).mpr (by simpa using l),t⟩
  · exact fun _ _ _ _ e => p.injective e
  · intro y hy
    obtain ⟨u,v⟩ := mem_filter.mp hy
    exact ⟨p.symm y,mem_filter.mpr ⟨mem_univ _,(in_seen _ _ _).mp u,
      by simpa using v⟩,p.apply_symm_apply _⟩

lemma valid_weight {p : Sym n} (h : Valid s U a d p) (q : ℚ) :
    weight s U a d q p = q ^ invs p := by
  unfold weight invs
  rw [← prod_pow_eq_pow_sum]
  apply prod_congr rfl
  intro i _
  rw [localWeight,if_pos (h i),gap_count]

lemma permutation_sum (s : Setoid (Fin n)) (U : Finset ℕ) (a : Bool) (d : Option Bool) (q : ℚ) :
    transfer s U a d q = ∑ p : Sym n with Valid s U a d (p : Sym n), q ^ invs p := by
  rw [word_sum,← sum_filter_of_ne (p:=Valid s U a d)
    (fun w _ e => Classical.byContradiction fun h => e (weight_zero h q))]
  symm
  apply sum_bij (fun (p : Sym n) _ => (p : Word n n))
  · exact fun p t => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp t).2⟩
  · exact fun _ _ _ _ e => Equiv.ext (congrFun e)
  · intro w hw
    have h := (mem_filter.mp hw).2
    let p : Sym n := Equiv.ofBijective w (Finite.injective_iff_bijective.mp (valid_inj h))
    exact ⟨p,mem_filter.mpr ⟨mem_univ _,h⟩,rfl⟩
  · exact fun _ h => (valid_weight (mem_filter.mp h).2 q).symm

end
end Zig157

/-! ## The two descent tests and the cycle condition -/

namespace Zig157
open Finset OMA.S_mo_157615
open scoped Classical
noncomputable section

variable {n : ℕ} {s : Setoid (Fin n)} {U : Finset ℕ} {a : Bool} {d : Option Bool}

lemma fall (p : Sym n) {i j : Fin n} (h : i.val + 1 = j.val) :
    j.val ∈ desc p ↔ p j < p i := by
  constructor
  · intro z
    obtain ⟨k,l,t,u,r⟩ := (mem_filter.mp z).2
    have e : k=i := Fin.ext (by omega)
    have f : l=j := Fin.ext u
    simpa only [e,f] using r
  · intro z
    exact mem_filter.mpr ⟨mem_range.mpr j.isLt,i,j,h,rfl,z⟩

lemma zigzag (p : Sym n) (b : Bool) :
    desc p = cuts n b ↔
      ∀ i j : Fin n, i.val+1=j.val → (p j < p i ↔ j.val%2=b.toNat) := by
  constructor
  · intro t i j h
    rw [← fall p h,t,cuts,mem_filter,mem_range]
    exact ⟨fun u => u.2.2,fun r => ⟨j.isLt,by omega,r⟩⟩
  · intro t
    ext k
    constructor
    · intro z
      obtain ⟨i,j,h,rfl,u⟩ := (mem_filter.mp z).2
      exact mem_filter.mpr ⟨mem_range.mpr j.isLt,by omega,(t i j h).mp u⟩
    · intro z
      obtain ⟨v,x,y⟩ := mem_filter.mp z
      have e := mem_range.mp v
      let i : Fin n := ⟨k-1,by omega⟩
      let j : Fin n := ⟨k,e⟩
      have h : i.val+1=j.val := by simp [i,j]; omega
      exact (fall p h).mpr ((t i j h).mpr y)

lemma preserved (p : Sym n) :
    orbit p ≤ s ↔ ∀ i, s i (p i) := by
  refine Setoid.le_def.trans ⟨fun h i =>
    h ((Equiv.Perm.SameCycle.refl p i).apply_right),?_⟩
  intro f i j e
  obtain ⟨k,_,u⟩ := Equiv.Perm.SameCycle.exists_pow_eq' e
  rw [← u]
  clear u
  suffices ∀ l : ℕ, s i ((p^l) i) from this k
  intro l
  induction l with
  | zero => simp
  | succ l ih =>
    rw [pow_succ',Equiv.Perm.mul_apply]
    exact s.trans ih (f _)

lemma inv_before (p : Sym n) (i y : Fin n) (h : y.val+1=(p i).val) :
    y ∉ (state p i.val).1 ↔ p.symm (p i) < p.symm y := by
  have e : p.symm y ≠ i := by
    intro t
    have r := p.symm_apply_eq.mp t
    omega
  rw [in_seen,Equiv.symm_apply_apply]
  exact ⟨fun u => lt_of_le_of_ne (not_lt.mp u) (Ne.symm e),fun u => u.asymm⟩

lemma legal (p : Sym n) (v : a=true → ∀ k ∈ U, 0 < k ∧ k < n) :
    Valid s U a d p ↔ orbit p ≤ s ∧ desc p ⊆ U ∧
      (a=true → U ⊆ desc p) ∧ ∀ b, d=some b → desc p.symm = cuts n b := by
  constructor
  · intro w
    refine ⟨(preserved p).mpr (fun i => (w i).2.1 i (pre_size p i).symm),?_,?_,?_⟩
    · intro k hk
      obtain ⟨i,j,h,rfl,t⟩ := (mem_filter.mp hk).2
      have z := ((w j).2.2.1 (p i) (previous_iff.mpr ⟨i,h,rfl⟩)).1 t
      rwa [pre_size] at z
    · intro r k hk
      obtain ⟨x,y⟩ := v r k hk
      let i : Fin n := ⟨k-1,by omega⟩
      let j : Fin n := ⟨k,y⟩
      have h : i.val+1=j.val := by simp [i,j]; omega
      exact (fall p h).mpr (((w j).2.2.1 (p i)
        (previous_iff.mpr ⟨i,h,rfl⟩)).2 r (by rw [pre_size]; exact hk))
    · intro b t
      rw [zigzag]
      intro i j h
      let k := p.symm j
      have e : p k = j := p.apply_symm_apply _
      have z : i.val+1=(p k).val := by rw [e,h]
      have u := (inv_before p k i z).symm.trans ((w k).2.2.2 b t i z)
      rwa [e] at u
  · rintro ⟨u,x,y,z⟩ i
    refine ⟨by rw [in_seen,Equiv.symm_apply_apply]; exact lt_irrefl _,?_,?_,?_⟩
    · intro j h
      rw [pre_size] at h
      rw [Fin.ext h]
      exact (preserved p).mp u i
    · intro l h
      obtain ⟨j,t,rfl⟩ := previous_iff.mp h
      rw [pre_size,← fall p t]
      exact ⟨fun g => x g,fun e g => y e g⟩
    · intro b t j h
      exact (inv_before p i j h).trans ((zigzag _ _).mp (z b t) j (p i) h)

end
end Zig157

/-! ## Inversions on the two incidence algebras -/

namespace Zig157
open Finset OMA.S_mo_157615 IncidenceAlgebra
open scoped Classical
noncomputable section

variable {n : ℕ}

lemma upper_only (n : ℕ) (S : Finset ℕ) (q : ℚ) :
    transfer (n:=n) ⊤ S false none q = ∑ p : Sym n with desc p ⊆ S, q ^ invs p := by
  rw [permutation_sum]
  apply sum_congr _ fun _ _ => rfl
  ext p
  simp only [mem_filter,mem_univ,true_and,legal (s:=⊤) (a:=false) (d:=none) (U:=S) p (by simp)]
  simp

lemma preserving (s : Setoid (Fin n)) (b : Bool) (d : Option Bool) (q : ℚ) :
    transfer s (cuts n b) true d q =
      ∑ p : Sym n with Pattern p b d ∧ orbit p ≤ s, q ^ invs p := by
  rw [permutation_sum]
  apply sum_congr _ fun _ _ => rfl
  ext p
  have w : true = true → ∀ k ∈ cuts n b, 0 < k ∧ k < n :=
    fun _ k t => ⟨(mem_filter.mp t).2.1,mem_range.mp (mem_filter.mp t).1⟩
  simp only [mem_filter,mem_univ,true_and,legal p w,Pattern,subset_antisymm_iff,
    forall_const]
  tauto

lemma ordinary (n : ℕ) (q : ℚ) (b : Bool) (d : Option Bool) :
    (∑ p : Sym n with Pattern p b d, q ^ invs p) =
      transfer (n:=n) ⊤ (cuts n b) true d q := by
  rw [preserving]
  simp

lemma sum_fibers {I J : Type} [Fintype I] (A : Finset J)
    (f : I → J) (P : I → Prop) (g : I → ℚ) :
    (∑ x : I with P x ∧ f x ∈ A, g x) =
      ∑ y ∈ A, ∑ x : I with P x ∧ f x = y, g x := by
  simp only [sum_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  by_cases t : P x
  · simp [t]
  · simp [t]

lemma identity_value (n : ℕ) (q : ℚ) :
    graded (1 : Sym n) q = ∑ p : Sym n with Pattern p true none, q ^ invs p := by
  let f (S : Finset ℕ) := ∑ p : Sym n with desc p = S, q ^ invs p
  let g (S : Finset ℕ) := transfer (n:=n) ⊤ S false none q
  have h (S : Finset ℕ) : g S = ∑ A ∈ Iic S, f A := by
    simpa [f,g,upper_only] using
      sum_fibers (Iic S) (desc (n:=n)) (fun _ => True) (fun p => q ^ invs p)
  have c (S : Finset ℕ) : conjugators S (1 : Sym n) = Fintype.card (Sym n) := by
    simp [conjugators,Young]
  have e := moebius_inversion_bot f g h (cuts n true)
  simpa [Pattern,graded,c,f,g] using e.symm

local instance (n : ℕ) : Fintype (Setoid (Fin n)) := partitionType n
local instance (n : ℕ) : LocallyFiniteOrder (Setoid (Fin n)) := Fintype.toLocallyFiniteOrder

lemma prescribed (n : ℕ) (q : ℚ) (b : Bool) (d : Option Bool) (L : ℕ → ℕ) :
    (∑ p : Sym n with Pattern p b d ∧ profile (orbit p) = L, q ^ invs p) =
      typeSum n b d q L := by
  let f (s : Setoid (Fin n)) :=
    ∑ p : Sym n with Pattern p b d ∧ orbit p = s, q ^ invs p
  let g (s : Setoid (Fin n)) := transfer s (cuts n b) true d q
  have h (s : Setoid (Fin n)) : g s = ∑ t ∈ Iic s, f t := by
    simpa [f,g,preserving] using
      sum_fibers (Iic s) orbit (fun p => Pattern p b d) (fun p => q ^ invs p)
  let A := univ.filter (fun s : Setoid (Fin n) => profile s = L)
  have e := sum_fibers A orbit (fun p => Pattern p b d) (fun p => q ^ invs p)
  have j : (∑ p : Sym n with Pattern p b d ∧ profile (orbit p) = L, q ^ invs p) =
      ∑ s ∈ A, f s := by simpa [A,f] using e
  rw [j]
  exact sum_congr rfl fun s _ => moebius_inversion_bot f g h s

end
end Zig157

/-! ## Sorting within blocks of consecutive positions -/

namespace Zig157
open Finset OMA.S_mo_157615
open scoped Classical
noncomputable section

variable {n : ℕ} {x y p : Sym n} {S : Finset ℕ}

lemma young_one (n : ℕ) (S : Finset ℕ) : Young S (1 : Sym n) :=
  fun _ _ _ => Iff.rfl

lemma young_mul (a : Young S x) (b : Young S y) : Young S (x*y) :=
  fun t ht i => (a t ht _).trans (b t ht i)

lemma young_inv (a : Young S x) : Young S x⁻¹ := by
  intro t ht i
  simpa using (a t ht (x⁻¹ i)).symm

lemma young_swap {i j : Fin n} (a : i.val+1=j.val) (b : j.val ∉ S) :
    Young S (Equiv.swap i j) := by
  intro t u x
  have v : j.val ≠ t := fun e => b (e.symm ▸ u)
  rw [Equiv.swap_apply_def]
  split_ifs <;> subst_vars <;> omega

lemma increases (h : desc p ⊆ S) {i j : Fin n}
    (u : i < j) (b : ∀ t ∈ S, i.val < t → j.val < t) : p i < p j := by
  cases n
  · exact Fin.elim0 i
  induction j using Fin.induction with
  | zero => exact False.elim (not_lt_of_ge (Fin.zero_le _) u)
  | succ j ih =>
    have e : j.succ.val ∉ S := fun a => (lt_irrefl _) (b _ a u)
    have t : p j.castSucc < p j.succ := by
      apply lt_of_le_of_ne _ (p.injective.ne Fin.castSucc_lt_succ.ne)
      exact not_lt.mp (fun q => e (h ((fall p (i:=j.castSucc) (j:=j.succ) rfl).mpr q)))
    rcases lt_or_eq_of_le (show i ≤ j.castSucc from Nat.le_of_lt_succ u) with d|d
    · exact (ih d (fun v a c => Nat.lt_of_succ_lt (b v a c))).trans t
    · rw [d]
      exact t

lemma right_fixed (h : desc p ⊆ S) (u : Young S x) (e : desc (p*x) ⊆ S) : x=1 := by
  have t : StrictMono x := by
    intro i j a
    by_contra! v
    have k := lt_of_le_of_ne v (x.injective.ne a.ne.symm)
    have c : p (x j) < p (x i) := by
      apply increases h k
      intro r hr z
      exact (u r hr i).mpr (Nat.lt_of_le_of_lt a.le ((u r hr j).mp z))
    have w : p (x i) < p (x j) := by
      apply increases e a
      intro r hr z
      exact (u r hr j).mp (Nat.lt_of_le_of_lt k.le ((u r hr i).mpr z))
    exact c.asymm w
  exact Equiv.ext fun i => (t.le_id i).antisymm (t.id_le i)

def energy (p : Sym n) := ∑ i : Fin n, (i.val:ℤ) * (p i).val

lemma improve {i j : Fin n} (t : i < j) (z : p j < p i) :
    energy p < energy (p * Equiv.swap i j) := by
  let w (u : Fin n) := (u.val:ℤ) * (p ((Equiv.swap i j) u)).val - (u.val:ℤ) * (p u).val
  have h : ∑ u, w u = ∑ u ∈ ({i,j} : Finset (Fin n)), w u := by
    symm
    apply sum_subset (subset_univ _)
    intro a _ ha
    simp only [mem_insert,mem_singleton,not_or] at ha
    simp [w,Equiv.swap_apply_of_ne_of_ne ha.1 ha.2]
  have r : energy (p * Equiv.swap i j) - energy p = ∑ u, w u := by
    simp only [energy,w,Equiv.Perm.mul_apply,sum_sub_distrib]
  apply sub_pos.mp
  rw [r,h,sum_pair t.ne]
  simp only [w,Equiv.swap_apply_left,Equiv.swap_apply_right]
  have x : (0:ℤ) < j.val - (i.val:ℤ) := by omega
  have y : (0:ℤ) < (p i).val - ((p j).val:ℤ) := by omega
  nlinarith [mul_pos x y]

lemma decompose (p : Sym n) (S : Finset ℕ) :
    ∃ u v : Sym n, desc u ⊆ S ∧ Young S v ∧ u*v = p := by
  let A := univ.filter (Young (n:=n) S)
  have nonempty : A.Nonempty := ⟨1,mem_filter.mpr ⟨mem_univ _,young_one n S⟩⟩
  obtain ⟨x,hx,z⟩ := exists_max_image A (fun x => energy (p*x)) nonempty
  have u : Young S x := (mem_filter.mp hx).2
  refine ⟨p*x,x⁻¹,?_,young_inv u,by group⟩
  intro t ht
  obtain ⟨i,j,b,rfl,c⟩ := (mem_filter.mp ht).2
  by_contra h
  have v := z (x * Equiv.swap i j)
    (mem_filter.mpr ⟨mem_univ _,young_mul u (young_swap b h)⟩)
  rw [← mul_assoc] at v
  exact (improve (by omega) c).not_ge v

end
end Zig157

/-! ## Parabolic factorization and the class function -/

namespace Zig157
open Finset OMA.S_mo_157615
open scoped Classical
noncomputable section

variable {n : ℕ}

def reps (n : ℕ) (S : Finset ℕ) := univ.filter (fun p : Sym n => desc p ⊆ S)
def subgroup (n : ℕ) (S : Finset ℕ) := univ.filter (Young (n:=n) S)

lemma sizes (n : ℕ) (S : Finset ℕ) :
    (reps n S).card * (subgroup n S).card = Fintype.card (Sym n) := by
  let f (t : ↥(reps n S) × ↥(subgroup n S)) : Sym n := t.1.val * t.2.val
  have z : Function.Bijective f := by
    constructor
    · rintro ⟨⟨p,hp⟩,⟨x,hx⟩⟩ ⟨⟨q,hq⟩,⟨y,hy⟩⟩ h
      change p*x = q*y at h
      have e : p * (x*y⁻¹) = q := by rw [← mul_assoc,h]; group
      have k : x*y⁻¹ = 1 := right_fixed ((mem_filter.mp hp).2)
        (young_mul ((mem_filter.mp hx).2) (young_inv (mem_filter.mp hy).2))
        (by rw [e]; exact (mem_filter.mp hq).2)
      have u : x = y := mul_inv_eq_one.mp k
      rw [k,mul_one] at e
      subst q y
      rfl
    · intro p
      obtain ⟨u,v,a,b,c⟩ := decompose p S
      exact ⟨(⟨u,mem_filter.mpr ⟨mem_univ _,a⟩⟩,⟨v,mem_filter.mpr ⟨mem_univ _,b⟩⟩),c⟩
  simpa using Fintype.card_congr (Equiv.ofBijective _ z)

lemma ratio (p : Sym n) (S : Finset ℕ) :
    ((conjugators S p:ℚ) / Fintype.card (Sym n)) * transfer (n:=n) ⊤ S false none 1 =
      (conjugators S p:ℚ) / (subgroup n S).card := by
  have w : transfer (n:=n) ⊤ S false none 1 = (reps n S).card := by
    rw [upper_only]
    simp [reps]
  have u : (Fintype.card (Sym n):ℚ) ≠ 0 := by positivity
  have v : ((subgroup n S).card:ℚ) ≠ 0 := by
    have k : (subgroup n S).Nonempty :=
      ⟨1,mem_filter.mpr ⟨mem_univ _,young_one _ _⟩⟩
    exact_mod_cast (card_pos.mpr k).ne'
  have z : (Fintype.card (Sym n):ℚ) =
      (reps n S).card * ((subgroup n S).card:ℚ) := by exact_mod_cast (sizes n S).symm
  rw [w]
  field_simp
  rw [z,mul_assoc]

lemma graded_one (p : Sym n) : graded p 1 = foulkes p := by
  exact sum_congr rfl fun _ _ => congrArg (_ * ·) (ratio p _)

lemma same_conjugators (S : Finset ℕ) (p g : Sym n) :
    conjugators S (g * p * g⁻¹) = conjugators S p := by
  symm
  unfold conjugators
  refine card_bij (fun h _ => g*h) ?_ ?_ ?_
  · intro h u
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    rw [show (g*h)⁻¹ * (g*p*g⁻¹) * (g*h) = h⁻¹*p*h by group]
    exact (mem_filter.mp u).2
  · exact fun _ _ _ _ e => mul_left_cancel e
  · intro h u
    refine ⟨g⁻¹*h,mem_filter.mpr ⟨mem_univ _,?_⟩,by group⟩
    rw [show (g⁻¹*h)⁻¹*p*(g⁻¹*h) = h⁻¹*(g*p*g⁻¹)*h by group]
    exact (mem_filter.mp u).2

lemma class_function (q : ℚ) (p g : Sym n) : graded (g * p * g⁻¹) q = graded p q := by
  simp only [graded,same_conjugators]

end
end Zig157

open Zig157

theorem OMA.solution : type_of% @OMA.S_mo_157615.main := by
  intro n q
  exact ⟨ordinary n q,prescribed n q,class_function q,graded_one,identity_value n q⟩
