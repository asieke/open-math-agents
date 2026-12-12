import OMAStatements.S_mo_412593

/-! ## Removing the centralizer factor -/

namespace Frob413
open OMA.S_mo_412593 Finset
open scoped Classical
noncomputable section

variable {P : Type} [PartialOrder P] [Fintype P] (p : Primary P)

variable {K : Type} [Group K] [Fintype K]

omit [Fintype K] in
lemma commutant (s x h : K) :
    x⁻¹ * s * x = h⁻¹ * s * h ↔ s * (x*h⁻¹) = (x*h⁻¹) * s := by
  constructor
  · intro e
    calc
      _ = x * (x⁻¹ * s * x) * h⁻¹ := by group
      _ = _ := by rw [e]; group
  · intro e
    calc
      _ = x⁻¹ * (s * (x*h⁻¹)) * h := by group
      _ = _ := by rw [e]; group

lemma mass (s : K) (f : K → ℤ) :
    ∑ h, f (h⁻¹*s*h) = (central s).card * ∑ t ∈ orbit s, f t := by
  let c : K → K := fun h => h⁻¹ * s * h
  have maps : ∀ h ∈ univ, c h ∈ orbit s := fun _ hh => mem_image_of_mem _ hh
  rw [← sum_fiberwise_of_maps_to maps, mul_sum]
  apply sum_congr rfl
  intro t ht
  obtain ⟨h,_,rfl⟩ := mem_image.mp ht
  rw [← nsmul_eq_mul, ← sum_const]
  refine sum_bij' (fun x _ => x*h⁻¹) (fun y _ => y*h) ?_ ?_ ?_ ?_ ?_
  · intro x hx
    exact mem_filter.mpr ⟨mem_univ _,(commutant s x h).mp (mem_filter.mp hx).2⟩
  · intro y hy
    refine mem_filter.mpr ⟨mem_univ _,(commutant s (y*h) h).mpr ?_⟩
    rw [mul_inv_cancel_right]
    exact (mem_filter.mp hy).2
  · intro x _
    exact inv_mul_cancel_right x h
  · intro y _
    exact mul_inv_cancel_right y h
  · intro x hx
    exact congrArg f (mem_filter.mp hx).2

end
end Frob413

/-! ## Pascal cancellation and the regular Green weight -/

namespace Frob413
open OMA.S_mo_412593 Finset
open scoped Classical
noncomputable section

variable {P : Type} [PartialOrder P] [Fintype P] (p : Primary P)

def mu (Q : ℤ) : ℕ → ℤ
  | 0 => 1
  | k+1 => -(Q^k) * mu Q k

lemma scale (Q c : ℤ) (n : ℕ) (f : ℕ → ℤ) :
    gaussian Q n (fun k => c * f k) = c * gaussian Q n f := by
  induction n generalizing f with
  | zero => simp [gaussian]
  | succ n ih =>
    rw [gaussian,gaussian,← ih]
    congr 1
    funext k
    ring

lemma zero (Q : ℤ) (n : ℕ) : gaussian Q n (fun _ => 0) = 0 := by
  simpa using scale Q 0 n (fun _ => 1)

lemma mobius_sum (Q : ℤ) (n : ℕ) :
    gaussian Q n (mu Q) = if n = 0 then 1 else 0 := by
  cases n with
  | zero => simp [gaussian,mu]
  | succ n =>
    rw [gaussian, if_neg (Nat.succ_ne_zero n), ← zero Q n]
    congr 1
    funext k
    rw [mu]
    ring

lemma shift (Q : ℤ) (n : ℕ) (a : ℤ) :
    gaussian Q n (fun k => a^k * mu Q k) = ∏ i ∈ range n, (1-a*Q^i) := by
  induction n generalizing a with
  | zero => simp [gaussian,mu]
  | succ n ih =>
    rw [gaussian, prod_range_succ']
    simp only [pow_zero,mul_one]
    rw [show (fun i => 1 - a * Q ^ (i + 1)) = (fun i : ℕ => 1 - (a*Q) * Q^i) by
      funext i; ring]
    rw [← ih,mul_comm _ (1-a),← scale]
    congr 1
    funext k
    rw [mu,mul_pow]
    ring

lemma weighted_sum (Q c : ℤ) (n : ℕ) :
    gaussian Q (n+1) (fun k => (c - k) * mu Q k) = factor Q (n+1) := by
  rw [gaussian]
  have h : factor Q (n+1) = gaussian Q n (fun k => Q^k * mu Q k) := by
    rw [shift,factor,Nat.add_sub_cancel]
    simp [pow_succ']
  rw [h]
  congr 1
  funext k
  rw [mu]
  push_cast
  ring

end
end Frob413

/-! ## Möbius inversion in one primary lattice -/

namespace Frob413
open OMA.S_mo_412593 Finset
open scoped Classical
noncomputable section

variable {P : Type} [PartialOrder P] [Fintype P] (p : Primary P)

def Z (P : Type) [PartialOrder P] : Matrix P P ℤ := Matrix.of fun x y =>
  if x ≤ y then 1 else 0

def R : Matrix P P ℤ := Matrix.of fun x y =>
  if x ≤ y then (p.r y : ℤ) - p.r x else 0

def U : Matrix P P ℤ := Matrix.of fun x y =>
  if x ≤ y ∧ p.rad x y = x then mu p.Q (p.r y - p.r x) else 0

def W : Matrix P P ℤ := Matrix.of (single p)

lemma test (x z y : P) (hx : x ≤ y) :
    (x ≤ z ∧ z ≤ y ∧ p.rad z y = z) ↔ p.rad x y ≤ z ∧ z ≤ y := by
  constructor
  · rintro ⟨a,b,c⟩
    exact ⟨(p.threshold _ _ _ a b).mpr c,b⟩
  · rintro ⟨a,b⟩
    have e := (p.lo _ _ hx).trans a
    exact ⟨e,b,(p.threshold _ _ _ e b).mp a⟩

lemma prod_apply (x y : P) (f : ℕ → ℤ) :
    (∑ z, (if x ≤ z then f (p.r y - p.r z) else 0) * U p z y) =
    if x ≤ y then gaussian p.Q (p.r y - p.r (p.rad x y))
      (fun k => f k * mu p.Q k) else 0 := by
  split
  next h =>
    rw [← p.geometry x y h]
    refine sum_congr rfl fun z _ => ?_
    simp only [U,Matrix.of_apply,ite_mul,zero_mul,mul_ite,mul_zero,
      ← ite_and]
    simp only [and_comm.trans (test p x z y h)]
  next h =>
    apply sum_eq_zero
    intro z _
    simp only [U,Matrix.of_apply,ite_mul,zero_mul,mul_ite,mul_zero,← ite_and]
    exact if_neg (fun e => h (e.2.trans e.1.1))

lemma deg_zero (x y : P) (h : x ≤ y) :
    (p.r y - p.r (p.rad x y) = 0) ↔ x = y := by
  constructor
  · intro z
    by_contra ne
    have lt := p.strict (p.proper _ _ (lt_of_le_of_ne h ne))
    omega
  · intro e
    subst y
    exact Nat.sub_eq_zero_of_le (p.strict.monotone (p.lo _ _ h))

lemma inverse : Z P * U p = 1 := by
  ext x y
  rw [Matrix.mul_apply,Matrix.one_apply]
  have h := prod_apply p x y (fun _ => 1)
  simp only [one_mul,mobius_sum] at h
  simp only [Z,Matrix.of_apply]
  rw [h]
  by_cases e : x ≤ y
  · simp [e,deg_zero p x y e]
  · simp [e,show x ≠ y by exact fun w => e w.le]

lemma decomposition : R p * U p = W p := by
  ext x y
  rw [Matrix.mul_apply]
  let c := (p.r y : ℤ) - p.r x
  let f := fun k : ℕ => c - k
  have eq : ∑ z, R p x z * U p z y =
      ∑ z, (if x ≤ z then f (p.r y - p.r z) else 0) * U p z y := by
    refine sum_congr rfl fun z _ => ?_
    by_cases h : z ≤ y
    · have e : f (p.r y - p.r z) = (p.r z : ℤ) - p.r x := by
        unfold f c
        rw [Nat.cast_sub (p.strict.monotone h)]
        ring
      rw [e]
      rfl
    · simp [U,h]
  rw [eq,prod_apply]
  change _ = single p x y
  unfold single
  by_cases h : x < y
  · rw [if_pos h.le,if_pos h]
    obtain ⟨k,e⟩ := Nat.exists_eq_succ_of_ne_zero (mt (deg_zero p x y h.le).mp h.ne)
    rw [e]
    exact weighted_sum _ _ _
  · rw [if_neg h]
    split
    next e =>
      have xy := e.eq_or_lt.resolve_right h
      have he := (deg_zero p x y e).mpr xy
      rw [he]
      simp [gaussian,f,c,xy]
    next => rfl

lemma sum_primary (x y : P) :
    ∑ z, (if z ≤ y then single p x z else 0) =
      if x ≤ y then (p.r y : ℤ) - p.r x else 0 := by
  have e : W p * Z P = R p := by
    rw [← decomposition,Matrix.mul_assoc,mul_eq_one_comm.mp (inverse p),Matrix.mul_one]
  have h := congrArg (fun m : Matrix P P ℤ => m x y) e
  simpa [Matrix.mul_apply,W,Z,R] using h

end
end Frob413

/-! ## A single Frobenius cycle on the product lattice -/

namespace Frob413
open OMA.S_mo_412593 Finset
open scoped Classical
noncomputable section

variable {J : Type} [Fintype J] {X : J → Type} [∀ j, PartialOrder (X j)]
  [∀ j, Fintype (X j)] (p : ∀ j, Primary (X j)) (d : J → ℕ)

def changeOne (j : J) (x z : Space X) : ℤ :=
  if ∀ i, i ≠ j → x i = z i then single (p j) (x j) (z j) else 0

def massOne (x z : Space X) : ℤ := ∑ c : Phase d, changeOne p c.1 x z

lemma dim_strict (pos : ∀ j, 0 < d j) : StrictMono (dim p d) := by
  intro x y h
  have k := h.le
  obtain ⟨j,hj⟩ : ∃ j, x j ≠ y j := by
    by_contra! hn
    exact h.ne (funext hn)
  apply sum_lt_sum
  · exact fun i _ => Nat.mul_le_mul_left _ ((p i).strict.monotone (k i))
  · exact ⟨j,mem_univ _,Nat.mul_lt_mul_of_pos_left ((p j).strict (lt_of_le_of_ne (k j) hj)) (pos j)⟩

lemma one_support (j : J) (x z : Space X) (bad : ¬ x < z) : changeOne p j x z = 0 := by
  unfold changeOne single
  split
  next e =>
    split
    next h =>
      exfalso
      refine bad (lt_of_le_of_ne ?_ (fun a => h.ne (a ▸ rfl)))
      intro i
      by_cases hi : i = j
      · subst i
        exact h.le
      exact (e _ hi).le
    next => rfl
  next => rfl

lemma supported (x z : Space X) (bad : ¬ x < z) : massOne p d x z = 0 :=
  sum_eq_zero fun _ _ => one_support p _ _ _ bad

lemma one_sum (j : J) (x y : Space X) (h : x ≤ y) :
    ∑ z, (if z ≤ y then changeOne p j x z else 0) =
      ((p j).r (y j) : ℤ) - (p j).r (x j) := by
  have eq := sum_primary (p j) (x j) (y j)
  rw [if_pos (h j)] at eq
  rw [← eq]
  let same (z : Space X) := ∀ i, i ≠ j → x i = z i

  have step : ∀ v : X j, v ≤ y j → Function.update x j v ≤ y ∧ same (Function.update x j v) := by
    intro v hv
    constructor
    · intro i
      by_cases e : i = j
      · subst i
        simpa using hv
      · rw [Function.update_of_ne e]
        exact h _
    · intro i e
      rw [Function.update_of_ne e]
  change ∑ z, (if z ≤ y then if same z then single _ _ (z j) else 0 else 0) = _
  simp only [← ite_and]
  rw [← sum_filter (p := fun z => z ≤ y ∧ same z), ← sum_filter]
  refine sum_bij' (fun z _ => z j) (fun v _ => Function.update x j v) ?_ ?_ ?_ ?_ ?_
  · intro z hz
    exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hz).2.1 j⟩
  · intro v hv
    exact mem_filter.mpr ⟨mem_univ _,step _ (mem_filter.mp hv).2⟩
  · intro z hz
    funext i
    by_cases e : i = j
    · subst i
      simp
    · rw [Function.update_of_ne e]
      exact (mem_filter.mp hz).2.2 i e
  · exact fun _ _ => Function.update_self ..
  · exact fun _ _ => rfl

lemma joined (x y : Space X) (h : x ≤ y) :
    ∑ z, (if z ≤ y then massOne p d x z else 0) =
      (dim p d y : ℤ) - dim p d x := by
  simp only [massOne,Fintype.sum_sigma,ite_sum_zero, sum_const,card_univ,Fintype.card_fin,
    nsmul_eq_mul]
  rw [sum_comm]
  simp only [← mul_ite_zero,← mul_sum,one_sum p _ x y h]
  unfold dim
  push_cast
  simp [mul_sub,sum_sub_distrib]

lemma cycle (k : ℕ) (x z : Space X) :
    (∑ c : Phase d, jump p d k c) x z =
      if dim p d z - dim p d x = k then massOne p d x z else 0 := by
  rw [Matrix.sum_apply]
  by_cases h : dim p d z - dim p d x = k <;>
    simp [h,jump,massOne,changeOne]

end
end Frob413

/-! ## Cancellation with the cycle through a distinguished letter -/

namespace Frob413
open OMA.S_mo_412593 Finset
open scoped Classical
noncomputable section

variable {J : Type} [Fintype J] {X : J → Type} [∀ j, PartialOrder (X j)]
  [∀ j, Fintype (X j)] (p : ∀ j, Primary (X j)) (d : J → ℕ)

variable (pos : ∀ j, 0 < d j)
include pos

omit pos in
lemma no_cost (x y : Space X) (h : ¬x ≤ y) :
    ∑ z, (if z ≤ y then massOne p d x z else 0) = 0 := by
  apply sum_eq_zero
  intro z _
  split
  next hz => exact supported p d _ _ (fun e => h (e.le.trans hz))
  next => rfl

lemma start : flag p d 0 = 1 := by
  ext x y
  rw [Matrix.one_apply,flag,Matrix.of_apply]
  have e : (x ≤ y ∧ dim p d y - dim p d x = 0) ↔ x = y := by
    refine ⟨fun h => ?_, fun eq => by simp [eq]⟩
    by_contra n
    exact (not_lt_of_ge (Nat.sub_eq_zero_iff_le.mp h.2))
      (dim_strict p d pos (lt_of_le_of_ne h.1 n))
  simp only [e]

lemma point (n : ℕ) (x z y : Space X) :
    ∑ i : Fin (n+1),
      (∑ c : Phase d, jump p d (i.val+1) c) x z * flag p d (n-i.val) z y =
    if dim p d y - dim p d x = n+1 then (if z ≤ y then massOne p d x z else 0) else 0 := by
  simp only [cycle,flag,Matrix.of_apply]
  by_cases e : z ≤ y
  swap
  · simp [e]
  by_cases a : x < z
  swap
  · simp [supported p d x z a]
  have h := dim_strict p d pos a
  have h' := (dim_strict p d pos).monotone e
  by_cases eq : dim p d y - dim p d x = n+1
  · let j : Fin (n+1) := ⟨dim p d z - dim p d x - 1, by omega⟩
    rw [sum_eq_single j]
    · have ja : dim p d z - dim p d x = j.val + 1 := by unfold j; simp; omega
      have jb : dim p d y - dim p d z = n - j.val := by omega
      rw [if_pos ja,if_pos ⟨e,jb⟩,if_pos eq,if_pos e,mul_one]
    · intro i _ ne
      rw [if_neg (show dim p d z - dim p d x ≠ i.val+1 by intro e; apply ne; apply Fin.ext; unfold j; simp only; omega),zero_mul]
    · simp
  · rw [if_neg eq]
    apply sum_eq_zero
    intro i _
    split
    next hi =>
      rw [if_neg (by omega),mul_zero]
    next => exact zero_mul _

lemma pointed (n : ℕ) :
    ∑ i : Fin (n+1), (∑ c : Phase d, jump p d (i.val+1) c) * flag p d (n-i.val) =
      (n+1) • flag p d (n+1) := by
  ext x y
  simp only [Matrix.sum_apply,Matrix.mul_apply,Matrix.smul_apply]
  rw [sum_comm]
  have ep : ∀ z, ∑ i : Fin (n+1),
      (∑ c : Phase d, jump p d (i.val+1) c) x z * flag p d (n-i.val) z y =
    if dim p d y - dim p d x = n+1 then (if z ≤ y then massOne p d x z else 0) else 0 :=
      fun z => point p d pos n x z y
  simp only [Matrix.sum_apply] at ep
  rw [sum_congr rfl (fun z _ => ep z),sum_ite_irrel,sum_const_zero]
  by_cases h : x ≤ y
  · rw [joined p d x y h,flag,Matrix.of_apply]
    split
    next he =>
      rw [if_pos ⟨h,he⟩,nsmul_eq_mul,mul_one,← he,Nat.cast_sub ((dim_strict p d pos).monotone h)]
    next he =>
      rw [if_neg (by simp [he]),smul_zero]
  · simp [no_cost p d x y h,flag,h]

end
end Frob413

/-! ## Pointed cycle enumeration -/

namespace Frob413
open OMA.S_mo_412593 Finset
open scoped Classical
noncomputable section

variable {P : Type} [PartialOrder P] [Fintype P] (p : Primary P)

variable {V : Type} [Ring V]

lemma perm_left (n : ℕ) (a : V) (f : List ℕ → V) :
    permSum n (fun w => a * f w) = a * permSum n f := by
  induction n using Nat.strong_induction_on generalizing f with
  | h n ih =>
    cases n with
    | zero => simp [permSum]
    | succ n =>
      rw [permSum,permSum, mul_sum]
      refine sum_congr rfl fun i _ => ?_
      rw [mul_smul_comm]
      exact congrArg (fun v => n.descFactorial i.val • v)
        (ih (n-i.val) (by omega) (fun w => f ((i.val+1)::w)))

lemma perm_count (n : ℕ) : permSum n (fun _ => (1:ℤ)) = n.factorial := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => simp [permSum]
    | succ n =>
      rw [permSum,Nat.factorial_succ]
      have h : ∀ i : Fin (n+1), n.descFactorial i •
          permSum (n-i.val) (fun _ => (1:ℤ)) = n.factorial := by
        intro i
        rw [ih _ (by omega),nsmul_eq_mul,mul_comm,← Nat.cast_mul,
          Nat.factorial_mul_descFactorial (by omega)]
      rw [sum_congr rfl (fun i _ => h i),sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
        Nat.cast_mul]

end
end Frob413

/-! ## Averaging within each Levi block -/

namespace Frob413
open OMA.S_mo_412593 Finset
open scoped Classical
noncomputable section

variable {J : Type} [Fintype J] {X : J → Type} [∀ j, PartialOrder (X j)]
  [∀ j, Fintype (X j)] (p : ∀ j, Primary (X j)) (d : J → ℕ)

variable (pos : ∀ j, 0 < d j)
include pos

lemma block (n : ℕ) : permSum n (green p d) = n.factorial • flag p d n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => simp [permSum,green,start p d pos]
    | succ n =>
      rw [permSum,Nat.factorial_succ,mul_nsmul,← pointed p d pos n,Finset.smul_sum]
      apply sum_congr rfl
      intro i _
      simp only [green]
      rw [perm_left,ih (n-i.val) (by omega),Matrix.mul_smul,← mul_nsmul,
        Nat.factorial_mul_descFactorial (by omega)]

lemma all_blocks (blocks : List ℕ) :
    raw p d blocks = (blocks.map Nat.factorial).prod • fixed p d blocks := by
  induction blocks with
  | nil => simp [raw,fixed]
  | cons n b ih =>
    rw [raw,fixed,block p d pos,ih,Matrix.smul_mul,Matrix.mul_smul,List.map_cons,
      List.prod_cons,smul_smul]

end
end Frob413

/-! ## Ordinary rank-selected flags -/

namespace Frob413
open OMA.S_mo_412593 Finset
open scoped Classical
noncomputable section

variable {J : Type} [Fintype J] {X : J → Type} [∀ j, PartialOrder (X j)]
  [∀ j, Fintype (X j)] (p : ∀ j, Primary (X j)) (d : J → ℕ)

lemma chain_finite (w : List ℕ) (x y : Space X) : Finite (Chains p d w x y) := by
  induction w generalizing x with
  | nil => rw [Chains]; infer_instance
  | cons k w ih =>
    rw [Chains]
    have : ∀ z, Finite (Chains p d w z y) := ih
    infer_instance

lemma prop_card (s : Prop) : Nat.card (PLift s) = if s then 1 else 0 := by
  by_cases h : s
  · rw [if_pos h]
    exact Nat.card_eq_one_iff_unique.mpr ⟨inferInstance, ⟨⟨h⟩⟩⟩
  · have : IsEmpty (PLift s) := ⟨fun x => h x.down⟩
    simp [h]

lemma chains (w : List ℕ) (x y : Space X) :
    fixed p d w x y = Nat.card (Chains p d w x y) := by
  induction w generalizing x with
  | nil =>
    rw [fixed,Chains,Matrix.one_apply,prop_card]
    simp
  | cons k w ih =>
    have : ∀ z, Finite (Chains p d w z y) := fun z => chain_finite p d _ z _
    rw [fixed,Chains,Matrix.mul_apply,Nat.card_sigma,Nat.cast_sum]
    refine sum_congr rfl fun z _ => ?_
    rw [ih,Nat.card_prod,prop_card,flag,Matrix.of_apply]
    simp

end
end Frob413

/-! ## Separating primary Green polynomials -/

namespace Frob413
open OMA.S_mo_412593 Finset
open scoped Classical
noncomputable section

variable {J : Type} [Fintype J] {X : J → Type} [∀ j, PartialOrder (X j)]
  [∀ j, Fintype (X j)] (p : ∀ j, Primary (X j)) (d : J → ℕ)

lemma update_dim (x : Space X) (j : J) (z : X j) :
    dim p d (Function.update x j z) - dim p d x =
      d j * ((p j).r z - (p j).r (x j)) := by
  have aux : ∀ y, dim p d y =
      ∑ i ∈ univ.erase j, d i * (p i).r (y i) + d j * (p j).r (y j) :=
    fun y => (sum_erase_add univ _ (mem_univ j)).symm
  rw [aux,aux,Function.update_self]
  have h : ∑ i ∈ univ.erase j, d i * (p i).r (Function.update x j z i) =
      ∑ i ∈ univ.erase j, d i * (p i).r (x i) := by
    refine sum_congr rfl fun i hi => ?_
    rw [Function.update_of_ne (mem_erase.mp hi).1]
  rw [h, Nat.add_sub_add_left, Nat.mul_sub]

lemma local_jump (x y : Space X) (k : ℕ) (c : Phase d)
    (T : ∀ j, Matrix (X j) (X j) ℤ) :
    ∑ z, jump p d k c x z * ∏ j, T j (z j) (y j) =
    ∏ j, (if c.1 = j then localGreen p d j k * T j else T j) (x j) (y j) := by
  let j := c.1
  let a := ∏ i ∈ univ.erase j, T i (x i) (y i)
  have fact : ∀ z : Space X, (∀ i, i ≠ j → x i = z i) →
      ∏ i, T i (z i) (y i) = a * T j (z j) (y j) := by
    intro z h
    rw [← prod_erase_mul univ _ (mem_univ j)]
    refine congrArg (· * T j (z j) (y j)) ?_
    refine prod_congr rfl fun i hi => ?_
    rw [← h i (mem_erase.mp hi).1]
  have rhs : ∏ i, (if c.1 = i then localGreen p d i k * T i else T i) (x i) (y i) =
      a * (localGreen p d j k * T j) (x j) (y j) := by
    rw [← prod_erase_mul univ _ (mem_univ j),if_pos (show c.1 = j from rfl)]
    congr 1
    refine prod_congr rfl fun i hi => ?_
    rw [if_neg (Ne.symm (mem_erase.mp hi).1)]
  let same := fun z : Space X => ∀ i, i ≠ j → x i = z i
  rw [rhs,Matrix.mul_apply,mul_sum]
  have filt : ∑ z, jump p d k c x z * ∏ i, T i (z i) (y i) =
      ∑ z ∈ univ.filter same, jump p d k c x z * ∏ i, T i (z i) (y i) := by
    symm
    refine sum_subset (filter_subset ..) fun z _ hz => ?_
    have ne : ¬same z := fun e => hz (mem_filter.mpr ⟨mem_univ _,e⟩)
    rw [jump, Matrix.of_apply,if_neg (fun h => ne h.2),zero_mul]
  rw [filt]
  symm
  refine sum_bij' (fun z _ => Function.update x j z) (fun y _ => y j) ?_ ?_ ?_ ?_ ?_
  · intro z _
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    intro i e
    rw [Function.update_of_ne e]
  · exact fun _ _ => mem_univ _
  · intro z _
    rw [Function.update_self]
  · intro z hz
    funext i
    by_cases e : i = j
    · subst i
      simp
    · rw [Function.update_of_ne e]
      exact (mem_filter.mp hz).2 _ e
  · intro z _
    have good : same (Function.update x j z) := by
      intro i e
      rw [Function.update_of_ne e]
    rw [fact _ good,jump,Matrix.of_apply,update_dim,localGreen,Matrix.of_apply]
    change _ = (if _ ∧ same _ then single (p j) (x j) (Function.update x j z j)
      else 0) * _
    rw [Function.update_self]
    simp only [good,and_true]
    ring

lemma projected (w : List ℕ) (x y : Space X) :
    green p d w x y =
      ∑ f : Fin w.length → Phase d, ∏ j, projection p d j w f (x j) (y j) := by
  induction w generalizing x with
  | nil =>
    have : Unique (Fin ([] : List ℕ).length → Phase d) := ⟨⟨fun i => Fin.elim0 i⟩, fun _ => funext fun i => Fin.elim0 i⟩
    rw [Fintype.sum_unique]
    simp only [green,projection,Matrix.one_apply,prod_boole,mem_univ,forall_const]
    simp [funext_iff]
  | cons k w ih =>
    rw [green,Matrix.sum_mul,Matrix.sum_apply]
    let e := Fin.consEquiv (fun _ : Fin (w.length+1) => Phase d)
    change _ = ∑ f : Fin (w.length+1) → Phase d, ∏ j, projection p d j (k::w) f (x j) (y j)
    rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
    refine sum_congr rfl fun c _ => ?_
    rw [Matrix.mul_apply]
    simp only [ih,mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun f _ => ?_
    rw [local_jump p d x y k c (fun j => projection p d j w f)]
    refine prod_congr rfl fun j _ => ?_
    change _ = projection p d j (k::w) (Fin.cons c f) (x j) (y j)
    rw [projection,Fin.cons_zero,Fin.tail_cons]

end
end Frob413

open OMA.S_mo_412593 Frob413

theorem OMA.solution : type_of% @OMA.S_mo_412593.main := by
  refine ⟨?_, ?_, perm_count, ?_⟩
  · intro K _ _
    exact mass
  · intro P _ _
    exact sum_primary
  · intro J _ X _ _ p d pos
    exact ⟨projected p d,chains p d,all_blocks p d pos⟩
