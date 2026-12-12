import OMAStatements.S_mo_283403

/-! ## Comparing the induced complex with Ext into the regular bimodule -/

namespace Schur283
open OMA.S_mo_283403 Finset Matrix
open scoped Classical
noncomputable section

variable {m : ℕ}

variable (R : Induced m)

lemma iso1 (i j : ℕ) : R.Y i (j+1) = R.X i (j+1+1) := by
  have f := R.first i
  have h₁ := f.mid (j+1)
  have h₂ := f.mid (j+1+1)
  rw [R.proj] at h₁ h₂
  have := f.next (j+1)
  have := f.right (j+1)
  omega

lemma iso2 (i j : ℕ) (h : i+1+j < 4*m-1) : R.X (i+1) j = R.Y i j := by
  have f := R.second i
  have h₁ := f.right j
  rw [R.strip i j (by omega)] at h₁
  have hy := f.mid j
  cases j with
  | zero =>
    have := f.zero
    omega
  | succ j =>
    have h₂ := f.right j
    rw [R.strip i j (by omega)] at h₂
    have := f.next j
    omega

lemma shift (i j : ℕ) (h : i+(j+1) < 4*m-1) : R.X i (j+1) = R.X 0 (i+(j+1)) := by
  induction i generalizing j with
  | zero => simp
  | succ i ih =>
    rw [iso2 R i (j+1) h, iso1, ih (j+1) (by omega)]
    congr 1
    omega

lemma compareZero : cohom R 0 = R.X 0 0 := by
  unfold cohom
  rw [prev, (R.first 0).mid, (R.first 0).zero]
  omega

lemma comparison (i : ℕ) (h : i < 4*m-1) : cohom R i = R.X 0 i := by
  cases i with
  | zero => exact compareZero R
  | succ i =>
    unfold cohom
    rw [prev, (R.first (i+1)).mid 0, ← (R.first (i+1)).zero, iso2 R i 0 (by omega),
      (R.first i).right, ← shift R i 0 (by omega), (R.first i).next]
    have hx := (R.first i).mid (0+1)
    rw [R.proj] at hx
    omega

end
end Schur283

/-! ## Ranks on the truncated cycle -/

namespace Schur283
open OMA.S_mo_283403 Finset Matrix
open scoped Classical
noncomputable section

variable {m : ℕ}

variable (F : Type) [Field F] (m : ℕ) [NeZero m]

def constVec : F →ₗ[F] V F m where
  toFun c _ := c
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

omit [NeZero m] in
lemma constDim : Module.finrank F (LinearMap.range (constVec F m)) = 1 := by
  have hinj : Function.Injective (constVec F m) := fun _ _ h => congrFun h (0 : ZMod m)
  rw [LinearMap.finrank_range_of_inj hinj]
  simp

lemma kerDiff : LinearMap.ker (diff F m) = LinearMap.range (constVec F m) := by
  ext x
  rw [LinearMap.mem_ker, LinearMap.mem_range]
  constructor
  · intro hx
    have h : ∀ i : ZMod m, x (i+1) = x i :=
      fun i => sub_eq_zero.mp (congrFun hx i)
    have e (k : ℕ) : x k = x 0 := by
      induction k with
      | zero => simp
      | succ k ih => rw [Nat.cast_succ, h, ih]
    refine ⟨x 0, ?_⟩
    funext i
    change x 0 = x i
    simpa using (e i.val).symm
  · rintro ⟨c, rfl⟩
    funext i
    exact sub_self c

lemma bumpConst (c : F) (i : ZMod m) :
    bump F m (constVec F m c) i = ((m+1 : ℕ) : F) * c := by
  change c + ∑ _ : ZMod m, c = _
  simp [ZMod.card, nsmul_eq_mul, add_mul, add_comm]

lemma kerBump : LinearMap.ker (bump F m) =
    if ((m+1 : ℕ) : F) = 0 then LinearMap.range (constVec F m) else ⊥ := by
  ext x
  rw [LinearMap.mem_ker]
  constructor
  · intro hx
    let c := -(∑ i, x i)
    have he : constVec F m c = x := by
      funext i
      exact (eq_neg_of_add_eq_zero_left (show x i + ∑ j, x j = 0 from congrFun hx i)).symm
    rw [← he]
    split
    · exact ⟨c, rfl⟩
    · rename_i h
      rw [← he] at hx
      have hc := congrFun hx 0
      rw [bumpConst] at hc
      have hz : c = 0 := (mul_eq_zero.mp hc).resolve_left h
      simp [hz]
  · split
    · rename_i h
      rintro ⟨c, rfl⟩
      funext i
      rw [bumpConst, h, zero_mul]
      rfl
    · intro hx
      change x = 0 at hx
      rw [hx, map_zero]

lemma vDim : Module.finrank F (V F m) = m := by
  rw [Module.finrank_pi, ZMod.card]

lemma diffRank : evenRank F m = (m : ℤ) - 1 := by
  have h := LinearMap.finrank_range_add_finrank_ker (diff F m)
  rw [vDim, kerDiff, constDim] at h
  unfold evenRank
  omega

lemma bumpRank : (Module.finrank F (LinearMap.range (bump F m)) : ℤ) =
    m - (jump F m : ℤ) := by
  have h := LinearMap.finrank_range_add_finrank_ker (bump F m)
  rw [vDim, kerBump] at h
  unfold jump
  by_cases he : ((m+1 : ℕ) : F) = 0
  · rw [if_pos he, constDim] at h
    rw [if_pos he]
    omega
  · rw [if_neg he, finrank_bot, add_zero] at h
    rw [if_neg he, h]
    omega

end
end Schur283

/-! ## The signed valley counts invert the Cartan matrix -/

namespace Schur283
open OMA.S_mo_283403 Finset Matrix
open scoped Classical
noncomputable section

variable {m : ℕ}

def invU (m : ℕ) : Sq m := fun i j =>
  if i.val ≤ j.val then (-1:ℤ)^(i.val+j.val) else 0

lemma negEven (a : ℕ) : (-1 : ℤ)^(2*a) = 1 := by
  rw [pow_mul]
  norm_num

lemma invU_diag (i : Fin (m+1)) : invU m i i = 1 := by
  rw [invU, if_pos le_rfl, ← two_mul, negEven]

lemma rightInverse (m : ℕ) : invU m * bidiag m = 1 := by
  ext i j
  rw [Matrix.mul_apply, Matrix.one_apply]
  simp only [bidiag, mul_add, mul_ite, mul_one, mul_zero, sum_add_distrib, sum_ite_eq',
    mem_univ, if_true]
  by_cases hz : j.val = 0
  · rw [sum_eq_zero (fun k _ => if_neg (show k.val+1 ≠ j.val by omega)), add_zero]
    split
    · rename_i h
      rw [h, invU_diag]
    · unfold invU
      exact if_neg (by omega)
  · let b : Fin (m+1) := ⟨j.val-1, by omega⟩
    have hb : b.val+1 = j.val := by dsimp [b]; omega
    rw [sum_eq_single_of_mem b (mem_univ _) (fun k _ hk => if_neg (by omega)), if_pos hb]
    by_cases eq : i = j
    · subst i
      rw [invU_diag, if_pos rfl, add_eq_left]
      exact if_neg (by omega)
    rw [if_neg eq]
    by_cases lt : i.val < j.val
    · unfold invU
      rw [if_pos (by omega), if_pos (by omega), ← hb, ← add_assoc, pow_succ]
      ring
    · unfold invU
      rw [if_neg (by omega), if_neg (by omega), add_zero]

def signed (m : ℕ) : Sq m := ∑ p ∈ range (2*m+1), (-1:ℤ)^p • leg m p

lemma signedEntry (i j : Fin (m+1)) :
    signed m i j = ∑ _ ∈ range (min i.val j.val + 1), (-1:ℤ)^(i.val+j.val) := by
  unfold signed
  rw [Matrix.sum_apply]
  simp only [Matrix.smul_apply, smul_eq_mul, leg, Finset.mul_sum, mul_ite, mul_one, mul_zero]
  rw [sum_comm]
  refine sum_congr rfl ?_
  intro a ha
  rw [sum_ite_eq, if_pos (mem_range.mpr (by omega))]
  rw [mem_range] at ha
  have e := Nat.sub_add_cancel (show 2*a ≤ i.val+j.val by omega)
  calc
    _ = (-1:ℤ)^(i.val+j.val-2*a) * (-1:ℤ)^(2*a) := by rw [negEven, mul_one]
    _ = _ := by rw [← pow_add, e]

lemma signedFactor (m : ℕ) : signed m = (invU m)ᵀ * invU m := by
  ext i j
  rw [signedEntry, Matrix.mul_apply]
  let h := min i.val j.val + 1
  let f : ℕ → ℤ := fun a => if a < h then (-1)^(i.val+j.val) else 0
  have eq : ∑ a ∈ range (m+1), f a =
      ∑ _ ∈ range h, (-1:ℤ)^(i.val+j.val) := by
    have sub : range h ⊆ range (m+1) := range_mono (by unfold h; omega)
    have e := sum_subset (f := f) sub
      (fun a _ ha => if_neg (show ¬ a < h from mt mem_range.mpr ha))
    rw [← e]
    exact sum_congr rfl (fun a ha => if_pos (mem_range.mp ha))
  rw [← eq, ← Fin.sum_univ_eq_sum_range]
  refine sum_congr rfl ?_
  intro a _
  rw [Matrix.transpose_apply]
  unfold f h invU
  by_cases hi : a.val ≤ i.val
  · by_cases hj : a.val ≤ j.val
    · rw [if_pos (by omega), if_pos hi, if_pos hj, ← pow_add,
        show a.val+i.val+(a.val+j.val) = 2*a.val+(i.val+j.val) by omega,
        pow_add _ (2*a.val), negEven, one_mul]
    · rw [if_neg (by omega), if_neg hj, mul_zero]
  · rw [if_neg (by omega), if_neg hi, zero_mul]

lemma inverse (m : ℕ) : signed m * cartan m = 1 := by
  have h : bidiag m * invU m = 1 := mul_eq_one_comm.mp (rightInverse m)
  rw [signedFactor, cartan, Matrix.mul_assoc, ← Matrix.mul_assoc (invU m), rightInverse,
    Matrix.one_mul, ← Matrix.transpose_mul, h, Matrix.transpose_one]

end
end Schur283

/-! ## Euler characteristic of the double resolution -/

namespace Schur283
open OMA.S_mo_283403 Finset Matrix
open scoped Classical
noncomputable section

variable {m : ℕ}

lemma signedTrace (m : ℕ) :
    ∑ t ∈ range (4*m+1), (-1:ℤ)^t * term m t =
    trace (signed m * cartan m * (signed m * cartan m)) := by
  unfold signed term
  simp only [Matrix.sum_mul, Matrix.trace_sum, Matrix.smul_mul,
    Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Finset.mul_sum, mul_ite, mul_zero]
  rw [sum_comm]
  refine sum_congr rfl ?_
  intro p hp
  rw [sum_comm]
  refine sum_congr rfl ?_
  intro q hq
  rw [mem_range] at hp hq
  rw [sum_ite_eq, if_pos (mem_range.mpr (by omega)), pow_add, Matrix.trace_mul_comm (leg m p * cartan m)]
  ring

lemma termEuler (m : ℕ) :
    ∑ t ∈ range (4*m+1), (-1:ℤ)^t * term m t = (m : ℤ)+1 := by
  rw [signedTrace, inverse, Matrix.one_mul, Matrix.trace_one]
  simp

lemma termAbove (m t : ℕ) (h : 4*m < t) : term m t = 0 := by
  refine sum_eq_zero ?_
  intro p hp
  refine sum_eq_zero ?_
  intro q hq
  rw [mem_range] at hp hq
  exact if_neg (by omega)

lemma cartanLast (m : ℕ) : cartan m (Fin.last m) (Fin.last m) = 1 := by
  unfold cartan
  rw [Matrix.mul_apply, sum_eq_single_of_mem (Fin.last m) (mem_univ _)]
  · simp [bidiag]
  · intro i _ hi
    have e : m+1 ≠ i.val := by omega
    simp [bidiag, e, hi.symm]

lemma legLast (i j : Fin (m+1)) :
    leg m (2*m) i j = if i = Fin.last m ∧ j = Fin.last m then 1 else 0 := by
  unfold leg
  rw [sum_eq_single_of_mem 0 (mem_range.mpr (by omega))]
  · simp only [mul_zero, Nat.sub_zero]
    have e : i.val+j.val = 2*m ↔ i = Fin.last m ∧ j = Fin.last m := by
      simp only [Fin.ext_iff, Fin.val_last]
      omega
    simp only [e]
  · intro a ha h
    rw [mem_range] at ha
    exact if_neg (by omega)

lemma endRow (i j : Fin (m+1)) : (leg m (2*m) * cartan m) i j =
    if i = Fin.last m then cartan m (Fin.last m) j else 0 := by
  rw [Matrix.mul_apply, sum_eq_single_of_mem (Fin.last m) (mem_univ _)]
  · simp [legLast, ite_mul]
  · intro k _ hk
    simp [legLast, hk]

lemma topTrace (m : ℕ) :
    trace (leg m (2*m) * cartan m * (leg m (2*m) * cartan m)) = 1 := by
  unfold Matrix.trace
  rw [sum_eq_single_of_mem (Fin.last m) (mem_univ _)]
  · rw [Matrix.diag_apply, Matrix.mul_apply, sum_eq_single_of_mem (Fin.last m) (mem_univ _)]
    · simp [endRow, cartanLast]
    · intro k _ hk
      rw [endRow k, if_neg hk, mul_zero]
  · intro i _ hi
    rw [Matrix.diag_apply, Matrix.mul_apply]
    exact sum_eq_zero (fun k _ => by rw [endRow i, if_neg hi, zero_mul])

lemma topTerm (m : ℕ) : term m (4*m) = 1 := by
  unfold term
  rw [sum_eq_single_of_mem (2*m) (mem_range.mpr (by omega))]
  · rw [sum_eq_single_of_mem (2*m) (mem_range.mpr (by omega))]
    · rw [if_pos (by omega), topTrace]
    · intro q hq h
      rw [mem_range] at hq
      exact if_neg (by omega)
  · intro p hp h
    rw [mem_range] at hp
    refine sum_eq_zero ?_
    intro q hq
    rw [mem_range] at hq
    exact if_neg (by omega)

end
end Schur283

/-! ## The degrees where the comparison is an isomorphism -/

namespace Schur283
open OMA.S_mo_283403 Finset Matrix
open scoped Classical
noncomputable section

variable {m : ℕ}

variable {F : Type} [Field F] [NeZero m] (A : Block F m)

lemma degreeZero : A.R.X 0 0 = m+1 := by
  have h := A.adjZero
  rw [compareZero, diffRank, width, if_pos (dvd_zero _)] at h
  omega

def value (F : Type) [Field F] (m k : ℕ) :=
  1 + if k+1 = m then jump F m else 0

omit [NeZero m] in
lemma onlyMultiple (k : ℕ) (h : k < 2*m-1) : m ∣ k+1 ↔ k+1 = m := by
  constructor
  · intro hd
    have l := Nat.le_of_dvd (by omega) hd
    by_contra ne
    have := Nat.le_of_dvd (by omega) (Nat.dvd_sub hd (dvd_refl m))
    omega
  · exact fun e => e.symm ▸ dvd_refl m

lemma degreePair (k : ℕ) (h : k < 2*m-1) :
    A.R.X 0 (2*k+1) = value F m k ∧ A.R.X 0 (2*k+2) = value F m k := by
  have s := A.adjOdd k
  have t := A.adjEven k
  rw [comparison A.R _ (by omega), diffRank, width, oddRank] at s t
  unfold value
  by_cases hd : m ∣ k+1
  · rw [if_pos hd, if_pos hd, bumpRank] at s t
    rw [if_pos ((onlyMultiple k h).mp hd)]
    omega
  · rw [if_neg hd, if_neg hd] at s t
    rw [if_neg (mt (onlyMultiple k h).mpr hd)]
    omega

lemma totalLow : ∑ k ∈ range (2*m-1), value F m k = (2*m-1) + jump F m := by
  have hm := NeZero.pos m
  have e (k : ℕ) : k+1 = m ↔ k = m-1 := by omega
  simp only [value, e, sum_add_distrib, sum_const, card_range, smul_eq_mul, mul_one]
  rw [sum_ite_eq', if_pos (mem_range.mpr (by omega))]

end
end Schur283

/-! ## Counting the path basis of the double complex -/

namespace Schur283
open OMA.S_mo_283403 Finset Matrix
open scoped Classical
noncomputable section

variable {m : ℕ}

lemma peakCard (i j : Fin (m+1)) : (Fintype.card (Peak i j) : ℤ) = cartan m i j := by
  unfold Peak cartan
  rw [Fintype.card_subtype, ← sum_boole, Matrix.mul_apply]
  refine sum_congr rfl ?_
  intro b _
  rw [Matrix.transpose_apply]
  unfold bidiag
  split_ifs <;> omega

lemma valleyCard (p : ℕ) (i j : Fin (m+1)) :
    (Fintype.card (Valley p i j) : ℤ) = leg m p i j := by
  unfold Valley leg
  rw [Fintype.card_subtype, ← sum_boole, ← Fin.sum_univ_eq_sum_range]

set_option synthInstance.maxSize 512 in
lemma slotCard (m t : ℕ) : (Fintype.card (Slot m t) : ℤ) = term m t := by
  unfold Slot term
  simp only [Fintype.card_sigma, Fintype.card_prod, Nat.cast_sum, Nat.cast_mul,
    peakCard, valleyCard, Fintype.card_fin, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
  rw [← Fin.sum_univ_eq_sum_range]
  refine sum_congr rfl ?_
  intro p _
  rw [← Fin.sum_univ_eq_sum_range]
  refine sum_congr rfl ?_
  intro q _
  by_cases h : p.val+q.val=t
  · simp only [if_pos h, one_mul, Matrix.mul_assoc, Matrix.trace, Matrix.diag_apply,
      Matrix.mul_apply, Finset.mul_sum]
  · simp [h]

lemma topWeight {t : ℕ} (ht : t = 4*m) (x : Slot m t) : weight x = 0 := by
  obtain ⟨p,q,i,j,k,l,h,a,b,c,e⟩ := x
  have hp := p.isLt
  have hq := q.isLt
  have hs := h.isLt
  have hs' : p.val+q.val=t := by split at hs <;> omega
  have ha := a.property
  have hc := c.property
  have h₁ := a.val.isLt
  have h₂ := c.val.isLt
  dsimp [weight, plen]
  omega

end
end Schur283

/-! ## The rank calculation and the endpoint obstruction -/

namespace Schur283
open OMA.S_mo_283403 Finset Matrix
open scoped Classical
noncomputable section

variable {m : ℕ}

variable {F : Type} [Field F] (K : Graded F m)

def rk (t : ℕ) := Module.finrank F (LinearMap.range (K.d t))

lemma bdRank (t : ℕ) : Module.finrank F (boundaries K t) = prev (rk K) t := by
  cases t with
  | zero => rw [boundaries, finrank_bot, prev]
  | succ t => rfl

lemma bdCycles (t : ℕ) : boundaries K t ≤ LinearMap.ker (K.d t) := by
  cases t with
  | zero => exact bot_le
  | succ t =>
    rintro _ ⟨x,rfl⟩
    exact LinearMap.mem_ker.mpr (K.chain t x)

set_option synthInstance.maxSize 512 in
lemma homRank (t : ℕ) :
    Module.finrank F (W F m t) = extK K t + prev (rk K) t + rk K t := by
  let Z := LinearMap.ker (K.d t)
  let B := (boundaries K t).comap Z.subtype
  have hb : Module.finrank F B = prev (rk K) t := by
    rw [← Z.finrank_map_subtype_eq B]
    unfold B
    rw [Submodule.map_comap_subtype, inf_eq_right.mpr (bdCycles K t), bdRank]
  have h := Submodule.finrank_quotient_add_finrank B
  rw [hb] at h
  change extK K t + prev (rk K) t = Module.finrank F (LinearMap.ker (K.d t)) at h
  rw [h, add_comm]
  exact (LinearMap.finrank_range_add_finrank_ker (K.d t)).symm

set_option synthInstance.maxSize 512 in
lemma koszul [NeZero m] (A : Block F m) (t : ℕ) :
    term m t = (A.R.X 0 t : ℤ) + prev (rk A.K) t + rk A.K t := by
  rw [A.identify, ← slotCard, ← Module.finrank_pi F, homRank A.K]
  simp

lemma endpoint [NeZero m] : rk K (4*m-1) = 0 := by
  have hm := NeZero.pos m
  have h : K.d (4*m-1) = 0 := by
    apply LinearMap.ext
    intro x
    funext u
    refine K.homogeneous _ x u ?_
    intro v he
    rw [topWeight (by omega) u] at he
    omega
  unfold rk
  rw [h, LinearMap.range_zero, finrank_bot]

end
end Schur283

/-! ## The last two degrees and the unrestricted positive sum -/

namespace Schur283
open OMA.S_mo_283403 Finset Matrix
open scoped Classical
noncomputable section

variable {m : ℕ}

variable {F : Type} [Field F] [NeZero m] (A : Block F m)

lemma cancelRanks (N : ℕ) :
    ∑ i ∈ range (N+1), (-1:ℤ)^i * term m i =
    (∑ i ∈ range (N+1), (-1:ℤ)^i * (A.R.X 0 i : ℤ)) + (-1:ℤ)^N * rk A.K N := by
  induction N with
  | zero => simp [koszul A, prev]
  | succ N ih =>
    rw [sum_range_succ, ih, sum_range_succ (fun i => (-1:ℤ)^i * (A.R.X 0 i : ℤ)) (N+1),
      koszul A, prev, pow_succ]
    ring

lemma above (t : ℕ) (h : 4*m < t) : A.R.X 0 t = 0 ∧ prev (rk A.K) t = 0 := by
  have ht := koszul A t
  rw [termAbove m t h] at ht
  omega

lemma lastRank : rk A.K (4*m) = 0 := (above A (4*m+1) (by omega)).2

lemma lastDim : A.R.X 0 (4*m) = 1 := by
  have hm := NeZero.pos m
  have h := endpoint A.K
  have e := koszul A (4*m)
  have he : prev (rk A.K) (4*m) = rk A.K (4*m-1) := by
    exact congrArg (prev (rk A.K)) (show 4*m = (4*m-1)+1 by omega)
  rw [topTerm, lastRank, he] at e
  omega

lemma pairSum {G : Type} [AddCommMonoid G] (f : ℕ → G) (N : ℕ) :
    ∑ i ∈ range (2*N+1), f i =
    f 0 + ∑ k ∈ range N, (f (2*k+1) + f (2*k+2)) := by
  induction N with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ _ n, Nat.mul_succ, sum_range_succ, sum_range_succ _ (2*n+1), ih]
    simp only [add_assoc]

lemma penultimate : A.R.X 0 (4*m-1) = 1 := by
  have hm := NeZero.pos m
  have h := cancelRanks A (4*m)
  rw [termEuler, lastRank, Nat.cast_zero, mul_zero, add_zero,
    show 4*m = 2*(2*m) by omega, pairSum, degreeZero, pow_zero, one_mul] at h
  let f (k : ℕ) : ℤ := (-1:ℤ)^(2*k+1) * A.R.X 0 (2*k+1) +
    (-1:ℤ)^(2*k+2) * A.R.X 0 (2*k+2)
  have hf : ∑ k ∈ range (2*m), f k = 0 := by
    change (m : ℤ)+1 = ((m+1 : ℕ) : ℤ) + ∑ k ∈ range (2*m), f k at h
    omega
  rw [show 2*m = (2*m-1)+1 by omega, sum_range_succ] at hf
  have low : ∑ k ∈ range (2*m-1), f k = 0 := by
    refine sum_eq_zero ?_
    intro k hk
    obtain ⟨ho, he⟩ := degreePair A k (mem_range.mp hk)
    unfold f
    rw [ho, he, pow_add, pow_add _ (2*k), negEven]
    ring
  rw [low, zero_add] at hf
  unfold f at hf
  rw [pow_add, pow_add _ (2*(2*m-1)), negEven,
    show 2*(2*m-1)+1 = 4*m-1 by omega, show 2*(2*m-1)+2 = 4*m by omega, lastDim] at hf
  norm_num at hf
  omega

lemma total : ∑ i ∈ range (4*m), A.R.X 0 (i+1) = 4*m + 2*jump F m := by
  have hm := NeZero.pos m
  let f (k : ℕ) := A.R.X 0 (2*k+1) + A.R.X 0 (2*k+2)
  have h := pairSum (A.R.X 0) (2*m)
  rw [show 2*(2*m) = 4*m by omega, sum_range_succ'] at h
  have hh : ∑ i ∈ range (4*m), A.R.X 0 (i+1) = ∑ k ∈ range (2*m), f k := by
    change (∑ i ∈ range (4*m), A.R.X 0 (i+1)) + A.R.X 0 0 =
      A.R.X 0 0 + ∑ k ∈ range (2*m), f k at h
    omega
  have low : ∑ k ∈ range (2*m-1), f k = 2 * ((2*m-1) + jump F m) := by
    rw [← totalLow (F := F) (m := m), Finset.mul_sum]
    apply sum_congr rfl
    intro k hk
    obtain ⟨ho, he⟩ := degreePair A k (mem_range.mp hk)
    rw [two_mul, ← ho]
    unfold f
    rw [ho, he]
  have top : f (2*m-1) = 2 := by
    unfold f
    rw [show 2*(2*m-1)+1 = 4*m-1 by omega, show 2*(2*m-1)+2 = 4*m by omega,
      lastDim, penultimate]
  rw [hh, show 2*m = (2*m-1)+1 by omega, sum_range_succ, low, top]
  omega

lemma cutoff (N : ℕ) (h : 4*m ≤ N) :
    ∑ i ∈ range N, A.R.X 0 (i+1) = 4*m + 2*jump F m := by
  rw [← total A]
  exact (sum_subset (range_mono h) (fun i _ hi =>
    (above A _ (by rw [mem_range] at hi; omega)).1)).symm

end
end Schur283

theorem OMA.solution : type_of% @OMA.S_mo_283403.main := by
  intro F _ m _ A
  simp only [← A.identify]
  exact ⟨Schur283.degreeZero A, Schur283.degreePair A, Schur283.penultimate A, Schur283.lastDim A,
    fun i h => (Schur283.above A i h).1, Schur283.cutoff A⟩
