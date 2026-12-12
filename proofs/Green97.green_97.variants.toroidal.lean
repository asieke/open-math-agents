import FormalConjectures.GreensOpenProblems.«97»

/-!
# An exponentially accurate sparse correlation expansion for toroidal queens

Use three sign strings a,b,c of length n. Indices below are modulo n.
For a triple put

    rᵢ = Σₓ a[x−i] b[x+i] c[x]
    w = (Π a)(Π b)(Π c) Πᵢ rᵢ.

The following finite expression uses rational arithmetic and no
permutation lists.
For each a,b use only c within Hamming distance ⌊10n/21⌋ of any of
the 2n strings ±(a[x−i] b[x+i])ₓ. Count a retained triple just once.
Set

    E = (n/21)ⁿ,    U = E + 8⁻ⁿ Σ_retained w.

Output U if E ≤ (99/100)ⁿ U. Otherwise output the full Walsh sum
8⁻ⁿ Σ_all w. This test makes the formula self-certifying at every n.
Theorem error proves that the output F satisfies

    0 ≤ F − T(n) ≤ 2 (99/100)ⁿ F.

It follows that T(n) ∼ F even on all positive integers, including the
vanishing residue classes. No estimate for the true count is assumed
in this proof. For each of the three families, the Walsh filter kills
non-surjections by flipping any missed bit. Every discarded triple
has all correlations of magnitude below n/21.

Theorem cost_bound proves that the list of triples generated on the
sparse branch, even before removing duplicates, has size at most

    2n (8 exp(−1/882))ⁿ < 2n · 7.991ⁿ     for n > 0.

The cost counts terms. An implementation can enumerate subsets by size
and sort the retained triples with polynomial overhead per term, or
stream and keep the first generating row and sign. The bound concerns
this evaluation, not the runtime of Lean's Finset operations.

Theorem eventual_savings shows that the sparse branch suffices for all
large n ≡ ±1 modulo 6 under the known root asymptotic of Bowtell and
Keevash (arXiv:2109.08083, Theorem 1.2). That deep input is a hypothesis
only of this extra theorem. Equivalently, using their result, already
U alone is a ratio asymptotic with exponentially small relative error.
This is an algorithmic asymptotic. Its exponential cost and alternating
sum leave open a simpler closed form for the subexponential factor.
-/

/- A Walsh filter for directed one-factor constraints. -/

namespace TorusFilter
open Finset
abbrev Mask (n : ℕ) := Fin n → Bool

def sign (b : Bool) : ℤ := if b then -1 else 1

variable {n : ℕ}

def parity (u : Mask n) : ℤ := ∏ x, sign (u x)
def coeff (f : Fin n → Fin n) (u : Mask n) : ℤ := parity u * ∏ i, sign (u (f i))

lemma sign_sq (b : Bool) : sign b * sign b = 1 := by cases b <;> decide
lemma sign_abs (b : Bool) : |sign b| = 1 := by cases b <;> decide

lemma parity_abs (u : Mask n) : |parity u| = 1 := by simp [parity,abs_prod,sign_abs]

lemma flip (x : Fin n) : Function.Involutive (fun u : Mask n => fun i =>
    if i = x then !(u i) else u i) := by
  intro u
  funext i
  by_cases h : i = x <;> simp [h]

lemma parity_flip (x : Fin n) (u : Mask n) :
    parity (fun i => if i = x then !(u i) else u i) = -parity u := by
  unfold parity
  rw [← mul_prod_erase _ _ (mem_univ x),← mul_prod_erase _ (fun i => sign (u i)) (mem_univ x)]
  have h : sign (!u x) = -sign (u x) := by cases u x <;> decide
  simp only [ite_true,h,neg_mul]
  congr 2
  apply prod_congr rfl
  intro i hi
  rw [if_neg (mem_erase.mp hi).1]

theorem orthogonal (f : Fin n → Fin n) :
    ∑ u, coeff f u = if Function.Injective f then (2:ℤ)^n else 0 := by
  split
  next h =>
    have e (u : Mask n) : coeff f u = 1 := by
      unfold coeff
      rw [Fintype.prod_bijective f ⟨h,Finite.injective_iff_surjective.mp h⟩ _
        (fun i => sign (u i)) (fun _ => rfl)]
      simp [parity,← prod_mul_distrib,sign_sq]
    simp [e,Mask]
  next h =>
    have he : ¬ Function.Surjective f := mt Finite.injective_iff_surjective.mpr h
    unfold Function.Surjective at he
    push Not at he
    obtain ⟨x,hx⟩ := he
    have hsum : ∑ u, -coeff f u = ∑ u, coeff f u := by
      apply Fintype.sum_bijective _ (flip x).bijective
      intro u
      simp [coeff,parity_flip,hx]
    rw [sum_neg_distrib] at hsum
    omega

def back (i x : Fin n) : Fin n :=
  letI : NeZero n := ⟨(Nat.zero_le i.val |>.trans_lt i.isLt).ne'⟩
  ⟨((x.val : ZMod n) - i.val).val, ZMod.val_lt _⟩

def fore (i x : Fin n) : Fin n :=
  letI : NeZero n := ⟨(Nat.zero_le i.val |>.trans_lt i.isLt).ne'⟩
  ⟨((x.val : ZMod n) + i.val).val, ZMod.val_lt _⟩

def valid (f : Fin n → Fin n) : Prop :=
  Function.Injective f ∧ Function.Injective (fun i => back i (f i)) ∧
    Function.Injective (fun i => fore i (f i))

instance (f : Fin n → Fin n) : Decidable (valid f) := by unfold valid; infer_instance

lemma proper (σ : Equiv.Perm (Fin n)) :
    valid σ ↔ Green97.IsToroidalQueens σ := by
  unfold valid Green97.IsToroidalQueens
  rw [and_iff_right σ.injective]
  constructor
  · rintro ⟨h1,h2⟩
    constructor
    · intro i j h
      apply h1
      apply Fin.ext
      exact congrArg ZMod.val h
    · intro i j h
      apply h2
      apply Fin.ext
      exact congrArg ZMod.val h
  · rintro ⟨h1,h2⟩
    constructor
    · intro i j h
      have : NeZero n := ⟨by omega⟩
      exact h1 (ZMod.val_injective n (congrArg Fin.val h))
    · intro i j h
      have : NeZero n := ⟨by omega⟩
      exact h2 (ZMod.val_injective n (congrArg Fin.val h))

lemma card_valid (n : ℕ) : Green97.numToroidalQueens n =
    (univ.filter fun f : Fin n → Fin n => valid f).card := by
  unfold Green97.numToroidalQueens
  refine card_bij (fun σ _ => (σ : Fin n → Fin n)) ?_ ?_ ?_
  · intro σ h
    exact mem_filter.mpr ⟨mem_univ _,(proper σ).mpr (mem_filter.mp h).2⟩
  · intro σ _ τ _ h
    exact Equiv.ext (congrFun h)
  · intro f hf
    have hv := (mem_filter.mp hf).2
    let σ : Equiv.Perm (Fin n) := Equiv.ofBijective f
      ⟨hv.1,Finite.injective_iff_surjective.mp hv.1⟩
    exact ⟨σ,mem_filter.mpr ⟨mem_univ _,(proper σ).mp hv⟩,rfl⟩

end TorusFilter

/- Correlation factorization of the torus sum. -/

namespace TorusFilter
open Finset
variable {n : ℕ}

def row (a b c : Mask n) (i : Fin n) : ℤ :=
  ∑ x, sign (a (back i x)) * sign (b (fore i x)) * sign (c x)

def charge (a b c : Mask n) : ℤ :=
  (parity a * parity b * parity c) * ∏ i, row a b c i

def total (n : ℕ) : ℤ := ∑ a : Mask n, ∑ b, ∑ c, charge a b c

lemma expand_charge (a b c : Mask n) :
    charge a b c = ∑ f : Fin n → Fin n, coeff (fun i => back i (f i)) a *
      coeff (fun i => fore i (f i)) b * coeff f c := by
  unfold charge row
  rw [Fintype.prod_sum (κ := fun _ => Fin n), mul_sum]
  apply sum_congr rfl
  intro f _
  simp only [coeff,prod_mul_distrib]
  ring

lemma inner (f : Fin n → Fin n) :
    (∑ a, ∑ b, ∑ c, coeff (fun i => back i (f i)) a *
      coeff (fun i => fore i (f i)) b * coeff f c) =
      if valid f then (8:ℤ)^n else 0 := by
  simp only [← mul_sum, ← sum_mul, orthogonal]
  by_cases hv : valid f
  · rw [if_pos hv,if_pos hv.2.1,if_pos hv.2.2,if_pos hv.1]
    rw [← mul_pow,← mul_pow]
    norm_num
  · rw [if_neg hv]
    unfold valid at hv
    split_ifs <;> simp_all

theorem formula (n : ℕ) : total n = (8:ℤ)^n * Green97.numToroidalQueens n := by
  unfold total
  simp only [expand_charge]
  calc
    _ = ∑ f : Fin n → Fin n, ∑ a, ∑ b, ∑ c, coeff (fun i => back i (f i)) a *
        coeff (fun i => fore i (f i)) b * coeff f c := by
      rw [sum_comm (t:=univ (α := Mask n)) (s:=univ (α := Fin n → Fin n))]
      apply sum_congr rfl
      intro a _
      rw [sum_comm (t:=univ (α := Mask n)) (s:=univ (α := Fin n → Fin n))]
      apply sum_congr rfl
      intro b _
      rw [sum_comm]
    _ = _ := by
      simp only [inner]
      rw [← sum_filter, sum_const, nsmul_eq_mul,card_valid,mul_comm]

end TorusFilter

/- A sparse family of correlation rows. -/

namespace TorusFilter
open Finset
variable {n : ℕ}

def score (u : Mask n) : ℤ := ∑ i, sign (u i)
def cap (n : ℕ) : Finset (Mask n) := univ.filter fun u => (n:ℤ) ≤ 21 * score u

def maskOf (s : Finset (Fin n)) : Mask n := fun i => decide (i ∈ s)

def ball (n : ℕ) : Finset (Mask n) :=
  (range (10*n/21+1)).biUnion fun k => (powersetCard k univ).image maskOf

lemma score_eq (u : Mask n) :
    score u = n - 2 * ((univ.filter fun i => u i).card:ℤ) := by
  have h (i : Fin n) : sign (u i) = (1:ℤ) - 2 * (if u i then 1 else 0) := by
    cases u i <;> decide
  simp only [score,h,sum_sub_distrib,← mul_sum,sum_boole]
  simp

theorem ball_eq (n : ℕ) : ball n = cap n := by
  ext u
  simp only [ball,cap,mem_filter,mem_univ,true_and,score_eq,mem_biUnion,mem_range,
    mem_image,mem_powersetCard,subset_univ]
  constructor
  · rintro ⟨k,hk,s,he,rfl⟩
    have hs : (univ.filter fun i => maskOf s i) = s := by ext; simp [maskOf]
    rw [hs]
    omega
  · intro h
    refine ⟨_,?_,univ.filter (fun i => u i),rfl,?_⟩
    · omega
    · funext i
      simp [maskOf]

def translate (a b : Mask n) (i : Fin n) (d : Bool) (u : Mask n) : Mask n :=
  fun x => d ^^ a (back i x) ^^ b (fore i x) ^^ u x

def keep (a b : Mask n) : Finset (Mask n) :=
  univ.biUnion fun i => univ.biUnion fun d => (ball n).image (translate a b i d)

lemma invol (a b : Mask n) (i : Fin n) (d : Bool) :
    Function.Involutive (translate a b i d) := by
  intro c
  funext x
  unfold translate
  cases d <;> cases a (back i x) <;> cases b (fore i x) <;> cases c x <;> decide

lemma align (a b c : Mask n) (i : Fin n) (d : Bool) :
    score (translate a b i d c) = sign d * row a b c i := by
  unfold score row
  rw [mul_sum]
  apply sum_congr rfl
  intro x _
  unfold translate
  cases d <;> cases a (back i x) <;> cases b (fore i x) <;> cases c x <;> decide

lemma low {a b c : Mask n} (h : c ∉ keep a b) (i : Fin n) :
    21 * |row a b c i| < n := by
  have hlt (d : Bool) : 21 * (sign d * row a b c i) < n := by
    by_contra! hc
    apply h
    refine mem_biUnion.mpr ⟨i,mem_univ _,mem_biUnion.mpr
      ⟨d,mem_univ _,mem_image.mpr ⟨translate a b i d c,?_,invol a b i d c⟩⟩⟩
    rw [ball_eq]
    exact mem_filter.mpr ⟨mem_univ _,by rw [align];exact hc⟩
  have h1 := hlt true
  have h2 := hlt false
  simp [sign] at h1 h2
  rw [abs_eq_max_neg]
  omega

def packed (n : ℕ) : ℤ := ∑ a : Mask n, ∑ b, ∑ c ∈ keep a b, charge a b c

def cost (n : ℕ) := ∑ _a : Mask n, ∑ _b : Mask n, n * 2 * (ball n).card

end TorusFilter

/- State count via a one-dimensional exponential moment. -/

noncomputable section
namespace TorusFilter
open Finset Real
variable {n : ℕ}

lemma mgf (n : ℕ) (t : ℝ) :
    (∑ u : Mask n, exp (t * (score u:ℝ))) = (2 * Real.cosh t)^n := by
  calc
    _ = ∏ _ : Fin n, ∑ d : Bool, exp (t * (sign d:ℝ)) := by
      rw [Fintype.prod_sum]
      apply sum_congr rfl
      intro u _
      rw [score,Int.cast_sum,mul_sum,Real.exp_sum]
    _ = _ := by simp [sign,Real.cosh_eq, add_comm]; ring

lemma ball_count (n : ℕ) :
    ((ball n).card:ℝ) ≤ (2 * exp (-(1/882:ℝ)))^n := by
  let t := (1:ℝ)/21
  have h := calc
    exp ((n:ℝ)/441) * (ball n).card = ∑ _ ∈ ball n, exp ((n:ℝ)/441) := by
      rw [sum_const,nsmul_eq_mul,mul_comm]
    _ ≤ ∑ u ∈ ball n, exp (t * (score u:ℝ)) := by
      apply sum_le_sum
      intro u hu
      rw [ball_eq] at hu
      have h : (n:ℝ) ≤ 21 * score u := by exact_mod_cast (mem_filter.mp hu).2
      apply exp_le_exp.mpr
      unfold t
      linarith
    _ ≤ ∑ u : Mask n, exp (t * (score u:ℝ)) :=
      sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => (exp_pos _).le
    _ = (2 * Real.cosh t)^n := mgf n t
    _ ≤ (2 * exp (t^2/2))^n := pow_le_pow_left₀
      (mul_nonneg (by norm_num) (Real.cosh_pos _).le) (by gcongr;exact cosh_le_exp_half_sq _) _
  apply le_of_mul_le_mul_left _ (exp_pos ((n:ℝ)/441))
  apply h.trans
  rw [mul_pow,mul_pow,← Real.exp_nat_mul,← Real.exp_nat_mul,mul_left_comm,← exp_add]
  apply le_of_eq
  congr 2
  unfold t
  ring

theorem retained_le_cost (n : ℕ) :
    (∑ a : Mask n, ∑ b, (keep a b).card) ≤ cost n := by
  apply sum_le_sum
  intro a _
  apply sum_le_sum
  intro b _
  refine card_biUnion_le.trans ?_
  apply le_trans (b:= ∑ _i : Fin n, ∑ _d : Bool, (ball n).card) ?_ ?_
  · apply sum_le_sum
    intro i _
    exact card_biUnion_le.trans (sum_le_sum fun _ _ => card_image_le)
  · simp [mul_assoc]

def base := 8 * exp (-(1/882:ℝ))

theorem base_lt : base < 7.991 := by
  rw [base,Real.exp_neg,← div_eq_mul_inv,div_lt_iff₀ (exp_pos _)]
  linarith [Real.add_one_le_exp ((1:ℝ)/882)]

theorem cost_bound (n : ℕ) :
    (cost n:ℝ) ≤ 2*n*base^n := by
  simp only [cost, sum_const, nsmul_eq_mul, card_univ, Mask, Fintype.card_fun, Fintype.card_bool,
    Fintype.card_fin,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
  have h := ball_count n
  calc
    _ ≤ 2^n * (2^n * (n * 2 * (2 * exp (-(1/882:ℝ)))^n)) := by gcongr
    _ = _ := by
      rw [base, show (8:ℝ) = 2*2*2 by norm_num]
      simp only [mul_pow]
      ring

end TorusFilter
end

/- Bounds for discarded terms, in the original normalization. -/

namespace TorusFilter
open Finset
variable {n : ℕ}

lemma omitted {a b c : Mask n} (h : c ∉ keep a b) :
    |(charge a b c : ℝ)| ≤ ((n:ℝ)/21)^n := by
  rw [← Int.cast_abs,charge,abs_mul,abs_mul,abs_mul,parity_abs,parity_abs,
    parity_abs,one_mul,one_mul,one_mul,abs_prod,Int.cast_prod]
  apply le_trans (b:=∏ _ : Fin n, (n:ℝ)/21) ?_ (by simp [div_pow])
  apply prod_le_prod
  · exact fun _ _ => by positivity
  · intro i _
    have h0 : 21 * (|(row a b c i)|:ℤ) < n := low h i
    have h1 : (21:ℝ) * ((|(row a b c i)|:ℤ):ℝ) < n := by exact_mod_cast h0
    linarith

lemma summed {ι : Type} (s : Finset ι) (f : ι → ℤ) (a : ℝ)
    (h : ∀ x ∈ s, |(f x:ℝ)| ≤ a) : |((∑ x ∈ s, f x:ℤ):ℝ)| ≤ s.card * a := by
  rw [Int.cast_sum]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  simpa only [sum_const,nsmul_eq_mul] using (sum_le_sum h)

lemma spatial (a b : Mask n) :
    |(((∑ c, charge a b c) - ∑ c ∈ keep a b, charge a b c : ℤ):ℝ)| ≤
      2^n * ((n:ℝ)/21)^n := by
  have h := sum_sdiff (s₁:=keep a b) (s₂:=univ) (f:=charge a b) (subset_univ _)
  rw [← h,add_sub_cancel_right]
  apply (summed _ _ _ (fun c hc => omitted (mem_sdiff.mp hc).2)).trans
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  have hc : (univ \ keep a b).card ≤ 2^n :=
    (card_le_univ _).trans (by simp [Mask])
  exact_mod_cast hc

lemma tail_bound (n : ℕ) :
    |((total n - packed n:ℤ):ℝ)| ≤ 8^n * ((n:ℝ)/21)^n := by
  unfold total packed
  simp only [← sum_sub_distrib]
  apply (summed _ _ _ (fun a _ => summed _ _ _ (fun b _ => spatial a b))).trans
  simp only [card_univ,Mask,Fintype.card_fun,Fintype.card_bool,Fintype.card_fin,
    Nat.cast_pow,Nat.cast_ofNat]
  rw [show (8:ℝ) = 2*2*2 by norm_num]
  simp only [mul_pow]
  exact le_of_eq (by ring)

def radius (n : ℕ) : ℚ := ((n:ℚ)/21)^n

def major (n : ℕ) : ℚ := (packed n:ℚ) / 8^n + radius n

theorem major_bound (n : ℕ) :
    (Green97.numToroidalQueens n:ℝ) ≤ major n ∧
      (major n:ℝ) ≤ Green97.numToroidalQueens n + 2 * radius n := by
  have h := tail_bound n
  rw [formula,Int.cast_sub,Int.cast_mul,Int.cast_pow,Int.cast_ofNat,Int.cast_natCast,
    abs_le] at h
  unfold major radius
  push_cast
  have hp : 0 < (8:ℝ)^n := by positivity
  constructor
  · rw [← sub_le_iff_le_add,le_div_iff₀ hp]
    linarith
  · rw [← le_sub_iff_add_le,div_le_iff₀ hp]
    linarith

end TorusFilter

/- Self-certification and the eventual size under the known root asymptotic. -/

namespace TorusFilter
open Filter Asymptotics Topology

def accepts (n : ℕ) : Prop := radius n ≤ (99/100:ℚ)^n * major n

instance (n : ℕ) : Decidable (accepts n) := by unfold accepts; infer_instance

def approx (n : ℕ) : ℚ := if accepts n then major n else (total n:ℚ)/8^n

theorem error (n : ℕ) :
    (Green97.numToroidalQueens n:ℝ) ≤ approx n ∧
      (approx n:ℝ) ≤ Green97.numToroidalQueens n + 2 * (99/100:ℝ)^n * (approx n:ℝ) := by
  unfold approx
  split
  next h =>
    refine ⟨(major_bound n).1,(major_bound n).2.trans ?_⟩
    have he : (radius n:ℝ) ≤ (99/100:ℝ)^n * (major n:ℝ) := by
      unfold accepts at h
      have hcast := (Rat.cast_le (K:=ℝ)).mpr h
      push_cast at hcast
      exact hcast
    linarith
  next =>
    rw [formula]
    push_cast
    rw [mul_div_cancel_left₀ _ (by positivity : (8:ℝ)^n ≠ 0)]
    exact ⟨le_rfl,le_add_of_nonneg_right (by positivity)⟩

theorem asymptotic :
    (fun n : ℕ => (Green97.numToroidalQueens n:ℝ)) ~[atTop] (fun n => (approx n:ℝ)) := by
  apply IsLittleO.of_bound
  intro c hc
  have ht : Tendsto (fun n : ℕ => 2 * (99/100:ℝ)^n) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num : (0:ℝ) ≤ 99/100) (by norm_num)).const_mul 2
  filter_upwards [ht.eventually (gt_mem_nhds hc)] with n hn
  obtain ⟨hl,hu⟩ := error n
  have hp := (Nat.cast_nonneg _).trans hl
  change ‖(Green97.numToroidalQueens n:ℝ) - approx n‖ ≤ c * ‖(approx n:ℝ)‖
  rw [norm_sub_rev,Real.norm_of_nonneg (sub_nonneg.mpr hl),Real.norm_of_nonneg hp]
  exact le_trans (by linarith : _ ≤ 2 * (99/100:ℝ)^n * (approx n:ℝ))
    (mul_le_mul_of_nonneg_right hn.le hp)

theorem accepts_of_root {n : ℕ} (hn : 0 < n)
    (h : (100:ℝ)/2079 ≤ (Green97.numToroidalQueens n:ℝ) ^ ((1:ℝ)/n) / n) :
    accepts n := by
  have hp : (0:ℝ) < n := by positivity
  have hm := pow_le_pow_left₀ (by positivity) ((le_div_iff₀ hp).mp h) n
  rw [← Real.rpow_mul_natCast (by positivity),one_div,inv_mul_cancel₀ hp.ne',
    Real.rpow_one] at hm
  have ha : (radius n:ℝ) ≤ (99/100:ℝ)^n * (major n:ℝ) := by
    apply le_trans _ (mul_le_mul_of_nonneg_left (hm.trans (major_bound n).1) (by positivity))
    unfold radius
    push_cast
    rw [← mul_pow]
    exact le_of_eq (by congr 1;ring)
  unfold accepts
  apply (Rat.cast_le (K:=ℝ)).mp
  push_cast
  exact ha

theorem eventual_savings (h :
    Tendsto (fun n : ℕ => (Green97.numToroidalQueens n : ℝ) ^ ((1:ℝ)/n) / n) Green97.toroidalDegrees
      (𝓝 (Real.exp (-3)))) :
    ∀ᶠ n in Green97.toroidalDegrees, accepts n ∧
      approx n = major n ∧ (cost n:ℝ) ≤ 2*n*base^n := by
  have h0 : (100:ℝ)/2079 < Real.exp (-3) := by
    rw [Real.exp_neg,lt_inv_comm₀ (by norm_num) (Real.exp_pos _),
      show (3:ℝ) = ↑(3:ℕ) * (1:ℝ) by norm_num,Real.exp_nat_mul]
    have ht := pow_lt_pow_left₀ Real.exp_one_lt_d9 (Real.exp_pos _).le (by decide : 3 ≠ 0)
    norm_num at *
    linarith
  have hn : ∀ᶠ n in Green97.toroidalDegrees, 0 < n :=
    (eventually_gt_atTop 0).filter_mono inf_le_left
  filter_upwards [hn,h.eventually (lt_mem_nhds h0)] with n hn hv
  have ha := accepts_of_root hn hv.le
  exact ⟨ha,if_pos ha,cost_bound n⟩

end TorusFilter

noncomputable def OMA.answer : ℕ → ℝ := fun n => (TorusFilter.approx n:ℝ)

theorem OMA.solution : Green97.green_97.variants.toroidal.answer = OMA.answer →
    type_of% @Green97.green_97.variants.toroidal := by
  intro h
  rw [h]
  exact TorusFilter.asymptotic.mono inf_le_left
