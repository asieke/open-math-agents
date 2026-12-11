import FormalConjectures.GreensOpenProblems.«92»

/-!
# Trace reconstruction by a weighted subsequence overlap statistic

For every word x let c(x,u) be the number of embeddings of u as a subsequence of x.
For each tuple y of m words set v(x) = w(x) ∏ⱼ c(x,yⱼ), with weights of the form
w(x) = 2^h(x), 0 ≤ h(x) ≤ 200 n. Write s = ∑ₓ v(x). Sum the collision impurity
s - (∑ₓ v(x)²)/s over y, divide by (2^n)^m ∑ₓ w(x), and take the largest value
among these weights. Call this ρ(n,m).

The answer is 1 + ∑_{j=0}^{n+3} 3^j ρ(n,3^j). For n ≥ 1 we prove the two-sided
bounds numTraces(n)/12000 ≤ answer(n) ≤ 9 numTraces(n).

The arithmetic uses just n+4 scales, at most (200n+1)^(2^n) weight tables, and
at most (2^(n+1)-1)^m tuples of subsequences per table at scale m.
There is no search over decoders. This is a finite, expensive rate formula.
Whether it simplifies to a familiar elementary order of growth remains open.

For the first inequality, small impurity gives low weighted error for every
table. Multiplicative weights and voting turn this into simultaneous success.
For the second inequality, independent triple majority contracts the error
fast enough to make the weighted tail of the series geometric.
-/

namespace TraceOverlap
open Finset

abbrev Word (n : ℕ) := Fin n → Bool
abbrev Mask (n : ℕ) := Finset (Fin n)
abbrev Draw (n m : ℕ) := Fin m → Mask n
abbrev Output (m : ℕ) := Fin m → List Bool
abbrev Decoder (n m : ℕ) := Output m → Word n
abbrev Profile (n : ℕ) := Word n → Fin (200*n+1)

variable {n m : ℕ}

def subseq (x : Word n) (S : Mask n) : List Bool :=
  ((List.finRange n).filter fun i => decide (i ∈ S)).map x

def alphabet (n : ℕ) : Finset (List Bool) :=
  univ.biUnion (fun x : Word n => univ.image (subseq x))

def outputs (n m : ℕ) : Finset (Output m) :=
  Fintype.piFinset fun _ => alphabet n

def embeddings (x : Word n) (u : List Bool) : ℕ :=
  (univ.filter (fun S : Mask n => subseq x S = u)).card

noncomputable def likelihood (x : Word n) (y : Output m) : ℝ :=
  ∏ j, (embeddings x (y j) : ℝ)

noncomputable def mass (w : Word n → ℝ) (y : Output m) (x : Word n) : ℝ :=
  w x * likelihood x y

noncomputable def impurity (v : Word n → ℝ) : ℝ :=
  (∑ x, v x) - (∑ x, v x ^ 2) / (∑ x, v x)

noncomputable def volume (n m : ℕ) : ℝ := ((2 : ℝ) ^ n) ^ m

noncomputable def overlap (n m : ℕ) (w : Word n → ℝ) : ℝ :=
  (∑ y ∈ outputs n m, impurity (mass w y)) / (volume n m * ∑ x, w x)

noncomputable def weights (h : Profile n) (x : Word n) : ℝ := 2 ^ (h x).val

noncomputable def rho (n m : ℕ) : ℝ :=
  (univ : Finset (Profile n)).sup' univ_nonempty (fun h => overlap n m (weights h))

noncomputable def rate (n : ℕ) : ℝ :=
  1 + ∑ j ∈ range (n+4), (3 : ℝ)^j * rho n (3^j)

def observed (x : Word n) (s : Draw n m) : Output m :=
  fun j => subseq x (s j)

noncomputable def fail (R : Decoder n m) (x : Word n) (s : Draw n m) : ℝ :=
  if R (observed x s) = x then 0 else 1

noncomputable def risk (R : Decoder n m) (x : Word n) : ℝ :=
  (∑ s, fail R x s) / volume n m

def Good (n m : ℕ) (e : ℝ) : Prop :=
  ∃ R : Decoder n m, ∀ x, risk R x ≤ e

lemma vol_pos (n m : ℕ) : 0 < volume n m := by unfold volume; positivity

lemma vol_card (n m : ℕ) : (Fintype.card (Draw n m) : ℝ) = volume n m := by
  simp [Draw, Mask, volume, Fintype.card_finset]

lemma risk_nonneg (R : Decoder n m) (x : Word n) : 0 ≤ risk R x := by
  apply div_nonneg _ (vol_pos n m).le
  apply sum_nonneg
  intro s _
  unfold fail
  split <;> norm_num

lemma risk_le_one (R : Decoder n m) (x : Word n) : risk R x ≤ 1 := by
  apply (div_le_iff₀ (vol_pos n m)).mpr
  calc
    _ ≤ ∑ _s : Draw n m, (1 : ℝ) := by
      apply sum_le_sum
      intro s _
      unfold fail
      split <;> norm_num
    _ = _ := by simp [volume]

lemma success_risk (R : Decoder n m) (x : Word n) :
    Green92.successProb R x + risk R x = 1 := by
  unfold Green92.successProb risk
  rw [vol_card, ← add_div, div_eq_iff (vol_pos n m).ne', one_mul, ← sum_boole,
    ← sum_add_distrib]
  calc
    _ = ∑ _s : Draw n m, (1 : ℝ) := by
      apply sum_congr rfl
      intro s _
      change (if R (observed x s) = x then (1 : ℝ) else 0) + fail R x s = 1
      unfold fail
      split <;> norm_num
    _ = _ := by simp [volume]

lemma observed_mem (x : Word n) (s : Draw n m) : observed x s ∈ outputs n m := by
  apply Fintype.mem_piFinset.mpr
  intro j
  exact mem_biUnion.mpr ⟨x, mem_univ _, mem_image_of_mem _ (mem_univ (s j))⟩

lemma likelihood_eq (x : Word n) (y : Output m) :
    likelihood x y = ∑ s : Draw n m, if observed x s = y then (1 : ℝ) else 0 := by
  unfold likelihood embeddings
  simp_rw [← Finset.sum_boole]
  rw [Fintype.prod_sum]
  apply sum_congr rfl
  intro s _
  rw [Finset.prod_boole]
  simp only [mem_univ, forall_const, funext_iff, observed]

lemma likelihood_sum (x : Word n) (f : Output m → ℝ) :
    ∑ y ∈ outputs n m, likelihood x y * f y = ∑ s : Draw n m, f (observed x s) := by
  simp_rw [likelihood_eq, Finset.sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro s _
  simp [ite_mul, observed_mem]

lemma impurity_nonneg {v : Word n → ℝ} (hv : ∀ x, 0 ≤ v x) :
    0 ≤ impurity v := by
  let S := ∑ x, v x
  have hs : 0 ≤ S := sum_nonneg fun i _ => hv i
  by_cases h : S = 0
  · simp [impurity, ← show S = ∑ x, v x from rfl, h]
  apply sub_nonneg.mpr
  apply (div_le_iff₀ (lt_of_le_of_ne hs (Ne.symm h))).mpr
  change ∑ x, v x ^ 2 ≤ S * S
  calc
    _ ≤ ∑ x, v x * S := by
      apply sum_le_sum
      intro i hi
      rw [sq]
      exact mul_le_mul_of_nonneg_left (single_le_sum (f := v) (fun j _ => hv j) hi) (hv i)
    _ = _ := (sum_mul ..).symm

lemma impurity_lower {v : Word n → ℝ} (hv : ∀ x, 0 ≤ v x)
    (i : Word n) (hi : ∀ j, v j ≤ v i) :
    (∑ x, v x) - v i ≤ impurity v := by
  let S := ∑ x, v x
  have hs : 0 ≤ S := sum_nonneg fun i _ => hv i
  apply sub_le_sub_left
  by_cases h : S = 0
  · change (∑ x, v x ^ 2) / S ≤ v i
    rw [h, div_zero]
    exact hv i
  apply (div_le_iff₀ (lt_of_le_of_ne hs (Ne.symm h))).mpr
  rw [show S = ∑ x, v x from rfl, Finset.mul_sum]
  exact sum_le_sum (fun j _ => by rw [sq]; exact mul_le_mul_of_nonneg_right (hi j) (hv j))

lemma impurity_upper {v : Word n → ℝ} (hv : ∀ x, 0 ≤ v x)
    (i : Word n) : impurity v ≤ 2 * ((∑ x, v x) - v i) := by
  let S := ∑ x, v x
  have hs : 0 ≤ S := sum_nonneg fun j _ => hv j
  have hi : v i ≤ S := single_le_sum (f := v) (fun j _ => hv j) (mem_univ i)
  change S - (∑ x, v x ^ 2) / S ≤ 2 * (S - v i)
  rcases hs.eq_or_lt with h | h
  · rw [← h, div_zero]
    linarith
  have hsq : v i ^ 2 ≤ ∑ x, v x ^ 2 :=
    single_le_sum (f := fun j => v j ^ 2) (fun j _ => sq_nonneg _) (mem_univ i)
  rw [sub_le_comm, le_div_iff₀ h]
  nlinarith [sq_nonneg (S - v i)]

lemma weighted_error (w : Word n → ℝ) (R : Decoder n m) :
    ∑ y ∈ outputs n m, ((∑ x, mass w y x) - mass w y (R y)) =
      (∑ x, w x * risk R x) * volume n m := by
  let f (x : Word n) (y : Output m) : ℝ := if R y = x then 0 else 1
  have hf (y : Output m) : (∑ x, mass w y x) - mass w y (R y) =
      ∑ x, w x * (likelihood x y * f x y) := by
    calc
      _ = ∑ x, (mass w y x - if R y = x then mass w y x else 0) := by
        rw [sum_sub_distrib, Fintype.sum_ite_eq]
      _ = _ := by
        apply sum_congr rfl
        intro x _
        by_cases h : R y = x <;> simp [mass, f, h]
  simp_rw [hf]
  rw [sum_comm, Finset.sum_mul]
  apply sum_congr rfl
  intro x _
  rw [← Finset.mul_sum, likelihood_sum, mul_assoc, risk, div_mul_cancel₀ _ (vol_pos n m).ne']
  rfl

lemma mass_nonneg {w : Word n → ℝ} (hw : ∀ x, 0 ≤ w x)
    (y : Output m) (x : Word n) : 0 ≤ mass w y x := by
  exact mul_nonneg (hw x) (prod_nonneg fun _ _ => Nat.cast_nonneg _)

lemma weights_pos (h : Profile n) (x : Word n) : 0 < weights h x := by
  unfold weights
  positivity

lemma total_pos (h : Profile n) : 0 < ∑ x, weights h x :=
  sum_pos (fun x _ => weights_pos h x) univ_nonempty

lemma rho_nonneg (n m : ℕ) : 0 ≤ rho n m := by
  let h : Profile n := fun _ => 0
  apply le_trans _ (Finset.le_sup' (fun p => overlap n m (weights p)) (mem_univ h))
  exact div_nonneg (sum_nonneg fun y _ =>
    impurity_nonneg (mass_nonneg (fun x => (weights_pos h x).le) y))
    (mul_pos (vol_pos n m) (total_pos h)).le

lemma rho_bound {e : ℝ} (hgood : Good n m e) : rho n m ≤ 2 * e := by
  obtain ⟨R, hR⟩ := hgood
  apply (sup'_le_iff _ _).mpr
  intro h _
  apply (div_le_iff₀ (mul_pos (vol_pos n m) (total_pos h))).mpr
  calc
    _ ≤ ∑ y ∈ outputs n m, 2 * ((∑ x, mass (weights h) y x) - mass (weights h) y (R y)) :=
      sum_le_sum fun y _ => impurity_upper (mass_nonneg (fun x => (weights_pos h x).le) y) (R y)
    _ = 2 * ((∑ x, weights h x * risk R x) * volume n m) := by
      rw [← Finset.mul_sum, weighted_error]
    _ ≤ 2 * ((∑ x, weights h x * e) * volume n m) := by
      have := vol_pos n m
      gcongr with i
      · exact (weights_pos h _).le
      · exact hR _
    _ = _ := by rw [← Finset.sum_mul]; ring

lemma weighted_decoder (h : Profile n) (m : ℕ) :
    ∃ R : Decoder n m, ∑ x, weights h x * risk R x ≤ rho n m * ∑ x, weights h x := by
  have hex (y : Output m) : ∃ i, ∀ x, mass (weights h) y x ≤ mass (weights h) y i := by
    obtain ⟨i, _, hi⟩ := exists_max_image univ (mass (weights h) y) univ_nonempty
    exact ⟨i, fun x => hi x (mem_univ _)⟩
  choose R hR using hex
  refine ⟨R, ?_⟩
  apply le_of_mul_le_mul_right _ (vol_pos n m)
  rw [← weighted_error]
  have ho : overlap n m (weights h) ≤ rho n m :=
    Finset.le_sup' (fun p => overlap n m (weights p)) (mem_univ h)
  calc
    _ ≤ ∑ y ∈ outputs n m, impurity (mass (weights h) y) :=
      sum_le_sum fun y _ => impurity_lower (mass_nonneg (fun x => (weights_pos h x).le) y) _ (hR y)
    _ ≤ rho n m * (volume n m * ∑ x, weights h x) :=
      (div_le_iff₀ (mul_pos (vol_pos n m) (total_pos h))).mp ho
    _ = _ := by ring
end TraceOverlap

/- The deterministic conversion from small overlap to uniform success. -/

namespace TraceOverlap
open Finset
variable {n m k : ℕ}

/-- Number of rounds in which the word has error greater than one in forty. -/
noncomputable def losses (D : Fin k → Decoder n m) (x : Word n) : ℕ :=
  ∑ i, if 1/40 < risk (D i) x then 1 else 0

lemma losses_le (D : Fin k → Decoder n m) (x : Word n) : losses D x ≤ k := by
  calc
    _ ≤ ∑ _i : Fin k, (1 : ℕ) := sum_le_sum fun i _ => by split <;> decide
    _ = k := by simp

lemma risk_sum (D : Fin k → Decoder n m) (x : Word n) :
    ∑ i, risk (D i) x ≤ (k : ℝ)/40 + (losses D x : ℝ) := by
  unfold losses
  push_cast
  have h (i : Fin k) :
      risk (D i) x ≤ 1/40 + if 1/40 < risk (D i) x then (1 : ℝ) else 0 := by
    split
    · linarith [risk_le_one (D i) x]
    · linarith
  simpa [sum_add_distrib, div_eq_mul_inv] using sum_le_sum (s := univ) (fun i _ => h i)

lemma losses_cons (D : Fin k → Decoder n m) (R : Decoder n m) (x : Word n) :
    losses (Fin.cons R D : Fin (k+1) → Decoder n m) x =
    (if 1/40 < risk R x then 1 else 0) + losses D x := by
  unfold losses
  rw [Fin.sum_univ_succ]
  simp

lemma boost (hr : rho n m ≤ 1/4000) (k : ℕ) (hk : k ≤ 200*n) :
    ∃ D : Fin k → Decoder n m, (∑ x, (2 : ℝ) ^ losses D x) ≤ 2^n * (101/100 : ℝ)^k := by
  induction k with
  | zero =>
    refine ⟨Fin.elim0, ?_⟩
    simp [losses, Word]
  | succ k ih =>
    obtain ⟨D, hD⟩ := ih (by omega)
    let h : Profile n := fun x => ⟨losses D x, by have := losses_le D x; omega⟩
    obtain ⟨R, hR⟩ := weighted_decoder h m
    refine ⟨Fin.cons R D, ?_⟩
    have hg (x : Word n) :
        (2 : ℝ) ^ losses (Fin.cons R D : Fin (k+1) → Decoder n m) x ≤
          weights h x + 40 * (weights h x * risk R x) := by
      rw [losses_cons, pow_add]
      change (2 : ℝ) ^ _ * weights h x ≤ _
      split
      next hx =>
        rw [pow_one]
        nlinarith [mul_le_mul_of_nonneg_left hx.le (weights_pos h x).le]
      next =>
        rw [pow_zero, one_mul]
        exact le_add_of_nonneg_right (mul_nonneg (by norm_num)
          (mul_nonneg (weights_pos h x).le (risk_nonneg _ _)))
    calc
      _ ≤ ∑ x, (weights h x + 40 * (weights h x * risk R x)) :=
        sum_le_sum fun x _ => hg x
      _ = (∑ x, weights h x) + 40 * ∑ x, weights h x * risk R x := by
        rw [sum_add_distrib, ← Finset.mul_sum]
      _ ≤ (∑ x, weights h x) * (101/100) := by
        linarith [hR.trans (mul_le_mul_of_nonneg_right hr (total_pos h).le)]
      _ ≤ _ := by
        rw [pow_succ (101/100 : ℝ), ← mul_assoc]
        exact mul_le_mul_of_nonneg_right hD (by norm_num)

lemma losses_bound (D : Fin (200*n) → Decoder n m)
    (hD : (∑ x, (2 : ℝ) ^ losses D x) ≤ 2^n * (101/100 : ℝ)^(200*n))
    (x : Word n) : losses D x ≤ 4*n := by
  have h : (2 : ℝ) ^ losses D x ≤ 2 ^ (4*n) := by
    calc
      _ ≤ ∑ y, (2 : ℝ) ^ losses D y := single_le_sum (f := fun y => (2 : ℝ) ^ losses D y)
          (fun _ _ => by positivity) (mem_univ x)
      _ ≤ _ := hD
      _ ≤ _ := by
        rw [pow_mul, ← mul_pow, pow_mul]
        exact pow_le_pow_left₀ (by positivity) (by norm_num) _
  exact (pow_le_pow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).mp h

noncomputable def votes (D : Fin k → Decoder n m) (y : Output m) (x : Word n) : ℝ :=
  ∑ i, if D i y = x then 1 else 0

lemma vote_risk (D : Fin k → Decoder n m) :
    ∃ R : Decoder n m, ∀ x, (k : ℝ) * risk R x ≤ 2 * ∑ i, risk (D i) x := by
  have hex (y : Output m) : ∃ a, ∀ x, votes D y x ≤ votes D y a := by
    obtain ⟨a, _, h⟩ := exists_max_image univ (votes D y) univ_nonempty
    exact ⟨a, fun x => h x (mem_univ _)⟩
  choose R hR using hex
  refine ⟨R, fun x => ?_⟩
  have hs (s : Draw n m) : (k : ℝ) * fail R x s ≤ 2 * ∑ i, fail (D i) x s := by
    unfold fail
    by_cases h : R (observed x s) = x
    · rw [if_pos h, mul_zero]
      exact mul_nonneg (by norm_num) (sum_nonneg fun i _ => by split <;> norm_num)
    rw [if_neg h, mul_one]
    let y := observed x s
    have hsum : (k : ℝ) = votes D y x + ∑ i, fail (D i) x s := by
      unfold votes fail
      rw [← sum_add_distrib]
      have he (i : Fin k) : (if D i y = x then (1 : ℝ) else 0) +
          (if D i (observed x s) = x then 0 else 1) = 1 := by
        unfold y
        split <;> norm_num
      simp_rw [he]
      simp
    have hle : votes D y (R y) ≤ ∑ i, fail (D i) x s := by
      apply sum_le_sum
      intro i _
      change (if D i y = R y then (1 : ℝ) else 0) ≤ if D i y = x then 0 else 1
      have he : R y ≠ x := h
      split_ifs <;> norm_num; grind
    change (k : ℝ) ≤ 2 * ∑ i, fail (D i) x s
    linarith [hR y x]
  unfold risk
  rw [← Finset.sum_div, ← mul_div_assoc, ← mul_div_assoc, sum_comm (s := univ) (t := univ)
    (f := fun (i : Fin k) (s : Draw n m) => fail (D i) x s)]
  exact div_le_div_of_nonneg_right (by
    rw [Finset.mul_sum, Finset.mul_sum]
    exact sum_le_sum fun s _ => hs s) (vol_pos n m).le

lemma decode_of_small (hn : 1 ≤ n) (hr : rho n m ≤ 1/4000) : Good n m (1/10) := by
  obtain ⟨D, hD⟩ := boost hr (200*n) le_rfl
  obtain ⟨R, hR⟩ := vote_risk D
  refine ⟨R, fun x => ?_⟩
  have hl : (losses D x : ℝ) ≤ 4*(n : ℝ) := by exact_mod_cast losses_bound D hD x
  have h₁ := hR x
  have h₂ := risk_sum D x
  push_cast at h₁ h₂
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (n : ℝ))
  linarith [(show 0 ≤ (n : ℝ) by positivity)]

end TraceOverlap

/- Independent blocks and amplification. -/

namespace TraceOverlap
open Finset
variable {n m k : ℕ}

lemma append_sum (f : Draw n (m+k) → ℝ) :
    ∑ s, f s = ∑ a : Draw n m, ∑ b : Draw n k, f (Fin.append a b) := by
  rw [← (Fin.appendEquiv m k).sum_comp f, Fintype.sum_prod_type]
  rfl

lemma vol_add (n m k : ℕ) : volume n (m+k) = volume n m * volume n k :=
  pow_add _ _ _

lemma Good.mono {e : ℝ} (h : Good n m e) (hk : m ≤ k) : Good n k e := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
  obtain ⟨R, hR⟩ := h
  let R' : Decoder n (m+d) := fun y => R (fun i => y (Fin.castAdd d i))
  refine ⟨R', fun x => ?_⟩
  have he (a : Draw n m) (b : Draw n d) : fail R' x (Fin.append a b) = fail R x a := by
    simp only [fail, R', observed, Fin.append_left]
    rfl
  have hd := vol_pos n d
  have hm := vol_pos n m
  calc
    risk R' x = risk R x := by
      unfold risk
      rw [append_sum, vol_add]
      simp_rw [he, sum_const, card_univ, nsmul_eq_mul, vol_card, ← mul_sum]
      field_simp
    _ ≤ e := hR x

def majority (a b c : Word n) : Word n := if a = b then a else c

def repeatThree (R : Decoder n m) : Decoder n (m+m+m) :=
  fun y => majority
    (R fun i => y (Fin.castAdd m (Fin.castAdd m i)))
    (R fun i => y (Fin.castAdd m (Fin.natAdd m i)))
    (R fun i => y (Fin.natAdd (m+m) i))

lemma majority_bound (a b c x : Word n) :
    (if majority a b c = x then (0 : ℝ) else 1) ≤
    (if a = x then (0 : ℝ) else 1) * (if b = x then 0 else 1) +
    (if a = x then (0 : ℝ) else 1) * (if c = x then 0 else 1) +
    (if b = x then (0 : ℝ) else 1) * (if c = x then 0 else 1) := by
  unfold majority
  split_ifs <;> norm_num <;> grind

lemma sum_three (f : Draw n m → ℝ) :
    (∑ a, ∑ b, ∑ c, (f a * f b + f a * f c + f b * f c)) =
      3 * volume n m * (∑ a, f a)^2 := by
  simp only [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, vol_card, ← mul_sum,
    ← sum_mul]
  ring

lemma triple_bound (R : Decoder n m) (x : Word n) :
    risk (repeatThree R) x ≤ 3 * risk R x ^ 2 := by
  have h (a b c : Draw n m) :
      fail (repeatThree R) x (Fin.append (Fin.append a b) c) ≤
        fail R x a * fail R x b + fail R x a * fail R x c + fail R x b * fail R x c := by
    simp only [fail, observed, repeatThree, Fin.append_left, Fin.append_right]
    exact
      majority_bound (R (observed x a)) (R (observed x b)) (R (observed x c)) x
  unfold risk
  rw [append_sum, append_sum (m := m) (k := m), vol_add, vol_add]
  have hv := vol_pos n m
  calc
    _ ≤ (∑ a, ∑ b, ∑ c, (fail R x a * fail R x b + fail R x a * fail R x c +
        fail R x b * fail R x c)) / (volume n m * volume n m * volume n m) := by
      exact div_le_div_of_nonneg_right (sum_le_sum fun a _ =>
        sum_le_sum fun b _ => sum_le_sum fun c _ => h a b c) (by positivity)
    _ = _ := by
      rw [sum_three]
      field_simp

lemma Good.triple {e : ℝ} (h : Good n m e) : Good n (3*m) (3*e^2) := by
  obtain ⟨R, hR⟩ := h
  rw [show 3*m=m+m+m by omega]
  refine ⟨repeatThree R, fun x => (triple_bound R x).trans ?_⟩
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (risk_nonneg _ _) (hR x) 2) (by norm_num)

lemma Good.relax {e d : ℝ} (h : Good n m e) (hed : e ≤ d) : Good n m d := by
  obtain ⟨R, hR⟩ := h
  exact ⟨R, fun x => (hR x).trans hed⟩

lemma decay {j : ℕ} (h : Good n (3^j) (1/10)) (i : ℕ) :
    Good n (3^(j+i)) ((1/10)*(3/10)^i) := by
  induction i with
  | zero => simpa using h
  | succ i ih =>
    rw [← Nat.add_assoc, pow_succ', pow_succ (3/10 : ℝ)]
    apply ih.triple.relax
    have hu : (3/10 : ℝ)^i ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    nlinarith [mul_le_mul_of_nonneg_right hu (by positivity : 0 ≤ (3/10 : ℝ)^i)]

end TraceOverlap

/- The geometric scales need only run up to 3^(n+3). -/

namespace TraceOverlap
open Finset
variable {n m : ℕ}

lemma full_unique {x z : Word n} {S : Mask n}
    (h : subseq x S = (List.finRange n).map z) : z = x := by
  let l := (List.finRange n).filter fun i => decide (i ∈ S)
  change l.map x = _ at h
  have hl : l.length = (List.finRange n).length := by
    simpa only [List.length_map] using congrArg List.length h
  have he : l = List.finRange n := List.filter_sublist.eq_of_length hl
  rw [he] at h
  simp [List.finRange, List.map_ofFn] at h
  exact h.symm

lemma full_decoder (n m : ℕ) :
    ∃ R : Decoder n m, ∀ x s, (∃ i, s i = (univ : Mask n)) → R (observed x s) = x := by
  classical
  let P (y : Output m) (x : Word n) := ∃ i, y i = (List.finRange n).map x
  let R : Decoder n m := fun y =>
    if h : ∃ x, P y x then Classical.choose h else fun _ => false
  refine ⟨R, ?_⟩
  rintro x s ⟨i, hi⟩
  have h : ∃ z, P (observed x s) z := ⟨x, i, by simp [observed, subseq, hi]⟩
  dsimp only [R]
  rw [dif_pos h]
  obtain ⟨j, hj⟩ := Classical.choose_spec h
  exact full_unique (S := s j) hj

lemma all_miss (n m : ℕ) :
    (∑ s : Draw n m, ∏ i, if s i = univ then (0 : ℝ) else 1) = ((2 : ℝ)^n - 1)^m := by
  have he : (∑ s : Mask n, if s = univ then (0 : ℝ) else 1) = (2 : ℝ)^n - 1 := by
    have hf (s : Mask n) : (if s = univ then (0 : ℝ) else 1) =
        1 - if s = univ then (1 : ℝ) else 0 := by split <;> norm_num
    simp_rw [hf]
    rw [sum_sub_distrib, Fintype.sum_ite_eq']
    simp [Mask]
  rw [← Fintype.prod_sum (fun (_ : Fin m) (s : Mask n) =>
    if s = univ then (0 : ℝ) else 1)]
  simp_rw [he]
  simp

lemma miss_bound {D : ℝ} (hd : 1 ≤ D) (hm : 9*D ≤ (m : ℝ)) :
    (D-1)^m ≤ (1/10 : ℝ) * D^m := by
  have hp : 0 < D := by linarith
  have hb := one_add_mul_le_pow (show (-2 : ℝ) ≤ 1/D by
    linarith [show 0 < 1/D by positivity]) m
  have h₁ : 10 ≤ (1 + 1/D)^m := by
    have he : 9 ≤ (m : ℝ) * (1/D) := by
      rw [← mul_div_assoc, mul_one]
      exact (le_div_iff₀ hp).mpr hm
    linarith
  have h₂ : (D-1)*(1+1/D) ≤ D := by
    field_simp
    nlinarith
  have h₃ := pow_le_pow_left₀ (mul_nonneg (sub_nonneg.mpr hd)
    (by positivity : 0 ≤ 1+1/D)) h₂ m
  rw [mul_pow] at h₃
  linarith [mul_le_mul_of_nonneg_left h₁ (pow_nonneg (sub_nonneg.mpr hd) m)]

lemma full_scale (n : ℕ) : Good n (3^(n+3)) (1/10) := by
  let M : ℕ := 3^(n+3)
  obtain ⟨R, hR⟩ := full_decoder n M
  refine ⟨R, fun x => ?_⟩
  apply (div_le_iff₀ (vol_pos n M)).mpr
  have hd : (1 : ℝ) ≤ 2^n := one_le_pow₀ (by norm_num)
  have hm : 9 * (2 : ℝ)^n ≤ M := by
    have hu : (2 : ℝ)^n ≤ 3^n := pow_le_pow_left₀ (by norm_num) (by norm_num) n
    unfold M
    push_cast
    rw [pow_add]
    linarith
  refine le_trans ?_ (miss_bound hd hm)
  rw [← all_miss]
  apply sum_le_sum
  intro s _
  by_cases h : ∃ i, s i = univ
  · rw [fail, if_pos (hR x s h)]
    exact prod_nonneg fun _ _ => by split <;> norm_num
  · push Not at h
    simp only [if_neg (h _), prod_const_one]
    unfold fail
    split <;> norm_num

lemma good_iff (n m : ℕ) : Good n m (1/10) ↔
    ∃ R : Decoder n m, ∀ x, (9/10 : ℝ) ≤ Green92.successProb R x := by
  constructor <;> rintro ⟨R, hR⟩ <;> exact ⟨R, fun x => by linarith [hR x, success_risk R x]⟩

lemma num_le (h : Good n m (1/10)) : Green92.numTraces n ≤ m :=
  Nat.sInf_le ((good_iff _ _).mp h)

lemma good_num (n : ℕ) : Good n (Green92.numTraces n) (1/10) :=
  (good_iff _ _).mpr (Nat.sInf_mem (s := {m | ∃ R : Decoder n m, ∀ x, (9/10 : ℝ) ≤
    Green92.successProb R x}) ⟨_, (good_iff _ _).mp (full_scale n)⟩)

lemma num_pos (hn : 1 ≤ n) : 0 < Green92.numTraces n := by
  by_contra! hh
  have h := good_num n
  rw [Nat.eq_zero_of_le_zero hh] at h
  obtain ⟨R, hR⟩ := h
  let y : Output 0 := Fin.elim0
  let x : Word n := fun i => !(R y i)
  have he : R y ≠ x := by
    intro h
    have hi := congrFun h ⟨0, hn⟩
    simp [x] at hi
  have hf (s : Draw n 0) : fail R x s = 1 := by
    rw [fail, show observed x s = y from Subsingleton.elim _ _, if_neg he]
  have h' := hR x
  norm_num [risk, hf, volume] at h'

end TraceOverlap

namespace TraceOverlap
open Finset

noncomputable def term (n j : ℕ) : ℝ := 3^j * rho n (3^j)

lemma term_nonneg (n j : ℕ) : 0 ≤ term n j :=
  mul_nonneg (by positivity) (rho_nonneg _ _)

lemma rate_ge (n : ℕ) : 1 ≤ rate n :=
  le_add_of_nonneg_right (sum_nonneg fun j _ => term_nonneg n j)

lemma rate_nonneg (n : ℕ) : 0 ≤ rate n := zero_le_one.trans (rate_ge n)

lemma head_sum (n k : ℕ) :
    1 + ∑ j ∈ range k, term n j ≤ (3 : ℝ)^k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ, pow_succ]
    have h := rho_bound (n := n) (m := 3^k) (e := 1)
      ⟨fun _ _ => false, fun x => risk_le_one _ x⟩
    have ht : term n k ≤ (3 : ℝ)^k * (2*1) :=
      mul_le_mul_of_nonneg_left h (by positivity)
    linarith

lemma tail_sum {n k : ℕ} (h : Good n (3^k) (1/10)) (d : ℕ) :
    ∑ i ∈ range d, term n (k+i) ≤ 2 * (3 : ℝ)^k * (1-(9/10)^d) := by
  induction d with
  | zero => simp
  | succ i ih =>
    have ht : term n (k+i) ≤ (3 : ℝ)^k * (1/5) * (9/10)^i := by
      calc
        _ ≤ (3 : ℝ)^(k+i) * (2 * ((1/10)*(3/10)^i)) :=
          mul_le_mul_of_nonneg_left (rho_bound (decay h i)) (by positivity)
        _ = _ := by
          rw [pow_add, show (9/10 : ℝ) = 3 * (3/10) by norm_num, mul_pow]
          ring
    rw [sum_range_succ, pow_succ]
    linarith

theorem rate_bound {n : ℕ} (hn : 1 ≤ n) :
    (Green92.numTraces n : ℝ) ≤ 12000 * rate n ∧
    rate n ≤ 9 * (Green92.numTraces n : ℝ) := by
  have hex : ∃ j : ℕ, Green92.numTraces n ≤ 3^j :=
    ⟨n+3, num_le (full_scale n)⟩
  let k := Nat.find hex
  have hk : Green92.numTraces n ≤ 3^k := Nat.find_spec hex
  have hkn : k ≤ n+3 := Nat.find_min' hex (num_le (full_scale n))
  have hprev : ∀ j < k, 3^j < Green92.numTraces n :=
    fun _ hj => lt_of_not_ge (Nat.find_min hex hj)
  constructor
  · have hk' : (Green92.numTraces n : ℝ) ≤ (3 : ℝ)^k := by exact_mod_cast hk
    have h1 := rate_ge n
    cases he : k with
    | zero =>
      rw [he, pow_zero] at hk'
      linarith
    | succ j =>
      have hr : 1/4000 < rho n (3^j) := by
        by_contra! hs
        exact (hprev j (by omega)).not_ge (num_le (decode_of_small hn hs))
      have hm : j ∈ range (n+4) := mem_range.mpr (by omega)
      have hs : term n j ≤ ∑ i ∈ range (n+4), term n i :=
        single_le_sum (f := term n) (fun i _ => term_nonneg n i) hm
      have ht : (3 : ℝ)^j * (1/4000) ≤ term n j :=
        mul_le_mul_of_nonneg_left hr.le (by positivity)
      rw [he, pow_succ] at hk'
      change _ ≤ 12000 * (1 + ∑ i ∈ range (n+4), term n i)
      linarith
  · have hp : (3 : ℕ)^k ≤ 3 * Green92.numTraces n := by
      cases he : k with
      | zero => rw [pow_zero]; have := num_pos hn; omega
      | succ j => rw [pow_succ]; have := hprev j (by omega); omega
    have hp' : (3 : ℝ)^k ≤ 3 * (Green92.numTraces n : ℝ) := by exact_mod_cast hp
    let d := n+4-k
    have hd : n+4 = k+d := by unfold d; omega
    have htail := tail_sum ((good_num n).mono hk) d
    have hsmall : 0 ≤ (3 : ℝ)^k * (9/10)^d := by positivity
    change 1 + ∑ i ∈ range (n+4), term n i ≤ _
    rw [hd, sum_range_add]
    linarith [head_sum n k]

end TraceOverlap

open Filter Asymptotics

noncomputable def OMA.answer : ℕ → ℝ := TraceOverlap.rate

theorem OMA.solution : Green92.green_92.answer = OMA.answer → type_of% @Green92.green_92 := by
  intro h
  rw [h]
  change (fun n : ℕ => (Green92.numTraces n : ℝ)) =Θ[atTop] TraceOverlap.rate
  constructor
  · apply IsBigO.of_bound 12000
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (TraceOverlap.rate_nonneg _)]
    exact (TraceOverlap.rate_bound hn).1
  · apply IsBigO.of_bound 9
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (TraceOverlap.rate_nonneg _)]
    exact (TraceOverlap.rate_bound hn).2
