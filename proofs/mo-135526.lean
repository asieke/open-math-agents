import OMAStatements.S_mo_135526

/-!
# Quantitative comparison of the Hermite projector and the Fermi disk

Source: https://mathoverflow.net/questions/135526
Credit: @asieke. For the Hermite kernel and the phase-space heuristic,
see Tao's notes and Brézin, Itzykson, Parisi and Zuber as cited in the
question. For a related polynomial Gaussian integration by parts in the
other Hermite normalization see @max-otc, OEIS A182172.

The phase-space proof uses only finite Hermite packets. Angular averaging
kills off-diagonal matrix coefficients, except that multiplication by a
cosine selects the two adjacent diagonals. The oscillator coefficients
cancel in the interior, leaving one boundary term. The radial discrepancy
has one sign change, so two moments control its integral.
-/

open Filter Topology MeasureTheory
open scoped Real
open OMA.S_mo_135526
noncomputable section
namespace FermiProjection

variable {i j k n : ℕ} {x t θ : ℝ} {f g : ℝ → ℝ}

open Polynomial

lemma normal_pos (x : ℝ) : 0 < normal x := by unfold normal; positivity

lemma normal_int : (∫ x : ℝ, normal x) = 1 := by
  unfold normal
  rw [integral_div, integral_gaussian, show π / (1/2) = 2*π by ring, div_self (by positivity)]

lemma poly_int (P : Polynomial ℤ) :
    Integrable (fun x : ℝ => aeval x P * normal x) := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq => simpa only [map_add, add_mul] using
      (show Integrable (fun x : ℝ => aeval x p * normal x + aeval x q * normal x) from hp.add hq)
  | monomial k c =>
      have hi : Integrable (fun x : ℝ => x^k * Real.exp (-(1/2)*x^2)) := by
        simpa only [Real.rpow_natCast_mul, Real.rpow_natCast] using
          integrable_rpow_mul_exp_neg_mul_sq (b := 1/2) (s := (k:ℝ)) (by norm_num)
            (by linarith [Nat.cast_nonneg (α := ℝ) k])
      simp only [aeval_monomial, normal, ← mul_div_assoc, mul_assoc]
      exact (hi.const_mul _).div_const _

lemma dnormal (x : ℝ) : HasDerivAt normal (-x * normal x) x := by
  have h := ((((hasDerivAt_id' x).pow 2).const_mul (-(1/2))).exp).div_const (Real.sqrt (2*π))
  convert h using 1 <;> try rfl
  simp only [normal, Pi.pow_apply]
  ring

lemma ibp (P Q : Polynomial ℤ) :
    (∫ x : ℝ, aeval x (X*P - derivative P) * aeval x Q * normal x) =
    ∫ x : ℝ, aeval x P * aeval x (derivative Q) * normal x := by
  have hd (x : ℝ) : HasDerivAt (fun u : ℝ => aeval u (P*Q) * normal u)
      (aeval x (P * derivative Q) * normal x -
       aeval x ((X*P - derivative P) * Q) * normal x) x := by
    convert (Polynomial.hasDerivAt_aeval (P*Q) x).mul (dnormal x) using 1 <;> try rfl
    simp only [derivative_mul, map_add, map_sub, map_mul, aeval_X]
    ring
  have he := integral_eq_zero_of_hasDerivAt_of_integrable hd
    ((poly_int _).sub (poly_int _)) (poly_int _)
  rw [integral_sub (poly_int _) (poly_int _), sub_eq_zero] at he
  simpa only [map_mul] using he.symm

open Polynomial

lemma lower (k : ℕ) : derivative (hermite (k+1)) = (k+1:ℤ[X]) * hermite k := by
  induction k with
  | zero => simp [hermite_zero]
  | succ k ih =>
      rw [hermite_succ (k+1), map_sub, derivative_mul, derivative_X, ih, derivative_mul]
      have h0 : derivative ((k:ℤ[X])+1) = 0 := by simp
      rw [h0, hermite_succ k]
      push_cast
      ring

lemma eval_lower (k : ℕ) (x : ℝ) :
    aeval x (derivative (hermite k)) = (k:ℝ) * H (k-1) x := by
  cases k with
  | zero => simp [hermite_zero]
  | succ k =>
      rw [lower]
      simp [H]

lemma ladder (k : ℕ) (x : ℝ) :
    x * H k x = H (k+1) x + k * H (k-1) x := by
  have h : H (k+1) x = x * H k x - (k:ℝ) * H (k-1) x := by
    rw [H, hermite_succ, map_sub, map_mul, aeval_X, eval_lower]
    rfl
  linarith

def entry (f : ℝ → ℝ) (i j : ℕ) : ℝ := ∫ x : ℝ, f x * (H i x * H j x * normal x)

def valid (f : ℝ → ℝ) : Prop := ∀ i j, Integrable (fun x : ℝ => f x * (H i x * H j x * normal x))

lemma valid_poly (P : Polynomial ℤ) : valid (fun x : ℝ => Polynomial.aeval x P) := by
  intro i j
  simpa only [map_mul, H, mul_assoc] using
    poly_int (P * (Polynomial.hermite i * Polynomial.hermite j))

lemma valid_one : valid (fun _ => 1) := by simpa using valid_poly 1

lemma valid_id : valid (fun x => x) := by simpa using valid_poly Polynomial.X

lemma valid_sq : valid (fun x => x^2) := by
  have he : (fun x : ℝ => Polynomial.aeval x ((Polynomial.X : Polynomial ℤ)^2)) =
      fun x => x^2 := by
    funext x
    rw [map_pow, Polynomial.aeval_X]
  rw [← he]
  exact valid_poly _

lemma valid_bdd (hc : Continuous f) (hb : ∀ x, |f x| ≤ 1) : valid f := by
  intro i j
  apply ((valid_one i j).norm).mono' (by unfold H normal; fun_prop)
  filter_upwards with x
  rw [norm_mul, Real.norm_eq_abs (f x), one_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) (hb _)

lemma symmetric (f : ℝ → ℝ) (i j : ℕ) : entry f i j = entry f j i := by
  unfold entry
  congr 1
  ext x
  ring

lemma lower_pair (i j : ℕ) :
    entry (fun _ => 1) (i+1) j = j * entry (fun _ => 1) i (j-1) := by
  have h := ibp (Polynomial.hermite i) (Polynomial.hermite j)
  rw [← Polynomial.hermite_succ] at h
  simp only [entry, one_mul, ← integral_const_mul]
  apply h.trans
  congr 1
  ext x
  rw [eval_lower]
  unfold H
  ring

lemma ortho (i j : ℕ) :
    entry (fun _ => 1) i j = if i = j then (i.factorial:ℝ) else 0 := by
  induction i generalizing j with
  | zero =>
      cases j with
      | zero => simp [entry,H,Polynomial.hermite_zero,normal_int]
      | succ j => rw [symmetric,lower_pair]; simp
  | succ i ih =>
      rw [lower_pair,ih]
      cases j with
      | zero => simp
      | succ j =>
          simp only [Nat.succ_sub_one, Nat.succ.injEq, Nat.factorial_succ]
          split <;> simp_all

lemma ladder_entry (hf : valid f) (i j : ℕ) :
    entry (fun x => x * f x) i j = entry f (i+1) j + i * entry f (i-1) j := by
  unfold entry
  rw [← integral_const_mul, ← integral_add (hf _ _) ((hf _ _).const_mul _)]
  congr 1
  ext x
  linear_combination (f x * H j x * normal x) * ladder i x

lemma entry_next (i : ℕ) : entry (fun x => x) i (i+1) = ((i+1).factorial:ℝ) := by
  have h := ladder_entry valid_one i (i+1)
  simp only [mul_one, ortho, if_neg (show i-1 ≠ i+1 by omega), mul_zero,
    add_zero] at h
  exact h

lemma entry_square (i : ℕ) :
    entry (fun x => x^2) i i = (2*(i:ℝ)+1) * (i.factorial:ℝ) := by
  simp only [sq, ladder_entry valid_id, symmetric (fun x => x) (i+1) i, entry_next]
  cases i with
  | zero => norm_num
  | succ k =>
      rw [Nat.succ_sub_one, entry_next, Nat.factorial_succ]
      push_cast
      ring

lemma packet_nn (n : ℕ) (t θ x : ℝ) : 0 ≤ packet n t θ x := by
  let u (i : ℕ) := amp i t * H i x * Real.cos (i*θ)
  let v (i : ℕ) := amp i t * H i x * Real.sin (i*θ)
  suffices packet n t θ x =
      ((∑ i ∈ Finset.range n, u i)^2 + (∑ i ∈ Finset.range n, v i)^2) * normal x by
    rw [this]
    exact mul_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _)) (normal_pos x).le
  simp only [packet, sq, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [sub_mul, Real.cos_sub]
  unfold u v
  ring

def obs (n : ℕ) (t θ : ℝ) (f : ℝ → ℝ) := ∫ x : ℝ, f x * packet n t θ x

lemma packet_mul (n : ℕ) (t θ : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    f x * packet n t θ x = ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n,
      (amp i t * amp j t * Real.cos (((i:ℝ)-j)*θ)) * (f x * (H i x * H j x * normal x)) := by
  simp only [packet, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

lemma packet_int (hf : valid f) (n : ℕ) (t θ : ℝ) :
    Integrable (fun x => f x * packet n t θ x) := by
  simp_rw [packet_mul]
  exact integrable_finsetSum _ (fun i _ => integrable_finsetSum _
    (fun j _ => (hf i j).const_mul _))

lemma expand (hf : valid f) (n : ℕ) (t θ : ℝ) :
    obs n t θ f = ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n,
      (amp i t * amp j t * entry f i j) * Real.cos (((i:ℝ)-j)*θ) := by
  unfold obs
  simp_rw [packet_mul]
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _
    (fun j _ => (hf i j).const_mul _))]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ (fun j _ => (hf i j).const_mul _)]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [integral_const_mul, entry]
  ring

lemma obs_cont (hf : valid f) (n : ℕ) (t : ℝ) : Continuous (fun θ => obs n t θ f) := by
  simp_rw [expand hf]
  fun_prop

lemma angle_const (c : ℝ) : angle (fun _ => c) = c := by
  rw [angle, intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_div_cancel_left₀ _
    Real.pi_pos.ne']

lemma angle_scale (c : ℝ) (f : ℝ → ℝ) : angle (fun x => c * f x) = c * angle f := by
  rw [angle, intervalIntegral.integral_const_mul, angle, mul_div_assoc]

lemma angle_add (hf : Continuous f) (hg : Continuous g) :
    angle (fun θ => f θ + g θ) = angle f + angle g := by
  rw [angle, intervalIntegral.integral_add (hf.intervalIntegrable _ _)
    (hg.intervalIntegrable _ _), add_div, angle, angle]

lemma angle_sub (hf : Continuous f) (hg : Continuous g) :
    angle (fun θ => f θ - g θ) = angle f - angle g := by
  rw [angle, intervalIntegral.integral_sub (hf.intervalIntegrable _ _)
    (hg.intervalIntegrable _ _), sub_div, angle, angle]

lemma angle_sum (n : ℕ) {F : ℕ → ℝ → ℝ} (hc : ∀ i, Continuous (F i)) :
    angle (fun θ => ∑ i ∈ Finset.range n, F i θ) =
      ∑ i ∈ Finset.range n, angle (F i) := by
  simp only [angle, intervalIntegral.integral_finsetSum
    (fun i _ => (hc i).intervalIntegrable _ _), Finset.sum_div]

lemma angle_bound (hf : Continuous f) (hg : Continuous g) (hle : ∀ θ, |f θ| ≤ g θ) :
    |angle f| ≤ angle g := by
  rw [angle, angle, abs_div, abs_of_pos Real.pi_pos]
  exact div_le_div_of_nonneg_right ((intervalIntegral.abs_integral_le_integral_abs
    Real.pi_pos.le).trans (intervalIntegral.integral_mono_on Real.pi_pos.le
    (hf.abs.intervalIntegrable _ _) (hg.intervalIntegrable _ _) (fun θ _ => hle θ)))
    Real.pi_pos.le

lemma angle_freq (i j : ℕ) :
    angle (fun θ => Real.cos (((i:ℝ)-j)*θ)) = if i = j then 1 else 0 := by
  split
  next h => simp [h, angle_const]
  next h =>
    have hz : (i:ℝ)-j ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast h)
    have hs : Real.sin (((i:ℝ)-j)*π) = 0 := by simpa using Real.sin_int_mul_pi ((i:ℤ)-j)
    rw [angle, intervalIntegral.integral_comp_mul_left Real.cos hz, integral_cos, hs]
    simp

lemma angle_cos_sq : angle (fun θ => (Real.cos θ)^2) = 1/2 := by
  have hz : angle (fun θ => Real.cos (2*θ)) = 0 := by simpa using angle_freq 2 0
  simp_rw [Real.cos_sq, div_eq_mul_inv, mul_comm _ (2:ℝ)⁻¹]
  rw [angle_add (by fun_prop) (by fun_prop), angle_const, angle_scale, hz]
  ring

lemma amp_mass (ht : 0 ≤ t) (k : ℕ) :
    amp k t * amp k t * (k.factorial:ℝ) = poisson k t := by
  unfold amp poisson
  have hk : 0 < (k.factorial : ℝ) := by positivity
  have h : Real.exp (-t/2)^2 = Real.exp (-t) := by
    rw [sq, ← Real.exp_add, show -t/2 + -t/2 = -t by ring]
  have hs : ((Real.sqrt t)^k)^2 = t^k := by
    rw [← pow_mul, mul_comm k, pow_mul, Real.sq_sqrt ht]
  field_simp
  rw [← h, ← hs]
  ring_nf

lemma degree_mass (ht : 0 ≤ t) (n : ℕ) (θ : ℝ) :
    obs n t θ (fun _ => 1) = mass n t := by
  rw [expand valid_one, mass]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Finset.sum_eq_single_of_mem i hi]
  · simp [ortho, amp_mass ht]
  · intro j _ h
    simp [ortho, Ne.symm h]

lemma phase (hf : valid f) (n : ℕ) (t : ℝ) :
    angle (fun θ => obs n t θ f) =
      ∑ i ∈ Finset.range n, amp i t * amp i t * entry f i i := by
  simp_rw [expand hf]
  rw [angle_sum n (by intro i; fun_prop)]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [angle_sum n (by intro j; fun_prop)]
  simp_rw [angle_scale, angle_freq]
  simp [hi]

lemma angle_shift (i j : ℕ) :
    angle (fun θ => Real.cos θ * Real.cos (((i:ℝ)-j)*θ)) =
      ((if i+1 = j then 1 else 0) + (if i = j+1 then 1 else 0)) / 2 := by
  have he (θ : ℝ) : Real.cos θ * Real.cos (((i:ℝ)-j)*θ) =
      (1:ℝ)/2 * (Real.cos (((↑(i+1):ℝ)-j)*θ) + Real.cos (((i:ℝ)-↑(j+1))*θ)) := by
    push_cast
    rw [show (i+1-(j:ℝ))*θ = (i-(j:ℝ))*θ + θ by ring,
      show ((i:ℝ)-(j+1))*θ = (i-(j:ℝ))*θ - θ by ring, Real.cos_add, Real.cos_sub]
    ring
  simp_rw [he]
  rw [angle_scale, angle_add (by fun_prop) (by fun_prop), angle_freq, angle_freq]
  ring

lemma amp_next (ht : 0 ≤ t) (k : ℕ) :
    amp k t * amp (k+1) t * entry (fun x => x) k (k+1) = Real.sqrt t * poisson k t := by
  rw [entry_next, ← amp_mass ht k]
  unfold amp
  have hk : 0 < (k.factorial:ℝ) := by positivity
  have hk' : 0 < ((k+1).factorial:ℝ) := by positivity
  rw [pow_succ]
  field_simp

lemma shifted_sum (F : ℕ → ℕ → ℝ) (n : ℕ) :
    (∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, if i+1 = j then F i j else 0) =
      ∑ i ∈ Finset.range (n-1), F i (i+1) := by
  cases n with
  | zero => simp
  | succ k =>
      rw [Finset.sum_range_succ, Nat.succ_sub_one]
      have hlast : (∑ j ∈ Finset.range (k+1), if k+1 = j then F k j else 0) = 0 := by
        simp
      rw [hlast,add_zero]
      refine Finset.sum_congr rfl fun i hi => ?_
      have h : i < k := Finset.mem_range.mp hi
      simp [h]

lemma phase_first (ht : 0 ≤ t) (n : ℕ) :
    angle (fun θ => Real.cos θ * obs n t θ (fun x => x)) =
      Real.sqrt t * mass (n-1) t := by
  let F (i j : ℕ) := amp i t * amp j t * entry (fun x => x) i j
  have symm (i j : ℕ) : F i j = F j i := by
    unfold F
    rw [symmetric (fun x => x) i j, mul_comm (amp i t)]
  have hsum : (∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n,
      if i+1 = j then F i j else 0) = Real.sqrt t * mass (n-1) t := by
    rw [shifted_sum]
    simp only [F,amp_next ht,mass,Finset.mul_sum]
  have hsum' : (∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n,
      if i = j+1 then F i j else 0) = Real.sqrt t * mass (n-1) t := by
    rw [Finset.sum_comm, ← hsum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    simp only [eq_comm (a := j) (b := i+1), symm i j]
  calc
    _ = ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n,
        ((if i+1 = j then F i j else 0) + (if i = j+1 then F i j else 0))/2 := by
      simp_rw [expand valid_id, Finset.mul_sum]
      rw [angle_sum n (by intro i; fun_prop)]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [angle_sum n (by intro j; fun_prop)]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp_rw [mul_left_comm (Real.cos _) (amp i t * amp j t * entry _ i j)]
      rw [angle_scale, angle_shift]
      unfold F
      simp only [← mul_div_assoc, mul_add, mul_ite, mul_one, mul_zero]
    _ = _ := by simp only [← Finset.sum_div, Finset.sum_add_distrib, hsum, hsum']; ring

lemma poisson_next (k : ℕ) (t : ℝ) :
    (↑(k+1) : ℝ) * poisson (k+1) t = t * poisson k t := by
  unfold poisson
  have hk : 0 < (k.factorial:ℝ) := by positivity
  rw [Nat.factorial_succ, pow_succ]
  push_cast
  field_simp

lemma first_poisson (n : ℕ) (t : ℝ) :
    (∑ k ∈ Finset.range n, (k:ℝ) * poisson k t) = t * mass (n-1) t := by
  cases n with
  | zero => simp [mass]
  | succ m =>
      rw [Finset.sum_range_succ', Nat.succ_sub_one]
      simp only [poisson_next, Nat.cast_zero, zero_mul, add_zero, mass, Finset.mul_sum]

lemma phase_second (ht : 0 ≤ t) (n : ℕ) :
    angle (fun θ => obs n t θ (fun x => x^2)) =
      2 * t * mass (n-1) t + mass n t := by
  rw [phase valid_sq, mul_assoc 2 t, ← first_poisson, mass, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [entry_square, ← amp_mass ht]
  ring

lemma split_mass (hn : 0 < n) (t : ℝ) : mass n t = mass (n-1) t + poisson (n-1) t := by
  cases n with
  | zero => omega
  | succ m => simp [mass, Finset.sum_range_succ]

def squareError (n : ℕ) (t θ : ℝ) :=
  ∫ x : ℝ, (x - 2 * Real.sqrt t * Real.cos θ)^2 * packet n t θ x

lemma moment0 (ht : 0 ≤ t) (n : ℕ) (θ : ℝ) :
    (∫ x, packet n t θ x) = mass n t := by simpa [obs] using degree_mass ht n θ

lemma integrable_packet (n : ℕ) (t θ : ℝ) : Integrable (packet n t θ) := by
  simpa using packet_int valid_one n t θ

lemma integrable_error (n : ℕ) (t θ : ℝ) :
    Integrable (fun x : ℝ => (x - 2 * Real.sqrt t * Real.cos θ)^2 * packet n t θ x) := by
  let a := 2 * Real.sqrt t * Real.cos θ
  refine (((packet_int valid_sq n t θ).sub ((packet_int valid_id n t θ).const_mul (2*a))).add
    ((integrable_packet n t θ).const_mul (a^2))).congr (ae_of_all _ (fun x => ?_))
  dsimp [a]
  ring

lemma error_eq (ht : 0 ≤ t) (n : ℕ) (θ : ℝ) :
    squareError n t θ = obs n t θ (fun x => x^2) -
      (4*Real.sqrt t) * (Real.cos θ * obs n t θ (fun x => x)) +
      (4*t*mass n t) * (Real.cos θ)^2 := by
  have he (x : ℝ) : (x - 2 * Real.sqrt t * Real.cos θ)^2 * packet n t θ x =
      x^2 * packet n t θ x - (4*Real.sqrt t*Real.cos θ)*(x * packet n t θ x) +
      (4*t*(Real.cos θ)^2)*packet n t θ x := by
    linear_combination (4 * Real.cos θ ^ 2 * packet n t θ x) * Real.sq_sqrt ht
  unfold squareError obs
  simp_rw [he]
  have hi : Integrable (fun x => x^2 * packet n t θ x -
      (4*Real.sqrt t*Real.cos θ)*(x * packet n t θ x)) :=
    (packet_int valid_sq n t θ).sub ((packet_int valid_id n t θ).const_mul _)
  rw [integral_add hi
    ((integrable_packet n t θ).const_mul _),
    integral_sub (packet_int valid_sq n t θ) ((packet_int valid_id n t θ).const_mul _),
    integral_const_mul, integral_const_mul, moment0 ht]
  ring

lemma error_cont (ht : 0 ≤ t) (n : ℕ) : Continuous (squareError n t) := by
  rw [show squareError n t = _ from funext (error_eq ht n)]
  have h₁ := obs_cont valid_id n t
  have h₂ := obs_cont valid_sq n t
  fun_prop

lemma variance (hn : 0 < n) (ht : 0 ≤ t) :
    angle (squareError n t) = mass n t + 2*t*poisson (n-1) t := by
  have h₁ := obs_cont valid_id n t
  have h₂ := obs_cont valid_sq n t
  rw [show squareError n t = _ from funext (error_eq ht n),
    angle_add (by fun_prop) (by fun_prop), angle_sub h₂ (by fun_prop),
    angle_scale, angle_scale, angle_cos_sq, phase_first ht, phase_second ht]
  rw [split_mass hn]
  linear_combination -4 * mass (n-1) t * Real.sq_sqrt ht

def scaled (n : ℕ) (f : ℝ → ℝ) (x : ℝ) := f (x / Real.sqrt n)

def orbit (n : ℕ) (f : ℝ → ℝ) (t θ : ℝ) :=
  scaled n f (2 * Real.sqrt t * Real.cos θ)

def diagonal (n : ℕ) (f : ℝ → ℝ) (t : ℝ) :=
  ∑ i ∈ Finset.range n, amp i t * amp i t * entry (scaled n f) i i

lemma scaled_cont (hc : Continuous f) (n : ℕ) : Continuous (scaled n f) := by
  unfold scaled
  fun_prop

lemma scaled_valid (hc : Continuous f) (hb : ∀ x, |f x| ≤ 1) (n : ℕ) :
    valid (scaled n f) := valid_bdd (scaled_cont hc n) (fun _ => hb _)

lemma position_bound (hl : ∀ x y, |f x - f y| ≤ |x-y|) (hn : 0 < n) (x y : ℝ) :
    |scaled n f x - scaled n f y| ≤ (1 + (x-y)^2) / (2 * Real.sqrt n) := by
  have hn' : 0 < Real.sqrt n := by positivity
  refine (hl _ _).trans ?_
  rw [← sub_div, abs_div, abs_of_pos hn', div_le_div_iff₀ hn' (by positivity)]
  have h : 2*|x-y| ≤ 1+(x-y)^2 := by nlinarith [sq_nonneg (|x-y|-1), sq_abs (x-y)]
  linarith only [mul_le_mul_of_nonneg_right h hn'.le]

lemma fixed_angle (hc : Continuous f) (hb : ∀ x, |f x| ≤ 1)
    (hl : ∀ x y, |f x - f y| ≤ |x-y|) (hn : 0 < n) (ht : 0 ≤ t) (θ : ℝ) :
    |obs n t θ (scaled n f) - mass n t * orbit n f t θ| ≤
      (mass n t + squareError n t θ) / (2 * Real.sqrt n) := by
  let y := 2 * Real.sqrt t * Real.cos θ
  have h0 := integrable_packet n t θ
  have h1 := packet_int (scaled_valid hc hb n) n t θ
  have h2 := integrable_error n t θ
  have hm : Integrable (fun x => (packet n t θ x + (x-y)^2 * packet n t θ x) /
      (2*Real.sqrt n)) := ((h0.add h2).div_const _)
  rw [obs, orbit, ← moment0 ht n θ, ← integral_mul_const, ← integral_sub h1 (h0.mul_const _)]
  refine (abs_integral_le_integral_abs).trans ((integral_mono (h1.sub (h0.mul_const _)).abs hm
    (fun x => ?_)).trans_eq ?_)
  · change |scaled n f x * packet n t θ x - packet n t θ x * scaled n f y| ≤ _
    rw [mul_comm (packet n t θ x) (scaled n f y), ← sub_mul, abs_mul,
      abs_of_nonneg (packet_nn n t θ x)]
    exact (mul_le_mul_of_nonneg_right (position_bound hl hn x y) (packet_nn n t θ x)).trans_eq
      (by ring)
  · unfold squareError
    rw [integral_div, integral_add h0 h2]

lemma orbit_cont (hc : Continuous f) (n : ℕ) (t : ℝ) : Continuous (orbit n f t) := by
  unfold orbit scaled
  fun_prop

lemma diagonal_bound (hc : Continuous f) (hb : ∀ x, |f x| ≤ 1)
    (hl : ∀ x y, |f x - f y| ≤ |x-y|) (hn : 0 < n) (ht : 0 ≤ t) :
    |diagonal n f t - mass n t * angle (orbit n f t)| ≤
      (mass n t + t * poisson (n-1) t) / Real.sqrt n := by
  have hc₁ := obs_cont (scaled_valid hc hb n) n t
  have hc₂ := (orbit_cont hc n t).const_mul (mass n t)
  have hc₃ := error_cont ht n
  have ha := angle_bound (hc₁.sub hc₂)
    ((continuous_const.add hc₃).div_const (2*Real.sqrt n)) (fixed_angle hc hb hl hn ht)
  change |angle (fun θ => obs n t θ (scaled n f) - mass n t * orbit n f t θ)| ≤
    angle (fun θ => (mass n t + squareError n t θ) / (2*Real.sqrt n)) at ha
  rw [angle_sub hc₁ hc₂, phase (scaled_valid hc hb n), angle_scale] at ha
  refine ha.trans_eq ?_
  have he : angle (fun θ => (mass n t + squareError n t θ) / (2*Real.sqrt n)) =
      angle (fun θ => mass n t + squareError n t θ) / (2*Real.sqrt n) := by
    rw [angle, intervalIntegral.integral_div, angle]
    ring
  rw [he, angle_add continuous_const hc₃, angle_const, variance hn ht]
  ring

def ray : Measure ℝ := volume.restrict (Set.Ioi 0)

lemma pois_pos (ht : 0 ≤ t) (k : ℕ) : 0 ≤ poisson k t := by
  unfold poisson
  positivity

lemma mass_bounds (ht : 0 ≤ t) (n : ℕ) : 0 ≤ mass n t ∧ mass n t ≤ 1 := by
  refine ⟨Finset.sum_nonneg (fun i _ => pois_pos ht i), ?_⟩
  unfold mass poisson
  simp_rw [mul_div_assoc, ← Finset.mul_sum]
  exact (mul_le_mul_of_nonneg_left (Real.sum_le_exp_of_nonneg ht n)
    (Real.exp_pos _).le).trans_eq (by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero])

lemma pois_int (k : ℕ) : Integrable (poisson k) ray := by
  have h := Real.GammaIntegral_convergent (show 0 < (k:ℝ)+1 by positivity)
  simp only [add_sub_cancel_right, Real.rpow_natCast] at h
  exact (show Integrable (fun t => Real.exp (-t) * t^k) ray from h).div_const _

lemma pois_area (k : ℕ) : (∫ t, poisson k t ∂ray) = 1 := by
  have h := Real.Gamma_eq_integral (show 0 < (k:ℝ)+1 by positivity)
  rw [Real.Gamma_nat_eq_factorial] at h
  simp only [add_sub_cancel_right, Real.rpow_natCast] at h
  unfold poisson ray
  rw [integral_div, ← h, div_self (by positivity)]

lemma pois_first_int (k : ℕ) : Integrable (fun t => t * poisson k t) ray := by
  simp_rw [← poisson_next]
  exact (pois_int _).const_mul _

lemma pois_first (k : ℕ) : (∫ t, t * poisson k t ∂ray) = (k:ℝ)+1 := by
  simp_rw [← poisson_next]
  rw [integral_const_mul, pois_area, mul_one]
  push_cast
  rfl

lemma mass_int (n : ℕ) : Integrable (mass n) ray :=
  integrable_finsetSum _ fun i _ => pois_int i

lemma mass_area (n : ℕ) : (∫ t, mass n t ∂ray) = n := by
  unfold mass
  rw [integral_finsetSum _ (fun i _ => pois_int i)]
  simp [pois_area]

lemma mass_first_int (n : ℕ) : Integrable (fun t => t * mass n t) ray := by
  simp only [mass, Finset.mul_sum]
  exact integrable_finsetSum _ fun i _ => pois_first_int i

lemma mass_first (n : ℕ) : (∫ t, t * mass n t ∂ray) = (n:ℝ)*(n+1)/2 := by
  simp only [mass, Finset.mul_sum]
  rw [integral_finsetSum _ (fun i _ => pois_first_int i)]
  simp_rw [pois_first]
  induction n with
  | zero => simp
  | succ n ih =>
      rw [Finset.sum_range_succ, ih]
      push_cast
      ring

def strip (a b : ℝ) := (Set.Ioc a b).indicator (fun _ => (1:ℝ))

lemma strip_int (a b : ℝ) : Integrable (strip a b) ray := by
  unfold strip ray
  rw [integrable_indicator_iff measurableSet_Ioc]
  exact (continuous_const.integrableOn_Ioc (μ := volume)).mono_measure Measure.restrict_le_self

lemma strip_reduce {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (f : ℝ → ℝ) :
    (∫ t, strip a b t * f t ∂ray) = ∫ t in a..b, f t := by
  have hs : Set.Ioc a b ⊆ Set.Ioi 0 := fun _ hx => ha.trans_lt hx.1
  unfold strip ray
  simp_rw [← Set.indicator_mul_left, one_mul]
  rw [integral_indicator measurableSet_Ioc, Measure.restrict_restrict_of_subset hs,
    intervalIntegral.integral_of_le hab]

lemma strip_area {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    (∫ t, strip a b t ∂ray) = b-a := by
  simpa [intervalIntegral.integral_const] using strip_reduce ha hab (fun _ => 1)

lemma strip_first_int (n : ℕ) : Integrable (fun t => t * strip 0 n t) ray := by
  unfold strip ray
  have he : (fun t => t * (Set.Ioc (0:ℝ) n).indicator (fun _ => (1:ℝ)) t) =
      (Set.Ioc (0:ℝ) n).indicator (fun t => t) := by
    ext t
    simp [Set.indicator, mul_ite]
  rw [he]
  rw [integrable_indicator_iff measurableSet_Ioc]
  exact (continuous_id'.integrableOn_Ioc (μ := volume)).mono_measure Measure.restrict_le_self

lemma strip_first (n : ℕ) : (∫ t, t * strip 0 n t ∂ray) = (n:ℝ)^2 / 2 := by
  simp_rw [mul_comm _ (strip 0 n _)]
  rw [strip_reduce le_rfl (Nat.cast_nonneg n), integral_id]
  ring

def surplus (n : ℕ) (t : ℝ) := (t-n)*(mass n t - strip 0 n t)

lemma surplus_eq (n : ℕ) (t : ℝ) :
    surplus n t = (t*mass n t - t*strip 0 n t) - n*(mass n t - strip 0 n t) := by
  unfold surplus
  ring

lemma surplus_int (n : ℕ) : Integrable (surplus n) ray := by
  rw [show surplus n = _ from funext (surplus_eq n)]
  exact ((mass_first_int n).sub (strip_first_int n)).sub
    (((mass_int n).sub (strip_int 0 n)).const_mul _)

lemma surplus_area (n : ℕ) : (∫ t, surplus n t ∂ray) = (n:ℝ)/2 := by
  have h1 : Integrable (fun t => t * mass n t - t * strip 0 n t) ray :=
    (mass_first_int n).sub (strip_first_int n)
  have h2 : Integrable (fun t => mass n t - strip 0 n t) ray :=
    (mass_int n).sub (strip_int 0 n)
  simp_rw [surplus_eq]
  rw [integral_sub h1 (h2.const_mul _), integral_sub (mass_first_int n) (strip_first_int n),
    integral_const_mul, integral_sub (mass_int n) (strip_int 0 n), mass_first, mass_area,
    strip_first, strip_area le_rfl (Nat.cast_nonneg n)]
  ring

lemma discrepancy (ht : 0 < t) (n : ℕ) :
    |mass n t - strip 0 n t| ≤ 1 ∧
    surplus n t = |t-n| * |mass n t - strip 0 n t| := by
  obtain ⟨hw,h1⟩ := mass_bounds ht.le n
  unfold surplus strip
  by_cases h : t ≤ n
  · rw [Set.indicator_of_mem (show t ∈ Set.Ioc (0:ℝ) n from ⟨ht,h⟩),
      abs_of_nonpos (sub_nonpos.mpr h1), abs_of_nonpos (sub_nonpos.mpr h)]
    exact ⟨by linarith, by ring⟩
  · rw [Set.indicator_of_notMem (show t ∉ Set.Ioc (0:ℝ) n from fun hx => h hx.2),
      sub_zero, abs_of_nonneg hw, abs_of_nonneg (sub_nonneg.mpr (le_of_not_ge h))]
    exact ⟨h1, rfl⟩

lemma strip_bound (ht : 0 < t) (n : ℕ) {r : ℝ} (hr : 0 < r) :
    |mass n t - strip 0 n t| ≤ strip (n-r) (n+r) t + surplus n t / r := by
  obtain ⟨hle,he⟩ := discrepancy ht n
  rw [he]
  by_cases h : t ∈ Set.Ioc ((n:ℝ)-r) (n+r)
  · rw [show strip ((n:ℝ)-r) (n+r) t = 1 from Set.indicator_of_mem h _]
    exact hle.trans (le_add_of_nonneg_right (by positivity))
  · rw [show strip ((n:ℝ)-r) (n+r) t = 0 from Set.indicator_of_notMem h _, zero_add]
    have hp : r ≤ |t-n| := by
      by_contra! h'
      rw [abs_lt] at h'
      exact h ⟨by linarith, by linarith⟩
    rw [le_div_iff₀ hr, mul_comm _ r]
    exact mul_le_mul_of_nonneg_right hp (abs_nonneg _)

lemma discrepancy_int (n : ℕ) :
    Integrable (fun t => |mass n t - strip 0 n t|) ray :=
  ((mass_int n).sub (strip_int 0 n)).abs

lemma radial (hn : 0 < n) :
    (∫ t, |mass n t - strip 0 n t| ∂ray) ≤ 2 * Real.sqrt n := by
  let r := Real.sqrt n / 2
  have hr : 0 < r := by positivity
  have hns : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hs := Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) n)
  have ha : 0 ≤ (n:ℝ)-r := by unfold r; nlinarith [sq_nonneg (Real.sqrt n - 1)]
  have hb : (n:ℝ)-r ≤ n+r := by linarith
  have hi : Integrable (fun t => strip (n-r) (n+r) t + surplus n t/r) ray :=
    (strip_int _ _).add ((surplus_int n).div_const _)
  refine (integral_mono_ae (discrepancy_int n) hi ?_).trans_eq ?_
  · filter_upwards [ae_restrict_mem (measurableSet_Ioi (a := (0:ℝ)))] with t ht
    exact strip_bound ht n hr
  · rw [integral_add (strip_int _ _) ((surplus_int n).div_const _), strip_area ha hb,
      integral_div, surplus_area]
    unfold r
    have hp : 0 < Real.sqrt n := by positivity
    field_simp
    nlinarith

def value (n : ℕ) (f : ℝ → ℝ) (t : ℝ) := angle (orbit n f t)

lemma value_bound (hc : Continuous f) (hb : ∀ x, |f x| ≤ 1) (n : ℕ) (t : ℝ) :
    |value n f t| ≤ 1 :=
  (angle_bound (orbit_cont hc n t) continuous_const (fun _ => hb _)).trans_eq (angle_const 1)

lemma value_cont (hc : Continuous f) (n : ℕ) : Continuous (value n f) := by
  have ho : Continuous (Function.uncurry (orbit n f)) := by
    unfold orbit scaled Function.uncurry
    fun_prop
  unfold value angle
  simp_rw [intervalIntegral.integral_of_le Real.pi_pos.le, ← integral_Icc_eq_integral_Ioc]
  exact (continuous_parametric_integral_of_continuous ho isCompact_Icc).div_const _

lemma class_int (hc : Continuous f) (n : ℕ) :
    Integrable (fun t => strip 0 n t * value n f t) ray := by
  unfold strip ray
  simp_rw [← Set.indicator_mul_left, one_mul]
  rw [integrable_indicator_iff measurableSet_Ioc]
  exact ((value_cont hc n).integrableOn_Ioc (μ := volume)).mono_measure Measure.restrict_le_self

lemma class_scale (hn : 0 < n) (f : ℝ → ℝ) :
    (∫ t, strip 0 n t * value n f t ∂ray) / (n:ℝ) = classical f := by
  have hn' : 0 < (n:ℝ) := by positivity
  have h (u : ℝ) : value n f (n*u) = angle (fun θ => f (2*Real.sqrt u*Real.cos θ)) := by
    unfold value orbit scaled
    congr 1
    ext θ
    rw [Real.sqrt_mul hn'.le]
    congr 1
    field_simp
  rw [strip_reduce le_rfl hn'.le, classical]
  simp_rw [← h]
  rw [intervalIntegral.integral_comp_mul_left _ hn'.ne', mul_zero, mul_one,
    smul_eq_mul, div_eq_inv_mul]

lemma diagonal_repr (n : ℕ) (f : ℝ → ℝ) :
    diagonal n f =ᵐ[ray] fun t => ∑ i ∈ Finset.range n,
      poisson i t * (entry (scaled n f) i i / (i.factorial:ℝ)) := by
  filter_upwards [ae_restrict_mem (measurableSet_Ioi (a := (0:ℝ)))] with t ht
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← amp_mass (show 0 < t from ht).le]
  have hi : 0 < (i.factorial:ℝ) := by positivity
  field_simp

lemma diagonal_int (n : ℕ) (f : ℝ → ℝ) : Integrable (diagonal n f) ray :=
  (integrable_finsetSum _ (fun i _ => (pois_int i).mul_const _)).congr (diagonal_repr n f).symm

lemma quantum_scale (n : ℕ) (f : ℝ → ℝ) :
    (∫ t, diagonal n f t ∂ray) / (n:ℝ) = quantum n f := by
  rw [integral_congr_ae (diagonal_repr n f),
    integral_finsetSum _ (fun i _ => (pois_int i).mul_const _)]
  simp only [integral_mul_const, pois_area, one_mul]
  rfl

def budget (n : ℕ) (t : ℝ) :=
  (mass n t + t * poisson (n-1) t) / Real.sqrt n + |mass n t - strip 0 n t|

lemma budget_int (n : ℕ) : Integrable (budget n) ray :=
  (((mass_int n).add (pois_first_int (n-1))).div_const _).add (discrepancy_int n)

lemma budget_area (hn : 0 < n) :
    (∫ t, budget n t ∂ray) ≤ 4 * Real.sqrt n := by
  have hi : Integrable (fun t => mass n t + t * poisson (n-1) t) ray :=
    (mass_int n).add (pois_first_int (n-1))
  unfold budget
  rw [integral_add (hi.div_const _) (discrepancy_int n), integral_div,
    integral_add (mass_int n) (pois_first_int _), mass_area, pois_first, Nat.cast_sub hn,
    Nat.cast_one, sub_add_cancel]
  have he : ((n:ℝ) + n) / Real.sqrt n = 2 * Real.sqrt n := by
    rw [div_eq_iff (by positivity)]
    simpa only [mul_assoc, ← sq, Real.sq_sqrt (Nat.cast_nonneg n)] using
      (two_mul (n:ℝ)).symm
  rw [he]
  linarith [radial hn]

lemma single_radius (hc : Continuous f) (hb : ∀ x, |f x| ≤ 1)
    (hl : ∀ x y, |f x - f y| ≤ |x-y|) (hn : 0 < n) (ht : 0 ≤ t) :
    |diagonal n f t - strip 0 n t * value n f t| ≤ budget n t := by
  refine (abs_sub_le _ (mass n t * value n f t) _).trans
    (add_le_add (diagonal_bound hc hb hl hn ht) ?_)
  rw [← sub_mul, abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (value_bound hc hb n t)

lemma projection_bound (hn : 0 < n) (hb : ∀ x, |f x| ≤ 1)
    (hl : ∀ x y, |f x - f y| ≤ |x-y|) :
    |quantum n f - classical f| ≤ 4 / Real.sqrt n := by
  have hc : Continuous f := LipschitzWith.continuous
    (show LipschitzWith 1 f from LipschitzWith.of_dist_le_mul fun x y => by
      simpa only [Real.dist_eq, NNReal.coe_one, one_mul] using hl x y)
  have hn' : 0 < (n:ℝ) := by positivity
  have hp : 0 < Real.sqrt n := by positivity
  rw [← quantum_scale n, ← class_scale hn, ← sub_div, abs_div, abs_of_pos hn',
    ← integral_sub (diagonal_int n f) (class_int hc n)]
  have ha : |∫ t, diagonal n f t - strip 0 n t * value n f t ∂ray| ≤ 4 * Real.sqrt n := by
    refine abs_integral_le_integral_abs.trans
      ((integral_mono_ae ((diagonal_int n f).sub (class_int hc n)).abs
        (budget_int n) ?_).trans (budget_area hn))
    filter_upwards [ae_restrict_mem (measurableSet_Ioi (a := (0:ℝ)))] with t ht
    exact single_radius hc hb hl hn (show 0 < t from ht).le
  refine (div_le_div_of_nonneg_right ha hn'.le).trans_eq ?_
  rw [div_eq_div_iff hn'.ne' hp.ne', mul_assoc, ← sq, Real.sq_sqrt hn'.le]


end FermiProjection
end

open FermiProjection

theorem OMA.solution : type_of% @OMA.S_mo_135526.main := by
  intro n hn
  exact ⟨fun t ht => ⟨fun θ => ⟨packet_nn n t θ, integrable_packet n t θ, moment0 ht n θ⟩,
    variance hn ht⟩, radial hn, fun _ hb hl => projection_bound hn hb hl⟩
