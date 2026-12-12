import OMAStatements.S_mo_264605

/-!
# Two divisor switches for the signed character average

Source https://mathoverflow.net/questions/264605 (Kevin Smith)

A comment on the question suggests summing the characters first.
After this orthogonality step we use the elementary Dirichlet hyperbola
method on both n and n−1. The latter switch makes the congruence sums
short enough to afford a unit error per residue class. The harmonic
main terms cancel up to an averaged divisor error. We never need the
shifted divisor asymptotic, its leading constant, or analytic continuation.
-/

namespace DoubleSwitch
open Finset OMA.S_mo_264605
noncomputable section

def P (X : ℕ) := Icc 1 X
def H (X : ℕ) := ∑ k ∈ P X, (k:ℝ)⁻¹

variable {d a b k X N : ℕ}

theorem mem {x : ℕ} : x ∈ P X ↔ 1 ≤ x ∧ x ≤ X := mem_Icc

theorem pos {x : ℕ} (h : x ∈ P X) : 0 < x := (mem.mp h).1
theorem le {x : ℕ} (h : x ∈ P X) : x ≤ X := (mem.mp h).2

@[simp] theorem size (X : ℕ) : (P X).card = X := by simp [P,Nat.card_Icc]

theorem h_eq (X : ℕ) : H X = (harmonic X : ℝ) := by
  simp only [H,P,harmonic_eq_sum_Icc,Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast]

theorem h_mono (h : a ≤ b) : H a ≤ H b := by
  apply sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc_right h)
  intros
  positivity

theorem h_one (h : 1 ≤ X) : 1 ≤ H X := by
  simpa [H,P] using h_mono h

theorem h_nn (X : ℕ) : 0 ≤ H X :=
  sum_nonneg fun _ _ => by positivity

theorem dvd_sum (hk : 0 < k) (f : ℕ → ℝ) :
    ∑ d ∈ k.divisors, f d = ∑ d ∈ P k, if d ∣ k then f d else 0 := by
  rw [← sum_filter]
  have h : k.divisors = (P k).filter (· ∣ k) := by
    ext d
    constructor
    · intro hd
      exact mem_filter.mpr ⟨mem.mpr ⟨Nat.pos_of_mem_divisors hd,Nat.divisor_le hd⟩,
        (Nat.mem_divisors.mp hd).1⟩
    · intro hd
      exact Nat.mem_divisors.mpr ⟨(mem_filter.mp hd).2,hk.ne'⟩
  rw [h]

theorem div_P (hd : 0 < d) (hb : b ∈ P (X/d)) : d*b ∈ P X := by
  refine mem.mpr ⟨Nat.mul_pos hd (pos hb),?_⟩
  rw [mul_comm]
  exact (Nat.le_div_iff_mul_le hd).mp (le hb)

theorem sum_cap {B : ℕ} (hd : 0 < d) (hb : d*B ≤ X) (f : ℕ → ℝ) :
    (∑ n ∈ P X, if d ∣ n ∧ n ≤ d*B then f n else 0) =
      ∑ b ∈ P B, f (d*b) := by
  rw [← sum_filter]
  symm
  apply sum_bij' (fun b _ => d*b) (fun n _ => n/d)
  · intro b h
    have hu := Nat.mul_le_mul_left d (le h)
    exact mem_filter.mpr ⟨mem.mpr ⟨Nat.mul_pos hd (pos h),hu.trans hb⟩,dvd_mul_right _ _,hu⟩
  · intro n h
    obtain ⟨hn,hv,hw⟩ := mem_filter.mp h
    have he := Nat.mul_div_cancel' hv
    have hp := pos hn
    apply mem.mpr
    constructor
    · exact Nat.pos_of_mem_divisors
        (Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd hv,hp.ne'⟩)
    · exact Nat.le_of_mul_le_mul_left (he.le.trans hw) hd
  · intro b _
    exact Nat.mul_div_cancel_left _ hd
  · intro n h
    exact Nat.mul_div_cancel' (mem_filter.mp h).2.1
  · exact fun _ _ => rfl

theorem sum_mult (hd : 0 < d) (X : ℕ) (f : ℕ → ℝ) :
    (∑ n ∈ P X, if d ∣ n then f n else 0) =
      ∑ b ∈ P (X/d), f (d*b) := by
  rw [← sum_cap hd (Nat.mul_div_le X d)]
  apply sum_congr rfl
  intro n hn
  by_cases hv : d ∣ n
  · have h := Nat.mul_le_mul_left d (Nat.div_le_div_right (le hn) : n/d ≤ X/d)
    rw [Nat.mul_div_cancel' hv] at h
    rw [if_pos hv,if_pos ⟨hv,h⟩]
  · simp [hv]

theorem switch (X : ℕ) (f : ℕ → ℕ → ℝ) :
    (∑ n ∈ P X, ∑ d ∈ n.divisors, f d n) =
      ∑ d ∈ P X, ∑ b ∈ P (X/d), f d (d*b) := by
  calc
    _ = ∑ n ∈ P X, ∑ d ∈ P X, if d ∣ n then f d n else 0 := by
      apply sum_congr rfl
      intro n hn
      rw [← sum_filter]
      have he : n.divisors = (P X).filter (· ∣ n) := by
        ext d
        constructor
        · intro h
          exact mem_filter.mpr ⟨mem.mpr ⟨Nat.pos_of_mem_divisors h,
            (Nat.divisor_le h).trans (le hn)⟩,(Nat.mem_divisors.mp h).1⟩
        · exact fun h => Nat.mem_divisors.mpr ⟨(mem_filter.mp h).2,(pos hn).ne'⟩
      rw [he]
    _ = _ := by
      rw [sum_comm]
      exact sum_congr rfl fun _ hd => sum_mult (pos hd) X _

end

/-! ## A symmetric divisor decomposition with the exact overlap -/

noncomputable section

def small (N k : ℕ) := ∑ d ∈ P N, if d ∣ k then (1:ℝ) else 0
def overlap (N k : ℕ) := ∑ d ∈ P N, if d ∣ k ∧ k ≤ d*N then (1:ℝ) else 0

variable {X N k d : ℕ}

theorem change_cut (hk : 0 < k) (N : ℕ) (f : ℕ → ℝ) :
    (∑ d ∈ P N, if d ∣ k then f d else 0) =
      ∑ d ∈ k.divisors, if d ≤ N then f d else 0 := by
  rw [← sum_filter,← sum_filter]
  have he : (P N).filter (· ∣ k) = k.divisors.filter (· ≤ N) := by
    ext d
    constructor
    · intro h
      obtain ⟨hd,hv⟩ := mem_filter.mp h
      exact mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hv,hk.ne'⟩,le hd⟩
    · intro h
      obtain ⟨hd,hv⟩ := mem_filter.mp h
      exact mem_filter.mpr ⟨mem.mpr ⟨Nat.pos_of_mem_divisors hd,hv⟩,(Nat.mem_divisors.mp hd).1⟩
  rw [he]

theorem reflect_cut (hk : 0 < k) (N : ℕ) :
    (∑ d ∈ k.divisors, if k ≤ d*N then (1:ℝ) else 0) =
      ∑ d ∈ k.divisors, if d ≤ N then (1:ℝ) else 0 := by
  have hv (d : ℕ) (h : d ∈ k.divisors) : k/d ∈ k.divisors :=
    Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd (Nat.mem_divisors.mp h).1,hk.ne'⟩
  have he (d : ℕ) (h : d ∈ k.divisors) : k/(k/d) = d :=
    Nat.div_div_self (Nat.mem_divisors.mp h).1 hk.ne'
  apply sum_bij' (fun d _ => k/d) (fun d _ => k/d) hv hv he he
  intro d hd
  have e : k ≤ d*N ↔ k/d ≤ N := by
    have m : d*(k/d) ≤ d*N ↔ k/d ≤ N := mul_le_mul_iff_right₀ (Nat.pos_of_mem_divisors hd)
    rwa [Nat.mul_div_cancel' (Nat.mem_divisors.mp hd).1] at m
  simp only [e]

theorem hyper (hk : 0 < k) (hu : k < (N+1)*(N+1)) :
    tau k = 2*small N k - overlap N k := by
  have ho : overlap N k = ∑ d ∈ k.divisors,
      if d ≤ N then (if k ≤ d*N then (1:ℝ) else 0) else 0 := by
    rw [← change_cut hk]
    unfold overlap
    exact sum_congr rfl fun _ _ => by simp only [ite_and]
  rw [small,change_cut hk,ho,two_mul]
  let f := fun d : ℕ => if k ≤ d*N then (1:ℝ) else 0
  have e : ∑ d ∈ k.divisors, f d = ∑ d ∈ k.divisors, if d ≤ N then (1:ℝ) else 0 :=
    reflect_cut hk N
  nth_rw 1 [← e]
  have h1 : tau k = ∑ _ ∈ k.divisors, (1:ℝ) := by simp [tau]
  rw [h1,← sum_add_distrib,← sum_sub_distrib]
  apply sum_congr rfl
  intro d hd
  have h : d ≤ N ∨ k ≤ d*N := by
    by_cases he : d ≤ N
    · exact Or.inl he
    right
    by_contra! hc
    have heq := Nat.mul_div_cancel' (Nat.mem_divisors.mp hd).1
    have hlt : N < k/d := by
      by_contra! hl
      exact hc.not_ge ((heq.symm.le).trans (Nat.mul_le_mul_left d hl))
    exact hu.not_ge ((Nat.mul_le_mul (Nat.lt_of_not_ge he) hlt).trans heq.le)
  unfold f
  split_ifs <;> norm_num
  all_goals omega

theorem tau_upper (hk : 0 < k) : tau k ≤ 2 * (k.sqrt:ℝ) := by
  rw [hyper hk (Nat.sqrt_lt.mp (Nat.lt_succ_self k.sqrt))]
  have hs : small k.sqrt k ≤ (k.sqrt:ℝ) := by
    unfold small
    calc
      _ ≤ ∑ _ ∈ P k.sqrt, (1:ℝ) := by
        exact sum_le_sum fun _ _ => by split <;> norm_num
      _ = _ := by simp
  have ho : 0 ≤ overlap k.sqrt k := sum_nonneg fun _ _ => by split <;> norm_num
  linarith

theorem hyper_sum {X N : ℕ} (hl : N*N ≤ X) (hu : X < (N+1)*(N+1)) (f : ℕ → ℝ) :
    (∑ n ∈ P X, tau n * f n) =
      2 * (∑ a ∈ P N, ∑ b ∈ P (X/a), f (a*b)) -
        ∑ a ∈ P N, ∑ b ∈ P N, f (a*b) := by
  have h₁ : ∑ n ∈ P X, small N n * f n = ∑ a ∈ P N, ∑ b ∈ P (X/a), f (a*b) := by
    simp only [small,sum_mul,ite_mul,one_mul,zero_mul]
    rw [sum_comm]
    exact sum_congr rfl fun _ h => sum_mult (pos h) _ _
  have h₂ : ∑ n ∈ P X, overlap N n * f n = ∑ a ∈ P N, ∑ b ∈ P N, f (a*b) := by
    simp only [overlap,sum_mul,ite_mul,one_mul,zero_mul]
    rw [sum_comm]
    exact sum_congr rfl fun _ h => sum_cap (pos h) ((Nat.mul_le_mul_right N (le h)).trans hl) _
  rw [← h₁,← h₂,mul_sum,← sum_sub_distrib]
  exact sum_congr rfl fun _ h => by rw [hyper (pos h) ((le h).trans_lt hu),sub_mul,mul_assoc]

end

/-! ## Reduction by character orthogonality -/

noncomputable section
open scoped Classical

def hit (q n : ℕ) : ℝ := if q ∣ n-1 then 1 else 0
def cop (q n : ℕ) : ℝ := if q.Coprime n then 1 else 0
def D (X n : ℕ) := ∑ q ∈ P X, (hit q n - cop q n / q.totient)

variable {X q n : ℕ}

theorem hit_iff (hn : 0 < n) (q : ℕ) :
    (n : ZMod q) = 1 ↔ q ∣ n-1 := by
  rw [← Nat.modEq_iff_dvd' hn,← ZMod.natCast_eq_natCast_iff,Nat.cast_one,eq_comm]

theorem cop_char (q n : ℕ) :
    (1 : DirichletCharacter ℂ q) (n : ZMod q) = (cop q n : ℂ) := by
  unfold cop
  by_cases h : q.Coprime n
  · rw [if_pos h,MulChar.one_apply ((ZMod.isUnit_iff_coprime _ _).mpr h.symm)]
    norm_num
  · rw [if_neg h,MulChar.map_nonunit _
      (fun h' => h ((ZMod.isUnit_iff_coprime n q).mp h').symm)]
    norm_num

theorem cancel_chars (hq : 0 < q) (hn : 0 < n) :
    (q.totient:ℂ)⁻¹ * ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ q)).erase 1,
      χ (n : ZMod q) = ((hit q n - cop q n / q.totient : ℝ) : ℂ) := by
  rw [sum_erase_eq_sub (mem_univ _)]
  let : NeZero q := ⟨hq.ne'⟩
  have ht : (q.totient:ℂ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr hq).ne'
  rw [DirichletCharacter.sum_characters_eq,cop_char]
  simp only [hit_iff hn,hit,Complex.ofReal_sub,Complex.ofReal_div,Complex.ofReal_natCast]
  split_ifs <;> push_cast <;> field_simp
  ring

theorem orthogonal (X : ℕ) :
    average X = (X:ℂ)⁻¹ * ((∑ n ∈ P X, tau n * D X n : ℝ) : ℂ) := by
  unfold average D
  congr 1
  simp only [Complex.ofReal_sum,Complex.ofReal_mul,mul_sum]
  rw [sum_comm (s := P X)]
  apply sum_congr rfl
  intro q hq
  rw [sum_comm]
  apply sum_congr rfl
  intro n hn
  rw [← mul_sum,← sum_mul,← mul_assoc,cancel_chars (pos hq) (pos hn),mul_comm]

end

/-! ## The count in an invertible residue class -/

noncomputable section
variable {q a t : ℕ}

theorem cop_symm (q n : ℕ) : cop q n = cop n q := by
  unfold cop
  split_ifs with h h' h'
  · rfl
  · exact (h' h.symm).elim
  · exact (h h'.symm).elim
  · rfl

theorem cop_mul (q a b : ℕ) : cop q (a*b) = cop q a * cop q b := by
  simp only [cop,Nat.coprime_mul_iff_right,ite_and]
  split_ifs <;> norm_num

theorem cop_abs (q n : ℕ) : |cop q n| ≤ 1 := by
  unfold cop
  split <;> norm_num

theorem shifted_mult {q t : ℕ} (ht : t < q) (B : ℕ) :
    (∑ b ∈ P B, if q ∣ b+t then (1:ℝ) else 0) = (((B+t)/q : ℕ) : ℝ) := by
  have hp : 0 < q := by omega
  have h : ∑ n ∈ P (B+t), (if q ∣ n then (1:ℝ) else 0) = (((B+t)/q : ℕ) : ℝ) := by
    simpa using sum_mult hp (B+t) (fun _ => (1:ℝ))
  rw [← h,← sum_filter,← sum_filter]
  apply sum_bij' (fun b _ => b+t) (fun n _ => n-t)
  · intro b hb
    obtain ⟨h₁,h₂⟩ := mem_filter.mp hb
    have := mem.mp h₁
    exact mem_filter.mpr ⟨mem.mpr (by omega),h₂⟩
  · intro n hn
    obtain ⟨h₁,h₂⟩ := mem_filter.mp hn
    have := mem.mp h₁
    have := Nat.le_of_dvd (pos h₁) h₂
    exact mem_filter.mpr ⟨mem.mpr (by omega),by rwa [Nat.sub_add_cancel (by omega)]⟩
  · intro b _
    exact Nat.add_sub_cancel b t
  · intro n hn
    obtain ⟨h₁,h₂⟩ := mem_filter.mp hn
    exact Nat.sub_add_cancel (ht.le.trans (Nat.le_of_dvd (pos h₁) h₂))
  · exact fun _ _ => rfl

theorem round_err (ht : t < q) (B : ℕ) :
    |(((B+t)/q : ℕ) : ℝ) - (B:ℝ)/q| ≤ 1 := by
  have hq : 0 < q := by omega
  have hq' : (0:ℝ) < q := by positivity
  have hl : (B:ℝ) < (q:ℝ) * ((((B+t)/q : ℕ) : ℝ) + 1) := by
    exact_mod_cast (Nat.le_add_right B t).trans_lt (Nat.lt_mul_div_succ (B+t) hq)
  have hu : (q:ℝ) * (((B+t)/q : ℕ) : ℝ) < B + (q:ℝ) := by
    exact_mod_cast (Nat.mul_div_le (B+t) q).trans_lt (Nat.add_lt_add_left ht B)
  rw [abs_le]
  constructor <;> field_simp <;> linarith

theorem shifted {b : ℕ} (ha : 0 < a) (hb : 0 < b) (hc : a.Coprime q) [NeZero q] :
    q ∣ a*b-1 ↔ q ∣ b + (-(a:ZMod q)⁻¹).val := by
  rw [← hit_iff (Nat.mul_pos ha hb),← ZMod.natCast_eq_zero_iff,Nat.cast_add,
    ZMod.natCast_zmod_val,Nat.cast_mul,← sub_eq_add_neg,sub_eq_zero]
  have h := (ZMod.isUnit_iff_coprime a q).mpr hc
  constructor
  · intro he
    exact h.mul_left_cancel (he.trans (ZMod.mul_inv_of_unit _ h).symm)
  · intro he
    rw [he,ZMod.mul_inv_of_unit _ h]

theorem hit_count (ha : 0 < a) (hq : 0 < q) (B : ℕ) :
    |(∑ b ∈ P B, hit q (a*b)) - cop a q * ((B:ℝ)/q)| ≤ 1 := by
  let : NeZero q := ⟨hq.ne'⟩
  by_cases hc : a.Coprime q
  · let t := (-(a:ZMod q)⁻¹).val
    have ht : t < q := ZMod.val_lt _
    have he : (∑ b ∈ P B, hit q (a*b)) = (((B+t)/q : ℕ) : ℝ) := by
      rw [← shifted_mult ht]
      apply sum_congr rfl
      intro b hb
      simp only [hit,t,shifted ha (pos hb) hc]
    rw [he,cop,if_pos hc,one_mul]
    exact round_err ht B
  · have hz (b : ℕ) (hb : b ∈ P B) : hit q (a*b) = 0 := by
      unfold hit
      rw [if_neg]
      intro h
      have he := (hit_iff (Nat.mul_pos ha (pos hb)) q).mpr h
      rw [Nat.cast_mul] at he
      exact hc ((ZMod.isUnit_iff_coprime a q).mp
        (isUnit_of_mul_isUnit_left (he ▸ isUnit_one)))
    rw [sum_eq_zero hz,cop,if_neg hc]
    norm_num

end

/-! ## Removing the coprimality conditions -/

noncomputable section

def mu (d : ℕ) := (ArithmeticFunction.moebius d : ℝ)
def CH (q B : ℕ) := ∑ b ∈ P B, cop q b * (b:ℝ)⁻¹
def units (q B : ℕ) := ∑ b ∈ P B, cop q b

variable {q d : ℕ}

theorem mu_bound (d : ℕ) : |mu d| ≤ 1 := by
  unfold mu
  exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n := d))

open ArithmeticFunction in
theorem cop_ie (hq : 0 < q) (n : ℕ) :
    cop q n = ∑ d ∈ q.divisors, if d ∣ n then mu d else 0 := by
  rw [← sum_filter]
  have he : (q.divisors.filter (· ∣ n)) = (q.gcd n).divisors := by
    ext d
    simp only [mem_filter,Nat.mem_divisors,Nat.dvd_gcd_iff,hq.ne',
      (Nat.gcd_pos_of_pos_left n hq).ne',ne_eq,not_false_eq_true,and_true]
  rw [he]
  unfold mu
  rw [← Int.cast_sum,← coe_mul_zeta_apply,moebius_mul_coe_zeta,one_apply]
  simp only [cop,Nat.coprime_iff_gcd_eq_one,Int.cast_ite,Int.cast_one,Int.cast_zero]

theorem weighted_units (hq : 0 < q) (B : ℕ) (f : ℕ → ℝ) :
    (∑ b ∈ P B, cop q b * f b) =
      ∑ d ∈ q.divisors, mu d * ∑ j ∈ P (B/d), f (d*j) := by
  simp only [cop_ie hq,sum_mul,ite_mul,zero_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro d hd
  rw [sum_mult (Nat.pos_of_mem_divisors hd) B (fun k => mu d * f k),mul_sum]

theorem ch_formula (hq : 0 < q) (B : ℕ) :
    CH q B = ∑ d ∈ q.divisors, mu d * (d:ℝ)⁻¹ * H (B/d) := by
  rw [CH,weighted_units hq B (fun b => (b:ℝ)⁻¹)]
  simp only [H,Nat.cast_mul,mul_inv,← mul_sum,mul_assoc]

theorem count_formula (hq : 0 < q) (B : ℕ) :
    units q B = ∑ d ∈ q.divisors, mu d * (((B/d):ℕ):ℝ) := by
  simpa [units] using weighted_units hq B (fun _ => (1:ℝ))

theorem full_count (q : ℕ) : units q q = q.totient := by
  have hr : ∑ n ∈ range q, cop q n = (q.totient:ℝ) := by
    rw [Nat.totient_eq_card_coprime]
    simp only [cop,← sum_filter,sum_const,nsmul_eq_mul,mul_one]
  have he : P q = Ico 1 (q+1) := by
    ext x
    rw [mem,mem_Ico]
    omega
  have h0 : cop q q = cop q 0 := by simp only [cop,Nat.coprime_self,Nat.coprime_zero_right]
  rw [units,he,sum_Ico_eq_sub _ (by omega),sum_range_succ,hr,h0,sum_range_one]
  ring

theorem principal_error (hq : 0 < q) (B : ℕ) :
    |units q B - (B:ℝ) / q * q.totient| ≤ tau q := by
  rw [← full_count q,count_formula hq,count_formula hq,mul_sum,← sum_sub_distrib]
  apply (abs_sum_le_sum_abs ..).trans
  have h : tau q = ∑ _ ∈ q.divisors, (1:ℝ) := by simp [tau]
  rw [h]
  apply sum_le_sum
  intro d hd
  have hd' : 0 < d := Nat.pos_of_mem_divisors hd
  have hr := round_err (t := 0) hd' B
  rw [Nat.add_zero] at hr
  rw [Nat.cast_div (Nat.mem_divisors.mp hd).1 (by positivity : (d:ℝ) ≠ 0)]
  rw [show (B:ℝ) / q * (mu d * ((q:ℝ)/d)) = mu d * ((B:ℝ)/d) by field_simp]
  rw [← mul_sub,abs_mul]
  exact mul_le_one₀ (mu_bound _) (abs_nonneg _) hr

end

/-! ## Averaging the principal character errors -/

noncomputable section

variable {q X : ℕ}

theorem root_sum (B : ℕ) :
    (∑ b ∈ P B, (√(b:ℝ))⁻¹) ≤ 2 * √(B:ℝ) := by
  induction B with
  | zero => simp [P]
  | succ B ih =>
    rw [P,sum_Icc_succ_top (by omega)]
    push_cast
    have ht : (√((B:ℝ)+1))⁻¹ ≤ 2 * (√((B:ℝ)+1) - √(B:ℝ)) := by
      rw [inv_le_iff_one_le_mul₀ (by positivity)]
      nlinarith [sq_nonneg (√((B:ℝ)+1) - √(B:ℝ)),
        Real.sq_sqrt (show (0:ℝ) ≤ B by positivity),
        Real.sq_sqrt (show (0:ℝ) ≤ B + 1 by positivity)]
    unfold P at ih
    linarith

theorem totient_lb (hq : 0 < q) : √(q:ℝ) ≤ 2 * (q.totient:ℝ) := by
  have ht := Nat.totient_pos.mpr hq
  have hl : (q:ℝ) ≤ tau q * q.totient := by
    have hh : q ≤ q.divisors.card * q.totient :=
      calc
        q = ∑ d ∈ q.divisors, d.totient := (Nat.sum_totient q).symm
        _ ≤ ∑ _ ∈ q.divisors, q.totient := sum_le_sum fun d hd =>
          Nat.le_of_dvd ht (Nat.totient_dvd_of_dvd (Nat.mem_divisors.mp hd).1)
        _ = _ := by simp
    unfold tau
    exact_mod_cast hh
  have hsq : (q.sqrt:ℝ) ≤ √(q:ℝ) := by
    rw [Real.le_sqrt (by positivity) (by positivity),sq]
    exact_mod_cast Nat.sqrt_le q
  apply le_of_mul_le_mul_left _ (Real.sqrt_pos_of_pos (show 0 < (q:ℝ) by positivity))
  rw [Real.mul_self_sqrt (by positivity)]
  calc
    _ ≤ tau q * q.totient := hl
    _ ≤ (2 * √(q:ℝ)) * q.totient :=
      mul_le_mul_of_nonneg_right ((tau_upper hq).trans (by gcongr)) (by positivity)
    _ = _ := by ring

theorem totient_sum (X : ℕ) :
    (∑ q ∈ P X, tau q / q.totient) ≤ 4 * √(X:ℝ) * H X := by
  calc
    _ ≤ ∑ q ∈ P X, ∑ _ ∈ q.divisors, 2 * (√(q:ℝ))⁻¹ := by
      apply sum_le_sum
      intro q hq
      have hp := pos hq
      have ht := Nat.totient_pos.mpr hp
      rw [sum_const,nsmul_eq_mul,tau,div_eq_mul_inv]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      rw [inv_le_iff_one_le_mul₀ (by positivity),← div_eq_mul_inv]
      field_simp
      linarith [totient_lb hp]
    _ = ∑ d ∈ P X, ∑ b ∈ P (X/d), 2 * (√((d*b:ℕ):ℝ))⁻¹ :=
      switch X (fun _ q => 2 * (√(q:ℝ))⁻¹)
    _ ≤ ∑ d ∈ P X, 4 * √(X:ℝ) * (d:ℝ)⁻¹ := by
      apply sum_le_sum
      intro d hd
      have hp := pos hd
      have ht := Real.sqrt_le_sqrt (Nat.cast_div_le (α := ℝ) (m := X) (n := d))
      rw [Real.sqrt_div (by positivity)] at ht
      simp only [Nat.cast_mul,Real.sqrt_mul (Nat.cast_nonneg _),mul_inv,← mul_assoc,← mul_sum]
      calc
        _ ≤ 2 * (√(d:ℝ))⁻¹ * (2 * (√(X:ℝ) / √(d:ℝ))) :=
          mul_le_mul_of_nonneg_left ((root_sum _).trans (by gcongr)) (by positivity)
        _ = _ := by
          field_simp
          rw [Real.sq_sqrt (by positivity)]
          ring
    _ = _ := (mul_sum ..).symm

theorem principal (a B X : ℕ) :
    |(∑ b ∈ P B, ∑ q ∈ P X, cop q (a*b) / q.totient) - B * CH a X| ≤
      4 * √(X:ℝ) * H X := by
  rw [sum_comm,CH,mul_sum,← sum_sub_distrib]
  apply (abs_sum_le_sum_abs ..).trans
  apply le_trans _ (totient_sum X)
  apply sum_le_sum
  intro q hq
  have hp := pos hq
  have ht := Nat.totient_pos.mpr hp
  simp only [cop_mul,← sum_div,← mul_sum]
  rw [← units]
  rw [cop_symm a q,show cop q a * units q B / q.totient - B * (cop q a * (q:ℝ)⁻¹) =
    cop q a * (units q B - (B:ℝ) / q * q.totient) / q.totient by field_simp]
  rw [abs_div,abs_of_nonneg (show 0 ≤ (q.totient:ℝ) by positivity),abs_mul]
  apply div_le_div_of_nonneg_right _ (by positivity)
  simpa only [one_mul] using mul_le_mul (cop_abs q a) (principal_error hp B)
    (abs_nonneg _) (by norm_num)

end

/-! ## The shifted divisor decomposition, including the exceptional product -/

noncomputable section
variable {X N a B q n : ℕ}

theorem small_hit (N n : ℕ) : small N (n-1) = ∑ q ∈ P N, hit q n := rfl

theorem shift_hyper (hn : n ∈ P X) (hu : X < (N+1)*(N+1)) :
    (∑ q ∈ P X, hit q n) = 2*small N (n-1) - overlap N (n-1) +
      if n = 1 then (X:ℝ) - N else 0 := by
  by_cases he : n = 1
  · subst n
    simp [hit,small,overlap]
    ring
  have h := mem.mp hn
  have hp : 0 < n-1 := by omega
  rw [if_neg he,add_zero,← hyper hp (by omega),← small_hit,small,change_cut hp X (fun _ => 1)]
  have ht : tau (n-1) = ∑ _ ∈ (n-1).divisors, (1:ℝ) := by simp [tau]
  rw [ht]
  exact sum_congr rfl fun d hd => if_pos ((Nat.divisor_le hd).trans (by omega))

theorem small_err (ha : 0 < a) (B N : ℕ) :
    |(∑ b ∈ P B, small N (a*b-1)) - B * CH a N| ≤ N := by
  simp only [small_hit,CH,mul_sum]
  rw [sum_comm,← sum_sub_distrib]
  apply (abs_sum_le_sum_abs ..).trans
  have h : (N:ℝ) = ∑ _ ∈ P N, (1:ℝ) := by simp
  rw [h]
  apply sum_le_sum
  intro q hq
  rw [show B * (cop a q * (q:ℝ)⁻¹) = cop a q * ((B:ℝ)/q) by ring]
  exact hit_count ha (pos hq) B

theorem local_overlap (ha : 0 < a) (hq : 0 < q) (N B : ℕ) :
    (∑ b ∈ P B, if q ∣ a*b-1 ∧ a*b-1 ≤ q*N then (1:ℝ) else 0) ≤
      N / (a:ℝ) + 2 := by
  let C := (q*N+1)/a
  calc
    _ ≤ ∑ b ∈ P C, hit q (a*b) := by
      rw [← sum_filter]
      unfold hit
      rw [← sum_filter]
      apply sum_le_sum_of_subset_of_nonneg _ (by intros; norm_num)
      intro b hb
      obtain ⟨h,hv,hw⟩ := mem_filter.mp hb
      refine mem_filter.mpr ⟨mem.mpr ⟨pos h,(Nat.le_div_iff_mul_le ha).mpr ?_⟩,hv⟩
      rw [mul_comm]
      omega
    _ ≤ (C:ℝ)/q + 1 := by
      have h := (abs_le.mp (hit_count ha hq C)).2
      have hc := (le_abs_self (cop a q)).trans (cop_abs a q)
      linarith [mul_le_mul_of_nonneg_right hc (show 0 ≤ (C:ℝ)/q by positivity)]
    _ ≤ ((q:ℝ)*N+1)/a/q+1 := by
      have h : (C:ℝ) ≤ ((q:ℝ)*N + 1)/a := by
        simpa [C] using (Nat.cast_div_le (α := ℝ) (m := q*N+1) (n := a))
      gcongr
    _ ≤ _ := by
      have h : 1 ≤ (a:ℝ)*q := by exact_mod_cast Nat.mul_pos ha hq
      field_simp
      linarith

theorem overlap_sum (ha : 0 < a) (hl : N*N ≤ X) (B : ℕ) :
    |∑ b ∈ P B, overlap N (a*b-1)| ≤ (X:ℝ)/a + 2*N := by
  unfold overlap
  rw [sum_comm,abs_of_nonneg]
  · apply le_trans (sum_le_sum fun q hq => local_overlap ha (pos hq) N B)
    rw [sum_const,nsmul_eq_mul,size]
    have h : (N:ℝ)*N ≤ X := by exact_mod_cast hl
    field_simp
    linarith
  · exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => by split <;> norm_num

theorem edge_sum (ha : 0 < a) (ht : N ≤ X) (B : ℕ) :
    |∑ b ∈ P B, if a*b = 1 then (X:ℝ) - N else 0| ≤ (X:ℝ)/a := by
  by_cases h : a = 1
  · subst a
    simp only [one_mul,sum_ite_eq',Nat.cast_one,div_one]
    split
    · rw [abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast ht))]
      exact sub_le_self _ (by positivity)
    · rw [abs_zero]
      positivity
  · have hn : ∀ b, a*b ≠ 1 := fun b e => h (Nat.dvd_one.mp ⟨b,e.symm⟩)
    simp only [hn,↓reduceIte,sum_const_zero,abs_zero]
    positivity

theorem hits_row (ha : 0 < a) (hl : N*N ≤ X) (hu : X < (N+1)*(N+1))
    (ht : N ≤ X) (hb : B ≤ X/a) :
    |(∑ b ∈ P B, ∑ q ∈ P X, hit q (a*b)) - 2 * B * CH a N| ≤
      2 * ((X:ℝ)/a) + 4*N := by
  have he : (∑ b ∈ P B, ∑ q ∈ P X, hit q (a*b)) = ∑ b ∈ P B,
      (2*small N (a*b-1) - overlap N (a*b-1) +
        if a*b = 1 then (X:ℝ)-N else 0) :=
    sum_congr rfl fun _ h => shift_hyper (div_P ha (Icc_subset_Icc_right hb h)) hu
  rw [he,sum_add_distrib,sum_sub_distrib,← mul_sum]
  obtain ⟨h₁,h₂⟩ := abs_le.mp (small_err ha B N)
  obtain ⟨h₃,h₄⟩ := abs_le.mp (overlap_sum ha hl B)
  obtain ⟨h₅,h₆⟩ := abs_le.mp (edge_sum ha ht B)
  rw [abs_le]
  constructor <;> linarith

end

/-! ## The harmonic main terms -/

noncomputable section
variable {X N a B d : ℕ}

theorem h_log (hd : 0 < d) (ht : d ≤ X) :
    Real.log X - Real.log d ≤ H (X/d) ∧ H (X/d) ≤ 1 + (Real.log X - Real.log d) := by
  have hp := hd.trans_le ht
  have hx : 1 ≤ (X:ℝ)/d := (one_le_div (by positivity)).mpr (by exact_mod_cast ht)
  have hl := log_le_harmonic_floor _ (zero_le_one.trans hx)
  have hu := harmonic_floor_le_one_add_log _ hx
  rw [h_eq,← Real.log_div (by positivity) (by positivity)]
  rw [Nat.floor_div_natCast,Nat.floor_natCast] at hl hu
  exact ⟨hl,hu⟩

theorem h_close (hd : 0 < d) (ht : d ≤ N) (hl : N*N ≤ X) (hu : X < (N+1)*(N+1)) :
    |2 * H (N/d) - H (X/d)| ≤ H d + 4 := by
  have hp := hd.trans_le ht
  have hN : N ≤ X := (Nat.le_mul_of_pos_right N hp).trans hl
  obtain ⟨l₁,u₁⟩ := h_log hd ht
  obtain ⟨l₂,u₂⟩ := h_log hd (ht.trans hN)
  have l₃ := Real.log_le_log (show 0 < (N:ℝ)*N by positivity)
    (show (N:ℝ)*N ≤ X by exact_mod_cast hl)
  have h₁ : (N+1)*(N+1) ≤ (2*N)*(2*N) := Nat.mul_le_mul (by omega) (by omega)
  have u₃ := Real.log_le_log (show 0 < (X:ℝ) by exact_mod_cast hp.trans_le hN)
    (show (X:ℝ) ≤ 2*N*(2*N) by exact_mod_cast hu.le.trans h₁)
  rw [Real.log_mul (by positivity) (by positivity)] at l₃
  rw [Real.log_mul (by positivity) (by positivity),Real.log_mul (by norm_num) (by positivity)] at u₃
  have l₄ := Real.log_nonneg (show 1 ≤ (d:ℝ) by exact_mod_cast hd)
  have u₄ := log_le_harmonic_floor (d:ℝ) (by positivity)
  rw [Nat.floor_natCast,← h_eq] at u₄
  have h₂ := Real.log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num)
  rw [abs_le]
  constructor <;> linarith

theorem telescope (n : ℕ) :
    ∑ d ∈ P n, (H d + 4) / (d:ℝ)^2 ≤ 20 - 4 * (H n + 5) / ((n:ℝ)+1) := by
  induction n with
  | zero => norm_num [P,H]
  | succ n ih =>
    have hs : H (n+1) = H n + ((n:ℝ)+1)⁻¹ := by
      rw [H,P,sum_Icc_succ_top (by omega),H,P]
      push_cast
      rfl
    rw [P,sum_Icc_succ_top (by omega),hs]
    push_cast
    apply (add_le_add_left ih _).trans
    have h := h_nn n
    have hn : 0 ≤ (n:ℝ) := by positivity
    have h₁ : ((n:ℝ)+1)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
    apply le_trans (add_le_add_right (div_le_div_of_nonneg_right
      (add_le_add_left (add_le_add_right h₁ _) _) (by positivity)) _)
    field_simp
    nlinarith [mul_nonneg h hn]

def weight (a : ℕ) := ∑ d ∈ a.divisors, (H d + 4) / (d:ℝ)

theorem weight_nn (a : ℕ) : 0 ≤ weight a :=
  sum_nonneg fun d _ => div_nonneg (add_nonneg (h_nn d) (by norm_num)) (by positivity)

theorem ch_close (ha : a ∈ P N) (hl : N*N ≤ X) (hu : X < (N+1)*(N+1)) :
    |2 * CH a N - CH a X| ≤ weight a := by
  rw [ch_formula (pos ha),ch_formula (pos ha),mul_sum,← sum_sub_distrib]
  apply (abs_sum_le_sum_abs ..).trans
  apply sum_le_sum
  intro d hd
  have h := h_close (Nat.pos_of_mem_divisors hd) ((Nat.divisor_le hd).trans (le ha)) hl hu
  rw [show 2 * (mu d * (d:ℝ)⁻¹ * H (N/d)) - mu d * (d:ℝ)⁻¹ * H (X/d) =
      mu d * (2 * H (N/d) - H (X/d)) / (d:ℝ) by ring,abs_div,abs_mul,
    abs_of_nonneg (show 0 ≤ (d:ℝ) by positivity)]
  apply div_le_div_of_nonneg_right _ (by positivity)
  simpa only [one_mul] using mul_le_mul (mu_bound d) h (abs_nonneg _) (by norm_num)

theorem weight_sum (N : ℕ) :
    (∑ a ∈ P N, weight a / (a:ℝ)) ≤ 20 * H N := by
  simp only [weight,sum_div]
  rw [switch N (fun d a => (H d + 4) / (d:ℝ) / (a:ℝ))]
  calc
    _ ≤ ∑ d ∈ P N, (H d + 4) / (d:ℝ)^2 * H N := by
      apply sum_le_sum
      intro d hd
      have h := h_nn d
      apply le_trans _ (mul_le_mul_of_nonneg_left (h_mono (Nat.div_le_self N d))
        (show 0 ≤ (H d + 4) / (d:ℝ)^2 by positivity))
      rw [show H (N/d) = ∑ b ∈ P (N/d), (b:ℝ)⁻¹ by rfl,mul_sum]
      apply sum_le_sum
      intro b hb
      rw [Nat.cast_mul]
      exact le_of_eq (by ring)
    _ ≤ _ := by
      rw [← sum_mul]
      apply mul_le_mul_of_nonneg_right _ (h_nn _)
      have h := h_nn N
      exact (telescope N).trans (sub_le_self _ (by positivity))

end

/-! ## Adding the rows and dividing by the cutoff -/

noncomputable section
variable {X N a B : ℕ}

theorem one_row (ha : a ∈ P N) (hl : N*N ≤ X) (hu : X < (N+1)*(N+1))
    (ht : N ≤ X) (hb : B ≤ X/a) :
    |∑ b ∈ P B, D X (a*b)| ≤
      2*X*(a:ℝ)⁻¹ + X*(weight a / a) + (4*N + 4*√(X:ℝ)*H X) := by
  unfold D
  simp only [sum_sub_distrib]
  have hh := hits_row (pos ha) hl hu ht hb
  have hp := principal a B X
  have he : |(B:ℝ)*(2*CH a N - CH a X)| ≤ (X:ℝ)/a * weight a := by
    rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg B)]
    exact mul_le_mul ((Nat.cast_le.mpr hb).trans Nat.cast_div_le) (ch_close ha hl hu)
      (abs_nonneg _) (by positivity)
  obtain ⟨h₁,h₂⟩ := abs_le.mp hh
  obtain ⟨h₃,h₄⟩ := abs_le.mp hp
  obtain ⟨h₅,h₆⟩ := abs_le.mp he
  rw [abs_le]
  simp only [div_eq_mul_inv] at *
  constructor <;> linarith

theorem rows (hx : 1 ≤ X) (hl : N*N ≤ X) (hu : X < (N+1)*(N+1))
    (ht : N ≤ X) (B : ℕ → ℕ) (hb : ∀ a ∈ P N, B a ≤ X/a) :
    |∑ a ∈ P N, ∑ b ∈ P (B a), D X (a*b)| ≤ 30 * X * H X := by
  apply (abs_sum_le_sum_abs ..).trans
  apply le_trans (sum_le_sum fun _ ha => one_row ha hl hu ht (hb _ ha))
  rw [sum_add_distrib,sum_add_distrib,sum_const,nsmul_eq_mul,size,← mul_sum,← mul_sum]
  have he : ∑ a ∈ P N, (a:ℝ)⁻¹ = H N := rfl
  rw [he]
  have h₁ := mul_le_mul_of_nonneg_left (h_mono ht) (show (0:ℝ) ≤ 2*X by positivity)
  have h₂ := mul_le_mul_of_nonneg_left ((weight_sum N).trans
    (mul_le_mul_of_nonneg_left (h_mono ht) (by norm_num))) (Nat.cast_nonneg X)
  have hl' : (N:ℝ)*N ≤ X := by exact_mod_cast hl
  have h₃ : (N:ℝ) * N ≤ X * H X :=
    hl'.trans (le_mul_of_one_le_right (by positivity) (h_one hx))
  have h₄ : (N:ℝ) * √(X:ℝ) ≤ X := by
    have hr : (N:ℝ) ≤ √(X:ℝ) := by
      rw [Real.le_sqrt (by positivity) (by positivity),sq]
      exact hl'
    exact (mul_le_mul_of_nonneg_right hr (by positivity)).trans_eq
      (Real.mul_self_sqrt (by positivity))
  linarith [mul_le_mul_of_nonneg_right h₄ (h_nn X)]

theorem total (hx : 1 ≤ X) :
    |∑ n ∈ P X, tau n * D X n| ≤ 90 * X * H X := by
  let N := X.sqrt
  have hl : N*N ≤ X := Nat.sqrt_le X
  have hu : X < (N+1)*(N+1) := Nat.lt_succ_sqrt X
  have ht : N ≤ X := Nat.sqrt_le_self X
  have hb : ∀ a ∈ P N, N ≤ X/a := fun a ha =>
    (Nat.le_div_iff_mul_le (pos ha)).mpr ((Nat.mul_le_mul_left N (le ha)).trans hl)
  rw [hyper_sum hl hu,abs_le]
  obtain ⟨h₁,h₂⟩ := abs_le.mp (rows hx hl hu ht (fun a => X/a) (fun _ _ => le_rfl))
  obtain ⟨h₃,h₄⟩ := abs_le.mp (rows hx hl hu ht (fun _ => N) hb)
  constructor <;> linarith

end
end DoubleSwitch

open DoubleSwitch OMA.S_mo_264605 in
theorem OMA.solution : type_of% @OMA.S_mo_264605.main := by
  intro X hx
  rw [orthogonal,norm_mul,norm_inv,Complex.norm_natCast,Complex.norm_real,Real.norm_eq_abs]
  calc
    _ ≤ (X:ℝ)⁻¹ * (90 * X * H X) := mul_le_mul_of_nonneg_left (total hx) (by positivity)
    _ = 90 * H X := by field_simp
    _ ≤ 90 * (1 + Real.log X) := by
      have h := harmonic_le_one_add_log X
      rw [← h_eq] at h
      exact mul_le_mul_of_nonneg_left h (by norm_num)
