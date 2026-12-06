import OMAStatements.S_mo_178694
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.Data.Nat.Choose.Bounds

namespace OMA.S_mo_178694.UrnMix

open scoped BigOperators

section Generic

variable {V : Type*} [Fintype V] [DecidableEq V] {K : V → V → ℝ}

theorem step_bounds (hK : ∀ x y, 0 ≤ K x y) (hr : ∀ x, ∑ y, K x y = 1) {f : V → ℝ} {lo hi : ℝ}
    (hlo : ∀ y, lo ≤ f y) (hhi : ∀ y, f y ≤ hi) (x : V) :
    lo ≤ step K f x ∧ step K f x ≤ hi := by
  unfold step
  constructor
  · calc lo = ∑ y, K x y * lo := by rw [← Finset.sum_mul, hr x, one_mul]
      _ ≤ ∑ y, K x y * f y :=
        Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (hlo y) (hK x y)
  · calc ∑ y, K x y * f y ≤ ∑ y, K x y * hi :=
        Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (hhi y) (hK x y)
      _ = hi := by rw [← Finset.sum_mul, hr x, one_mul]

theorem iter_bounds (hK : ∀ x y, 0 ≤ K x y) (hr : ∀ x, ∑ y, K x y = 1) {f : V → ℝ} {lo hi : ℝ}
    (hlo : ∀ y, lo ≤ f y) (hhi : ∀ y, f y ≤ hi) (n : ℕ) (x : V) :
    lo ≤ (step K)^[n] f x ∧ (step K)^[n] f x ≤ hi := by
  induction n generalizing f with
  | zero => exact ⟨hlo x, hhi x⟩
  | succ n ih =>
    rw [Function.iterate_succ_apply]
    exact ih (f := step K f) (fun y => (step_bounds hK hr hlo hhi y).1)
      (fun y => (step_bounds hK hr hlo hhi y).2)

theorem iter_eq_sum (n : ℕ) (g : V → ℝ) (x : V) :
    (step K)^[n] g x = ∑ y, power K n x y * g y := by
  induction n generalizing g with
  | zero =>
    simp [power]
  | succ n ih =>
    have this : ∀ y, power K (n+1) x y = ∑ z, power K n x z * K z y := by
      intro y
      show (step K)^[n+1] (fun z => if z = y then (1:ℝ) else 0) x = _
      rw [Function.iterate_succ_apply, ih]
      refine Finset.sum_congr rfl fun z _ => ?_
      simp [step]
    rw [Function.iterate_succ_apply, ih (step K g)]
    simp only [this, step, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun z _ => ?_
    ring

theorem power_nonneg (hK : ∀ x y, 0 ≤ K x y) (hr : ∀ x, ∑ y, K x y = 1) (n : ℕ) (x y : V) :
    0 ≤ power K n x y := by
  unfold power
  exact (iter_bounds hK hr (f := fun z => if z = y then (1:ℝ) else 0) (lo := 0) (hi := 1)
    (fun z => by split_ifs <;> norm_num) (fun z => by split_ifs <;> norm_num) n x).1

theorem power_le_one (hK : ∀ x y, 0 ≤ K x y) (hr : ∀ x, ∑ y, K x y = 1) (n : ℕ) (x y : V) :
    power K n x y ≤ 1 := by
  unfold power
  exact (iter_bounds hK hr (f := fun z => if z = y then (1:ℝ) else 0) (lo := 0) (hi := 1)
    (fun z => by split_ifs <;> norm_num) (fun z => by split_ifs <;> norm_num) n x).2

theorem power_sum (hK : ∀ x y, 0 ≤ K x y) (hr : ∀ x, ∑ y, K x y = 1) (n : ℕ) (x : V) :
    ∑ y, power K n x y = 1 := by
  have h := iter_eq_sum (K := K) n (fun _ => (1:ℝ)) x
  have h2 := iter_bounds hK hr (f := fun _ => (1:ℝ)) (lo := 1) (hi := 1) (fun _ => le_rfl)
    (fun _ => le_rfl) n x
  simp only [mul_one] at h
  have := le_antisymm h2.2 h2.1
  rw [h] at this
  exact this

/-- one-block contraction -/
theorem block_step (hK : ∀ x y, 0 ≤ K x y) (hr : ∀ x, ∑ y, K x y = 1) {a : V} {m : ℕ} {ε : ℝ}
    (hε : ∀ x, ε ≤ power K m x a) {g : V → ℝ} {lo hi : ℝ}
    (hlo : ∀ y, lo ≤ g y) (hhi : ∀ y, g y ≤ hi) (x : V) :
    ε * g a + (1 - ε) * lo ≤ (step K)^[m] g x ∧ (step K)^[m] g x ≤ ε * g a + (1 - ε) * hi := by
  rw [iter_eq_sum]
  set P := fun y => power K m x y with hP
  set Q := fun y => P y - (if y = a then ε else 0) with hQ
  have hQnn : ∀ y, 0 ≤ Q y := by
    intro y
    simp only [hQ, hP]
    by_cases h : y = a
    · subst h; simpa using hε x
    · simpa [h] using power_nonneg hK hr m x y
  have hQs : ∑ y, Q y = 1 - ε := by
    simp only [hQ, Finset.sum_sub_distrib]
    rw [power_sum hK hr m x]
    simp
  have hdec : ∑ y, power K m x y * g y = ε * g a + ∑ y, Q y * g y := by
    have : ∀ y, power K m x y * g y = (if y = a then ε else 0) * g y + Q y * g y := by
      intro y; simp only [hQ, hP]; ring
    simp only [this, Finset.sum_add_distrib]
    simp
  rw [hdec]
  constructor
  · have : (1 - ε) * lo = ∑ y, Q y * lo := by rw [← Finset.sum_mul, hQs]
    have h2 : ∑ y, Q y * lo ≤ ∑ y, Q y * g y :=
      Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (hlo y) (hQnn y)
    linarith
  · have : (1 - ε) * hi = ∑ y, Q y * hi := by rw [← Finset.sum_mul, hQs]
    have h2 : ∑ y, Q y * g y ≤ ∑ y, Q y * hi :=
      Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (hhi y) (hQnn y)
    linarith

theorem block_iter (hK : ∀ x y, 0 ≤ K x y) (hr : ∀ x, ∑ y, K x y = 1) {a : V} {m : ℕ} {ε : ℝ}
    (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    (hε : ∀ x, ε ≤ power K m x a) (t : ℕ) :
    ∀ {g : V → ℝ} {lo hi : ℝ}, (∀ y, lo ≤ g y) → (∀ y, g y ≤ hi) →
    ∃ lo' hi' : ℝ, lo ≤ lo' ∧ hi' ≤ hi ∧ hi' - lo' ≤ (1 - ε)^t * (hi - lo) ∧
      ∀ x, lo' ≤ (step K)^[m*t] g x ∧ (step K)^[m*t] g x ≤ hi' := by
  induction t with
  | zero =>
    intro g lo hi hlo hhi
    exact ⟨lo, hi, le_rfl, le_rfl, by simp, fun x => ⟨hlo x, hhi x⟩⟩
  | succ t ih =>
    intro g lo hi hlo hhi
    have hb := fun x => block_step hK hr hε hlo hhi x
    obtain ⟨lo', hi', h1, h2, h3, h4⟩ := ih (g := (step K)^[m] g)
      (lo := ε * g a + (1 - ε) * lo) (hi := ε * g a + (1 - ε) * hi)
      (fun y => (hb y).1) (fun y => (hb y).2)
    refine ⟨lo', hi', ?_, ?_, ?_, ?_⟩
    · have := hlo a
      nlinarith
    · have := hhi a
      nlinarith
    · calc hi' - lo' ≤ (1 - ε)^t * ((ε * g a + (1 - ε) * hi) - (ε * g a + (1 - ε) * lo)) := h3
        _ = (1 - ε)^(t+1) * (hi - lo) := by ring
    · intro x
      have : m * (t+1) = m * t + m := by ring
      rw [this, Function.iterate_add_apply]
      exact h4 x

theorem step_stat {p : V → ℝ} (hp : stationary K p) (f : V → ℝ) :
    ∑ x, p x * step K f x = ∑ x, p x * f x := by
  unfold step
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => ?_
  have := hp.2 y
  calc ∑ x, p x * (K x y * f y) = (∑ x, p x * K x y) * f y := by
        rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun x _ => ?_; ring
    _ = p y * f y := by rw [this]

theorem iter_stat {p : V → ℝ} (hp : stationary K p) (n : ℕ) (f : V → ℝ) :
    ∑ x, p x * (step K)^[n] f x = ∑ x, p x * f x := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    rw [show (step K)^[n+1] f = (step K)^[n] (step K f) from Function.iterate_succ_apply _ _ _]
    rw [ih, step_stat hp]

theorem stat_bound (hK : ∀ x y, 0 ≤ K x y) (hr : ∀ x, ∑ y, K x y = 1) {a : V} {m : ℕ} {ε : ℝ}
    (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (hε : ∀ x, ε ≤ power K m x a)
    {p : V → ℝ} (hp : stationary K p) {f : V → ℝ} {lo hi : ℝ}
    (hlo : ∀ y, lo ≤ f y) (hhi : ∀ y, f y ≤ hi) (t r : ℕ) (s : V) :
    |(step K)^[m*t+r] f s - ∑ z, p z * f z| ≤ (1 - ε)^t * (hi - lo) := by
  have hg := iter_bounds hK hr hlo hhi r
  obtain ⟨lo', hi', h1, h2, h3, h4⟩ := block_iter hK hr hε0 hε1 hε t
    (g := (step K)^[r] f) (lo := lo) (hi := hi) (fun y => (hg y).1) (fun y => (hg y).2)
  have e : (step K)^[m*t+r] f = (step K)^[m*t] ((step K)^[r] f) := by
    funext x; rw [Function.iterate_add_apply]
  have hs := iter_stat hp (m*t+r) f
  rw [e] at hs ⊢
  have hlo2 : lo' ≤ ∑ z, p z * f z := by
    rw [← hs]
    calc lo' = ∑ z, p z * lo' := by rw [← Finset.sum_mul, hp.1.2, one_mul]
      _ ≤ _ := Finset.sum_le_sum fun z _ => mul_le_mul_of_nonneg_left (h4 z).1 (hp.1.1 z)
  have hhi2 : ∑ z, p z * f z ≤ hi' := by
    rw [← hs]
    calc _ ≤ ∑ z, p z * hi' :=
          Finset.sum_le_sum fun z _ => mul_le_mul_of_nonneg_left (h4 z).2 (hp.1.1 z)
      _ = hi' := by rw [← Finset.sum_mul, hp.1.2, one_mul]
  rw [abs_le]
  have := h4 s
  constructor <;> linarith

theorem stat_unique (hK : ∀ x y, 0 ≤ K x y) (hr : ∀ x, ∑ y, K x y = 1) {a : V} {m : ℕ} {ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hε : ∀ x, ε ≤ power K m x a)
    {p q : V → ℝ} (hp : stationary K p) (hq : stationary K q) : q = p := by
  funext z
  have key : ∀ t : ℕ, |q z - p z| ≤ 2 * (1 - ε)^t := by
    intro t
    have f1 := stat_bound hK hr hε0.le hε1 hε hp (f := fun z' => if z' = z then (1:ℝ) else 0)
      (lo := 0) (hi := 1) (fun y => by split_ifs <;> norm_num) (fun y => by split_ifs <;> norm_num)
      t 0 a
    have f2 := stat_bound hK hr hε0.le hε1 hε hq (f := fun z' => if z' = z then (1:ℝ) else 0)
      (lo := 0) (hi := 1) (fun y => by split_ifs <;> norm_num) (fun y => by split_ifs <;> norm_num)
      t 0 a
    simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true,
      sub_zero] at f1 f2
    rw [abs_le] at f1 f2 ⊢
    constructor <;> linarith [f1.1, f1.2, f2.1, f2.2]
  have hlim : Filter.Tendsto (fun t : ℕ => 2 * (1 - ε)^t) Filter.atTop (nhds 0) := by
    have := tendsto_pow_atTop_nhds_zero_of_lt_one (r := 1 - ε) (by linarith) (by linarith)
    simpa using this.const_mul 2
  have : |q z - p z| ≤ 0 := ge_of_tendsto' hlim key
  have := abs_nonneg (q z - p z)
  have : |q z - p z| = 0 := by linarith
  have := abs_eq_zero.mp this
  linarith

theorem exists_stat [Nonempty V] (hK : ∀ x y, 0 ≤ K x y) (hr : ∀ x, ∑ y, K x y = 1) :
    ∃ p, stationary K p := by
  classical
  let A : Matrix V V ℝ := Matrix.of K
  have hdet : (A.transpose - 1).det = 0 := by
    have h1 : (A.transpose - 1).det = (A - 1).det := by
      rw [← Matrix.det_transpose]
      simp [Matrix.transpose_sub]
    rw [h1, ← Matrix.exists_mulVec_eq_zero_iff]
    refine ⟨fun _ => 1, ?_, ?_⟩
    · intro h
      obtain ⟨x⟩ := ‹Nonempty V›
      have := congrFun h x
      simp at this
    · rw [Matrix.sub_mulVec, Matrix.one_mulVec]
      funext x
      simp [Matrix.mulVec, dotProduct, A, hr x]
  obtain ⟨v, hv0, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  have hv' : ∀ y, ∑ x, v x * K x y = v y := by
    intro y
    rw [Matrix.sub_mulVec, Matrix.one_mulVec] at hv
    have := congrFun hv y
    simp only [Matrix.mulVec, dotProduct, A, Matrix.transpose_apply, Matrix.of_apply,
      Pi.sub_apply, Pi.zero_apply] at this
    have e : ∑ x, v x * K x y = ∑ i, K i y * v i :=
      Finset.sum_congr rfl fun i _ => mul_comm _ _
    linarith
  set w : V → ℝ := fun y => |v y| with hw
  have h1 : ∀ y, w y ≤ ∑ x, w x * K x y := by
    intro y
    calc w y = |∑ x, v x * K x y| := by rw [hv' y]
      _ ≤ ∑ x, |v x * K x y| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ x, w x * K x y := by
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [abs_mul, abs_of_nonneg (hK x y)]
  have h2 : ∑ y, ∑ x, w x * K x y = ∑ y, w y := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← Finset.mul_sum, hr x, mul_one]
  have h3 : ∀ y, ∑ x, w x * K x y = w y := by
    have hz : ∑ y, (∑ x, w x * K x y - w y) = 0 := by
      rw [Finset.sum_sub_distrib, h2]; ring
    have := (Finset.sum_eq_zero_iff_of_nonneg (fun y _ => sub_nonneg.mpr (h1 y))).mp hz
    intro y
    have := this y (Finset.mem_univ y)
    linarith
  obtain ⟨y0, hy0⟩ : ∃ y, v y ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact hv0 (funext hcon)
  have hS : 0 < ∑ y, w y := by
    have hpos : 0 < w y0 := abs_pos.mpr hy0
    calc 0 < w y0 := hpos
      _ ≤ ∑ y, w y := Finset.single_le_sum (f := w) (fun y _ => abs_nonneg _) (Finset.mem_univ y0)
  refine ⟨fun y => w y / ∑ y, w y, ⟨fun y => div_nonneg (abs_nonneg _) hS.le, ?_⟩, ?_⟩
  · rw [← Finset.sum_div]; exact div_self hS.ne'
  · intro y
    simp only [div_mul_eq_mul_div]
    rw [← Finset.sum_div, h3 y]

end Generic

end OMA.S_mo_178694.UrnMix

namespace OMA.S_mo_178694

open Multiset
open scoped BigOperators

theorem mem_configurations (n C : ℕ) (s : Multiset ℕ) :
    s ∈ configurations n C ↔ card s = n ∧ ∀ x ∈ s, x ≤ C := by
  induction n generalizing s with
  | zero =>
    simp only [configurations, Finset.mem_singleton]
    constructor
    · rintro rfl; simp
    · rintro ⟨h, -⟩; exact card_eq_zero.mp h
  | succ n ih =>
    simp only [configurations, Finset.mem_biUnion, Finset.mem_range, Finset.mem_image, ih]
    constructor
    · rintro ⟨a, ha, s', ⟨h1, h2⟩, rfl⟩
      refine ⟨by simp [h1], ?_⟩
      intro x hx
      rcases mem_cons.mp hx with rfl | hx
      · omega
      · exact h2 x hx
    · rintro ⟨h1, h2⟩
      have hne : s ≠ 0 := by
        intro h; rw [h] at h1; simp at h1
      obtain ⟨a, ha⟩ := exists_mem_of_ne_zero hne
      refine ⟨a, Nat.lt_succ_of_le (h2 a ha), s.erase a, ⟨?_, ?_⟩, cons_erase ha⟩
      · rw [card_erase_of_mem ha, h1]; rfl
      · intro x hx; exact h2 x (mem_of_mem_erase hx)

theorem mem_states (N C B : ℕ) (s : Multiset ℕ) :
    s ∈ states N C B ↔ card s = N + 1 ∧ (∀ x ∈ s, x ≤ C) ∧ s.sum = B := by
  unfold states
  rw [Finset.mem_filter, mem_configurations]
  tauto

theorem le_sum_of_mem' {a : ℕ} {s : Multiset ℕ} (h : a ∈ s) : a ≤ s.sum := by
  rw [← cons_erase h, sum_cons]
  omega

/-! ### `ways` -/

theorem ways_swap (a b : ℕ) (l : List ℕ) :
    ways (a :: b :: l) = ways (b :: a :: l) := by
  funext k
  have key : ∀ (a b : ℕ) (l : List ℕ) (k : Multiset ℕ), ways (a :: b :: l) k =
      ∑ j ∈ Finset.range (a+1), ∑ i ∈ Finset.range (b+1),
        if (j ∈ k ∧ i ∈ k.erase j) then
          a.choose j * (b.choose i * ways l ((k.erase j).erase i)) else 0 := by
    intro a b l k
    simp only [ways]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hj : j ∈ k
    · simp only [hj, if_true, true_and, Finset.mul_sum, mul_ite, mul_zero]
    · simp [hj]
  rw [key, key, Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  have hiff : (i ∈ k ∧ j ∈ k.erase i) ↔ (j ∈ k ∧ i ∈ k.erase j) := by
    have e : ∀ i j : ℕ, (i ∈ k ∧ j ∈ k.erase i) ↔ ∃ k'', k = i ::ₘ j ::ₘ k'' := by
      intro i j
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨(k.erase i).erase j, by rw [cons_erase h2, cons_erase h1]⟩
      · rintro ⟨k'', rfl⟩
        simp
    rw [e, e]
    constructor
    · rintro ⟨k'', rfl⟩; exact ⟨k'', cons_swap _ _ _⟩
    · rintro ⟨k'', rfl⟩; exact ⟨k'', cons_swap _ _ _⟩
  by_cases h : i ∈ k ∧ j ∈ k.erase i
  · have h' := hiff.mp h
    rw [if_pos h, if_pos h', erase_comm k j i]
    ring
  · have h' : ¬ (j ∈ k ∧ i ∈ k.erase j) := fun h2 => h (hiff.mpr h2)
    rw [if_neg h, if_neg h']

theorem ways_perm {l₁ l₂ : List ℕ} (h : l₁.Perm l₂) : ways l₁ = ways l₂ := by
  induction h with
  | nil => rfl
  | cons a h ih => funext k; simp only [ways, ih]
  | swap a b l => exact ways_swap b a l
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

theorem ways_pos {js l : List ℕ} (h : List.Forall₂ (· ≤ ·) js l) : 0 < ways l (js : Multiset ℕ) := by
  induction h with
  | nil => simp [ways]
  | @cons j a js' l' hja _ ih =>
    simp only [ways]
    have hj : j ∈ Finset.range (a+1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hja)
    refine lt_of_lt_of_le ?_ (Finset.single_le_sum (f := fun j' => if j' ∈ ((j :: js' : List ℕ) : Multiset ℕ)
        then a.choose j' * ways l' (((j :: js' : List ℕ) : Multiset ℕ).erase j') else 0)
        (fun _ _ => Nat.zero_le _) hj)
    have : ((j :: js' : List ℕ) : Multiset ℕ) = j ::ₘ (js' : Multiset ℕ) := rfl
    simp only [this, mem_cons, true_or, if_true, erase_cons_head]
    exact Nat.mul_pos (Nat.choose_pos hja) ih

theorem ways_cons_pos {a j : ℕ} {as_ : List ℕ} {k : Multiset ℕ} (hj : j ≤ a)
    (h : ways as_ k ≠ 0) : ways (a :: as_) (j ::ₘ k) ≠ 0 := by
  simp only [ways]
  have hjm : j ∈ Finset.range (a+1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hj)
  refine Nat.pos_iff_ne_zero.mp (lt_of_lt_of_le ?_ (Finset.single_le_sum
    (f := fun j' => if j' ∈ (j ::ₘ k) then a.choose j' * ways as_ ((j ::ₘ k).erase j') else 0)
    (fun _ _ => Nat.zero_le _) hjm))
  simp only [mem_cons, true_or, if_true, erase_cons_head]
  exact Nat.mul_pos (Nat.choose_pos hj) (Nat.pos_iff_ne_zero.mpr h)

theorem ways_ne_zero_aux : ∀ (l : List ℕ) (k : Multiset ℕ), ways l k ≠ 0 →
    card k = l.length ∧ ∀ C, (∀ a ∈ l, a ≤ C) → ∀ x ∈ k, x ≤ C := by
  intro l
  induction l with
  | nil =>
    intro k hk
    simp only [ways] at hk
    by_cases h : k = 0
    · subst h; simp
    · simp [h] at hk
  | cons a as ih =>
    intro k hk
    simp only [ways] at hk
    obtain ⟨j, hj, hne⟩ : ∃ j ∈ Finset.range (a+1),
        (if j ∈ k then a.choose j * ways as (k.erase j) else 0) ≠ 0 := by
      by_contra hcon
      push Not at hcon
      exact hk (Finset.sum_eq_zero hcon)
    have hjk : j ∈ k := by
      by_contra h; simp [h] at hne
    rw [if_pos hjk] at hne
    have h2 : ways as (k.erase j) ≠ 0 := fun h => hne (by rw [h]; simp)
    obtain ⟨h3, h4⟩ := ih _ h2
    refine ⟨?_, ?_⟩
    · rw [← cons_erase hjk]; simp [h3]
    · intro C hC x hx
      rw [← cons_erase hjk, mem_cons] at hx
      rcases hx with rfl | hx
      · have := Finset.mem_range.mp hj
        have := hC a (by simp)
        omega
      · exact h4 C (fun b hb => hC b (by simp [hb])) x hx

theorem ways_sum : ∀ (l : List ℕ) (n : ℕ) (S : Finset (Multiset ℕ)),
    (∀ k, ways l k ≠ 0 → k.sum = n → k ∈ S) →
    ∑ k ∈ S.filter (fun k => k.sum = n), ways l k = l.sum.choose n := by
  intro l
  induction l with
  | nil =>
    intro n S hS
    simp only [ways, List.sum_nil]
    by_cases hn : n = 0
    · subst hn
      have h0 : (0 : Multiset ℕ) ∈ S.filter (fun k => k.sum = 0) := by
        rw [Finset.mem_filter]; exact ⟨hS 0 (by simp [ways]) (by simp), by simp⟩
      rw [Finset.sum_eq_single_of_mem (0 : Multiset ℕ) h0]
      · simp
      · intro b _ hb; simp [hb]
    · rw [Finset.sum_eq_zero]
      · simp [Nat.choose_eq_zero_of_lt (Nat.pos_of_ne_zero hn)]
      · intro k hk
        rw [Finset.mem_filter] at hk
        have : k ≠ 0 := by rintro rfl; simp at hk; exact hn hk.2.symm
        simp [this]
  | cons a as ih =>
    intro n S hS
    simp only [ways, List.sum_cons]
    rw [Finset.sum_comm]
    have hj : ∀ j ∈ Finset.range (a+1),
        ∑ k ∈ S.filter (fun k => k.sum = n),
          (if j ∈ k then a.choose j * ways as (k.erase j) else 0) =
        if j ≤ n then a.choose j * as.sum.choose (n - j) else 0 := by
      intro j hjr
      have hja : j ≤ a := Nat.lt_succ_iff.mp (Finset.mem_range.mp hjr)
      by_cases hjn : j ≤ n
      · rw [if_pos hjn]
        rw [← Finset.sum_filter]
        set F := (S.filter (fun k => k.sum = n)).filter (fun k => j ∈ k) with hF
        have hinj : Set.InjOn (fun k : Multiset ℕ => k.erase j) (F : Set (Multiset ℕ)) := by
          intro k1 hk1 k2 hk2 he
          simp only [hF, Finset.coe_filter, Finset.mem_filter, Set.mem_setOf_eq] at hk1 hk2
          have := congrArg (fun u => j ::ₘ u) he
          simpa [cons_erase hk1.2, cons_erase hk2.2] using this
        rw [← Finset.mul_sum]
        have himg : ∑ k ∈ F, ways as (k.erase j) = ∑ k' ∈ F.image (fun k => k.erase j), ways as k' :=
          (Finset.sum_image hinj).symm
        rw [himg]
        congr 1
        have hall : F.image (fun k => k.erase j) =
            (F.image (fun k => k.erase j)).filter (fun k' => k'.sum = n - j) := by
          symm
          apply Finset.filter_true_of_mem
          intro k' hk'
          obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hk'
          simp only [hF, Finset.mem_filter] at hk
          have := congrArg Multiset.sum (cons_erase hk.2)
          rw [sum_cons] at this
          omega
        have hih := ih (n - j) (F.image (fun k => k.erase j)) ?_
        · rw [← hall] at hih
          exact hih
        intro k' hk' hsum
        refine Finset.mem_image.mpr ⟨j ::ₘ k', ?_, by simp⟩
        simp only [hF, Finset.mem_filter]
        refine ⟨⟨hS _ (ways_cons_pos hja hk') ?_, ?_⟩, by simp⟩
        · rw [sum_cons]; omega
        · rw [sum_cons]; omega
      · rw [if_neg hjn]
        apply Finset.sum_eq_zero
        intro k hk
        rw [Finset.mem_filter] at hk
        have : j ∉ k := fun hm => hjn (hk.2 ▸ le_sum_of_mem' hm)
        simp [this]
    rw [Finset.sum_congr rfl hj]
    rw [Nat.add_choose_eq, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    have hz : ∀ j, a < j → a.choose j = 0 := fun j hj => Nat.choose_eq_zero_of_lt hj
    calc ∑ j ∈ Finset.range (a+1), (if j ≤ n then a.choose j * as.sum.choose (n - j) else 0)
        = ∑ j ∈ Finset.range (a + n + 1), (if j ≤ n then a.choose j * as.sum.choose (n - j) else 0) := by
          apply Finset.sum_subset
          · intro j; simp only [Finset.mem_range]; omega
          · intro j _ hj'
            simp only [Finset.mem_range, not_lt] at hj'
            have : a < j := by omega
            simp [hz j this]
      _ = ∑ j ∈ Finset.range (n + 1), (if j ≤ n then a.choose j * as.sum.choose (n - j) else 0) := by
          symm
          apply Finset.sum_subset
          · intro j; simp only [Finset.mem_range]; omega
          · intro j _ hj'
            simp only [Finset.mem_range, not_lt] at hj'
            simp only [Finset.mem_range] at *
            have : ¬ j ≤ n := by omega
            simp [this]
      _ = ∑ j ∈ Finset.range (n + 1), a.choose j * as.sum.choose (n - j) := by
          apply Finset.sum_congr rfl
          intro j hj'
          have : j ≤ n := by simp only [Finset.mem_range] at hj'; omega
          simp [this]
      _ = _ := by simp [Nat.succ_eq_add_one]

/-! ### states and kernel -/

theorem min_spec (s : Multiset ℕ) (hs : s ≠ 0) :
    s = minimum s ::ₘ ((donors s : List ℕ) : Multiset ℕ) ∧ ∀ y ∈ donors s, minimum s ≤ y := by
  have hL : (s.sort (· ≤ ·)) ≠ [] := by
    intro h
    have := length_sort (r := (· ≤ ·)) (s := s)
    rw [h] at this
    exact hs (card_eq_zero.mp this.symm)
  obtain ⟨h, l, hl⟩ := List.exists_cons_of_ne_nil hL
  have hp := pairwise_sort (r := (· ≤ ·)) s
  rw [hl, List.pairwise_cons] at hp
  have hmin : minimum s = h := by simp [minimum, hl]
  have hdon : donors s = l := by simp [donors, hl]
  rw [hmin, hdon]
  refine ⟨?_, hp.1⟩
  have := sort_eq (r := (· ≤ ·)) s
  rw [hl] at this
  exact this.symm

theorem donor_spec {N C B : ℕ} {s : Multiset ℕ} (hs : s ∈ states N C B) :
    s = minimum s ::ₘ ((donors s : List ℕ) : Multiset ℕ) ∧ (∀ y ∈ donors s, minimum s ≤ y) ∧
    (donors s).length = N ∧ (∀ a ∈ donors s, a ≤ C) ∧ minimum s ≤ C ∧
    minimum s + (donors s).sum = B := by
  obtain ⟨h1, h2, h3⟩ := (mem_states N C B s).mp hs
  have hne : s ≠ 0 := by
    intro h; rw [h] at h1; simp at h1
  obtain ⟨hd, hm⟩ := min_spec s hne
  refine ⟨hd, hm, ?_, ?_, ?_, ?_⟩
  · have := congrArg card hd
    rw [h1, card_cons, Multiset.coe_card] at this
    omega
  · intro a ha
    exact h2 a (by rw [hd]; exact mem_cons_of_mem (by simpa using ha))
  · have hm' : minimum s ∈ minimum s ::ₘ ((donors s : List ℕ) : Multiset ℕ) := mem_cons_self _ _
    rw [← hd] at hm'
    exact h2 _ hm'
  · have := congrArg Multiset.sum hd
    rw [sum_cons, Multiset.sum_coe] at this
    omega

theorem min_lt {N C B : ℕ} (hC : 0 < C) (hB : B ≤ N * C) {s : Multiset ℕ} (hs : s ∈ states N C B) :
    minimum s < C := by
  obtain ⟨hd, hm, hlen, hle, hminC, hsum⟩ := donor_spec hs
  by_contra hcon
  push Not at hcon
  have hall : ∀ x ∈ s, C ≤ x := by
    intro x hx
    rw [hd] at hx
    rcases mem_cons.mp hx with rfl | hx
    · exact hcon
    · exact le_trans hcon (hm x (by simpa using hx))
  have h1 := card_nsmul_le_sum hall
  obtain ⟨h2, -, h3⟩ := (mem_states N C B s).mp hs
  rw [h2, h3, smul_eq_mul] at h1
  nlinarith

theorem total_eq {N C B : ℕ} (hCB : C ≤ B) (s : State N C B) :
    total s = (B - minimum s.val).choose (B - C) := by
  obtain ⟨hdec, hmin, hlen, hle, hminC, hsum⟩ := donor_spec s.2
  set l := donors s.val with hl
  unfold total
  have h1 : ∑ t : State N C B, weight s t =
      ∑ u ∈ (states N C B).filter (fun u => C ∈ u), ways l (u.erase C) := by
    rw [Finset.sum_filter]
    exact Finset.sum_coe_sort (states N C B) (fun u => if C ∈ u then ways l (u.erase C) else 0)
  set S := ((states N C B).filter (fun u => C ∈ u)).image (fun u => u.erase C) with hSdef
  have hinj : Set.InjOn (fun u : Multiset ℕ => u.erase C)
      (((states N C B).filter (fun u => C ∈ u) : Finset (Multiset ℕ)) : Set (Multiset ℕ)) := by
    intro u1 hu1 u2 hu2 he
    simp only [Finset.coe_filter, Finset.mem_filter, Set.mem_setOf_eq] at hu1 hu2
    have := congrArg (fun v => C ::ₘ v) he
    simpa [cons_erase hu1.2, cons_erase hu2.2] using this
  have h2 : ∑ u ∈ (states N C B).filter (fun u => C ∈ u), ways l (u.erase C) =
      ∑ k ∈ S, ways l k := (Finset.sum_image hinj).symm
  have hsumS : ∀ k ∈ S, k.sum = B - C := by
    intro k hk
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hk
    rw [Finset.mem_filter, mem_states] at hu
    have := congrArg Multiset.sum (cons_erase hu.2)
    rw [sum_cons] at this
    omega
  have h3 : S.filter (fun k => k.sum = B - C) = S :=
    Finset.filter_true_of_mem hsumS
  have hS : ∀ k, ways l k ≠ 0 → k.sum = B - C → k ∈ S := by
    intro k hk hksum
    obtain ⟨hc, hb⟩ := ways_ne_zero_aux l k hk
    have hb' := hb C hle
    refine Finset.mem_image.mpr ⟨C ::ₘ k, ?_, by simp⟩
    rw [Finset.mem_filter, mem_states]
    refine ⟨⟨?_, ?_, ?_⟩, mem_cons_self _ _⟩
    · rw [card_cons, hc, hlen]
    · intro x hx
      rcases mem_cons.mp hx with rfl | hx
      · exact le_rfl
      · exact hb' x hx
    · rw [sum_cons, hksum]; omega
  have h4 := ways_sum l (B - C) S hS
  rw [h3] at h4
  rw [h1, h2, h4]
  congr 1
  omega

theorem weight_eq_zero_of_not_mem {N C B : ℕ} (s t : State N C B) (h : C ∉ t.val) :
    weight s t = 0 := by
  simp [weight, h]

theorem kernel_eq_zero_of_not_mem {N C B : ℕ} (s t : State N C B) (h : C ∉ t.val) :
    kernel s t = 0 := by
  simp [kernel, weight_eq_zero_of_not_mem s t h]

theorem kernel_small {N C B : ℕ} (hBC : B < C) (s t : State N C B) : kernel s t = 0 := by
  apply kernel_eq_zero_of_not_mem
  intro h
  have := le_sum_of_mem' h
  have h2 := ((mem_states N C B t.val).mp t.2).2.2
  omega

theorem total_pos {N C B : ℕ} (hCB : C ≤ B) (s : State N C B) : 0 < total s := by
  rw [total_eq hCB]
  obtain ⟨-, -, -, -, hminC, -⟩ := donor_spec s.2
  exact Nat.choose_pos (by omega)

theorem kernel_prob {N C B : ℕ} (hCB : C ≤ B) (s : State N C B) : UrnMix.prob (kernel s) := by
  refine ⟨fun t => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _), ?_⟩
  unfold kernel
  rw [← Finset.sum_div]
  have : (∑ t : State N C B, (weight s t : ℝ)) = (total s : ℝ) := by
    unfold total; push_cast; rfl
  rw [this]
  exact div_self (Nat.cast_ne_zero.mpr (total_pos hCB s).ne')

theorem kernel_ge {N C B : ℕ} (hCB : C ≤ B) (s t : State N C B) (h : 0 < weight s t) :
    (1:ℝ) / 2^B ≤ kernel s t := by
  have hp := total_pos hCB s
  have hle : total s ≤ 2^B := by
    rw [total_eq hCB]
    exact le_trans (Nat.choose_le_two_pow _ _) (Nat.pow_le_pow_right (by norm_num) (Nat.sub_le _ _))
  unfold kernel
  have h1 : (1:ℝ) ≤ weight s t := by exact_mod_cast h
  have h2 : (total s : ℝ) ≤ 2^B := by exact_mod_cast hle
  have h3 : (0:ℝ) < total s := by exact_mod_cast hp
  rw [div_le_div_iff₀ (by positivity) h3]
  nlinarith

/-! ### reaching the packed state -/

theorem exists_alloc : ∀ (M : List ℕ) (m : ℕ), m ≤ M.sum →
    ∃ js : List ℕ, List.Forall₂ (· ≤ ·) js M ∧ js.sum = m := by
  intro M
  induction M with
  | nil =>
    intro m hm
    simp at hm
    exact ⟨[], List.Forall₂.nil, by simp [hm]⟩
  | cons a M ih =>
    intro m hm
    simp only [List.sum_cons] at hm
    obtain ⟨js, h1, h2⟩ := ih (m - min a m) (by omega)
    exact ⟨min a m :: js, List.Forall₂.cons (min_le_left _ _) h1, by simp only [List.sum_cons, h2]; omega⟩

theorem forall₂_le_bound {js M : List ℕ} {C : ℕ} (h : List.Forall₂ (· ≤ ·) js M)
    (hM : ∀ y ∈ M, y ≤ C) : ∀ x ∈ js, x ≤ C := by
  induction h with
  | nil => simp
  | cons hab _ ih =>
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact le_trans hab (hM _ (by simp))
    · exact ih (fun y hy => hM y (by simp [hy])) x hx

theorem forall₂_zero_le : ∀ M : List ℕ, List.Forall₂ (· ≤ ·) (List.replicate M.length 0) M := by
  intro M
  induction M with
  | nil => exact List.Forall₂.nil
  | cons a M ih => exact List.Forall₂.cons (Nat.zero_le _) ih

theorem forall₂_refl_le (l : List ℕ) : List.Forall₂ (· ≤ ·) l l := by
  induction l with
  | nil => exact List.Forall₂.nil
  | cons a l ih => exact List.Forall₂.cons le_rfl ih

theorem count_donors {N C B : ℕ} (hC : 0 < C) (hB : B ≤ N * C) {s : Multiset ℕ}
    (hs : s ∈ states N C B) :
    count C ((donors s : List ℕ) : Multiset ℕ) = count C s := by
  obtain ⟨hd, -⟩ := donor_spec hs
  have hlt := min_lt hC hB hs
  conv_rhs => rw [hd]
  rw [count_cons_of_ne (by omega)]

theorem donor_split {N C B : ℕ} (hC : 0 < C) (hB : B ≤ N * C) {s : Multiset ℕ}
    (hs : s ∈ states N C B) (j : ℕ) (hj : j ≤ count C s) :
    ∃ M : List ℕ, (donors s).Perm (List.replicate j C ++ M) ∧ (∀ x ∈ M, x ≤ C) ∧
      M.length + j = N ∧ M.sum + j * C + minimum s = B := by
  obtain ⟨hd, hm, hlen, hle, hminC, hsum⟩ := donor_spec hs
  have hcnt := count_donors hC hB hs
  have hle' : replicate j C ≤ ((donors s : List ℕ) : Multiset ℕ) := by
    rw [← le_count_iff_replicate_le, hcnt]; exact hj
  obtain ⟨M, hM⟩ := Multiset.le_iff_exists_add.mp hle'
  obtain ⟨M₀, rfl⟩ := Quotient.exists_rep M
  have hM' : ((donors s : List ℕ) : Multiset ℕ) = ((List.replicate j C ++ M₀ : List ℕ) : Multiset ℕ) := by
    rw [hM, ← Multiset.coe_replicate, ← Multiset.coe_add]; rfl
  have hperm := Multiset.coe_eq_coe.mp hM'
  refine ⟨M₀, hperm, ?_, ?_, ?_⟩
  · intro x hx
    apply hle
    exact hperm.symm.subset (List.mem_append_right _ hx)
  · have := hperm.length_eq
    simp at this
    omega
  · have := hperm.sum_eq
    simp at this
    omega

theorem packed_mem {N C B : ℕ} (hC : 0 < C) (hB : B ≤ N * C) : packed N C B ∈ states N C B := by
  have hq : B / C ≤ N := by
    have := Nat.div_mul_le_self B C
    exact Nat.le_of_mul_le_mul_right (le_trans this hB) hC
  rw [mem_states]
  refine ⟨?_, ?_, ?_⟩
  · simp [packed]; omega
  · intro x hx
    simp only [packed, mem_add, mem_replicate, mem_cons] at hx
    rcases hx with ⟨-, rfl⟩ | rfl | ⟨-, rfl⟩
    · exact le_rfl
    · exact (Nat.mod_lt _ hC).le
    · exact Nat.zero_le _
  · simp [packed]
    have := Nat.div_add_mod B C
    nlinarith

theorem step_up {N C B : ℕ} (hC : 0 < C) (hCB : C ≤ B) (hB : B ≤ N * C) (s : State N C B)
    (hφ : count C s.val < B / C) :
    ∃ t : State N C B, 0 < weight s t ∧ count C s.val + 1 ≤ count C t.val := by
  obtain ⟨M, hperm, hMC, hMlen, hMsum⟩ := donor_split hC hB s.2 (count C s.val) le_rfl
  obtain ⟨hd, hm, hlen, hle, hminC, hsum⟩ := donor_spec s.2
  set f := count C s.val with hf
  have hfq : (f + 1) * C ≤ B := by
    have := Nat.div_mul_le_self B C
    calc (f+1) * C ≤ (B / C) * C := Nat.mul_le_mul_right _ hφ
      _ ≤ B := this
  have hbud : B - C - f * C ≤ M.sum := by
    have : (f+1) * C = f * C + C := by ring
    omega
  obtain ⟨js, hjs1, hjs2⟩ := exists_alloc M _ hbud
  have hjsC := forall₂_le_bound hjs1 hMC
  have hjslen := hjs1.length_eq
  have hmem : C ::ₘ ((List.replicate f C ++ js : List ℕ) : Multiset ℕ) ∈ states N C B := by
    rw [mem_states]
    refine ⟨?_, ?_, ?_⟩
    · simp; omega
    · intro x hx
      simp only [mem_cons, mem_coe, List.mem_append, List.mem_replicate] at hx
      rcases hx with rfl | ⟨-, rfl⟩ | hx
      · exact le_rfl
      · exact le_rfl
      · exact hjsC x hx
    · simp
      have : (f+1) * C = f * C + C := by ring
      omega
  refine ⟨⟨_, hmem⟩, ?_, ?_⟩
  · simp only [weight, mem_cons_self, if_true, erase_cons_head]
    rw [ways_perm hperm]
    exact ways_pos (List.rel_append (forall₂_refl_le _) hjs1)
  · show f + 1 ≤ count C (C ::ₘ ((List.replicate f C ++ js : List ℕ) : Multiset ℕ))
    rw [count_cons_self]
    have : f ≤ count C ((List.replicate f C ++ js : List ℕ) : Multiset ℕ) := by
      rw [le_count_iff_replicate_le, ← Multiset.coe_replicate]
      exact Multiset.coe_le.mpr (List.sublist_append_left _ _).subperm
    omega

theorem step_full {N C B : ℕ} (hC : 0 < C) (hCB : C ≤ B) (hB : B ≤ N * C) (s : State N C B)
    (hφ : B / C ≤ count C s.val) :
    0 < weight s ⟨packed N C B, packed_mem hC hB⟩ := by
  have hqpos : 0 < B / C := Nat.div_pos hCB hC
  obtain ⟨M, hperm, hMC, hMlen, hMsum⟩ := donor_split hC hB s.2 (B / C) hφ
  obtain ⟨q', hq'⟩ : ∃ q', B / C = q' + 1 := ⟨B / C - 1, by omega⟩
  have hperm' : (donors s.val).Perm (List.replicate q' C ++ C :: M) := by
    refine hperm.trans ?_
    rw [hq', List.replicate_succ', List.append_assoc]
    exact List.Perm.refl _
  set js : List ℕ := List.replicate q' C ++ (B % C :: List.replicate M.length 0) with hjs
  have hjs2 : List.Forall₂ (· ≤ ·) js (List.replicate q' C ++ C :: M) :=
    List.rel_append (forall₂_refl_le _) (List.Forall₂.cons (Nat.mod_lt _ hC).le (forall₂_zero_le M))
  have hpk : packed N C B = C ::ₘ ((js : List ℕ) : Multiset ℕ) := by
    have hN : N - (q' + 1) = M.length := by omega
    unfold packed
    rw [hq', replicate_succ, hjs, hN]
    simp [cons_add, ← Multiset.coe_replicate]
  show 0 < (if C ∈ packed N C B then ways (donors s.val) ((packed N C B).erase C) else 0)
  rw [hpk, if_pos (mem_cons_self _ _), erase_cons_head, ways_perm hperm']
  exact ways_pos hjs2

theorem power_succ' {V : Type*} [Fintype V] [DecidableEq V] (K : V → V → ℝ) (n : ℕ) (x y : V) :
    UrnMix.power K (n+1) x y = ∑ t, K x t * UrnMix.power K n t y := by
  unfold UrnMix.power
  rw [Function.iterate_succ_apply']
  rfl

theorem packed_reach {N C B : ℕ} (hC : 0 < C) (hCB : C ≤ B) (hB : B ≤ N * C) :
    ∃ a : State N C B, a.val = packed N C B ∧
      ∀ s, blockMass C B ≤ UrnMix.power kernel (B / C + 1) s a := by
  let a : State N C B := ⟨packed N C B, packed_mem hC hB⟩
  have hK : ∀ s t : State N C B, 0 ≤ kernel s t := fun s t => (kernel_prob hCB s).1 t
  have hr : ∀ s : State N C B, ∑ t, kernel s t = 1 := fun s => (kernel_prob hCB s).2
  have hcnta : B / C ≤ count C a.val := by
    show B / C ≤ count C (packed N C B)
    rw [le_count_iff_replicate_le]
    unfold packed
    exact Multiset.le_add_right _ _
  have step_ge : ∀ (s t : State N C B) (n : ℕ) (c : ℝ), 0 < weight s t → 0 ≤ c →
      c ≤ UrnMix.power kernel n t a → (1:ℝ) / 2^B * c ≤ UrnMix.power kernel (n+1) s a := by
    intro s t n c hw hc hle
    rw [power_succ']
    calc (1:ℝ) / 2^B * c ≤ kernel s t * UrnMix.power kernel n t a :=
          mul_le_mul (kernel_ge hCB s t hw) hle hc (hK s t)
      _ ≤ ∑ t', kernel s t' * UrnMix.power kernel n t' a :=
          Finset.single_le_sum (f := fun t' => kernel s t' * UrnMix.power kernel n t' a)
            (fun t' _ => mul_nonneg (hK s t') (UrnMix.power_nonneg hK hr n t' a)) (Finset.mem_univ t)
  have key : ∀ k : ℕ, ∀ s : State N C B, B / C ≤ count C s.val + k →
      ((1:ℝ) / 2^B)^(k+1) ≤ UrnMix.power kernel (k+1) s a := by
    intro k
    induction k with
    | zero =>
      intro s hs
      have hw := step_full hC hCB hB s (by omega)
      have := step_ge s a 0 1 hw zero_le_one (by simp [UrnMix.power])
      simpa using this
    | succ k ih =>
      intro s hs
      obtain ⟨t, hw, ht⟩ : ∃ t : State N C B, 0 < weight s t ∧ B / C ≤ count C t.val + k := by
        by_cases h : B / C ≤ count C s.val
        · exact ⟨a, step_full hC hCB hB s h, by omega⟩
        · obtain ⟨t, h1, h2⟩ := step_up hC hCB hB s (by omega)
          exact ⟨t, h1, by omega⟩
      have := step_ge s t (k+1) _ hw (by positivity) (ih t ht)
      rw [pow_succ' _ (k+1)]
      exact this
  refine ⟨a, rfl, fun s => ?_⟩
  have := key (B / C) s (by omega)
  unfold blockMass
  exact this


theorem main_aux : type_of% @main := by
  refine ⟨fun N C B hBC s t => kernel_small hBC s t, ?_⟩
  intro N C B hC hCB hB
  have hP := fun s : State N C B => kernel_prob hCB s
  have hK : ∀ s t : State N C B, 0 ≤ kernel s t := fun s t => (hP s).1 t
  have hr : ∀ s : State N C B, ∑ t, kernel s t = 1 := fun s => (hP s).2
  obtain ⟨a, ha, hpow⟩ := packed_reach hC hCB hB
  have hε0 : 0 < blockMass C B := by unfold blockMass; positivity
  have hε1 : blockMass C B ≤ 1 := by
    unfold blockMass
    apply pow_le_one₀ (by positivity)
    rw [div_le_one (by positivity)]
    exact one_le_pow₀ (by norm_num)
  haveI : Nonempty (State N C B) := ⟨a⟩
  obtain ⟨p, hp⟩ := UrnMix.exists_stat hK hr
  have hf0 : ∀ z : State N C B, (0:ℝ) ≤ (minimum z.val : ℝ) := fun z => Nat.cast_nonneg _
  have hfC : ∀ z : State N C B, (minimum z.val : ℝ) ≤ C := by
    intro z
    have := (donor_spec z.2).2.2.2.2.1
    exact_mod_cast this
  have hbound : ∀ (s : State N C B) (t r : ℕ),
      |(UrnMix.step kernel)^[(B/C+1)*t+r] (fun z : State N C B => (minimum z.val : ℝ)) s -
        ∑ z, p z * minimum z.val| ≤ (1 - blockMass C B)^t * C := by
    intro s t r
    have := UrnMix.stat_bound hK hr hε0.le hε1 hpow hp
      (f := fun z : State N C B => (minimum z.val : ℝ)) (lo := 0) (hi := C) hf0 hfC t r s
    simpa only [sub_zero] using this
  refine ⟨fun s => ⟨total_eq hCB s, hP s⟩, ⟨a, ha, hpow⟩, p, hp,
    fun q hq => UrnMix.stat_unique hK hr hε0 hε1 hpow hp hq, hbound, ?_, ?_⟩
  · intro s
    have hm : B / C + 1 ≠ 0 := Nat.succ_ne_zero _
    refine tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero (g := fun j : ℕ => (1 - blockMass C B)^(j / (B / C + 1)) * (C : ℝ)) (fun j => dist_nonneg)
      (fun j => ?_) ?_)
    · rw [Real.dist_eq]
      have := hbound s (j / (B / C + 1)) (j % (B / C + 1))
      rwa [Nat.div_add_mod] at this
    · have h1 := (tendsto_pow_atTop_nhds_zero_of_lt_one (r := 1 - blockMass C B)
        (by linarith) (by linarith)).comp (Nat.tendsto_div_const_atTop hm)
      have h2 := h1.mul_const (C : ℝ)
      rw [zero_mul] at h2
      exact h2
  · intro h L U hLU
    have hs := UrnMix.iter_stat hp h (fun z : State N C B => (minimum z.val : ℝ))
    have hsupp : ∀ z : State N C B, C ∉ z.val → p z = 0 := by
      intro z hz
      rw [← hp.2 z]
      exact Finset.sum_eq_zero (fun x _ => by rw [kernel_eq_zero_of_not_mem x z hz, mul_zero])
    constructor
    · calc L = ∑ z, p z * L := by rw [← Finset.sum_mul, hp.1.2, one_mul]
        _ ≤ ∑ z, p z * (UrnMix.step kernel)^[h] (fun z : State N C B => (minimum z.val : ℝ)) z := by
          refine Finset.sum_le_sum fun z _ => ?_
          by_cases hz : C ∈ z.val
          · exact mul_le_mul_of_nonneg_left (hLU z hz).1 (hp.1.1 z)
          · rw [hsupp z hz]; simp
        _ = ∑ z, p z * (minimum z.val : ℝ) := hs
    · calc ∑ z, p z * (minimum z.val : ℝ)
          = ∑ z, p z * (UrnMix.step kernel)^[h] (fun z : State N C B => (minimum z.val : ℝ)) z := hs.symm
        _ ≤ ∑ z, p z * U := by
          refine Finset.sum_le_sum fun z _ => ?_
          by_cases hz : C ∈ z.val
          · exact mul_le_mul_of_nonneg_left (hLU z hz).2 (hp.1.1 z)
          · rw [hsupp z hz]; simp
        _ = U := by rw [← Finset.sum_mul, hp.1.2, one_mul]


end OMA.S_mo_178694

theorem OMA.solution : type_of% @OMA.S_mo_178694.main := by
  exact OMA.S_mo_178694.main_aux
