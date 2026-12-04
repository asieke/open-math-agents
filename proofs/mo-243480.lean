import OMAStatements.S_mo_243480

namespace OMA.Mo243480Proof

open OMA.S_mo_243480

theorem modulus_nondecreasing {η : ℝ} (hη : 0 < η) (b : Bool) (bs : List Bool)
    (hx : 1 ≤ |endpt η bs|) : |endpt η bs| ≤ |endpt η (b :: bs)| := by
  let s : ℝ := if b then η else -η
  have hs : |s| = η := by
    cases b <;> simp [s, abs_of_pos hη]
  have hbound : (1 + η) * |endpt η bs| ≤ |endpt η (b :: bs)| + η := by
    calc
      (1 + η) * |endpt η bs| = |(1 + η) * endpt η bs| := by
        rw [abs_mul, abs_of_pos (by linarith : 0 < 1 + η)]
      _ ≤ |(1 + η) * endpt η bs + s| + |-s| := by
        simpa only [add_neg_cancel_right] using
          (abs_add_le ((1 + η) * endpt η bs + s) (-s))
      _ = |endpt η (b :: bs)| + η := by
        rw [abs_neg, hs, endpt]
  have hgain := mul_nonneg hη.le (sub_nonneg.mpr hx)
  nlinarith only [hbound, hgain]

theorem crossing_at_endpoint {η : ℝ} (hη : 0 < η) (bs : List Bool) :
    hasHit (fun x => 1 ≤ |x|) η bs ↔ 1 ≤ |endpt η bs| := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    rw [hasHit, ih]
    exact ⟨fun h => h.elim id (fun hp => hp.trans (modulus_nondecreasing hη b bs hp)),
      Or.inl⟩

theorem hasHit_mono {p q : ℝ → Prop} (h : ∀ x, p x → q x) (η : ℝ) (bs : List Bool) :
    hasHit p η bs → hasHit q η bs := by
  induction bs with
  | nil => exact h 0
  | cons b bs ih =>
    simp only [hasHit]
    exact Or.imp (h _) ih

theorem hasHit_of_endpoint (q : ℝ → Prop) (η : ℝ) (bs : List Bool) :
    q (endpt η bs) → hasHit q η bs := by
  cases bs with
  | nil => exact id
  | cons b bs => exact Or.inl

theorem repeated_boundary_iff {η : ℝ} (hη : 0 < η) (b : Bool) (bs : List Bool) :
    (|endpt η (b :: bs)| = 1 ∧ hasHit (fun x => |x| = 1) η bs) ↔
      (|endpt η (b :: bs)| = 1 ∧ |endpt η bs| = 1) := by
  constructor
  · rintro ⟨hnow, hpast⟩
    have hcross : 1 ≤ |endpt η bs| := (crossing_at_endpoint hη bs).mp
      (hasHit_mono (fun _ hx => le_of_eq hx.symm) η bs hpast)
    exact ⟨hnow, (modulus_nondecreasing hη b bs hcross).trans hnow.le |>.antisymm hcross⟩
  · rintro ⟨hnow, hprev⟩
    exact ⟨hnow, hasHit_of_endpoint (fun x => |x| = 1) η bs hprev⟩

theorem boundary_successors {η : ℝ} (hη : 0 < η) (bs : List Bool)
    (hx : |endpt η bs| = 1) :
    indicator (|endpt η (true :: bs)| = 1) + indicator (|endpt η (false :: bs)| = 1) = 1 := by
  classical
  have hout : |1 + 2 * η| ≠ (1 : ℝ) := by
    rw [abs_of_pos (by linarith : 0 < 1 + 2 * η)]
    exact ne_of_gt (by linarith)
  rcases (abs_eq (by norm_num : 0 ≤ (1 : ℝ))).mp hx with h | h
  · have htrue : endpt η (true :: bs) = 1 + 2 * η := by
      simp [endpt, h]
      ring
    have hfalse : endpt η (false :: bs) = 1 := by
      simp [endpt, h]
    simp [indicator, htrue, hfalse, hout]
  · have htrue : endpt η (true :: bs) = -1 := by
      simp [endpt, h]
    have hfalse : endpt η (false :: bs) = -(1 + 2 * η) := by
      simp [endpt, h]
      ring
    simp only [htrue, hfalse, abs_neg]
    simp [indicator, hout]

theorem repeated_boundary_sum {η : ℝ} (hη : 0 < η) (bs : List Bool) :
    indicator (|endpt η (true :: bs)| = 1 ∧ hasHit (fun x => |x| = 1) η bs) +
      indicator (|endpt η (false :: bs)| = 1 ∧ hasHit (fun x => |x| = 1) η bs) =
      indicator (|endpt η bs| = 1) := by
  classical
  simp only [repeated_boundary_iff hη]
  by_cases hx : |endpt η bs| = 1
  · simpa only [hx, and_true, indicator, if_true] using boundary_successors hη bs hx
  · simp [indicator, hx]

theorem first_indicator (p q : Prop) :
    indicator (p ∧ ¬ q) = indicator p - indicator (p ∧ q) := by
  classical
  by_cases hp : p <;> by_cases hq : q <;> simp [indicator, hp, hq]

theorem avg_subtract (n : ℕ) (F G : List Bool → ℝ) :
    avg n (fun bs => F bs - G bs) = avg n F - avg n G := by
  induction n generalizing F G with
  | zero => rfl
  | succ n ih =>
    simp only [avg]
    rw [← ih]
    congr 1
    funext bs
    ring

theorem avg_halve (n : ℕ) (F : List Bool → ℝ) :
    avg n (fun bs => F bs / 2) = avg n F / 2 := by
  induction n generalizing F with
  | zero => rfl
  | succ n ih =>
    simp only [avg]
    rw [← ih]
    congr 1
    funext bs
    ring

end OMA.Mo243480Proof

open OMA.S_mo_243480 OMA.Mo243480Proof

theorem OMA.solution : type_of% @OMA.S_mo_243480.main := by
  intro η hη n
  constructor
  · let current : List Bool → ℝ := fun bs => indicator (|endpt η bs| = 1)
    let repeated : List Bool → ℝ := fun bs =>
      indicator (|endpt η bs| = 1 ∧ hasHit (fun x => |x| = 1) η bs.tail)
    have hfirst : (fun bs : List Bool =>
        indicator (|endpt η bs| = 1 ∧ ¬ hasHit (fun x => |x| = 1) η bs.tail)) =
        fun bs => current bs - repeated bs :=
      funext fun bs => first_indicator _ _
    rw [hfirst, avg_subtract]
    have hpair : (fun bs => (repeated (true :: bs) + repeated (false :: bs)) / 2) =
        fun bs => current bs / 2 :=
      funext fun bs => congrArg (fun x : ℝ => x / 2) (repeated_boundary_sum hη bs)
    change boundary η (n+1) -
      avg n (fun bs => (repeated (true :: bs) + repeated (false :: bs)) / 2) = _
    rw [hpair, avg_halve]
    rfl
  · congr 1
    funext bs
    rw [crossing_at_endpoint hη bs]
