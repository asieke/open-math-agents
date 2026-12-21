import OMAStatements.S_mo_139346
import Mathlib

namespace OMA.S_mo_139346

section weightring

theorem expWt_mul {r : ℕ} (μ ν : Fin r → ℤ) : expWt μ * expWt ν = expWt (μ + ν) := by
  unfold expWt
  rw [AddMonoidAlgebra.single_mul_single, one_mul]

theorem expWt_zero {r : ℕ} : expWt (0 : Fin r → ℤ) = 1 := rfl

theorem expWt_ne_zero {r : ℕ} (μ : Fin r → ℤ) : expWt μ ≠ 0 := by
  intro h
  have := congrArg (fun f => f.coeff μ) h
  simp [expWt] at this

theorem expWt_inj {r : ℕ} {μ ν : Fin r → ℤ} (h : expWt μ = expWt ν) : μ = ν := by
  by_contra hne
  have := congrArg (fun f => f.coeff μ) h
  simp [expWt, hne] at this

theorem one_sub_expWt_ne {r : ℕ} {μ : Fin r → ℤ} (h : μ ≠ 0) : (1 : WeightRing r) - expWt μ ≠ 0 := by
  intro h0
  have h1 : expWt (0 : Fin r → ℤ) = expWt μ := by
    rw [expWt_zero]; exact sub_eq_zero.mp h0
  exact h (expWt_inj h1).symm

theorem wr_ind {r : ℕ} (P : WeightRing r → Prop) (h0 : P 0)
    (hadd : ∀ f g, P f → P g → P (f + g)) (hneg : ∀ f, P f → P (-f))
    (hexp : ∀ μ, P (expWt μ)) : ∀ f, P f := by
  intro f
  induction f using AddMonoidAlgebra.induction_linear with
  | zero => exact h0
  | add f g hf hg => exact hadd f g hf hg
  | single m n =>
    have key : ∀ k : ℕ, P (AddMonoidAlgebra.single m (k : ℤ)) := by
      intro k
      induction k with
      | zero =>
        have : (AddMonoidAlgebra.single m ((0 : ℕ) : ℤ) : WeightRing r) = 0 := by simp
        rw [this]; exact h0
      | succ k ih =>
        have : (AddMonoidAlgebra.single m ((k + 1 : ℕ) : ℤ) : WeightRing r)
            = AddMonoidAlgebra.single m (k : ℤ) + expWt m := by
          unfold expWt
          rw [← AddMonoidAlgebra.single_add]; push_cast; rfl
        rw [this]; exact hadd _ _ ih (hexp m)
    rcases Int.eq_nat_or_neg n with ⟨k, rfl | rfl⟩
    · exact key k
    · have : (AddMonoidAlgebra.single m (-(k : ℤ)) : WeightRing r)
          = -AddMonoidAlgebra.single m (k : ℤ) := by
        simp
      rw [this]; exact hneg _ (key k)

variable (R : RootPairing) (i : Fin R.r)

theorem pair_neg (u : Fin R.r → ℤ) : R.pair i (-u) = -R.pair i u := by
  have := R.h_pair_smul i (-1) u
  simpa using this

theorem pair_zero : R.pair i 0 = 0 := by
  have := R.h_pair_smul i 0 0
  simpa using this

theorem pair_sub (u v : Fin R.r → ℤ) : R.pair i (u - v) = R.pair i u - R.pair i v := by
  rw [sub_eq_add_neg, R.h_pair_add, pair_neg]; ring

theorem reflWt_reflWt (μ : Fin R.r → ℤ) : reflWt R i (reflWt R i μ) = μ := by
  unfold reflWt
  rw [pair_sub, R.h_pair_smul, R.h_pair_self]
  module

theorem reflOp_expWt (μ : Fin R.r → ℤ) : reflOp R i (expWt μ) = expWt (reflWt R i μ) := by
  unfold reflOp expWt
  simp [reflAddHom]

theorem demazureOp_expWt (μ : Fin R.r → ℤ) : demazureOp R i (expWt μ) = demazureBasis R i μ := by
  unfold demazureOp expWt
  simp

theorem ringHom_ext_expWt {r : ℕ} (φ ψ : WeightRing r →+* WeightRing r)
    (h : ∀ μ, φ (expWt μ) = ψ (expWt μ)) : ∀ f, φ f = ψ f := by
  refine wr_ind _ (by simp) (fun f g hf hg => by simp only [map_add, hf, hg])
    (fun f hf => by simp only [map_neg, hf]) h

theorem reflOp_reflOp (f : WeightRing R.r) : reflOp R i (reflOp R i f) = f := by
  have := ringHom_ext_expWt ((reflOp R i).comp (reflOp R i)) (RingHom.id _) (fun μ => by
    simp only [RingHom.comp_apply, reflOp_expWt, reflWt_reflWt, RingHom.id_apply]) f
  simpa using this

theorem tele1 {r : ℕ} (μ α : Fin r → ℤ) (m : ℕ) :
    ((1 : WeightRing r) - expWt (-α)) * ∑ k ∈ Finset.range m, expWt (μ - (k : ℤ) • α)
      = expWt μ - expWt (μ - (m : ℤ) • α) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, mul_add, ih, sub_mul, one_mul, expWt_mul]
    have : -α + (μ - (m : ℤ) • α) = μ - ((m + 1 : ℕ) : ℤ) • α := by
      push_cast; module
    rw [this]; ring

theorem tele2 {r : ℕ} (μ α : Fin r → ℤ) (m : ℕ) :
    ((1 : WeightRing r) - expWt (-α)) * ∑ k ∈ Finset.range m, expWt (μ + ((k + 1 : ℕ) : ℤ) • α)
      = expWt (μ + (m : ℤ) • α) - expWt μ := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, mul_add, ih, sub_mul, one_mul, expWt_mul]
    have : -α + (μ + ((m + 1 : ℕ) : ℤ) • α) = μ + (m : ℤ) • α := by
      push_cast; module
    rw [this]; ring

theorem key_basis (μ : Fin R.r → ℤ) :
    ((1 : WeightRing R.r) - expWt (-R.α i)) * demazureBasis R i μ =
      expWt μ - expWt (-R.α i) * expWt (reflWt R i μ) := by
  rw [expWt_mul]
  unfold demazureBasis reflWt
  simp only
  by_cases h0 : 0 ≤ R.pair i μ
  · rw [if_pos h0, tele1]
    congr 2
    have : ((R.pair i μ).toNat + 1 : ℕ) = (R.pair i μ + 1 : ℤ) := by
      push_cast; rw [Int.toNat_of_nonneg h0]
    rw [this]; module
  · rw [if_neg h0]
    by_cases h1 : R.pair i μ = -1
    · rw [if_pos h1, h1, mul_zero]
      have : -R.α i + (μ - (-1 : ℤ) • R.α i) = μ := by module
      rw [this, sub_self]
    · rw [if_neg h1, mul_neg, tele2]
      have : (((-R.pair i μ - 1).toNat : ℕ) : ℤ) = -R.pair i μ - 1 := by
        rw [Int.toNat_of_nonneg]; omega
      rw [this]
      have : -R.α i + (μ - R.pair i μ • R.α i) = μ + (-R.pair i μ - 1) • R.α i := by module
      rw [this]; ring

theorem key_id (f : WeightRing R.r) :
    ((1 : WeightRing R.r) - expWt (-R.α i)) * demazureOp R i f =
      f - expWt (-R.α i) * reflOp R i f := by
  revert f
  refine wr_ind _ (by simp) (fun f g hf hg => ?_) (fun f hf => ?_) (fun μ => ?_)
  · rw [map_add, map_add, mul_add, hf, hg]; ring
  · rw [map_neg, map_neg, mul_neg, hf]; ring
  · rw [demazureOp_expWt, reflOp_expWt, key_basis]

theorem neg_alpha_ne : -R.α i ≠ 0 := by
  intro h; exact R.h_α_ne i (neg_eq_zero.mp h)

theorem one_sub_ne : (1 : WeightRing R.r) - expWt (-R.α i) ≠ 0 :=
  one_sub_expWt_ne (neg_alpha_ne R i)

theorem refl_neg_alpha : reflOp R i (expWt (-R.α i)) = expWt (R.α i) := by
  rw [reflOp_expWt]; congr 1
  unfold reflWt; rw [pair_neg, R.h_pair_self]; module

theorem expWt_neg_mul {r : ℕ} (α : Fin r → ℤ) : expWt (-α) * expWt α = 1 := by
  rw [expWt_mul, neg_add_cancel, expWt_zero]

theorem refl_dem (f : WeightRing R.r) : reflOp R i (demazureOp R i f) = demazureOp R i f := by
  have h1 := key_id R i f
  have h2 := congrArg (reflOp R i) h1
  simp only [map_mul, map_sub, map_one, refl_neg_alpha, reflOp_reflOp] at h2
  have haa := expWt_neg_mul (R.α i)
  apply mul_left_cancel₀ (one_sub_ne R i)
  linear_combination (-expWt (-R.α i)) * h2 - h1
    - (reflOp R i (demazureOp R i f) - f) * haa

theorem dem_dem (f : WeightRing R.r) :
    demazureOp R i (demazureOp R i f) = demazureOp R i f := by
  have h1 := key_id R i (demazureOp R i f)
  rw [refl_dem] at h1
  apply mul_left_cancel₀ (one_sub_ne R i)
  linear_combination h1

theorem dem_proj (f g : WeightRing R.r) (hf : reflOp R i f = f) :
    demazureOp R i (f * g) = f * demazureOp R i g := by
  have h1 := key_id R i (f * g)
  have h2 := key_id R i g
  rw [map_mul (reflOp R i), hf] at h1
  apply mul_left_cancel₀ (one_sub_ne R i)
  linear_combination h1 - f * h2

theorem refl_comm_wt (j : Fin R.r) (h1 : R.pair j (R.α i) = 0) (h2 : R.pair i (R.α j) = 0)
    (μ : Fin R.r → ℤ) : reflWt R i (reflWt R j μ) = reflWt R j (reflWt R i μ) := by
  unfold reflWt
  rw [pair_sub, pair_sub, R.h_pair_smul, R.h_pair_smul, h1, h2]
  module

theorem refl_comm (j : Fin R.r) (h1 : R.pair j (R.α i) = 0) (h2 : R.pair i (R.α j) = 0)
    (f : WeightRing R.r) : reflOp R i (reflOp R j f) = reflOp R j (reflOp R i f) := by
  have := ringHom_ext_expWt ((reflOp R i).comp (reflOp R j)) ((reflOp R j).comp (reflOp R i))
    (fun μ => by
      simp only [RingHom.comp_apply, reflOp_expWt, refl_comm_wt R i j h1 h2]) f
  simpa using this

theorem dem_comm_aux (j : Fin R.r) (h2 : R.pair i (R.α j) = 0) (f : WeightRing R.r) :
    ((1 : WeightRing R.r) - expWt (-R.α i)) * (1 - expWt (-R.α j)) *
      demazureOp R i (demazureOp R j f) =
    f - expWt (-R.α j) * reflOp R j f - expWt (-R.α i) * reflOp R i f
      + expWt (-R.α i) * expWt (-R.α j) * reflOp R i (reflOp R j f) := by
  have E1 := key_id R i (demazureOp R j f)
  have E2 := key_id R j f
  have E3 := congrArg (reflOp R i) E2
  have hb : reflOp R i (expWt (-R.α j)) = expWt (-R.α j) := by
    rw [reflOp_expWt]; congr 1
    unfold reflWt; rw [pair_neg, h2]; module
  simp only [map_mul, map_sub, map_one, hb] at E3
  linear_combination (1 - expWt (-R.α j)) * E1 + E2 - expWt (-R.α i) * E3

theorem dem_comm (j : Fin R.r) (h1 : R.pair j (R.α i) = 0) (h2 : R.pair i (R.α j) = 0)
    (f : WeightRing R.r) :
    demazureOp R i (demazureOp R j f) = demazureOp R j (demazureOp R i f) := by
  have A := dem_comm_aux R i j h2 f
  have B := dem_comm_aux R j i h1 f
  have hc := refl_comm R i j h1 h2 f
  apply mul_left_cancel₀ (mul_ne_zero (one_sub_ne R i) (one_sub_ne R j))
  linear_combination A - B + expWt (-R.α i) * expWt (-R.α j) * hc

theorem braid_wt (j : Fin R.r) (h1 : R.pair j (R.α i) = -1) (h2 : R.pair i (R.α j) = -1)
    (μ : Fin R.r → ℤ) :
    reflWt R i (reflWt R j (reflWt R i μ)) = reflWt R j (reflWt R i (reflWt R j μ)) := by
  unfold reflWt
  simp only [pair_sub, R.h_pair_smul, h1, h2, R.h_pair_self]
  module

theorem braid_refl (j : Fin R.r) (h1 : R.pair j (R.α i) = -1) (h2 : R.pair i (R.α j) = -1)
    (f : WeightRing R.r) :
    reflOp R i (reflOp R j (reflOp R i f)) = reflOp R j (reflOp R i (reflOp R j f)) := by
  have := ringHom_ext_expWt (((reflOp R i).comp (reflOp R j)).comp (reflOp R i))
    (((reflOp R j).comp (reflOp R i)).comp (reflOp R j))
    (fun μ => by
      simp only [RingHom.comp_apply, reflOp_expWt, braid_wt R i j h1 h2]) f
  simpa using this

theorem weyl_id (j : Fin R.r) (h1 : R.pair j (R.α i) = -1) (h2 : R.pair i (R.α j) = -1)
    (f : WeightRing R.r) :
    ((1 - expWt (-R.α i)) * (1 - expWt (-R.α j)) * (1 - expWt (-R.α i - R.α j))) *
      demazureOp R i (demazureOp R j (demazureOp R i f)) = weylSumA2 R i j f := by
  have hc : expWt (-R.α i - R.α j) = expWt (-R.α i) * expWt (-R.α j) := by
    rw [expWt_mul]; congr 1
  have hia : reflOp R i (expWt (-R.α i)) = expWt (R.α i) := refl_neg_alpha R i
  have hib : reflOp R i (expWt (-R.α j)) = expWt (-R.α i) * expWt (-R.α j) := by
    rw [reflOp_expWt, expWt_mul]; congr 1
    unfold reflWt; rw [pair_neg, h2]; module
  have hja : reflOp R j (expWt (-R.α i)) = expWt (-R.α i) * expWt (-R.α j) := by
    rw [reflOp_expWt, expWt_mul]; congr 1
    unfold reflWt; rw [pair_neg, h1]; module
  have haa := expWt_neg_mul (R.α i)
  have K1 := key_id R i f
  have K2 := key_id R j (demazureOp R i f)
  have K3 := key_id R i (demazureOp R j (demazureOp R i f))
  have J1 := congrArg (reflOp R j) K1
  have I2 := congrArg (reflOp R i) K2
  have IJ1 := congrArg (reflOp R i) J1
  simp only [map_mul, map_sub, map_one, hja] at J1
  simp only [map_mul, map_sub, map_one, hib, refl_dem] at I2
  simp only [map_mul, map_sub, map_one, hja, hia, hib] at IJ1
  unfold weylSumA2
  simp only
  rw [hc]
  set a := expWt (-R.α i) with ha
  set b := expWt (-R.α j) with hb
  set a' := expWt (R.α i) with ha'
  linear_combination (1 - b) * (1 - a * b) * K3 + (1 - a * b) * K2 - b * J1
    - a * (1 - b) * I2 + a * a * b * IJ1 + K1
    - a * a * b * b * (reflOp R i (reflOp R j (reflOp R i f))
        - reflOp R i (reflOp R j (demazureOp R i f))) * haa

theorem braid_dem (j : Fin R.r) (h1 : R.pair j (R.α i) = -1) (h2 : R.pair i (R.α j) = -1)
    (f : WeightRing R.r) :
    demazureOp R i (demazureOp R j (demazureOp R i f)) =
      demazureOp R j (demazureOp R i (demazureOp R j f)) := by
  have A := weyl_id R i j h1 h2 f
  have B := weyl_id R j i h2 h1 f
  have hbr := braid_refl R i j h1 h2 f
  have hc : expWt (-R.α i - R.α j) = expWt (-R.α i) * expWt (-R.α j) := by
    rw [expWt_mul]; congr 1
  have hc' : expWt (-R.α j - R.α i) = expWt (-R.α i) * expWt (-R.α j) := by
    rw [expWt_mul]; congr 1; abel
  have hne : (1 : WeightRing R.r) - expWt (-R.α i - R.α j) ≠ 0 := by
    apply one_sub_expWt_ne
    intro h
    have h3 := congrArg (R.pair i) h
    rw [pair_sub, pair_neg, R.h_pair_self, h2, pair_zero] at h3
    omega
  apply mul_left_cancel₀ (mul_ne_zero (mul_ne_zero (one_sub_ne R i) (one_sub_ne R j)) hne)
  unfold weylSumA2 at A B
  simp only at A B
  rw [hc'] at B
  rw [hc] at A ⊢
  linear_combination A - B
    - expWt (-R.α i) * expWt (-R.α i) * expWt (-R.α j) * expWt (-R.α j) * hbr

end weightring

section crystal

theorem iterOpt_add {B : Type} (g : B → Option B) (m n : ℕ) (b : B) :
    iterOpt g (m + n) b = (iterOpt g m b).bind (iterOpt g n) := by
  induction m generalizing b with
  | zero => simp [iterOpt]
  | succ m ih =>
    rw [Nat.succ_add]
    simp only [iterOpt]
    cases h : g b with
    | none => simp
    | some b' => simp [ih]

theorem iterOpt_one {B : Type} (g : B → Option B) (b : B) : iterOpt g 1 b = g b := by
  simp [iterOpt]

variable {R : RootPairing} {B : Type} (C : KashiwaraCrystal R B) (i : Fin R.r)

theorem iter_ef (k : ℕ) (b b' : B) :
    iterOpt (C.e i) k b = some b' ↔ iterOpt (C.f i) k b' = some b := by
  induction k generalizing b b' with
  | zero => simp [iterOpt, eq_comm]
  | succ k ih =>
    rw [iterOpt_add (C.f i) k 1]
    show (C.e i b).bind (iterOpt (C.e i) k) = some b' ↔ _
    simp only [Option.bind_eq_some_iff, iterOpt_one]
    constructor
    · rintro ⟨c, hc, hk⟩
      exact ⟨c, (ih c b').mp hk, (C.h_ef i b c).mp hc⟩
    · rintro ⟨c, hk, hc⟩
      exact ⟨c, (C.h_ef i b c).mpr hc, (ih c b').mpr hk⟩

theorem iter_f_data (k : ℕ) (b b' : B) (h : iterOpt (C.f i) k b = some b') :
    C.eps i b' = C.eps i b + k ∧ C.phi i b = C.phi i b' + k ∧
      C.wt b' = C.wt b - (k : ℤ) • R.α i := by
  induction k generalizing b with
  | zero =>
    simp only [iterOpt, Option.some.injEq] at h
    subst h; simp
  | succ k ih =>
    simp only [iterOpt, Option.bind_eq_some_iff] at h
    obtain ⟨c, hc, hk⟩ := h
    obtain ⟨h1, h2, h3⟩ := ih c hk
    refine ⟨?_, ?_, ?_⟩
    · rw [h1, C.h_eps_f i b c hc]; omega
    · rw [C.h_phi_f i b c hc, h2]; omega
    · rw [h3, C.h_wt_f i b c hc]; push_cast; module

theorem head_exists (b : B) : ∃ h, iterOpt (C.e i) (C.eps i b) b = some h ∧ C.eps i h = 0 := by
  induction hn : C.eps i b generalizing b with
  | zero => exact ⟨b, rfl, hn⟩
  | succ n ih =>
    have hne : C.e i b ≠ none := by
      intro h; rw [C.h_eps_zero] at h; omega
    obtain ⟨c, hc⟩ := Option.ne_none_iff_exists'.mp hne
    have hf := (C.h_ef i b c).mp hc
    have he := C.h_eps_f i c b hf
    obtain ⟨h, hh, h0⟩ := ih c (by omega)
    exact ⟨h, by simp only [iterOpt, hc, Option.bind_some, hh], h0⟩

theorem stringHead_spec (b : B) :
    iterOpt (C.e i) (C.eps i b) b = some (stringHead C i b) ∧ C.eps i (stringHead C i b) = 0 := by
  obtain ⟨h, hh, h0⟩ := head_exists C i b
  have : stringHead C i b = h := by unfold stringHead; rw [hh]; rfl
  rw [this]; exact ⟨hh, h0⟩

theorem stringHead_f (b : B) :
    iterOpt (C.f i) (C.eps i b) (stringHead C i b) = some b :=
  (iter_ef C i _ _ _).mp (stringHead_spec C i b).1

theorem stringHead_of (h x : B) (k : ℕ) (h0 : C.eps i h = 0)
    (hk : iterOpt (C.f i) k h = some x) : stringHead C i x = h := by
  have he := (iter_f_data C i k h x hk).1
  have := (iter_ef C i k x h).mpr hk
  unfold stringHead
  rw [he, h0, Nat.zero_add, this]; rfl

theorem stringHead_iter (x y : B) (k : ℕ) (hk : iterOpt (C.f i) k x = some y) :
    stringHead C i y = stringHead C i x := by
  apply stringHead_of C i _ _ (C.eps i x + k) (stringHead_spec C i x).2
  rw [iterOpt_add, stringHead_f]; exact hk

theorem stringHead_eq_self (b : B) (h : C.eps i b = 0) : stringHead C i b = b := by
  unfold stringHead; rw [h]; rfl

theorem stringHead_idem (b : B) : stringHead C i (stringHead C i b) = stringHead C i b :=
  stringHead_eq_self C i _ (stringHead_spec C i b).2

theorem iter_f_exists (k : ℕ) (b : B) (hk : k ≤ C.phi i b) :
    ∃ b', iterOpt (C.f i) k b = some b' := by
  induction k generalizing b with
  | zero => exact ⟨b, rfl⟩
  | succ k ih =>
    have hne : C.f i b ≠ none := by
      intro h; rw [C.h_phi_zero] at h; omega
    obtain ⟨c, hc⟩ := Option.ne_none_iff_exists'.mp hne
    have hp := C.h_phi_f i b c hc
    obtain ⟨b', hb'⟩ := ih c (by omega)
    exact ⟨b', by simp only [iterOpt, hc, Option.bind_some, hb']⟩

theorem stringHead_eq_of (H : B → B) (h1 : ∀ b b', C.e i b = some b' → H b' = H b)
    (h2 : ∀ b, C.eps i b = 0 → H b = b) (b : B) : stringHead C i b = H b := by
  have key : ∀ k b b', iterOpt (C.e i) k b = some b' → H b' = H b := by
    intro k
    induction k with
    | zero =>
      intro b b' h
      simp only [iterOpt, Option.some.injEq] at h
      rw [h]
    | succ k ih =>
      intro b b' h
      simp only [iterOpt, Option.bind_eq_some_iff] at h
      obtain ⟨c, hc, hk⟩ := h
      rw [ih c b' hk, h1 b c hc]
  obtain ⟨hs, h0⟩ := stringHead_spec C i b
  rw [← key _ _ _ hs, h2 _ h0]

variable [Fintype B]

theorem mem_dem (S : Finset B) (y : B) :
    y ∈ demazureSub C i S ↔ ∃ x ∈ S, ∃ k : ℕ, iterOpt (C.f i) k x = some y := by
  unfold demazureSub
  simp

theorem mem_dem' (S : Finset B) (y : B) :
    y ∈ demazureSub C i S ↔
      ∃ x ∈ S, stringHead C i x = stringHead C i y ∧ C.eps i x ≤ C.eps i y := by
  rw [mem_dem]
  constructor
  · rintro ⟨x, hx, k, hk⟩
    exact ⟨x, hx, (stringHead_iter C i x y k hk).symm, by
      rw [(iter_f_data C i k x y hk).1]; omega⟩
  · rintro ⟨x, hx, hh, hle⟩
    refine ⟨x, hx, C.eps i y - C.eps i x, ?_⟩
    have h1 := stringHead_f C i y
    have h2 := stringHead_f C i x
    rw [← hh, show C.eps i y = C.eps i x + (C.eps i y - C.eps i x) by omega, iterOpt_add, h2] at h1
    exact h1

theorem sub_dem (S : Finset B) : S ⊆ demazureSub C i S := by
  intro x hx
  rw [mem_dem]
  exact ⟨x, hx, 0, rfl⟩

theorem dem_idem (S : Finset B) :
    demazureSub C i (demazureSub C i S) = demazureSub C i S := by
  apply Finset.Subset.antisymm
  · intro y hy
    rw [mem_dem] at hy
    obtain ⟨x, hx, k, hk⟩ := hy
    rw [mem_dem] at hx
    obtain ⟨x0, hx0, k0, hk0⟩ := hx
    rw [mem_dem]
    exact ⟨x0, hx0, k0 + k, by rw [iterOpt_add, hk0]; exact hk⟩
  · exact sub_dem C i _

variable [DecidableEq B]

theorem mem_iString (x b : B) : x ∈ iString C i b ↔ stringHead C i x = stringHead C i b := by
  simp [iString]

theorem strProp_of_crit (S : Finset B)
    (h : ∀ x ∈ S, ∀ y, y ∉ S → stringHead C i y = stringHead C i x → C.eps i x = 0) :
    HasStringProp C i S := by
  intro b
  by_cases h1 : S ∩ iString C i b = ∅
  · exact Or.inl h1
  by_cases h2 : iString C i b ⊆ S
  · exact Or.inr (Or.inr (Finset.inter_eq_right.mpr h2))
  right; left
  obtain ⟨y, hyb, hyS⟩ := Finset.not_subset.mp h2
  rw [mem_iString] at hyb
  have key : ∀ x, x ∈ S → stringHead C i x = stringHead C i b → x = stringHead C i b := by
    intro x hx hxb
    have := h x hx y hyS (hyb.trans hxb.symm)
    rw [← hxb, stringHead_eq_self C i x this]
  obtain ⟨x0, hx0⟩ := Finset.nonempty_iff_ne_empty.mpr h1
  rw [Finset.mem_inter, mem_iString] at hx0
  have hx0' := key x0 hx0.1 hx0.2
  ext x
  rw [Finset.mem_inter, mem_iString, Finset.mem_singleton]
  constructor
  · rintro ⟨hx, hxb⟩; exact key x hx hxb
  · rintro rfl
    exact ⟨hx0' ▸ hx0.1, stringHead_idem C i b⟩

theorem dem_of_strProp (S : Finset B) (hS : HasStringProp C i S) (y : B) :
    y ∈ demazureSub C i S ↔ stringHead C i y ∈ S := by
  rw [mem_dem']
  constructor
  · rintro ⟨x, hx, hh, -⟩
    have hxm : x ∈ S ∩ iString C i y := by
      rw [Finset.mem_inter, mem_iString]; exact ⟨hx, hh⟩
    have hhead : stringHead C i y ∈ iString C i y := by
      rw [mem_iString]; exact stringHead_idem C i y
    rcases hS y with h | h | h
    · rw [h] at hxm; simp at hxm
    · have : stringHead C i y ∈ S ∩ iString C i y := by rw [h]; simp
      exact (Finset.mem_inter.mp this).1
    · have : stringHead C i y ∈ S ∩ iString C i y := by rw [h]; exact hhead
      exact (Finset.mem_inter.mp this).1
  · intro h
    exact ⟨_, h, stringHead_idem C i y, by rw [(stringHead_spec C i y).2]; omega⟩

theorem dem_strings (S : Finset B) (hS : HasStringProp C i S) (b : B) :
    demazureSub C i S ∩ iString C i b = ∅ ∨
      demazureSub C i S ∩ iString C i b = iString C i b := by
  by_cases h : stringHead C i b ∈ S
  · right
    apply Finset.inter_eq_right.mpr
    intro y hy
    rw [mem_iString] at hy
    rw [dem_of_strProp C i S hS, hy]; exact h
  · left
    ext y
    rw [Finset.mem_inter, mem_iString, dem_of_strProp C i S hS]
    constructor
    · rintro ⟨h1, h2⟩; rw [h2] at h1; exact absurd h1 h
    · intro h'; simp at h'

theorem strChar (h : B) (h0 : C.eps i h = 0) :
    ∑ b ∈ iString C i h, expWt (C.wt b) = demazureBasis R i (C.wt h) := by
  have hp : R.pair i (C.wt h) = (C.phi i h : ℤ) := by
    rw [← C.h_pair, h0]; simp
  unfold demazureBasis
  simp only
  rw [if_pos (by rw [hp]; exact Int.natCast_nonneg _), hp, Int.toNat_natCast]
  have hsh : stringHead C i h = h := stringHead_eq_self C i h h0
  refine Finset.sum_nbij' (fun b => C.eps i b) (fun k => (iterOpt (C.f i) k h).getD h)
    ?_ ?_ ?_ ?_ ?_
  · intro b hb
    rw [mem_iString, hsh] at hb
    have := stringHead_f C i b
    rw [hb] at this
    have := (iter_f_data C i _ _ _ this).2.1
    rw [Finset.mem_range]; omega
  · intro k hk
    rw [Finset.mem_range] at hk
    obtain ⟨b', hb'⟩ := iter_f_exists C i k h (by omega)
    rw [hb', mem_iString, hsh]
    exact stringHead_of C i h b' k h0 hb'
  · intro b hb
    rw [mem_iString, hsh] at hb
    have := stringHead_f C i b
    rw [hb] at this
    rw [this]; rfl
  · intro k hk
    rw [Finset.mem_range] at hk
    obtain ⟨b', hb'⟩ := iter_f_exists C i k h (by omega)
    rw [hb']
    have := (iter_f_data C i _ _ _ hb').1
    show C.eps i b' = k
    omega
  · intro b hb
    rw [mem_iString, hsh] at hb
    have := stringHead_f C i b
    rw [hb] at this
    rw [(iter_f_data C i _ _ _ this).2.2]

theorem char_step (S : Finset B) (hS : HasStringProp C i S) :
    crystalChar C (demazureSub C i S) = demazureOp R i (crystalChar C S) := by
  unfold crystalChar
  rw [← Finset.sum_fiberwise (demazureSub C i S) (stringHead C i) (fun b => expWt (C.wt b)),
    ← Finset.sum_fiberwise S (stringHead C i) (fun b => expWt (C.wt b)), map_sum]
  apply Finset.sum_congr rfl
  intro h _
  by_cases hh : stringHead C i h = h
  · have h0 : C.eps i h = 0 := by rw [← hh]; exact (stringHead_spec C i h).2
    have e1 : ∀ T : Finset B, T.filter (fun b => stringHead C i b = h) = T ∩ iString C i h := by
      intro T; ext b
      rw [Finset.mem_filter, Finset.mem_inter, mem_iString, hh]
    rw [e1, e1]
    have hmem : h ∈ iString C i h := by rw [mem_iString]
    by_cases hhS : h ∈ S
    · have hD : demazureSub C i S ∩ iString C i h = iString C i h := by
        apply Finset.inter_eq_right.mpr
        intro y hy
        rw [mem_iString, hh] at hy
        rw [dem_of_strProp C i S hS, hy]; exact hhS
      rw [hD, strChar C i h h0]
      rcases hS h with h1 | h1 | h1
      · have : h ∈ S ∩ iString C i h := Finset.mem_inter.mpr ⟨hhS, hmem⟩
        rw [h1] at this; simp at this
      · rw [h1, hh, Finset.sum_singleton, demazureOp_expWt]
      · rw [h1, strChar C i h h0, ← demazureOp_expWt, dem_dem]
    · have hD : demazureSub C i S ∩ iString C i h = ∅ := by
        ext y
        rw [Finset.mem_inter, mem_iString, dem_of_strProp C i S hS, hh]
        constructor
        · rintro ⟨h1, h2⟩; rw [h2] at h1; exact absurd h1 hhS
        · intro h'; simp at h'
      have hE : S ∩ iString C i h = ∅ := by
        rcases hS h with h1 | h1 | h1
        · exact h1
        · have : h ∈ S ∩ iString C i h := by rw [h1, hh]; simp
          exact absurd (Finset.mem_inter.mp this).1 hhS
        · have : h ∈ S ∩ iString C i h := by rw [h1]; exact hmem
          exact absurd (Finset.mem_inter.mp this).1 hhS
      rw [hD, hE]; simp
  · have e1 : ∀ T : Finset B, T.filter (fun b => stringHead C i b = h) = ∅ := by
      intro T; ext b
      rw [Finset.mem_filter]
      constructor
      · rintro ⟨-, h1⟩
        exact absurd (by rw [← h1]; exact stringHead_idem C i b) hh
      · intro h'; simp at h'
    rw [e1, e1]; simp

theorem strProp_high (u : B) (hu : ∀ i, C.e i u = none) (i : Fin R.r) :
    HasStringProp C i {u} := by
  apply strProp_of_crit
  intro x hx y _ _
  rw [Finset.mem_singleton] at hx
  rw [hx]; exact (C.h_eps_zero i u).mp (hu i)

theorem chain_char (w : List (Fin R.r)) (S : Finset B) (h : StringChain C w S) :
    S ⊆ iterDemazureSub C w S ∧
      crystalChar C (iterDemazureSub C w S) = iterDemazureOp R w (crystalChar C S) := by
  induction w generalizing S with
  | nil => exact ⟨Finset.Subset.refl _, rfl⟩
  | cons i ws ih =>
    obtain ⟨h1, h2⟩ := h
    obtain ⟨h3, h4⟩ := ih _ h2
    refine ⟨(sub_dem C i S).trans h3, ?_⟩
    show crystalChar C (iterDemazureSub C ws (demazureSub C i S)) =
      iterDemazureOp R ws (demazureOp R i (crystalChar C S))
    rw [h4, char_step C i S h1]

end crystal

section sl2

theorem sl2_head (y : Fin 3) :
    stringHead sl2Crystal2 ⟨0, by decide⟩ y = (⟨0, by decide⟩ : Fin 3) := by
  fin_cases y <;> rfl

theorem part3a :
    ¬ HasStringProp sl2Crystal2 ⟨0, by decide⟩ ({⟨1, by decide⟩} : Finset (Fin 3)) := by
  intro h
  have m1 : (⟨1, by decide⟩ : Fin 3) ∈
      ({⟨1, by decide⟩} : Finset (Fin 3)) ∩ iString sl2Crystal2 ⟨0, by decide⟩ ⟨1, by decide⟩ := by
    rw [Finset.mem_inter, mem_iString]; exact ⟨Finset.mem_singleton_self _, rfl⟩
  have m0 : (⟨0, by decide⟩ : Fin 3) ∈ iString sl2Crystal2 ⟨0, by decide⟩ ⟨1, by decide⟩ := by
    rw [mem_iString, sl2_head, sl2_head]
  rcases h ⟨1, by decide⟩ with h1 | h1 | h1
  · rw [h1] at m1; simp at m1
  · rw [h1, sl2_head, Finset.mem_singleton] at m1
    exact absurd m1 (by decide)
  · rw [← h1, Finset.mem_inter, Finset.mem_singleton] at m0
    exact absurd m0.1 (by decide)

theorem part3b :
    crystalChar sl2Crystal2
        (demazureSub sl2Crystal2 ⟨0, by decide⟩ ({⟨1, by decide⟩} : Finset (Fin 3))) ≠
      demazureOp sl2RootPairing ⟨0, by decide⟩
        (crystalChar sl2Crystal2 ({⟨1, by decide⟩} : Finset (Fin 3))) := by
  have hD : demazureSub sl2Crystal2 ⟨0, by decide⟩ ({⟨1, by decide⟩} : Finset (Fin 3))
      = {⟨1, by decide⟩, ⟨2, by decide⟩} := by
    ext y
    rw [mem_dem']
    simp only [Finset.mem_singleton, exists_eq_left, Finset.mem_insert, sl2_head, true_and]
    show 1 ≤ y.val ↔ _
    revert y; decide
  have hp : sl2RootPairing.pair ⟨0, by decide⟩ (sl2Crystal2.wt ⟨1, by decide⟩) = 0 := by
    show (2 : ℤ) - 2 * ((1 : ℕ) : ℤ) = 0
    norm_num
  have hbasis : demazureBasis sl2RootPairing ⟨0, by decide⟩ (sl2Crystal2.wt ⟨1, by decide⟩)
      = expWt (sl2Crystal2.wt ⟨1, by decide⟩) := by
    unfold demazureBasis
    simp only [hp]
    simp
  intro h
  rw [hD] at h
  unfold crystalChar at h
  rw [Finset.sum_pair (by decide), Finset.sum_singleton, demazureOp_expWt, hbasis] at h
  exact expWt_ne_zero (sl2Crystal2.wt ⟨2, by decide⟩) (by linear_combination h)

end sl2

section sl3
variable (a b : ℕ)

theorem tab_mem (t : SL3Tab a b) :
    t.1.1 ≤ a + b ∧ t.1.2.1 ≤ a ∧ t.1.2.2 ≤ b ∧ t.1.1 + t.1.2.1 ≤ a + t.1.2.2 := by
  have ht := t.2
  simp only [sl3TabSet, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at ht
  omega

def Hd (i : Fin a2RootPairing.r) (t : SL3Tab a b) : SL3Tab a b :=
  if i.val = 0 then
    ⟨(0, t.1.2.1, t.1.2.2), by
      have ht := tab_mem a b t
      simp only [sl3TabSet, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
      omega⟩
  else
    ⟨(t.1.1 + t.1.2.1, 0, min t.1.1 t.1.2.2), by
      have ht := tab_mem a b t
      simp only [sl3TabSet, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
      omega⟩

theorem sl3_head (i : Fin a2RootPairing.r) (t : SL3Tab a b) :
    stringHead (sl3Crystal a b) i t = Hd a b i t := by
  apply stringHead_eq_of (sl3Crystal a b) i (Hd a b i)
  · intro t t' h
    have ht := tab_mem a b t
    rcases i with ⟨_ | _ | i, hi⟩
    · change sl3E0 a b t = some t' at h
      unfold sl3E0 at h
      split_ifs at h with h1
      simp only [Option.some.injEq] at h
      subst h
      rfl
    · change sl3E1 a b t = some t' at h
      unfold sl3E1 at h
      split_ifs at h with h1 h2
      · simp only [Option.some.injEq] at h
        subst h
        apply Subtype.ext
        show (t.1.1 + t.1.2.1, 0, min t.1.1 (t.1.2.2 - 1)) =
          (t.1.1 + t.1.2.1, 0, min t.1.1 t.1.2.2)
        rw [Nat.min_eq_left (by omega), Nat.min_eq_left (by omega)]
      · simp only [Option.some.injEq] at h
        subst h
        apply Subtype.ext
        show (t.1.1 + 1 + (t.1.2.1 - 1), 0, min (t.1.1 + 1) t.1.2.2) =
          (t.1.1 + t.1.2.1, 0, min t.1.1 t.1.2.2)
        rw [Nat.min_eq_right (by omega), Nat.min_eq_right (by omega),
          show t.1.1 + 1 + (t.1.2.1 - 1) = t.1.1 + t.1.2.1 by omega]
    · exfalso; change i + 1 + 1 < 2 at hi; omega
  · intro t h0
    rcases i with ⟨_ | _ | i, hi⟩
    · change t.1.1 = 0 at h0
      apply Subtype.ext
      refine Prod.ext ?_ (Prod.ext ?_ ?_)
      · exact h0.symm
      · rfl
      · rfl
    · change t.1.2.1 + (t.1.2.2 - t.1.1) = 0 at h0
      apply Subtype.ext
      refine Prod.ext ?_ (Prod.ext ?_ ?_)
      · show t.1.1 + t.1.2.1 = t.1.1
        omega
      · show 0 = t.1.2.1
        omega
      · show min t.1.1 t.1.2.2 = t.1.2.2
        rw [Nat.min_eq_right (by omega)]
    · exfalso; change i + 1 + 1 < 2 at hi; omega

inductive St
  | u | s0 | s1 | s10 | s01 | all

def St.P : St → ℕ × ℕ × ℕ → Prop
  | .u, t => t.1 = 0 ∧ t.2.1 = 0 ∧ t.2.2 = 0
  | .s0, t => t.2.1 = 0 ∧ t.2.2 = 0
  | .s1, t => t.1 = 0 ∧ t.2.1 = 0
  | .s10, t => t.2.2 = 0 ∨ t.1 = 0
  | .s01, t => t.2.1 = 0
  | .all, _ => True

instance (s : St) : DecidablePred s.P := by
  cases s <;> (intro t; simp only [St.P]; infer_instance)

def St.nx : St → Bool → St
  | .u, true => .s0
  | .u, false => .s1
  | .s0, true => .s0
  | .s0, false => .s10
  | .s1, true => .s01
  | .s1, false => .s1
  | .s10, true => .all
  | .s10, false => .s10
  | .s01, true => .s01
  | .s01, false => .all
  | .all, _ => .all

def SS (s : St) : Finset (SL3Tab a b) := Finset.univ.filter (fun t => s.P t.1)

theorem mem_SS (s : St) (t : SL3Tab a b) : t ∈ SS a b s ↔ s.P t.1 := by
  simp [SS]

theorem sl3_strP (s : St) (i : Fin a2RootPairing.r) :
    HasStringProp (sl3Crystal a b) i (SS a b s) := by
  apply strProp_of_crit
  intro t ht t' ht' hh
  rw [sl3_head, sl3_head] at hh
  rw [mem_SS] at ht ht'
  have m := tab_mem a b t
  have m' := tab_mem a b t'
  rcases i with ⟨_ | _ | i, hi⟩
  · have e1 := congrArg (fun p : SL3Tab a b => p.1.2.1) hh
    have e2 := congrArg (fun p : SL3Tab a b => p.1.2.2) hh
    change t'.1.2.1 = t.1.2.1 at e1
    change t'.1.2.2 = t.1.2.2 at e2
    show t.1.1 = 0
    clear hh hi
    cases s <;> simp only [St.P, not_true_eq_false] at ht ht' <;> omega
  · have e1 := congrArg (fun p : SL3Tab a b => p.1.1) hh
    have e2 := congrArg (fun p : SL3Tab a b => p.1.2.2) hh
    change t'.1.1 + t'.1.2.1 = t.1.1 + t.1.2.1 at e1
    change min t'.1.1 t'.1.2.2 = min t.1.1 t.1.2.2 at e2
    show t.1.2.1 + (t.1.2.2 - t.1.1) = 0
    clear hh hi
    cases s <;> simp only [St.P, not_true_eq_false] at ht ht' <;> omega
  · exfalso; change i + 1 + 1 < 2 at hi; omega

theorem sl3_dem (s : St) (i : Fin a2RootPairing.r) :
    demazureSub (sl3Crystal a b) i (SS a b s) = SS a b (s.nx (decide (i.val = 0))) := by
  ext t
  rw [dem_of_strProp _ _ _ (sl3_strP a b s i), sl3_head, mem_SS, mem_SS]
  have m := tab_mem a b t
  rcases i with ⟨_ | _ | i, hi⟩
  · show s.P (0, t.1.2.1, t.1.2.2) ↔ (s.nx true).P t.1
    clear hi
    cases s <;> simp [St.P, St.nx]
  · show s.P (t.1.1 + t.1.2.1, 0, min t.1.1 t.1.2.2) ↔ (s.nx false).P t.1
    clear hi
    cases s <;> simp [St.P, St.nx] <;> omega
  · exfalso; change i + 1 + 1 < 2 at hi; omega

theorem u_eq : ({sl3High a b} : Finset (SL3Tab a b)) = SS a b St.u := by
  ext t
  rw [Finset.mem_singleton, mem_SS]
  constructor
  · rintro rfl; exact ⟨rfl, rfl, rfl⟩
  · rintro ⟨h1, h2, h3⟩
    apply Subtype.ext
    exact Prod.ext h1 (Prod.ext h2 h3)

def runW (s : St) (w : List (Fin a2RootPairing.r)) : St :=
  w.foldl (fun s i => s.nx (decide (i.val = 0))) s

theorem sl3_iter (w : List (Fin a2RootPairing.r)) (s : St) :
    iterDemazureSub (sl3Crystal a b) w (SS a b s) = SS a b (runW s w) := by
  induction w generalizing s with
  | nil => rfl
  | cons i ws ih =>
    show iterDemazureSub _ ws (demazureSub _ i _) = _
    rw [sl3_dem, ih]; rfl

theorem sl3_chain (w : List (Fin a2RootPairing.r)) (s : St) :
    StringChain (sl3Crystal a b) w (SS a b s) := by
  induction w generalizing s with
  | nil => trivial
  | cons i ws ih => exact ⟨sl3_strP a b s i, by rw [sl3_dem]; exact ih _⟩

theorem SS_all : SS a b St.all = Finset.univ := by
  ext t; simp [mem_SS, St.P]

theorem char_high :
    crystalChar (sl3Crystal a b) {sl3High a b} =
      (expWt ![(a : ℤ), (b : ℤ)] : WeightRing a2RootPairing.r) := by
  unfold crystalChar
  rw [Finset.sum_singleton]
  congr 1

theorem part4 :
    (∀ (w : List (Fin a2RootPairing.r)) (i : Fin a2RootPairing.r),
        HasStringProp (sl3Crystal a b) i
          (iterDemazureSub (sl3Crystal a b) w {sl3High a b})) ∧
      (∀ w : List (Fin a2RootPairing.r),
        StringChain (sl3Crystal a b) w {sl3High a b} ∧
        crystalChar (sl3Crystal a b) (iterDemazureSub (sl3Crystal a b) w {sl3High a b}) =
          iterDemazureOp a2RootPairing w (expWt ![(a : ℤ), (b : ℤ)])) ∧
      iterDemazureSub (sl3Crystal a b) [a2i0, a2i1, a2i0] {sl3High a b} = Finset.univ ∧
      iterDemazureSub (sl3Crystal a b) [a2i1, a2i0, a2i1] {sl3High a b} = Finset.univ ∧
      ((1 - expWt (-a2RootPairing.α a2i0)) * (1 - expWt (-a2RootPairing.α a2i1)) *
          (1 - expWt (-a2RootPairing.α a2i0 - a2RootPairing.α a2i1))) *
          crystalChar (sl3Crystal a b) Finset.univ =
        weylSumA2 a2RootPairing a2i0 a2i1 (expWt ![(a : ℤ), (b : ℤ)]) := by
  have hu := u_eq a b
  have p2 : ∀ w : List (Fin a2RootPairing.r),
      StringChain (sl3Crystal a b) w {sl3High a b} ∧
      crystalChar (sl3Crystal a b) (iterDemazureSub (sl3Crystal a b) w {sl3High a b}) =
        iterDemazureOp a2RootPairing w (expWt ![(a : ℤ), (b : ℤ)]) := by
    intro w
    have hc : StringChain (sl3Crystal a b) w {sl3High a b} := by
      rw [hu]; exact sl3_chain a b w _
    refine ⟨hc, ?_⟩
    rw [(chain_char _ w _ hc).2, char_high]
  have p3 : iterDemazureSub (sl3Crystal a b) [a2i0, a2i1, a2i0] {sl3High a b} = Finset.univ := by
    rw [hu, sl3_iter, ← SS_all]; rfl
  have p4 : iterDemazureSub (sl3Crystal a b) [a2i1, a2i0, a2i1] {sl3High a b} = Finset.univ := by
    rw [hu, sl3_iter, ← SS_all]; rfl
  refine ⟨?_, p2, p3, p4, ?_⟩
  · intro w i
    rw [hu, sl3_iter]; exact sl3_strP a b _ i
  · have hc := (p2 [a2i0, a2i1, a2i0]).2
    rw [p3] at hc
    rw [hc]
    exact weyl_id a2RootPairing a2i0 a2i1 rfl rfl _

end sl3

end OMA.S_mo_139346

open OMA.S_mo_139346 in
theorem OMA.solution : type_of% @OMA.S_mo_139346.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro R i f g
    exact ⟨key_id R i f, refl_dem R i f, dem_dem R i f, fun h => dem_proj R i f g h⟩
  · intro R i j f
    exact ⟨fun h1 h2 => dem_comm R i j h1 h2 f,
      fun h1 h2 => ⟨weyl_id R i j h1 h2 f, braid_dem R i j h1 h2 f⟩⟩
  · intro R B _ _ C
    exact ⟨fun i S => ⟨sub_dem C i S, dem_idem C i S⟩,
      fun i S hS => ⟨dem_strings C i S hS, char_step C i S hS⟩,
      fun u hu i => strProp_high C u hu i,
      fun w S h => chain_char C w S h⟩
  · exact ⟨part3a, part3b⟩
  · intro a b
    exact part4 a b

