import FormalConjectures.ErdosProblems.«688»
import Mathlib

/-!
# A subexponential sieve for the threshold in Erdős 688

Split the primes at K = 1 + floor(sqrt(n π(n))). Only the small primes need
individual residue assignments. If U survives those assignments, the large
primes have a total capacity of at most π(n) + K points. Above capacity the
contribution is zero. Otherwise the contribution is a signed sum over subsets
of U. Its factors count missing residues independently at each large prime.

For each cutoff this gives at most 2^(4K) terms, including the small-prime
assignments. We prove that 4K = o(n). The resulting logarithmic formula is
exact for n ≥ 2. It does not decide the separate convergence question in part ii.
-/

open Finset Filter

namespace WindowSieve

abbrev Row (P : Finset ℕ) := (p : P) → Fin p.val

def residual {P : Finset ℕ} (U : Finset ℕ) (a : Row P) : Finset ℕ :=
  U.filter fun m => ∀ p : P, m % p.val ≠ (a p).val

def transform (U P : Finset ℕ) : ℤ :=
  ∑ T ∈ U.powerset, (-1 : ℤ) ^ T.card *
    ∏ p : P, ∑ r : Fin p.val, if ∀ m ∈ T, m % p.val ≠ r.val then (1 : ℤ) else 0

lemma factor (U T P : Finset ℕ) (hT : T ⊆ U) :
    (∏ p : P, ∑ r : Fin p.val, if ∀ m ∈ T, m % p.val ≠ r.val then (1 : ℤ) else 0) =
      ∑ a : Row P, if T ⊆ residual U a then (1 : ℤ) else 0 := by
  rw [Fintype.prod_sum]
  refine sum_congr rfl fun a _ => ?_
  rw [prod_ite_zero, prod_const_one]
  have hm : (∀ p ∈ (univ : Finset P), ∀ m ∈ T, m % p.val ≠ (a p).val) ↔
      T ⊆ residual U a := by
    constructor
    · intro h m hmem
      exact mem_filter.mpr ⟨hT hmem, fun p => h p (mem_univ _) m hmem⟩
    · intro h p _ m hmem
      exact (mem_filter.mp (h hmem)).2 p
  simp only [hm]

theorem transform_eq (U P : Finset ℕ) :
    transform U P = ((univ.filter fun a : Row P => residual U a = ∅).card : ℤ) := by
  unfold transform
  calc
    _ = ∑ T ∈ U.powerset, ∑ a : Row P,
        if T ⊆ residual U a then (-1 : ℤ) ^ T.card else 0 := by
      refine sum_congr rfl fun T hT => ?_
      rw [factor U T P (mem_powerset.mp hT), mul_sum]
      simp
    _ = _ := by
      rw [sum_comm, ← sum_boole]
      refine sum_congr rfl fun a _ => ?_
      rw [← sum_filter]
      have hh : U.powerset.filter (fun T => T ⊆ residual U a) =
          (residual U a).powerset := by
        ext T
        simp only [mem_filter, mem_powerset, and_iff_right_iff_imp]
        exact fun h => h.trans (filter_subset _ U)
      rw [hh, sum_powerset_neg_one_pow_card]

lemma transform_pos (U P : Finset ℕ) :
    0 < transform U P ↔ ∃ a : Row P, residual U a = ∅ := by
  rw [transform_eq]
  simp [card_pos, Finset.Nonempty]

/-- A single residue class contributes at most one point per quotient. -/
lemma one_class (U : Finset ℕ) (n p r : ℕ) (hU : U ⊆ Icc 1 n) :
    (U.filter fun m => m % p = r).card ≤ n / p + 1 := by
  rw [← card_range (n / p + 1)]
  apply card_le_card_of_injOn (fun m => m / p)
  · intro m hm
    exact mem_range.mpr (Nat.lt_succ_of_le
      (Nat.div_le_div_right (mem_Icc.mp (hU (mem_filter.mp hm).1)).2))
  · intro x hx y hy he
    have hxy : x % p = y % p := (mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm
    exact (Nat.mod_add_div x p).symm.trans
      ((congrArg₂ (· + ·) hxy (congrArg (p * ·) he)).trans (Nat.mod_add_div y p))

def capacity (n : ℕ) (P : Finset ℕ) := ∑ p : P, (n / p.val + 1)

lemma residual_empty_iff (U P : Finset ℕ) (a : Row P) :
    residual U a = ∅ ↔ ∀ m ∈ U, ∃ p : P, m % p.val = (a p).val := by
  simp [residual, Finset.filter_eq_empty_iff]

lemma capacity_bound (n : ℕ) (U P : Finset ℕ) (hU : U ⊆ Icc 1 n)
    (a : Row P) (ha : residual U a = ∅) : U.card ≤ capacity n P := by
  let sets := fun p : P => U.filter fun m => m % p.val = (a p).val
  have sub : U ⊆ (univ : Finset P).biUnion sets := by
    intro m hm
    obtain ⟨p, hp⟩ := (residual_empty_iff U P a).mp ha m hm
    exact mem_biUnion.mpr ⟨p, mem_univ _, mem_filter.mpr ⟨hm, hp⟩⟩
  exact (card_le_card sub).trans (card_biUnion_le.trans
    (sum_le_sum fun p _ => one_class U n p.val (a p).val hU))

def cutoff (n : ℕ) := Nat.sqrt (n * n.primeCounting) + 1

def small (n t : ℕ) := n.primesLE.filter fun p => t ≤ p ∧ p ≤ cutoff n

def large (n t : ℕ) := n.primesLE.filter fun p => t ≤ p ∧ cutoff n < p

def weight (n : ℕ) (U P : Finset ℕ) : ℤ :=
  if U.card ≤ capacity n P then transform U P else 0

lemma weight_eq (n : ℕ) (U P : Finset ℕ) (hU : U ⊆ Icc 1 n) :
    weight n U P = transform U P := by
  unfold weight
  split
  · rfl
  next h =>
    have hzero : (univ.filter fun a : Row P => residual U a = ∅) = ∅ :=
      filter_eq_empty_iff.mpr fun a _ ha => h (capacity_bound n U P hU a ha)
    rw [transform_eq, hzero, card_empty, Nat.cast_zero]

def coefficient (n t : ℕ) : ℤ :=
  ∑ a : Row (small n t), weight n (residual (Icc 1 n) a) (large n t)

lemma coefficient_pos (n t : ℕ) :
    0 < coefficient n t ↔ ∃ (a : Row (small n t)) (b : Row (large n t)),
        residual (residual (Icc 1 n) a) b = ∅ := by
  have h (a : Row (small n t)) :
      weight n (residual (Icc 1 n) a) (large n t) =
      transform (residual (Icc 1 n) a) (large n t) :=
    weight_eq _ _ _ (filter_subset _ _)
  unfold coefficient
  rw [sum_pos_iff_of_nonneg]
  · simp only [h, transform_pos, mem_univ, true_and]
  · intro a _
    rw [h, transform_eq]
    positivity

def available (n t : ℕ) : Prop :=
  ∃ a : ℕ → ℕ, ∀ m ∈ Icc 1 n, ∃ p ∈ n.primesLE, t ≤ p ∧ a p ≡ m [MOD p]

theorem positive_iff (n t : ℕ) : 0 < coefficient n t ↔ available n t := by
  rw [coefficient_pos]
  constructor
  · rintro ⟨a, b, h⟩
    let f (p : ℕ) := if hs : p ∈ small n t then (a ⟨p, hs⟩).val
      else if hl : p ∈ large n t then (b ⟨p, hl⟩).val else 0
    refine ⟨f, fun m hm => ?_⟩
    by_cases hmem : m ∈ residual (Icc 1 n) a
    · obtain ⟨p, he⟩ := (residual_empty_iff _ _ b).mp h m hmem
      obtain ⟨hp, ht, hk⟩ := mem_filter.mp p.property
      have hns : p.val ∉ small n t := fun hs => not_le.mpr hk (mem_filter.mp hs).2.2
      refine ⟨p.val, hp, ht, ?_⟩
      change f p.val % p.val = m % p.val
      rw [show f p.val = (b p).val from by simp [f, hns, p.property],
        Nat.mod_eq_of_lt (b p).isLt, he]
    · have hex : ∃ p : small n t, m % p.val = (a p).val := by
        by_contra! hh
        exact hmem (mem_filter.mpr ⟨hm, hh⟩)
      obtain ⟨p, he⟩ := hex
      obtain ⟨hp, ht, _⟩ := mem_filter.mp p.property
      refine ⟨p.val, hp, ht, ?_⟩
      change f p.val % p.val = m % p.val
      rw [show f p.val = (a p).val from by simp [f, p.property],
        Nat.mod_eq_of_lt (a p).isLt, he]
  · rintro ⟨f, h⟩
    let a : Row (small n t) := fun p => ⟨f p % p.val, Nat.mod_lt _
      (Nat.mem_primesLE.mp (mem_filter.mp p.property).1).2.pos⟩
    let b : Row (large n t) := fun p => ⟨f p % p.val, Nat.mod_lt _
      (Nat.mem_primesLE.mp (mem_filter.mp p.property).1).2.pos⟩
    refine ⟨a, b, (residual_empty_iff _ _ _).mpr fun m hm => ?_⟩
    obtain ⟨hm', hn⟩ := mem_filter.mp hm
    obtain ⟨p, hp, ht, he⟩ := h m hm'
    rcases le_or_gt p (cutoff n) with hk | hk
    · exact False.elim (hn ⟨p, mem_filter.mpr ⟨hp, ht, hk⟩⟩ (Nat.ModEq.symm he))
    · exact ⟨⟨p, mem_filter.mpr ⟨hp, ht, hk⟩⟩, Nat.ModEq.symm he⟩

def index (n : ℕ) := ((Icc 1 n).filter fun t => 0 < coefficient n t).card

lemma threshold (n t : ℕ) (hn : 1 ≤ n) (ht : 1 ≤ t) :
    available n t ↔ t ≤ index n := by
  constructor
  · rintro ⟨a, ha⟩
    obtain ⟨p, hp, htp, _⟩ := ha 1 (mem_Icc.mpr ⟨le_rfl, hn⟩)
    have htn := htp.trans (Nat.mem_primesLE.mp hp).1
    calc
      t = (Icc 1 t).card := by simp
      _ ≤ index n := by
        apply card_le_card
        intro s hs
        obtain ⟨hs1, hst⟩ := mem_Icc.mp hs
        refine mem_filter.mpr ⟨mem_Icc.mpr ⟨hs1, hst.trans htn⟩,
          (positive_iff n s).mpr ⟨a, fun m hm => ?_⟩⟩
        obtain ⟨q, hq, htq, he⟩ := ha m hm
        exact ⟨q, hq, hst.trans htq, he⟩
  · intro hi
    by_contra hbad
    have hle : index n ≤ (Icc 1 (t - 1)).card := by
      apply card_le_card
      intro s hs
      obtain ⟨hmem, hpos⟩ := mem_filter.mp hs
      refine mem_Icc.mpr ⟨(mem_Icc.mp hmem).1, ?_⟩
      by_contra! h
      obtain ⟨a, ha⟩ := (positive_iff n s).mp hpos
      refine hbad ⟨a, fun m hm => ?_⟩
      obtain ⟨q, hq, hsq, he⟩ := ha m hm
      exact ⟨q, hq, by omega, he⟩
    rw [Nat.card_Icc] at hle
    omega

lemma criterion {n : ℕ} (hn : 1 < n) (e : ℝ) :
    Erdos688.Erdos688Prop n e ↔ (n : ℝ) ^ e < index n := by
  constructor
  · rintro ⟨a, ha⟩
    by_contra! he
    have h : available n (index n + 1) := by
      refine ⟨a, fun m hm => ?_⟩
      obtain ⟨h1, h2⟩ := mem_Icc.mp hm
      obtain ⟨p, hp, hl, hr, hmem⟩ := ha m h1 h2
      have hlt : index n < p := by exact_mod_cast he.trans_lt hl
      exact ⟨p, Nat.mem_primesLE.mpr ⟨hr, hp⟩, hlt, hmem⟩
    exact Nat.not_succ_le_self _ ((threshold _ _ hn.le (by omega)).mp h)
  · intro he
    have hpos : 0 < (n : ℝ) ^ e := Real.rpow_pos_of_pos (by positivity) _
    have hi : 0 < index n := by exact_mod_cast hpos.trans he
    obtain ⟨a, ha⟩ := (threshold n (index n) hn.le hi).mpr le_rfl
    refine ⟨a, fun m h1 h2 => ?_⟩
    obtain ⟨p, hp, hl, hmem⟩ := ha m (mem_Icc.mpr ⟨h1, h2⟩)
    obtain ⟨hr, hpr⟩ := Nat.mem_primesLE.mp hp
    exact ⟨p, hpr, he.trans_le (by exact_mod_cast hl), hr, hmem⟩

theorem exact_formula {n : ℕ} (hn : 1 < n) :
    Erdos688.epsilonFunction n = Real.log (index n) / Real.log n := by
  have hn' : 1 < (n : ℝ) := by exact_mod_cast hn
  unfold Erdos688.epsilonFunction
  by_cases hi : index n = 0
  · have he : {e | Erdos688.Erdos688Prop n e} = ∅ := by
      ext e
      simp [criterion hn, hi, not_lt.mpr (Real.rpow_nonneg (Nat.cast_nonneg n) e)]
    simp [he, hi]
  · have he : {e | Erdos688.Erdos688Prop n e} =
        Set.Iio (Real.log (index n) / Real.log n) := by
      ext e
      rw [Set.mem_ofPred_eq, criterion hn, Set.mem_Iio,
        Real.rpow_lt_iff_lt_log (by positivity) (by positivity), lt_div_iff₀ (Real.log_pos hn')]
    rw [he, csSup_Iio]

/-- Bound the individual residue assignments by the primorial. -/
lemma rows_le (n t : ℕ) : Fintype.card (Row (small n t)) ≤ 4 ^ cutoff n := by
  unfold Row
  rw [Fintype.card_pi]
  simp only [Fintype.card_fin]
  calc
    _ = ∏ p ∈ small n t, p := (prod_attach (small n t) id)
    _ ≤ primorial (cutoff n) := by
      apply prod_le_prod_of_subset_of_one_le
      · intro p hp
        obtain ⟨h1, _, h2⟩ := mem_filter.mp hp
        exact mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le h2), (Nat.mem_primesLE.mp h1).2⟩
      · exact fun _ _ => Nat.zero_le _
      · exact fun _ hp _ => (mem_filter.mp hp).2.pos
    _ ≤ _ := primorial_le_four_pow _

lemma capacity_le (n t : ℕ) : capacity n (large n t) ≤ 2 * cutoff n := by
  have hp : n.primeCounting ≤ n := by
    rw [← Nat.primesLE_card_eq_primeCounting]
    have hs : n.primesLE ⊆ Icc 1 n := by
      intro p hm
      obtain ⟨h1, h2⟩ := Nat.mem_primesLE.mp hm
      exact mem_Icc.mpr ⟨h2.pos, h1⟩
    simpa using card_le_card hs
  have hpc : n.primeCounting ≤ cutoff n :=
    Nat.le_succ_of_le (Nat.le_sqrt.mpr (Nat.mul_le_mul_right _ hp))
  have hK : 0 < cutoff n := Nat.succ_pos _
  have hdiv : n.primeCounting * (n / cutoff n) ≤ cutoff n := by
    apply Nat.le_of_mul_le_mul_left _ hK
    calc
      _ = cutoff n * (n / cutoff n) * n.primeCounting := by ring
      _ ≤ n * n.primeCounting := Nat.mul_le_mul_right _ (Nat.mul_div_le n _)
      _ ≤ cutoff n * cutoff n := (Nat.lt_succ_sqrt _).le
  have hcard : (large n t).card ≤ n.primeCounting := by
    rw [← Nat.primesLE_card_eq_primeCounting]
    exact card_le_card (filter_subset _ _)
  calc
    _ ≤ ∑ _p : large n t, (n / cutoff n + 1) := by
      exact sum_le_sum fun p _ =>
        Nat.add_le_add_right (Nat.div_le_div_left (mem_filter.mp p.property).2.2.le hK) _
    _ = (large n t).card * (n / cutoff n + 1) := by simp
    _ ≤ n.primeCounting * (n / cutoff n + 1) := Nat.mul_le_mul_right _ hcard
    _ ≤ 2 * cutoff n := by rw [mul_add, mul_one]; omega

/-- Number of subset products, charging one operation even for a discarded row. -/
def terms (n t : ℕ) : ℕ :=
  ∑ a : Row (small n t),
    let U := residual (Icc 1 n) a
    if U.card ≤ capacity n (large n t) then U.powerset.card else 1

theorem terms_le (n t : ℕ) : terms n t ≤ 2 ^ (4 * cutoff n) := by
  unfold terms
  calc
    _ ≤ ∑ _a : Row (small n t), 2 ^ (2 * cutoff n) := by
      apply sum_le_sum
      intro a _
      dsimp only
      split
      next h =>
        rw [card_powerset]
        exact pow_le_pow_right₀ (by decide) (h.trans (capacity_le n t))
      · exact Nat.one_le_pow _ _ (by decide)
    _ = Fintype.card (Row (small n t)) * 2 ^ (2 * cutoff n) := by simp
    _ ≤ 4 ^ cutoff n * 2 ^ (2 * cutoff n) := Nat.mul_le_mul_right _ (rows_le n t)
    _ = 2 ^ (4 * cutoff n) := by
      rw [show (4 : ℕ) ^ cutoff n = 2 ^ (2 * cutoff n) from (pow_mul 2 2 _).symm,
        ← pow_add, show 2 * cutoff n + 2 * cutoff n = 4 * cutoff n by omega]

/-- Chebyshev gives an explicit exponent of order at most n / √log n. -/
lemma exponent_estimate :
    ∀ᶠ n : ℕ in atTop, (4 : ℝ) * cutoff n ≤
      4 + 4 * (n : ℝ) * Real.sqrt ((Real.log 4 + 1) / Real.log n) := by
  filter_upwards [tendsto_natCast_atTop_atTop.eventually
    (Chebyshev.eventually_primeCounting_le (by norm_num : (0 : ℝ) < 1)),
    eventually_ge_atTop 2] with n h hn
  rw [Nat.floor_natCast] at h
  have hn' : 1 < (n : ℝ) := by exact_mod_cast hn
  have hlog := Real.log_pos hn'
  have hs : ((Nat.sqrt (n * n.primeCounting) : ℕ) : ℝ) ^ 2 ≤
      (n : ℝ) ^ 2 * ((Real.log 4 + 1) / Real.log n) := by
    calc
      _ ≤ (n : ℝ) * n.primeCounting := by exact_mod_cast Nat.sqrt_le' (n * n.primeCounting)
      _ ≤ (n : ℝ) * ((Real.log 4 + 1) * n / Real.log n) :=
        mul_le_mul_of_nonneg_left h (by positivity)
      _ = _ := by ring
  have he : ((Nat.sqrt (n * n.primeCounting) : ℕ) : ℝ) ≤
      (n : ℝ) * Real.sqrt ((Real.log 4 + 1) / Real.log n) := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    exact hs
  unfold cutoff
  push_cast
  linarith

theorem subexponential :
    (fun n : ℕ => (4 : ℝ) * cutoff n) =o[atTop] (fun n : ℕ => (n : ℝ)) := by
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  have hlim : Tendsto (fun n : ℕ => Real.sqrt ((Real.log 4 + 1) / Real.log n))
      atTop (nhds 0) := by
    simpa using (tendsto_const_nhds.div_atTop
      (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ)))
      (a := Real.log 4 + 1)).sqrt
  filter_upwards [exponent_estimate, hlim.eventually (gt_mem_nhds (show 0 < c / 8 by positivity)),
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (8 / c))]
    with n hb hs hn
  simp only [Real.norm_eq_abs, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 4 * cutoff n),
    Nat.abs_cast]
  have hcn : 8 ≤ (n : ℝ) * c := (div_le_iff₀ hc).mp hn
  nlinarith [mul_le_mul_of_nonneg_left hs.le (Nat.cast_nonneg n : (0 : ℝ) ≤ n)]

end WindowSieve

noncomputable def OMA.answer (n : ℕ) : ℝ :=
  Real.log (WindowSieve.index n) / Real.log n

theorem OMA.solution : Erdos688.erdos_688.parts.i.answer = OMA.answer →
    type_of% @Erdos688.erdos_688.parts.i := by
  intro h
  rw [h]
  apply Filter.EventuallyEq.isTheta
  filter_upwards [eventually_gt_atTop 1] with n hn
  exact WindowSieve.exact_formula hn
