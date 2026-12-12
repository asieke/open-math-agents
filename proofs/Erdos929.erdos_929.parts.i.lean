import FormalConjectures.ErdosProblems.«929»

/-!
# Run densities, a subexponential formula and a quantitative upper bound

A site is removed when it has at least one small prime divisor.
For a cutoff x, take y = min(x, floor(sqrt k) + 2). For each residue w modulo the
primorial of y, let V be the sites left after removing the multiples of the
primes through y. Use the polynomial

  ∑_{T ⊆ V} t^|T| ∏_{y < p ≤ x} (p − number of classes hit by T modulo p).

Here and below p ranges over primes. The product counts choices that miss every
site of T. The polynomial therefore gives the entire distribution of the number
of missed sites, with variable 1+t. Summing its value at −1 over w gives
the number of successful residues in one period. This proves an exact density
formula. Summing integer zero indicators recovers S(k) itself for every k.

The total number of summands for all cutoffs through k is at most
2^floor(34 k / log k) for k ≥ 2, hence subexponential in k. This counts the
terms of the formula, with one test for a row with no primes left. It uses
a uniform Selberg sieve in translated intervals. In particular the full
primorial period at each cutoff need never be traversed.

We also prove, for all sufficiently large k,

  S(k) ≤ 4096 k (log log k)² / (log k log log log k).

The analytic part follows the classical Erdős–Rankin construction. Use
the middle primes at residue zero, average over the smallest primes, and
allocate one large prime per surviving site. Rankin's trick and an elementary
logarithmic prime sum handle the smooth exceptions. For background see
Maynard, Large gaps between primes (2016). Stronger covering bounds are
known from Ford, Green, Konyagin, Maynard and Tao, Long gaps between primes
(2018). We make no claim to an elementary asymptotic equivalent or to the
near-linear lower bound in part (ii).

The periodic error argument adapts the merged proof by @GMoney4362,
following the earlier versions by Vestige, Witek-ops and SulkBash.
The interval weights are credited below.
-/

section

/-
# Subset inversion for occupied residues
-/

open Finset Nat

namespace RunSieve

abbrev Sites := Finset ℕ

/-- The shift residue which removes a given site. -/
def residue (p i : ℕ) := (p - i%p)%p

lemma residue_iff {p i n : ℕ} (hp : 0 < p) : n%p = residue p i ↔ p ∣ n+i := by
  have h : p ∣ (p - i%p) + i := by
    have hd : p ∣ p - i%p + i%p := by rw [Nat.sub_add_cancel (mod_lt i hp).le]
    exact ((mod_modEq i p).add_left (p-i%p)).dvd_iff (dvd_refl p) |>.mp hd
  have he := Nat.modEq_zero_iff_dvd.mpr h
  change n ≡ p - i%p [MOD p] ↔ _
  exact ⟨fun hn => Nat.modEq_zero_iff_dvd.mp ((hn.add_right i).trans he),
    fun hn => Nat.ModEq.add_right_cancel (Nat.ModEq.refl i)
      ((Nat.modEq_zero_iff_dvd.mpr hn).trans he.symm)⟩

/-- Each prime contributes a number of independent choices. -/
def freeCount (P T : Sites) : ℕ := ∏ p ∈ P, (p - (T.image (residue p)).card)

def polynomial (P V : Sites) (t : ℤ) : ℤ :=
  ∑ T ∈ V.powerset, t ^ T.card * freeCount P T

def vectors (P : Sites) : Finset (P → ℕ) := Fintype.piFinset fun p : P => range p.val

def missed (P V : Sites) (a : P → ℕ) : Sites :=
  V.filter fun i => ∀ p : P, a p ≠ residue p.val i

lemma vectors_card (P : Sites) : (vectors P).card = ∏ p ∈ P, p := by
  rw [vectors, Fintype.card_piFinset]
  simpa only [card_range,attach_eq_univ] using P.prod_attach (fun p => p)

lemma free_card {P V T : Sites} (hP : ∀ p ∈ P, 0 < p) (ht : T ⊆ V) :
    ((vectors P).filter fun a => T ⊆ missed P V a).card = freeCount P T := by
  let F (p : P) := range p.val \ T.image (residue p.val)
  have he : ((vectors P).filter fun a => T ⊆ missed P V a) = Fintype.piFinset F := by
    ext a
    simp only [mem_filter,vectors,Fintype.mem_piFinset,F,mem_sdiff,mem_image]
    constructor
    · rintro ⟨ha,hb⟩ p
      refine ⟨ha p,?_⟩
      rintro ⟨i,hi,he⟩
      exact (mem_filter.mp (hb hi)).2 p he.symm
    · intro h
      refine ⟨fun p => (h p).1, fun i hi => mem_filter.mpr ⟨ht hi,?_⟩⟩
      exact fun p he => (h p).2 ⟨i,hi,he.symm⟩
  have hs (p : P) : T.image (residue p.val) ⊆ range p.val := by
    intro j hj
    obtain ⟨i,_,rfl⟩ := mem_image.mp hj
    exact mem_range.mpr (Nat.mod_lt _ (hP _ p.property))
  rw [he,Fintype.card_piFinset,freeCount,← prod_attach P, attach_eq_univ]
  exact prod_congr rfl fun p _ => by dsimp only [F]; rw [card_sdiff_of_subset (hs p),card_range]

/-- Evaluating at t counts the shifts with a weight (1+t) for each missed site. -/
theorem transform {P : Sites} (hP : ∀ p ∈ P, 0 < p) (V : Sites) (t : ℤ) :
    polynomial P V t = ∑ a ∈ vectors P, (1+t) ^ (missed P V a).card := by
  unfold polynomial
  calc
    _ = ∑ T ∈ V.powerset, ∑ a ∈ vectors P, if T ⊆ missed P V a then t ^ T.card else 0 := by
      refine sum_congr rfl fun T hT => ?_
      rw [← sum_filter, sum_const, nsmul_eq_mul, free_card hP (mem_powerset.mp hT),mul_comm]
    _ = _ := by
      rw [sum_comm]
      refine sum_congr rfl fun a _ => ?_
      have hs : (V.powerset.filter fun T => T ⊆ missed P V a) = (missed P V a).powerset := by
        ext T
        simp only [mem_filter,mem_powerset]
        exact and_iff_right_of_imp (fun h => h.trans (filter_subset _ V))
      rw [← sum_filter,hs, ← prod_const]
      simpa only [prod_const] using
        (prod_one_add (f := fun _ : ℕ => t) (missed P V a)).symm

/-- An empty remaining prime set is evaluated in constant time. -/
def countRows (P V : Sites) : ℕ :=
  if P = ∅ then (if V = ∅ then 1 else 0) else (polynomial P V (-1)).toNat

lemma countRows_eq {P : Sites} (hP : ∀ p ∈ P, 0 < p) (V : Sites) :
    countRows P V = ((vectors P).filter fun a => missed P V a = ∅).card := by
  unfold countRows
  split
  next h =>
    subst P
    have he : ∀ a, missed ∅ V a = V := by
      intro a
      ext i
      simp [missed]
    split
    next hv => simp only [he]; simp [hv,vectors_card]
    next hv => simp [he,hv]
  next =>
    rw [transform hP]
    have h : ∀ a, (1 + (-1 : ℤ)) ^ (missed P V a).card =
        if missed P V a = ∅ then (1:ℤ) else 0 := by
      intro a
      by_cases he : missed P V a = ∅
      · simp [he]
      · simp [he, zero_pow (show (missed P V a).card ≠ 0 from mt card_eq_zero.mp he)]
    simp only [h, sum_boole, Int.toNat_natCast]

end RunSieve

end

section

/- Grouping the small primes into one cyclic shift. -/
open Finset Nat
namespace RunSieve

def large (x y : ℕ) : Sites := primesLE x \ primesLE y

def splitResidues (x y n : ℕ) : ℕ × (large x y → ℕ) :=
  (n % primorial y, fun p => n % p.val)

lemma large_prime {x y : ℕ} {p : ℕ} (hp : p ∈ large x y) : p.Prime :=
  (mem_primesLE.mp (mem_sdiff.mp hp).1).2

lemma split_injective (x y : ℕ) : Set.InjOn (splitResidues x y) ↑(range (primorial x)) := by
  intro i hi j hj he
  have h (p : ℕ) (hp : p ∈ primesLE x) : i ≡ j [MOD p] := by
    by_cases hy : p ∈ primesLE y
    · exact Nat.ModEq.of_dvd (((mem_primesLE.mp hy).2.dvd_primorial_iff).mpr
        (mem_primesLE.mp hy).1) (congrArg Prod.fst he)
    · exact congrFun (congrArg Prod.snd he) ⟨p,mem_sdiff.mpr ⟨hp,hy⟩⟩
  have hl (a b : ℕ) (hb : b < primorial x) (hlt : a < b)
      (hd : ∀ p ∈ primesLE x, a ≡ b [MOD p]) : False := by
    have hu : primesLE x ⊆ (b-a).primeFactors := fun p hp =>
      mem_primeFactors.mpr ⟨(mem_primesLE.mp hp).2, (hd p hp).dvd', by omega⟩
    have hdiv : primorial x ∣ b-a := (prod_dvd_prod_of_subset _ _ _ hu).trans
      (Nat.prod_primeFactors_dvd (b-a))
    have := Nat.le_of_dvd (show 0 < b-a by omega) hdiv
    omega
  rcases lt_trichotomy i j with hlt|hij|hlt
  · exact (hl i j (mem_range.mp hj) hlt h).elim
  · exact hij
  · exact (hl j i (mem_range.mp hi) hlt fun p hp => (h p hp).symm).elim

lemma split_image {x y : ℕ} (hy : y ≤ x) :
    (range (primorial x)).image (splitResidues x y) =
      range (primorial y) ×ˢ vectors (large x y) := by
  apply eq_of_subset_of_card_le
  · intro t ht
    obtain ⟨n,_,rfl⟩ := mem_image.mp ht
    exact mem_product.mpr ⟨mem_range.mpr (Nat.mod_lt _ (primorial_pos _)),
      Fintype.mem_piFinset.mpr fun p => mem_range.mpr (Nat.mod_lt _ (large_prime p.property).pos)⟩
  · rw [Finset.card_image_of_injOn (split_injective ..),card_range,card_product,card_range,
      vectors_card,mul_comm,large,primorial_eq_prod_primesLE,primorial_eq_prod_primesLE,
      prod_sdiff (Nat.primesLE_mono hy)]

def sifted (k y w : ℕ) : Sites :=
  (Icc 1 k).filter fun i => ∀ p ∈ primesLE y, ¬p ∣ w+i

def rest (x y k : ℕ) (a : ℕ × (large x y → ℕ)) : Sites :=
  missed (large x y) (sifted k y a.1) a.2

lemma rest_eq {x y : ℕ} (hy : y ≤ x) (k n : ℕ) :
    rest x y k (splitResidues x y n) = sifted k x n := by
  apply Finset.ext
  intro i
  rw [rest,missed,Finset.mem_filter,sifted,Finset.mem_filter,sifted,Finset.mem_filter]
  dsimp only [splitResidues]
  have he (p : ℕ) (hp : p ∈ primesLE y) : p ∣ n % primorial y + i ↔ p ∣ n+i :=
    ((Nat.mod_modEq n (primorial y)).add_right i).dvd_iff
      (((mem_primesLE.mp hp).2.dvd_primorial_iff).mpr (mem_primesLE.mp hp).1)
  constructor
  · rintro ⟨⟨hi,ha⟩,hb⟩
    refine ⟨hi,fun p hp hd => ?_⟩
    by_cases h : p ∈ primesLE y
    · exact ha p h ((he p h).mpr hd)
    · exact hb ⟨p,mem_sdiff.mpr ⟨hp,h⟩⟩ ((residue_iff (mem_primesLE.mp hp).2.pos).mpr hd)
  · rintro ⟨hi,ha⟩
    exact ⟨⟨hi,fun p hp hd => ha p (primesLE_mono hy hp) ((he p hp).mp hd)⟩,
      fun p he => ha p.val (mem_sdiff.mp p.property).1
        ((residue_iff (large_prime p.property).pos).mp he)⟩

lemma all_iff {x k n : ℕ} :
    Erdos929.AllHaveSmallPrimeFactor x k n ↔ sifted k x n = ∅ := by
  constructor
  · intro ha
    apply eq_empty_iff_forall_notMem.mpr
    intro i hi
    obtain ⟨hi,h⟩ := mem_filter.mp hi
    obtain ⟨p,hp,hl,hd⟩ := ha i hi
    exact h p (mem_primesLE.mpr ⟨hl,hp⟩) hd
  · intro he i hi
    have hn : i ∉ sifted k x n := by simp [he]
    by_contra hm
    exact hn (mem_filter.mpr ⟨hi,fun p hp hd =>
      hm ⟨p,(mem_primesLE.mp hp).2,(mem_primesLE.mp hp).1,hd⟩⟩)

def spectrum (k x y : ℕ) : ℕ :=
  ∑ w ∈ range (primorial y), countRows (large x y) (sifted k y w)

lemma spectrum_count {x y : ℕ} (hy : y ≤ x) (k : ℕ) :
    spectrum k x y = ((range (primorial x)).filter fun n => sifted k x n = ∅).card := by
  let s := range (primorial x)
  let f := splitResidues x y
  let g (a : ℕ × (large x y → ℕ)) := if rest x y k a = ∅ then 1 else 0
  have he : spectrum k x y = ∑ a ∈ s.image f, g a := by
    rw [show s.image f = _ from split_image hy,sum_product]
    refine sum_congr rfl fun w _ => ?_
    rw [countRows_eq (fun p hp => (large_prime hp).pos)]
    exact (sum_boole (R := ℕ) (fun a => missed (large x y) (sifted k y w) a = ∅)
      (vectors (large x y))).symm
  rw [he,sum_image (split_injective x y)]
  simp only [g,rest_eq hy,sum_boole,Nat.cast_id]

end RunSieve

end

section

/- The density and the least cutoff. -/
open Finset Nat Filter
namespace RunSieve

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4669dde67fc63e1c1ae76325e54f72e71f049b96/proofs/Erdos929.erdos_929.variants.trivial_upper.lean#L9-L44 (via LTS Wiki)
lemma periodic_density {D : ℕ} (hD : 0 < D) (p : ℕ → Prop) [DecidablePred p]
    (per : ∀ n, p (D+n) = p n) :
    {n | p n}.HasDensity ((count p D : ℝ) / D) := by
  set c := (count p D : ℝ) / D
  have hDc : (D : ℝ) * c = count p D := mul_div_cancel₀ _ (by positivity)
  clear_value c
  set e := fun n : ℕ => (count p n : ℝ) - n * c
  have he : Function.Periodic e D := fun n => by
    simp only [e, add_comm n, count_add, per]; push_cast; linear_combination -hDc
  obtain ⟨B, hB⟩ := ((Set.finite_Iio D).image (fun n => |e n|)).bddAbove
  have hb (n) : |e n| ≤ B := by
    rw [← he.map_mod_nat]
    exact hB ⟨_, mod_lt n (by omega), rfl⟩
  rw [Set.HasDensity, ← add_zero c]
  refine (tendsto_const_nhds.add (squeeze_zero_norm (f := fun n : ℕ => e n / n)
    (fun n => by simpa [abs_div] using div_le_div_of_nonneg_right (hb n) n.cast_nonneg)
    (tendsto_const_div_atTop_nhds_zero_nat _))).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  rw [Set.partialDensity, Set.inter_univ, Set.univ_inter, Set.ncard_Iio_nat,
    show {m | p m} ∩ Set.Iio n = ↑((Finset.range n).filter p) by ext; simp [and_comm],
    Set.ncard_coe_finset, ← count_eq_card_filter_range]
  field_simp
  simp only [e]; ring

lemma periodic_sifted (x k n : ℕ) :
    sifted k x (primorial x + n) = sifted k x n := by
  ext i
  rw [sifted,Finset.mem_filter,sifted,Finset.mem_filter]
  refine and_congr_right fun _ => forall₂_congr fun p hp => ?_
  have hd := (mem_primesLE.mp hp).2.dvd_primorial_iff.mpr (mem_primesLE.mp hp).1
  rw [add_assoc,Nat.dvd_add_right hd]

theorem exact_density {x y : ℕ} (hy : y ≤ x) (k : ℕ) :
    {n | Erdos929.AllHaveSmallPrimeFactor x k n}.HasDensity
      ((spectrum k x y : ℝ) / primorial x) := by
  simp only [all_iff,spectrum_count hy]
  rw [← count_eq_card_filter_range]
  exact periodic_density (primorial_pos x) _ fun n => by rw [periodic_sifted]

lemma positive_iff {x y : ℕ} (hy : y ≤ x) (k : ℕ) :
    {n | Erdos929.AllHaveSmallPrimeFactor x k n}.HasPosDensity ↔ 0 < spectrum k x y := by
  have h := exact_density hy k
  have hp : 0 < (primorial x : ℝ) := by exact_mod_cast primorial_pos x
  constructor
  · rintro ⟨d,hd,hl⟩
    have he : d = (spectrum k x y : ℝ) / primorial x := tendsto_nhds_unique hl h
    rw [he] at hd
    exact Nat.cast_pos.mp ((div_pos_iff_of_pos_right hp).mp hd)
  · intro hn
    exact ⟨_,div_pos (by exact_mod_cast hn) hp, h⟩

lemma admissible_iff {x k : ℕ} :
    {n | Erdos929.AllHaveSmallPrimeFactor x k n}.HasPosDensity ↔
      ∃ n, Erdos929.AllHaveSmallPrimeFactor x k n := by
  rw [positive_iff (le_refl x),spectrum_count (le_refl x),Finset.card_pos]
  constructor
  · rintro ⟨n,hn⟩
    exact ⟨n,all_iff.mpr (mem_filter.mp hn).2⟩
  · rintro ⟨n,hn⟩
    have per : Function.Periodic (sifted k x) (primorial x) :=
      fun n => by rw [add_comm]; exact periodic_sifted x k n
    exact ⟨n % primorial x,mem_filter.mpr ⟨mem_range.mpr (mod_lt _ (primorial_pos _)),
      (per.map_mod_nat n).trans (all_iff.mp hn)⟩⟩

lemma upper_simple (k : ℕ) : Erdos929.AllHaveSmallPrimeFactor (k+1) k 1 := by
  intro i hi
  obtain ⟨h1,h2⟩ := mem_Icc.mp hi
  exact ⟨_,minFac_prime (by omega), (minFac_le (by omega)).trans (by omega),minFac_dvd _⟩

lemma threshold {x y : ℕ} (hy : y ≤ x) (k : ℕ) :
    0 < spectrum k x y ↔ Erdos929.S k ≤ x := by
  rw [← positive_iff hy]
  constructor
  · exact fun h => Nat.sInf_le h
  · intro h
    have hm : {n | Erdos929.AllHaveSmallPrimeFactor (Erdos929.S k) k n}.HasPosDensity :=
      Nat.sInf_mem (s := {m | {n | Erdos929.AllHaveSmallPrimeFactor m k n}.HasPosDensity})
        ⟨k+1,admissible_iff.mpr ⟨1,upper_simple k⟩⟩
    obtain ⟨n,hn⟩ := admissible_iff.mp hm
    refine admissible_iff.mpr ⟨n,?_⟩
    intro i hi
    obtain ⟨p,hp,hq,hd⟩ := hn i hi
    exact ⟨p,hp,hq.trans h,hd⟩

def level (k : ℕ) := Nat.sqrt k + 2

def estimate (k : ℕ) : ℕ := ∑ x ∈ range (k+1), 1 / (1 + spectrum k x (min x (level k)))

theorem estimate_eq (k : ℕ) : estimate k = Erdos929.S k := by
  have hs : Erdos929.S k ≤ k+1 :=
    Nat.sInf_le (admissible_iff.mpr ⟨1,upper_simple k⟩)
  have hx (x : ℕ) : 1 / (1 + spectrum k x (min x (level k))) =
      if x < Erdos929.S k then (1:ℕ) else 0 := by
    have hh := threshold (min_le_left x (level k)) k
    split
    · have hz : spectrum k x (min x (level k)) = 0 := by omega
      simp [hz]
    · exact Nat.div_eq_of_lt (by omega)
  have he : (range (k+1)).filter (· < Erdos929.S k) = range (Erdos929.S k) := by
    ext x
    simp only [mem_filter,mem_range]
    omega
  simp only [estimate,hx,sum_boole,Nat.cast_id,he,card_range]

end RunSieve

end

section

/-
The Selberg weights below are from @MattGaiser's interval upper bound.
The same majorant applies to all sifted sites, including composite integers.
-/
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4669dde67fc63e1c1ae76325e54f72e71f049b96/proofs/oeis-a047972.lean#L10-L529 (via LTS Wiki)
section

open Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius

namespace RunSieve.Bound

noncomputable def G (z : ℕ) : ℝ :=
  ∑ d ∈ Icc 1 z, ((μ d : ℤ) : ℝ)^2 / (d.totient : ℝ)

theorem G_pos {z : ℕ} (hz : 1 ≤ z) : 0 < G z := by
  unfold G
  have h1 : 1 ∈ Icc 1 z := mem_Icc.mpr ⟨le_rfl, hz⟩
  have h1' : ((((μ 1 : ℤ) : ℝ)^2 / ((1 : ℕ).totient : ℝ))) = 1 := by simp
  have h := single_le_sum (f := fun d : ℕ => ((μ d : ℤ) : ℝ)^2 / (d.totient : ℝ))
    (fun d _ => by positivity) h1
  linarith

private theorem squarefree_times_square (n : ℕ) (hn : 0 < n) :
    ∃ a b : ℕ, Squarefree a ∧ 0 < b ∧ n = a * b ^ 2 := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases hs : Squarefree n
    · exact ⟨n, 1, hs, by decide, by simp⟩
    rw [Nat.squarefree_iff_prime_squarefree] at hs
    push Not at hs
    obtain ⟨p, hp, m, hm⟩ := hs
    have hmpos : 0 < m := by
      by_contra! hz
      have hm0 : m = 0 := by omega
      simp [hm0] at hm
      omega
    have hmn : m < n := by
      have hp2 : 1 < p * p := by nlinarith [hp.two_le]
      rw [hm]
      nlinarith
    obtain ⟨a, b, ha, hb, hr⟩ := ih m hmn hmpos
    refine ⟨a, p * b, ha, Nat.mul_pos hp.pos hb, ?_⟩
    rw [hm, hr]
    ring

private theorem reciprocal_square_sum_range (k : ℕ) (hk : 1 ≤ k) :
    ∑ i ∈ range k, 1 / (((i + 1 : ℕ) : ℝ) ^ 2) ≤ 2 - 1 / (k : ℝ) := by
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases hz : k = 0
    · subst k
      norm_num
    have hk1 : 1 ≤ k := by omega
    have hp : 0 < (k : ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero hz)
    have hterm : 1 / (((k + 1 : ℕ) : ℝ)^2) ≤ 1 / (k : ℝ) - 1 / (((k + 1 : ℕ) : ℝ)) := by
      push_cast
      have hp1 : 0 < (k : ℝ) + 1 := by positivity
      field_simp [hp, hp1]
      nlinarith
    rw [sum_range_succ]
    have hi := ih hk1
    change _ ≤ 2 - 1 / (((k + 1 : ℕ) : ℝ))
    linarith

private theorem sum_Icc_one_eq_shift {α : Type*} [AddCommMonoid α] (f : ℕ → α) (n : ℕ) :
    ∑ a ∈ Icc 1 n, f a = ∑ i ∈ range n, f (i + 1) := by
  have hx : Icc 1 n = Ico 1 (n + 1) := by ext a; simp
  rw [hx, sum_Ico_eq_sum_range]
  simp [Nat.add_comm 1]

private theorem reciprocal_square_sum (z : ℕ) :
    ∑ b ∈ Icc 1 z, 1 / ((b : ℝ)^2) ≤ 2 := by
  rcases Nat.eq_zero_or_pos z with rfl | hz
  · simp
  rw [sum_Icc_one_eq_shift]
  exact (reciprocal_square_sum_range z hz).trans (sub_le_self _ (by positivity))

private theorem harmonic_le_squarefree_product (z : ℕ) :
    ∑ n ∈ Icc 1 z, 1 / (n : ℝ) ≤
      (∑ a ∈ (Icc 1 z).filter Squarefree, 1 / (a : ℝ)) *
        (∑ b ∈ Icc 1 z, 1 / ((b : ℝ) ^ 2)) := by
  classical
  let S := Icc 1 z
  let T := S.filter Squarefree
  have hx (n : {n // n ∈ S}) : ∃ a b : ℕ,
      Squarefree a ∧ 0 < b ∧ n.val = a * b ^ 2 :=
    squarefree_times_square n.val (mem_Icc.mp n.2).1
  choose a b ha hb heq using hx
  let F (n : {n // n ∈ S}) := (a n, b n)
  let W (r : ℕ × ℕ) : ℝ := 1 / (r.1 : ℝ) * (1 / ((r.2 : ℝ)^2))
  have hF : Function.Injective F := by
    intro u v h
    apply Subtype.ext
    rw [heq u, heq v, show a u = a v from congrArg Prod.fst h,
      show b u = b v from congrArg Prod.snd h]
  have hmap : S.attach.image F ⊆ T ×ˢ S := by
    intro r hr
    obtain ⟨n, _, rfl⟩ := mem_image.mp hr
    have ha0 : 0 < a n := Nat.pos_of_ne_zero (ha n).ne_zero
    have hnz := (mem_Icc.mp n.2).2
    have hpow : 0 < b n ^ 2 := pow_pos (hb n) _
    have hal : a n ≤ n.val := by
      rw [heq n]
      exact Nat.le_mul_of_pos_right _ hpow
    have hbl : b n ≤ n.val := by
      rw [heq n, pow_two]
      exact (Nat.le_mul_of_pos_right _ (hb n)).trans (Nat.le_mul_of_pos_left _ ha0)
    exact mem_product.mpr ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨ha0, hal.trans hnz⟩, ha n⟩,
      mem_Icc.mpr ⟨hb n, hbl.trans hnz⟩⟩
  have hsum : (∑ n ∈ S.attach, W (F n)) = ∑ n ∈ S, 1 / (n : ℝ) := by
    rw [← sum_attach S (fun n : ℕ => 1 / (n : ℝ))]
    apply sum_congr rfl
    intro n _
    have hn : (n.val : ℝ) = (a n : ℝ) * (b n : ℝ) ^ 2 := by exact_mod_cast heq n
    dsimp [W, F]
    rw [hn, one_div_mul_one_div]
  calc
    ∑ n ∈ S, 1 / (n : ℝ) = ∑ n ∈ S.attach, W (F n) := hsum.symm
    _ = ∑ r ∈ S.attach.image F, W r := (sum_image (hF.injOn)).symm
    _ ≤ ∑ r ∈ T ×ˢ S, W r := sum_le_sum_of_subset_of_nonneg hmap (fun _ _ _ => by dsimp [W]; positivity)
    _ = _ := by
      dsimp [T, S]
      rw [sum_product, sum_mul]
      simp only [W, ← mul_sum]

/-- The Selberg denominator is at least half the logarithm of the truncation point. -/
theorem log_le_two_G (z : ℕ) : Real.log ((z : ℝ) + 1) ≤ 2 * G z := by
  classical
  have hflat : (harmonic z : ℝ) = ∑ n ∈ Icc 1 z, (1 : ℝ) / (n : ℝ) := by
    rw [sum_Icc_one_eq_shift]
    simp [harmonic, Rat.cast_sum, one_div]
  have hsf : (∑ a ∈ (Icc 1 z).filter Squarefree, 1 / (a : ℝ)) ≤ G z := by
    rw [G, ← sum_filter_add_sum_filter_not (s := Icc 1 z) (p := Squarefree)]
    apply (sum_le_sum (fun a ha => ?_)).trans (le_add_of_nonneg_right (sum_nonneg fun _ _ => by positivity))
    have hSq := (mem_filter.mp ha).2
    have hAa : 0 < (a.totient : ℝ) := by
      exact_mod_cast Nat.totient_pos.mpr (Nat.pos_of_ne_zero hSq.ne_zero)
    have hμ : (((μ a : ℤ) : ℝ)^2) = 1 := by exact_mod_cast moebius_sq_eq_one_of_squarefree hSq
    rw [hμ]
    exact div_le_div_of_nonneg_left zero_le_one hAa (by exact_mod_cast a.totient_le)
  calc
    Real.log ((z : ℝ) + 1) ≤ (harmonic z : ℝ) := by simpa using log_add_one_le_harmonic z
    _ = _ := hflat
    _ ≤ _ := harmonic_le_squarefree_product z
    _ ≤ _ := by
      rw [mul_comm (2 : ℝ)]
      exact mul_le_mul hsf (reciprocal_square_sum z) (sum_nonneg fun _ _ => by positivity)
        (sum_nonneg fun _ _ => by positivity)

end RunSieve.Bound

end

section

open Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius ArithmeticFunction.zeta

namespace RunSieve.Bound

private theorem real_moebius_divisor_sum (n : ℕ) :
    ∑ d ∈ n.divisors, ((μ d : ℤ) : ℝ) = if n = 1 then 1 else 0 := by
  have h := congrArg (fun f : ArithmeticFunction ℤ => f n) moebius_mul_coe_zeta
  change (μ * ζ : ArithmeticFunction ℤ) n = (1 : ArithmeticFunction ℤ) n at h
  rw [coe_mul_zeta_apply, one_apply] at h
  exact_mod_cast h

private theorem moebius_between {z l t : ℕ} (hl : 0 < l) (ht : t ∈ Icc 1 z) :
    ∑ d ∈ (Icc 1 z).filter (fun d => l ∣ d ∧ d ∣ t), ((μ (t / d) : ℤ) : ℝ) =
      if l = t then 1 else 0 := by
  classical
  have ht0 : 0 < t := (mem_Icc.mp ht).1
  by_cases hlt : l ∣ t
  · obtain ⟨m, hm⟩ := hlt
    have hm0 : 0 < m := by
      rw [hm] at ht0
      exact Nat.pos_of_mul_pos_left ht0
    have hset : (Icc 1 z).filter (fun d => l ∣ d ∧ d ∣ t) = m.divisors.image (fun a => l * a) := by
      ext d
      constructor
      · intro hd
        obtain ⟨_, hld, hdt⟩ := mem_filter.mp hd
        obtain ⟨a, rfl⟩ := hld
        rw [hm] at hdt
        exact mem_image.mpr ⟨a, Nat.mem_divisors.mpr
          ⟨Nat.dvd_of_mul_dvd_mul_left hl hdt, hm0.ne'⟩, rfl⟩
      · rintro hd
        obtain ⟨a, ha, rfl⟩ := mem_image.mp hd
        have ha0 : 0 < a := Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp ha).1 hm0
        have hdiv : l * a ∣ t := by rw [hm]; exact Nat.mul_dvd_mul_left l (Nat.mem_divisors.mp ha).1
        exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.mul_pos hl ha0, (Nat.le_of_dvd ht0 hdiv).trans (mem_Icc.mp ht).2⟩,
          dvd_mul_right _ _, hdiv⟩
    rw [hset, sum_image (mul_right_injective₀ hl.ne').injOn]
    simp_rw [hm, Nat.mul_div_mul_left _ _ hl]
    rw [Nat.sum_div_divisors m (fun i => ((μ i : ℤ) : ℝ)), real_moebius_divisor_sum]
    have heq : l = l * m ↔ m = 1 := by
      constructor
      · intro h
        exact Nat.eq_of_mul_eq_mul_left hl (by simpa using h.symm)
      · rintro rfl
        simp
    simp [heq]
  · have hempty : (Icc 1 z).filter (fun d => l ∣ d ∧ d ∣ t) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro d hd
      exact hlt ((mem_filter.mp hd).2.1.trans (mem_filter.mp hd).2.2)
    have hne : l ≠ t := fun e => hlt (e ▸ dvd_refl l)
    simp [hempty, hne]

private noncomputable def target (z d : ℕ) : ℝ :=
  ((μ d : ℤ) : ℝ) / ((d.totient : ℝ) * G z)

private noncomputable def coefficient (z d : ℕ) : ℝ :=
  ∑ t ∈ (Icc 1 z).filter (d ∣ ·), ((μ (t / d) : ℤ) : ℝ) * target z t

/-- Real Selberg weights, normalized by the value at 1. Only weights at indices up to `z`
are used below. -/
noncomputable def weight (z d : ℕ) : ℝ := (d : ℝ) * coefficient z d

private theorem coefficient_identity {z l : ℕ} (hl : l ∈ Icc 1 z) :
    ∑ d ∈ (Icc 1 z).filter (l ∣ ·), coefficient z d = target z l := by
  classical
  let S := Icc 1 z
  calc
    ∑ d ∈ S.filter (l ∣ ·), coefficient z d =
        ∑ d ∈ S, ∑ t ∈ S, if l ∣ d ∧ d ∣ t then ((μ (t / d) : ℤ) : ℝ) * target z t else 0 := by
      rw [sum_filter]
      apply sum_congr rfl
      intro d _
      by_cases hd : l ∣ d <;> simp [S, coefficient, hd, sum_filter]
    _ = ∑ t ∈ S, ∑ d ∈ S, if l ∣ d ∧ d ∣ t then ((μ (t / d) : ℤ) : ℝ) * target z t else 0 :=
      sum_comm
    _ =
        ∑ t ∈ S, (if l = t then target z t else 0) := by
      apply sum_congr rfl
      intro t ht
      rw [← sum_filter, ← sum_mul, moebius_between (mem_Icc.mp hl).1 ht]
      split_ifs <;> simp
    _ = target z l := by simp [S, hl]

private theorem real_abs_moebius_le_one (d : ℕ) : |((μ d : ℤ) : ℝ)| ≤ 1 := by
  exact_mod_cast abs_moebius_le_one (n := d)

private theorem real_abs_moebius_eq_sq (d : ℕ) :
    |((μ d : ℤ) : ℝ)| = ((μ d : ℤ) : ℝ)^2 := by
  by_cases hd : Squarefree d
  · have h₁ : |((μ d : ℤ) : ℝ)| = 1 := by exact_mod_cast abs_moebius_eq_one_of_squarefree hd
    have h₂ : ((μ d : ℤ) : ℝ)^2 = 1 := by exact_mod_cast moebius_sq_eq_one_of_squarefree hd
    exact h₁.trans h₂.symm
  · simp [moebius_eq_zero_of_not_squarefree hd]

theorem weight_one {z : ℕ} (hz : 1 ≤ z) : weight z 1 = 1 := by
  unfold weight coefficient target
  rw [Nat.cast_one, one_mul]
  simp only [one_dvd, filter_true]
  simp only [Nat.div_one]
  simp_rw [← mul_div_assoc, ← pow_two, div_mul_eq_div_div]
  rw [← sum_div, ← G, div_self (G_pos hz).ne']

theorem abs_weight_le {z : ℕ} (hz : 1 ≤ z) (d : ℕ) : |weight z d| ≤ (d : ℝ) := by
  have hG := G_pos hz
  have hsum : ∑ t ∈ Icc 1 z, |target z t| = 1 := by
    unfold target
    simp_rw [abs_div, abs_of_nonneg (mul_nonneg (Nat.cast_nonneg _) hG.le),
      real_abs_moebius_eq_sq, div_mul_eq_div_div]
    rw [← sum_div, ← G, div_self hG.ne']
  have hc : |coefficient z d| ≤ 1 := by
    unfold coefficient
    calc
      _ ≤ ∑ t ∈ (Icc 1 z).filter (d ∣ ·), |((μ (t / d) : ℤ) : ℝ) * target z t| :=
        abs_sum_le_sum_abs _ _
      _ ≤ ∑ t ∈ (Icc 1 z).filter (d ∣ ·), |target z t| := by
        apply sum_le_sum
        intro t _
        rw [abs_mul]
        simpa only [one_mul] using
          mul_le_mul_of_nonneg_right (real_abs_moebius_le_one (t / d)) (abs_nonneg (target z t))
      _ ≤ ∑ t ∈ Icc 1 z, |target z t| :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => abs_nonneg _)
      _ = 1 := hsum
  unfold weight
  rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg d)]
  simpa only [mul_one] using mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg d)

private theorem totient_dvd_sum {z d e : ℕ} (hd : d ∈ Icc 1 z) :
    ∑ u ∈ (Icc 1 z).filter (fun u => u ∣ d ∧ u ∣ e), (u.totient : ℝ) = (d.gcd e : ℝ) := by
  have hd0 : 0 < d := (mem_Icc.mp hd).1
  have hg : 0 < d.gcd e := Nat.gcd_pos_of_pos_left e hd0
  have hs : (Icc 1 z).filter (fun u => u ∣ d ∧ u ∣ e) = (d.gcd e).divisors := by
    ext u
    simp only [mem_filter, mem_Icc, Nat.mem_divisors, Nat.dvd_gcd_iff]
    constructor
    · rintro ⟨_, h₁, h₂⟩
      exact ⟨⟨h₁, h₂⟩, hg.ne'⟩
    · rintro ⟨⟨h₁, h₂⟩, _⟩
      exact ⟨⟨Nat.pos_of_dvd_of_pos h₁ hd0, (Nat.le_of_dvd hd0 h₁).trans (mem_Icc.mp hd).2⟩, h₁, h₂⟩
  rw [hs, ← Nat.cast_sum, Nat.sum_totient]

/-- The quadratic form from the main term of the interval sieve equals `1 / G z`. -/
theorem weight_quadratic {z : ℕ} (hz : 1 ≤ z) :
    (∑ d ∈ Icc 1 z, ∑ e ∈ Icc 1 z, weight z d * weight z e / (d.lcm e : ℝ)) = 1 / G z := by
  classical
  let S := Icc 1 z
  have hG := G_pos hz
  have hRewrite : (∑ d ∈ S, ∑ e ∈ S, weight z d * weight z e / (d.lcm e : ℝ)) =
      ∑ d ∈ S, ∑ e ∈ S, ∑ u ∈ S,
        if u ∣ d ∧ u ∣ e then (u.totient : ℝ) * (coefficient z d * coefficient z e) else 0 := by
    apply sum_congr rfl
    intro d hd
    apply sum_congr rfl
    intro e he
    have hd0 : 0 < d := (mem_Icc.mp hd).1
    have he0 : 0 < e := (mem_Icc.mp he).1
    have hlcm : d.lcm e ≠ 0 := Nat.lcm_ne_zero hd0.ne' he0.ne'
    have hgcd : (d.gcd e : ℝ) * (d.lcm e : ℝ) = (d : ℝ) * (e : ℝ) := by
      exact_mod_cast Nat.gcd_mul_lcm d e
    rw [← sum_filter, ← sum_mul, totient_dvd_sum hd]
    unfold weight
    apply (div_eq_iff (by exact_mod_cast hlcm)).mpr
    calc
      ((d : ℝ) * coefficient z d) * ((e : ℝ) * coefficient z e) =
          ((d : ℝ) * e) * (coefficient z d * coefficient z e) := by ring
      _ = _ := by rw [← hgcd]; ring
  have hSwap : (∑ d ∈ S, ∑ e ∈ S, ∑ u ∈ S,
      if u ∣ d ∧ u ∣ e then (u.totient : ℝ) * (coefficient z d * coefficient z e) else 0) =
        ∑ u ∈ S, (u.totient : ℝ) * (∑ d ∈ S.filter (u ∣ ·), coefficient z d)^2 := by
    conv_lhs =>
      enter [2, d]
      rw [sum_comm]
    rw [sum_comm]
    apply sum_congr rfl
    intro u hu
    rw [sum_filter]
    let c (d : ℕ) := if u ∣ d then coefficient z d else 0
    change _ = (u.totient : ℝ) * (∑ d ∈ S, c d)^2
    rw [pow_two, sum_mul, mul_sum]
    simp_rw [mul_sum]
    apply sum_congr rfl
    intro d _
    apply sum_congr rfl
    intro e _
    by_cases hd : u ∣ d <;> by_cases he : u ∣ e <;> simp [c, hd, he]
  rw [hRewrite, hSwap]
  have hSimplify (u : ℕ) (hu : u ∈ S) :
      (u.totient : ℝ) * (∑ d ∈ S.filter (u ∣ ·), coefficient z d)^2 =
        (((μ u : ℤ) : ℝ)^2 / (u.totient : ℝ)) / (G z)^2 := by
    rw [coefficient_identity hu]
    unfold target
    have ht : (u.totient : ℝ) ≠ 0 := by
      exact_mod_cast (Nat.totient_pos.mpr (mem_Icc.mp hu).1).ne'
    field_simp [ht, hG.ne']
  rw [sum_congr rfl hSimplify, ← sum_div]
  change G z / (G z)^2 = 1 / G z
  field_simp [hG.ne']

end RunSieve.Bound

end

section

open Finset

namespace RunSieve.Bound

theorem card_Ioc_filter_dvd (u h : ℕ) {d : ℕ} (hd : 0 < d) :
    ((Ioc u (u+h)).filter (d ∣ ·)).card = (u+h)/d - u/d := by
  have hmap : (Ioc u (u+h)).filter (d ∣ ·) =
      (Ioc (u/d) ((u+h)/d)).image (· * d) := by
    ext n
    simp only [mem_filter, mem_Ioc, mem_image]
    constructor
    · rintro ⟨⟨hu, hv⟩, hn⟩
      exact ⟨n/d, ⟨Nat.div_lt_div_of_lt_of_dvd hn hu, Nat.div_le_div_right hv⟩,
        Nat.div_mul_cancel hn⟩
    · rintro ⟨q, ⟨hu, hv⟩, rfl⟩
      exact ⟨⟨(Nat.div_lt_iff_lt_mul hd).mp hu, Nat.mul_le_of_le_div d q (u+h) hv⟩,
        ⟨q, Nat.mul_comm q d⟩⟩
  rw [hmap, card_image_of_injective _ (mul_left_injective₀ hd.ne'), Nat.card_Ioc]

private theorem quotient_approx (n : ℕ) (d : ℕ) :
    (↑(n/d) : ℝ) ≤ (n : ℝ)/d ∧ (n : ℝ)/d < (↑(n/d) : ℝ)+1 := by
  rw [← Nat.floor_div_eq_div (K := ℝ)]
  exact ⟨Nat.floor_le (by positivity), Nat.lt_floor_add_one _⟩

/-- The multiple count in a half-open interval differs from its length divided by `d` by at most one. -/
theorem multiples_error (u h : ℕ) {d : ℕ} (hd : 0 < d) :
    |(((Ioc u (u+h)).filter (d ∣ ·)).card : ℝ) - (h : ℝ)/d| ≤ 1 := by
  have hq := Nat.div_le_div_right (Nat.le_add_right u h) (c := d)
  obtain ⟨hlo₀, hhi₀⟩ := quotient_approx u d
  obtain ⟨hlo₁, hhi₁⟩ := quotient_approx (u+h) d
  rw [Nat.cast_add, add_div] at hlo₁ hhi₁
  rw [card_Ioc_filter_dvd u h hd, Nat.cast_sub hq]
  exact abs_le.mpr ⟨by linarith, by linarith⟩

end RunSieve.Bound

end

section

open Finset

namespace RunSieve.Bound

private noncomputable def divisorWeight (z n : ℕ) : ℝ :=
  ∑ d ∈ Icc 1 z, if d ∣ n then weight z d else 0


private theorem divisorWeight_sifted {z n : ℕ} (hz : 1 ≤ z)
    (hs : ∀ p ∈ Nat.primesLE z, ¬ p ∣ n) : divisorWeight z n = 1 := by
  unfold divisorWeight
  have h (d : ℕ) (hd : d ∈ Icc 1 z) : (d ∣ n) ↔ d = 1 := by
    refine ⟨fun he => ?_,by rintro rfl; exact one_dvd _⟩
    by_contra hne
    obtain ⟨hl,hu⟩ := mem_Icc.mp hd
    exact hs d.minFac (Nat.mem_primesLE.mpr
      ⟨(Nat.minFac_le hl).trans hu,Nat.minFac_prime hne⟩) ((Nat.minFac_dvd d).trans he)
  calc
    _ = ∑ d ∈ Icc 1 z, if d = 1 then weight z d else 0 := by
      apply sum_congr rfl
      intro d hd
      simp only [h d hd]
    _ = _ := by
      simp [Finset.sum_ite_eq', mem_Icc, hz, weight_one hz]

private theorem divisorWeight_square (z n : ℕ) : divisorWeight z n ^ 2 =
    ∑ d ∈ Icc 1 z, ∑ e ∈ Icc 1 z,
      if d.lcm e ∣ n then weight z d * weight z e else 0 := by
  classical
  unfold divisorWeight
  rw [pow_two, sum_mul]
  simp_rw [mul_sum]
  apply sum_congr rfl
  intro d _
  apply sum_congr rfl
  intro e _
  simp only [Nat.lcm_dvd_iff]
  by_cases hd : d ∣ n <;> by_cases he : e ∣ n <;> simp [hd, he]

private theorem sum_divisorWeight_sq (u h z : ℕ) :
    (∑ n ∈ Ioc u (u+h), divisorWeight z n ^ 2) =
      ∑ d ∈ Icc 1 z, ∑ e ∈ Icc 1 z, weight z d * weight z e *
        (((Ioc u (u+h)).filter (d.lcm e ∣ ·)).card : ℝ) := by
  classical
  simp_rw [divisorWeight_square]
  rw [sum_comm]
  apply sum_congr rfl
  intro d _
  rw [sum_comm]
  apply sum_congr rfl
  intro e _
  rw [← sum_filter]
  simp [nsmul_eq_mul, mul_comm]

private theorem sieve_weighted_bound {z : ℕ} (hz : 1 ≤ z) (u h : ℕ) :
    (∑ n ∈ Ioc u (u+h), divisorWeight z n ^ 2) ≤ (h : ℝ) / G z + (z : ℝ)^4 := by
  classical
  let S := Icc 1 z
  let main (d e : ℕ) := weight z d * weight z e / (d.lcm e : ℝ)
  have hS : (S.card : ℝ) = (z : ℝ) := by simp [S, Nat.card_Icc]
  have hterm (d : ℕ) (hd : d ∈ S) (e : ℕ) (he : e ∈ S) :
      weight z d * weight z e * (((Ioc u (u+h)).filter (d.lcm e ∣ ·)).card : ℝ) ≤
        (h : ℝ) * main d e + (z : ℝ)^2 := by
    let w := weight z d * weight z e
    let q := (((Ioc u (u+h)).filter (d.lcm e ∣ ·)).card : ℝ)
    let v := (h : ℝ) / (d.lcm e : ℝ)
    have hd0 := (mem_Icc.mp hd).1
    have he0 := (mem_Icc.mp he).1
    have hb : |q-v| ≤ 1 := multiples_error u h
      (Nat.pos_of_ne_zero (Nat.lcm_ne_zero (Nat.ne_of_gt hd0) (Nat.ne_of_gt he0)))
    have hwd : |weight z d| ≤ (z : ℝ) :=
      (abs_weight_le hz d).trans (by exact_mod_cast (mem_Icc.mp hd).2)
    have hwe : |weight z e| ≤ (z : ℝ) :=
      (abs_weight_le hz e).trans (by exact_mod_cast (mem_Icc.mp he).2)
    have hw : |w| ≤ (z : ℝ)^2 := by
      unfold w
      rw [abs_mul, pow_two]
      exact mul_le_mul hwd hwe (abs_nonneg _) (by positivity)
    have hh : w * (q-v) ≤ (z : ℝ)^2 := calc
      _ ≤ |w * (q-v)| := le_abs_self _
      _ = |w| * |q-v| := abs_mul _ _
      _ ≤ (z : ℝ)^2 * 1 := mul_le_mul hw hb (abs_nonneg _) (sq_nonneg _)
      _ = _ := mul_one _
    have hmain : w * v = (h : ℝ) * main d e := by
      dsimp [w, v, main]
      ring
    change w * q ≤ (h : ℝ) * main d e + (z : ℝ)^2
    nlinarith only [hh, hmain]
  rw [sum_divisorWeight_sq]
  change ∑ d ∈ S, ∑ e ∈ S, _ ≤ _
  calc
    _ ≤ ∑ d ∈ S, ∑ e ∈ S, ((h : ℝ) * main d e + (z : ℝ)^2) :=
      sum_le_sum fun d hd => sum_le_sum fun e he => hterm d hd e he
    _ = (h : ℝ) * (∑ d ∈ S, ∑ e ∈ S, main d e) + (z : ℝ)^4 := by
      simp_rw [sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul, hS]
      ring
    _ = _ := by
      rw [show (∑ d ∈ S, ∑ e ∈ S, main d e) = 1 / G z from weight_quadratic hz]
      rw [mul_one_div]


theorem bound (u k z : ℕ) (hz : 1 ≤ z) :
    (((Ioc u (u+k)).filter (fun n => ∀ p ∈ Nat.primesLE z, ¬p ∣ n)).card : ℝ) ≤
      (k:ℝ) / G z + (z:ℝ)^4 := by
  refine le_trans ?_ (sieve_weighted_bound hz u k)
  let T := (Ioc u (u+k)).filter fun n => ∀ p ∈ Nat.primesLE z, ¬p ∣ n
  calc
    _ = ∑ n ∈ T, (1:ℝ) := by simp [T]
    _ = ∑ n ∈ T, divisorWeight z n ^ 2 := by
      refine sum_congr rfl fun n hn => ?_
      rw [divisorWeight_sifted hz (mem_filter.mp hn).2, one_pow]
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => sq_nonneg _)

end RunSieve.Bound
end

end

section

/- A subexponential bound on the sum of the subset counts, uniformly in the cutoff. -/
open Finset Filter
namespace RunSieve

def probe (k : ℕ) := k.sqrt.sqrt.sqrt

lemma root_sizes (k : ℕ) : (probe k)^4 ≤ k.sqrt ∧ k < (probe k + 1)^8 := by
  have h (n : ℕ) : n < (n.sqrt+1)^2 := by rw [sq]; exact Nat.lt_succ_sqrt _
  have h1 := h k
  have h2 := h k.sqrt
  have h3 := h k.sqrt.sqrt
  constructor
  · dsimp [probe]
    rw [show 4 = 2*2 by decide,pow_mul,sq k.sqrt.sqrt.sqrt]
    exact (Nat.pow_le_pow_left (Nat.sqrt_le _) 2).trans (by rw [sq]; exact Nat.sqrt_le _)
  · have h4 : k.sqrt+1 ≤ ((probe k + 1)^2)^2 :=
      h2.trans_le (Nat.pow_le_pow_left h3 2)
    have h5 := h1.trans_le (Nat.pow_le_pow_left h4 2)
    rwa [← pow_mul,← pow_mul] at h5

lemma cap {k : ℕ} (hk : 1 < k) (w : ℕ) :
    ((sifted k (level k) w).card : ℝ) ≤
      16 * (k:ℝ) / Real.log k + k.sqrt := by
  let z := probe k
  have hz : 1 ≤ z := Nat.sqrt_pos.mpr (Nat.sqrt_pos.mpr (Nat.sqrt_pos.mpr (by omega)))
  have hz' : z ≤ level k := by
    have h1 := Nat.sqrt_le_self k.sqrt.sqrt
    have h2 := Nat.sqrt_le_self k.sqrt
    dsimp [z,probe,level]; omega
  obtain ⟨h4,h8⟩ := root_sizes k
  have hg := Bound.G_pos hz
  have hk' : (1:ℝ) < k := by exact_mod_cast hk
  have hlog : Real.log k ≤ 16 * Bound.G z := by
    have h8' : (k:ℝ) ≤ ((z:ℝ)+1)^8 := by exact_mod_cast h8.le
    have h := Real.log_le_log (by positivity) h8'
    rw [Real.log_pow] at h
    push_cast at h
    linarith [Bound.log_le_two_G z]
  let T := (Ioc w (w+k)).filter fun n => ∀ p ∈ Nat.primesLE z, ¬p ∣ n
  have hs : ((sifted k (level k) w).card : ℝ) ≤ T.card := by
    apply Nat.cast_le.mpr
    refine Finset.card_le_card_of_injOn (fun i => w+i) ?_ (add_right_injective w).injOn
    intro i hi
    obtain ⟨he,ha⟩ := mem_filter.mp hi
    obtain ⟨h1,h2⟩ := mem_Icc.mp he
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨show w < w+i by omega, show w+i ≤ w+k by omega⟩,fun p hp =>
      ha p (Nat.primesLE_mono hz' hp)⟩
  refine (hs.trans (Bound.bound w k z hz)).trans (add_le_add ?_ ?_)
  · rw [div_le_div_iff₀ hg (Real.log_pos hk')]
    nlinarith
  · exact_mod_cast h4

/-- Summands counted by the formula. With no primes left the inner test costs one. -/
def terms (k : ℕ) : ℕ :=
  ∑ x ∈ range (k+1),
    let y := min x (level k)
    ∑ w ∈ range (primorial y), if large x y = ∅ then 1 else (sifted k y w).powerset.card

lemma cap_int {k : ℕ} (hk : 1 < k) (w : ℕ) :
    (sifted k (level k) w).card ≤ ⌊16 * (k:ℝ) / Real.log k⌋₊ + k.sqrt := by
  have h := cap hk w
  have hr := Nat.lt_floor_add_one (16 * (k:ℝ) / Real.log k)
  have he : ((sifted k (level k) w).card : ℝ) <
      ((⌊16 * (k:ℝ) / Real.log k⌋₊ + k.sqrt + 1 : ℕ) : ℝ) := by push_cast; linarith
  exact Nat.le_of_lt_succ (by exact_mod_cast he)

lemma steps_bound {k : ℕ} (hk : 1 < k) :
    terms k ≤ 2 ^ (2*k.sqrt + 2*level k + (⌊16 * (k:ℝ) / Real.log k⌋₊ + k.sqrt)) := by
  let b := ⌊16 * (k:ℝ) / Real.log k⌋₊ + k.sqrt
  have hw (x w : ℕ) :
      (if large x (min x (level k)) = ∅ then 1 else
        (sifted k (min x (level k)) w).powerset.card) ≤ 2 ^ b := by
    split
    · exact Nat.one_le_pow _ _ (by decide)
    next hn =>
      have h : level k ≤ x := by
        by_contra! hlt
        exact hn (by simp [large,min_eq_left hlt.le])
      rw [min_eq_right h,card_powerset]
      exact Nat.pow_le_pow_right (by decide) (cap_int hk _)
  have h1 : k+1 ≤ 2 ^ (2*k.sqrt) := by
    have ht : k.sqrt+1 ≤ 2 ^ k.sqrt := Nat.lt_two_pow_self
    rw [mul_comm,pow_mul,sq]
    exact (Nat.lt_succ_sqrt k).trans_le (Nat.mul_le_mul ht ht)
  have h2 (x : ℕ) : primorial (min x (level k)) ≤ 2 ^ (2 * level k) := by
    rw [pow_mul]
    exact (primorial_mono (min_le_right x (level k))).trans (primorial_le_four_pow _)
  rw [pow_add,pow_add,mul_assoc]
  refine (sum_le_card_nsmul _ _ (2 ^ (2*level k) * 2 ^ b) ?_).trans ?_
  · intro x _
    refine (sum_le_card_nsmul _ _ (2 ^ b) (fun w _ => hw x w)).trans ?_
    rw [smul_eq_mul,card_range]
    exact Nat.mul_le_mul_right _ (h2 x)
  · rw [smul_eq_mul,card_range]
    exact Nat.mul_le_mul_right _ h1

theorem term_count {k : ℕ} (hk : 1 < k) :
    terms k ≤ 2 ^ ⌊34 * (k:ℝ) / Real.log k⌋₊ := by
  refine (steps_bound hk).trans (Nat.pow_le_pow_right (by decide) (Nat.le_floor ?_))
  have hk' : (1:ℝ) < k := by exact_mod_cast hk
  have hp := Real.log_pos hk'
  have h1 : (1:ℝ) ≤ k.sqrt := by exact_mod_cast (show 1 ≤ k.sqrt from Nat.sqrt_pos.mpr (by omega))
  have h2 : (k.sqrt:ℝ)*k.sqrt ≤ k := by exact_mod_cast Nat.sqrt_le k
  have hl : Real.log k ≤ 2 * k.sqrt := by
    have ht : (k:ℝ) ≤ ((k.sqrt:ℝ)+1)^2 := by
      exact_mod_cast (show k ≤ (k.sqrt + 1)^2 by rw [sq]; exact (Nat.lt_succ_sqrt _).le)
    have he := Real.log_le_log (by positivity) ht
    rw [Real.log_pow] at he
    push_cast at he
    linarith [Real.log_le_sub_one_of_pos (by positivity : 0 < (k.sqrt:ℝ)+1)]
  have hf := Nat.floor_le (show (0:ℝ) ≤ 16 * k / Real.log k by positivity)
  rw [le_div_iff₀ hp] at hf ⊢
  unfold level
  push_cast
  nlinarith [mul_le_mul_of_nonneg_left hl (by positivity : 0 ≤ 5*(k.sqrt:ℝ)+4)]

theorem subexponential (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ k : ℕ in atTop, terms k ≤ 2 ^ ⌊ε * k⌋₊ := by
  filter_upwards [eventually_gt_atTop (1:ℕ),
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop (34/ε)] with k hk h
  have hp : 0 < Real.log k := Real.log_pos (by exact_mod_cast hk)
  change 34/ε ≤ Real.log k at h
  rw [div_le_iff₀ hε] at h
  refine (term_count hk).trans (Nat.pow_le_pow_right (by decide) (Nat.floor_mono ?_))
  rw [div_le_iff₀ hp]
  nlinarith [mul_le_mul_of_nonneg_right h (Nat.cast_nonneg (α := ℝ) k)]

end RunSieve

end

section

/- Two elementary Euler product bounds for a covering construction. -/
open Finset Real
namespace RunSieve

noncomputable def powerWeight (s : ℝ) : ℕ →* ℝ where
  toFun n := 1 / (n : ℝ)^s
  map_one' := by simp
  map_mul' m n := by simp [Real.mul_rpow, mul_comm]

noncomputable def weightProduct (y : ℕ) (s : ℝ) : ℝ :=
  ∏ p ∈ Nat.primesLE y, (1 - 1/(p:ℝ)^s)⁻¹

lemma weight_sum (y : ℕ) {s : ℝ} (hs : 0 < s) :
    HasSum (fun n : (y+1).smoothNumbers => 1/(n.val:ℝ)^s) (weightProduct y s) := by
  have h : ∀ {p : ℕ}, p.Prime → ‖powerWeight s p‖ < 1 := by
    intro p hp
    change ‖1/(p:ℝ)^s‖ < 1
    have hp' : (1:ℝ) < p := by exact_mod_cast hp.one_lt
    rw [Real.norm_of_nonneg (by positivity)]
    rw [div_lt_iff₀ (by positivity),one_mul]
    exact one_lt_rpow hp' hs
  exact (EulerProduct.summable_and_hasSum_smoothNumbers_prod_primesBelow_geometric
    (f := powerWeight s) h (y+1)).2

lemma smooth_sum {y : ℕ} {s : ℝ} (hs : 0 < s) (T : Sites)
    (hT : ∀ n ∈ T, n ∈ (y+1).smoothNumbers) :
    ∑ n ∈ T, 1/(n:ℝ)^s ≤ weightProduct y s := by
  classical
  let U := T.subtype (· ∈ (y+1).smoothNumbers)
  have h := weight_sum y hs
  rw [← h.tsum_eq]
  have he : T.filter (· ∈ (y+1).smoothNumbers) = T := filter_true_of_mem hT
  have hf := h.summable.sum_le_tsum U (fun _ _ => by positivity)
  rwa [show (∑ n ∈ U, 1/(n.val:ℝ)^s) = ∑ n ∈ T, 1/(n:ℝ)^s by
    rw [show U = _ from rfl, sum_subtype_eq_sum_filter (fun n : ℕ => 1/(n:ℝ)^s),he]] at hf

lemma lower_product (y : ℕ) :
    Real.log ((y:ℝ)+1) ≤ weightProduct y 1 := by
  have h := smooth_sum (y := y) (s := 1) (by norm_num) (Icc 1 y)
    (fun n hn => Nat.mem_smoothNumbers_of_lt (mem_Icc.mp hn).1
      (Nat.lt_succ_of_le (mem_Icc.mp hn).2))
  have h' := log_add_one_le_harmonic y
  simp only [harmonic_eq_sum_Icc, Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast,
    Nat.cast_add,Nat.cast_one] at h'
  simpa only [Real.rpow_one,one_div] using h'.trans (by simpa only [Real.rpow_one,one_div] using h)

lemma upper_product (y : ℕ) {s : ℝ} (hs : 1 < s) :
    weightProduct y s ≤ ∑' n : ℕ, 1/(n:ℝ)^s := by
  have h := weight_sum y (show 0 < s by linarith)
  rw [← h.tsum_eq]
  exact Summable.tsum_subtype_le _ _ (fun n => by positivity)
    (Real.summable_one_div_nat_rpow.mpr hs)

lemma small_exponent {p δ : ℝ} (hp : 2 ≤ p) (hd : δ ≤ 1/2) :
    1 / p ^ (1-δ) ≤ 3/4 := by
  have hp0 : 0 < p := by linarith
  rw [div_le_iff₀ (by positivity)]
  have h := Real.rpow_le_rpow_of_exponent_le (by linarith : 1 ≤ p)
    (show (1:ℝ)/2 ≤ 1-δ by linarith)
  rw [← Real.sqrt_eq_rpow] at h
  have h' := Real.sq_sqrt hp0.le
  nlinarith [Real.sqrt_nonneg p]

end RunSieve

end

section

/- Variation of the truncated Euler product across one. -/
open Finset Real
namespace RunSieve

lemma log_prime_sum (y : ℕ) (hy : 1 ≤ y) :
    ∑ p ∈ Nat.primesLE y, log p / p ≤ 2 * log y := by
  let A := Ioc 0 y
  let P := Nat.primesLE y
  have hy0 : (0:ℝ) < y := by positivity
  have hprime {p : ℕ} (hp : p ∈ P) := (Nat.mem_primesLE.mp hp).2
  apply le_of_mul_le_mul_left _ (show 0 < (y:ℝ)/2 by positivity)
  rw [mul_sum]
  calc
    _ ≤ ∑ p ∈ P, ∑ n ∈ A, if p ∣ n then log (p:ℝ) else 0 := by
      refine sum_le_sum fun p hp => ?_
      have h1 := hprime hp
      have h2 : p ≤ y := (Nat.mem_primesLE.mp hp).1
      have he : (A.filter (p ∣ ·)).card = y/p := by
        simpa [A] using Bound.card_Ioc_filter_dvd 0 y h1.pos
      rw [← sum_filter, sum_const, he,nsmul_eq_mul]
      have hp' : (0:ℝ) < p := by exact_mod_cast h1.pos
      have hq : y ≤ 2*(y/p)*p := by
        have h3 := Nat.mod_add_div y p
        have h4 := Nat.mod_lt y h1.pos
        have h5 : 1 ≤ y/p := Nat.le_div_iff_mul_le h1.pos |>.mpr (by simpa using h2)
        have h6 : p ≤ p*(y/p) := by simpa using Nat.mul_le_mul_left p h5
        nlinarith
      have hq' : (y:ℝ) ≤ 2*(↑(y/p) : ℝ)*p := by exact_mod_cast hq
      have hl := Real.log_nonneg (by exact_mod_cast h1.one_le : 1 ≤ (p:ℝ))
      field_simp
      nlinarith [mul_le_mul_of_nonneg_right hq' hl]
    _ = ∑ n ∈ A, ∑ p ∈ P, if p ∣ n then log (p:ℝ) else 0 := sum_comm
    _ ≤ ∑ _n ∈ A, log (y:ℝ) := by
      refine sum_le_sum fun n hn => ?_
      obtain ⟨h1,h2⟩ := mem_Ioc.mp hn
      have hd : (P.filter (· ∣ n)) ⊆ n.primeFactors := fun p hp =>
        Nat.mem_primeFactors.mpr ⟨hprime (mem_filter.mp hp).1,(mem_filter.mp hp).2,h1.ne'⟩
      have hle := (Nat.le_of_dvd h1 ((prod_dvd_prod_of_subset _ _ _ hd).trans
        (Nat.prod_primeFactors_dvd n))).trans h2
      have hp (p : ℕ) (h : p ∈ P.filter (· ∣ n)) : 0 < (p:ℝ) := by
        exact_mod_cast (hprime (mem_filter.mp h).1).pos
      rw [← sum_filter,← Real.log_prod (fun p h => (hp p h).ne')]
      exact Real.log_le_log (prod_pos hp) (by rw [← Nat.cast_prod]; exact_mod_cast hle)
    _ = _ := by simp [A]; ring

lemma factor_ratio {a b : ℝ} (ha : a ≤ 3/4) (hab : b ≤ a) :
    (1-a)⁻¹ ≤ (1-b)⁻¹ * exp (4*(a-b)) := by
  have h0 : 0 < 1-a := by linarith
  have h1 : 0 < 1-b := by linarith
  rw [← div_eq_inv_mul, ← one_div, div_le_div_iff₀ h0 h1]
  have he := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (4*(a-b))) h0.le
  nlinarith

lemma factor_change {p δ L : ℝ} (hp : 2 ≤ p) (hd : 0 < δ) (hd' : δ ≤ 1/2)
    (hL : 0 < L) (hh : log p * δ ≤ log L / 2) :
    (1-1/p^(1-δ))⁻¹ ≤ (1-1/p^(1+δ))⁻¹ * exp (8 * δ * √L * (log p / p)) := by
  let a := 1/p^(1-δ)
  let b := 1/p^(1+δ)
  have hp0 : 0 < p := by linarith
  have hp1 : 1 < p := by linarith
  have hb : b ≤ a := one_div_le_one_div_of_le (by positivity)
    (Real.rpow_le_rpow_of_exponent_le hp1.le (by linarith))
  have hb' : b < 1 := by
    unfold b
    rw [div_lt_iff₀ (by positivity),one_mul]
    exact Real.one_lt_rpow hp1 (by linarith)
  refine (factor_ratio (small_exponent hp hd') hb).trans
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (inv_nonneg.mpr (by linarith)))
  have ha : a ≤ √L / p := by
    have hs := Real.exp_le_exp.mpr hh
    rw [Real.exp_half,Real.exp_log hL,← Real.rpow_def_of_pos hp0] at hs
    have he : a = p^δ / p := by
      unfold a
      rw [Real.rpow_sub hp0,Real.rpow_one]
      field_simp
    exact he.le.trans (div_le_div_of_nonneg_right hs hp0.le)
  have he : b = a * exp (-(2 * δ * log p)) := by
    unfold b a
    rw [one_div,one_div, Real.rpow_def_of_pos hp0,Real.rpow_def_of_pos hp0,
      ← Real.exp_neg,← Real.exp_neg,← Real.exp_add]
    congr 1
    ring
  have h0 : 0 ≤ a := by unfold a; positivity
  have h1 := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-(2*δ*log p))) h0
  rw [← he] at h1
  have h2 := mul_le_mul_of_nonneg_right ha
    (show 0 ≤ 2 * δ * log p from by have := Real.log_pos hp1; positivity)
  calc
    _ ≤ 4*(√L/p * (2*δ*log p)) := by nlinarith
    _ = _ := by ring

lemma product_change {δ L : ℝ} {y : ℕ} (hd : 0 < δ) (hd' : δ ≤ 1/2)
    (hL : 0 < L) (hy : 1 ≤ y) (he : (y:ℝ) ≤ exp (log L / (2*δ))) :
    weightProduct y (1-δ) ≤ weightProduct y (1+δ) * exp (16*L) := by
  have h1 : log y * δ ≤ log L / 2 := by
    have h := (Real.log_le_iff_le_exp (by positivity)).mpr he
    rw [le_div_iff₀ (by positivity)] at h
    nlinarith
  have hp (p : ℕ) (h : p ∈ Nat.primesLE y) : (2:ℝ) ≤ p := by
    exact_mod_cast (Nat.mem_primesLE.mp h).2.two_le
  let r (p : ℕ) := 8 * δ * √L * (log p / p)
  calc
    _ ≤ ∏ p ∈ Nat.primesLE y, ((1-1/(p:ℝ)^(1+δ))⁻¹ * exp (r p)) := by
      refine prod_le_prod ?_ ?_
      · intro p h
        exact inv_nonneg.mpr (by linarith [small_exponent (hp p h) hd'])
      intro p h
      have hp0 := hp p h
      exact factor_change hp0 hd hd' hL ((mul_le_mul_of_nonneg_right
        (Real.log_le_log (by linarith : (0:ℝ) < p)
          (Nat.cast_le.mpr (Nat.mem_primesLE.mp h).1)) hd.le).trans h1)
    _ = weightProduct y (1+δ) * exp (∑ p ∈ Nat.primesLE y, r p) := by
      rw [prod_mul_distrib, Real.exp_sum]; rfl
    _ ≤ _ := by
      have h0 : 0 ≤ weightProduct y (1+δ) := by
        refine prod_nonneg fun p h => inv_nonneg.mpr (sub_nonneg.mpr ?_)
        have hp' : (1:ℝ) < p := by linarith [hp p h]
        rw [div_le_iff₀ (by positivity),one_mul]
        exact (Real.one_lt_rpow hp' (by linarith)).le
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) h0
      unfold r
      rw [← mul_sum]
      have hlog : log L ≤ 2 * √L := by
        have hs := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hL)
        rw [Real.log_sqrt hL.le] at hs
        linarith
      calc
        _ ≤ 8 * δ * √L * (2 * log y) :=
          mul_le_mul_of_nonneg_left (log_prime_sum y hy) (by positivity)
        _ ≤ 16 * √L * √L := by
          nlinarith [mul_le_mul_of_nonneg_left (show log y * δ ≤ √L by linarith)
            (Real.sqrt_nonneg L)]
        _ = _ := by rw [mul_assoc,Real.mul_self_sqrt hL.le]

end RunSieve

end

section

/- Rankin's inequality and the smooth exceptional set. -/
open Finset Real Filter Topology
namespace RunSieve

lemma smooth_count {s : ℝ} (hs : 0 < s) (k y : ℕ) :
    ((k.smoothNumbersUpTo (y+1)).card : ℝ) ≤
      (k:ℝ)^s * weightProduct y s := by
  let S := k.smoothNumbersUpTo (y+1)
  have h := smooth_sum hs S (fun _ h => (Nat.mem_smoothNumbersUpTo.mp h).2)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ (k:ℝ)^s))
  rw [mul_sum]
  calc
    _ = ∑ _i ∈ S, (1:ℝ) := by simp [S]
    _ ≤ _ := by
      refine sum_le_sum fun i hi => ?_
      have h0 := Nat.mem_smoothNumbersUpTo.mp hi
      have hi' : 0 < i := Nat.pos_of_ne_zero (Nat.ne_zero_of_mem_smoothNumbers h0.2)
      rw [mul_one_div,one_le_div (by positivity)]
      exact Real.rpow_le_rpow (by positivity) (Nat.cast_le.mpr h0.1) hs.le

lemma rankin {k y : ℕ} {K L δ : ℝ} (hk : 0 < k)
    (hK : K = Real.log k) (hL : L = Real.log K) (hK' : 1 ≤ K) (hL' : 1 ≤ L)
    (hd : 0 < δ) (hd' : δ ≤ 1/2) (he : K*δ = 20 * L)
    (hy1 : 1 ≤ y) (hy : (y:ℝ) ≤ Real.exp (log L / (2*δ)))
    (hzeta : δ * ∑' n : ℕ, 1/(n:ℝ)^(1+δ) ≤ 2) :
    ((k.smoothNumbersUpTo (y+1)).card : ℝ) ≤ k / K := by
  have hK0 : 0 < K := by linarith
  have hle : weightProduct y (1+δ) ≤ K := by
    apply le_trans (upper_product y (show 1 < 1+δ by linarith))
    apply le_of_mul_le_mul_left _ hd
    exact hzeta.trans (by nlinarith)
  have hprod : weightProduct y (1-δ) ≤ K^17 := by
    have hu : exp (16 * L) = K^16 := by
      rw [show (16:ℝ) = (↑(16:ℕ) : ℝ) by norm_num,Real.exp_nat_mul,hL,Real.exp_log hK0]
    refine (product_change hd hd' (by linarith : 0 < L) hy1 hy).trans ?_
    rw [hu,show K^17 = K*K^16 by ring]
    exact mul_le_mul_of_nonneg_right hle (by positivity)
  have hpow : (k:ℝ)^((1:ℝ)-δ) = k / K^20 := by
    have hk' : (0:ℝ) < k := by positivity
    rw [Real.rpow_def_of_pos hk',← hK,mul_sub,mul_one,he,Real.exp_sub,
      show (20:ℝ) = (↑(20:ℕ) : ℝ) by norm_num,Real.exp_nat_mul,hL,Real.exp_log hK0,
      hK,Real.exp_log hk']
  refine (smooth_count (by linarith : 0 < 1-δ) k y).trans ?_
  refine (mul_le_mul_of_nonneg_left hprod (by positivity : 0 ≤ (k:ℝ)^(1-δ))).trans ?_
  rw [hpow,div_mul_eq_mul_div,div_le_div_iff₀ (by positivity) (by positivity),mul_assoc,
    ← pow_succ]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hK' (by decide)) (by positivity)

lemma zeta_control :
    ∀ᶠ k : ℕ in atTop, let d := 20 * log (log k) / log k
      d * ∑' n : ℕ, 1/(n:ℝ)^(1+d) ≤ 2 := by
  let d (k : ℕ) := 20 * log (log k) / log k
  have hlog : Tendsto (fun k : ℕ => log k) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hd : Tendsto d atTop (𝓝 0) := by
    simpa [d,Function.comp_def,← mul_div_assoc] using
      (Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp hlog).const_mul 20
  have hu : Tendsto (fun k => 1 + d k) atTop (𝓝[>] 1) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨by simpa using hd.const_add 1,?_⟩
    filter_upwards [hlog.eventually_gt_atTop 1] with k hk
    have hl := Real.log_pos hk
    exact Set.mem_Ioi.mpr (lt_add_of_pos_right _ (by unfold d; positivity))
  have he := tendsto_sub_mul_tsum_nat_rpow.comp hu
  filter_upwards [he.eventually_le_const (by norm_num : (1:ℝ) < 2)] with k hk
  simpa only [Function.comp_apply,add_sub_cancel_left,d] using hk

end RunSieve

end

section

/- A three-range covering lemma. -/
open Finset
namespace RunSieve

lemma mean_sum {P : Sites} (hp : ∀ p ∈ P, 0 < p) (V : Sites) :
    ∑ a ∈ vectors P, (missed P V a).card = V.card * ∏ p ∈ P, (p-1) := by
  calc
    _ = ∑ a ∈ vectors P, ∑ i ∈ V, if ({i}:Sites) ⊆ missed P V a then 1 else 0 := by
      refine sum_congr rfl fun a _ => ?_
      have hs : missed P V a ⊆ V := filter_subset _ _
      simp only [singleton_subset_iff,sum_boole,Nat.cast_id,filter_mem_eq_inter,
        inter_eq_right.mpr hs]
    _ = ∑ _i ∈ V, ∏ p ∈ P, (p-1) := by
      rw [sum_comm]
      refine sum_congr rfl fun i hi => ?_
      rw [sum_boole, Nat.cast_id, free_card hp (singleton_subset_iff.mpr hi)]
      simp [freeCount]
    _ = _ := by rw [sum_const,smul_eq_mul]

lemma choose_small (y : ℕ) (V : Sites) :
    ∃ a ∈ vectors (Nat.primesLE y),
      ((missed (Nat.primesLE y) V a).card : ℝ) * weightProduct y 1 ≤ V.card := by
  let P := Nat.primesLE y
  have hp (p : ℕ) (h : p ∈ P) := (Nat.mem_primesLE.mp h).2
  have hn : (vectors P).Nonempty := card_pos.mp (by rw [vectors_card]; exact primorial_pos y)
  refine exists_le_of_sum_le hn ?_
  rw [← sum_mul,← Nat.cast_sum,mean_sum (fun p h => (hp p h).pos), sum_const,
    nsmul_eq_mul,vectors_card,Nat.cast_mul,mul_assoc,mul_comm (↑(∏ p ∈ P, p) : ℝ)]
  apply le_of_eq
  congr 1
  rw [weightProduct,Nat.cast_prod,Nat.cast_prod,← prod_mul_distrib]
  refine prod_congr rfl fun p h => ?_
  have h1 : 1 < (p:ℝ) := by exact_mod_cast (hp p h).one_lt
  have h2 : (1:ℝ) - 1/p ≠ 0 := by
    apply ne_of_gt
    rw [sub_pos,div_lt_iff₀ (by positivity),one_mul]
    exact h1
  rw [Nat.cast_sub (hp p h).one_le,Nat.cast_one,Real.rpow_one,← div_eq_mul_inv,
    div_eq_iff h2]
  field_simp

lemma cover_singly (T P : Sites) (hp : ∀ p ∈ P, 0 < p) (hc : T.card ≤ P.card) :
    ∃ f : ℕ → ℕ, ∀ i ∈ T, ∃ p ∈ P, p ∣ f p + i := by
  induction T using Finset.induction_on generalizing P with
  | empty => exact ⟨fun _ => 0,by simp⟩
  | @insert i T hi ih =>
    rw [card_insert_of_notMem hi] at hc
    obtain ⟨p,hp'⟩ := card_pos.mp (show 0 < P.card by omega)
    obtain ⟨f,hf⟩ := ih (P.erase p) (fun q h => hp q (mem_of_mem_erase h))
      (by rw [card_erase_of_mem hp']; omega)
    refine ⟨fun q => if q = p then residue p i else f q, ?_⟩
    intro j hj
    rcases mem_insert.mp hj with rfl|hj
    · refine ⟨p,hp', (residue_iff (hp p hp')).mp ?_⟩
      simp [residue]
    obtain ⟨q,hq,he⟩ := hf j hj
    obtain ⟨hne,hm⟩ := mem_erase.mp hq
    exact ⟨q,hm,by simpa [hne] using he⟩

def middleSurvivors (k y z : ℕ) : Sites :=
  (Icc 1 k).filter fun i => ∀ p ∈ large z y, ¬p ∣ i

lemma use_residues {x k : ℕ} (f : ℕ → ℕ)
    (hf : ∀ i ∈ Icc 1 k, ∃ p ∈ Nat.primesLE x, p ∣ f p + i) : Erdos929.S k ≤ x := by
  have hp (p : ℕ) (h : p ∈ Nat.primesLE x) := (Nat.mem_primesLE.mp h).2
  obtain ⟨n,hn⟩ := Nat.chineseRemainderOfFinset f id (Nat.primesLE x)
    (fun p h => (hp p h).ne_zero) (fun p h q h' he =>
      (Nat.coprime_primes (hp _ h) (hp _ h')).mpr he)
  refine Nat.sInf_le (admissible_iff.mpr ⟨n,?_⟩)
  intro i hi
  obtain ⟨p,h,hp'⟩ := hf i hi
  exact ⟨p,hp _ h,(Nat.mem_primesLE.mp h).1, (((hn p h).add_right i).dvd_iff
    (dvd_refl p)).mpr hp'⟩

/-- Set the middle residues to zero, choose the small residues by averaging,
then allocate one distinct large prime to each still uncovered site. -/
lemma three_ranges {k y z x : ℕ} (hy : y ≤ z) (hz : z ≤ x)
    (hc : ((middleSurvivors k y z).card : ℝ) ≤
      (large x z).card * weightProduct y 1) : Erdos929.S k ≤ x := by
  let V := middleSurvivors k y z
  let P := Nat.primesLE y
  have hp : 0 < weightProduct y 1 := by
    apply prod_pos
    intro p h
    have h1 : 1 < (p:ℝ) := by exact_mod_cast (Nat.mem_primesLE.mp h).2.one_lt
    rw [Real.rpow_one]
    exact inv_pos.mpr (sub_pos.mpr ((div_lt_iff₀ (by positivity)).mpr (by simpa using h1)))
  obtain ⟨a,_,ha⟩ := choose_small y V
  have hm : (missed P V a).card ≤ (large x z).card :=
    Nat.cast_le.mp (le_of_mul_le_mul_right (ha.trans hc) hp)
  obtain ⟨f,hf⟩ := cover_singly _ _ (fun p h => (large_prime h).pos) hm
  let g (p : ℕ) := if h : p ∈ P then a ⟨p,h⟩ else if p ∈ Nat.primesLE z then 0 else f p
  apply use_residues g
  intro i hi
  by_cases hV : i ∈ V
  · by_cases hT : i ∈ missed P V a
    · obtain ⟨p,hp',hd⟩ := hf i hT
      obtain ⟨h1,h2⟩ := mem_sdiff.mp hp'
      have hn : p ∉ P := fun h => h2 (Nat.primesLE_mono hy h)
      exact ⟨p,h1,by simpa [g,hn,h2] using hd⟩
    · have h : ¬∀ p : P, a p ≠ residue p.val i := fun he => hT (mem_filter.mpr ⟨hV,he⟩)
      push Not at h
      obtain ⟨⟨p,hp⟩,he⟩ := h
      refine ⟨p,Nat.primesLE_mono (hy.trans hz) hp,
        (residue_iff (Nat.mem_primesLE.mp hp).2.pos).mp ?_⟩
      simp [g,hp,he,residue]
  · have h : ¬∀ p ∈ large z y, ¬p ∣ i := fun he => hV (mem_filter.mpr ⟨hi,he⟩)
    push Not at h
    obtain ⟨p,hp,hd⟩ := h
    obtain ⟨h1,h2⟩ := mem_sdiff.mp hp
    exact ⟨p,Nat.primesLE_mono hz h1,by simpa [g,h2,h1,P] using hd⟩

end RunSieve

end

section

/- Counting candidate multiples by a harmonic sum. -/

open Finset Real Filter
namespace RunSieve

lemma pi_uniform : ∀ᶠ t : ℝ in atTop, 1 < t ∧
    t/4 ≤ (⌊t⌋₊.primeCounting : ℝ) * log t ∧
    (⌊t⌋₊.primeCounting : ℝ) * log t ≤ 4*t := by
  filter_upwards [eventually_ge_atTop 128,
    Chebyshev.eventually_primeCounting_le (by norm_num : (0:ℝ) < 1)] with t ht hp
  have h1 : 1 < t := by linarith
  have hl := Real.log_pos h1
  have h2 := (div_le_iff₀ hl).mp (Chebyshev.pi_ge' h1)
  have h3 := (le_div_iff₀ hl).mp hp
  have he := Real.log_le_sub_one_of_pos (by linarith : 0 < (t+2)/16)
  rw [Real.log_div (by linarith) (by norm_num)] at he
  have h4 : Real.log 16 ≤ 15 := by
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 16)]
  refine ⟨h1,?_,?_⟩
  · nlinarith [Real.log_two_gt_d9]
  · nlinarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 4)]

def regular (k : ℕ) (K : ℝ) : Prop :=
  ∀ t : ℝ, k / K ≤ t → t ≤ k →
    t / (4*K) ≤ (⌊t⌋₊.primeCounting : ℝ) ∧
      (⌊t⌋₊.primeCounting : ℝ) ≤ 8*t / K

lemma regular_atTop : ∀ᶠ k : ℕ in atTop, regular k (log k) := by
  obtain ⟨T,hT⟩ := eventually_atTop.1 pi_uniform
  have hlog : Tendsto (fun k : ℕ => log k) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hsq : ∀ᶠ k : ℕ in atTop, Real.log k ^ 2 ≤ k := by
    filter_upwards [((Real.isLittleO_pow_log_id_atTop (n := 2)).comp_tendsto
      tendsto_natCast_atTop_atTop).bound (by norm_num : (0:ℝ) < 1)] with k hk
    simpa [Function.comp_def,Real.norm_eq_abs,abs_of_nonneg] using hk
  have hhalf : ∀ᶠ k : ℕ in atTop, log (log k) ≤ (log k)/2 := by
    filter_upwards [(Real.isLittleO_log_id_atTop.comp_tendsto hlog).bound
      (by norm_num : (0:ℝ) < 1/2),hlog.eventually_gt_atTop 1] with k hk h
    simp only [Function.comp_apply,id,Real.norm_of_nonneg (log_pos h).le,
      Real.norm_of_nonneg (show 0 < log k by linarith).le] at hk
    linarith
  filter_upwards [hlog.eventually_ge_atTop T,hlog.eventually_gt_atTop 1,hsq,hhalf,
    eventually_gt_atTop 0] with k ht h1 hsq hhalf hk
  have hK : 0 < log k := by linarith
  intro t htl htu
  have hq : log k ≤ (k:ℝ)/log k := (le_div_iff₀ hK).mpr (by nlinarith)
  obtain ⟨h2,hl,hu⟩ := hT t (ht.trans (hq.trans htl))
  have ht0 : 0 < t := by linarith
  have ht1 := Real.log_le_log ht0 htu
  have ht2 := Real.log_le_log (by positivity) htl
  rw [Real.log_div (by positivity) hK.ne'] at ht2
  have hc : 0 ≤ (⌊t⌋₊.primeCounting : ℝ) := by positivity
  rw [div_le_iff₀ (by positivity),le_div_iff₀ hK]
  constructor <;> nlinarith

noncomputable def mults (k : ℕ) (K : ℝ) : Sites :=
  (Icc 1 ⌊K⌋₊).biUnion fun a => (Nat.primesLE ⌊(k:ℝ)/a⌋₊).image (fun p => a*p)

lemma mult_count {k : ℕ} {K : ℝ} (hK : 1 ≤ K) (hp : regular k K) :
    ((mults k K).card : ℝ) ≤ (8*k/K) * (1 + log K) := by
  have hK' : 0 < K := by linarith
  calc
    _ ≤ ∑ a ∈ Icc 1 ⌊K⌋₊, (((Nat.primesLE ⌊(k:ℝ)/a⌋₊).image (fun p => a*p)).card : ℝ) := by
      rw [← Nat.cast_sum]
      exact Nat.cast_le.mpr card_biUnion_le
    _ ≤ ∑ a ∈ Icc 1 ⌊K⌋₊, (8 * k / K) * (a:ℝ)⁻¹ := by
      refine sum_le_sum fun a ha => ?_
      obtain ⟨h1,h2⟩ := mem_Icc.mp ha
      have ha1 : (1:ℝ) ≤ a := by exact_mod_cast h1
      have ha2 : (a:ℝ) ≤ K := (Nat.le_floor_iff hK'.le).mp h2
      have h := (hp (k / (a:ℝ)) (div_le_div_of_nonneg_left (by positivity)
        (by linarith) ha2) (div_le_self (by positivity) ha1)).2
      refine (Nat.cast_le.mpr card_image_le).trans ?_
      rw [Nat.primesLE_card_eq_primeCounting]
      exact h.trans_eq (by ring)
    _ ≤ _ := by
      rw [← mul_sum]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      simpa only [harmonic_eq_sum_Icc,Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast]
        using harmonic_floor_le_one_add_log K hK

lemma contain {k y : ℕ} {K : ℝ} (hK : 0 < K) :
    middleSurvivors k y ⌊(k:ℝ)/K⌋₊ ⊆ k.smoothNumbersUpTo (y+1) ∪ mults k K := by
  intro i hi
  obtain ⟨he,hu⟩ := mem_filter.mp hi
  obtain ⟨h1,h2⟩ := mem_Icc.mp he
  by_cases h : i ∈ (y+1).smoothNumbers
  · exact mem_union_left _ (Nat.mem_smoothNumbersUpTo.mpr ⟨h2,h⟩)
  rw [Nat.mem_smoothNumbers'] at h
  push Not at h
  obtain ⟨p,hp,hdiv,hy⟩ := h
  have hp' : ⌊(k:ℝ)/K⌋₊ < p := by
    by_contra! hl
    exact hu p (mem_sdiff.mpr ⟨Nat.mem_primesLE.mpr ⟨hl,hp⟩,
      fun he => (not_le.mpr hy) (Nat.mem_primesLE.mp he).1⟩) hdiv
  obtain ⟨a,rfl⟩ := hdiv
  have ha : 0 < a := Nat.pos_of_mul_pos_left h1
  have hpa : (p:ℝ)*a ≤ k := by exact_mod_cast h2
  have hq := (div_lt_iff₀ hK).mp (Nat.floor_lt (by positivity) |>.mp hp')
  have hp0 : (0:ℝ) < p := by exact_mod_cast hp.pos
  have ha' : (a:ℝ) ≤ K := le_of_mul_le_mul_left (hpa.trans hq.le) hp0
  refine mem_union_right _ (mem_biUnion.mpr ⟨a,mem_Icc.mpr ⟨ha,Nat.le_floor ha'⟩,?_⟩)
  exact mem_image.mpr ⟨p,Nat.mem_primesLE.mpr
    ⟨Nat.le_floor ((le_div_iff₀ (by positivity)).mpr hpa),hp⟩,mul_comm _ _⟩

lemma middle_count {k y : ℕ} {K L : ℝ} (hK : 1 ≤ K) (hL : L = log K) (hl : 1 ≤ L)
    (hp : regular k K) (hs : ((k.smoothNumbersUpTo (y+1)).card : ℝ) ≤ k / K) :
    ((middleSurvivors k y ⌊(k:ℝ)/K⌋₊).card : ℝ) ≤ 17*k*L/K := by
  have hK' : 0 < K := by linarith
  refine (Nat.cast_le.mpr ((card_le_card (contain hK')).trans (card_union_le ..))).trans ?_
  rw [Nat.cast_add]
  refine (add_le_add hs (mult_count hK hp)).trans ?_
  rw [← hL]
  field_simp
  nlinarith

end RunSieve

end

section

/- A quantitative analytic upper bound using the Erdős–Rankin method. -/
open Finset Filter Real
namespace RunSieve

lemma room {k : ℕ} {K L R : ℝ} (hK : 0 < K) (hL : 1 ≤ L)
    (hR : 1 ≤ R) (hR' : R ≤ L)
    (hp : regular k K) (hbig : 4096 * L^2 ≤ K) :
    let X := 4096 * k * L^2 / (K*R)
    (k:ℝ) / K ≤ X ∧
      680 * k * L^2 / (K^2*R) ≤ ((large ⌊X⌋₊ ⌊(k:ℝ)/K⌋₊).card : ℝ) := by
  intro X
  have hl : k/K ≤ X := by
    unfold X
    field_simp
    nlinarith [mul_le_mul_of_nonneg_left (show R ≤ L^2 by nlinarith)
      (Nat.cast_nonneg (α := ℝ) k)]
  have hu : X ≤ k := by
    unfold X
    rw [div_le_iff₀ (show 0 < K*R by positivity)]
    have h' : 4096 * L^2 ≤ K*R := hbig.trans (by nlinarith)
    nlinarith [mul_le_mul_of_nonneg_left h' (Nat.cast_nonneg (α := ℝ) k)]
  have h1 := (hp X hl hu).1
  have h2 := (hp (k/K) le_rfl (hl.trans hu)).2
  let A := Nat.primesLE ⌊(k:ℝ)/K⌋₊
  let B := Nat.primesLE ⌊X⌋₊
  have hs : A ⊆ B := Nat.primesLE_mono (Nat.floor_mono hl)
  have he : ((large ⌊X⌋₊ ⌊(k:ℝ)/K⌋₊).card : ℝ) + ⌊(k:ℝ)/K⌋₊.primeCounting =
      (⌊X⌋₊.primeCounting : ℝ) := by
    rw [← Nat.primesLE_card_eq_primeCounting,← Nat.primesLE_card_eq_primeCounting,
      ← Nat.cast_add]
    exact congrArg (Nat.cast : ℕ → ℝ) (card_sdiff_add_card_eq_card hs)
  refine ⟨hl,?_⟩
  have h3 : 680 * k * L^2 / (K^2*R) + 8 * (k/K) / K ≤ X / (4*K) := by
    unfold X
    field_simp
    nlinarith [mul_le_mul_of_nonneg_left (show R ≤ L^2 by nlinarith)
      (Nat.cast_nonneg (α := ℝ) k)]
  linarith

lemma assemble {k : ℕ} {K L R : ℝ} (hk : 0 < k)
    (hK : K = log k) (hL : L = log K) (h1 : 1 ≤ L)
    (heq : R = log L) (hR : 1 ≤ R)
    (hbig : 4096 * L^2 ≤ K) (hp : regular k K)
    (hzeta : let d := 20*L/K
      d * ∑' n : ℕ, 1/(n:ℝ)^(1+d) ≤ 2) :
    (Erdos929.S k : ℝ) ≤ 4096 * k * L^2 / (K*R) := by
  let d := 20*L/K
  let y := ⌊exp (R/(2*d))⌋₊
  let z := ⌊(k:ℝ)/K⌋₊
  let X := 4096 * k * L^2 / (K*R)
  have h2 : 1 ≤ K := by nlinarith
  have hK0 : 0 < K := by linarith
  have hL0 : 0 < L := by linarith
  have hR' : R ≤ L := by linarith [Real.log_le_sub_one_of_pos hL0]
  have hd : 0 < d := by unfold d; positivity
  have hd' : d ≤ 1/2 := by unfold d; rw [div_le_iff₀ hK0]; nlinarith
  have he : K * d = 20 * L := by unfold d; field_simp
  have hy : y ≤ z := by
    refine Nat.floor_mono ?_
    rw [← Real.le_log_iff_exp_le (by positivity),Real.log_div (by positivity) hK0.ne', ← hK,← hL]
    rw [div_le_iff₀ (show 0 < 2*d by positivity)]
    nlinarith
  obtain ⟨hl,hr⟩ := room hK0 h1 hR hR' hp hbig
  have hz : z ≤ ⌊X⌋₊ := Nat.floor_mono hl
  have hs := rankin hk hK hL h2 h1 hd hd' he
    (y := y) (Nat.le_floor (by rw [Nat.cast_one]; exact Real.one_le_exp (by positivity)))
    (by rw [← heq]; exact Nat.floor_le (Real.exp_pos (R/(2*d))).le) hzeta
  have hm := middle_count h2 hL h1 hp hs
  have hy' : R / (2*d) ≤ weightProduct y 1 := by
    refine le_trans ?_ (lower_product y)
    rw [Real.le_log_iff_exp_le (by positivity)]
    exact (Nat.lt_floor_add_one _).le
  have hcost : ((middleSurvivors k y z).card : ℝ) ≤ (large ⌊X⌋₊ z).card * weightProduct y 1 := by
    refine hm.trans (le_trans ?_ (mul_le_mul hr hy' (by positivity) (by positivity)))
    unfold d
    field_simp
    any_goals norm_num
  exact (Nat.cast_le.mpr (three_ranges hy hz hcost)).trans (Nat.floor_le (by positivity))

theorem upper :
    ∀ᶠ k : ℕ in atTop, (Erdos929.S k : ℝ) ≤ 4096 * k * (log (log k))^2 / (log k * log (log (log k))) := by
  have hlog : Tendsto (fun k : ℕ => log k) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hl := Real.tendsto_log_atTop.comp hlog
  have h1 := hl.eventually_ge_atTop 1
  have h2 := (Real.isLittleO_pow_log_id_atTop (n := 2)).comp_tendsto hlog
  filter_upwards [eventually_gt_atTop 0, regular_atTop,zeta_control,h1,(Real.tendsto_log_atTop.comp hl).eventually_ge_atTop 1,
    h2.bound (by norm_num : (0:ℝ) < 1/4096), hlog.eventually_gt_atTop 1]
    with k hk hp hz h1 hR hb h3
  refine assemble hk rfl rfl h1 rfl hR ?_ hp hz
  simp only [Function.comp_apply,id,Real.norm_of_nonneg (sq_nonneg (log (log k))),
    Real.norm_of_nonneg (show 0 < log k by linarith).le] at hb
  linarith

end RunSieve

end


noncomputable def OMA.answer : ℕ → ℝ := fun k => (RunSieve.estimate k : ℝ)

open Filter Asymptotics in
theorem OMA.solution : Erdos929.erdos_929.parts.i.answer = OMA.answer →
    type_of% @Erdos929.erdos_929.parts.i := by
  intro h
  rw [h]
  exact EventuallyEq.isTheta (Eventually.of_forall fun k => by
    simp only [OMA.answer, RunSieve.estimate_eq])
