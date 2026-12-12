import FormalConjectures.ErdosProblems.«452»

/-!
# Prime congruence covers for long intervals

We give an exact expression by a sieve over finite residue covers.
Each selected prime covers a single residue class of offsets.
Only the first CRT representative has to be tested for that cover.
No start points are enumerated or factorizations of the numbers
in the input interval required. The formula can be expensive.

A quantitative construction by disjoint primes gives a lower bound
with leading constant one at the scale log x / (log log x)².
-/

open Finset Filter Real
open scoped Classical ArithmeticFunction.omega Topology

namespace PrimeCovers
variable {x l n p t : ℕ} {P : Finset ℕ}

/-- Additive inverse, using natural representatives. -/
def opp (p z : ℕ) := p - z % p

lemma opp_dvd (p z : ℕ) (hp : 0 < p) : p ∣ z + opp p z := by
  have h := (Nat.mod_lt z hp).le
  rw [Nat.dvd_iff_mod_eq_zero,← Nat.mod_add_mod,opp,Nat.add_sub_of_le h,Nat.mod_self]

def family (P : Finset ℕ) := ∀ p ∈ P, Nat.Prime p

lemma nz (hp : family P) : ∀ p ∈ P, id p ≠ 0 := fun p h => (hp p h).ne_zero

lemma cop (hp : family P) : (P : Set ℕ).Pairwise (Function.onFun Nat.Coprime id) :=
  fun _ hi _ hj h => (Nat.coprime_primes (hp _ hi) (hp _ hj)).mpr h

noncomputable def shift (x : ℕ) (P : Finset ℕ) (r : ℕ → ℕ) :=
  if h : family P then
    (Nat.chineseRemainderOfFinset (fun p => opp p (x+r p)) id P (nz h) (cop h)).val
  else 0

lemma small (hp : family P) (r : ℕ → ℕ) : shift x P r < ∏ p ∈ P, p := by
  rw [shift,dif_pos hp]
  exact Nat.chineseRemainderOfFinset_lt_prod _ id (nz hp) (cop hp)

lemma divisible (hp : family P) (r : ℕ → ℕ) (h : p ∈ P) :
    p ∣ x + shift x P r + r p := by
  rw [shift,dif_pos hp,add_right_comm,Nat.modEq_zero_iff_dvd.symm]
  exact ((Nat.chineseRemainderOfFinset (fun p => opp p (x+r p)) id P
    (nz hp) (cop hp)).property p h |>.add_left _).trans
      (Nat.modEq_zero_iff_dvd.mpr (opp_dvd _ _ (hp _ h).pos))

lemma unique_mod {a b : ℕ} (hp : family P) (h : ∀ p ∈ P, a ≡ b [MOD p]) :
    a ≡ b [MOD ∏ p ∈ P, p] := by
  induction P using Finset.induction_on with
  | empty => simp [Nat.ModEq,Nat.mod_one]
  | @insert p P hn ih =>
    have hs : family P := fun _ he => hp _ (mem_insert_of_mem he)
    have hc : p.Coprime (∏ q ∈ P, q) := Nat.coprime_prod_right_iff.mpr (fun q hq =>
      (Nat.coprime_primes (hp _ (mem_insert_self ..)) (hs _ hq)).mpr
        (by rintro rfl;exact hn hq))
    rw [prod_insert hn,← Nat.modEq_and_modEq_iff_modEq_mul hc]
    exact ⟨h _ (mem_insert_self ..),ih hs (fun _ he => h _ (mem_insert_of_mem he))⟩

lemma first_shift (hp : family P) {r : ℕ → ℕ} (h : ∀ p ∈ P, p ∣ x+t+r p) :
    shift x P r ≤ t := by
  have he : shift x P r ≡ t [MOD ∏ p ∈ P, p] := by
    apply unique_mod hp
    intro p he
    apply Nat.ModEq.add_left_cancel' x
    apply Nat.ModEq.add_right_cancel' (r p)
    exact (Nat.modEq_zero_iff_dvd.mpr (divisible hp r he)).trans
      (Nat.modEq_zero_iff_dvd.mpr (h p he)).symm
  unfold Nat.ModEq at he
  rw [Nat.mod_eq_of_lt (small hp r)] at he
  exact he.trans_le (Nat.mod_le ..)

def hit (P : Finset ℕ) (r : ℕ → ℕ) (i : ℕ) := P.filter fun p => i ≡ r p [MOD p]

/-- The height of a covering column is its residue multiplicity. -/
def passes (x l : ℕ) (P : Finset ℕ) (r : ℕ → ℕ) : Prop :=
  shift x P r + l ≤ x + 1 ∧
  ∀ i < l, log (log (↑(x + shift x P r + i : ℕ))) < (#(hit P r i):ℝ)

def run (x l : ℕ) : Prop :=
  ∃ start, x ≤ start ∧ start + l ≤ 2*x+1 ∧
    ∀ n ∈ Ico start (start+l), log (log (n:ℝ)) < (ω n:ℝ)

lemma ll_mono {a b : ℕ} (ha : 2 ≤ a) (h : a ≤ b) :
    log (log a) ≤ log (log b) :=
  log_le_log (log_pos (by exact_mod_cast (by omega : 1 < a)))
    (log_le_log (by positivity) (by exact_mod_cast h))

lemma sound (hx : 0 < x) (hp : family P) {r : ℕ → ℕ} (h : passes x l P r) :
    run x l := by
  refine ⟨x+shift x P r,by omega,by have := h.1;omega,?_⟩
  intro n hn
  obtain ⟨hn,hlt⟩ := mem_Ico.mp hn
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le hn
  apply (h.2 i (by omega)).trans_le
  rw [ArithmeticFunction.cardDistinctFactors_eq_card_primeFactors]
  apply Nat.cast_le.mpr
  apply card_le_card
  intro p h
  obtain ⟨he,hi⟩ := mem_filter.mp h
  exact Nat.mem_primeFactors.mpr ⟨hp p he,Nat.modEq_zero_iff_dvd.mp
    ((hi.add_left _).trans (Nat.modEq_zero_iff_dvd.mpr (divisible hp r he))),by omega⟩

def pins (S : Finset (ℕ × ℕ)) (p : ℕ) :=
  (S.filter fun z => z.1 = p).sup Prod.snd

noncomputable def quota (n : ℕ) := ⌊log (log n)⌋₊ + 1

/-- It suffices to use at most l times the uniform quota many incidences. -/
noncomputable def tables (x l : ℕ) :=
  (((Nat.primesLE (2*x)) ×ˢ range l).powerset).filter fun S => #S ≤ l * quota (2*x)

noncomputable def count (x l : ℕ) :=
  #((tables x l).filter (fun S => passes x l (S.image Prod.fst) (pins S)))

lemma prime_table {S : Finset (ℕ × ℕ)} (h : S ∈ tables x l) : family (S.image Prod.fst) := by
  intro p hp
  obtain ⟨z,hz,rfl⟩ := mem_image.mp hp
  exact (Nat.mem_primesLE.mp (mem_product.mp
    ((mem_powerset.mp (mem_filter.mp h).1) hz)).1).2

lemma need {n : ℕ} (hn : 2 ≤ n) (h : log (log n) < (ω n:ℝ)) :
    quota n ≤ #n.primeFactors := by
  rw [ArithmeticFunction.cardDistinctFactors_eq_card_primeFactors] at h
  by_cases hp : 0 ≤ log (log n)
  · exact (Nat.floor_lt hp).mpr h
  have h1 : 1 < n := by omega
  have hne : n.primeFactors.Nonempty := by
    exact ⟨n.minFac,Nat.mem_primeFactors.mpr ⟨Nat.minFac_prime (by omega),
      Nat.minFac_dvd _,by omega⟩⟩
  rw [quota,Nat.floor_of_nonpos (not_le.mp hp).le]
  exact card_pos.mpr hne

lemma complete (hx : 0 < x) (h : run x l) : 0 < count x l := by
  obtain ⟨s,hs,he,hw⟩ := h
  have hn (i : ℕ) (hi : i < l) : 2 ≤ s+i := by
    by_contra! hlt
    have h1 := hw (s+i) (mem_Ico.mpr ⟨by omega,by omega⟩)
    rw [show s+i = 1 by omega] at h1
    simp [ArithmeticFunction.cardDistinctFactors_eq_card_primeFactors] at h1
  have hav (i : ℕ) (hi : i < l) : ∃ U ⊆ (s+i).primeFactors, #U = quota (s+i) :=
    exists_subset_card_eq (need (hn i hi) (hw _ (mem_Ico.mpr ⟨by omega,by omega⟩)))
  choose! U hU hu using hav
  let T (i : ℕ) := (U i).image (fun p => (p,i))
  let S := (range l).biUnion T
  have info {z : ℕ × ℕ} (hz : z ∈ S) :
      z.2 < l ∧ z.1.Prime ∧ z.1 ∣ s + z.2 := by
    obtain ⟨i,hi,ht⟩ := mem_biUnion.mp hz
    obtain ⟨p,hp,rfl⟩ := mem_image.mp ht
    obtain ⟨hpr,hd,_⟩ := Nat.mem_primeFactors.mp (hU i (mem_range.mp hi) hp)
    exact ⟨mem_range.mp hi,hpr,hd⟩
  have ht : S ∈ tables x l := by
    apply mem_filter.mpr
    constructor
    · apply mem_powerset.mpr
      intro z hz
      obtain ⟨hi,hpr,hd⟩ := info hz
      have hle := Nat.le_of_dvd (by omega : 0 < s+z.2) hd
      exact mem_product.mpr ⟨Nat.mem_primesLE.mpr ⟨by omega,hpr⟩,mem_range.mpr hi⟩
    · apply le_trans _ (le_of_eq (congrArg (· * quota (2*x)) (card_range l)))
      refine card_biUnion_le_card_mul _ _ _ ?_
      intro i hi
      have hi' := mem_range.mp hi
      apply card_image_le.trans
      rw [hu i hi']
      exact Nat.add_le_add_right (Nat.floor_mono (ll_mono (hn i hi') (by omega))) _
  let P := S.image Prod.fst
  have hP := prime_table ht
  have hdiv (p : ℕ) (hp : p ∈ P) : p ∣ s + pins S p := by
    obtain ⟨z,hz,eq⟩ := mem_image.mp hp
    have hne : (S.filter fun z => z.1=p).Nonempty := ⟨z,mem_filter.mpr ⟨hz,eq⟩⟩
    obtain ⟨y,hy,hy'⟩ := exists_mem_eq_sup _ hne Prod.snd
    rw [pins,hy',← (mem_filter.mp hy).2]
    exact (info (mem_filter.mp hy).1).2.2
  let d := shift x P (pins S)
  have hd : x + d ≤ s := by
    have hh := first_shift (x:=x) (t:=s-x) (r:=pins S) hP
      (fun p hp => by rw [Nat.add_sub_of_le hs]; exact hdiv p hp)
    change d ≤ s-x at hh
    omega
  refine card_pos.mpr ⟨S,mem_filter.mpr ⟨ht,?_,?_⟩⟩
  · change d+l ≤ x+1
    omega
  intro i hi
  have hsub : U i ⊆ hit P (pins S) i := by
    intro p hp
    have hmem : (p,i) ∈ S := mem_biUnion.mpr
      ⟨i,mem_range.mpr hi,mem_image.mpr ⟨p,hp,rfl⟩⟩
    have hP' : p ∈ P := mem_image.mpr ⟨(p,i),hmem,rfl⟩
    apply mem_filter.mpr
    exact ⟨hP',Nat.ModEq.add_left_cancel' s
      ((Nat.modEq_zero_iff_dvd.mpr (info hmem).2.2).trans
        (Nat.modEq_zero_iff_dvd.mpr (hdiv p hP')).symm)⟩
  have hu' : (U i).Nonempty := card_pos.mp (by rw [hu i hi,quota];omega)
  obtain ⟨p,hp⟩ := hu'
  obtain ⟨hp',hp''⟩ := mem_filter.mp (hsub hp)
  have hpdiv : p ∣ x + d + i := Nat.modEq_zero_iff_dvd.mp
    ((hp''.add_left _).trans (Nat.modEq_zero_iff_dvd.mpr (divisible hP (pins S) hp')))
  have h2 : 2 ≤ x+d+i := (hP p hp').two_le.trans (Nat.le_of_dvd (by omega) hpdiv)
  apply (ll_mono h2 (show x+d+i ≤ s+i by omega)).trans_lt
  apply lt_of_lt_of_le _ (Nat.cast_le.mpr (card_le_card hsub))
  rw [hu i hi,quota,Nat.cast_succ]
  exact Nat.lt_floor_add_one _

lemma length_iff : l ≤ Erdos452.largeOmegaIntervalLength x ↔ run x l := by
  have h0 : run x 0 := ⟨x,le_rfl,by omega,by simp⟩
  change l ≤ Nat.findGreatest (run x) (x+1) ↔ _
  constructor
  · intro h
    obtain ⟨s,hs,he,hw⟩ := Nat.findGreatest_spec (Nat.zero_le (x+1)) h0
    exact ⟨s,hs,by omega,fun n hn => hw n (mem_Ico.mpr
      ⟨(mem_Ico.mp hn).1,(mem_Ico.mp hn).2.trans_le (by omega)⟩)⟩
  · intro h
    exact Nat.le_findGreatest (by obtain ⟨s,hs,he,_⟩ := h;omega) h

lemma positive_iff (hx : 0 < x) : 0 < count x l ↔ l ≤ Erdos452.largeOmegaIntervalLength x := by
  rw [length_iff]
  refine ⟨?_,complete hx⟩
  intro h
  obtain ⟨S,hs⟩ := card_pos.mp h
  obtain ⟨ht,hp⟩ := mem_filter.mp hs
  exact sound hx (prime_table ht) hp

/-- Sum of the signs of the sparse cover counts. -/
noncomputable def sieve (x : ℕ) :=
  if x = 0 then 0 else #((range (x+1)).filter fun j => 0 < count x (j+1))

theorem exact_eval (x : ℕ) : Erdos452.largeOmegaIntervalLength x = sieve x := by
  by_cases hx : x = 0
  · subst x
    rw [sieve,if_pos rfl]
    by_contra hn
    obtain ⟨s,_,he,hw⟩ := (length_iff (x:=0) (l:=1)).mp (by omega)
    have ht := hw 0 (mem_Ico.mpr ⟨by omega,by omega⟩)
    simp at ht
  have hu : Erdos452.largeOmegaIntervalLength x ≤ x+1 := Nat.findGreatest_le _
  have hs : ((range (x+1)).filter fun j => 0 < count x (j+1)) =
      range (Erdos452.largeOmegaIntervalLength x) := by
    ext j
    rw [mem_filter,mem_range,mem_range,positive_iff (Nat.pos_of_ne_zero hx)]
    omega
  rw [sieve,if_neg hx,hs,card_range]

/-- A rectangular array of distinct small primes suffices, provided its
product leaves space to translate all columns inside the interval. -/
lemma array {y k : ℕ} (hx : 2 ≤ x) (hk : log (log (↑(2*x:ℕ))) < (k:ℝ))
    (hcard : l*k ≤ y.primeCounting) (hsize : y^(l*k) + l ≤ x+1) :
    l ≤ Erdos452.largeOmegaIntervalLength x := by
  let V := Fin l × Fin k
  have hc : Fintype.card V ≤ Fintype.card (↑y.primesLE) := by
    simpa [V,Nat.primesLE_card_eq_primeCounting] using hcard
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hc
  let f : V ↪ ℕ := e.trans (Function.Embedding.subtype _)
  let P := univ.map f
  have hP : P ⊆ y.primesLE := by
    intro p hp
    obtain ⟨a,_,rfl⟩ := mem_map.mp hp
    exact (e a).property
  have hp : family P := fun _ h => (Nat.mem_primesLE.mp (hP h)).2
  have hpow : (∏ p ∈ P, p) ≤ y^(l*k) := by
    have h := prod_le_pow_card P id y (fun _ h => (Nat.mem_primesLE.mp (hP h)).1)
    simpa [P,V] using h
  let r : ℕ → ℕ := Function.extend f (fun a => a.1.val) (fun _ => 0)
  have hr (a : V) : r (f a) = a.1.val := f.injective.extend_apply _ _ _
  apply length_iff.mpr
  apply sound (by omega) hp (r:=r)
  refine ⟨by have := (small (x:=x) hp r).trans_le hpow;omega,?_⟩
  intro i hi
  have hle : x + shift x P r + i ≤ 2*x := by
    have := (small (x:=x) hp r).trans_le hpow;omega
  apply (ll_mono (by omega) hle).trans_lt
  apply hk.trans_le
  apply Nat.cast_le.mpr
  rw [← Fintype.card_fin k,← card_univ]
  apply card_le_card_of_injOn (fun j => f (⟨i,hi⟩,j))
  · intro j _
    refine mem_filter.mpr ⟨mem_map.mpr ⟨_,mem_univ _,rfl⟩,?_⟩
    dsimp only
    rw [hr]
  · intro a _ b _ eq
    exact (Prod.mk.inj (f.injective eq)).2

lemma cheap_log {X : ℝ} (hx : 0 < X) : log X ≤ X/2 := by
  have h := Real.log_le_sub_one_of_pos (show 0 < X/2 by positivity)
  rw [Real.log_div hx.ne' (by norm_num)] at h
  linarith [Real.log_two_lt_d9]

lemma prime_supply {L : ℝ} (hL : 16 ≤ L) :
    L ≤ (Nat.primeCounting ⌊8*L⌋₊:ℝ) * (log L + 3) := by
  have hp : 0 < L := by linarith
  have h := Chebyshev.psi_ge' (by positivity : 0 ≤ 8*L)
  have hu := Chebyshev.psi_le_primeCounting_mul_log' (8*L)
  have he : L ≤ Chebyshev.psi (8*L) := by
    apply le_trans _ h
    have hm := mul_le_mul_of_nonneg_left Real.log_two_gt_d9.le (by linarith : 0 ≤ 8*L-1)
    linarith [cheap_log (by positivity : 0 < 8*L+2)]
  apply (he.trans hu).trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [Real.log_mul (by norm_num) hp.ne',show (8:ℝ) = 2^3 by norm_num,Real.log_pow]
  push_cast
  linarith [Real.log_two_lt_d9]

lemma quota_bound {x : ℕ} (hx : 16 ≤ log x) :
    (quota (2*x):ℝ) ≤ log (log x)+3 := by
  have hp : (0:ℝ) < x := by
    by_contra! h
    have : x = 0 := by exact_mod_cast le_antisymm h (by positivity : (0:ℝ) ≤ x)
    norm_num [this] at hx
  have h2 : log (↑(2*x:ℕ)) = log 2 + log x := by
    push_cast
    exact log_mul (by norm_num) hp.ne'
  have h3 : 1 ≤ log (↑(2*x:ℕ)) := by rw [h2]; linarith [log_two_gt_d9]
  have hl : log (log (↑(2*x:ℕ))) ≤ log (2 * log x) :=
    log_le_log (by linarith) (by rw [h2]; linarith [log_two_lt_d9])
  rw [log_mul (by norm_num) (by linarith)] at hl
  rw [quota,Nat.cast_succ]
  linarith [log_two_lt_d9,Nat.floor_le (Real.log_nonneg h3)]

/-- A finite lower bound, with all constants explicit. -/
theorem build {x l : ℕ} (hx : 16 ≤ log x) (hl : (l:ℝ)*(log (log x)+3)^2 ≤ log x - 1) :
    l ≤ Erdos452.largeOmegaIntervalLength x := by
  have hp : 2 ≤ x := by
    by_contra! he
    interval_cases x <;> norm_num at hx
  let L := log (x:ℝ)
  let B := log L + 3
  let y := ⌊8*L⌋₊
  let k := quota (2*x)
  have hL : 16 ≤ L := hx
  have hx' : (0:ℝ) < x := by positivity
  have hL' : 1 ≤ L := by linarith
  have hB : 1 ≤ B := by unfold B; linarith [log_nonneg hL']
  have hb : 0 < B := by linarith
  have hb' : (l:ℝ)*B^2 ≤ L-1 := hl
  have hk : (k:ℝ) ≤ B := quota_bound hx
  have he : (↑(l*k:ℕ):ℝ) * B ≤ L - 1 := by
    rw [Nat.cast_mul,mul_assoc]
    apply le_trans _ hb'
    rw [sq]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hk hb.le) (by positivity)
  apply array (k:=k) (y:=y) hp
  · rw [show k = quota (2*x) from rfl,quota,Nat.cast_succ]
    exact Nat.lt_floor_add_one _
  · exact_mod_cast (le_of_mul_le_mul_right
      (he.trans ((sub_le_self _ zero_le_one).trans (prime_supply hL))) hb)
  · have hy : (y:ℝ) ≤ exp B := by
      apply (Nat.floor_le (show 0 ≤ 8*L by linarith)).trans
      rw [← Real.log_le_iff_le_exp (by linarith : 0 < 8*L),Real.log_mul (by norm_num)
        (by linarith),show (8:ℝ) = 2^3 by norm_num,Real.log_pow]
      unfold B
      push_cast
      linarith [log_two_lt_d9]
    have hpow : (y:ℝ)^(l*k) ≤ (x:ℝ)/2 := by
      apply (pow_le_pow_left₀ (by positivity) hy _).trans
      rw [← exp_nat_mul,← Real.log_le_log_iff (exp_pos _) (by positivity),
        log_exp,Real.log_div hx'.ne' (by norm_num)]
      unfold L at he
      linarith [log_two_lt_d9]
    have hlt : (l:ℝ) ≤ (x:ℝ)/2 := by
      have h := le_mul_of_one_le_right (Nat.cast_nonneg (α:=ℝ) l)
        (one_le_pow₀ hB (n:=2))
      exact (h.trans hb').trans ((sub_le_self L zero_le_one).trans (cheap_log hx'))
    have hn : y^(l*k)+l ≤ x := by
      exact_mod_cast (by linarith : (y:ℝ)^(l*k)+l ≤ (x:ℝ))
    exact hn.trans (Nat.le_succ _)

/-- The disjoint-prime construction achieves leading constant at least one
on the log x / (log log x)² scale. No matching upper bound is asserted. -/
theorem lower (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ x : ℕ in atTop, (1-ε)*log x ≤
      (Erdos452.largeOmegaIntervalLength x:ℝ) * log (log x)^2 := by
  have ht : Tendsto (fun x : ℕ => log x) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have ht' := Real.tendsto_log_atTop.comp ht
  have hs := (isLittleO_log_rpow_rpow_atTop 2 (s:=1) (by norm_num)).bound
    (show 0 < ε/34 by positivity)
  filter_upwards [ht.eventually_ge_atTop 16,ht'.eventually_ge_atTop (max 1 (30/ε)),
    ht.eventually hs] with x hx hb hsmall
  let R := Erdos452.largeOmegaIntervalLength x
  let L := log (x:ℝ)
  let B := log L
  change max 1 (30/ε) ≤ B at hb
  have h₁ : 1 ≤ B := (le_max_left _ _).trans hb
  have h₂ : 30 ≤ B*ε := (div_le_iff₀ hε).mp ((le_max_right _ _).trans hb)
  have hL : 0 ≤ L := log_natCast_nonneg _
  have h3 : B^2 ≤ ε/34*L := by
    change ‖B^(2:ℝ)‖ ≤ ε/34*‖L^(1:ℝ)‖ at hsmall
    rwa [Real.rpow_two,Real.rpow_one,Real.norm_eq_abs,Real.norm_eq_abs,
      abs_of_nonneg (sq_nonneg _),abs_of_nonneg hL] at hsmall
  have hlarge : L - 1 < ((R:ℝ)+1)*(B+3)^2 := by
    by_contra! hn
    have hh : R+1 ≤ R := build hx (by rw [Nat.cast_add,Nat.cast_one]; exact hn)
    omega
  have hgap : 6*B+9 ≤ ε/2*B^2 := by
    linarith [mul_le_mul_of_nonneg_right h₂ (by linarith : 0 ≤ B)]
  have hsize : (B+3)^2+1 ≤ ε/2*L := by
    nlinarith [mul_le_mul_of_nonneg_right h₁ (by linarith : 0 ≤ B)]
  change (1-ε)*L ≤ (R:ℝ)*B^2
  by_contra! h
  have hl : (R:ℝ)*B^2 ≤ L := h.le.trans (by nlinarith)
  linarith only [h,hlarge,hsize,mul_le_mul_of_nonneg_left hgap (Nat.cast_nonneg (α:=ℝ) R),
    mul_le_mul_of_nonneg_left hl (by positivity : 0 ≤ ε/2)]

end PrimeCovers

noncomputable def OMA.answer : ℕ → ℕ := PrimeCovers.sieve

theorem OMA.solution :
    Erdos452.erdos_452.answer = OMA.answer → type_of% @Erdos452.erdos_452 := by
  intro h
  rw [h]
  exact funext PrimeCovers.exact_eval
