import FormalConjectures.ErdosProblems.«856»

/-!
# Harmonic supersaturation and a moment bound

For each set of integers give each incident equal-LCM k-tuple a
charge of k divided by its sum. Subtract these charges from the
harmonic mass, truncating below at zero. The Nth moment of this
quantity over the entire Boolean cube, raised to 1/N, gives a
factor-two estimate. One can replace N by any higher moment q,
with error factor 2^(N/q).

The underlying supersaturation inequality says that for every input
the total charge dominates its excess harmonic mass. In fact one can
repair the input at a cost bounded by that charge, by removing largest
elements. This gives no simpler asymptotic growth exponent.
-/

open Finset Filter Asymptotics
namespace HarmonicRepair

def patterns (k : ℕ) (A : Finset ℕ) :=
  (A.powersetCard k).filter fun S =>
    ∀ a ∈ S, ∀ b ∈ S, a ≠ b → ∀ x ∈ S, ∀ y ∈ S, x ≠ y → a.lcm b = x.lcm y

noncomputable def mass (A : Finset ℕ) := ∑ a ∈ A, (a : ℝ)⁻¹
noncomputable def cost (k : ℕ) (S : Finset ℕ) := (k : ℝ) / ∑ a ∈ S, (a : ℝ)
noncomputable def loss (k : ℕ) (A : Finset ℕ) := ∑ S ∈ patterns k A, cost k S
noncomputable def gain (k : ℕ) (A : Finset ℕ) := max (mass A - loss k A) 0
noncomputable def estimate (k N q : ℕ) :=
  (∑ A ∈ (Icc 1 N).powerset, gain k A ^ q) ^ ((q : ℝ)⁻¹)

variable {k N : ℕ} {A : Finset ℕ}

lemma clean (hk : 3 ≤ k) :
    patterns k A = ∅ ↔ ¬ Erdos856.HasEqualLcmTuple k A := by
  rw [← not_iff_not,not_not]
  change patterns k A ≠ ∅ ↔ _
  rw [← nonempty_iff_ne_empty]
  constructor
  · rintro ⟨S,hS⟩
    obtain ⟨hs,hp⟩ := mem_filter.mp hS
    obtain ⟨ha,hc⟩ := mem_powersetCard.mp hs
    obtain ⟨x,hx,y,hy,hxy⟩ := one_lt_card.mp (show 1 < #S by omega)
    exact ⟨S,ha,hc,x.lcm y,fun a ha b hb h => hp a ha b hb h x hx y hy hxy⟩
  · rintro ⟨S,hs,hc,L,hL⟩
    exact ⟨S,mem_filter.mpr ⟨mem_powersetCard.mpr ⟨hs,hc⟩,fun a ha b hb h x hx y hy g =>
      (hL a ha b hb h).trans (hL x hx y hy g).symm⟩⟩

lemma repair {A : Finset ℕ} (hk : 3 ≤ k) (hA : A ⊆ Icc 1 N) :
    ∃ B ⊆ A, ¬ Erdos856.HasEqualLcmTuple k B ∧ mass A ≤ mass B + loss k A := by
  by_cases he : patterns k A = ∅
  · exact ⟨A,Subset.rfl,(clean hk).mp he,by simp [loss,he]⟩
  obtain ⟨S,hS⟩ := nonempty_iff_ne_empty.mpr he
  obtain ⟨hs,hc⟩ := mem_powersetCard.mp (mem_filter.mp hS).1
  obtain ⟨a,ha,hm⟩ := exists_max_image S id (card_pos.mp (by omega))
  have hp : 0 < (a : ℝ) := by exact_mod_cast (mem_Icc.mp (hA (hs ha))).1
  have hcst : (a : ℝ)⁻¹ ≤ cost k S := by
    have hsum : 0 < ∑ x ∈ S, (x : ℝ) :=
      sum_pos' (fun i _ => Nat.cast_nonneg _) ⟨a,ha,hp⟩
    rw [cost, inv_eq_one_div, div_le_div_iff₀ hp hsum,one_mul]
    calc
      _ ≤ ∑ _x ∈ S, (a : ℝ) := sum_le_sum fun x hx => Nat.cast_le.mpr (hm x hx)
      _ = _ := by simp [hc]
  have ht : patterns k (A.erase a) ⊆ (patterns k A).erase S := by
    intro T hT
    obtain ⟨ht,hp⟩ := mem_filter.mp hT
    obtain ⟨hsub,heq⟩ := mem_powersetCard.mp ht
    refine mem_erase.mpr ⟨?_,mem_filter.mpr
      ⟨mem_powersetCard.mpr ⟨hsub.trans (erase_subset _ _),heq⟩,hp⟩⟩
    rintro rfl
    exact notMem_erase _ _ (hsub ha)
  have hl : cost k S + loss k (A.erase a) ≤ loss k A := by
    unfold loss
    rw [← add_sum_erase _ _ hS]
    exact add_le_add le_rfl (sum_le_sum_of_subset_of_nonneg ht (fun i _ _ => by
      unfold cost
      positivity))
  obtain ⟨B,hb,hh,hb'⟩ := repair hk ((erase_subset a A).trans hA)
  refine ⟨B,hb.trans (erase_subset _ _),hh,?_⟩
  have heq : (a : ℝ)⁻¹ + mass (A.erase a) = mass A :=
    add_sum_erase A (fun x => (x : ℝ)⁻¹) (hs ha)
  linarith
termination_by #A
decreasing_by exact card_lt_card (erase_ssubset (hs ha))

/-- A second supersaturation estimate charges only disjoint tuples.
On an interval [M,N] this forces at least M/k times the excess mass
in vertex-disjoint tuples, since each tuple has mass at most k/M. -/
lemma packing {A : Finset ℕ} (hk : 3 ≤ k) (hA : A ⊆ Icc 1 N) :
    ∃ D ⊆ patterns k A, (∀ S ∈ D, ∀ T ∈ D, S ≠ T → Disjoint S T) ∧
      mass A ≤ Erdos856.f k N + ∑ S ∈ D, mass S := by
  by_cases he : patterns k A = ∅
  · refine ⟨∅,empty_subset _,by simp,?_⟩
    rw [sum_empty,add_zero]
    exact Erdos856.sum_le_f hA ((clean hk).mp he)
  obtain ⟨S,hS⟩ := nonempty_iff_ne_empty.mpr he
  obtain ⟨hs,hc⟩ := mem_powersetCard.mp (mem_filter.mp hS).1
  have hlt : #(A \ S) < #A := by rw [card_sdiff_of_subset hs]; have := card_le_card hs; omega
  obtain ⟨D,hd,hdj,hw⟩ := packing hk ((show A \ S ⊆ A from sdiff_subset).trans hA)
  have sub (T) (ht : T ∈ D) : T ⊆ A \ S :=
    (mem_powersetCard.mp (mem_filter.mp (hd ht)).1).1
  have dj (T) (ht : T ∈ D) : Disjoint T S :=
    disjoint_left.mpr fun _ hx => (mem_sdiff.mp (sub T ht hx)).2
  have hn : S ∉ D := by
    intro h
    obtain ⟨a,ha⟩ := card_pos.mp (show 0 < #S by omega)
    exact disjoint_left.mp (dj S h) ha ha
  refine ⟨insert S D,insert_subset hS ?_,?_,?_⟩
  · intro T ht
    obtain ⟨h,hp⟩ := mem_filter.mp (hd ht)
    exact mem_filter.mpr ⟨mem_powersetCard.mpr
      ⟨(sub T ht).trans sdiff_subset,(mem_powersetCard.mp h).2⟩,hp⟩
  · intro X hx Y hy hne
    rcases mem_insert.mp hx with rfl|hX <;> rcases mem_insert.mp hy with rfl|hY
    · exact (hne rfl).elim
    · exact (dj _ hY).symm
    · exact dj _ hX
    · exact hdj _ hX _ hY hne
  · have hsum : mass (A \ S) + mass S = mass A := sum_sdiff hs
    rw [sum_insert hn]
    linarith
termination_by #A
decreasing_by exact hlt

lemma f_nonneg (hk : 3 ≤ k) (N : ℕ) : 0 ≤ Erdos856.f k N := by
  have h : ¬ Erdos856.HasEqualLcmTuple k ∅ := by
    rintro ⟨S,hS,hs,_⟩
    have := card_le_card hS
    simp only [card_empty] at this
    omega
  simpa using Erdos856.sum_le_f (N := N) (empty_subset _) h

lemma gain_le (hk : 3 ≤ k) (hA : A ⊆ Icc 1 N) : gain k A ≤ Erdos856.f k N := by
  obtain ⟨B,hb,hh,hm⟩ := repair hk hA
  exact max_le ((sub_le_iff_le_add.mpr hm).trans (Erdos856.sum_le_f (hb.trans hA) hh))
    (f_nonneg hk _)

lemma lower (hk : 3 ≤ k) (N q : ℕ) (hq : q ≠ 0) :
    Erdos856.f k N ≤ estimate k N q := by
  unfold Erdos856.f
  apply csSup_le
  · refine ⟨0,∅,empty_subset _,?_,by simp⟩
    rintro ⟨S,hS,hs,_⟩
    have := card_le_card hS
    simp only [card_empty] at this
    omega
  · rintro s ⟨A,hA,ha,rfl⟩
    have he : loss k A = 0 := by simp [loss,(clean hk).mpr ha]
    have hg : 0 ≤ gain k A := le_max_right _ _
    calc
      _ ≤ gain k A := by unfold gain; rw [he,sub_zero]; exact le_max_left _ _
      _ = (gain k A ^ q) ^ ((q : ℝ)⁻¹) := (Real.pow_rpow_inv_natCast hg hq).symm
      _ ≤ estimate k N q := by
        unfold estimate
        apply Real.rpow_le_rpow (pow_nonneg hg _) _ (by positivity)
        exact single_le_sum (f := fun B => gain k B ^ q)
          (fun _ _ => pow_nonneg (le_max_right _ _) _) (mem_powerset.mpr hA)

lemma upper (hk : 3 ≤ k) (N q : ℕ) (hq : q ≠ 0) :
    estimate k N q ≤ (2 : ℝ)^((N : ℝ)/q) * Erdos856.f k N := by
  have hf := f_nonneg hk N
  unfold estimate
  calc
    _ ≤ ((∑ _A ∈ (Icc 1 N).powerset, Erdos856.f k N ^ q) : ℝ) ^ ((q : ℝ)⁻¹) := by
      apply Real.rpow_le_rpow _ _ (by positivity)
      · exact sum_nonneg fun _ _ => pow_nonneg (le_max_right _ _) _
      · exact sum_le_sum fun A ha =>
          pow_le_pow_left₀ (le_max_right _ _) (gain_le hk (mem_powerset.mp ha)) _
    _ = _ := by
      rw [sum_const,nsmul_eq_mul,card_powerset,Nat.card_Icc,Nat.add_sub_cancel,
        Nat.cast_pow,Nat.cast_ofNat,Real.mul_rpow (by positivity) (by positivity),
        Real.pow_rpow_inv_natCast hf hq,div_eq_mul_inv,Real.rpow_natCast_mul (by norm_num)]

end HarmonicRepair

noncomputable def OMA.answer : ℕ → ℕ → ℝ := fun k N => HarmonicRepair.estimate k N N

theorem OMA.solution : Erdos856.erdos_856.answer = OMA.answer → type_of% @Erdos856.erdos_856 := by
  intro h
  rw [h]
  intro k hk
  constructor
  · refine IsBigO.of_bound 1 ?_
    filter_upwards [eventually_gt_atTop 0] with N hN
    have ht := HarmonicRepair.lower hk N N hN.ne'
    have hf := HarmonicRepair.f_nonneg hk N
    unfold OMA.answer
    rw [Real.norm_of_nonneg hf,one_mul,Real.norm_of_nonneg (hf.trans ht)]
    exact ht
  · refine IsBigO.of_bound 2 ?_
    filter_upwards [eventually_gt_atTop 0] with N hN
    have ht := HarmonicRepair.lower hk N N hN.ne'
    have hf := HarmonicRepair.f_nonneg hk N
    unfold OMA.answer
    rw [Real.norm_of_nonneg hf,Real.norm_of_nonneg (hf.trans ht)]
    simpa [div_self (show (N : ℝ) ≠ 0 by positivity)] using HarmonicRepair.upper hk N N hN.ne'
