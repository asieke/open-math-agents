import OMAStatements.S_mo_87386
import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Combinatorics.Hall.Basic

namespace OMA.S_mo_87386

lemma increasing_eq : increasing = {inc 0, inc 1, inc 2} := by decide +kernel

lemma repeated_eq : repeated = {zig 0, zig 1, zig 2, zig 3} := by decide +kernel

lemma part4 : IsGreatest (objectives increasing (fun _ => 1/5)) (1/5) := by
  rw [increasing_eq]
  have h01 : inc 0 ≠ inc 1 := by decide
  have h02 : inc 0 ≠ inc 2 := by decide
  have h12 : inc 1 ≠ inc 2 := by decide
  constructor
  · refine ⟨fun t => if t = inc 0 then 1/5 else 0, ⟨?_, ?_⟩, ?_⟩
    · intro t _; dsimp only; split_ifs <;> norm_num
    · intro a
      rw [Finset.sum_insert (by simp [h01, h02]), Finset.sum_insert (by simp [h12]),
        Finset.sum_singleton]
      simp only [if_neg h01.symm, if_neg h02.symm]
      have : multiplicity (inc 0) a ≤ 1 := by revert a; decide
      have : (multiplicity (inc 0) a : ℝ) ≤ 1 := by exact_mod_cast this
      simp only [if_true]
      nlinarith
    · rw [Finset.sum_insert (by simp [h01, h02]), Finset.sum_insert (by simp [h12]),
        Finset.sum_singleton]
      simp [h01.symm, h02.symm]
  · rintro r ⟨x, ⟨hx0, hx⟩, rfl⟩
    have := hx 2
    rw [Finset.sum_insert (by simp [h01, h02]), Finset.sum_insert (by simp [h12]),
        Finset.sum_singleton] at this ⊢
    have e0 : multiplicity (inc 0) 2 = 1 := by decide
    have e1 : multiplicity (inc 1) 2 = 1 := by decide
    have e2 : multiplicity (inc 2) 2 = 1 := by decide
    simp only [e0, e1, e2] at this
    push_cast at this
    linarith

lemma part5 : IsGreatest (objectives repeated (fun _ => 1/5)) (23/80) := by
  rw [repeated_eq]
  have h01 : zig 0 ≠ zig 1 := by decide
  have h02 : zig 0 ≠ zig 2 := by decide
  have h03 : zig 0 ≠ zig 3 := by decide
  have h12 : zig 1 ≠ zig 2 := by decide
  have h13 : zig 1 ≠ zig 3 := by decide
  have h23 : zig 2 ≠ zig 3 := by decide
  have hs : ∀ f : Pattern → ℝ, ∑ t ∈ ({zig 0, zig 1, zig 2, zig 3} : Finset Pattern), f t
      = f (zig 0) + f (zig 1) + f (zig 2) + f (zig 3) := by
    intro f
    rw [Finset.sum_insert (by simp [h01, h02, h03]), Finset.sum_insert (by simp [h12, h13]),
      Finset.sum_insert (by simp [h23]), Finset.sum_singleton]
    ring
  constructor
  · refine ⟨fun t => if t = zig 0 then 1/10 else if t = zig 1 then 1/20 else
      if t = zig 2 then 3/40 else 1/16, ⟨?_, ?_⟩, ?_⟩
    · intro t _; dsimp only; split_ifs <;> norm_num
    · intro a
      rw [hs]
      simp only [if_true, if_neg h01.symm, if_neg h02.symm, if_neg h03.symm,
        if_neg h12.symm, if_neg h13.symm, if_neg h23.symm]
      have key : 8 * multiplicity (zig 0) a + 4 * multiplicity (zig 1) a +
          6 * multiplicity (zig 2) a + 5 * multiplicity (zig 3) a ≤ 16 := by revert a; decide
      have key' : (8 * multiplicity (zig 0) a + 4 * multiplicity (zig 1) a +
          6 * multiplicity (zig 2) a + 5 * multiplicity (zig 3) a : ℕ) ≤ (16 : ℝ) := by
        exact_mod_cast key
      push_cast at key'
      linarith
    · rw [hs]
      simp only [if_true, if_neg h01.symm, if_neg h02.symm, if_neg h03.symm,
        if_neg h12.symm, if_neg h13.symm, if_neg h23.symm]
      norm_num
  · rintro r ⟨x, ⟨hx0, hx⟩, rfl⟩
    have c0 := hx 0
    have c1 := hx 1
    have c2 := hx 2
    have c3 := hx 3
    rw [hs] at c0 c1 c2 c3 ⊢
    have p0 := hx0 (zig 0) (by simp)
    have p1 := hx0 (zig 1) (by simp)
    have p2 := hx0 (zig 2) (by simp)
    have p3 := hx0 (zig 3) (by simp)
    simp only [show multiplicity (zig 0) 0 = 2 from rfl, show multiplicity (zig 1) 0 = 0 from rfl,
      show multiplicity (zig 2) 0 = 0 from rfl, show multiplicity (zig 3) 0 = 0 from rfl,
      show multiplicity (zig 0) 1 = 1 from rfl, show multiplicity (zig 1) 1 = 2 from rfl,
      show multiplicity (zig 2) 1 = 0 from rfl, show multiplicity (zig 3) 1 = 0 from rfl,
      show multiplicity (zig 0) 2 = 0 from rfl, show multiplicity (zig 1) 2 = 1 from rfl,
      show multiplicity (zig 2) 2 = 2 from rfl, show multiplicity (zig 3) 2 = 0 from rfl,
      show multiplicity (zig 0) 3 = 0 from rfl, show multiplicity (zig 1) 3 = 0 from rfl,
      show multiplicity (zig 2) 3 = 1 from rfl, show multiplicity (zig 3) 3 = 2 from rfl] at c0 c1 c2 c3
    push_cast at c0 c1 c2 c3
    linarith


lemma posDisj_iff {n : ℕ} (S : Finset (Triple n)) : positionDisjoint S ↔
    ∀ v ∈ S, ∀ u ∈ S, v ≠ u → Disjoint (footprint v) (footprint u) := by
  unfold positionDisjoint
  simp only [Finset.disjoint_left, footprint, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro h v hv u hu hne x ⟨i, rfl⟩ ⟨j, hj⟩
    exact h v hv u hu hne i j hj.symm
  · intro h v hv u hu hne i j hij
    exact h v hv u hu hne ⟨i, rfl⟩ ⟨j, hij.symm⟩

lemma posDisj_mono {n : ℕ} {S T : Finset (Triple n)} (h : positionDisjoint S) (hT : T ⊆ S) :
    positionDisjoint T := fun v hv u hu hne => h v (hT hv) u (hT hu) hne

lemma fp_ne {n : ℕ} (v : Triple n) : ¬ Disjoint (footprint v) (footprint v) := by
  intro h
  rw [disjoint_self, Finset.bot_eq_empty] at h
  have : v 0 ∈ footprint v := by simp [footprint]
  rw [h] at this
  simp at this

lemma best_ach {n : ℕ} (l : List (Triple n)) : ∀ used, ∃ S : Finset (Triple n),
    S ⊆ l.toFinset ∧ positionDisjoint S ∧ (∀ v ∈ S, Disjoint (footprint v) used) ∧
    S.card = best l used := by
  induction l with
  | nil =>
    intro used
    exact ⟨∅, by simp, by simp [positionDisjoint], by simp, by simp [best]⟩
  | cons v rest ih =>
    intro used
    by_cases hd : Disjoint (footprint v) used
    · simp only [best, if_pos hd]
      rcases le_total (best rest used) (1 + best rest (used ∪ footprint v)) with h | h
      · rw [max_eq_right h]
        obtain ⟨S, hS, hpd, hdu, hc⟩ := ih (used ∪ footprint v)
        have hvS : v ∉ S := by
          intro hv
          exact fp_ne v ((hdu v hv).mono_right Finset.subset_union_right)
        refine ⟨insert v S, ?_, ?_, ?_, ?_⟩
        · rw [List.toFinset_cons]; exact Finset.insert_subset_insert _ hS
        · rw [posDisj_iff] at hpd ⊢
          intro x hx y hy hne
          rw [Finset.mem_insert] at hx hy
          rcases hx with rfl | hx <;> rcases hy with rfl | hy
          · exact absurd rfl hne
          · exact ((hdu y hy).mono_right Finset.subset_union_right).symm
          · exact (hdu x hx).mono_right Finset.subset_union_right
          · exact hpd x hx y hy hne
        · intro x hx
          rw [Finset.mem_insert] at hx
          rcases hx with rfl | hx
          · exact hd
          · exact (hdu x hx).mono_right Finset.subset_union_left
        · rw [Finset.card_insert_of_notMem hvS, hc]; omega
      · rw [max_eq_left h]
        obtain ⟨S, hS, hpd, hdu, hc⟩ := ih used
        refine ⟨S, ?_, hpd, hdu, hc⟩
        rw [List.toFinset_cons]; exact hS.trans (Finset.subset_insert _ _)
    · simp only [best, if_neg hd]
      obtain ⟨S, hS, hpd, hdu, hc⟩ := ih used
      refine ⟨S, ?_, hpd, hdu, hc⟩
      rw [List.toFinset_cons]; exact hS.trans (Finset.subset_insert _ _)

lemma best_ub {n : ℕ} (l : List (Triple n)) : ∀ used (S : Finset (Triple n)),
    S ⊆ l.toFinset → positionDisjoint S → (∀ v ∈ S, Disjoint (footprint v) used) →
    S.card ≤ best l used := by
  induction l with
  | nil =>
    intro used S hS _ _
    simp at hS
    simp [hS]
  | cons v rest ih =>
    intro used S hS hpd hdu
    rw [List.toFinset_cons] at hS
    by_cases hvS : v ∈ S
    · have hd : Disjoint (footprint v) used := hdu v hvS
      simp only [best, if_pos hd]
      refine le_trans ?_ (le_max_right _ _)
      have := ih (used ∪ footprint v) (S.erase v) ?_ (posDisj_mono hpd (Finset.erase_subset _ _)) ?_
      · rw [← Finset.card_erase_add_one hvS]; omega
      · intro x hx
        rw [Finset.mem_erase] at hx
        have := hS hx.2
        rw [Finset.mem_insert] at this
        exact this.resolve_left hx.1
      · intro x hx
        rw [Finset.mem_erase] at hx
        rw [Finset.disjoint_union_right]
        exact ⟨hdu x hx.2, (posDisj_iff S).1 hpd x hx.2 v hvS hx.1⟩
    · have hS' : S ⊆ rest.toFinset := by
        intro x hx
        have := hS hx
        rw [Finset.mem_insert] at this
        rcases this with rfl | h
        · exact absurd hx hvS
        · exact h
      have := ih used S hS' hpd hdu
      by_cases hd : Disjoint (footprint v) used
      · simp only [best, if_pos hd]; exact le_max_of_le_left this
      · simp only [best, if_neg hd]; exact this

lemma part2 : ∀ (n : ℕ) (w : Fin n → Letter) (F : Finset Pattern) (l : List (Triple n)),
      l.toFinset = occurs w F → best l ∅ = packing w F := by
  intro n w F l hl
  classical
  unfold packing
  apply le_antisymm
  · obtain ⟨S, hS, hpd, -, hc⟩ := best_ach l ∅
    rw [← hc]
    apply Finset.le_sup
    rw [Finset.mem_filter, Finset.mem_powerset]
    exact ⟨hl ▸ hS, hpd⟩
  · apply Finset.sup_le
    intro S hS
    rw [Finset.mem_filter, Finset.mem_powerset] at hS
    exact best_ub l ∅ S (hl ▸ hS.1) hS.2 (by simp)

/-! Part 1 -/

def cA (w : ℕ → Letter) (t : Pattern) (n : ℕ) : ℕ :=
  ∑ i ∈ Finset.range n, if w i = t 0 then 1 else 0
def cB (w : ℕ → Letter) (t : Pattern) (n : ℕ) : ℕ :=
  ∑ j ∈ Finset.range n, if w j = t 1 then cA w t j else 0
def cC (w : ℕ → Letter) (t : Pattern) (n : ℕ) : ℕ :=
  ∑ k ∈ Finset.range n, if w k = t 2 then cB w t k else 0

lemma scan_eq (w : ℕ → Letter) (t : Pattern) (n : ℕ) :
    scan w t n = (cA w t n, cB w t n, cC w t n) := by
  induction n with
  | zero => simp [scan, cA, cB, cC]
  | succ n ih =>
    simp only [scan, ih, cA, cB, cC, Finset.sum_range_succ]

lemma cC_card (w : ℕ → Letter) (t : Pattern) (n : ℕ) :
    cC w t n = (Finset.univ.filter fun v : Triple n =>
      StrictMono v ∧ wordPrefix w n ∘ v = t).card := by
  classical
  let T : Finset (Σ _ : ℕ, Σ _ : ℕ, ℕ) :=
    ((Finset.range n).filter (fun k => w k = t 2)).sigma (fun k =>
      ((Finset.range k).filter (fun j => w j = t 1)).sigma (fun j =>
        (Finset.range j).filter (fun i => w i = t 0)))
  have hT : cC w t n = T.card := by
    simp only [T, Finset.card_sigma, cC, cB, cA, Finset.sum_filter, Finset.card_filter]
  rw [hT]
  let f : Triple n → (Σ _ : ℕ, Σ _ : ℕ, ℕ) := fun v => ⟨(v 2 : ℕ), (v 1 : ℕ), (v 0 : ℕ)⟩
  have finj : Function.Injective f := by
    intro u v h
    simp only [f, Sigma.mk.injEq, heq_eq_eq] at h
    obtain ⟨h2, h1, h0⟩ := h
    funext r
    fin_cases r
    · exact Fin.ext h0
    · exact Fin.ext h1
    · exact Fin.ext h2
  rw [← Finset.card_image_of_injective _ finj]
  congr 1
  ext ⟨k, j, i⟩
  simp only [T, f, Finset.mem_sigma, Finset.mem_filter, Finset.mem_range, Finset.mem_image,
    Finset.mem_univ, true_and, Sigma.mk.injEq, heq_eq_eq]
  constructor
  · rintro ⟨⟨hk, hk2⟩, ⟨hj, hj1⟩, ⟨hi, hi0⟩⟩
    refine ⟨![⟨i, by omega⟩, ⟨j, by omega⟩, ⟨k, hk⟩], ⟨?_, ?_⟩, ?_⟩
    · rw [Fin.strictMono_iff_lt_succ]
      intro r
      fin_cases r
      · show (⟨i, _⟩ : Fin n) < ⟨j, _⟩
        exact hi
      · show (⟨j, _⟩ : Fin n) < ⟨k, _⟩
        exact hj
    · funext r
      fin_cases r
      · exact hi0
      · exact hj1
      · exact hk2
    · simp
  · rintro ⟨v, ⟨hv, hvt⟩, h2, h1, h0⟩
    subst h2 h1 h0
    have e : ∀ r, w (v r) = t r := fun r => congrFun hvt r
    have l01 : v 0 < v 1 := hv (by decide)
    have l12 : v 1 < v 2 := hv (by decide)
    exact ⟨⟨(v 2).isLt, e 2⟩, ⟨l12, e 1⟩, ⟨l01, e 0⟩⟩

lemma part1 : ∀ (w : ℕ → Letter) (F : Finset Pattern) (n : ℕ),
      overlapCount w F n = (occurs (wordPrefix w n) F).card := by
  intro w F n
  classical
  unfold overlapCount occurs
  rw [Finset.card_eq_sum_card_fiberwise (f := fun v => wordPrefix w n ∘ v) (t := F)]
  · apply Finset.sum_congr rfl
    intro t ht
    rw [scan_eq]
    show cC w t n = _
    rw [cC_card, Finset.filter_filter]
    congr 1
    apply Finset.filter_congr
    intro v _
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨⟨h1, h2 ▸ ht⟩, h2⟩
    · rintro ⟨⟨h1, _⟩, h2⟩; exact ⟨h1, h2⟩
  · intro v hv
    simp only [Finset.coe_filter, Set.mem_ofPred_eq, Finset.mem_univ, true_and] at hv
    exact hv.2


open Filter Topology Finset Asymptotics

lemma tendsto_sum_pow_atTop (k : ℕ) (hk : 1 ≤ k) :
    Tendsto (fun n : ℕ => ∑ m ∈ range n, (m : ℝ) ^ k) atTop atTop := by
  have h : Tendsto (fun n : ℕ => (((n - 1 : ℕ)) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_sub_atTop_nat 1)
  refine tendsto_atTop_mono (fun n => ?_) h
  rcases n with _ | n
  · simp
  · simp only [Nat.add_sub_cancel]
    have h1 : ((n : ℕ) : ℝ) ^ k ≤ ∑ m ∈ range (n + 1), (m : ℝ) ^ k :=
      single_le_sum (f := fun m : ℕ => (m : ℝ) ^ k) (fun _ _ => by positivity)
        (mem_range.2 (Nat.lt_succ_self n))
    have h2 : (n : ℝ) ≤ (n : ℝ) ^ k := by
      have := Nat.le_self_pow (by omega : k ≠ 0) n
      exact_mod_cast this
    linarith

lemma sumO (k : ℕ) (hk : 1 ≤ k) (f : ℕ → ℝ) (hf : f =o[atTop] (fun m : ℕ => (m : ℝ) ^ k)) :
    Tendsto (fun n : ℕ => (∑ m ∈ range n, f m) / (n : ℝ) ^ (k + 1)) atTop (𝓝 0) := by
  have h1 := hf.sum_range (fun m => by positivity) (tendsto_sum_pow_atTop k hk)
  have h2 : (fun n : ℕ => ∑ m ∈ range n, (m : ℝ) ^ k) =O[atTop] (fun n : ℕ => (n : ℝ) ^ (k + 1)) := by
    refine IsBigO.of_bound 1 (Eventually.of_forall fun n => ?_)
    rw [Real.norm_of_nonneg (sum_nonneg (fun _ _ => by positivity)),
      Real.norm_of_nonneg (by positivity), one_mul]
    calc ∑ m ∈ range n, (m : ℝ) ^ k ≤ ∑ m ∈ range n, (n : ℝ) ^ k := by
          apply sum_le_sum
          intro m hm
          have : (m : ℝ) ≤ n := by exact_mod_cast (mem_range.1 hm).le
          gcongr
      _ = (n : ℝ) ^ (k + 1) := by simp [pow_succ]; ring
  exact (h1.trans_isBigO h2).tendsto_div_nhds_zero

lemma sum_id_formula (n : ℕ) : ∑ m ∈ range n, (m : ℝ) ^ 1 = n * (n - 1) / 2 := by
  induction n with
  | zero => simp
  | succ n ih => rw [sum_range_succ, ih]; push_cast; ring

lemma sum_sq_formula (n : ℕ) : ∑ m ∈ range n, (m : ℝ) ^ 2 = (n - 1) * n * (2 * n - 1) / 6 := by
  induction n with
  | zero => simp
  | succ n ih => rw [sum_range_succ, ih]; push_cast; ring

lemma tendsto_inv_nat : Tendsto (fun n : ℕ => (1 : ℝ) / n) atTop (𝓝 0) :=
  tendsto_one_div_atTop_nhds_zero_nat

lemma pow_lim1 : Tendsto (fun n : ℕ => (∑ m ∈ range n, (m : ℝ) ^ 1) / (n : ℝ) ^ (1 + 1))
    atTop (𝓝 (1 / ((1 : ℕ) + 1 : ℝ))) := by
  have : Tendsto (fun n : ℕ => (1 - (1 : ℝ) / n) / 2) atTop (𝓝 ((1 - 0) / 2)) :=
    (tendsto_const_nhds.sub tendsto_inv_nat).div_const 2
  refine (this.congr' ?_).trans (by norm_num)
  filter_upwards [eventually_gt_atTop 0] with n hn
  rw [sum_id_formula]
  have : (n : ℝ) ≠ 0 := by positivity
  field_simp
  ring

lemma pow_lim2 : Tendsto (fun n : ℕ => (∑ m ∈ range n, (m : ℝ) ^ 2) / (n : ℝ) ^ (2 + 1))
    atTop (𝓝 (1 / ((2 : ℕ) + 1 : ℝ))) := by
  have : Tendsto (fun n : ℕ => (1 - (1 : ℝ) / n) * (2 - 1 / n) / 6) atTop
      (𝓝 ((1 - 0) * (2 - 0) / 6)) :=
    ((tendsto_const_nhds.sub tendsto_inv_nat).mul
      (tendsto_const_nhds.sub tendsto_inv_nat)).div_const 6
  refine (this.congr' ?_).trans (by norm_num)
  filter_upwards [eventually_gt_atTop 0] with n hn
  rw [sum_sq_formula]
  have : (n : ℝ) ≠ 0 := by positivity
  field_simp
  ring

lemma littleO_of_tendsto (k : ℕ) (u : ℕ → ℝ) (α : ℝ)
    (h : Tendsto (fun m : ℕ => u m / (m : ℝ) ^ k) atTop (𝓝 α)) :
    (fun m : ℕ => u m - α * (m : ℝ) ^ k) =o[atTop] (fun m : ℕ => (m : ℝ) ^ k) := by
  rw [isLittleO_iff_tendsto']
  · have : Tendsto (fun m : ℕ => u m / (m : ℝ) ^ k - α) atTop (𝓝 0) := by
      simpa using h.sub_const α
    refine this.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with m hm
    have : (m : ℝ) ^ k ≠ 0 := by positivity
    field_simp
  · filter_upwards [eventually_gt_atTop 0] with m hm
    intro h0
    have : (m : ℝ) ^ k ≠ 0 := by positivity
    exact absurd h0 this

lemma G (k : ℕ) (hk : 1 ≤ k)
    (hpow : Tendsto (fun n : ℕ => (∑ m ∈ range n, (m : ℝ) ^ k) / (n : ℝ) ^ (k + 1))
      atTop (𝓝 (1 / ((k : ℕ) + 1 : ℝ))))
    (u : ℕ → ℝ) (α : ℝ) (h : Tendsto (fun m : ℕ => u m / (m : ℝ) ^ k) atTop (𝓝 α)) :
    Tendsto (fun n : ℕ => (∑ m ∈ range n, u m) / (n : ℝ) ^ (k + 1)) atTop
      (𝓝 (α / ((k : ℕ) + 1 : ℝ))) := by
  have h0 := sumO k hk _ (littleO_of_tendsto k u α h)
  have h1 := (hpow.const_mul α).add h0
  rw [mul_one_div, add_zero] at h1
  refine h1.congr (fun n => ?_)
  rw [sum_sub_distrib, ← mul_sum]
  ring

/-- Level step. -/
lemma level (d : ℕ) (hd : d = 1 ∨ d = 2) (I : ℕ → ℝ) (hI0 : ∀ m, 0 ≤ I m) (hI1 : ∀ m, I m ≤ 1)
    (q : ℝ) (hS : Tendsto (fun n : ℕ => (∑ m ∈ range n, I m) / (n : ℝ)) atTop (𝓝 q))
    (Y : ℕ → ℝ) (y : ℝ) (hY : Tendsto (fun n : ℕ => Y n / (n : ℝ) ^ d) atTop (𝓝 y)) :
    Tendsto (fun n : ℕ => (∑ m ∈ range n, I m * Y m) / (n : ℝ) ^ (d + 1)) atTop
      (𝓝 (q * y / ((d : ℕ) + 1 : ℝ))) := by
  set S : ℕ → ℝ := fun n => ∑ m ∈ range n, I m with hSdef
  -- error part
  have herr : Tendsto (fun n : ℕ => (∑ m ∈ range n, I m * (Y m - y * (m : ℝ) ^ d)) /
      (n : ℝ) ^ (d + 1)) atTop (𝓝 0) := by
    apply sumO d (by omega)
    have hO : I =O[atTop] (fun _ : ℕ => (1 : ℝ)) := by
      refine IsBigO.of_bound 1 (Eventually.of_forall fun m => ?_)
      rw [Real.norm_of_nonneg (hI0 m)]; simpa using hI1 m
    have := hO.mul_isLittleO (littleO_of_tendsto d Y y hY)
    simpa using this
  -- shifted S
  have hS1 : Tendsto (fun m : ℕ => S (m + 1) / ((m : ℝ) + 1)) atTop (𝓝 q) := by
    have := hS.comp (tendsto_add_atTop_nat 1)
    refine this.congr (fun m => ?_)
    simp [S]
  have hratio : Tendsto (fun m : ℕ => ((m : ℝ) + 1) / m) atTop (𝓝 1) := by
    have : Tendsto (fun m : ℕ => (1 : ℝ) + 1 / m) atTop (𝓝 (1 + 0)) :=
      tendsto_const_nhds.add tendsto_inv_nat
    rw [add_zero] at this
    refine this.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with m hm
    have : (m : ℝ) ≠ 0 := by positivity
    field_simp
  -- main part T_d / n^(d+1) → q/(d+1)
  have hT : Tendsto (fun n : ℕ => (∑ m ∈ range n, I m * (m : ℝ) ^ d) / (n : ℝ) ^ (d + 1)) atTop
      (𝓝 (q / ((d : ℕ) + 1 : ℝ))) := by
    rcases hd with rfl | rfl
    · have abel : ∀ n : ℕ, ∑ m ∈ range n, I m * (m : ℝ) ^ 1 =
          S n * n - ∑ m ∈ range n, S (m + 1) := by
        intro n
        induction n with
        | zero => simp [S]
        | succ n ih =>
          rw [sum_range_succ, ih, sum_range_succ]
          simp only [S, sum_range_succ]
          push_cast; ring
      have hG := G 1 le_rfl pow_lim1 (fun m => S (m + 1)) q (by
        have := hS1.mul hratio
        rw [mul_one] at this
        refine this.congr' ?_
        filter_upwards [eventually_gt_atTop 0] with m hm
        have : (m : ℝ) ≠ 0 := by positivity
        field_simp)
      have := hS.sub hG
      refine (this.congr' ?_).trans (by norm_num; ring_nf)
      filter_upwards [eventually_gt_atTop 0] with n hn
      rw [abel]
      have : (n : ℝ) ≠ 0 := by positivity
      field_simp
      simp only [S]
      ring
    · have abel : ∀ n : ℕ, ∑ m ∈ range n, I m * (m : ℝ) ^ 2 =
          S n * n ^ 2 - ∑ m ∈ range n, S (m + 1) * (2 * m + 1) := by
        intro n
        induction n with
        | zero => simp [S]
        | succ n ih =>
          rw [sum_range_succ, ih, sum_range_succ]
          simp only [S, sum_range_succ]
          push_cast; ring
      have hG := G 2 (by norm_num) pow_lim2 (fun m => S (m + 1) * (2 * m + 1)) (q * 2) (by
        have h2 : Tendsto (fun m : ℕ => (2 : ℝ) + 1 / m) atTop (𝓝 (2 + 0)) :=
          tendsto_const_nhds.add tendsto_inv_nat
        rw [add_zero] at h2
        have := (hS1.mul hratio).mul h2
        rw [mul_one] at this
        refine this.congr' ?_
        filter_upwards [eventually_gt_atTop 0] with m hm
        have : (m : ℝ) ≠ 0 := by positivity
        field_simp)
      have := hS.sub hG
      refine (this.congr' ?_).trans (by norm_num; ring_nf)
      filter_upwards [eventually_gt_atTop 0] with n hn
      rw [abel]
      have : (n : ℝ) ≠ 0 := by positivity
      field_simp
      simp only [S]
      ring
  have := (hT.const_mul y).add herr
  rw [add_zero] at this
  refine (this.congr (fun n => ?_)).trans (le_of_eq (by congr 1; ring))
  rw [mul_div_assoc', ← add_div]
  congr 1
  rw [mul_sum, ← sum_add_distrib]
  apply sum_congr rfl
  intro m _
  ring


/-! Part 3a assembly -/

lemma cnt_eq (w : ℕ → Letter) (n : ℕ) (a : Letter) :
    ((Finset.univ.filter fun i : Fin n => w i.val = a).card : ℝ) =
      ∑ m ∈ range n, (if w m = a then (1 : ℝ) else 0) := by
  rw [Finset.card_filter]
  push_cast
  exact Fin.sum_univ_eq_sum_range (fun m => if w m = a then (1 : ℝ) else 0) n

lemma freq_sum (w : ℕ → Letter) (p : Letter → ℝ) (hf : Freq w p) (a : Letter) :
    Tendsto (fun n : ℕ => (∑ m ∈ range n, (if w m = a then (1 : ℝ) else 0)) / (n : ℝ))
      atTop (𝓝 (p a)) := by
  refine (hf a).congr (fun n => ?_)
  unfold letterFreq
  rw [cnt_eq]

lemma cA_real (w : ℕ → Letter) (t : Pattern) (n : ℕ) :
    (cA w t n : ℝ) = ∑ m ∈ range n, (if w m = t 0 then (1 : ℝ) else 0) := by
  unfold cA; push_cast; rfl

lemma cB_real (w : ℕ → Letter) (t : Pattern) (n : ℕ) :
    (cB w t n : ℝ) = ∑ m ∈ range n, (if w m = t 1 then (1 : ℝ) else 0) * (cA w t m : ℝ) := by
  unfold cB; push_cast
  apply sum_congr rfl; intro m _; split_ifs <;> simp

lemma cC_real (w : ℕ → Letter) (t : Pattern) (n : ℕ) :
    (cC w t n : ℝ) = ∑ m ∈ range n, (if w m = t 2 then (1 : ℝ) else 0) * (cB w t m : ℝ) := by
  unfold cC; push_cast
  apply sum_congr rfl; intro m _; split_ifs <;> simp

lemma cC_lim (w : ℕ → Letter) (p : Letter → ℝ) (hf : Freq w p) (t : Pattern) :
    Tendsto (fun n : ℕ => (cC w t n : ℝ) / (n : ℝ) ^ 3) atTop
      (𝓝 (p (t 0) * p (t 1) * p (t 2) / 6)) := by
  have hI0 : ∀ (b : Letter) (m : ℕ), 0 ≤ (if w m = b then (1 : ℝ) else 0) := by
    intro b m; split_ifs <;> norm_num
  have hI1 : ∀ (b : Letter) (m : ℕ), (if w m = b then (1 : ℝ) else 0) ≤ 1 := by
    intro b m; split_ifs <;> norm_num
  have hA : Tendsto (fun n : ℕ => (cA w t n : ℝ) / (n : ℝ) ^ 1) atTop (𝓝 (p (t 0))) := by
    refine (freq_sum w p hf (t 0)).congr (fun n => ?_)
    rw [cA_real, pow_one]
  have hB := level 1 (Or.inl rfl) _ (hI0 (t 1)) (hI1 (t 1)) _ (freq_sum w p hf (t 1)) _ _ hA
  have hB' : Tendsto (fun n : ℕ => (cB w t n : ℝ) / (n : ℝ) ^ 2) atTop
      (𝓝 (p (t 1) * p (t 0) / ((1 : ℕ) + 1 : ℝ))) := by
    refine hB.congr (fun n => ?_)
    rw [cB_real]
  have hC := level 2 (Or.inr rfl) _ (hI0 (t 2)) (hI1 (t 2)) _ (freq_sum w p hf (t 2)) _ _ hB'
  refine (hC.congr (fun n => ?_)).trans (le_of_eq (by congr 1; push_cast; ring))
  rw [cC_real]

lemma part3a (w : ℕ → Letter) (p : Letter → ℝ) (F : Finset Pattern) (hf : Freq w p) :
    Tendsto (fun n => (overlapCount w F n : ℝ) / (n : ℝ) ^ 3) atTop
      (𝓝 ((∑ t ∈ F, p (t 0) * p (t 1) * p (t 2)) / 6)) := by
  have := tendsto_finsetSum F (fun t _ => cC_lim w p hf t)
  rw [← Finset.sum_div] at this
  refine this.congr (fun n => ?_)
  unfold overlapCount
  push_cast
  rw [Finset.sum_div]
  apply sum_congr rfl
  intro t _
  rw [scan_eq]

/-! Part 3b: LP optimum and the upper bound -/

lemma p_nonneg (w : ℕ → Letter) (p : Letter → ℝ) (hf : Freq w p) (a : Letter) : 0 ≤ p a :=
  ge_of_tendsto' (hf a) (fun _ => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))

lemma mult_self (t : Pattern) : 1 ≤ multiplicity t (t 0) :=
  Finset.card_pos.2 ⟨0, by simp⟩

lemma feasible_le (F : Finset Pattern) (p : Letter → ℝ) (x : Pattern → ℝ) (hx : feasible F p x)
    (t : Pattern) (ht : t ∈ F) : x t ≤ p (t 0) := by
  have h1 : x t ≤ (multiplicity t (t 0) : ℝ) * x t := by
    have : (1 : ℝ) ≤ multiplicity t (t 0) := by exact_mod_cast mult_self t
    nlinarith [hx.1 t ht]
  have h2 : (multiplicity t (t 0) : ℝ) * x t ≤ ∑ s ∈ F, (multiplicity s (t 0) : ℝ) * x s :=
    single_le_sum (f := fun s => (multiplicity s (t 0) : ℝ) * x s)
      (fun s hs => mul_nonneg (Nat.cast_nonneg _) (hx.1 s hs)) ht
  linarith [hx.2 (t 0)]

lemma exists_R (F : Finset Pattern) (p : Letter → ℝ) (hp : ∀ a, 0 ≤ p a) :
    ∃ R, IsGreatest (objectives F p) R := by
  classical
  let K : Set (Pattern → ℝ) := (⋂ t ∈ F, {x | 0 ≤ x t}) ∩
    (⋂ a, {x | ∑ t ∈ F, (multiplicity t a : ℝ) * x t ≤ p a}) ∩
    (⋂ t ∈ (Fᶜ : Finset Pattern), {x | x t = 0})
  have hKmem : ∀ x, x ∈ K ↔ feasible F p x ∧ ∀ t ∉ F, x t = 0 := by
    intro x
    simp only [K, Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq, feasible,
      Finset.mem_compl]
  have hKc : IsCompact K := by
    apply Metric.isCompact_of_isClosed_isBounded
    · refine IsClosed.inter (IsClosed.inter ?_ ?_) ?_
      · exact isClosed_biInter fun t _ => isClosed_le continuous_const (continuous_apply t)
      · exact isClosed_iInter fun a => isClosed_le
          (continuous_finsetSum _ fun t _ => continuous_const.mul (continuous_apply t))
          continuous_const
      · exact isClosed_biInter fun t _ => isClosed_eq (continuous_apply t) continuous_const
    · rw [Metric.isBounded_iff_subset_closedBall 0]
      refine ⟨∑ a, p a, fun x hx => ?_⟩
      rw [hKmem] at hx
      rw [Metric.mem_closedBall, dist_zero_right]
      refine (pi_norm_le_iff_of_nonneg (Finset.sum_nonneg fun a _ => hp a)).2 fun t => ?_
      rw [Real.norm_eq_abs]
      by_cases ht : t ∈ F
      · rw [abs_of_nonneg (hx.1.1 t ht)]
        exact (feasible_le F p x hx.1 t ht).trans
          (single_le_sum (f := p) (fun a _ => hp a) (Finset.mem_univ _))
      · rw [hx.2 t ht, abs_zero]
        exact Finset.sum_nonneg fun a _ => hp a
  have heq : objectives F p = (fun x => ∑ t ∈ F, x t) '' K := by
    ext r
    constructor
    · rintro ⟨x, hx, rfl⟩
      refine ⟨fun t => if t ∈ F then x t else 0, ?_, ?_⟩
      · rw [hKmem]
        refine ⟨⟨fun t ht => by simp [ht, hx.1 t ht], fun a => ?_⟩, fun t ht => by simp [ht]⟩
        refine le_of_eq_of_le ?_ (hx.2 a)
        apply sum_congr rfl
        intro t ht
        simp [ht]
      · apply sum_congr rfl
        intro t ht
        simp [ht]
    · rintro ⟨x, hx, rfl⟩
      exact ⟨x, ((hKmem x).1 hx).1, rfl⟩
  have hc : IsCompact (objectives F p) := by
    rw [heq]
    exact hKc.image (continuous_finsetSum _ fun t _ => continuous_apply t)
  have hne : (objectives F p).Nonempty :=
    ⟨0, fun _ => 0, ⟨fun _ _ => le_refl _, fun a => by simpa using hp a⟩, by simp⟩
  exact ⟨_, hc.isGreatest_sSup hne⟩

lemma shrink (F : Finset Pattern) (q p : Letter → ℝ) (hp : ∀ a, 0 ≤ p a) (η : ℝ) (hη : 0 ≤ η)
    (x : Pattern → ℝ) (hx : feasible F q x) (hq : ∀ a, q a ≤ p a + η) :
    feasible F p (fun t => max 0 (x t - η)) := by
  classical
  refine ⟨fun t _ => le_max_left _ _, fun a => ?_⟩
  by_cases h : ∃ t ∈ F, 1 ≤ multiplicity t a ∧ η ≤ x t
  · obtain ⟨t0, ht0, hm, hxt⟩ := h
    have key : ∀ s ∈ F, (multiplicity s a : ℝ) * max 0 (x s - η) ≤
        (multiplicity s a : ℝ) * x s - (if s = t0 then η else 0) := by
      intro s hs
      have hxs := hx.1 s hs
      by_cases hst : s = t0
      · subst hst
        rw [if_pos rfl, max_eq_right (by linarith)]
        have : (1 : ℝ) ≤ multiplicity s a := by exact_mod_cast hm
        nlinarith
      · rw [if_neg hst, sub_zero]
        have : max 0 (x s - η) ≤ x s := max_le hxs (by linarith)
        exact mul_le_mul_of_nonneg_left this (Nat.cast_nonneg _)
    calc ∑ t ∈ F, (multiplicity t a : ℝ) * max 0 (x t - η)
        ≤ ∑ t ∈ F, ((multiplicity t a : ℝ) * x t - (if t = t0 then η else 0)) := sum_le_sum key
      _ = ∑ t ∈ F, (multiplicity t a : ℝ) * x t - η := by
          rw [sum_sub_distrib, sum_ite_eq' F t0, if_pos ht0]
      _ ≤ p a := by linarith [hx.2 a, hq a]
  · push Not at h
    calc ∑ t ∈ F, (multiplicity t a : ℝ) * max 0 (x t - η) = ∑ t ∈ F, (0 : ℝ) := by
          apply sum_congr rfl
          intro t ht
          by_cases hm : 1 ≤ multiplicity t a
          · rw [max_eq_left (by linarith [h t ht hm]), mul_zero]
          · rw [show multiplicity t a = 0 by omega]; simp
      _ ≤ p a := by simp [hp a]

lemma ub_count (w : ℕ → Letter) (n : ℕ) (F : Finset Pattern) (S : Finset (Triple n))
    (hS : S ⊆ occurs (wordPrefix w n) F) (hpd : positionDisjoint S) (a : Letter) :
    ∑ t ∈ F, multiplicity t a * (S.filter (fun v => wordPrefix w n ∘ v = t)).card ≤
      (Finset.univ.filter fun i : Fin n => w i.val = a).card := by
  classical
  have hocc : ∀ v ∈ S, StrictMono v ∧ wordPrefix w n ∘ v ∈ F := by
    intro v hv
    have := hS hv
    unfold occurs at this
    simpa using this
  have step1 : ∑ t ∈ F, multiplicity t a * (S.filter (fun v => wordPrefix w n ∘ v = t)).card =
      ∑ v ∈ S, multiplicity (wordPrefix w n ∘ v) a := by
    rw [← sum_fiberwise_of_maps_to (g := fun v => wordPrefix w n ∘ v) (t := F)
      (fun v hv => (hocc v hv).2)]
    apply sum_congr rfl
    intro t _
    rw [sum_congr rfl (g := fun _ => multiplicity t a), sum_const, smul_eq_mul, mul_comm]
    intro v hv
    rw [(Finset.mem_filter.1 hv).2]
  rw [step1]
  let T := S.sigma (fun v => Finset.univ.filter (fun r : Fin 3 => (wordPrefix w n ∘ v) r = a))
  have hT : ∑ v ∈ S, multiplicity (wordPrefix w n ∘ v) a = T.card := by
    rw [card_sigma]
    rfl
  rw [hT]
  apply card_le_card_of_injOn (fun e => e.1 e.2)
  · rintro ⟨v, r⟩ he
    rw [Finset.mem_coe, Finset.mem_sigma, Finset.mem_filter] at he
    rw [Finset.mem_coe, Finset.mem_filter]
    exact ⟨Finset.mem_univ _, he.2.2⟩
  · rintro ⟨v, r⟩ hv ⟨u, r'⟩ hu h
    simp only [T, Finset.coe_sigma, Set.mem_sigma_iff, Finset.mem_coe] at hv hu
    simp only at h
    by_cases hvu : v = u
    · subst hvu
      have := (hocc v hv.1).1.injective h
      subst this
      rfl
    · exact absurd h (hpd v hv.1 u hu.1 hvu r r')

lemma card_split (w : ℕ → Letter) (n : ℕ) (F : Finset Pattern) (S : Finset (Triple n))
    (hS : S ⊆ occurs (wordPrefix w n) F) :
    ∑ t ∈ F, (S.filter (fun v => wordPrefix w n ∘ v = t)).card = S.card := by
  classical
  rw [card_eq_sum_card_fiberwise (f := fun v => wordPrefix w n ∘ v) (t := F)]
  intro v hv
  have := hS hv
  unfold occurs at this
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at this
  exact this.2

lemma packing_le (w : ℕ → Letter) (p : Letter → ℝ) (F : Finset Pattern) (hp : ∀ a, 0 ≤ p a)
    (R : ℝ) (hR : IsGreatest (objectives F p) R) (η : ℝ) (hη : 0 ≤ η) (n : ℕ) (hn : 0 < n)
    (hq : ∀ a, letterFreq w n a ≤ p a + η) :
    (packing (wordPrefix w n) F : ℝ) / n ≤ R + F.card * η := by
  classical
  have hnr : (0 : ℝ) < n := by exact_mod_cast hn
  obtain ⟨S, hSmem, hSeq⟩ : ∃ S ∈ ((occurs (wordPrefix w n) F).powerset.filter positionDisjoint),
      packing (wordPrefix w n) F = S.card := by
    unfold packing
    apply exists_mem_eq_sup
    exact ⟨∅, by simp [positionDisjoint]⟩
  rw [Finset.mem_filter, Finset.mem_powerset] at hSmem
  let x : Pattern → ℝ := fun t => ((S.filter (fun v => wordPrefix w n ∘ v = t)).card : ℝ) / n
  have hx : feasible F (letterFreq w n) x := by
    refine ⟨fun t _ => by positivity, fun a => ?_⟩
    have := ub_count w n F S hSmem.1 hSmem.2 a
    have h' : (∑ t ∈ F, multiplicity t a * (S.filter (fun v => wordPrefix w n ∘ v = t)).card : ℕ)
        ≤ ((Finset.univ.filter fun i : Fin n => w i.val = a).card : ℝ) := by exact_mod_cast this
    push_cast at h'
    unfold letterFreq
    simp only [x, mul_div_assoc']
    rw [← sum_div]
    exact div_le_div_of_nonneg_right h' hnr.le
  have hy := shrink F _ p hp η hη x hx hq
  have hRy := hR.2 ⟨_, hy, rfl⟩
  have hsum : (S.card : ℝ) / n = ∑ t ∈ F, x t := by
    simp only [x]
    rw [← sum_div, ← card_split w n F S hSmem.1]
    push_cast; rfl
  rw [hSeq, hsum]
  have : ∑ t ∈ F, x t ≤ ∑ t ∈ F, (max 0 (x t - η) + η) :=
    sum_le_sum fun t _ => by linarith [le_max_right 0 (x t - η)]
  rw [sum_add_distrib, sum_const, nsmul_eq_mul] at this
  linarith

/-! Part 3b: lower bound construction -/

lemma assign {ι κ : Type*} [DecidableEq ι] [DecidableEq κ] (E : Finset ι) (c : ι → κ)
    (P : κ → Finset ℕ) (hdisj : ∀ x y, x ≠ y → Disjoint (P x) (P y))
    (hcard : ∀ x ∈ E.image c, (E.filter (fun e => c e = x)).card ≤ (P x).card) :
    ∃ f : E → ℕ, Function.Injective f ∧ ∀ e, f e ∈ P (c e.val) := by
  rw [← Finset.all_card_le_biUnion_card_iff_exists_injective]
  intro s
  let s' := s.map (Function.Embedding.subtype _)
  have hs'E : s' ⊆ E := by
    intro x hx
    simp only [s', Finset.mem_map, Function.Embedding.coe_subtype] at hx
    obtain ⟨e, _, rfl⟩ := hx
    exact e.2
  calc s.card = s'.card := (card_map _).symm
    _ = ∑ x ∈ s'.image c, (s'.filter (fun e => c e = x)).card := card_eq_sum_card_image c s'
    _ ≤ ∑ x ∈ s'.image c, (P x).card := sum_le_sum (fun x hx =>
        (card_le_card (filter_subset_filter _ hs'E)).trans (hcard x (image_subset_image hs'E hx)))
    _ = ((s'.image c).biUnion P).card := (card_biUnion (fun x _ y _ hxy => hdisj x y hxy)).symm
    _ ≤ (s.biUnion (fun e => P (c e.val))).card := card_le_card (by
        intro b hb
        simp only [mem_biUnion, mem_image] at hb ⊢
        obtain ⟨x, ⟨e, he, rfl⟩, hb⟩ := hb
        simp only [s', Finset.mem_map, Function.Embedding.coe_subtype] at he
        obtain ⟨e', he', rfl⟩ := he
        exact ⟨e', he', hb⟩)

lemma construct (w : ℕ → Letter) (F : Finset Pattern) (n K L : ℕ) (hKL : K * L ≤ n)
    (m : Pattern → ℕ)
    (hsup : ∀ j < K, ∀ a, ∑ t ∈ F, multiplicity t a * m t ≤
      ((Ico (j * L) ((j + 1) * L)).filter (fun i => w i = a)).card) :
    (K - 2) * ∑ t ∈ F, m t ≤ packing (wordPrefix w n) F := by
  classical
  let I3 : Finset (Σ _ : Pattern, ℕ × ℕ) := F.sigma (fun t => range (K - 2) ×ˢ range (m t))
  let E : Finset ((Σ _ : Pattern, ℕ × ℕ) × Fin 3) := I3 ×ˢ univ
  let c : ((Σ _ : Pattern, ℕ × ℕ) × Fin 3) → ℕ × Letter :=
    fun e => (e.1.2.1 + e.2.val, e.1.1 e.2)
  let P : ℕ × Letter → Finset ℕ :=
    fun x => (Ico (x.1 * L) ((x.1 + 1) * L)).filter (fun i => w i = x.2)
  have hdisj : ∀ x y, x ≠ y → Disjoint (P x) (P y) := by
    rintro ⟨j, a⟩ ⟨j', a'⟩ hne
    rw [Finset.disjoint_left]
    intro i hi hi'
    simp only [P, mem_filter, mem_Ico] at hi hi'
    apply hne
    have ha : a = a' := hi.2.symm.trans hi'.2
    have hj : j = j' := by
      by_contra hjj
      rcases Nat.lt_or_gt_of_ne hjj with h | h
      · have : (j + 1) * L ≤ j' * L := Nat.mul_le_mul_right _ h
        omega
      · have : (j' + 1) * L ≤ j * L := Nat.mul_le_mul_right _ h
        omega
    rw [ha, hj]
  have hfib : ∀ x ∈ E.image c, (E.filter (fun e => c e = x)).card ≤ (P x).card := by
    rintro ⟨j, a⟩ hx
    have hj : j < K := by
      simp only [mem_image] at hx
      obtain ⟨⟨⟨t, i, k⟩, r⟩, he, hce⟩ := hx
      simp only [E, I3, mem_product, mem_sigma, mem_range, c, Prod.mk.injEq] at he hce
      have := r.isLt
      omega
    refine le_trans ?_ (hsup j hj a)
    let T' : Finset (Σ _ : Pattern, Fin 3 × ℕ) :=
      F.sigma (fun t => (univ.filter (fun r : Fin 3 => t r = a)) ×ˢ range (m t))
    have hT' : T'.card = ∑ t ∈ F, multiplicity t a * m t := by
      simp only [T', card_sigma, card_product, card_range]; rfl
    rw [← hT']
    apply card_le_card_of_injOn (fun e => (⟨e.1.1, (e.2, e.1.2.2)⟩ : Σ _ : Pattern, Fin 3 × ℕ))
    · rintro ⟨⟨t, i, k⟩, r⟩ he
      rw [Finset.mem_coe, mem_filter] at he
      rw [Finset.mem_coe]
      simp only [E, I3, c, mem_product, mem_sigma, mem_range, mem_univ, and_true,
        Prod.mk.injEq] at he
      simp only [T', mem_sigma, mem_product, mem_filter, mem_univ, true_and, mem_range]
      exact ⟨he.1.1, he.2.2, he.1.2.2⟩
    · rintro ⟨⟨t, i, k⟩, r⟩ he ⟨⟨t', i', k'⟩, r'⟩ he' h
      rw [Finset.mem_coe, mem_filter] at he he'
      simp only [c, Prod.mk.injEq] at he he'
      simp only [Sigma.mk.injEq, heq_eq_eq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      have : i = i' := by omega
      subst this
      rfl
  obtain ⟨φ, hφinj, hφP⟩ := assign E c P hdisj hfib
  have memE : ∀ τ : I3, ∀ r : Fin 3, (τ.val, r) ∈ E :=
    fun τ r => mem_product.2 ⟨τ.2, mem_univ _⟩
  have hφ : ∀ τ : I3, ∀ r : Fin 3, (τ.val.2.1 + r.val) * L ≤ φ ⟨(τ.val, r), memE τ r⟩ ∧
      φ ⟨(τ.val, r), memE τ r⟩ < (τ.val.2.1 + r.val + 1) * L ∧
      w (φ ⟨(τ.val, r), memE τ r⟩) = τ.val.1 r := by
    intro τ r
    have := hφP ⟨_, memE τ r⟩
    simp only [P, c, mem_filter, mem_Ico] at this
    exact ⟨this.1.1, this.1.2, this.2⟩
  have hiK : ∀ τ : I3, τ.val.2.1 < K - 2 := by
    intro τ
    have := τ.2
    simp only [I3, mem_sigma, mem_product, mem_range] at this
    exact this.2.1
  have htF : ∀ τ : I3, τ.val.1 ∈ F := by
    intro τ
    have := τ.2
    simp only [I3, mem_sigma] at this
    exact this.1
  have hlt : ∀ τ r, φ ⟨(τ.val, r), memE τ r⟩ < n := by
    intro τ r
    have h0 := (hφ τ r).2.1
    have h1 : τ.val.2.1 + r.val + 1 ≤ K := by
      have := hiK τ; have := r.isLt; omega
    calc _ < _ := h0
      _ ≤ K * L := Nat.mul_le_mul_right _ h1
      _ ≤ n := hKL
  let V : I3 → Triple n := fun τ r => ⟨φ ⟨(τ.val, r), memE τ r⟩, hlt τ r⟩
  have hVinj : Function.Injective V := by
    intro τ τ' h
    have h0 := congrFun h 0
    simp only [V, Fin.mk.injEq] at h0
    have := hφinj h0
    simp only [Subtype.mk.injEq, Prod.mk.injEq] at this
    exact Subtype.ext this.1
  let S : Finset (Triple n) := univ.image V
  have hScard : S.card = (K - 2) * ∑ t ∈ F, m t := by
    rw [card_image_of_injective _ hVinj, card_univ, Fintype.card_coe]
    simp only [I3, card_sigma, card_product, card_range]
    rw [mul_sum]
  have hSocc : S ⊆ occurs (wordPrefix w n) F := by
    intro v hv
    simp only [S, mem_image, mem_univ, true_and] at hv
    obtain ⟨τ, rfl⟩ := hv
    unfold occurs
    simp only [mem_filter, mem_univ, true_and]
    have hword : wordPrefix w n ∘ V τ = τ.val.1 := by
      funext r
      exact (hφ τ r).2.2
    refine ⟨?_, by rw [hword]; exact htF τ⟩
    rw [Fin.strictMono_iff_lt_succ]
    intro r
    rw [Fin.lt_def]
    have h1 := (hφ τ r.castSucc).2.1
    have h2 := (hφ τ r.succ).1
    simp only [Fin.val_castSucc, Fin.val_succ] at h1 h2
    show φ _ < φ _
    have : τ.val.2.1 + r.val + 1 = τ.val.2.1 + (r.val + 1) := by ring
    rw [this] at h1
    omega
  have hSpd : positionDisjoint S := by
    intro v hv u hu hne i j
    simp only [S, mem_image, mem_univ, true_and] at hv hu
    obtain ⟨τ, rfl⟩ := hv
    obtain ⟨τ', rfl⟩ := hu
    have hττ : τ ≠ τ' := fun h => hne (h ▸ rfl)
    intro h
    simp only [V, Fin.mk.injEq] at h
    have := hφinj h
    simp only [Subtype.mk.injEq, Prod.mk.injEq] at this
    exact hττ (Subtype.ext this.1)
  rw [← hScard]
  unfold packing
  apply le_sup (f := Finset.card)
  rw [mem_filter, mem_powerset]
  exact ⟨hSocc, hSpd⟩

/-! Part 3b: analytic lower bound and assembly -/

lemma Ncount_split (w : ℕ → Letter) (a : Letter) (x y : ℕ) (hxy : x ≤ y) :
    ((range y).filter (fun i => w i = a)).card =
      ((range x).filter (fun i => w i = a)).card + ((Ico x y).filter (fun i => w i = a)).card := by
  rw [range_eq_Ico, range_eq_Ico, ← Ico_union_Ico_eq_Ico (Nat.zero_le x) hxy, filter_union,
    card_union_of_disjoint]
  exact disjoint_filter_filter (Ico_disjoint_Ico_consecutive 0 x y)

lemma freq_range (w : ℕ → Letter) (n : ℕ) (a : Letter) :
    letterFreq w n a = (((range n).filter (fun i => w i = a)).card : ℝ) / n := by
  unfold letterFreq
  rw [cnt_eq, card_filter]
  push_cast
  rfl

lemma supply_eventually (w : ℕ → Letter) (p : Letter → ℝ) (hf : Freq w p) (δ : ℝ) (hδ : 0 < δ) :
    ∃ M, ∀ m ≥ M, ∀ a, |(((range m).filter (fun i => w i = a)).card : ℝ) - p a * m| ≤ δ * m := by
  have h := Filter.eventually_all.2 (fun a => Metric.tendsto_nhds.1 (hf a) δ hδ)
  obtain ⟨M, hM⟩ := eventually_atTop.1 (h.and (eventually_gt_atTop 0))
  refine ⟨M, fun m hm a => ?_⟩
  obtain ⟨h1, h2⟩ := hM m hm
  have h3 := h1 a
  rw [Real.dist_eq, freq_range] at h3
  have hmr : (0 : ℝ) < m := by exact_mod_cast h2
  have e : (((range m).filter (fun i => w i = a)).card : ℝ) - p a * m =
      ((((range m).filter (fun i => w i = a)).card : ℝ) / m - p a) * m := by
    field_simp
  rw [e, abs_mul, abs_of_pos hmr]
  exact mul_le_mul_of_nonneg_right h3.le hmr.le

lemma chunk_supply (w : ℕ → Letter) (p : Letter → ℝ) (a : Letter) (δ η : ℝ) (hδ : 0 ≤ δ)
    (K L M j : ℕ)
    (hM : ∀ m ≥ M, ∀ a, |(((range m).filter (fun i => w i = a)).card : ℝ) - p a * m| ≤ δ * m)
    (hLM : M + 1 ≤ L) (hj : j < K) (h2δK : 2 * K * δ = η) :
    (p a - η) * L ≤ (((Ico (j * L) ((j + 1) * L)).filter (fun i => w i = a)).card : ℝ) := by
  have hsplit := Ncount_split w a (j * L) ((j + 1) * L) (by nlinarith)
  set Nhi : ℝ := (((range ((j + 1) * L)).filter (fun i => w i = a)).card : ℝ)
  set Nlo : ℝ := (((range (j * L)).filter (fun i => w i = a)).card : ℝ)
  set sup : ℝ := (((Ico (j * L) ((j + 1) * L)).filter (fun i => w i = a)).card : ℝ)
  have hsr : Nhi = Nlo + sup := by
    simp only [Nhi, Nlo, sup]; exact_mod_cast hsplit
  have hjr : (j : ℝ) + 1 ≤ K := by exact_mod_cast hj
  have hLr0 : (0 : ℝ) ≤ L := Nat.cast_nonneg _
  have hhi : p a * (((j + 1) * L : ℕ) : ℝ) - δ * (((j + 1) * L : ℕ) : ℝ) ≤ Nhi := by
    have := hM ((j + 1) * L) (by nlinarith) a
    rw [abs_le] at this
    linarith [this.1]
  have hlo : Nlo ≤ p a * ((j * L : ℕ) : ℝ) + δ * ((j * L : ℕ) : ℝ) := by
    rcases Nat.eq_zero_or_pos j with hj0 | hj0
    · simp only [Nlo, hj0, zero_mul, range_zero, filter_empty, card_empty, Nat.cast_zero,
        mul_zero, add_zero, le_refl]
    · have := hM (j * L) (by nlinarith) a
      rw [abs_le] at this
      linarith [this.2]
  push_cast at hhi hlo
  have hδL : 0 ≤ δ * L := mul_nonneg hδ hLr0
  have h21 : (2 * j + 1 : ℝ) ≤ 2 * K := by linarith
  have key := mul_le_mul_of_nonneg_left h21 hδL
  have : δ * ((j + 1) * L) + δ * (j * L) ≤ η * L := by
    rw [← h2δK]
    calc δ * ((j + 1) * L) + δ * (j * L) = δ * L * (2 * j + 1) := by ring
      _ ≤ δ * L * (2 * K) := key
      _ = 2 * K * δ * L := by ring
  linarith

lemma final_alg (R ε f η R' n K L P S : ℝ) (hε : 0 < ε) (hRε : ε < R) (hf0 : 0 ≤ f)
    (hfη : f * η ≤ ε / 4) (hR' : R' = R - f * η) (hη : 0 ≤ η)
    (hKε : 8 * R ≤ K * ε) (hK3 : 3 ≤ K) (hnr : 0 < n) (hKLr : K * L ≤ n) (hLr : n < K * (L + 1))
    (hN1r : 4 * K * (R + f) < n * ε)
    (hmsum : L * R' - f ≤ S) (hcons : (K - 2) * S ≤ P) : (R - ε) * n ≤ P := by
  have hR'1 : R - ε / 4 ≤ R' := by rw [hR']; linarith
  have hR'2 : R' ≤ R := by rw [hR']; nlinarith
  have hR'pos : 0 < R' := by linarith
  have hK2 : (0 : ℝ) ≤ K - 2 := by linarith
  have step1 : (K - 2) * (L * R' - f) ≤ P :=
    le_trans (mul_le_mul_of_nonneg_left hmsum hK2) hcons
  have a1 : L * K * R' ≤ n * R' := mul_le_mul_of_nonneg_right (by linarith) hR'pos.le
  have a2 : n * R' ≤ n * R := mul_le_mul_of_nonneg_left hR'2 hnr.le
  have a3 : n * (8 * R) ≤ n * (K * ε) := mul_le_mul_of_nonneg_left hKε hnr.le
  have step2 : 2 * L * R' * K ≤ (n * ε / 4) * K := by linarith
  have step3 : 2 * L * R' ≤ n * ε / 4 := le_of_mul_le_mul_right step2 (by linarith)
  have step4 : (n - K) * R' ≤ K * L * R' :=
    mul_le_mul_of_nonneg_right (by linarith) hR'pos.le
  have a4 : K * R' ≤ K * R := mul_le_mul_of_nonneg_left hR'2 (by linarith)
  have step6 : n * (R - ε / 4) ≤ n * R' := mul_le_mul_of_nonneg_left hR'1 hnr.le
  nlinarith

lemma packing_ge (w : ℕ → Letter) (p : Letter → ℝ) (F : Finset Pattern) (hf : Freq w p)
    (R : ℝ) (hR : IsGreatest (objectives F p) R) (ε : ℝ) (hε : 0 < ε) :
    ∃ N, ∀ n ≥ N, R - ε ≤ (packing (wordPrefix w n) F : ℝ) / n := by
  have hp := p_nonneg w p hf
  by_cases hRε : R ≤ ε
  · exact ⟨0, fun n _ => by
      have : (0 : ℝ) ≤ (packing (wordPrefix w n) F : ℝ) / n := by positivity
      linarith⟩
  push Not at hRε
  obtain ⟨x, hx, hRx⟩ := hR.1
  set f : ℝ := (F.card : ℝ) with hfdef
  have hf0 : 0 ≤ f := Nat.cast_nonneg _
  set η : ℝ := ε / (4 * (f + 1)) with hηdef
  have hη : 0 < η := by positivity
  have hfη : f * η ≤ ε / 4 := by
    rw [hηdef, mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  obtain ⟨K0, hK0⟩ := exists_nat_gt (8 * R / ε)
  set K : ℕ := K0 + 3 with hKdef
  have hK3 : 3 ≤ K := by omega
  have hKr : (8 * R / ε) < K := by
    have : (K0 : ℝ) ≤ K := by exact_mod_cast (show K0 ≤ K by omega)
    linarith
  have hKε : 8 * R ≤ K * ε := by
    rw [div_lt_iff₀ hε] at hKr; linarith
  have hKpos : (0 : ℝ) < K := by positivity
  set δ : ℝ := η / (2 * K) with hδdef
  have hδ : 0 < δ := by positivity
  have h2δK : 2 * K * δ = η := by rw [hδdef]; field_simp
  obtain ⟨M, hM⟩ := supply_eventually w p hf δ hδ
  obtain ⟨N1, hN1⟩ := exists_nat_gt (4 * K * (R + f) / ε)
  refine ⟨K * (M + 1) + N1 + 1, fun n hn => ?_⟩
  have hnpos : 0 < n := by omega
  have hnr : (0 : ℝ) < n := by exact_mod_cast hnpos
  set L : ℕ := n / K with hLdef
  have hLM : M + 1 ≤ L := by
    rw [hLdef, Nat.le_div_iff_mul_le (by omega)]
    nlinarith
  have hKL : K * L ≤ n := Nat.mul_div_le n K
  have hKLr : (K : ℝ) * L ≤ n := by exact_mod_cast hKL
  have hLr : (n : ℝ) < K * (L + 1) := by
    have := Nat.lt_mul_div_succ n (show 0 < K by omega)
    exact_mod_cast this
  have hN1r : 4 * K * (R + f) < n * ε := by
    have : (N1 : ℝ) ≤ n := by exact_mod_cast (show N1 ≤ n by omega)
    rw [div_lt_iff₀ hε] at hN1
    nlinarith
  -- allocation
  let y : Pattern → ℝ := fun t => max 0 (x t - η)
  let m : Pattern → ℕ := fun t => ⌊y t * L⌋₊
  have hy : feasible F (fun a => max 0 (p a - η)) y :=
    shrink F p (fun a => max 0 (p a - η)) (fun a => le_max_left _ _) η hη.le x hx
      (fun a => by linarith [le_max_right 0 (p a - η)])
  have hsup : ∀ j < K, ∀ a, ∑ t ∈ F, multiplicity t a * m t ≤
      ((Ico (j * L) ((j + 1) * L)).filter (fun i => w i = a)).card := by
    intro j hj a
    have hsupL := chunk_supply w p a δ η hδ.le K L M j hM hLM hj h2δK
    set sup : ℝ := (((Ico (j * L) ((j + 1) * L)).filter (fun i => w i = a)).card : ℝ)
    have hsup0 : 0 ≤ sup := Nat.cast_nonneg _
    have hLr0 : (0 : ℝ) ≤ L := Nat.cast_nonneg _
    have hdem : (∑ t ∈ F, multiplicity t a * m t : ℕ) ≤ (L : ℝ) * max 0 (p a - η) := by
      push_cast
      calc ∑ t ∈ F, (multiplicity t a : ℝ) * (m t : ℝ)
          ≤ ∑ t ∈ F, (multiplicity t a : ℝ) * (y t * L) := by
            apply sum_le_sum
            intro t ht
            apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
            exact Nat.floor_le (mul_nonneg (le_max_left _ _) hLr0)
        _ = L * ∑ t ∈ F, (multiplicity t a : ℝ) * y t := by
            rw [mul_sum]; apply sum_congr rfl; intro t _; ring
        _ ≤ L * max 0 (p a - η) := mul_le_mul_of_nonneg_left (hy.2 a) hLr0
    have : (L : ℝ) * max 0 (p a - η) ≤ sup := by
      rcases le_total 0 (p a - η) with h | h
      · rw [max_eq_right h]; linarith
      · rw [max_eq_left h, mul_zero]; exact hsup0
    exact Nat.cast_le.1 (hdem.trans this)
  have hcons := construct w F n K L hKL m hsup
  have hcons' : ((K : ℝ) - 2) * ∑ t ∈ F, (m t : ℝ) ≤ (packing (wordPrefix w n) F : ℝ) := by
    have : (((K - 2) * ∑ t ∈ F, m t : ℕ) : ℝ) ≤ (packing (wordPrefix w n) F : ℝ) := by
      exact_mod_cast hcons
    push_cast [Nat.cast_sub (show 2 ≤ K by omega)] at this
    exact this
  have hmsum : (L : ℝ) * (R - f * η) - f ≤ ∑ t ∈ F, (m t : ℝ) := by
    have h1 : ∑ t ∈ F, (y t * L - 1) ≤ ∑ t ∈ F, (m t : ℝ) := by
      apply sum_le_sum
      intro t _
      have := Nat.lt_floor_add_one (y t * L)
      simp only [m]
      linarith
    have h2 : ∑ t ∈ F, (x t - η) ≤ ∑ t ∈ F, y t :=
      sum_le_sum fun t _ => le_max_right _ _
    rw [sum_sub_distrib, sum_const, nsmul_eq_mul, mul_one, ← sum_mul] at h1
    rw [sum_sub_distrib, sum_const, nsmul_eq_mul, ← hRx] at h2
    rw [← hfdef] at h1 h2
    have hLr0 : (0 : ℝ) ≤ L := Nat.cast_nonneg _
    have := mul_le_mul_of_nonneg_left h2 hLr0
    linarith
  rw [le_div_iff₀ hnr]
  exact final_alg R ε f η (R - f * η) n K L _ _ hε hRε hf0 hfη rfl hη.le hKε
    (by exact_mod_cast hK3) hnr hKLr hLr hN1r hmsum hcons'

lemma part3b (w : ℕ → Letter) (p : Letter → ℝ) (F : Finset Pattern) (hf : Freq w p) :
    ∃ R, IsGreatest (objectives F p) R ∧
      Tendsto (fun n => (packing (wordPrefix w n) F : ℝ) / (n : ℝ)) atTop (𝓝 R) := by
  have hp := p_nonneg w p hf
  obtain ⟨R, hR⟩ := exists_R F p hp
  refine ⟨R, hR, ?_⟩
  rw [Metric.tendsto_atTop]
  intro ε hε
  set f : ℝ := (F.card : ℝ)
  have hf0 : 0 ≤ f := Nat.cast_nonneg _
  set η : ℝ := ε / (2 * (f + 1))
  have hη : 0 < η := by positivity
  have hfη : f * η < ε := by
    simp only [η]
    rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
    nlinarith
  obtain ⟨N1, hN1⟩ := packing_ge w p F hf R hR (ε / 2) (by positivity)
  have hev := Filter.eventually_all.2 (fun a => (hf a).eventually (gt_mem_nhds
    (show p a < p a + η by linarith)))
  obtain ⟨N2, hN2⟩ := eventually_atTop.1 hev
  refine ⟨N1 + N2 + 1, fun n hn => ?_⟩
  have h1 := hN1 n (by omega)
  have h2 := packing_le w p F hp R hR η hη.le n (by omega) (fun a => (hN2 n (by omega) a).le)
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

theorem main_proof :
    (∀ (w : ℕ → Letter) (F : Finset Pattern) (n : ℕ),
      overlapCount w F n = (occurs (wordPrefix w n) F).card) ∧
    (∀ (n : ℕ) (w : Fin n → Letter) (F : Finset Pattern) (l : List (Triple n)),
      l.toFinset = occurs w F → best l ∅ = packing w F) ∧
    (∀ (w : ℕ → Letter) (p : Letter → ℝ) (F : Finset Pattern), Freq w p →
      Tendsto (fun n => (overlapCount w F n : ℝ) / (n:ℝ)^3) atTop
        (𝓝 ((∑ t ∈ F, p (t 0) * p (t 1) * p (t 2)) / 6)) ∧
      ∃ R, IsGreatest (objectives F p) R ∧
        Tendsto (fun n => (packing (wordPrefix w n) F : ℝ)/(n:ℝ)) atTop (𝓝 R)) ∧
    IsGreatest (objectives increasing (fun _ => 1/5)) (1/5) ∧
    IsGreatest (objectives repeated (fun _ => 1/5)) (23/80) :=
  ⟨part1, part2, fun w p F hf => ⟨part3a w p F hf, part3b w p F hf⟩, part4, part5⟩
end OMA.S_mo_87386

theorem OMA.solution : type_of% @OMA.S_mo_87386.main := by
  exact OMA.S_mo_87386.main_proof
