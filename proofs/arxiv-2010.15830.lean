import OMAStatements.S_arxiv_2010_15830

namespace OMA.S_arxiv_2010_15830

open MeasureTheory
open scoped ENNReal

lemma measurableSet_site {d : ℕ} (s : Set (Site d)) : MeasurableSet s :=
  (Set.to_countable s).measurableSet

lemma measurableSet_escape {d : ℕ} (A : Finset (Site d)) : MeasurableSet (escape A) := by
  have h : escape A = ⋂ n : ℕ, (fun p : Path d => p (n + 1)) ⁻¹' ((A : Set (Site d))ᶜ) := by
    ext p; simp [escape]
  rw [h]
  exact MeasurableSet.iInter fun n => (measurable_pi_apply (n + 1)) (measurableSet_site _)

lemma exists_last {d : ℕ} (A : Finset (Site d)) (p : Path d) :
    ∀ N : ℕ, (∀ k > N, p k ∉ A) → (∃ k, p k ∈ A) →
      ∃ n, p n ∈ A ∧ ∀ j : ℕ, p (n + (j + 1)) ∉ A := by
  intro N
  induction N with
  | zero =>
    intro h ⟨k, hk⟩
    refine ⟨0, ?_, fun j => h _ (by omega)⟩
    rcases Nat.eq_zero_or_pos k with h0 | h0
    · rw [← h0]; exact hk
    · exact absurd hk (h k h0)
  | succ N ih =>
    intro h hex
    by_cases hN : p (N + 1) ∈ A
    · exact ⟨N + 1, hN, fun j => h _ (by omega)⟩
    · refine ih (fun k hk => ?_) hex
      rcases Nat.lt_or_ge (N + 1) k with h1 | h1
      · exact h k h1
      · have : k = N + 1 := by omega
        rw [this]; exact hN

lemma last_exit {d : ℕ} (X : Walk d) (x : Site d) (A : Finset (Site d)) :
    X.law x (hit A) = ∑ a ∈ A, green X x a * X.law a (escape A) := by
  set E : ℕ → Site d → Set (Path d) :=
    fun n a => {p | p n = a ∧ (fun j => p (n + j)) ∈ escape A} with hE
  have hEmeas : ∀ n a, MeasurableSet (E n a) := by
    intro n a
    have h : E n a = (fun p : Path d => p n) ⁻¹' {a} ∩
        (fun (p : Path d) (j : ℕ) => p (n + j)) ⁻¹' escape A := by
      ext p; simp [hE]
    rw [h]
    refine MeasurableSet.inter ((measurable_pi_apply n) (measurableSet_site _)) ?_
    exact (measurable_pi_lambda _ fun j => measurable_pi_apply (n + j)) (measurableSet_escape A)
  have hEval : ∀ n a, X.law x (E n a) = X.law x (atSite n a) * X.law a (escape A) :=
    fun n a => X.markov x a n _ (measurableSet_escape A)
  set F : ℕ → Set (Path d) := fun n => ⋃ a ∈ A, E n a with hFdef
  have hFmem : ∀ n p, p ∈ F n ↔ p n ∈ A ∧ ∀ j : ℕ, p (n + (j + 1)) ∉ A := by
    intro n p
    simp only [hFdef, hE, Set.mem_iUnion, Set.mem_ofPred_eq, escape, exists_prop]
    constructor
    · rintro ⟨a, ha, rfl, h⟩
      exact ⟨ha, h⟩
    · rintro ⟨ha, h⟩
      exact ⟨p n, ha, rfl, h⟩
  have hFmeas : ∀ n, MeasurableSet (F n) := fun n =>
    Finset.measurableSet_biUnion A fun a _ => hEmeas n a
  have hF : ∀ n, X.law x (F n) = ∑ a ∈ A, X.law x (atSite n a) * X.law a (escape A) := by
    intro n
    rw [hFdef]
    rw [measure_biUnion_finset]
    · exact Finset.sum_congr rfl fun a _ => hEval n a
    · intro a _ b _ hab
      refine Set.disjoint_left.mpr fun p hp hq => hab ?_
      exact hp.1.symm.trans hq.1
    · intro a _; exact hEmeas n a
  have hdisj : Pairwise (Function.onFun Disjoint F) := by
    have key : ∀ n m, n < m → Disjoint (F n) (F m) := by
      intro n m hnm
      refine Set.disjoint_left.mpr fun p hp hq => ?_
      rw [hFmem] at hp hq
      have := hp.2 (m - n - 1)
      have e : n + (m - n - 1 + 1) = m := by omega
      rw [e] at this
      exact this hq.1
    intro n m hnm
    rcases Nat.lt_or_gt_of_ne hnm with h | h
    · exact key n m h
    · exact (key m n h).symm
  have hae : hit A =ᵐ[X.law x] ⋃ n, F n := by
    filter_upwards [X.transient x A] with p hp
    apply propext
    change p ∈ hit A ↔ p ∈ ⋃ n, F n
    rw [Set.mem_iUnion]
    constructor
    · intro hpA
      obtain ⟨N, hN⟩ := hp
      obtain ⟨n, hn⟩ := exists_last A p N hN hpA
      exact ⟨n, (hFmem n p).mpr hn⟩
    · rintro ⟨n, hn⟩
      exact ⟨n, ((hFmem n p).mp hn).1⟩
  rw [measure_congr hae, measure_iUnion hdisj hFmeas]
  simp_rw [hF]
  rw [Summable.tsum_finsetSum (fun a _ => ENNReal.summable)]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [ENNReal.tsum_mul_right]
  rfl

lemma hit_mono {d : ℕ} {A B : Finset (Site d)} (h : A ⊆ B) : hit A ⊆ hit B :=
  fun _ ⟨n, hn⟩ => ⟨n, h hn⟩

lemma cross_eq_left {d : ℕ} (X : Walk d) (A B : Finset (Site d)) :
    crossTerm X A B = (2 * (d : ℝ≥0∞)) * ∑ x ∈ A, X.law x (escape A) * X.law x (hit B) := by
  unfold crossTerm
  congr 1
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [last_exit, Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [mul_assoc]

lemma cross_eq_right {d : ℕ} (X : Walk d) (hsymm : ∀ x y, green X x y = green X y x)
    (A B : Finset (Site d)) :
    crossTerm X A B = (2 * (d : ℝ≥0∞)) * ∑ y ∈ B, X.law y (escape B) * X.law y (hit A) := by
  unfold crossTerm
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [last_exit, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [hsymm x y]
  ring

lemma cross_ne_top {d : ℕ} (X : Walk d) (hfin : ∀ x y, green X x y ≠ ⊤)
    (A B : Finset (Site d)) : crossTerm X A B ≠ ⊤ := by
  unfold crossTerm
  refine ENNReal.mul_ne_top (ENNReal.mul_ne_top (by simp) (by simp)) ?_
  refine ENNReal.sum_ne_top.mpr fun x _ => ENNReal.sum_ne_top.mpr fun y _ => ?_
  have := X.probability x
  have := X.probability y
  exact ENNReal.mul_ne_top (ENNReal.mul_ne_top (measure_ne_top _ _) (hfin x y))
    (measure_ne_top _ _)

end OMA.S_arxiv_2010_15830

open OMA.S_arxiv_2010_15830 MeasureTheory

theorem OMA.solution : type_of% @OMA.S_arxiv_2010_15830.main := by
  intro d X hsymm hfin A A' B B' hA hB
  refine ENNReal.toReal_mono (cross_ne_top X hfin A' B') ?_
  calc crossTerm X A B ≤ crossTerm X A B' := by
        rw [cross_eq_left X A B, cross_eq_left X A B']
        exact mul_le_mul' le_rfl (Finset.sum_le_sum fun x _ =>
          mul_le_mul' le_rfl (measure_mono (hit_mono hB)))
    _ ≤ crossTerm X A' B' := by
        rw [cross_eq_right X hsymm A B', cross_eq_right X hsymm A' B']
        exact mul_le_mul' le_rfl (Finset.sum_le_sum fun y _ =>
          mul_le_mul' le_rfl (measure_mono (hit_mono hA)))
