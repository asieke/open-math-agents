import OMAStatements.S_mo_76890

open Set Filter Topology
open OMA.S_mo_76890

noncomputable section
namespace IntervalPressure

variable {ι : Type} {g : ι → ℝ → ℝ} {n m : ℕ}

abbrev J : Set ℝ := OMA.S_mo_76890.segment

lemma zero_in : (0 : ℝ) ∈ J := ⟨le_rfl, zero_le_one⟩

lemma word_zero (w : Fin 0 → ι) : word g w = id := by simp [word]

lemma word_head (w : Fin (n+1) → ι) :
    word g w = word g (Fin.tail w) ∘ g (w 0) := by
  rw [word, List.ofFn_succ]
  rfl

lemma word_cons (i : ι) (w : Fin n → ι) :
    word g (Fin.cons i w) = word g w ∘ g i := by
  rw [word_head, Fin.cons_zero, Fin.tail_cons]

lemma word_append (u : Fin m → ι) (v : Fin n → ι) :
    word g (Fin.append u v) = word g v ∘ word g u := by
  have h (l : List ι) (f : ℝ → ℝ) :
      l.foldr (fun i h => h ∘ g i) f = f ∘ l.foldr (fun i h => h ∘ g i) id := by
    induction l with
    | nil => rfl
    | cons i l ih => rw [List.foldr_cons, ih]; rfl
  unfold word
  rw [List.ofFn_add, List.foldr_append, h]
  simp only [Fin.append_left', Fin.append_right]

section
variable (hg : Regular g)
include hg

lemma one_cont (i : ι) : ContinuousOn (g i) J :=
  fun x hx => (hg.diff i x hx).continuousAt.continuousWithinAt

lemma word_maps (w : Fin n → ι) : MapsTo (word g w) J J := by
  induction n with
  | zero => rw [word_zero]; exact mapsTo_id _
  | succ n ih => rw [word_head]; exact (ih _).comp (hg.maps _)

lemma word_diff (w : Fin n → ι) (x : ℝ) (hx : x ∈ J) : DifferentiableAt ℝ (word g w) x := by
  induction n generalizing x with
  | zero => rw [word_zero]; exact differentiableAt_id
  | succ n ih =>
    rw [word_head]
    exact (ih _ _ (hg.maps _ hx)).comp x (hg.diff _ x hx)

lemma word_cont (w : Fin n → ι) : ContinuousOn (word g w) J :=
  fun x hx => (word_diff hg w x hx).continuousAt.continuousWithinAt

lemma deriv_head (w : Fin (n+1) → ι) {x : ℝ} (hx : x ∈ J) :
    deriv (word g w) x = deriv (word g (Fin.tail w)) (g (w 0) x) * deriv (g (w 0)) x := by
  rw [word_head, deriv_comp x (word_diff hg _ _ (hg.maps _ hx)) (hg.diff _ _ hx)]

lemma word_nz (w : Fin n → ι) {x : ℝ} (hx : x ∈ J) : deriv (word g w) x ≠ 0 := by
  induction n generalizing x with
  | zero => simp [word_zero]
  | succ n ih =>
    rw [deriv_head hg w hx]
    exact mul_ne_zero (ih _ (hg.maps _ hx)) (hg.nz _ _ hx)

lemma word_smooth (w : Fin n → ι) : ContinuousOn (deriv (word g w)) J := by
  induction n with
  | zero => simp [word_zero, continuousOn_const]
  | succ n ih =>
    refine (((ih (Fin.tail w)).comp (one_cont hg (w 0)) (hg.maps _)).mul (hg.smooth (w 0))).congr ?_
    exact fun x hx => deriv_head hg w hx

lemma slope_at (w : Fin n → ι) : ∃ x ∈ J, |deriv (word g w) x| = slope g w := by
  exact (isCompact_Icc.image_of_continuousOn (word_smooth hg w).abs).sSup_mem
    (Nonempty.image _ ⟨0, zero_in⟩)

lemma slope_pos (w : Fin n → ι) : 0 < slope g w := by
  obtain ⟨x, hx, h⟩ := slope_at hg w
  rw [← h]
  exact abs_pos.mpr (word_nz hg w hx)

lemma le_slope (w : Fin n → ι) {x : ℝ} (hx : x ∈ J) : |deriv (word g w) x| ≤ slope g w :=
  le_csSup (isCompact_Icc.bddAbove_image (word_smooth hg w).abs) ⟨x, hx, rfl⟩

lemma slope_append (u : Fin m → ι) (v : Fin n → ι) :
    slope g (Fin.append u v) ≤ slope g u * slope g v := by
  obtain ⟨x, hx, h⟩ := slope_at hg (Fin.append u v)
  rw [← h, word_append, deriv_comp x (word_diff hg v _ (word_maps hg u hx))
    (word_diff hg u x hx), abs_mul, mul_comm]
  exact mul_le_mul (le_slope hg u hx) (le_slope hg v (word_maps hg u hx))
    (abs_nonneg _) (slope_pos hg u).le

variable [Fintype ι] [Nonempty ι]

lemma sum_pos (t : ℝ) (n : ℕ) : 0 < partitionSum g t n :=
  Finset.sum_pos (fun w _ => Real.rpow_pos_of_pos (slope_pos hg w) t) Finset.univ_nonempty

lemma log_subadd {t : ℝ} (ht : 0 ≤ t) :
    Subadditive (fun n => Real.log (partitionSum g t n)) := by
  intro k l
  have hk := sum_pos hg t k
  have hl := sum_pos hg t l
  rw [← Real.log_mul hk.ne' hl.ne']
  apply Real.log_le_log (sum_pos hg t _)
  unfold partitionSum
  rw [← (Fin.appendEquiv k l).sum_comp, Fintype.sum_prod_type, Finset.sum_mul]
  refine Finset.sum_le_sum fun u _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun v _ => ?_
  rw [← Real.mul_rpow (slope_pos hg u).le (slope_pos hg v).le]
  exact Real.rpow_le_rpow (slope_pos hg _).le (slope_append hg u v) ht

end


/- The pressure is a genuine limit and is Lipschitz on the positive ray.
   Neither assertion uses separation or uniform contraction. -/

def logStep (g : ι → ℝ → ℝ) (i : ι) (x : ℝ) := Real.log |deriv (g i) x|

def logWord (g : ι → ℝ → ℝ) {n : ℕ} (w : Fin n → ι) (x : ℝ) :=
  Real.log |deriv (word g w) x|

section
variable (hg : Regular g)
include hg

lemma logStep_cont (i : ι) : ContinuousOn (logStep g i) J :=
  (hg.smooth i).abs.log (fun x hx => abs_ne_zero.mpr (hg.nz i x hx))

lemma logWord_head (w : Fin (n+1) → ι) {x : ℝ} (hx : x ∈ J) :
    logWord g w x = logWord g (Fin.tail w) (g (w 0) x) + logStep g (w 0) x := by
  rw [logWord, deriv_head hg w hx, abs_mul,
    Real.log_mul (abs_ne_zero.mpr (word_nz hg _ (hg.maps _ hx)))
      (abs_ne_zero.mpr (hg.nz _ _ hx))]
  rfl

lemma logWord_le {B : ℝ} (hB : ∀ i x, x ∈ J → |logStep g i x| ≤ B)
    (w : Fin n → ι) {x : ℝ} (hx : x ∈ J) : |logWord g w x| ≤ n * B := by
  induction n generalizing x with
  | zero => simp [logWord, word_zero]
  | succ n ih =>
    rw [logWord_head hg w hx, Nat.cast_succ, add_mul, one_mul]
    exact (abs_add_le ..).trans (add_le_add (ih _ (hg.maps _ hx)) (hB _ _ hx))

lemma logSlope_le {B : ℝ} (hB : ∀ i x, x ∈ J → |logStep g i x| ≤ B)
    (w : Fin n → ι) : |Real.log (slope g w)| ≤ n * B := by
  obtain ⟨x, hx, h⟩ := slope_at hg w
  rw [← h]
  exact logWord_le hg hB w hx

variable [Fintype ι]

lemma step_bdd : ∃ B : ℝ, 0 ≤ B ∧ ∀ i x, x ∈ J → |logStep g i x| ≤ B := by
  classical
  have hb (i : ι) : ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ J, |logStep g i x| ≤ C := by
    obtain ⟨y, hy, h⟩ := isCompact_Icc.exists_isMaxOn ⟨0, zero_in⟩ (logStep_cont hg i).abs
    exact ⟨_, abs_nonneg (logStep g i y), fun x hx => h hx⟩
  choose C hC hc using hb
  exact ⟨∑ i, C i, Finset.sum_nonneg fun i _ => hC i, fun i x hx =>
    (hc i x hx).trans (Finset.single_le_sum (fun j _ => hC j) (Finset.mem_univ i))⟩

variable [Nonempty ι]

lemma pressure_limit {t : ℝ} (ht : 0 ≤ t) :
    Tendsto (fun n : ℕ => Real.log (partitionSum g t n) / n) atTop (𝓝 (pressure g t)) := by
  obtain ⟨B, hB, hb⟩ := step_bdd hg
  have ha := log_subadd hg ht
  have hlim : pressure g t = ha.lim := by rw [pressure, Subadditive.lim]
  rw [hlim]
  apply ha.tendsto_lim
  refine ⟨-(t*B), ?_⟩
  rintro _ ⟨k, rfl⟩
  by_cases hk : k = 0
  · simp only [hk, Nat.cast_zero, div_zero]
    exact neg_nonpos.mpr (mul_nonneg ht hB)
  let w : Fin k → ι := Classical.arbitrary _
  have hw : slope g w ^ t ≤ partitionSum g t k :=
    Finset.single_le_sum (f := fun v : Fin k → ι => slope g v ^ t)
      (fun v _ => Real.rpow_nonneg (slope_pos hg v).le _) (Finset.mem_univ w)
  apply (le_div_iff₀ (by positivity : (0:ℝ) < k)).mpr
  apply le_trans _ (Real.log_le_log (Real.rpow_pos_of_pos (slope_pos hg w) _) hw)
  rw [Real.log_rpow (slope_pos hg w)]
  have h := mul_le_mul_of_nonneg_left (abs_le.mp (logSlope_le hg hb w)).1 ht
  linarith

lemma pressure_one_side {B : ℝ} (hb : ∀ i x, x ∈ J → |logStep g i x| ≤ B)
    {t s : ℝ} (ht : 0 ≤ t) (hs : 0 ≤ s) :
    pressure g t ≤ pressure g s + B * |t-s| := by
  apply le_of_tendsto_of_tendsto (pressure_limit hg ht) ((pressure_limit hg hs).add_const _)
  filter_upwards [eventually_gt_atTop 0] with k hk
  let c : ℝ := k * B * |t-s|
  have hsum : partitionSum g t k ≤ partitionSum g s k * Real.exp c := by
    unfold partitionSum
    rw [Finset.sum_mul]
    apply Finset.sum_le_sum
    intro w _
    have hp := slope_pos hg w
    apply (Real.log_le_log_iff (Real.rpow_pos_of_pos hp t)
      (mul_pos (Real.rpow_pos_of_pos hp s) (Real.exp_pos c))).mp
    rw [Real.log_mul (Real.rpow_pos_of_pos hp _).ne' (Real.exp_pos _).ne', Real.log_exp,
      Real.log_rpow hp, Real.log_rpow hp]
    have h := (le_abs_self (Real.log (slope g w) * (t-s))).trans
      ((abs_mul ..).le.trans (mul_le_mul_of_nonneg_right (logSlope_le hg hb w)
        (abs_nonneg (t-s))))
    unfold c
    linarith
  have h := Real.log_le_log (sum_pos hg t k) hsum
  rw [Real.log_mul (sum_pos hg s k).ne' (Real.exp_pos c).ne', Real.log_exp] at h
  have hk' : (0 : ℝ) < k := by positivity
  change Real.log _ / (k : ℝ) ≤ Real.log _ / (k : ℝ) + _
  rw [div_le_iff₀ hk', add_mul, div_mul_cancel₀ _ hk'.ne']
  unfold c at h
  linarith

lemma pressure_cont : ContinuousOn (pressure g) (Ici 0) := by
  obtain ⟨B, hB, hb⟩ := step_bdd hg
  apply (LipschitzOnWith.of_dist_le_mul (K := ⟨B, hB⟩) _).continuousOn
  intro x hx y hy
  rw [Real.dist_eq, Real.dist_eq]
  change |pressure g x - pressure g y| ≤ B * |x-y|
  have h := pressure_one_side hg hb (t := x) (s := y) hx hy
  have h' := pressure_one_side hg hb (t := y) (s := x) hy hx
  rw [abs_sub_comm y x] at h'
  exact abs_le.mpr ⟨by linarith, by linarith⟩

end


/- Track pairs of points in one common cylinder. A persistent pair of
   distinct points would place the whole intervening interval in the limit. -/

def Shrinks (g : ι → ℝ → ℝ) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∀ᶠ k : ℕ in atTop, ∀ w : Fin k → ι,
    ∀ x ∈ J, ∀ y ∈ J, dist (word g w x) (word g w y) < δ

def pairs (g : ι → ℝ → ℝ) (k : ℕ) : Set (ℝ × ℝ) :=
  ⋃ w : Fin k → ι, (word g w '' J) ×ˢ (word g w '' J)

section
variable (hg : Regular g)
include hg

lemma pairs_nested (k : ℕ) : pairs g (k+1) ⊆ pairs g k := by
  rintro ⟨x,y⟩ h
  obtain ⟨w, ⟨a, ha, rfl⟩, b, hb, rfl⟩ := mem_iUnion.mp h
  rw [word_head]
  exact mem_iUnion.mpr ⟨Fin.tail w, ⟨_, hg.maps _ ha, rfl⟩, ⟨_, hg.maps _ hb, rfl⟩⟩

lemma interval_of_pair {x y : ℝ} (h : ∀ k, (x,y) ∈ pairs g k) :
    Icc x y ⊆ limitSet g ∧ Icc y x ⊆ limitSet g := by
  constructor
  · intro z hz
    apply mem_iInter.mpr
    intro k
    obtain ⟨w, ⟨a, ha, hax⟩, b, hb, hby⟩ := mem_iUnion.mp (h k)
    change word g w a = x at hax
    change word g w b = y at hby
    rw [← hax, ← hby] at hz
    exact mem_iUnion.mpr ⟨w,
      isPreconnected_Icc.intermediate_value ha hb (word_cont hg w) hz⟩
  · intro z hz
    apply mem_iInter.mpr
    intro k
    obtain ⟨w, ⟨a, ha, hax⟩, b, hb, hby⟩ := mem_iUnion.mp (h k)
    change word g w a = x at hax
    change word g w b = y at hby
    rw [← hax, ← hby] at hz
    exact mem_iUnion.mpr ⟨w,
      isPreconnected_Icc.intermediate_value hb ha (word_cont hg w) hz⟩

lemma shrink_of_thin [Fintype ι] (ht : ∀ x y : ℝ, x < y → ¬ Icc x y ⊆ limitSet g) :
    Shrinks g := by
  intro δ hδ
  let S (k : ℕ) := pairs g k ∩ {p : ℝ × ℝ | δ ≤ dist p.1 p.2}
  have hc (k) : IsCompact (S k) := by
    apply IsCompact.inter_right _ (isClosed_le continuous_const (continuous_fst.dist continuous_snd))
    apply isCompact_iUnion
    intro w
    have h := isCompact_Icc.image_of_continuousOn (word_cont hg w)
    exact h.prod h
  have hn (k) : S (k+1) ⊆ S k := inter_subset_inter_left _ (pairs_nested hg k)
  have hempty : ∃ k, ¬ (S k).Nonempty := by
    by_contra! hs
    obtain ⟨⟨x,y⟩, hxy⟩ :=
      IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
        S hn hs (hc _) (fun k => (hc k).isClosed)
    have hp := interval_of_pair hg (x := x) (y := y) fun k => (mem_iInter.mp hxy k).1
    have hne : x ≠ y := dist_pos.mp (lt_of_lt_of_le hδ (mem_iInter.mp hxy 0).2)
    exact (lt_or_gt_of_ne hne).elim (fun h => ht x y h hp.1) (fun h => ht y x h hp.2)
  obtain ⟨N, hN⟩ := hempty
  filter_upwards [eventually_ge_atTop N] with k hk w x hx y hy
  by_contra! h
  apply hN
  have hm : Antitone S := antitone_nat_of_succ_le hn
  exact ⟨(word g w x, word g w y), hm hk
    ⟨mem_iUnion.mpr ⟨w, ⟨x, hx, rfl⟩, ⟨y, hy, rfl⟩⟩, h⟩⟩

end


/- Only subexponential distortion is needed. The first finitely many steps
   have a fixed log cost. Each later step costs at most any prescribed ε. -/

section
variable [Fintype ι] (hg : Regular g)
include hg

lemma late_steps (hs : Shrinks g) {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ k ≥ N, ∀ i (w : Fin k → ι), ∀ x ∈ J, ∀ y ∈ J,
      logStep g i (word g w x) ≤ logStep g i (word g w y) + ε := by
  rw [← eventually_atTop]
  apply eventually_all.mpr
  intro i
  have hu := isCompact_Icc.uniformContinuousOn_of_continuous (logStep_cont hg i)
  obtain ⟨δ, hδ, h⟩ := Metric.uniformContinuousOn_iff.mp hu ε hε
  filter_upwards [hs δ hδ] with k hk w x hx y hy
  have hi := h _ (word_maps hg w hx) _ (word_maps hg w hy) (hk w x hx y hy)
  rw [Real.dist_eq] at hi
  linarith [(abs_lt.mp hi).2]

omit [Fintype ι] in
lemma log_end (u : Fin n → ι) (v : Fin 1 → ι) {x : ℝ} (hx : x ∈ J) :
    logWord g (Fin.append u v) x = logStep g (v 0) (word g u x) + logWord g u x := by
  have hv : word g v = g (v 0) := by rw [word_head, word_zero, Function.id_comp]
  rw [logWord, word_append, hv,
    deriv_comp x (hg.diff _ _ (word_maps hg u hx)) (word_diff hg u _ hx), abs_mul,
    Real.log_mul (abs_ne_zero.mpr (hg.nz _ _ (word_maps hg u hx)))
      (abs_ne_zero.mpr (word_nz hg _ hx))]
  rfl

lemma distortion (hs : Shrinks g) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, ∀ k : ℕ, ∀ w : Fin k → ι, ∀ x ∈ J, ∀ y ∈ J,
      logWord g w x ≤ logWord g w y + (C + k * ε) := by
  obtain ⟨N, hN⟩ := late_steps hg hs hε
  obtain ⟨B, hB, hb⟩ := step_bdd hg
  refine ⟨2 * N * B, ?_⟩
  intro k
  induction k with
  | zero =>
    intro w x hx y hy
    simp only [logWord, word_zero, deriv_id, abs_one, Real.log_one, Nat.cast_zero, zero_mul,
      zero_add, add_zero]
    positivity
  | succ k ih =>
    intro w x hx y hy
    by_cases hk : N ≤ k
    · obtain ⟨⟨u, v⟩, rfl⟩ := (Fin.appendEquiv (α := ι) k 1).surjective w
      rw [show Fin.appendEquiv k 1 (u, v) = Fin.append u v from rfl,
        log_end hg _ _ hx, log_end hg _ _ hy, Nat.cast_succ]
      linarith [ih u x hx y hy, hN k hk (v 0) u x hx y hy]
    · have hk' : ((k+1 : ℕ) : ℝ) ≤ N := by exact_mod_cast Nat.succ_le_of_lt (lt_of_not_ge hk)
      have hm := mul_le_mul_of_nonneg_right hk' hB
      have hx' := (abs_le.mp (logWord_le hg hb w hx)).2
      have hy' := (abs_le.mp (logWord_le hg hb w hy)).1
      linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) (k+1)) hε.le]

lemma slope_distortion (hs : Shrinks g) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, ∀ k : ℕ, ∀ w : Fin k → ι, ∀ x ∈ J,
      Real.log (slope g w) ≤ logWord g w x + (C + k * ε) := by
  obtain ⟨C, h⟩ := distortion hg hs hε
  refine ⟨C, fun k w x hx => ?_⟩
  obtain ⟨y, hy, hy'⟩ := slope_at hg w
  rw [← hy']
  exact h k w y hy x hx

end


/- Pointwise iterates of the transfer operator applied to one. -/

section
variable [Fintype ι]

def iterateAt (g : ι → ℝ → ℝ) (t : ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  ∑ w : Fin n → ι, |deriv (word g w) x| ^ t

lemma iter_zero (t x : ℝ) : iterateAt g t 0 x = 1 := by
  simp [iterateAt, word_zero]

variable (hg : Regular g)
include hg

lemma iter_next (t : ℝ) (k : ℕ) {x : ℝ} (hx : x ∈ J) :
    iterateAt g t (k+1) x = ∑ i, |deriv (g i) x| ^ t * iterateAt g t k (g i x) := by
  unfold iterateAt
  rw [← (Fin.consEquiv (n := k) (fun _ => ι)).sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun w _ => ?_
  change |deriv (word g (Fin.cons i w)) x| ^ t = _
  rw [word_cons, deriv_comp x (word_diff hg _ _ (hg.maps _ hx)) (hg.diff _ _ hx), abs_mul,
    Real.mul_rpow (abs_nonneg _) (abs_nonneg _), mul_comm]

lemma iter_le {t : ℝ} (ht : 0 ≤ t) (k : ℕ) {x : ℝ} (hx : x ∈ J) :
    iterateAt g t k x ≤ partitionSum g t k := by
  exact Finset.sum_le_sum fun w _ => Real.rpow_le_rpow (abs_nonneg _) (le_slope hg w hx) ht

lemma upper_iter {b : ℝ} (hu : Upper g b) :
    ∃ x ∈ J, ∃ C : ℝ, 1 ≤ C ∧ ∀ k : ℕ, iterateAt g b k x ≤ C := by
  obtain ⟨D, u, ⟨x₀, hx₀⟩, hd, hm, h⟩ := hu
  have hi (k : ℕ) (x : ℝ) (hx : x ∈ D) : iterateAt g b k x ≤ u x := by
    induction k generalizing x with
    | zero => rw [iter_zero]; exact (h _ hx).1
    | succ k ih =>
      rw [iter_next hg _ _ (hd hx)]
      refine le_trans (Finset.sum_le_sum fun i _ => ?_) (h x hx).2
      exact mul_le_mul_of_nonneg_left (ih _ (hm _ hx)) (Real.rpow_nonneg (abs_nonneg _) _)
  exact ⟨x₀, hd hx₀, u x₀, (h _ hx₀).1, fun k => hi k _ hx₀⟩

lemma lower_factor {a : ℝ} (hl : Lower g a) :
    ∃ (v : ℝ → ℝ) (B r : ℝ), 1 < r ∧ ∀ x ∈ J, (0 < v x ∧ v x ≤ B) ∧
      r * v x ≤ ∑ i, min 1 (|deriv (g i) x| ^ a) * v (g i x) := by
  obtain ⟨v, hv, h⟩ := hl
  let F := fun x => ∑ i, min 1 (|deriv (g i) x| ^ a) * v (g i x)
  have hc : ContinuousOn F J := by
    apply continuousOn_finsetSum
    intro i _
    have hc := (hg.smooth i).abs.rpow_const (p := a)
      (fun x hx => Or.inl (abs_ne_zero.mpr (hg.nz i x hx)))
    exact ((continuousOn_const (c := (1:ℝ))).inf hc).mul (hv.comp (one_cont hg i) (hg.maps i))
  have hd := hc.div hv (fun x hx => (h x hx).1.ne')
  obtain ⟨x, hx, hr⟩ := isCompact_Icc.exists_isMinOn ⟨0, zero_in⟩ hd
  obtain ⟨y, hy, hb⟩ := isCompact_Icc.exists_isMaxOn ⟨0, zero_in⟩ hv
  refine ⟨v, v y, F x / v x, (one_lt_div (h x hx).1).mpr (h x hx).2, ?_⟩
  intro z hz
  exact ⟨⟨(h z hz).1, hb hz⟩, (le_div_iff₀ (h z hz).1).mp (hr hz)⟩

lemma lower_iter {a t : ℝ} (hl : Lower g a) (ht : 0 ≤ t) (hta : t ≤ a) :
    ∃ c r : ℝ, 0 < c ∧ 1 < r ∧ ∀ k : ℕ, r ^ k * c ≤ partitionSum g t k := by
  obtain ⟨v, B, r, hr, h⟩ := lower_factor hg hl
  have hp := (h 0 zero_in).1
  have hB := hp.1.trans_le hp.2
  have he (k : ℕ) (x : ℝ) (hx : x ∈ J) : r ^ k * v x ≤ iterateAt g t k x * B := by
    induction k generalizing x with
    | zero => rw [iter_zero, pow_zero, one_mul, one_mul]; exact (h x hx).1.2
    | succ k ih =>
      rw [pow_succ, mul_assoc, iter_next hg _ _ hx]
      apply (mul_le_mul_of_nonneg_left (h x hx).2 (by positivity : 0 ≤ r^k)).trans
      rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_le_sum fun i _ => ?_
      have hi : min 1 (|deriv (g i) x| ^ a) ≤ |deriv (g i) x| ^ t := by
        rcases le_total 1 |deriv (g i) x| with h' | h'
        · exact (min_le_left ..).trans (Real.one_le_rpow h' ht)
        · exact (min_le_right ..).trans
            (Real.rpow_le_rpow_of_exponent_ge (abs_pos.mpr (hg.nz i _ hx)) h' hta)
      rw [mul_left_comm, mul_assoc (|deriv (g i) x| ^ t)]
      exact mul_le_mul hi (ih _ (hg.maps i hx))
        (mul_nonneg (by positivity) (h _ (hg.maps i hx)).1.1.le) (Real.rpow_nonneg (abs_nonneg _) _)
  refine ⟨v 0 / B, r, div_pos hp.1 hB, hr, fun k => ?_⟩
  rw [← mul_div_assoc, div_le_iff₀ hB]
  exact (he k _ zero_in).trans (mul_le_mul_of_nonneg_right (iter_le hg ht k zero_in) hB.le)

end


section
variable [Fintype ι] [Nonempty ι] (hg : Regular g)
include hg

lemma pressure_pos {a t : ℝ} (hl : Lower g a) (ht : 0 ≤ t) (hta : t ≤ a) :
    0 < pressure g t := by
  obtain ⟨c, r, hc, hr, h⟩ := lower_iter hg hl ht hta
  have hr' := zero_lt_one.trans hr
  have hl' : Tendsto (fun n : ℕ => Real.log r + Real.log c / n) atTop (𝓝 (Real.log r)) := by
    simpa only [add_zero] using
      ((tendsto_const_nhds (x := Real.log c)).div_atTop
        (tendsto_natCast_atTop_atTop (R := ℝ))).const_add (Real.log r)
  apply (Real.log_pos hr).trans_le
  apply le_of_tendsto_of_tendsto hl' (pressure_limit hg ht)
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hle := Real.log_le_log (mul_pos (pow_pos hr' n) hc) (h n)
  rw [Real.log_mul (pow_pos hr' n).ne' hc.ne', Real.log_pow] at hle
  have hn' : (0:ℝ) < n := by positivity
  rw [le_div_iff₀ hn', add_mul, div_mul_cancel₀ _ hn'.ne']
  linarith

lemma partition_upper (hs : Shrinks g) {b : ℝ} (hb : 0 ≤ b) (hu : Upper g b)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ A : ℝ, ∀ k : ℕ, Real.log (partitionSum g b k) ≤ A + k * (b*ε) := by
  obtain ⟨x, hx, C, hC, hu'⟩ := upper_iter hg hu
  obtain ⟨L, hL⟩ := slope_distortion hg hs hε
  refine ⟨Real.log C + b * L, fun k => ?_⟩
  let r := Real.exp (b * (L + k * ε))
  have hr : 0 < r := Real.exp_pos _
  have hsum : partitionSum g b k ≤ iterateAt g b k x * r := by
    unfold partitionSum iterateAt
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun w _ => ?_
    have hp := abs_pos.mpr (word_nz hg w hx)
    apply (Real.log_le_log_iff (Real.rpow_pos_of_pos (slope_pos hg w) b)
      (mul_pos (Real.rpow_pos_of_pos hp _) hr)).mp
    rw [Real.log_mul (Real.rpow_pos_of_pos hp _).ne' hr.ne',
      Real.log_rpow (slope_pos hg _), Real.log_rpow hp]
    unfold r
    rw [Real.log_exp, ← mul_add]
    exact mul_le_mul_of_nonneg_left (hL k w x hx) hb
  have he := hsum.trans (mul_le_mul_of_nonneg_right (hu' k) hr.le)
  have hf := Real.log_le_log (sum_pos hg b k) he
  rw [Real.log_mul (zero_lt_one.trans_le hC).ne' hr.ne'] at hf
  unfold r at hf
  rw [Real.log_exp] at hf
  linarith

lemma pressure_upper (hs : Shrinks g) {b : ℝ} (hb : 0 ≤ b) (hu : Upper g b) :
    pressure g b ≤ 0 := by
  have haux (ε : ℝ) (hε : 0 < ε) : pressure g b ≤ b*ε := by
    obtain ⟨A, hA⟩ := partition_upper hg hs hb hu hε
    have hl : Tendsto (fun n : ℕ => A / n + b*ε) atTop (𝓝 (b*ε)) := by
      simpa only [zero_add] using
        ((tendsto_const_nhds (x := A)).div_atTop
          (tendsto_natCast_atTop_atTop (R := ℝ))).add_const (b*ε)
    apply le_of_tendsto_of_tendsto (pressure_limit hg hb) hl
    filter_upwards [eventually_gt_atTop 0] with k hk
    have hk' : (0:ℝ) < k := by positivity
    rw [div_le_iff₀ hk', add_mul, div_mul_cancel₀ _ hk'.ne']
    linarith [hA k]
  have ht : Tendsto (fun ε : ℝ => b * ε) (𝓝[>] 0) (𝓝 0) := by
    have hid : Tendsto (fun ε : ℝ => ε) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
    simpa only [mul_zero] using hid.const_mul b
  apply ge_of_tendsto ht
  filter_upwards [self_mem_nhdsWithin] with ε hε
  exact haux ε hε

lemma certify (hs : Shrinks g) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (hl : Lower g a) (hu : Upper g b) : Bracket g a b := by
  have hb := ha.trans hab
  have h₀ := pressure_pos hg hl le_rfl ha
  have h₁ := pressure_upper hg hs hb hu
  let P := fun t : ℝ => pressure g (max t 0)
  have hp : Continuous P :=
    (pressure_cont hg).comp_continuous (continuous_id.sup continuous_const)
      (fun x => le_max_right x 0)
  obtain ⟨z, hz, e⟩ := intermediate_value_Icc' hb
    ((pressure_cont hg).mono (Icc_subset_Ici_self)) (show 0 ∈ Icc _ _ from ⟨h₁, h₀.le⟩)
  have hs' : IsCompact (Icc 0 b ∩ {s | P s = 0}) :=
    isCompact_Icc.inter_right (isClosed_eq hp continuous_const)
  obtain ⟨d, ⟨⟨hd, hdb⟩, hdP⟩, hle⟩ := hs'.exists_isLeast
    ⟨z, hz, show pressure g (max z 0) = 0 by rwa [max_eq_left hz.1]⟩
  change pressure g (max d 0) = 0 at hdP
  rw [max_eq_left hd] at hdP
  refine ⟨d, ⟨⟨hd, hdP⟩, ?_⟩, ?_, hdb⟩
  · rintro t ⟨ht, htP⟩
    rcases le_total t b with htb | htb
    · exact hle ⟨⟨ht, htb⟩, show pressure g (max t 0) = 0 by rwa [max_eq_left ht]⟩
    · exact hdb.trans htb
  · by_contra! h
    exact (pressure_pos hg hl hd h).ne' hdP

end


/- A quadratic branch with a neutral fixed point at zero and a disjoint
   affine branch. The quadratic has only polynomial contraction near zero. -/

lemma quad_der (x : ℝ) : HasDerivAt (demo false) (1 - x/250) x := by
  change HasDerivAt (fun x : ℝ => x - x^2/500) _ _
  have h := (hasDerivAt_id' x).sub (((hasDerivAt_id' x).pow 2).div_const 500)
  rw [show 1 - x/250 = 1 - ((2:ℕ):ℝ) * x ^ (2-1 : ℕ) * 1 / 500 by norm_num; ring]
  exact h

lemma lin_der (x : ℝ) : HasDerivAt (demo true) (1/1250) x := by
  exact ((hasDerivAt_id' x).div_const 1250).const_add (999/1000)

lemma quad_range {x : ℝ} (hx : x ∈ J) :
    (499/500)*x ≤ demo false x ∧ demo false x ≤ 499/500 := by
  obtain ⟨h₁, h₂⟩ := hx
  change (0 : ℝ) ≤ x at h₁
  change x ≤ (1 : ℝ) at h₂
  unfold demo
  constructor <;> nlinarith

lemma lin_range {x : ℝ} (hx : x ∈ J) :
    999/1000 ≤ demo true x ∧ demo true x ≤ 4999/5000 := by
  obtain ⟨h₁, h₂⟩ := hx
  unfold demo
  constructor <;> linarith

lemma quad_reg : Regular demo where
  maps := by
    intro i x hx
    rcases i with _|_
    · have h := quad_range hx
      exact ⟨(mul_nonneg (by norm_num : (0:ℝ) ≤ 499/500) hx.1).trans h.1, h.2.trans (by norm_num)⟩
    · have h := lin_range hx
      exact ⟨le_trans (by norm_num) h.1, h.2.trans (by norm_num)⟩
  diff := by
    rintro (_|_) x _
    · exact (quad_der x).differentiableAt
    · exact (lin_der x).differentiableAt
  smooth := by
    rintro (_|_)
    · rw [show deriv (demo false) = fun x => 1 - x / 250 from
        funext fun x => (quad_der x).deriv]
      fun_prop
    · rw [show deriv (demo true) = fun _ => 1/1250 from funext fun x => (lin_der x).deriv]
      exact continuousOn_const
  nz := by
    rintro (_|_) x hx
    · rw [(quad_der _).deriv]
      linarith [hx.2]
    · rw [(lin_der _).deriv]
      norm_num

lemma demo_disjoint : Disjoint (demo false '' J) (demo true '' J) := by
  rw [Set.disjoint_left]
  rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, e⟩
  linarith [(quad_range hx).2, (lin_range hy).1]

lemma step_contract (i : Bool) {x y : ℝ} (hx : x ∈ J) (hy : y ∈ J) :
    dist (demo i x) (demo i y) ≤ 500 * dist x y / (500 + dist x y) := by
  rw [Real.dist_eq, Real.dist_eq]
  apply (le_div_iff₀ (by positivity : 0 < 500 + |x-y|)).mpr
  have hd : |x-y| ≤ x+y := abs_le.mpr ⟨by linarith [hx.1], by linarith [hy.1]⟩
  have hxy : x+y ≤ 2 := by linarith [hx.2, hy.2]
  cases i
  · rw [show demo false x - demo false y = (x-y) * (1-(x+y)/500) by unfold demo; ring,
      abs_mul, abs_of_nonneg (by linarith : 0 ≤ 1-(x+y)/500), mul_assoc, mul_comm 500]
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    nlinarith [mul_nonneg (show 0 ≤ x+y by linarith [abs_nonneg (x-y)]) (abs_nonneg (x-y))]
  · rw [show demo true x - demo true y = (x-y) / 1250 by unfold demo; ring, abs_div,
      abs_of_pos (by norm_num : (0 : ℝ) < 1250)]
    nlinarith [mul_nonneg (abs_nonneg (x-y)) (show 0 ≤ 2 - |x-y| by linarith)]

lemma demo_decay (w : Fin n → Bool) {x y : ℝ} (hx : x ∈ J) (hy : y ∈ J) :
    dist (word demo w x) (word demo w y) ≤ 500 / (500 + n) := by
  induction n with
  | zero =>
    rw [word_zero, id_eq, id_eq, Real.dist_eq]
    norm_num
    exact abs_le.mpr ⟨by linarith [hx.1, hy.2], by linarith [hx.2, hy.1]⟩
  | succ k ih =>
    obtain ⟨⟨u, v⟩, rfl⟩ := (Fin.appendEquiv (α := Bool) k 1).surjective w
    have hv : word demo v = demo (v 0) := by rw [word_head, word_zero, Function.id_comp]
    rw [show Fin.appendEquiv k 1 (u,v) = Fin.append u v from rfl, word_append, hv,
      Function.comp_apply, Function.comp_apply, Nat.cast_succ]
    apply (step_contract _ (word_maps quad_reg u hx) (word_maps quad_reg u hy)).trans
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hi := (le_div_iff₀ (by positivity : 0 < (500:ℝ) + k)).mp (ih u)
    linarith

lemma demo_shrink : Shrinks demo := by
  intro δ hδ
  have h : Tendsto (fun n : ℕ => (500 : ℝ) / (500 + n)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_left _ _ tendsto_natCast_atTop_atTop)
  filter_upwards [h.eventually (gt_mem_nhds hδ)] with k hk w x hx y hy
  exact (demo_decay w hx hy).trans_lt hk


/- All rational-power comparisons below reduce to integer powers. -/

lemma lin_low : (1632/1000000 : ℝ) ≤ (1/1250:ℝ) ^ (9/10:ℝ) := by
  apply le_of_pow_le_pow_left₀ (by decide : (10:ℕ) ≠ 0) (by positivity)
  rw [← Real.rpow_mul_natCast (by norm_num), show (9/10:ℝ) * ((10:ℕ):ℝ) = ((9:ℕ):ℝ) by
    norm_num, Real.rpow_natCast]
  norm_num

lemma lin_high : (1/1250:ℝ) ^ (37/41:ℝ) ≤ (1605/1000000 : ℝ) := by
  apply le_of_pow_le_pow_left₀ (by decide : (41:ℕ) ≠ 0) (by positivity)
  rw [← Real.rpow_mul_natCast (by norm_num), show (37/41:ℝ) * ((41:ℕ):ℝ) = ((37:ℕ):ℝ) by
    norm_num, Real.rpow_natCast]
  norm_num

lemma endpoint_low : (1 - 3602/1000000 : ℝ) ≤ (249/250:ℝ) ^ (9/10:ℝ) := by
  apply le_of_pow_le_pow_left₀ (by decide : (10:ℕ) ≠ 0) (by positivity)
  rw [← Real.rpow_mul_natCast (by norm_num), show (9/10:ℝ) * ((10:ℕ):ℝ) = ((9:ℕ):ℝ) by
    norm_num, Real.rpow_natCast]
  norm_num

lemma quad_low {x : ℝ} (hx : x ∈ J) :
    1 - (3602/1000000)*x ≤ (1 - x/250) ^ (9/10:ℝ) := by
  have h := (Real.concaveOn_rpow (p := (9/10:ℝ)) (by norm_num) (by norm_num)).2
    (show (249/250:ℝ) ∈ Ici 0 by norm_num)
    (show (1:ℝ) ∈ Ici 0 by norm_num)
    hx.1 (sub_nonneg.mpr hx.2) (show x + (1-x) = 1 by ring)
  simp only [smul_eq_mul, Real.one_rpow, mul_one] at h
  rw [show x * (249/250) + (1-x) = 1 - x/250 by ring] at h
  linarith [mul_le_mul_of_nonneg_left endpoint_low hx.1]

lemma quad_high {x : ℝ} (hx : x ∈ J) :
    (1 - x/250) ^ (37/41:ℝ) ≤ 1 - (37/41)*(x/250) := by
  rw [sub_eq_add_neg, sub_eq_add_neg, ← mul_neg]
  exact rpow_one_add_le_one_add_mul_self (by linarith [hx.2]) (by norm_num) (by norm_num)

lemma lower_arithmetic {x : ℝ} (hx : x ∈ J) :
    1 / (x + 1/1000) < (1632/1000000) / (demo true x + 1/1000) +
      (1 - (3602/1000000)*x) / (demo false x + 1/1000) := by
  let y := x + 1/1000
  let q := demo false x + 1/1000
  let l := demo true x + 1/1000
  have hy : 0 < y := by unfold y; linarith [hx.1]
  have hq : (499/500)*y ≤ q := by unfold y q; linarith [(quad_range hx).1]
  have hq' : 0 < q := lt_of_lt_of_le (by positivity) hq
  have hl : 0 < l := by unfold l; linarith [(lin_range hx).1]
  have hl' : l ≤ 1001/1000 := by unfold l; linarith [(lin_range hx).2]
  have hs : q - (1 - (3602/1000000)*x) * y ≤ (1625/1000000) * y^2 := by
    have he : q = y - x^2/500 := by unfold q y demo; ring
    rw [he]
    nlinarith [sq_nonneg (x - 1801/2000*y), sq_nonneg y]
  have hlt : l * (q - (1 - (3602/1000000)*x)*y) < (1632/1000000) * q * y := by
    apply (mul_le_mul_of_nonneg_left hs hl.le).trans_lt
    have h₁ := mul_le_mul_of_nonneg_right hl' (sq_nonneg y)
    have h₂ := mul_le_mul_of_nonneg_right hq hy.le
    nlinarith [sq_pos_of_pos hy]
  change 1/y < (1632/1000000)/l + (1 - (3602/1000000)*x)/q
  field_simp
  linarith

lemma upper_arithmetic {x : ℝ} (hx : x ∈ J) (hx' : 0 < x) :
    (1605/1000000) / demo true x + (1 - (37/41)*(x/250)) / demo false x ≤ 1/x := by
  have hq : 0 < demo false x := lt_of_lt_of_le (by positivity) (quad_range hx).1
  have hl := (lin_range hx).1
  have hl' : 0 < demo true x := by linarith
  have h₁ : (1605/1000000) / demo true x ≤ 1608/1000000 := by
    rw [div_le_iff₀ hl']
    linarith
  apply (add_le_add_left h₁ _).trans
  have he : demo false x = x - x^2/500 := rfl
  field_simp
  rw [he]
  nlinarith [sq_nonneg x, pow_pos hx' 3]


lemma demo_lower : Lower demo (9/10) := by
  refine ⟨fun x => 1 / (x + 1/1000), ?_, fun x hx => ?_⟩
  · exact continuousOn_const.div (continuousOn_id.add continuousOn_const)
      (fun x hx => by change x + 1/1000 ≠ (0:ℝ); linarith [hx.1])
  have hq : 0 < demo false x + 1/1000 := by linarith [(quad_reg.maps false hx).1]
  have hl : 0 < demo true x + 1/1000 := by linarith [(lin_range hx).1]
  have hp : 0 ≤ 1 - x/250 := by linarith [hx.2]
  refine ⟨one_div_pos.mpr (by linarith [hx.1]), (lower_arithmetic hx).trans_le ?_⟩
  rw [Fintype.sum_bool, (quad_der x).deriv, (lin_der x).deriv, abs_of_nonneg hp,
    abs_of_pos (by norm_num : (0:ℝ) < 1/1250), min_eq_right
      (Real.rpow_le_one (by norm_num : (0:ℝ) ≤ 1/1250) (by norm_num) (by norm_num : (0:ℝ) ≤ 9/10)),
    min_eq_right (Real.rpow_le_one hp (by linarith [hx.1]) (by norm_num : (0:ℝ) ≤ 9/10)),
    ← mul_div_assoc, mul_one, ← mul_div_assoc, mul_one]
  exact add_le_add (div_le_div_of_nonneg_right lin_low hl.le)
    (div_le_div_of_nonneg_right (quad_low hx) hq.le)

lemma demo_upper : Upper demo (37/41) := by
  refine ⟨Ioc 0 1, fun x => 1/x, ⟨1, zero_lt_one, le_rfl⟩,
    fun x hx => ⟨hx.1.le, hx.2⟩, ?_, ?_⟩
  · intro i x hx
    have hx' : x ∈ J := ⟨hx.1.le, hx.2⟩
    refine ⟨?_, (quad_reg.maps i hx').2⟩
    cases i
    · exact lt_of_lt_of_le (mul_pos (by norm_num) hx.1) (quad_range hx').1
    · exact lt_of_lt_of_le (by norm_num) (lin_range hx').1
  intro x hx
  have hx' : x ∈ J := ⟨hx.1.le, hx.2⟩
  refine ⟨(one_le_div hx.1).mpr hx.2, ?_⟩
  apply le_trans _ (upper_arithmetic hx' hx.1)
  rw [Fintype.sum_bool, (quad_der x).deriv, (lin_der x).deriv,
    abs_of_pos (by norm_num : (0:ℝ) < 1/1250),
    abs_of_nonneg (by linarith [hx.2] : (0:ℝ) ≤ 1 - x/250),
    ← mul_div_assoc, mul_one, ← mul_div_assoc, mul_one]
  exact add_le_add (div_le_div_of_nonneg_right lin_high (quad_reg.maps true hx').1)
    (div_le_div_of_nonneg_right (quad_high hx') (quad_reg.maps false hx').1)


end IntervalPressure
end

open IntervalPressure

theorem OMA.solution : type_of% @OMA.S_mo_76890.main := by
  constructor
  · intro A _ _ g hg
    exact ⟨fun _ ht => pressure_limit hg ht, pressure_cont hg,
      fun thin _ _ ha hab hl hu => certify hg (shrink_of_thin hg thin) ha hab hl hu⟩
  · exact ⟨quad_reg, demo_disjoint, by norm_num [demo], by rw [(quad_der 0).deriv]; norm_num,
      demo_lower, demo_upper,
      certify quad_reg demo_shrink (by norm_num) (by norm_num) demo_lower demo_upper⟩
