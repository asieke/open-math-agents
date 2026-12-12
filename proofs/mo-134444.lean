import OMAStatements.S_mo_134444

/-!
# Sharp continuous Lᵖ inclusions in wavelet coordinates

Source: https://mathoverflow.net/questions/134444
Credit: @asieke. The wavelet convention follows H. Triebel, Theory of
Function Spaces III, Theorem 1.64. See the statement for the conventions
on scale normalization, the low pass channel, and ordinary partial sums.

The two obstructions are quite different. To test necessity in the
direction out of V, put finite stacks on unit cubes escaping to infinity.
Their Lᵖ square function can be made as small as desired on each cube
while their target norms grow. In the reverse direction, use just one
nested chain with coefficients 1/(1+εj). At the critical smoothness the
weighted entries grow geometrically, so the q-norm along a branch is
dominated by its last active entry for every positive q. Integrating
their p-th powers exactly cancels the critical scaling.
-/

open Filter Topology Finset
open OMA.S_mo_134444

noncomputable section
namespace WaveEmbedding

variable {d b n r i j k : ℕ} {p q t w z A B C M δ : ℝ} {c : Code} {W : Wave d}

lemma pow_switch (hx : 0 ≤ t) (j : ℕ) (q : ℝ) : (t^j)^q = (t^q)^j := by
  rw [← Real.rpow_natCast_mul hx, mul_comm, Real.rpow_mul_natCast hx]

lemma coord {v : ℕ → ℝ} (hq : 0 ≤ q) (h : Fits q n v M) (hj : j ≤ n) :
    |v j| ≤ M := by
  rcases hq.eq_or_lt with hq|hq
  · exact h.2.1 hq.symm j hj
  apply (Real.rpow_le_rpow_iff (abs_nonneg _) h.1 hq).mp
  exact (single_le_sum (f := fun j => |v j|^q) (fun _ _ => by positivity)
    (mem_range.mpr (Nat.lt_succ_of_le hj))).trans (h.2.2 hq)

lemma raise_q {v : ℕ → ℝ} (h : Fits 2 n v M) (hq : q = 0 ∨ 2 ≤ q) :
    Fits q n v M := by
  refine ⟨h.1, fun _ j hj => coord (by norm_num) h hj, fun hpos => ?_⟩
  have hq' : 0 ≤ q-2 := by rcases hq with hq|hq <;> linarith
  have hm := h.1
  have hex (x : ℝ) (hx : 0 ≤ x) : x^q = x^(2:ℝ) * x^(q-2) := by
    rw [← Real.rpow_add_of_nonneg hx (by norm_num) hq', add_sub_cancel]
  rw [hex M hm]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (h.2.2 (by norm_num)) (by positivity))
  rw [sum_mul]
  refine sum_le_sum fun j hj => ?_
  rw [hex _ (abs_nonneg _)]
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (abs_nonneg _)
    (coord (by norm_num) h (Nat.le_of_lt_succ (mem_range.mp hj))) hq') (by positivity)

lemma geometric_control (hq : 0 ≤ q) (ht : 0 < t) (ht' : t < 1) :
    ∃ K : ℝ, 0 < K ∧ ∀ (n : ℕ) (M : ℝ) (v : ℕ → ℝ),
      0 ≤ M → (∀ j ≤ n, |v j| ≤ t^j * M) → Fits q n v (K*M) := by
  rcases hq.eq_or_lt with hq|hq
  · refine ⟨1,one_pos,fun n M v hm h => ⟨by positivity, fun _ j hj => ?_, fun hp => by linarith⟩⟩
    exact (h j hj).trans (mul_le_mul_of_nonneg_right
      (pow_le_one₀ ht.le ht'.le) hm)
  let C := (1-t^q)⁻¹
  have hc : 0 < C := inv_pos.mpr (sub_pos.mpr (Real.rpow_lt_one ht.le ht' hq))
  have hg : HasSum (fun j : ℕ => (t^q)^j) C :=
    hasSum_geometric_of_lt_one (by positivity) (Real.rpow_lt_one ht.le ht' hq)
  refine ⟨C^q⁻¹, by positivity, fun n M v hm h => ⟨by positivity, fun h0 => by linarith, ?_⟩⟩
  intro _
  rw [Real.mul_rpow (by positivity) hm, Real.rpow_inv_rpow hc.le hq.ne']
  have hsum := hg.summable.sum_le_tsum (range (n+1)) (fun _ _ => by positivity)
  rw [hg.tsum_eq] at hsum
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hsum (by positivity))
  rw [sum_mul]
  refine sum_le_sum fun j hj => ?_
  calc
    _ ≤ (t^j*M)^q := Real.rpow_le_rpow (abs_nonneg _)
      (h j (Nat.le_of_lt_succ (mem_range.mp hj))) hq.le
    _ = _ := by rw [Real.mul_rpow (by positivity) hm, pow_switch ht.le]

lemma transfer (hq : 0 ≤ q) (ht : 0 ≤ t) (hw : 0 < w)
    (hz : 0 < z) (hzw : z < w) (h : TL b p q w c) : TL b p t z c := by
  obtain ⟨C,hC,h⟩ := h
  have hr : 0 < z/w := div_pos hz hw
  obtain ⟨K,hK,hgeo⟩ := geometric_control ht hr ((div_lt_one hw).mpr hzw)
  refine ⟨K^p*C,by positivity,fun n S => ?_⟩
  obtain ⟨M,hm,hs⟩ := h n S
  refine ⟨fun r i => K * M r i, ?_, ?_⟩
  · intro r hr' i hi
    have hf := hm r hr' i hi
    apply hgeo _ _ _ hf.1
    intro j hj
    have he : branch b z c n r i j = (z/w)^j * branch b w c n r i j := by
      rw [branch,branch,div_pow,← mul_assoc,div_mul_cancel₀ _ (pow_ne_zero _ hw.ne')]
    rw [he, abs_mul, abs_of_pos (pow_pos hr j)]
    exact mul_le_mul_of_nonneg_left (coord hq hf hj) (by positivity)
  · rw [mul_assoc]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hs (by positivity))
    rw [mul_sum]
    refine sum_le_sum fun r hr => ?_
    rw [mul_sum]
    exact sum_le_sum fun i hi => (Real.mul_rpow hK.le (hm r hr i (mem_range.mp hi)).1).le

lemma increase (hq : q = 0 ∨ 2 ≤ q) (h : TL b p 2 w c) : TL b p q w c := by
  obtain ⟨C,hC,h⟩ := h
  refine ⟨C,hC,fun n S => ?_⟩
  obtain ⟨M,hm,hs⟩ := h n S
  exact ⟨M,fun r hr i hi => raise_q (hm r hr i hi) hq,hs⟩

lemma cell_bound (hp : 0 < p) (hq : 0 ≤ q) (hw : 0 < w) (h : TL b p q w c) :
    ∃ D : ℝ, 0 < D ∧ ∀ j r i, i < b^j →
      |c j r i| ≤ ((b:ℝ)^p⁻¹/w)^j * D := by
  obtain ⟨C,hC,h⟩ := h
  refine ⟨C^p⁻¹, by positivity, fun j r i hi => ?_⟩
  obtain ⟨M,hm,hs⟩ := h j {r}
  have ha (k : ℕ) (hk : k < b^j) := hm r (mem_singleton_self _) k hk
  have hfit := ha i hi
  have h₁ := coord hq hfit (le_refl j)
  simp only [branch,tsub_self,pow_zero,Nat.div_one,abs_mul,abs_of_pos (pow_pos hw _)] at h₁
  rw [sum_singleton] at hs
  have h₂ : (M r i)^p ≤ C * (b:ℝ)^j :=
    (single_le_sum (f := fun i => M r i ^ p)
      (fun k hk => Real.rpow_nonneg (ha k (mem_range.mp hk)).1 _) (mem_range.mpr hi)).trans hs
  have h₃ := Real.rpow_le_rpow (Real.rpow_nonneg hfit.1 p) h₂ (inv_nonneg.mpr hp.le)
  rw [Real.rpow_rpow_inv hfit.1 hp.ne', Real.mul_rpow hC.le (by positivity),
    pow_switch (by positivity)] at h₃
  rw [div_pow, div_mul_eq_mul_div, le_div_iff₀ (pow_pos hw j), mul_comm |c j r i|, mul_comm _ (C^p⁻¹)]
  exact h₁.trans h₃

lemma supercritical (hd : 0 < d) (hp : 0 < p) (hq : 0 ≤ q)
    (hw : 0 < w) (hs : (↑(2^d : ℕ) : ℝ)^p⁻¹ < w) (h : TL (2^d) p q w c) :
    V W p c := by
  let b : ℕ := 2^d
  have hb : 1 < (b:ℝ) := by exact_mod_cast one_lt_pow₀ (by decide : 1 < (2 : ℕ)) hd.ne'
  have hw' : 1 < w := (Real.one_lt_rpow hb (inv_pos.mpr hp)).trans hs
  refine ⟨transfer hq (by norm_num) hw one_pos hw' h, ?_⟩
  obtain ⟨D,hD,hc⟩ := cell_bound hp hq hw h
  obtain ⟨A,hA,ha⟩ := W.bounded
  let t := (b:ℝ)^p⁻¹/w
  have ht : 0 < t := by unfold t; positivity
  have ht' : t < 1 := (div_lt_one hw).mpr hs
  have hg : Summable (fun j : ℕ => A * (t^j * D)) :=
    ((summable_geometric_of_lt_one ht.le ht').mul_right D).mul_left A
  have hbound (j : ℕ) (x : Space d) : ‖W.level j (c j) x‖ ≤ A * (t^j * D) := by
    rw [Real.norm_eq_abs]
    exact ha j _ _ (by positivity) (hc j) x
  have hcont : Continuous fun x => ∑' j, W.level j (c j) x :=
    continuous_tsum (fun j => (W.level j (c j)).continuous) hg hbound
  refine ⟨⟨_,hcont⟩, fun x => ?_⟩
  exact (Summable.of_norm_bounded hg (fun j => hbound j x)).hasSum.tendsto_sum_nat

def stack (v : ℕ → ℕ → ℝ) : Code := fun j r _ => v r j

lemma stack_lp (hp : 0 < p) (v : ℕ → ℕ → ℝ)
    (hv : ∀ r n : ℕ, Fits 2 n (v r) ((1/2 : ℝ)^r)) :
    TL b p 2 1 (stack v) := by
  let t := (1/2 : ℝ)^p
  have ht : 0 < t := by unfold t; positivity
  have ht' : t < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) hp
  have hg := hasSum_geometric_of_lt_one ht.le ht'
  refine ⟨(1-t)⁻¹,by exact inv_pos.mpr (sub_pos.mpr ht'),fun n S => ?_⟩
  refine ⟨fun r _ => (1/2 : ℝ)^r, ?_, ?_⟩
  · intro r _ i _
    simpa [show branch b 1 (stack v) n r i = v r by funext j; simp [branch,stack]]
      using hv r n
  · have hs := hg.summable.sum_le_tsum S (fun _ _ => by positivity)
    rw [hg.tsum_eq] at hs
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hs (by positivity))
    rw [sum_mul]
    refine sum_le_sum fun r _ => ?_
    rw [sum_const, card_range, nsmul_eq_mul, Nat.cast_pow, pow_switch (by norm_num), mul_comm]

lemma stack_continuous (W : Wave d) (hp : 0 < p) (v : ℕ → ℕ → ℝ)
    (hv : ∀ r n : ℕ, Fits 2 n (v r) ((1/2 : ℝ)^r))
    (hfinite : ∀ r, ∃ m, ∀ j ≥ m, v r j = 0) :
    V W p (stack v) := by
  choose N hN using hfinite
  let g (j : ℕ) := W.level j (stack v j)
  have hloc (x : Space d) : ∃ I : Finset ℕ, ∀ᶠ y in 𝓝 x, ∀ j ∉ I, g j y = 0 := by
    obtain ⟨S,hS⟩ := W.localRoots (‖x‖+1)
    refine ⟨range (S.sup N), ?_⟩
    filter_upwards [continuous_norm.continuousAt.eventually
      (gt_mem_nhds (show ‖x‖ < ‖x‖+1 by linarith))] with y hy
    intro j hj
    apply hS j _ _ y hy.le
    intro r hr i _
    exact hN r j ((le_sup (f := N) hr).trans (Nat.le_of_not_gt (fun h => hj (mem_range.mpr h))))
  have hc : Continuous fun x => ∑' j, g j x := by
    apply continuous_iff_continuousAt.mpr
    intro x
    obtain ⟨I,hI⟩ := hloc x
    have he : Continuous (fun y => ∑ j ∈ I, g j y) :=
      continuous_finsetSum _ (fun j _ => (g j).continuous)
    exact he.continuousAt.congr (hI.mono fun y hy => (tsum_eq_sum hy).symm)
  refine ⟨stack_lp hp v hv, ⟨_,hc⟩, fun x => ?_⟩
  obtain ⟨I,hI⟩ := hloc x
  exact (summable_of_ne_finset_zero hI.self_of_nhds).hasSum.tendsto_sum_nat

lemma stack_bad (hp : 0 < p) (hb : 0 < b) (v : ℕ → ℕ → ℝ)
    (hv : ∀ r : ℕ, ∃ n : ℕ, ∀ M : ℝ,
      Fits q n (fun j => w^j * v r j) M → (r:ℝ) < M) :
    ¬ TL b p q w (stack v) := by
  rintro ⟨C,hC,h⟩
  obtain ⟨r,hr⟩ := exists_nat_gt (C^p⁻¹)
  obtain ⟨n,hn⟩ := hv r
  obtain ⟨M,hm,hs⟩ := h n {r}
  rw [sum_singleton] at hs
  have hlt : (∑ _i ∈ range (b^n), C) < ∑ i ∈ range (b^n), (M r i)^p := by
    apply sum_lt_sum_of_nonempty (nonempty_range_iff.mpr (pow_ne_zero _ hb.ne'))
    intro i hi
    have hi' := hm r (mem_singleton_self _) i (mem_range.mp hi)
    exact (Real.rpow_inv_lt_iff_of_pos hC.le hi'.1 hp).mp (hr.trans (hn _ hi'))
  rw [sum_const, card_range, nsmul_eq_mul, Nat.cast_pow, mul_comm] at hlt
  exact hlt.not_ge hs

def BadRow (q w δ t : ℝ) (v : ℕ → ℝ) : Prop :=
  (∀ n, Fits 2 n v δ) ∧ (∃ m, ∀ j ≥ m, v j = 0) ∧
    ∃ n, ∀ M : ℝ, Fits q n (fun j => w^j * v j) M → t < M

lemma row_lp {I : Finset ℕ} (hδ : 0 < δ) (A : ℝ)
    (h : (I.card : ℝ) * A^2 ≤ δ^2) (n : ℕ) :
    Fits 2 n (fun j => if j ∈ I then A else 0) δ := by
  refine ⟨hδ.le, fun h => by norm_num at h, fun _ => ?_⟩
  simp only [Real.rpow_two, sq_abs, ite_pow, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow]
  rw [← sum_filter]
  have hsub : (range (n+1)).filter (· ∈ I) ⊆ I := fun _ hi => (mem_filter.mp hi).2
  refine (sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => sq_nonneg A)).trans ?_
  rwa [sum_const, nsmul_eq_mul]

lemma row_positive (hδ : 0 < δ) (hq : 0 ≤ q) (hw : 1 < w) (t : ℝ) :
    ∃ v, BadRow q w δ t v := by
  obtain ⟨N,hN⟩ := pow_unbounded_of_one_lt (t/δ) hw
  refine ⟨fun j => if j ∈ ({N} : Finset ℕ) then δ else 0, row_lp hδ _ (by simp), ?_, ?_⟩
  · exact ⟨N+1,fun j hj => if_neg (by simp; omega)⟩
  · refine ⟨N,fun M h => ?_⟩
    have hh := coord hq h (le_refl N)
    simp only [mem_singleton_self, if_true] at hh
    rw [abs_of_pos (mul_pos
      (pow_pos (zero_lt_one.trans hw) _) hδ)] at hh
    exact ((div_lt_iff₀ hδ).mp hN).trans_le hh

lemma many_terms (hδ : 0 < δ) (hq' : q < 2) (t : ℝ) :
    ∃ k : ℕ, 0 < k ∧ t^q < (k:ℝ)^2 * (δ/k)^q := by
  have hlim : Tendsto (fun n : ℕ => (n : ℝ)^(2-q)) atTop atTop :=
    (tendsto_rpow_atTop (sub_pos.mpr hq')).comp tendsto_natCast_atTop_atTop
  obtain ⟨k,hk,hl⟩ := ((eventually_gt_atTop (0 : ℕ)).and
    (hlim.eventually (eventually_gt_atTop (t^q/δ^q)))).exists
  have hk' : 0 < (k : ℝ) := by exact_mod_cast hk
  refine ⟨k,hk,?_⟩
  change t^q/δ^q < (k:ℝ)^(2-q) at hl
  rw [div_lt_iff₀ (Real.rpow_pos_of_pos hδ _), Real.rpow_sub hk', Real.rpow_two] at hl
  rw [Real.div_rpow hδ.le hk'.le, ← mul_div_assoc, ← div_mul_eq_mul_div]
  exact hl

lemma row_fine (hδ : 0 < δ) (hq : 0 < q) (hq' : q < 2) (ht : 0 ≤ t) :
    ∃ v, BadRow q 1 δ t v := by
  obtain ⟨k,hk,hl⟩ := many_terms hδ hq' t
  have hk' : 0 < (k : ℝ) := by exact_mod_cast hk
  refine ⟨fun j => if j ∈ range (k^2) then δ/k else 0, row_lp hδ _ ?_, ?_, ?_⟩
  · rw [card_range, Nat.cast_pow]
    have : (k : ℝ) ≠ 0 := hk'.ne'
    field_simp
    exact le_rfl
  · exact ⟨k^2,fun j hj => if_neg (by simp [hj])⟩
  · refine ⟨k^2,fun M h => ?_⟩
    apply (Real.rpow_lt_rpow_iff ht h.1 hq).mp
    have hu := h.2.2 hq
    rw [sum_range_succ] at hu
    simp only [one_pow,one_mul] at hu
    have hs : (∑ j ∈ range (k^2), |if j ∈ range (k^2) then δ/k else 0|^q) =
        (k:ℝ)^2 * (δ/k)^q := by
      rw [sum_congr rfl (g := fun _ => (δ/(k:ℝ))^q)
        (fun j hj => by rw [if_pos hj, abs_of_pos (div_pos hδ hk')]),
        sum_const, card_range, nsmul_eq_mul, Nat.cast_pow]
    rw [hs] at hu
    exact hl.trans_le ((le_add_of_nonneg_right (by positivity)).trans hu)

lemma no_escape (W : Wave d) (hp : 0 < p)
    (hbad : ∀ r : ℕ, ∃ v, BadRow q w ((1/2 : ℝ)^r) r v) :
    ¬ (∀ c : Code, V W p c → TL (2^d) p q w c) := by
  intro h
  choose v hv using hbad
  have hcont := stack_continuous W hp v (fun r => (hv r).1) (fun r => (hv r).2.1)
  exact stack_bad hp (by positivity) v (fun r => (hv r).2.2) (h _ hcont)

lemma from_continuous (W : Wave d) (hp : 0 < p) (hq : 0 ≤ q) (α : ℝ) :
    (∀ c : Code, V W p c → TL (2^d) p q ((2:ℝ)^α) c) ↔
      α < 0 ∨ α = 0 ∧ (q = 0 ∨ 2 ≤ q) := by
  constructor
  · intro h
    rcases lt_trichotomy α 0 with ha|ha|ha
    · exact Or.inl ha
    · refine Or.inr ⟨ha, ?_⟩
      subst α
      rw [Real.rpow_zero] at h
      by_contra! hn
      exact no_escape W hp (fun _ =>
        row_fine (by positivity) (lt_of_le_of_ne hq hn.1.symm) hn.2 (by positivity)) h
    · have hgt := Real.one_lt_rpow (by norm_num : (1:ℝ) < 2) ha
      exact False.elim (no_escape W hp (fun _ => row_positive (by positivity) hq hgt _) h)
  · intro ha c hc
    rcases ha with ha|⟨rfl,hq'⟩
    · have hlt := Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1:ℝ) < 2) ha
      rw [Real.rpow_zero] at hlt
      exact transfer (by norm_num) hq one_pos (by positivity) hlt hc.1
    · rw [Real.rpow_zero]
      exact increase hq' hc.1

def amp (δ : ℝ) (j : ℕ) := (1 + δ * j)⁻¹

def chain (δ : ℝ) : Code := fun j => spike (amp δ j)

def envelope (B δ : ℝ) (j : ℕ) := B^j * amp δ j

lemma amp_pos (hδ : 0 < δ) (j : ℕ) : 0 < amp δ j := by unfold amp; positivity

lemma envelope_pos (hB : 1 < B) (hδ : 0 < δ) (j : ℕ) : 0 < envelope B δ j :=
  mul_pos (pow_pos (by linarith) _) (amp_pos hδ j)

lemma no_point_limit (W : Wave d) (hδ : 0 < δ) (hd : δ ≤ 1) (p : ℝ) :
    ¬ V W p (chain δ) := by
  rintro ⟨_,f,hf⟩
  have hlim : Tendsto (fun n => ∑ j ∈ range n, W.level j (chain δ j) 0) atTop atTop := by
    refine tendsto_atTop_mono ?_ Real.tendsto_sum_range_one_div_nat_succ_atTop
    intro n
    refine sum_le_sum fun j _ => ?_
    rw [chain, W.atOrigin, amp, one_div]
    exact inv_anti₀ (by positivity) (by nlinarith [(Nat.cast_nonneg (α := ℝ) j)])
  exact not_tendsto_nhds_of_tendsto_atTop hlim _ (hf 0)

lemma summable_amp (hp : 1 < p) (hδ : 0 < δ) (hd : δ ≤ 1) :
    Summable (fun j => (amp δ j)^p) := by
  have hs := (summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_rpow.mpr hp)
  have h : Summable (fun j : ℕ => (δ⁻¹)^p * (1 / ((j:ℝ)+1)^p)) := by
    simpa using hs.mul_left ((δ⁻¹)^p)
  refine Summable.of_nonneg_of_le (fun j => (Real.rpow_nonneg (amp_pos hδ j).le _))
    (fun j => ?_) h
  rw [one_div, ← Real.inv_rpow (by positivity), ← Real.mul_rpow (by positivity) (by positivity),
    ← mul_inv, amp]
  apply Real.rpow_le_rpow (by positivity) _ (by linarith)
  exact inv_anti₀ (by positivity) (by linarith)

lemma ratio (hB : 1 < B) (hδ : 0 < δ) (j : ℕ) :
    envelope B δ j ≤ ((1+δ)/B) * envelope B δ (j+1) := by
  have hb : 0 < B := by linarith
  unfold envelope amp
  rw [pow_succ, Nat.cast_add, Nat.cast_one]
  field_simp
  nlinarith [mul_nonneg (sq_nonneg δ) (Nat.cast_nonneg (α := ℝ) j)]

lemma backwards (hB : 1 < B) (hδ : 0 < δ) (hjk : j ≤ k) :
    envelope B δ j ≤ ((1+δ)/B)^(k-j) * envelope B δ k := by
  have hb : 0 < B := by linarith
  induction k, hjk using Nat.le_induction with
  | base => simp
  | succ k hj ih =>
    refine ih.trans ?_
    rw [Nat.succ_sub hj, pow_succ, mul_assoc]
    exact mul_le_mul_of_nonneg_left (ratio hB hδ k) (by positivity)

def energy (p B δ : ℝ) (I : Finset ℕ) := ∑ j ∈ I, (envelope B δ j)^p

lemma energy_nn (p : ℝ) (hB : 1 < B) (hδ : 0 < δ) (I : Finset ℕ) :
    0 ≤ energy p B δ I :=
  sum_nonneg fun j _ => Real.rpow_nonneg (envelope_pos hB hδ j).le _

lemma peak_control (hp : 0 < p) (hq : 0 ≤ q) (hB : 1 < B) (hδ : 0 < δ)
    (hgap : 1+δ < B) :
    ∃ K : ℝ, 0 < K ∧ ∀ (n : ℕ) (I : Finset ℕ) (v : ℕ → ℝ),
      I.Nonempty → I ⊆ range (n+1) →
      (∀ j ≤ n, |v j| ≤ envelope B δ j) →
      (∀ j ≤ n, j ∉ I → v j = 0) →
      Fits q n v (K * (energy p B δ I)^p⁻¹) := by
  let t := (1+δ)/B
  have hb : 0 < B := by linarith
  have ht : 0 < t := by unfold t; positivity
  obtain ⟨K,hK,h⟩ := geometric_control hq ht ((div_lt_one hb).mpr hgap)
  refine ⟨K,hK,fun n I v hi hsub hv hz => ?_⟩
  let k := I.max' hi
  have hk : k ∈ I := max'_mem _ _
  have hkn : k ≤ n := Nat.le_of_lt_succ (mem_range.mp (hsub hk))
  let M := (energy p B δ I)^p⁻¹
  have hen := energy_nn p hB hδ I
  have hm : 0 ≤ M := Real.rpow_nonneg hen _
  have hkM : envelope B δ k ≤ M := by
    apply (Real.rpow_le_rpow_iff (envelope_pos hB hδ k).le hm hp).mp
    rw [show M^p = energy p B δ I from Real.rpow_inv_rpow hen hp.ne']
    exact single_le_sum (f := fun j => (envelope B δ j)^p)
      (fun j _ => Real.rpow_nonneg (envelope_pos hB hδ j).le p) hk
  have hrev : Fits q k (fun j => v (k-j)) (K*M) := by
    apply h _ _ _ hm
    intro j hj
    have hx := (hv (k-j) (by omega)).trans (backwards hB hδ (Nat.sub_le k j))
    rw [Nat.sub_sub_self hj] at hx
    exact hx.trans (mul_le_mul_of_nonneg_left hkM (by positivity))
  have hzero (j : ℕ) (hj : j ≤ n) (hkj : k < j) : v j = 0 :=
    hz j hj fun hj' => hkj.not_ge (le_max' I _ hj')
  refine ⟨hrev.1,fun hq' j hj => ?_,fun hq' => ?_⟩
  · rcases le_or_gt j k with hle | hgt
    · have h' := hrev.2.1 hq' (k-j) (Nat.sub_le _ _)
      simpa only [Nat.sub_sub_self hle] using h'
    · rw [hzero j hj hgt, abs_zero]
      exact hrev.1
  · have hs := hrev.2.2 hq'
    rw [sum_flip (fun j => |v j|^q)] at hs
    rw [← sum_subset (range_mono (Nat.succ_le_succ hkn)) (f := fun j => |v j|^q) ?_]
    · exact hs
    · intro j hj hj'
      rw [hzero j (Nat.le_of_lt_succ (mem_range.mp hj))
        (by simp only [mem_range] at hj'; omega), abs_zero, Real.zero_rpow hq'.ne']

def active (b n i : ℕ) := (range (n+1)).filter (fun j => i < b^(n-j))

lemma count_leaves (hb : 0 < b) (n j : ℕ) (C : ℝ) :
    (∑ i ∈ range (b^n), if i < b^(n-j) then C else 0) = (b:ℝ)^(n-j)*C := by
  have hs : (range (b^n)).filter (fun i => i < b^(n-j)) = range (b^(n-j)) := by
    ext i
    simp only [mem_filter,mem_range]
    exact and_iff_right_of_imp fun h => h.trans_le (Nat.pow_le_pow_right hb (Nat.sub_le _ _))
  rw [← sum_filter, hs, sum_const, card_range, nsmul_eq_mul, Nat.cast_pow]

lemma energy_sum (hb : 0 < b) (hB : 1 < B) (hBp : B^p = b) (hδ : 0 < δ) (n : ℕ) :
    (∑ i ∈ range (b^n), energy p B δ (active b n i)) =
    (∑ j ∈ range (n+1), (amp δ j)^p) * (b:ℝ)^n := by
  have hb' := zero_lt_one.trans hB
  simp_rw [energy, active, sum_filter]
  rw [sum_comm, sum_mul]
  refine sum_congr rfl fun j hj => ?_
  rw [count_leaves hb, envelope, Real.mul_rpow (by positivity) (amp_pos hδ j).le,
    pow_switch hb'.le,hBp]
  have he : (b:ℝ)^(n-j) * (b:ℝ)^j = (b:ℝ)^n := by
    rw [← pow_add, Nat.sub_add_cancel (Nat.le_of_lt_succ (mem_range.mp hj))]
  rw [← mul_assoc,he,mul_comm]

lemma chain_peak (hw : 0 < w) (hwB : w ≤ B)
    (hδ : 0 < δ) (i n j : ℕ) :
    |branch b w (chain δ) n 0 i j| ≤ envelope B δ j := by
  unfold branch chain spike envelope
  split
  · rw [abs_of_pos (mul_pos (pow_pos hw j) (amp_pos hδ j))]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hw.le hwB j) (amp_pos hδ j).le
  · rw [mul_zero,abs_zero]
    exact mul_nonneg (pow_nonneg (hw.le.trans hwB) j) (amp_pos hδ j).le

lemma chain_supp (hb : 0 < b) (w δ : ℝ) (hj : j ≤ n) (hj' : j ∉ active b n i) :
    branch b w (chain δ) n 0 i j = 0 := by
  have he : ¬ i < b^(n-j) := fun h => hj' (mem_filter.mpr
    ⟨mem_range.mpr (Nat.lt_succ_of_le hj),h⟩)
  have hx : i / b^(n-j) ≠ 0 :=
    (Nat.div_pos (le_of_not_gt he) (pow_pos hb _)).ne'
  simp [branch,chain,spike,hx]

lemma chain_integral (hb : 0 < b) (hp : 1 < p) (hB : 1 < B)
    (hBp : B^p = b) (hδ : 0 < δ) (hd : δ ≤ 1) (hA : 0 < A) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ,
      (∑ i ∈ range (b^n), (A * (energy p B δ (active b n i))^p⁻¹)^p) ≤ C * (b:ℝ)^n := by
  let s := ∑' j, (amp δ j)^p
  have hs : 0 ≤ s := tsum_nonneg fun j => Real.rpow_nonneg (amp_pos hδ j).le _
  refine ⟨A^p*(s+1),by positivity,fun n => ?_⟩
  have he (i : ℕ) : (A * (energy p B δ (active b n i))^p⁻¹)^p =
      A^p * energy p B δ (active b n i) := by
    have hi := energy_nn p hB hδ (active b n i)
    rw [Real.mul_rpow hA.le (by positivity), Real.rpow_inv_rpow hi (by linarith)]
  simp_rw [he]
  rw [← mul_sum, energy_sum hb hB hBp hδ, ← mul_assoc]
  have hsum : (∑ j ∈ range (n+1), (amp δ j)^p) ≤ s :=
    (summable_amp hp hδ hd).sum_le_tsum _ (fun j _ => Real.rpow_nonneg (amp_pos hδ j).le _)
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (hsum.trans (by linarith)) (by positivity)) (by positivity)

lemma critical_member (hb : 0 < b) (hp : 1 < p) (hq : 0 ≤ q)
    (hw : 0 < w) (hB : 1 < B) (hBp : B^p = b) (hwB : w ≤ B)
    (hδ : 0 < δ) (hd : δ ≤ 1) (hgap : 1+δ < B) :
    TL b p q w (chain δ) := by
  have hp' := zero_lt_one.trans hp
  obtain ⟨A,hA,hpk⟩ := peak_control hp' hq hB hδ hgap
  obtain ⟨C,hC,hbd⟩ := chain_integral hb hp hB hBp hδ hd hA
  refine ⟨C,hC,fun n S => ?_⟩
  let m := fun i => A * (energy p B δ (active b n i))^p⁻¹
  refine ⟨fun r i => if r = 0 then m i else 0, ?_, ?_⟩
  · intro r _ i hi
    change Fits _ _ _ (if r = 0 then m i else 0)
    by_cases hr : r = 0
    · subst r
      rw [if_pos rfl]
      have hI : (active b n i).Nonempty := by
        refine ⟨0, mem_filter.mpr ⟨mem_range.mpr (by omega), ?_⟩⟩
        simpa using hi
      exact hpk _ _ _ hI (filter_subset _ _)
        (fun j _ => chain_peak hw hwB hδ i n j) (fun _ hj => chain_supp hb w δ hj)
    · rw [if_neg hr]
      refine ⟨le_rfl,fun _ j _ => ?_,fun hq' => ?_⟩
      · simp [branch,chain,spike,hr]
      · simp [branch,chain,spike,hr,Real.zero_rpow hq'.ne']
  · have hsum (r : ℕ) :
        (∑ i ∈ range (b^n), (if r = 0 then m i else 0)^p) =
          if r = 0 then (∑ i ∈ range (b^n), (m i)^p) else 0 := by
      by_cases hr : r = 0 <;> simp [hr, Real.zero_rpow hp'.ne']
    simp_rw [hsum]
    rw [sum_ite_eq']
    split
    · exact hbd n
    · positivity

lemma into_continuous (hd : 0 < d) (W : Wave d)
    (hp : 1 < p) (hq : 0 ≤ q) (α : ℝ) :
    (∀ c : Code, TL (2^d) p q ((2:ℝ)^α) c → V W p c) ↔ (d:ℝ)/p < α := by
  let b : ℕ := 2^d
  let B := (b:ℝ)^p⁻¹
  have hp' := zero_lt_one.trans hp
  have hb : 1 < (b : ℝ) := by exact_mod_cast one_lt_pow₀ (by decide : 1 < (2:ℕ)) hd.ne'
  have hB : 1 < B := Real.one_lt_rpow hb (inv_pos.mpr hp')
  have hBp : B^p = b := Real.rpow_inv_rpow (by positivity) hp'.ne'
  have he : B = (2:ℝ)^((d:ℝ)/p) := by
    unfold B b
    rw [div_eq_mul_inv, Real.rpow_natCast_mul (by norm_num), Nat.cast_pow, Nat.cast_ofNat]
  constructor
  · intro h
    by_contra! hn
    have hle : (2:ℝ)^α ≤ B := he ▸ Real.rpow_le_rpow_of_exponent_le (by norm_num) hn
    let δ := min 1 ((B-1)/2)
    have hδ : 0 < δ := lt_min one_pos (by linarith)
    have hd' : δ ≤ 1 := min_le_left _ _
    have hgap : 1+δ < B := by linarith [show δ ≤ (B-1)/2 from min_le_right _ _]
    exact no_point_limit W hδ hd' p (h _ (critical_member (by positivity) hp hq
      (by positivity) hB hBp hle hδ hd' hgap))
  · intro ha c hc
    have hlt : B < (2:ℝ)^α := he.trans_lt (Real.rpow_lt_rpow_of_exponent_lt (by norm_num) ha)
    exact supercritical hd hp' hq (by positivity) hlt hc


end WaveEmbedding
end

open WaveEmbedding

theorem OMA.solution : type_of% @OMA.S_mo_134444.main := by
  intro d hd W p q α hp hq
  exact ⟨from_continuous W (zero_lt_one.trans hp) hq α, into_continuous hd W hp hq α⟩
