import OMAStatements.S_mo_164861

open OMA.S_mo_164861

namespace Sol164861

theorem cut_lemma {E : Type*} [AddCommGroup E] [Module ℝ E] {J : Type*} [DecidableEq J]
    (C : Set E) (hC : Convex ℝ C) (v : J → E) (g : J → ℝ)
    (h1 : ∀ j, g j ≤ 0 → v j ∈ C)
    (h2 : ∀ j k, g j < 0 → 0 < g k →
      (g k / (g k - g j)) • v j + (-g j / (g k - g j)) • v k ∈ C) :
    ∀ (n : ℕ) (s : Finset J) (w : J → ℝ), s.card = n → (∀ j ∈ s, 0 < w j) →
      ∑ j ∈ s, w j = 1 → ∑ j ∈ s, w j * g j ≤ 0 → ∑ j ∈ s, w j • v j ∈ C := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro s w hcard hpos hsum hmom
    by_cases hall : ∀ j ∈ s, g j ≤ 0
    · exact hC.sum_mem (fun j hj => (hpos j hj).le) hsum (fun j hj => h1 j (hall j hj))
    · push Not at hall
      obtain ⟨k, hk, hgk⟩ := hall
      have hneg : ∃ j ∈ s, g j < 0 := by
        by_contra hcon
        push Not at hcon
        have : 0 < ∑ j ∈ s, w j * g j :=
          Finset.sum_pos' (fun j hj => mul_nonneg (hpos j hj).le (hcon j hj))
            ⟨k, hk, mul_pos (hpos k hk) hgk⟩
        linarith
      obtain ⟨j, hj, hgj⟩ := hneg
      have hjk : j ≠ k := by
        rintro rfl
        linarith
      have hD : 0 < g k - g j := by linarith
      have hαpos : 0 < g k / (g k - g j) := div_pos hgk hD
      have hβpos : 0 < -g j / (g k - g j) := div_pos (by linarith) hD
      have hαβ : g k / (g k - g j) + -g j / (g k - g j) = 1 := by
        field_simp
        ring
      have hαβg : g k / (g k - g j) * g j + -g j / (g k - g j) * g k = 0 := by
        field_simp
        ring
      have hz := h2 j k hgj hgk
      generalize g k / (g k - g j) = α at hαpos hβpos hαβ hαβg hz
      generalize -g j / (g k - g j) = β at hβpos hαβ hαβg hz
      have htpos : 0 < min (w j / α) (w k / β) :=
        lt_min (div_pos (hpos j hj) hαpos) (div_pos (hpos k hk) hβpos)
      have htα : min (w j / α) (w k / β) * α ≤ w j :=
        (le_div_iff₀ hαpos).1 (min_le_left _ _)
      have htβ : min (w j / α) (w k / β) * β ≤ w k :=
        (le_div_iff₀ hβpos).1 (min_le_right _ _)
      have hchoice : min (w j / α) (w k / β) * α = w j ∨ min (w j / α) (w k / β) * β = w k := by
        rcases min_choice (w j / α) (w k / β) with hm | hm
        · left
          rw [hm]
          field_simp
        · right
          rw [hm]
          field_simp
      generalize min (w j / α) (w k / β) = t at htpos htα htβ hchoice
      set w' : J → ℝ :=
        fun i => w i - (if i = j then t * α else 0) - (if i = k then t * β else 0) with hw'
      have hw'j : w' j = w j - t * α := by
        simp [hw', hjk]
      have hw'k : w' k = w k - t * β := by
        simp [hw', hjk.symm]
      have hw'nn : ∀ i ∈ s, 0 ≤ w' i := by
        intro i hi
        by_cases hij : i = j
        · subst hij
          rw [hw'j]
          linarith
        · by_cases hik : i = k
          · subst hik
            rw [hw'k]
            linarith
          · simp only [hw', hij, hik, if_false, sub_zero]
            exact (hpos i hi).le
      have hsum' : ∑ i ∈ s, w' i = 1 - t := by
        simp only [hw', Finset.sum_sub_distrib, Finset.sum_ite_eq', hj, hk, if_true]
        rw [hsum]
        linear_combination (-t) * hαβ
      have hmom' : ∑ i ∈ s, w' i * g i = ∑ i ∈ s, w i * g i := by
        simp only [hw', sub_mul, ite_mul, zero_mul, Finset.sum_sub_distrib, Finset.sum_ite_eq',
          hj, hk, if_true]
        linear_combination (-t) * hαβg
      have hvec' : ∑ i ∈ s, w' i • v i = ∑ i ∈ s, w i • v i - t • (α • v j + β • v k) := by
        simp only [hw', sub_smul, ite_smul, zero_smul, Finset.sum_sub_distrib, Finset.sum_ite_eq',
          hj, hk, if_true]
        rw [smul_add, smul_smul, smul_smul]
        abel
      have ht1 : t ≤ 1 := by
        have : 0 ≤ ∑ i ∈ s, w' i := Finset.sum_nonneg hw'nn
        linarith
      have hs'lt : (s.filter (fun i => w' i ≠ 0)).card < s.card := by
        apply Finset.card_lt_card
        rw [Finset.filter_ssubset]
        rcases hchoice with hm | hm
        · refine ⟨j, hj, ?_⟩
          rw [not_not, hw'j]
          linarith
        · refine ⟨k, hk, ?_⟩
          rw [not_not, hw'k]
          linarith
      have hfs : ∑ i ∈ s.filter (fun i => w' i ≠ 0), w' i = ∑ i ∈ s, w' i :=
        Finset.sum_filter_ne_zero s
      have hfm : ∑ i ∈ s.filter (fun i => w' i ≠ 0), w' i * g i = ∑ i ∈ s, w' i * g i :=
        Finset.sum_filter_of_ne (fun i _ h => by
          intro h0
          apply h
          rw [h0, zero_mul])
      have hfv : ∑ i ∈ s.filter (fun i => w' i ≠ 0), w' i • v i = ∑ i ∈ s, w' i • v i :=
        Finset.sum_filter_of_ne (fun i _ h => by
          intro h0
          apply h
          rw [h0, zero_smul])
      have hdecomp : ∑ i ∈ s, w i • v i =
          ∑ i ∈ s.filter (fun i => w' i ≠ 0), w' i • v i + t • (α • v j + β • v k) := by
        rw [hfv, hvec']
        abel
      rcases eq_or_lt_of_le ht1 with ht1' | ht1'
      · have hzero : ∀ i ∈ s, w' i = 0 :=
          (Finset.sum_eq_zero_iff_of_nonneg hw'nn).1 (by rw [hsum', ht1']; ring)
        have hempty : s.filter (fun i => w' i ≠ 0) = ∅ := by
          apply Finset.filter_eq_empty_iff.2
          intro i hi
          rw [not_not]
          exact hzero i hi
        rw [hdecomp, hempty, Finset.sum_empty, zero_add, ht1', one_smul]
        exact hz
      · have h1t : 0 < 1 - t := by linarith
        have hp' : ∑ i ∈ s.filter (fun i => w' i ≠ 0), (w' i / (1 - t)) • v i ∈ C := by
          apply ih (s.filter (fun i => w' i ≠ 0)).card (by rw [← hcard]; exact hs'lt)
            (s.filter (fun i => w' i ≠ 0)) (fun i => w' i / (1 - t)) rfl
          · intro i hi
            rw [Finset.mem_filter] at hi
            exact div_pos (lt_of_le_of_ne (hw'nn i hi.1) (Ne.symm hi.2)) h1t
          · rw [← Finset.sum_div, hfs, hsum']
            exact div_self h1t.ne'
          · have : ∑ i ∈ s.filter (fun i => w' i ≠ 0), w' i / (1 - t) * g i =
                (∑ i ∈ s.filter (fun i => w' i ≠ 0), w' i * g i) / (1 - t) := by
              rw [Finset.sum_div]
              apply Finset.sum_congr rfl
              intro i _
              ring
            rw [this, hfm, hmom']
            exact div_nonpos_of_nonpos_of_nonneg hmom h1t.le
        have hcomb := hC hp' hz h1t.le htpos.le (by ring : (1 - t) + t = 1)
        have hsm : (1 - t) • ∑ i ∈ s.filter (fun i => w' i ≠ 0), (w' i / (1 - t)) • v i =
            ∑ i ∈ s.filter (fun i => w' i ≠ 0), w' i • v i := by
          rw [Finset.smul_sum]
          apply Finset.sum_congr rfl
          intro i _
          rw [smul_smul]
          congr 1
          field_simp
        rw [hdecomp, ← hsm]
        exact hcomb

/-- finite unions of convex hulls of finite sets of rational points -/
def RP {ι : Type*} (S : Set (ι → ℝ)) : Prop :=
  ∃ cells : Finset (Finset (ι → ℚ)),
    S = ⋃ s ∈ cells, convexHull ℝ ((fun v : ι → ℚ => fun i => (v i : ℝ)) '' (s : Set (ι → ℚ)))

/-- affine functionals with rational coefficients -/
def IsRA {ι : Type*} [Fintype ι] (f : (ι → ℝ) → ℝ) : Prop :=
  ∃ (a : ι → ℚ) (c : ℚ), ∀ x, f x = ∑ i, (a i : ℝ) * x i + (c : ℝ)

theorem IsRA.coord {ι : Type*} [Fintype ι] [DecidableEq ι] (i : ι) :
    IsRA (fun x : ι → ℝ => x i) := by
  refine ⟨fun j => if j = i then 1 else 0, 0, fun x => ?_⟩
  have : ∀ j, (((if j = i then (1:ℚ) else 0 : ℚ) : ℝ)) * x j = if j = i then x j else 0 := by
    intro j
    split_ifs <;> simp
  simp only [this, Finset.sum_ite_eq', Finset.mem_univ, if_true, Rat.cast_zero, add_zero]

theorem IsRA.const {ι : Type*} [Fintype ι] (q : ℚ) : IsRA (fun _ : ι → ℝ => (q : ℝ)) :=
  ⟨0, q, fun x => by simp⟩

theorem IsRA.zero {ι : Type*} [Fintype ι] : IsRA (fun _ : ι → ℝ => (0 : ℝ)) :=
  ⟨0, 0, fun x => by simp⟩

theorem IsRA.add {ι : Type*} [Fintype ι] {f g : (ι → ℝ) → ℝ} (hf : IsRA f) (hg : IsRA g) :
    IsRA (fun x => f x + g x) := by
  obtain ⟨a, c, h⟩ := hf
  obtain ⟨a', c', h'⟩ := hg
  refine ⟨a + a', c + c', fun x => ?_⟩
  show f x + g x = _
  rw [h x, h' x]
  simp only [Pi.add_apply, Rat.cast_add, add_mul, Finset.sum_add_distrib]
  ring

theorem IsRA.sub {ι : Type*} [Fintype ι] {f g : (ι → ℝ) → ℝ} (hf : IsRA f) (hg : IsRA g) :
    IsRA (fun x => f x - g x) := by
  obtain ⟨a, c, h⟩ := hf
  obtain ⟨a', c', h'⟩ := hg
  refine ⟨a - a', c - c', fun x => ?_⟩
  show f x - g x = _
  rw [h x, h' x]
  simp only [Pi.sub_apply, Rat.cast_sub, sub_mul, Finset.sum_sub_distrib]
  ring

theorem IsRA.smul {ι : Type*} [Fintype ι] {f : (ι → ℝ) → ℝ} (hf : IsRA f) (q : ℚ) :
    IsRA (fun x => (q : ℝ) * f x) := by
  obtain ⟨a, c, h⟩ := hf
  refine ⟨fun i => q * a i, q * c, fun x => ?_⟩
  show (q : ℝ) * f x = ∑ i, ((q * a i : ℚ) : ℝ) * x i + ((q * c : ℚ) : ℝ)
  rw [h x]
  simp only [Rat.cast_mul, mul_add, Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem aff_image_convexHull {ι κ : Type*} [Fintype ι] (a : κ → ι → ℝ) (c : κ → ℝ)
    (S : Set (ι → ℝ)) :
    (fun (x : ι → ℝ) (k : κ) => ∑ i, a k i * x i + c k) '' convexHull ℝ S =
      convexHull ℝ ((fun (x : ι → ℝ) (k : κ) => ∑ i, a k i * x i + c k) '' S) := by
  let L : (ι → ℝ) →ₗ[ℝ] (κ → ℝ) :=
    { toFun := fun x k => ∑ i, a k i * x i
      map_add' := by
        intro x y
        funext k
        simp [mul_add, Finset.sum_add_distrib]
      map_smul' := by
        intro r x
        funext k
        simp [Finset.mul_sum, mul_left_comm] }
  let T : (ι → ℝ) →ᵃ[ℝ] (κ → ℝ) := L.toAffineMap + AffineMap.const ℝ _ c
  have hT : (T : (ι → ℝ) → (κ → ℝ)) = fun x k => ∑ i, a k i * x i + c k := by
    funext x k
    simp [T, L]
  rw [← hT]
  exact T.image_convexHull S

theorem RP.iUnion {ι : Type*} {T : Type*} [Finite T] (S : T → Set (ι → ℝ))
    (h : ∀ t, RP (S t)) : RP (⋃ t, S t) := by
  classical
  cases nonempty_fintype T
  choose cells hcells using h
  refine ⟨Finset.univ.biUnion cells, ?_⟩
  rw [Finset.set_biUnion_biUnion]
  simp only [Finset.mem_univ, Set.iUnion_true]
  exact Set.iUnion_congr hcells

theorem RP.image {ι κ : Type*} [Fintype ι] {S : Set (ι → ℝ)} (hS : RP S)
    (T : (ι → ℝ) → (κ → ℝ)) (hT : ∀ k, IsRA (fun x => T x k)) : RP (T '' S) := by
  classical
  obtain ⟨cells, rfl⟩ := hS
  choose a c hac using hT
  have hTeq : T = fun x k => ∑ i, (a k i : ℝ) * x i + (c k : ℝ) := by
    funext x k
    exact hac k x
  subst hTeq
  refine ⟨cells.image (fun s => s.image (fun (v : ι → ℚ) (k : κ) => ∑ i, a k i * v i + c k)), ?_⟩
  rw [Finset.set_biUnion_finset_image, Set.image_iUnion₂]
  apply Set.iUnion₂_congr
  intro s _
  refine (aff_image_convexHull (fun k i => (a k i : ℝ)) (fun k => (c k : ℝ)) _).trans ?_
  congr 1
  rw [Finset.coe_image, Set.image_image, Set.image_image]
  apply Set.image_congr
  intro v _
  funext k
  push_cast
  rfl

theorem cut_cell {ι : Type*} [Fintype ι] (s : Finset (ι → ℚ)) (a : ι → ℚ) (c : ℚ) :
    ∃ s' : Finset (ι → ℚ),
      convexHull ℝ ((fun v : ι → ℚ => fun i => (v i : ℝ)) '' (s : Set (ι → ℚ))) ∩
        {x | ∑ i, (a i : ℝ) * x i + (c : ℝ) ≤ 0} =
      convexHull ℝ ((fun v : ι → ℚ => fun i => (v i : ℝ)) '' (s' : Set (ι → ℚ))) := by
  classical
  set cast : (ι → ℚ) → (ι → ℝ) := fun v i => (v i : ℝ) with hcast
  set f : (ι → ℝ) → ℝ := fun x => ∑ i, (a i : ℝ) * x i + (c : ℝ) with hf
  set fq : (ι → ℚ) → ℚ := fun v => ∑ i, a i * v i + c with hfq
  have hf_cast : ∀ v, f (cast v) = (fq v : ℝ) := by
    intro v
    simp only [hf, hfq, hcast]
    push_cast
    rfl
  have hf_comb : ∀ (x y : ι → ℝ) (α β : ℝ), α + β = 1 →
      f (α • x + β • y) = α * f x + β * f y := by
    intro x y α β hαβ
    simp only [hf, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have : ∑ i, (a i : ℝ) * (α * x i + β * y i) =
        α * ∑ i, (a i : ℝ) * x i + β * ∑ i, (a i : ℝ) * y i := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      ring
    linear_combination this - (c : ℝ) * hαβ
  have hcast_comb : ∀ (u w : ι → ℚ) (q1 q2 : ℚ),
      cast (q1 • u + q2 • w) = (q1 : ℝ) • cast u + (q2 : ℝ) • cast w := by
    intro u w q1 q2
    funext i
    simp only [hcast, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    push_cast
    rfl
  have hconvH : Convex ℝ {x | f x ≤ 0} := by
    intro x hx y hy α β hα hβ hαβ
    show f (α • x + β • y) ≤ 0
    rw [hf_comb _ _ _ _ hαβ]
    have h1 : α * f x ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hα hx
    have h2 : β * f y ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hβ hy
    linarith
  refine ⟨s.filter (fun v => fq v ≤ 0) ∪
    ((s ×ˢ s).filter (fun uv => fq uv.1 < 0 ∧ 0 < fq uv.2)).image
      (fun uv => (fq uv.2 / (fq uv.2 - fq uv.1)) • uv.1 + (-fq uv.1 / (fq uv.2 - fq uv.1)) • uv.2),
    ?_⟩
  apply Set.Subset.antisymm
  · rintro x ⟨hx, hfx⟩
    rw [mem_convexHull_iff_exists_fintype] at hx
    obtain ⟨J, _, w, z, hw0, hw1, hz, rfl⟩ := hx
    choose u hu using hz
    have hfsum : f (∑ j, w j • z j) = ∑ j, w j * f (z j) := by
      simp only [hf, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_add,
        Finset.sum_add_distrib]
      rw [Finset.sum_comm, ← Finset.sum_mul, hw1, one_mul]
      congr 1
      apply Finset.sum_congr rfl
      intro j _
      apply Finset.sum_congr rfl
      intro i _
      ring
    have key := cut_lemma (convexHull ℝ (cast '' ((s.filter (fun v => fq v ≤ 0) ∪
      ((s ×ˢ s).filter (fun uv => fq uv.1 < 0 ∧ 0 < fq uv.2)).image
        (fun uv => (fq uv.2 / (fq uv.2 - fq uv.1)) • uv.1 +
          (-fq uv.1 / (fq uv.2 - fq uv.1)) • uv.2) : Finset (ι → ℚ)) : Set (ι → ℚ))))
      (convex_convexHull ℝ _) z (fun j => f (z j)) ?_ ?_
      (Finset.univ.filter (fun j => w j ≠ 0)).card (Finset.univ.filter (fun j => w j ≠ 0)) w rfl
      ?_ ?_ ?_
    · have hsm : ∑ j ∈ Finset.univ.filter (fun j => w j ≠ 0), w j • z j = ∑ j, w j • z j :=
        Finset.sum_filter_of_ne (fun j _ h => by
          intro h0
          apply h
          rw [h0, zero_smul])
      rw [← hsm]
      exact key
    · intro j hj
      apply subset_convexHull
      refine ⟨u j, ?_, (hu j).2⟩
      rw [Finset.mem_coe, Finset.mem_union]
      left
      rw [Finset.mem_filter]
      refine ⟨(hu j).1, ?_⟩
      have : f (cast (u j)) ≤ 0 := by rw [(hu j).2]; exact hj
      rw [hf_cast] at this
      exact_mod_cast this
    · intro j k hj hk
      apply subset_convexHull
      have hj' : fq (u j) < 0 := by
        have : f (cast (u j)) < 0 := by rw [(hu j).2]; exact hj
        rw [hf_cast] at this
        exact_mod_cast this
      have hk' : 0 < fq (u k) := by
        have : 0 < f (cast (u k)) := by rw [(hu k).2]; exact hk
        rw [hf_cast] at this
        exact_mod_cast this
      refine ⟨(fq (u k) / (fq (u k) - fq (u j))) • u j +
        (-fq (u j) / (fq (u k) - fq (u j))) • u k, ?_, ?_⟩
      · rw [Finset.mem_coe, Finset.mem_union]
        right
        rw [Finset.mem_image]
        refine ⟨(u j, u k), ?_, rfl⟩
        rw [Finset.mem_filter, Finset.mem_product]
        exact ⟨⟨(hu j).1, (hu k).1⟩, hj', hk'⟩
      · rw [hcast_comb, (hu j).2, (hu k).2]
        have e1 : f (z j) = (fq (u j) : ℝ) := by rw [← (hu j).2, hf_cast]
        have e2 : f (z k) = (fq (u k) : ℝ) := by rw [← (hu k).2, hf_cast]
        rw [e1, e2]
        push_cast
        rfl
    · intro j hj
      rw [Finset.mem_filter] at hj
      exact lt_of_le_of_ne (hw0 j) (Ne.symm hj.2)
    · rw [Finset.sum_filter_ne_zero]
      exact hw1
    · have hsm : ∑ j ∈ Finset.univ.filter (fun j => w j ≠ 0), w j * f (z j) =
          ∑ j, w j * f (z j) :=
        Finset.sum_filter_of_ne (fun j _ h => by
          intro h0
          apply h
          rw [h0, zero_mul])
      rw [hsm, ← hfsum]
      exact hfx
  · apply convexHull_min
    · rintro _ ⟨v, hv, rfl⟩
      rw [Finset.mem_coe, Finset.mem_union] at hv
      rcases hv with hv | hv
      · rw [Finset.mem_filter] at hv
        refine ⟨subset_convexHull ℝ _ ⟨v, hv.1, rfl⟩, ?_⟩
        show f (cast v) ≤ 0
        rw [hf_cast]
        exact_mod_cast hv.2
      · rw [Finset.mem_image] at hv
        obtain ⟨⟨u, w⟩, huw, rfl⟩ := hv
        rw [Finset.mem_filter, Finset.mem_product] at huw
        obtain ⟨⟨hu, hw⟩, hfu, hfw⟩ := huw
        simp only at hu hw hfu hfw
        have hD : 0 < fq w - fq u := by linarith
        have hq1 : 0 ≤ fq w / (fq w - fq u) := (div_pos hfw hD).le
        have hq2 : 0 ≤ -fq u / (fq w - fq u) := (div_pos (by linarith) hD).le
        have hq12 : fq w / (fq w - fq u) + -fq u / (fq w - fq u) = 1 := by
          field_simp
          ring
        have hq0 : fq w / (fq w - fq u) * fq u + -fq u / (fq w - fq u) * fq w = 0 := by
          field_simp
          ring
        show cast ((fq w / (fq w - fq u)) • u + (-fq u / (fq w - fq u)) • w) ∈ _
        rw [hcast_comb]
        have hq12' : ((fq w / (fq w - fq u) : ℚ) : ℝ) + ((-fq u / (fq w - fq u) : ℚ) : ℝ) = 1 := by
          exact_mod_cast hq12
        have hmu : cast u ∈ convexHull ℝ (cast '' (s : Set (ι → ℚ))) :=
          subset_convexHull ℝ _ ⟨u, hu, rfl⟩
        have hmw : cast w ∈ convexHull ℝ (cast '' (s : Set (ι → ℚ))) :=
          subset_convexHull ℝ _ ⟨w, hw, rfl⟩
        refine ⟨(convex_convexHull ℝ _) hmu hmw (by exact_mod_cast hq1) (by exact_mod_cast hq2)
          hq12', ?_⟩
        show f _ ≤ 0
        rw [hf_comb _ _ _ _ hq12', hf_cast, hf_cast]
        have : ((fq w / (fq w - fq u) : ℚ) : ℝ) * (fq u : ℝ) +
            ((-fq u / (fq w - fq u) : ℚ) : ℝ) * (fq w : ℝ) = 0 := by
          exact_mod_cast hq0
        exact this.le
    · exact (convex_convexHull ℝ _).inter hconvH

theorem RP.inter_le {ι : Type*} [Fintype ι] {S : Set (ι → ℝ)} (hS : RP S)
    (f : (ι → ℝ) → ℝ) (hf : IsRA f) : RP (S ∩ {x | f x ≤ 0}) := by
  classical
  obtain ⟨cells, rfl⟩ := hS
  obtain ⟨a, c, hac⟩ := hf
  have hset : {x | f x ≤ 0} = {x : ι → ℝ | ∑ i, (a i : ℝ) * x i + (c : ℝ) ≤ 0} := by
    ext x
    simp only [Set.mem_ofPred_eq, hac x]
  choose s' hs' using fun s : Finset (ι → ℚ) => cut_cell s a c
  refine ⟨cells.image s', ?_⟩
  rw [Finset.set_biUnion_finset_image, hset, Set.iUnion₂_inter]
  apply Set.iUnion₂_congr
  intro s _
  exact hs' s

theorem RP.inter_forall_le {ι : Type*} [Fintype ι] {T : Type*} [Finite T] {S : Set (ι → ℝ)}
    (hS : RP S) (f : T → (ι → ℝ) → ℝ) (hf : ∀ t, IsRA (f t)) :
    RP (S ∩ {x | ∀ t, f t x ≤ 0}) := by
  classical
  cases nonempty_fintype T
  have key : ∀ s : Finset T, RP (S ∩ {x | ∀ t ∈ s, f t x ≤ 0}) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using hS
    | insert a s _ ih =>
      have : S ∩ {x | ∀ t ∈ insert a s, f t x ≤ 0} =
          (S ∩ {x | ∀ t ∈ s, f t x ≤ 0}) ∩ {x | f a x ≤ 0} := by
        ext x
        simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Finset.forall_mem_insert]
        tauto
      rw [this]
      exact ih.inter_le _ (hf a)
  have := key Finset.univ
  simpa using this

theorem RP_cube {ι : Type*} [Fintype ι] : RP {x : ι → ℝ | ∀ i, x i ∈ Set.Icc (0:ℝ) 1} := by
  classical
  refine ⟨{Finset.univ.image (fun (b : ι → Bool) (i : ι) => if b i then (1:ℚ) else 0)}, ?_⟩
  rw [Finset.set_biUnion_singleton]
  have h1 : ((fun v : ι → ℚ => fun i => (v i : ℝ)) ''
      ((Finset.univ.image (fun (b : ι → Bool) (i : ι) => if b i then (1:ℚ) else 0) :
        Finset (ι → ℚ)) : Set (ι → ℚ))) = Set.pi Set.univ (fun _ : ι => ({0, 1} : Set ℝ)) := by
    ext x
    simp only [Finset.coe_image, Finset.coe_univ, Set.image_univ, Set.mem_image, Set.mem_range,
      Set.mem_pi, Set.mem_univ, forall_true_left, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨_, ⟨b, rfl⟩, rfl⟩ i
      by_cases hb : b i <;> simp [hb]
    · intro h
      refine ⟨_, ⟨fun i => decide (x i = 1), rfl⟩, ?_⟩
      funext i
      rcases h i with h0 | h1
      · simp [h0]
      · simp [h1]
  rw [h1, convexHull_pi]
  have h2 : convexHull ℝ ({0, 1} : Set ℝ) = Set.Icc 0 1 := by
    rw [convexHull_pair, segment_eq_Icc zero_le_one]
  ext x
  simp only [Set.mem_pi, Set.mem_univ, forall_true_left, Set.mem_ofPred_eq, h2]


abbrev Pr (n : ℕ) := {ij : Fin n × Fin n // ij.1 < ij.2}

def fa : Fin 4 → ℚ := ![1, -1, -1, 1]
def fb : Fin 4 → ℚ := ![0, 0, 1, 1]
def c1a : Fin 4 → ℚ := ![-1, 1, -1, 1]
def c1b : Fin 4 → ℚ := ![0, 0, 1/2, 1/2]
def c2a : Fin 4 → ℚ := ![1, -1, 0, 0]
def c2b : Fin 4 → ℚ := ![-1/2, -1/2, 0, 0]

theorem arc_eq1 (xi xj : ℝ) (h0 : 0 ≤ xj - xi) (h : xj - xi ≤ 1/2) : arc xi xj = xj - xi := by
  unfold arc
  rw [abs_of_nonpos (by linarith), min_eq_left (by linarith)]
  ring

theorem arc_eq2 (xi xj : ℝ) (h0 : xj - xi ≤ 0) (h : -(xj - xi) ≤ 1/2) :
    arc xi xj = -(xj - xi) := by
  unfold arc
  rw [abs_of_nonneg (by linarith), min_eq_left (by linarith)]
  ring

theorem arc_eq3 (xi xj : ℝ) (h : 1/2 ≤ xj - xi) : arc xi xj = 1 - (xj - xi) := by
  unfold arc
  rw [abs_of_nonpos (by linarith), min_eq_right (by linarith)]
  ring

theorem arc_eq4 (xi xj : ℝ) (h : xj - xi ≤ -1/2) : arc xi xj = 1 + (xj - xi) := by
  unfold arc
  rw [abs_of_nonneg (by linarith), min_eq_right (by linarith)]
  ring

theorem arc_form (c : Fin 4) (xi xj : ℝ)
    (h1 : (c1a c : ℝ) * (xj - xi) + (c1b c : ℝ) ≤ 0)
    (h2 : (c2a c : ℝ) * (xj - xi) + (c2b c : ℝ) ≤ 0) :
    arc xi xj = (fa c : ℝ) * (xj - xi) + (fb c : ℝ) := by
  fin_cases c
  · have e1 : ((c1a 0 : ℚ) : ℝ) = -1 := by rw [show c1a 0 = -1 from rfl]; norm_num
    have e2 : ((c1b 0 : ℚ) : ℝ) = 0 := by rw [show c1b 0 = 0 from rfl]; norm_num
    have e3 : ((c2a 0 : ℚ) : ℝ) = 1 := by rw [show c2a 0 = 1 from rfl]; norm_num
    have e4 : ((c2b 0 : ℚ) : ℝ) = -1/2 := by rw [show c2b 0 = -1/2 from rfl]; norm_num
    have e5 : ((fa 0 : ℚ) : ℝ) = 1 := by rw [show fa 0 = 1 from rfl]; norm_num
    have e6 : ((fb 0 : ℚ) : ℝ) = 0 := by rw [show fb 0 = 0 from rfl]; norm_num
    change ((c1a 0 : ℚ) : ℝ) * (xj - xi) + ((c1b 0 : ℚ) : ℝ) ≤ 0 at h1
    change ((c2a 0 : ℚ) : ℝ) * (xj - xi) + ((c2b 0 : ℚ) : ℝ) ≤ 0 at h2
    change arc xi xj = ((fa 0 : ℚ) : ℝ) * (xj - xi) + ((fb 0 : ℚ) : ℝ)
    rw [e1, e2] at h1
    rw [e3, e4] at h2
    rw [e5, e6]
    linarith [arc_eq1 xi xj (by linarith) (by linarith)]
  · have e1 : ((c1a 1 : ℚ) : ℝ) = 1 := by rw [show c1a 1 = 1 from rfl]; norm_num
    have e2 : ((c1b 1 : ℚ) : ℝ) = 0 := by rw [show c1b 1 = 0 from rfl]; norm_num
    have e3 : ((c2a 1 : ℚ) : ℝ) = -1 := by rw [show c2a 1 = -1 from rfl]; norm_num
    have e4 : ((c2b 1 : ℚ) : ℝ) = -1/2 := by rw [show c2b 1 = -1/2 from rfl]; norm_num
    have e5 : ((fa 1 : ℚ) : ℝ) = -1 := by rw [show fa 1 = -1 from rfl]; norm_num
    have e6 : ((fb 1 : ℚ) : ℝ) = 0 := by rw [show fb 1 = 0 from rfl]; norm_num
    change ((c1a 1 : ℚ) : ℝ) * (xj - xi) + ((c1b 1 : ℚ) : ℝ) ≤ 0 at h1
    change ((c2a 1 : ℚ) : ℝ) * (xj - xi) + ((c2b 1 : ℚ) : ℝ) ≤ 0 at h2
    change arc xi xj = ((fa 1 : ℚ) : ℝ) * (xj - xi) + ((fb 1 : ℚ) : ℝ)
    rw [e1, e2] at h1
    rw [e3, e4] at h2
    rw [e5, e6]
    linarith [arc_eq2 xi xj (by linarith) (by linarith)]
  · have e1 : ((c1a 2 : ℚ) : ℝ) = -1 := by rw [show c1a 2 = -1 from rfl]; norm_num
    have e2 : ((c1b 2 : ℚ) : ℝ) = 1/2 := by rw [show c1b 2 = 1/2 from rfl]; norm_num
    have e5 : ((fa 2 : ℚ) : ℝ) = -1 := by rw [show fa 2 = -1 from rfl]; norm_num
    have e6 : ((fb 2 : ℚ) : ℝ) = 1 := by rw [show fb 2 = 1 from rfl]; norm_num
    change ((c1a 2 : ℚ) : ℝ) * (xj - xi) + ((c1b 2 : ℚ) : ℝ) ≤ 0 at h1
    change arc xi xj = ((fa 2 : ℚ) : ℝ) * (xj - xi) + ((fb 2 : ℚ) : ℝ)
    rw [e1, e2] at h1
    rw [e5, e6]
    linarith [arc_eq3 xi xj (by linarith)]
  · have e1 : ((c1a 3 : ℚ) : ℝ) = 1 := by rw [show c1a 3 = 1 from rfl]; norm_num
    have e2 : ((c1b 3 : ℚ) : ℝ) = 1/2 := by rw [show c1b 3 = 1/2 from rfl]; norm_num
    have e5 : ((fa 3 : ℚ) : ℝ) = 1 := by rw [show fa 3 = 1 from rfl]; norm_num
    have e6 : ((fb 3 : ℚ) : ℝ) = 1 := by rw [show fb 3 = 1 from rfl]; norm_num
    change ((c1a 3 : ℚ) : ℝ) * (xj - xi) + ((c1b 3 : ℚ) : ℝ) ≤ 0 at h1
    change arc xi xj = ((fa 3 : ℚ) : ℝ) * (xj - xi) + ((fb 3 : ℚ) : ℝ)
    rw [e1, e2] at h1
    rw [e5, e6]
    linarith [arc_eq4 xi xj (by linarith)]

theorem exists_cond (xi xj : ℝ) :
    ∃ c : Fin 4, (c1a c : ℝ) * (xj - xi) + (c1b c : ℝ) ≤ 0 ∧
      (c2a c : ℝ) * (xj - xi) + (c2b c : ℝ) ≤ 0 := by
  rcases le_total 0 (xj - xi) with h | h
  · rcases le_total (xj - xi) (1/2) with h' | h'
    · refine ⟨0, ?_, ?_⟩
      · have e1 : ((c1a 0 : ℚ) : ℝ) = -1 := by rw [show c1a 0 = -1 from rfl]; norm_num
        have e2 : ((c1b 0 : ℚ) : ℝ) = 0 := by rw [show c1b 0 = 0 from rfl]; norm_num
        rw [e1, e2]
        linarith
      · have e3 : ((c2a 0 : ℚ) : ℝ) = 1 := by rw [show c2a 0 = 1 from rfl]; norm_num
        have e4 : ((c2b 0 : ℚ) : ℝ) = -1/2 := by rw [show c2b 0 = -1/2 from rfl]; norm_num
        rw [e3, e4]
        linarith
    · refine ⟨2, ?_, ?_⟩
      · have e1 : ((c1a 2 : ℚ) : ℝ) = -1 := by rw [show c1a 2 = -1 from rfl]; norm_num
        have e2 : ((c1b 2 : ℚ) : ℝ) = 1/2 := by rw [show c1b 2 = 1/2 from rfl]; norm_num
        rw [e1, e2]
        linarith
      · have e3 : ((c2a 2 : ℚ) : ℝ) = 0 := by rw [show c2a 2 = 0 from rfl]; norm_num
        have e4 : ((c2b 2 : ℚ) : ℝ) = 0 := by rw [show c2b 2 = 0 from rfl]; norm_num
        rw [e3, e4]
        linarith
  · rcases le_total (-(1/2)) (xj - xi) with h' | h'
    · refine ⟨1, ?_, ?_⟩
      · have e1 : ((c1a 1 : ℚ) : ℝ) = 1 := by rw [show c1a 1 = 1 from rfl]; norm_num
        have e2 : ((c1b 1 : ℚ) : ℝ) = 0 := by rw [show c1b 1 = 0 from rfl]; norm_num
        rw [e1, e2]
        linarith
      · have e3 : ((c2a 1 : ℚ) : ℝ) = -1 := by rw [show c2a 1 = -1 from rfl]; norm_num
        have e4 : ((c2b 1 : ℚ) : ℝ) = -1/2 := by rw [show c2b 1 = -1/2 from rfl]; norm_num
        rw [e3, e4]
        linarith
    · refine ⟨3, ?_, ?_⟩
      · have e1 : ((c1a 3 : ℚ) : ℝ) = 1 := by rw [show c1a 3 = 1 from rfl]; norm_num
        have e2 : ((c1b 3 : ℚ) : ℝ) = 1/2 := by rw [show c1b 3 = 1/2 from rfl]; norm_num
        rw [e1, e2]
        linarith
      · have e3 : ((c2a 3 : ℚ) : ℝ) = 0 := by rw [show c2a 3 = 0 from rfl]; norm_num
        have e4 : ((c2b 3 : ℚ) : ℝ) = 0 := by rw [show c2b 3 = 0 from rfl]; norm_num
        rw [e3, e4]
        linarith

def frm {n : ℕ} (c : Fin 4) (p : Pr n) (x : Fin n → ℝ) : ℝ :=
  (fa c : ℝ) * (x p.1.2 - x p.1.1) + (fb c : ℝ)

def cd1 {n : ℕ} (c : Fin 4) (p : Pr n) (x : Fin n → ℝ) : ℝ :=
  (c1a c : ℝ) * (x p.1.2 - x p.1.1) + (c1b c : ℝ)

def cd2 {n : ℕ} (c : Fin 4) (p : Pr n) (x : Fin n → ℝ) : ℝ :=
  (c2a c : ℝ) * (x p.1.2 - x p.1.1) + (c2b c : ℝ)

theorem frm_RA {n : ℕ} (c : Fin 4) (p : Pr n) : IsRA (frm c p) :=
  (((IsRA.coord p.1.2).sub (IsRA.coord p.1.1)).smul (fa c)).add (IsRA.const (fb c))

theorem cd1_RA {n : ℕ} (c : Fin 4) (p : Pr n) : IsRA (cd1 c p) :=
  (((IsRA.coord p.1.2).sub (IsRA.coord p.1.1)).smul (c1a c)).add (IsRA.const (c1b c))

theorem cd2_RA {n : ℕ} (c : Fin 4) (p : Pr n) : IsRA (cd2 c p) :=
  (((IsRA.coord p.1.2).sub (IsRA.coord p.1.1)).smul (c2a c)).add (IsRA.const (c2b c))

def cellSet {n : ℕ} (σ : Fin (n.choose 2) ≃ Pr n) (c : Pr n → Fin 4) : Set (Fin n → ℝ) :=
  (({x : Fin n → ℝ | ∀ i, x i ∈ Set.Icc (0:ℝ) 1} ∩ {x | ∀ p : Pr n, cd1 (c p) p x ≤ 0}) ∩
    {x | ∀ p : Pr n, cd2 (c p) p x ≤ 0}) ∩
    {x | ∀ kk : Fin (n.choose 2) × Fin (n.choose 2),
      (if kk.1 ≤ kk.2 then frm (c (σ kk.1)) (σ kk.1) x - frm (c (σ kk.2)) (σ kk.2) x else 0) ≤ 0}

def Tmap {n : ℕ} (σ : Fin (n.choose 2) ≃ Pr n) (c : Pr n → Fin 4) (x : Fin n → ℝ) :
    Fin (n.choose 2) → ℝ := fun k => frm (c (σ k)) (σ k) x

theorem RP_cell {n : ℕ} (σ : Fin (n.choose 2) ≃ Pr n) (c : Pr n → Fin 4) :
    RP (cellSet σ c) := by
  unfold cellSet
  refine RP.inter_forall_le (RP.inter_forall_le (RP.inter_forall_le RP_cube
    (fun (p : Pr n) x => cd1 (c p) p x) ?_) (fun (p : Pr n) x => cd2 (c p) p x) ?_)
    (fun (kk : Fin (n.choose 2) × Fin (n.choose 2)) x =>
      (if kk.1 ≤ kk.2 then frm (c (σ kk.1)) (σ kk.1) x - frm (c (σ kk.2)) (σ kk.2) x else 0)) ?_
  · intro p
    exact cd1_RA _ _
  · intro p
    exact cd2_RA _ _
  · intro kk
    by_cases h : kk.1 ≤ kk.2
    · simp only [h, if_true]
      exact (frm_RA _ _).sub (frm_RA _ _)
    · simp only [h, if_false]
      exact IsRA.zero

theorem distances_eq_pairs {n : ℕ} (x : Fin n → ℝ) :
    distances x = (Finset.univ : Finset (Pr n)).val.map (fun p => arc (x p.1.1) (x p.1.2)) := by
  unfold distances
  have h : (Finset.univ.filter (fun ij : Fin n × Fin n => ij.1 < ij.2)) =
      (Finset.univ : Finset (Pr n)).map (Function.Embedding.subtype _) := by
    ext a
    simp
  rw [h, Finset.map_val, Multiset.map_map]
  rfl

theorem exists_equiv_of_map_eq {α ι κ : Type*} [Fintype ι] [Fintype κ] (f : ι → α) (g : κ → α)
    (h : (Finset.univ : Finset ι).val.map f = (Finset.univ : Finset κ).val.map g) :
    ∃ σ : ι ≃ κ, ∀ i, g (σ i) = f i := by
  classical
  have e1 : ∀ a : α, Fintype.card {i // f i = a} =
      Multiset.count a ((Finset.univ : Finset ι).val.map f) := by
    intro a
    rw [Fintype.card_subtype, Multiset.count_map]
    show Multiset.card (Multiset.filter (fun i => f i = a) Finset.univ.val) =
      Multiset.card (Multiset.filter (fun i => a = f i) Finset.univ.val)
    congr 1
    apply Multiset.filter_congr
    intro x _
    exact eq_comm
  have e2 : ∀ a : α, Fintype.card {k // g k = a} =
      Multiset.count a ((Finset.univ : Finset κ).val.map g) := by
    intro a
    rw [Fintype.card_subtype, Multiset.count_map]
    show Multiset.card (Multiset.filter (fun i => g i = a) Finset.univ.val) =
      Multiset.card (Multiset.filter (fun i => a = g i) Finset.univ.val)
    congr 1
    apply Multiset.filter_congr
    intro x _
    exact eq_comm
  have hc : ∀ a : α, Fintype.card {i // f i = a} = Fintype.card {k // g k = a} := by
    intro a
    rw [e1, e2, h]
  exact ⟨Equiv.ofFiberEquiv (fun a => Fintype.equivOfCardEq (hc a)),
    fun i => Equiv.ofFiberEquiv_map _ i⟩

theorem spectra_eq (n : ℕ) :
    spectra n = ⋃ σ : Fin (n.choose 2) ≃ Pr n, ⋃ c : Pr n → Fin 4, Tmap σ c '' cellSet σ c := by
  ext d
  simp only [Set.mem_iUnion, Set.mem_image]
  constructor
  · rintro ⟨hmono, x, hx, hdist⟩
    rw [distances_eq_pairs] at hdist
    obtain ⟨σ', hσ'⟩ := exists_equiv_of_map_eq _ _ hdist
    choose c hc using fun p : Pr n => exists_cond (x p.1.1) (x p.1.2)
    have harc : ∀ p : Pr n, frm (c p) p x = arc (x p.1.1) (x p.1.2) :=
      fun p => (arc_form (c p) _ _ (hc p).1 (hc p).2).symm
    have hd : ∀ k, frm (c (σ'.symm k)) (σ'.symm k) x = d k := by
      intro k
      rw [harc, ← hσ' (σ'.symm k), Equiv.apply_symm_apply]
    refine ⟨σ'.symm, c, x, ⟨⟨⟨hx, fun p => (hc p).1⟩, fun p => (hc p).2⟩, ?_⟩, funext hd⟩
    intro kk
    by_cases h : kk.1 ≤ kk.2
    · rw [if_pos h, hd, hd]
      linarith [hmono h]
    · rw [if_neg h]
  · rintro ⟨σ, c, x, ⟨⟨⟨hx, h1⟩, h2⟩, h3⟩, rfl⟩
    have harc : ∀ p : Pr n, frm (c p) p x = arc (x p.1.1) (x p.1.2) :=
      fun p => (arc_form (c p) _ _ (h1 p) (h2 p)).symm
    refine ⟨?_, x, hx, ?_⟩
    · intro k k' hkk
      have h3' := h3 (k, k')
      simp only [hkk, if_true] at h3'
      show frm (c (σ k)) (σ k) x ≤ frm (c (σ k')) (σ k') x
      linarith
    · rw [distances_eq_pairs]
      have hT : Tmap σ c x = (fun p : Pr n => arc (x p.1.1) (x p.1.2)) ∘ σ := by
        funext k
        exact harc (σ k)
      rw [hT, ← Multiset.map_map, Multiset.map_univ_val_equiv]

theorem part1 (n : ℕ) : RP (spectra n) := by
  rw [spectra_eq]
  apply RP.iUnion
  intro σ
  apply RP.iUnion
  intro c
  exact (RP_cell σ c).image _ (fun k => frm_RA _ _)

theorem arc_bounds (x y : ℝ) (hx : x ∈ Set.Icc (0:ℝ) 1) (hy : y ∈ Set.Icc (0:ℝ) 1) :
    0 ≤ arc x y ∧ arc x y ≤ 1 / 2 := by
  obtain ⟨hx0, hx1⟩ := hx
  obtain ⟨hy0, hy1⟩ := hy
  unfold arc
  have h0 := abs_nonneg (x - y)
  have h1 : |x - y| ≤ 1 := abs_le.2 ⟨by linarith, by linarith⟩
  constructor
  · exact le_min h0 (by linarith)
  · rcases le_total |x - y| (1 / 2) with h | h
    · exact (min_le_left _ _).trans h
    · exact (min_le_right _ _).trans (by linarith)

theorem arc_rel (x y z : ℝ) (hx : x ∈ Set.Icc (0:ℝ) 1) (hy : y ∈ Set.Icc (0:ℝ) 1)
    (hz : z ∈ Set.Icc (0:ℝ) 1) :
    arc x y + arc x z = arc y z ∨ arc x y + arc y z = arc x z ∨ arc x z + arc y z = arc x y ∨
      arc x y + arc x z + arc y z = 1 := by
  obtain ⟨hx0, hx1⟩ := hx
  obtain ⟨hy0, hy1⟩ := hy
  obtain ⟨hz0, hz1⟩ := hz
  unfold arc
  rcases min_cases |x - y| (1 - |x - y|) with ⟨m1, m1'⟩ | ⟨m1, m1'⟩ <;>
  rcases min_cases |x - z| (1 - |x - z|) with ⟨m2, m2'⟩ | ⟨m2, m2'⟩ <;>
  rcases min_cases |y - z| (1 - |y - z|) with ⟨m3, m3'⟩ | ⟨m3, m3'⟩ <;>
  rw [m1, m2, m3] <;>
  rcases abs_cases (x - y) with ⟨h1, h1'⟩ | ⟨h1, h1'⟩ <;>
  rcases abs_cases (x - z) with ⟨h2, h2'⟩ | ⟨h2, h2'⟩ <;>
  rcases abs_cases (y - z) with ⟨h3, h3'⟩ | ⟨h3, h3'⟩ <;>
  first
    | (left; linarith)
    | (right; left; linarith)
    | (right; right; left; linarith)
    | (right; right; right; linarith)

theorem dist3 (x : Fin 3 → ℝ) :
    distances x = {arc (x 0) (x 1), arc (x 0) (x 2), arc (x 1) (x 2)} := by
  unfold distances
  have h : (Finset.univ.filter (fun ij : Fin 3 × Fin 3 => ij.1 < ij.2))
      = {((0 : Fin 3), (1 : Fin 3)), (0, 2), (1, 2)} := by decide
  rw [h]
  rfl

theorem map3 (d : Fin 3 → ℝ) :
    (Finset.univ : Finset (Fin 3)).val.map d = {d 0, d 1, d 2} := by
  rfl

/-- symmetric transfer of the triangle relation along a multiset equality -/
theorem rel_transfer {a b c p q r : ℝ} (h : ({a, b, c} : Multiset ℝ) = {p, q, r})
    (hrel : a + b = c ∨ a + c = b ∨ b + c = a ∨ a + b + c = 1) :
    p + q = r ∨ p + r = q ∨ q + r = p ∨ p + q + r = 1 := by
  have hs : a + b + c = p + q + r := by
    have := congrArg Multiset.sum h
    simp at this
    linarith
  have hp : (a + b + c - 2 * a) * ((a + b + c - 2 * b) * (a + b + c - 2 * c)) =
      (a + b + c - 2 * p) * ((a + b + c - 2 * q) * (a + b + c - 2 * r)) := by
    have := congrArg (fun M : Multiset ℝ => (M.map (fun t => a + b + c - 2 * t)).prod) h
    simpa using this
  have hz : (p + q + r - 2 * p) * ((p + q + r - 2 * q) * (p + q + r - 2 * r)) * (p + q + r - 1)
      = 0 := by
    rw [← hs, ← hp]
    rcases hrel with h1 | h1 | h1 | h1
    · have : a + b + c - 2 * c = 0 := by linarith
      rw [this]; ring
    · have : a + b + c - 2 * b = 0 := by linarith
      rw [this]; ring
    · have : a + b + c - 2 * a = 0 := by linarith
      rw [this]; ring
    · have : a + b + c - 1 = 0 := by linarith
      rw [this]; ring
  rcases mul_eq_zero.1 hz with h1 | h1
  · rcases mul_eq_zero.1 h1 with h2 | h2
    · right; right; left; linarith
    · rcases mul_eq_zero.1 h2 with h3 | h3
      · right; left; linarith
      · left; linarith
  · right; right; right; linarith

theorem multiset_perm3 (a b c : ℝ) : ({a, c, b} : Multiset ℝ) = {a, b, c} := by
  simp only [Multiset.insert_eq_cons, ← Multiset.singleton_add]
  abel

def fwd3 (d : Fin 3 → ℝ) : ℝ × ℝ := (d 0, d 1)

noncomputable def bwd3 (v : ℝ × ℝ) : Fin 3 → ℝ :=
  ![v.1, v.2, min (v.1 + v.2) (1 - v.1 - v.2)]

theorem char3 (d : Fin 3 → ℝ) : d ∈ (spectra 3 : Set (Fin 3 → ℝ)) ↔
    (0 ≤ d 0 ∧ d 0 ≤ d 1 ∧ d 0 + 2 * d 1 ≤ 1 ∧ d 2 = min (d 0 + d 1) (1 - d 0 - d 1)) := by
  constructor
  · rintro ⟨hmono, x, hx, hdist⟩
    have hdist' : ({arc (x 0) (x 1), arc (x 0) (x 2), arc (x 1) (x 2)} : Multiset ℝ)
        = {d 0, d 1, d 2} := by
      rw [← dist3, ← map3]
      exact hdist
    have h01 : d 0 ≤ d 1 := hmono (by decide)
    have h12 : d 1 ≤ d 2 := hmono (by decide)
    have hrel := rel_transfer hdist' (arc_rel _ _ _ (hx 0) (hx 1) (hx 2))
    have hb : ∀ t ∈ ({arc (x 0) (x 1), arc (x 0) (x 2), arc (x 1) (x 2)} : Multiset ℝ),
        0 ≤ t ∧ t ≤ 1 / 2 := by
      intro t ht
      simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at ht
      rcases ht with rfl | rfl | rfl
      · exact arc_bounds _ _ (hx 0) (hx 1)
      · exact arc_bounds _ _ (hx 0) (hx 2)
      · exact arc_bounds _ _ (hx 1) (hx 2)
    have hb0 : 0 ≤ d 0 ∧ d 0 ≤ 1 / 2 := hb _ (by rw [hdist']; simp)
    have hb1 : 0 ≤ d 1 ∧ d 1 ≤ 1 / 2 := hb _ (by rw [hdist']; simp)
    have hb2 : 0 ≤ d 2 ∧ d 2 ≤ 1 / 2 := hb _ (by rw [hdist']; simp)
    have key : d 0 + d 1 = d 2 ∨ d 0 + d 1 + d 2 = 1 := by
      rcases hrel with h | h | h | h
      · exact Or.inl h
      · left; linarith [hb0.1]
      · left; linarith [hb0.1]
      · exact Or.inr h
    refine ⟨hb0.1, h01, ?_, ?_⟩
    · rcases key with h | h <;> linarith [hb0.1, hb1.2, hb2.2]
    · rcases key with h | h
      · rw [min_eq_left (by linarith [hb2.2])]
        linarith
      · rw [min_eq_right (by linarith [hb2.2])]
        linarith
  · rintro ⟨h0, h01, hsum, h2⟩
    have hd1 : d 1 ≤ 1 / 2 := by linarith
    have h12 : d 1 ≤ d 2 := by
      rw [h2]
      exact le_min (by linarith) (by linarith)
    refine ⟨?_, ![0, d 0, d 0 + d 1], ?_, ?_⟩
    · intro i j hij
      fin_cases i <;> fin_cases j <;>
        first
          | exact le_rfl
          | exact h01
          | exact h12
          | exact h01.trans h12
          | (exfalso; revert hij; decide)
    · intro i
      fin_cases i
      · show (0:ℝ) ≤ 0 ∧ (0:ℝ) ≤ 1
        constructor <;> norm_num
      · show 0 ≤ d 0 ∧ d 0 ≤ 1
        constructor <;> linarith
      · show 0 ≤ d 0 + d 1 ∧ d 0 + d 1 ≤ 1
        constructor <;> linarith
    · show distances (![0, d 0, d 0 + d 1] : Fin 3 → ℝ) = (Finset.univ : Finset (Fin 3)).val.map d
      rw [dist3, map3]
      have x0 : (![0, d 0, d 0 + d 1] : Fin 3 → ℝ) 0 = 0 := rfl
      have x1 : (![0, d 0, d 0 + d 1] : Fin 3 → ℝ) 1 = d 0 := rfl
      have x2 : (![0, d 0, d 0 + d 1] : Fin 3 → ℝ) 2 = d 0 + d 1 := rfl
      rw [x0, x1, x2]
      have e1 : arc 0 (d 0) = d 0 := by
        unfold arc
        rw [zero_sub, abs_neg, abs_of_nonneg h0, min_eq_left (by linarith)]
      have e2 : arc 0 (d 0 + d 1) = d 2 := by
        unfold arc
        rw [zero_sub, abs_neg, abs_of_nonneg (by linarith), h2]
        congr 1
        ring
      have e3 : arc (d 0) (d 0 + d 1) = d 1 := by
        unfold arc
        have : d 0 - (d 0 + d 1) = -d 1 := by ring
        rw [this, abs_neg, abs_of_nonneg (by linarith), min_eq_left (by linarith)]
      rw [e1, e2, e3]
      exact multiset_perm3 _ _ _

theorem continuous_fwd3 : Continuous fwd3 :=
  (continuous_apply 0).prodMk (continuous_apply 1)

theorem continuous_bwd3 : Continuous bwd3 := by
  apply continuous_pi
  intro i
  fin_cases i
  · exact continuous_fst
  · exact continuous_snd
  · show Continuous fun v : ℝ × ℝ => min (v.1 + v.2) (1 - v.1 - v.2)
    exact (continuous_fst.add continuous_snd).min
      ((continuous_const.sub continuous_fst).sub continuous_snd)

theorem part2 : Nonempty (spectra 3 ≃ₜ gapTriangle) := by
  refine ⟨{
    toFun := fun d => ⟨fwd3 d.1, ?_⟩
    invFun := fun v => ⟨bwd3 v.1, ?_⟩
    left_inv := ?_
    right_inv := ?_
    continuous_toFun := ?_
    continuous_invFun := ?_ }⟩
  · have h := (char3 d.1).1 d.2
    exact ⟨h.1, h.2.1, h.2.2.1⟩
  · have hv := v.2
    exact (char3 (bwd3 v.1)).2 ⟨hv.1, hv.2.1, hv.2.2, rfl⟩
  · intro d
    have h := (char3 d.1).1 d.2
    apply Subtype.ext
    funext i
    have key : ∀ j : Fin 3, bwd3 (fwd3 d.1) j = (d.1 : Fin 3 → ℝ) j := by
      intro j
      fin_cases j
      · rfl
      · rfl
      · exact h.2.2.2.symm
    exact key i
  · intro v
    apply Subtype.ext
    rfl
  · exact Continuous.subtype_mk (continuous_fwd3.comp continuous_subtype_val) _
  · exact Continuous.subtype_mk (continuous_bwd3.comp continuous_subtype_val) _

section

open Set Metric

/-- lifting on an open star-convex set -/
theorem lift_star (O : Set (Fin 3 → ℝ)) (hO : IsOpen O) (c : Fin 3 → ℝ) (hc : c ∈ O)
    (hstar : StarConvex ℝ c O)
    (F : (Fin 3 → ℝ) → ℂ) (hF : ContinuousOn F O) (hne : ∀ v ∈ O, F v ≠ 0) :
    ∃ G : (Fin 3 → ℝ) → ℂ, ContinuousOn G O ∧ ∀ v ∈ O, Complex.exp (G v) = F v := by
  classical
  have : ContractibleSpace O := hstar.contractibleSpace ⟨c, hc⟩
  have : LocallyPathConnectedSpace O := hO.locallyPathConnectedSpace
  let f : C(O, ℂ) := ⟨fun v => F v, hF.domRestrict⟩
  have he : Complex.exp (Complex.log (f ⟨c, hc⟩)) = f ⟨c, hc⟩ := Complex.exp_log (hne c hc)
  obtain ⟨G, ⟨-, hG⟩, -⟩ :=
    Complex.isCoveringMapOn_exp.existsUnique_continuousMap_lifts f he (fun a => hne a.1 a.2)
  refine ⟨fun v => if h : v ∈ O then G ⟨v, h⟩ else 0, ?_, ?_⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    have : (O.domRestrict fun v => if h : v ∈ O then G ⟨v, h⟩ else 0) = G := by
      ext ⟨v, hv⟩
      simp [Set.domRestrict, hv]
    rw [this]
    exact G.continuous
  · intro v hv
    simp only [hv, dif_pos]
    exact congrFun hG ⟨v, hv⟩

theorem abs_lt_of (a b r : ℝ) (h1 : a - b < r) (h2 : b - a < r) : |a - b| < r :=
  abs_lt.2 ⟨by linarith, h1⟩

theorem mem_ball_coords (v v₀ : Fin 3 → ℝ) (r : ℝ) (hr : 0 < r)
    (h0 : |v 0 - v₀ 0| < r) (h1 : |v 1 - v₀ 1| < r) (h2 : |v 2 - v₀ 2| < r) : v ∈ ball v₀ r := by
  rw [mem_ball, dist_pi_lt_iff hr]
  intro i
  rw [Real.dist_eq]
  fin_cases i
  · exact h0
  · exact h1
  · exact h2

theorem lift_punctured (v₀ : Fin 3 → ℝ) (r : ℝ) (hr : 0 < r) (F : (Fin 3 → ℝ) → ℂ)
    (hF : ContinuousOn F (ball v₀ r \ {v₀})) (hne : ∀ v ∈ ball v₀ r \ {v₀}, F v ≠ 0) :
    ∃ G : (Fin 3 → ℝ) → ℂ, ContinuousOn G (ball v₀ r \ {v₀}) ∧
      ∀ v ∈ ball v₀ r \ {v₀}, Complex.exp (G v) = F v := by
  classical
  set R1 : Set (Fin 3 → ℝ) := {v | v 0 = v₀ 0 ∧ v 1 = v₀ 1 ∧ v₀ 2 ≤ v 2} with hR1
  set R2 : Set (Fin 3 → ℝ) := {v | v 0 = v₀ 0 ∧ v 1 = v₀ 1 ∧ v 2 ≤ v₀ 2} with hR2
  have hR1c : IsClosed R1 :=
    (isClosed_eq (continuous_apply 0) continuous_const).and
      ((isClosed_eq (continuous_apply 1) continuous_const).and
        (isClosed_le continuous_const (continuous_apply 2)))
  have hR2c : IsClosed R2 :=
    (isClosed_eq (continuous_apply 0) continuous_const).and
      ((isClosed_eq (continuous_apply 1) continuous_const).and
        (isClosed_le (continuous_apply 2) continuous_const))
  have hO1 : IsOpen (ball v₀ r \ R1) := isOpen_ball.sdiff hR1c
  have hO2 : IsOpen (ball v₀ r \ R2) := isOpen_ball.sdiff hR2c
  have hsub1 : ball v₀ r \ R1 ⊆ ball v₀ r \ {v₀} := by
    rintro v ⟨hb, hn⟩
    refine ⟨hb, ?_⟩
    rintro rfl
    exact hn ⟨rfl, rfl, le_rfl⟩
  have hsub2 : ball v₀ r \ R2 ⊆ ball v₀ r \ {v₀} := by
    rintro v ⟨hb, hn⟩
    refine ⟨hb, ?_⟩
    rintro rfl
    exact hn ⟨rfl, rfl, le_rfl⟩
  -- centers
  set c1 : Fin 3 → ℝ := ![v₀ 0, v₀ 1, v₀ 2 - r / 2] with hc1
  set c2 : Fin 3 → ℝ := ![v₀ 0, v₀ 1, v₀ 2 + r / 2] with hc2
  have hc1b : c1 ∈ ball v₀ r := by
    apply mem_ball_coords _ _ _ hr <;> apply abs_lt_of <;> simp [hc1] <;> linarith
  have hc2b : c2 ∈ ball v₀ r := by
    apply mem_ball_coords _ _ _ hr <;> apply abs_lt_of <;> simp [hc2] <;> linarith
  have hc1O : c1 ∈ ball v₀ r \ R1 := by
    refine ⟨hc1b, ?_⟩
    rintro ⟨-, -, h⟩
    simp [hc1] at h
    linarith
  have hc2O : c2 ∈ ball v₀ r \ R2 := by
    refine ⟨hc2b, ?_⟩
    rintro ⟨-, -, h⟩
    simp [hc2] at h
    linarith
  have hstar1 : StarConvex ℝ c1 (ball v₀ r \ R1) := by
    intro y hy a b ha hb hab
    refine ⟨(convex_ball v₀ r) hc1b hy.1 ha hb hab, ?_⟩
    rintro ⟨h0, h1, h2⟩
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h0 h1 h2
    have e0 : c1 0 = v₀ 0 := by simp [hc1]
    have e1 : c1 1 = v₀ 1 := by simp [hc1]
    have e2 : c1 2 = v₀ 2 - r / 2 := by simp [hc1]
    rw [e0] at h0
    rw [e1] at h1
    rw [e2] at h2
    have ha' : a = 1 - b := by linarith
    subst ha'
    rcases eq_or_lt_of_le hb with hb0 | hbpos
    · subst hb0
      linarith
    · have y0 : y 0 = v₀ 0 := by
        have : b * (y 0 - v₀ 0) = 0 := by linarith
        rcases mul_eq_zero.1 this with h | h
        · linarith
        · linarith
      have y1 : y 1 = v₀ 1 := by
        have : b * (y 1 - v₀ 1) = 0 := by linarith
        rcases mul_eq_zero.1 this with h | h
        · linarith
        · linarith
      have y2 : y 2 < v₀ 2 := by
        by_contra hcon
        exact hy.2 ⟨y0, y1, not_lt.1 hcon⟩
      nlinarith [mul_pos hbpos (sub_pos.2 y2), mul_nonneg ha hr.le]
  have hstar2 : StarConvex ℝ c2 (ball v₀ r \ R2) := by
    intro y hy a b ha hb hab
    refine ⟨(convex_ball v₀ r) hc2b hy.1 ha hb hab, ?_⟩
    rintro ⟨h0, h1, h2⟩
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h0 h1 h2
    have e0 : c2 0 = v₀ 0 := by simp [hc2]
    have e1 : c2 1 = v₀ 1 := by simp [hc2]
    have e2 : c2 2 = v₀ 2 + r / 2 := by simp [hc2]
    rw [e0] at h0
    rw [e1] at h1
    rw [e2] at h2
    have ha' : a = 1 - b := by linarith
    subst ha'
    rcases eq_or_lt_of_le hb with hb0 | hbpos
    · subst hb0
      linarith
    · have y0 : y 0 = v₀ 0 := by
        have : b * (y 0 - v₀ 0) = 0 := by linarith
        rcases mul_eq_zero.1 this with h | h
        · linarith
        · linarith
      have y1 : y 1 = v₀ 1 := by
        have : b * (y 1 - v₀ 1) = 0 := by linarith
        rcases mul_eq_zero.1 this with h | h
        · linarith
        · linarith
      have y2 : v₀ 2 < y 2 := by
        by_contra hcon
        exact hy.2 ⟨y0, y1, not_lt.1 hcon⟩
      nlinarith [mul_pos hbpos (sub_pos.2 y2), mul_nonneg ha hr.le]
  obtain ⟨G1, hG1c, hG1⟩ := lift_star _ hO1 c1 hc1O hstar1 F (hF.mono hsub1)
    (fun v hv => hne v (hsub1 hv))
  obtain ⟨G2, hG2c, hG2⟩ := lift_star _ hO2 c2 hc2O hstar2 F (hF.mono hsub2)
    (fun v hv => hne v (hsub2 hv))
  -- the intersection is preconnected
  have hpre : IsPreconnected ((ball v₀ r \ R1) ∩ (ball v₀ r \ R2)) := by
    have hQ1 : Convex ℝ (ball v₀ r ∩ {v : Fin 3 → ℝ | v₀ 0 < v 0}) :=
      (convex_ball v₀ r).inter
        (convex_halfSpace_gt (LinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 0).isLinear _)
    have hQ2 : Convex ℝ (ball v₀ r ∩ {v : Fin 3 → ℝ | v₀ 1 < v 1}) :=
      (convex_ball v₀ r).inter
        (convex_halfSpace_gt (LinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 1).isLinear _)
    have hQ3 : Convex ℝ (ball v₀ r ∩ {v : Fin 3 → ℝ | v 0 < v₀ 0}) :=
      (convex_ball v₀ r).inter
        (convex_halfSpace_lt (LinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 0).isLinear _)
    have hQ4 : Convex ℝ (ball v₀ r ∩ {v : Fin 3 → ℝ | v 1 < v₀ 1}) :=
      (convex_ball v₀ r).inter
        (convex_halfSpace_lt (LinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 1).isLinear _)
    have hEq : (ball v₀ r \ R1) ∩ (ball v₀ r \ R2) =
        (((ball v₀ r ∩ {v : Fin 3 → ℝ | v₀ 0 < v 0}) ∪ (ball v₀ r ∩ {v : Fin 3 → ℝ | v₀ 1 < v 1}))
          ∪ (ball v₀ r ∩ {v : Fin 3 → ℝ | v 0 < v₀ 0})) ∪
            (ball v₀ r ∩ {v : Fin 3 → ℝ | v 1 < v₀ 1}) := by
      ext v
      constructor
      · rintro ⟨⟨hb, h1⟩, ⟨-, h2⟩⟩
        have hor : v 0 ≠ v₀ 0 ∨ v 1 ≠ v₀ 1 := by
          by_contra h
          push Not at h
          rcases le_total (v₀ 2) (v 2) with h3 | h3
          · exact h1 ⟨h.1, h.2, h3⟩
          · exact h2 ⟨h.1, h.2, h3⟩
        rcases hor with h | h
        · rcases lt_or_gt_of_ne h with h' | h'
          · exact Or.inl (Or.inr ⟨hb, h'⟩)
          · exact Or.inl (Or.inl (Or.inl ⟨hb, h'⟩))
        · rcases lt_or_gt_of_ne h with h' | h'
          · exact Or.inr ⟨hb, h'⟩
          · exact Or.inl (Or.inl (Or.inr ⟨hb, h'⟩))
      · rintro (((⟨hb, h⟩ | ⟨hb, h⟩) | ⟨hb, h⟩) | ⟨hb, h⟩)
        · exact ⟨⟨hb, fun hR => absurd hR.1 (ne_of_gt h)⟩, ⟨hb, fun hR => absurd hR.1 (ne_of_gt h)⟩⟩
        · exact ⟨⟨hb, fun hR => absurd hR.2.1 (ne_of_gt h)⟩,
            ⟨hb, fun hR => absurd hR.2.1 (ne_of_gt h)⟩⟩
        · exact ⟨⟨hb, fun hR => absurd hR.1 (ne_of_lt h)⟩, ⟨hb, fun hR => absurd hR.1 (ne_of_lt h)⟩⟩
        · exact ⟨⟨hb, fun hR => absurd hR.2.1 (ne_of_lt h)⟩,
            ⟨hb, fun hR => absurd hR.2.1 (ne_of_lt h)⟩⟩
    rw [hEq]
    have p12 : (![v₀ 0 + r / 2, v₀ 1 + r / 2, v₀ 2] : Fin 3 → ℝ) ∈ ball v₀ r := by
      apply mem_ball_coords _ _ _ hr <;> apply abs_lt_of <;> simp <;> linarith
    have p23 : (![v₀ 0 - r / 2, v₀ 1 + r / 2, v₀ 2] : Fin 3 → ℝ) ∈ ball v₀ r := by
      apply mem_ball_coords _ _ _ hr <;> apply abs_lt_of <;> simp <;> linarith
    have p34 : (![v₀ 0 - r / 2, v₀ 1 - r / 2, v₀ 2] : Fin 3 → ℝ) ∈ ball v₀ r := by
      apply mem_ball_coords _ _ _ hr <;> apply abs_lt_of <;> simp <;> linarith
    refine IsPreconnected.union' ?_ (IsPreconnected.union' ?_ (IsPreconnected.union' ?_
      hQ1.isPreconnected hQ2.isPreconnected) hQ3.isPreconnected) hQ4.isPreconnected
    · refine ⟨_, Or.inr ⟨p34, ?_⟩, ⟨p34, ?_⟩⟩
      · show (![v₀ 0 - r / 2, v₀ 1 - r / 2, v₀ 2] : Fin 3 → ℝ) 0 < v₀ 0
        simp; linarith
      · show (![v₀ 0 - r / 2, v₀ 1 - r / 2, v₀ 2] : Fin 3 → ℝ) 1 < v₀ 1
        simp; linarith
    · refine ⟨_, Or.inr ⟨p23, ?_⟩, ⟨p23, ?_⟩⟩
      · show v₀ 1 < (![v₀ 0 - r / 2, v₀ 1 + r / 2, v₀ 2] : Fin 3 → ℝ) 1
        simp; linarith
      · show (![v₀ 0 - r / 2, v₀ 1 + r / 2, v₀ 2] : Fin 3 → ℝ) 0 < v₀ 0
        simp; linarith
    · refine ⟨_, ⟨p12, ?_⟩, ⟨p12, ?_⟩⟩
      · show v₀ 0 < (![v₀ 0 + r / 2, v₀ 1 + r / 2, v₀ 2] : Fin 3 → ℝ) 0
        simp; linarith
      · show v₀ 1 < (![v₀ 0 + r / 2, v₀ 1 + r / 2, v₀ 2] : Fin 3 → ℝ) 1
        simp; linarith
  -- the difference of the two logs is constant on the intersection
  have hT : IsDiscrete ((AddSubgroup.zmultiples (2 * (Real.pi : ℂ) * Complex.I) : Set ℂ)) :=
    isDiscrete_iff_discreteTopology.mpr
      (inferInstanceAs (DiscreteTopology (AddSubgroup.zmultiples (2 * (Real.pi : ℂ) * Complex.I))))
  have hHc : ContinuousOn (fun v => G1 v - G2 v) ((ball v₀ r \ R1) ∩ (ball v₀ r \ R2)) :=
    (hG1c.mono inter_subset_left).sub (hG2c.mono inter_subset_right)
  have hmaps : MapsTo (fun v => G1 v - G2 v) ((ball v₀ r \ R1) ∩ (ball v₀ r \ R2))
      (AddSubgroup.zmultiples (2 * (Real.pi : ℂ) * Complex.I) : Set ℂ) := by
    rintro v ⟨h1, h2⟩
    have hexp : Complex.exp (G1 v) = Complex.exp (G2 v) := by rw [hG1 v h1, hG2 v h2]
    obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 hexp
    show G1 v - G2 v ∈ AddSubgroup.zmultiples (2 * (Real.pi : ℂ) * Complex.I)
    rw [AddSubgroup.mem_zmultiples_iff]
    refine ⟨n, ?_⟩
    rw [hn, zsmul_eq_mul]
    ring
  obtain ⟨c, hcT, hc⟩ := hpre.eqOn_const_of_mapsTo hT hHc hmaps ⟨0, zero_mem _⟩
  have hexpc : Complex.exp c = 1 := by
    have hcT' : c ∈ AddSubgroup.zmultiples (2 * (Real.pi : ℂ) * Complex.I) := hcT
    rw [AddSubgroup.mem_zmultiples_iff] at hcT'
    obtain ⟨k, hk⟩ := hcT'
    rw [Complex.exp_eq_one_iff]
    exact ⟨k, by rw [← hk, zsmul_eq_mul]⟩
  have hcover : ∀ v ∈ ball v₀ r \ {v₀}, v ∉ ball v₀ r \ R1 → v ∈ ball v₀ r \ R2 := by
    rintro v ⟨hb, hv⟩ hn
    refine ⟨hb, ?_⟩
    rintro ⟨h0, h1, h2⟩
    have hR : v ∈ R1 := by
      by_contra h
      exact hn ⟨hb, h⟩
    obtain ⟨-, -, h2'⟩ := hR
    apply hv
    show v = v₀
    funext i
    fin_cases i
    · exact h0
    · exact h1
    · exact le_antisymm h2 h2'
  refine ⟨fun v => if v ∈ ball v₀ r \ R1 then G1 v else G2 v + c, ?_, ?_⟩
  · intro v hv
    apply ContinuousAt.continuousWithinAt
    by_cases h1 : v ∈ ball v₀ r \ R1
    · have hcont : ContinuousAt G1 v := hG1c.continuousAt (hO1.mem_nhds h1)
      refine hcont.congr ?_
      filter_upwards [hO1.mem_nhds h1] with u hu
      simp [hu]
    · have h2 := hcover v hv h1
      have hcont : ContinuousAt (fun u => G2 u + c) v :=
        (hG2c.continuousAt (hO2.mem_nhds h2)).add continuousAt_const
      refine hcont.congr ?_
      filter_upwards [hO2.mem_nhds h2] with u hu
      by_cases hu1 : u ∈ ball v₀ r \ R1
      · have := hc ⟨hu1, hu⟩
        simp only [Function.const_apply] at this
        simp only [hu1, if_true]
        linear_combination -this
      · simp [hu1]
  · intro v hv
    by_cases h1 : v ∈ ball v₀ r \ R1
    · simp only [h1, if_true]
      exact hG1 v h1
    · have h2 := hcover v hv h1
      simp only [h1, if_false]
      rw [Complex.exp_add, hexpc, mul_one]
      exact hG2 v h2

end

/-! ### Part 3: local structure of `spectra 4` near the exceptional point -/

theorem dist4 (x : Fin 4 → ℝ) :
    distances x = {arc (x 0) (x 1), arc (x 0) (x 2), arc (x 0) (x 3),
      arc (x 1) (x 2), arc (x 1) (x 3), arc (x 2) (x 3)} := by
  unfold distances
  have h : (Finset.univ.filter (fun ij : Fin 4 × Fin 4 => ij.1 < ij.2))
      = {((0 : Fin 4), (1 : Fin 4)), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)} := by decide
  rw [h]
  rfl

theorem map6 (d : Fin 6 → ℝ) :
    (Finset.univ : Finset (Fin 6)).val.map d = {d 0, d 1, d 2, d 3, d 4, d 5} := by
  rfl

abbrev Rel (a b c : ℝ) : Prop := a + b = c ∨ a + c = b ∨ b + c = a ∨ a + b + c = 1

def inT (i j k : Fin 6) : Prop :=
  i.val + j.val + 1 = k.val ∨ i.val + k.val + 1 = j.val ∨ j.val + k.val + 1 = i.val ∨
    i.val + j.val + k.val + 3 = 12

instance (i j k : Fin 6) : Decidable (inT i j k) := by
  unfold inT
  infer_instance

def isP (a b c u v w : Fin 6) : Prop :=
  (a = u ∧ b = v ∧ c = w) ∨ (a = u ∧ b = w ∧ c = v) ∨ (a = v ∧ b = u ∧ c = w) ∨
    (a = v ∧ b = w ∧ c = u) ∨ (a = w ∧ b = u ∧ c = v) ∨ (a = w ∧ b = v ∧ c = u)

instance (a b c u v w : Fin 6) : Decidable (isP a b c u v w) := by
  unfold isP
  infer_instance

def hasTri (k01 k02 k12 k03 k13 k23 u v w : Fin 6) : Prop :=
  isP k01 k02 k12 u v w ∨ isP k01 k03 k13 u v w ∨ isP k02 k03 k23 u v w ∨ isP k12 k13 k23 u v w

instance (k01 k02 k12 k03 k13 k23 u v w : Fin 6) :
    Decidable (hasTri k01 k02 k12 k03 k13 k23 u v w) := by
  unfold hasTri
  infer_instance

def Concl (k01 k02 k12 k03 k13 k23 : Fin 6) : Prop :=
  (hasTri k01 k02 k12 k03 k13 k23 0 2 3 ∧ hasTri k01 k02 k12 k03 k13 k23 1 2 4 ∧
    hasTri k01 k02 k12 k03 k13 k23 0 4 5) ∨
  (hasTri k01 k02 k12 k03 k13 k23 0 1 2 ∧ hasTri k01 k02 k12 k03 k13 k23 2 3 4 ∧
    hasTri k01 k02 k12 k03 k13 k23 1 3 5)

instance (k01 k02 k12 k03 k13 k23 : Fin 6) : Decidable (Concl k01 k02 k12 k03 k13 k23) := by
  unfold Concl
  infer_instance

def Hyp3 (k01 k02 k12 k03 k13 k23 : Fin 6) : Prop :=
  inT k02 k03 k23 ∧ inT k12 k13 k23 ∧ k23 ≠ k01 ∧ k23 ≠ k02 ∧ k23 ≠ k12 ∧ k23 ≠ k03 ∧ k23 ≠ k13

instance (k01 k02 k12 k03 k13 k23 : Fin 6) : Decidable (Hyp3 k01 k02 k12 k03 k13 k23) := by
  unfold Hyp3
  infer_instance

def Step3 (k01 k02 k12 k03 k13 : Fin 6) : Prop :=
  ∀ k23 : Fin 6, Hyp3 k01 k02 k12 k03 k13 k23 → Concl k01 k02 k12 k03 k13 k23

instance (k01 k02 k12 k03 k13 : Fin 6) : Decidable (Step3 k01 k02 k12 k03 k13) := by
  unfold Step3
  infer_instance

def Hyp2 (k01 k02 k12 k03 k13 : Fin 6) : Prop :=
  inT k01 k03 k13 ∧ k03 ≠ k01 ∧ k03 ≠ k02 ∧ k03 ≠ k12 ∧ k13 ≠ k01 ∧ k13 ≠ k02 ∧ k13 ≠ k12 ∧
    k13 ≠ k03

instance (k01 k02 k12 k03 k13 : Fin 6) : Decidable (Hyp2 k01 k02 k12 k03 k13) := by
  unfold Hyp2
  infer_instance

def Step2 (k01 k02 k12 : Fin 6) : Prop :=
  ∀ k03 k13 : Fin 6, Hyp2 k01 k02 k12 k03 k13 → Step3 k01 k02 k12 k03 k13

instance (k01 k02 k12 : Fin 6) : Decidable (Step2 k01 k02 k12) := by
  unfold Step2
  infer_instance

def Hyp1 (k01 k02 k12 : Fin 6) : Prop :=
  inT k01 k02 k12 ∧ k01 ≠ k02 ∧ k01 ≠ k12 ∧ k02 ≠ k12

instance (k01 k02 k12 : Fin 6) : Decidable (Hyp1 k01 k02 k12) := by
  unfold Hyp1
  infer_instance

theorem comb : ∀ k01 k02 k12 : Fin 6, Hyp1 k01 k02 k12 → Step2 k01 k02 k12 := by
  decide +kernel

theorem rel_of_isP (d : Fin 6 → ℝ) (a b c u v w : Fin 6) (h : isP a b c u v w)
    (hr : Rel (d a) (d b) (d c)) : Rel (d u) (d v) (d w) := by
  unfold isP at h
  rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
  rcases hr with h | h | h | h <;>
  first
    | (left; linarith)
    | (right; left; linarith)
    | (right; right; left; linarith)
    | (right; right; right; linarith)

theorem rel_of_hasTri (d : Fin 6 → ℝ) (k01 k02 k12 k03 k13 k23 u v w : Fin 6)
    (h : hasTri k01 k02 k12 k03 k13 k23 u v w)
    (r1 : Rel (d k01) (d k02) (d k12)) (r2 : Rel (d k01) (d k03) (d k13))
    (r3 : Rel (d k02) (d k03) (d k23)) (r4 : Rel (d k12) (d k13) (d k23)) :
    Rel (d u) (d v) (d w) := by
  unfold hasTri at h
  rcases h with h | h | h | h
  · exact rel_of_isP d _ _ _ _ _ _ h r1
  · exact rel_of_isP d _ _ _ _ _ _ h r2
  · exact rel_of_isP d _ _ _ _ _ _ h r3
  · exact rel_of_isP d _ _ _ _ _ _ h r4

theorem tri_inT (d : Fin 6 → ℝ) (hd : ∀ m : Fin 6, |d m - ((m.val : ℝ) + 1) / 12| < 1 / 100)
    (i j k : Fin 6) (h : Rel (d i) (d j) (d k)) : inT i j k := by
  unfold inT
  have hi := abs_lt.1 (hd i)
  have hj := abs_lt.1 (hd j)
  have hk := abs_lt.1 (hd k)
  rcases h with h | h | h | h
  · left
    have h1 : ((i.val + j.val + 1 : ℕ) : ℝ) < ((k.val + 1 : ℕ) : ℝ) := by
      push_cast
      linarith
    have h2 : ((k.val : ℕ) : ℝ) < ((i.val + j.val + 1 + 1 : ℕ) : ℝ) := by
      push_cast
      linarith
    have h1' : i.val + j.val + 1 < k.val + 1 := by exact_mod_cast h1
    have h2' : k.val < i.val + j.val + 1 + 1 := by exact_mod_cast h2
    omega
  · right; left
    have h1 : ((i.val + k.val + 1 : ℕ) : ℝ) < ((j.val + 1 : ℕ) : ℝ) := by
      push_cast
      linarith
    have h2 : ((j.val : ℕ) : ℝ) < ((i.val + k.val + 1 + 1 : ℕ) : ℝ) := by
      push_cast
      linarith
    have h1' : i.val + k.val + 1 < j.val + 1 := by exact_mod_cast h1
    have h2' : j.val < i.val + k.val + 1 + 1 := by exact_mod_cast h2
    omega
  · right; right; left
    have h1 : ((j.val + k.val + 1 : ℕ) : ℝ) < ((i.val + 1 : ℕ) : ℝ) := by
      push_cast
      linarith
    have h2 : ((i.val : ℕ) : ℝ) < ((j.val + k.val + 1 + 1 : ℕ) : ℝ) := by
      push_cast
      linarith
    have h1' : j.val + k.val + 1 < i.val + 1 := by exact_mod_cast h1
    have h2' : i.val < j.val + k.val + 1 + 1 := by exact_mod_cast h2
    omega
  · right; right; right
    have h1 : ((i.val + j.val + k.val + 3 : ℕ) : ℝ) < ((12 + 1 : ℕ) : ℝ) := by
      push_cast
      linarith
    have h2 : ((12 : ℕ) : ℝ) < ((i.val + j.val + k.val + 3 + 1 : ℕ) : ℝ) := by
      push_cast
      linarith
    have h1' : i.val + j.val + k.val + 3 < 12 + 1 := by exact_mod_cast h1
    have h2' : 12 < i.val + j.val + k.val + 3 + 1 := by exact_mod_cast h2
    omega

def AForm (d : Fin 6 → ℝ) : Prop :=
  d 3 = d 0 + d 2 ∧ d 4 = d 1 + d 2 ∧ d 5 = min (d 0 + d 1 + d 2) (1 - (d 0 + d 1 + d 2))

def BForm (d : Fin 6 → ℝ) : Prop :=
  d 2 = d 0 + d 1 ∧ d 4 = 1 - d 0 - d 1 - d 3 ∧ d 5 = min (d 1 + d 3) (1 - (d 1 + d 3))

theorem bounds6 (d : Fin 6 → ℝ) (hd : ∀ m : Fin 6, |d m - ((m.val : ℝ) + 1) / 12| < 1 / 100) :
    (1/12 - 1/100 < d 0 ∧ d 0 < 1/12 + 1/100) ∧ (2/12 - 1/100 < d 1 ∧ d 1 < 2/12 + 1/100) ∧
    (3/12 - 1/100 < d 2 ∧ d 2 < 3/12 + 1/100) ∧ (4/12 - 1/100 < d 3 ∧ d 3 < 4/12 + 1/100) ∧
    (5/12 - 1/100 < d 4 ∧ d 4 < 5/12 + 1/100) ∧ (6/12 - 1/100 < d 5 ∧ d 5 < 6/12 + 1/100) := by
  have h0 : |d 0 - (((0:ℕ) : ℝ) + 1) / 12| < 1 / 100 := hd 0
  have h1 : |d 1 - (((1:ℕ) : ℝ) + 1) / 12| < 1 / 100 := hd 1
  have h2 : |d 2 - (((2:ℕ) : ℝ) + 1) / 12| < 1 / 100 := hd 2
  have h3 : |d 3 - (((3:ℕ) : ℝ) + 1) / 12| < 1 / 100 := hd 3
  have h4 : |d 4 - (((4:ℕ) : ℝ) + 1) / 12| < 1 / 100 := hd 4
  have h5 : |d 5 - (((5:ℕ) : ℝ) + 1) / 12| < 1 / 100 := hd 5
  rw [abs_lt] at h0 h1 h2 h3 h4 h5
  push_cast at h0 h1 h2 h3 h4 h5
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> linarith

theorem classify (d : Fin 6 → ℝ) (hd : ∀ m : Fin 6, |d m - ((m.val : ℝ) + 1) / 12| < 1 / 100)
    (hmem : d ∈ (spectra 4 : Set (Fin 6 → ℝ))) : AForm d ∨ BForm d := by
  obtain ⟨hmono, x, hx, hdist⟩ := hmem
  have hdist' : ({arc (x 0) (x 1), arc (x 0) (x 2), arc (x 0) (x 3), arc (x 1) (x 2),
      arc (x 1) (x 3), arc (x 2) (x 3)} : Multiset ℝ) = {d 0, d 1, d 2, d 3, d 4, d 5} := by
    rw [← dist4, ← map6]
    exact hdist
  obtain ⟨⟨l0, u0⟩, ⟨l1, u1⟩, ⟨l2, u2⟩, ⟨l3, u3⟩, ⟨l4, u4⟩, ⟨l5, u5⟩⟩ := bounds6 d hd
  -- every arc is some `d k`
  have hm : ∀ t ∈ ({arc (x 0) (x 1), arc (x 0) (x 2), arc (x 0) (x 3), arc (x 1) (x 2),
      arc (x 1) (x 3), arc (x 2) (x 3)} : Multiset ℝ), ∃ k : Fin 6, t = d k := by
    intro t ht
    rw [hdist'] at ht
    simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at ht
    rcases ht with h | h | h | h | h | h
    exacts [⟨0, h⟩, ⟨1, h⟩, ⟨2, h⟩, ⟨3, h⟩, ⟨4, h⟩, ⟨5, h⟩]
  obtain ⟨k01, h01⟩ := hm (arc (x 0) (x 1)) (by simp)
  obtain ⟨k02, h02⟩ := hm (arc (x 0) (x 2)) (by simp)
  obtain ⟨k03, h03⟩ := hm (arc (x 0) (x 3)) (by simp)
  obtain ⟨k12, h12⟩ := hm (arc (x 1) (x 2)) (by simp)
  obtain ⟨k13, h13⟩ := hm (arc (x 1) (x 3)) (by simp)
  obtain ⟨k23, h23⟩ := hm (arc (x 2) (x 3)) (by simp)
  -- the arcs are pairwise distinct
  have hnd : ({d 0, d 1, d 2, d 3, d 4, d 5} : Multiset ℝ).Nodup := by
    simp only [Multiset.insert_eq_cons, Multiset.nodup_cons, Multiset.mem_cons,
      Multiset.mem_singleton, Multiset.nodup_singleton, not_or, and_true]
    refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩ <;>
      (intro h; linarith)
  rw [← hdist'] at hnd
  simp only [Multiset.insert_eq_cons, Multiset.nodup_cons, Multiset.mem_cons,
    Multiset.mem_singleton, Multiset.nodup_singleton, not_or, and_true] at hnd
  obtain ⟨⟨n1, n2, n3, n4, n5⟩, ⟨n6, n7, n8, n9⟩, ⟨n10, n11, n12⟩, ⟨n13, n14⟩, n15⟩ := hnd
  -- triangle relations
  have r1 : Rel (d k01) (d k02) (d k12) := by
    rw [← h01, ← h02, ← h12]
    exact arc_rel _ _ _ (hx 0) (hx 1) (hx 2)
  have r2 : Rel (d k01) (d k03) (d k13) := by
    rw [← h01, ← h03, ← h13]
    exact arc_rel _ _ _ (hx 0) (hx 1) (hx 3)
  have r3 : Rel (d k02) (d k03) (d k23) := by
    rw [← h02, ← h03, ← h23]
    exact arc_rel _ _ _ (hx 0) (hx 2) (hx 3)
  have r4 : Rel (d k12) (d k13) (d k23) := by
    rw [← h12, ← h13, ← h23]
    exact arc_rel _ _ _ (hx 1) (hx 2) (hx 3)
  have hy1 : Hyp1 k01 k02 k12 := by
    unfold Hyp1
    exact ⟨tri_inT d hd _ _ _ r1, fun h => n1 (by rw [h01, h02, h]),
      fun h => n3 (by rw [h01, h12, h]), fun h => n7 (by rw [h02, h12, h])⟩
  have hy2 : Hyp2 k01 k02 k12 k03 k13 := by
    unfold Hyp2
    exact ⟨tri_inT d hd _ _ _ r2, fun h => n2 (by rw [h01, h03, h]),
      fun h => n6 (by rw [h02, h03, h]), fun h => n10 (by rw [h03, h12, h]),
      fun h => n4 (by rw [h01, h13, h]), fun h => n8 (by rw [h02, h13, h]),
      fun h => n13 (by rw [h12, h13, h]), fun h => n11 (by rw [h03, h13, h])⟩
  have hy3 : Hyp3 k01 k02 k12 k03 k13 k23 := by
    unfold Hyp3
    exact ⟨tri_inT d hd _ _ _ r3, tri_inT d hd _ _ _ r4, fun h => n5 (by rw [h01, h23, h]),
      fun h => n9 (by rw [h02, h23, h]), fun h => n14 (by rw [h12, h23, h]),
      fun h => n12 (by rw [h03, h23, h]), fun h => n15 (by rw [h13, h23, h])⟩
  have hs2 : Step2 k01 k02 k12 := comb k01 k02 k12 hy1
  unfold Step2 at hs2
  have hs3 : Step3 k01 k02 k12 k03 k13 := hs2 k03 k13 hy2
  unfold Step3 at hs3
  have hcomb : Concl k01 k02 k12 k03 k13 k23 := hs3 k23 hy3
  unfold Concl at hcomb
  -- `d 5` is an arc, hence at most `1/2`
  have hd5 : d 5 ≤ 1 / 2 := by
    have hin : d 5 ∈ ({arc (x 0) (x 1), arc (x 0) (x 2), arc (x 0) (x 3), arc (x 1) (x 2),
        arc (x 1) (x 3), arc (x 2) (x 3)} : Multiset ℝ) := by
      rw [hdist']
      simp
    simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hin
    rcases hin with h | h | h | h | h | h <;> rw [h] <;>
      exact (arc_bounds _ _ (hx _) (hx _)).2
  rcases hcomb with ⟨ta, tb, tc⟩ | ⟨ta, tb, tc⟩
  · left
    have ra := rel_of_hasTri d _ _ _ _ _ _ _ _ _ ta r1 r2 r3 r4
    have rb := rel_of_hasTri d _ _ _ _ _ _ _ _ _ tb r1 r2 r3 r4
    have rc := rel_of_hasTri d _ _ _ _ _ _ _ _ _ tc r1 r2 r3 r4
    have e3 : d 3 = d 0 + d 2 := by
      rcases ra with h | h | h | h <;> linarith
    have e4 : d 4 = d 1 + d 2 := by
      rcases rb with h | h | h | h <;> linarith
    refine ⟨e3, e4, ?_⟩
    rcases rc with h | h | h | h
    · rw [min_eq_left (by linarith)]
      linarith
    · exfalso; linarith
    · exfalso; linarith
    · rw [min_eq_right (by linarith)]
      linarith
  · right
    have ra := rel_of_hasTri d _ _ _ _ _ _ _ _ _ ta r1 r2 r3 r4
    have rb := rel_of_hasTri d _ _ _ _ _ _ _ _ _ tb r1 r2 r3 r4
    have rc := rel_of_hasTri d _ _ _ _ _ _ _ _ _ tc r1 r2 r3 r4
    have e2 : d 2 = d 0 + d 1 := by
      rcases ra with h | h | h | h <;> linarith
    have e4 : d 4 = 1 - d 0 - d 1 - d 3 := by
      rcases rb with h | h | h | h <;> linarith
    refine ⟨e2, e4, ?_⟩
    rcases rc with h | h | h | h
    · rw [min_eq_left (by linarith)]
      linarith
    · exfalso; linarith
    · exfalso; linarith
    · rw [min_eq_right (by linarith)]
      linarith

/-! membership of the two sheets -/

noncomputable def SA (a b c : ℝ) : Fin 6 → ℝ :=
  ![a, c, b, a + b, b + c, min (a + b + c) (1 - (a + b + c))]

noncomputable def SB (a b c : ℝ) : Fin 6 → ℝ :=
  ![a, b, a + b, c, 1 - a - b - c, min (b + c) (1 - (b + c))]

theorem mono6 (d : Fin 6 → ℝ) (h01 : d 0 ≤ d 1) (h12 : d 1 ≤ d 2) (h23 : d 2 ≤ d 3)
    (h34 : d 3 ≤ d 4) (h45 : d 4 ≤ d 5) : Monotone d := by
  apply Fin.monotone_iff_le_succ.2
  intro i
  fin_cases i
  · exact h01
  · exact h12
  · exact h23
  · exact h34
  · exact h45

theorem multiset_perm6A (a b c m : ℝ) :
    ({a, a + b, m, b, b + c, c} : Multiset ℝ) = {a, c, b, a + b, b + c, m} := by
  simp only [Multiset.insert_eq_cons, ← Multiset.singleton_add]
  abel

theorem multiset_perm6B (a b c m n : ℝ) :
    ({a, a + b, n, b, m, c} : Multiset ℝ) = {a, b, a + b, c, n, m} := by
  simp only [Multiset.insert_eq_cons, ← Multiset.singleton_add]
  abel

theorem arc_zero_left (y : ℝ) (hy : 0 ≤ y) : arc 0 y = min y (1 - y) := by
  unfold arc
  rw [zero_sub, abs_neg, abs_of_nonneg hy]

theorem arc_gap (x g : ℝ) (hg : 0 ≤ g) : arc x (x + g) = min g (1 - g) := by
  unfold arc
  have : x - (x + g) = -g := by ring
  rw [this, abs_neg, abs_of_nonneg hg]

theorem mem_SA (a b c : ℝ) (ha : |a - 1/12| < 1/100) (hb : |b - 3/12| < 1/100)
    (hc : |c - 2/12| < 1/100) : SA a b c ∈ (spectra 4 : Set (Fin 6 → ℝ)) := by
  obtain ⟨ha1, ha2⟩ := abs_lt.1 ha
  obtain ⟨hb1, hb2⟩ := abs_lt.1 hb
  obtain ⟨hc1, hc2⟩ := abs_lt.1 hc
  refine ⟨?_, ![0, a, a + b, a + b + c], ?_, ?_⟩
  · exact mono6 (SA a b c) (show a ≤ c by linarith) (show c ≤ b by linarith)
      (show b ≤ a + b by linarith) (show a + b ≤ b + c by linarith)
      (show b + c ≤ min (a + b + c) (1 - (a + b + c)) from le_min (by linarith) (by linarith))
  · intro i
    fin_cases i
    · show (0:ℝ) ≤ 0 ∧ (0:ℝ) ≤ 1
      constructor <;> norm_num
    · show 0 ≤ a ∧ a ≤ 1
      constructor <;> linarith
    · show 0 ≤ a + b ∧ a + b ≤ 1
      constructor <;> linarith
    · show 0 ≤ a + b + c ∧ a + b + c ≤ 1
      constructor <;> linarith
  · show distances (![0, a, a + b, a + b + c] : Fin 4 → ℝ) =
      (Finset.univ : Finset (Fin 6)).val.map (SA a b c)
    rw [dist4, map6]
    have x0 : (![0, a, a + b, a + b + c] : Fin 4 → ℝ) 0 = 0 := rfl
    have x1 : (![0, a, a + b, a + b + c] : Fin 4 → ℝ) 1 = a := rfl
    have x2 : (![0, a, a + b, a + b + c] : Fin 4 → ℝ) 2 = a + b := rfl
    have x3 : (![0, a, a + b, a + b + c] : Fin 4 → ℝ) 3 = a + b + c := rfl
    have s0 : SA a b c 0 = a := rfl
    have s1 : SA a b c 1 = c := rfl
    have s2 : SA a b c 2 = b := rfl
    have s3 : SA a b c 3 = a + b := rfl
    have s4 : SA a b c 4 = b + c := rfl
    have s5 : SA a b c 5 = min (a + b + c) (1 - (a + b + c)) := rfl
    rw [x0, x1, x2, x3, s0, s1, s2, s3, s4, s5]
    have e01 : arc 0 a = a := by
      rw [arc_zero_left a (by linarith), min_eq_left (by linarith)]
    have e02 : arc 0 (a + b) = a + b := by
      rw [arc_zero_left _ (by linarith), min_eq_left (by linarith)]
    have e03 : arc 0 (a + b + c) = min (a + b + c) (1 - (a + b + c)) :=
      arc_zero_left _ (by linarith)
    have e12 : arc a (a + b) = b := by
      rw [arc_gap a b (by linarith), min_eq_left (by linarith)]
    have e13 : arc a (a + b + c) = b + c := by
      have : a + b + c = a + (b + c) := by ring
      rw [this, arc_gap a (b + c) (by linarith), min_eq_left (by linarith)]
    have e23 : arc (a + b) (a + b + c) = c := by
      rw [arc_gap (a + b) c (by linarith), min_eq_left (by linarith)]
    rw [e01, e02, e03, e12, e13, e23]
    exact multiset_perm6A _ _ _ _

theorem mem_SB (a b c : ℝ) (ha : |a - 1/12| < 1/100) (hb : |b - 2/12| < 1/100)
    (hc : |c - 4/12| < 1/100) : SB a b c ∈ (spectra 4 : Set (Fin 6 → ℝ)) := by
  obtain ⟨ha1, ha2⟩ := abs_lt.1 ha
  obtain ⟨hb1, hb2⟩ := abs_lt.1 hb
  obtain ⟨hc1, hc2⟩ := abs_lt.1 hc
  refine ⟨?_, ![0, a, a + b, a + b + c], ?_, ?_⟩
  · exact mono6 (SB a b c) (show a ≤ b by linarith) (show b ≤ a + b by linarith)
      (show a + b ≤ c by linarith) (show c ≤ 1 - a - b - c by linarith)
      (show 1 - a - b - c ≤ min (b + c) (1 - (b + c)) from le_min (by linarith) (by linarith))
  · intro i
    fin_cases i
    · show (0:ℝ) ≤ 0 ∧ (0:ℝ) ≤ 1
      constructor <;> norm_num
    · show 0 ≤ a ∧ a ≤ 1
      constructor <;> linarith
    · show 0 ≤ a + b ∧ a + b ≤ 1
      constructor <;> linarith
    · show 0 ≤ a + b + c ∧ a + b + c ≤ 1
      constructor <;> linarith
  · show distances (![0, a, a + b, a + b + c] : Fin 4 → ℝ) =
      (Finset.univ : Finset (Fin 6)).val.map (SB a b c)
    rw [dist4, map6]
    have x0 : (![0, a, a + b, a + b + c] : Fin 4 → ℝ) 0 = 0 := rfl
    have x1 : (![0, a, a + b, a + b + c] : Fin 4 → ℝ) 1 = a := rfl
    have x2 : (![0, a, a + b, a + b + c] : Fin 4 → ℝ) 2 = a + b := rfl
    have x3 : (![0, a, a + b, a + b + c] : Fin 4 → ℝ) 3 = a + b + c := rfl
    have s0 : SB a b c 0 = a := rfl
    have s1 : SB a b c 1 = b := rfl
    have s2 : SB a b c 2 = a + b := rfl
    have s3 : SB a b c 3 = c := rfl
    have s4 : SB a b c 4 = 1 - a - b - c := rfl
    have s5 : SB a b c 5 = min (b + c) (1 - (b + c)) := rfl
    rw [x0, x1, x2, x3, s0, s1, s2, s3, s4, s5]
    have e01 : arc 0 a = a := by
      rw [arc_zero_left a (by linarith), min_eq_left (by linarith)]
    have e02 : arc 0 (a + b) = a + b := by
      rw [arc_zero_left _ (by linarith), min_eq_left (by linarith)]
    have e03 : arc 0 (a + b + c) = 1 - a - b - c := by
      rw [arc_zero_left _ (by linarith), min_eq_right (by linarith)]
      ring
    have e12 : arc a (a + b) = b := by
      rw [arc_gap a b (by linarith), min_eq_left (by linarith)]
    have e13 : arc a (a + b + c) = min (b + c) (1 - (b + c)) := by
      have : a + b + c = a + (b + c) := by ring
      rw [this, arc_gap a (b + c) (by linarith)]
    have e23 : arc (a + b) (a + b + c) = c := by
      rw [arc_gap (a + b) c (by linarith), min_eq_left (by linarith)]
    rw [e01, e02, e03, e12, e13, e23]
    exact multiset_perm6B _ _ _ _ _

/-- the exceptional point, as a function on `Fin 6` -/
noncomputable def e6 : Fin 6 → ℝ := fun i => ((i.val : ℝ) + 1) / 12

theorem e6_eq : (exceptional : Fin 6 → ℝ) = e6 := rfl

theorem e6_eq_SA : e6 = SA (1/12) (3/12) (2/12) := by
  funext m
  fin_cases m
  · show (((0:ℕ) : ℝ) + 1) / 12 = 1 / 12
    norm_num
  · show (((1:ℕ) : ℝ) + 1) / 12 = 2 / 12
    norm_num
  · show (((2:ℕ) : ℝ) + 1) / 12 = 3 / 12
    norm_num
  · show (((3:ℕ) : ℝ) + 1) / 12 = 1 / 12 + 3 / 12
    norm_num
  · show (((4:ℕ) : ℝ) + 1) / 12 = 3 / 12 + 2 / 12
    norm_num
  · show (((5:ℕ) : ℝ) + 1) / 12 = min (1 / 12 + 3 / 12 + 2 / 12) (1 - (1 / 12 + 3 / 12 + 2 / 12))
    norm_num

theorem exc_mem : exceptional ∈ spectra 4 := by
  show e6 ∈ (spectra 4 : Set (Fin 6 → ℝ))
  rw [e6_eq_SA]
  apply mem_SA <;> norm_num

/-- the test map to the plane -/
noncomputable def Fc (d : Fin 6 → ℝ) : ℂ :=
  ((d 0 - 1/12 : ℝ) : ℂ) + ((|d 2 - d 0 - d 1| + |d 4 - (1 - d 0 - d 1 - d 3)|
    - (|d 3 - d 0 - d 2| + |d 4 - d 1 - d 2|) : ℝ) : ℂ) * Complex.I

theorem Fc_re (d : Fin 6 → ℝ) : (Fc d).re = d 0 - 1/12 := by
  simp [Fc]

theorem Fc_im (d : Fin 6 → ℝ) : (Fc d).im = |d 2 - d 0 - d 1| + |d 4 - (1 - d 0 - d 1 - d 3)|
    - (|d 3 - d 0 - d 2| + |d 4 - d 1 - d 2|) := by
  simp [Fc]

theorem continuous_Fc : Continuous Fc := by
  unfold Fc
  fun_prop

theorem eq_e6_of (d : Fin 6 → ℝ) (v0 : d 0 = 1/12) (v1 : d 1 = 2/12) (v2 : d 2 = 3/12)
    (v3 : d 3 = 4/12) (v4 : d 4 = 5/12) (v5 : d 5 = 6/12) : d = e6 := by
  funext m
  fin_cases m
  · show d 0 = (((0:ℕ) : ℝ) + 1) / 12
    rw [v0]; norm_num
  · show d 1 = (((1:ℕ) : ℝ) + 1) / 12
    rw [v1]; norm_num
  · show d 2 = (((2:ℕ) : ℝ) + 1) / 12
    rw [v2]; norm_num
  · show d 3 = (((3:ℕ) : ℝ) + 1) / 12
    rw [v3]; norm_num
  · show d 4 = (((4:ℕ) : ℝ) + 1) / 12
    rw [v4]; norm_num
  · show d 5 = (((5:ℕ) : ℝ) + 1) / 12
    rw [v5]; norm_num

theorem Fc_ne_zero (d : Fin 6 → ℝ) (hd : ∀ m : Fin 6, |d m - ((m.val : ℝ) + 1) / 12| < 1 / 100)
    (hmem : d ∈ (spectra 4 : Set (Fin 6 → ℝ))) (hne : d ≠ e6) : Fc d ≠ 0 := by
  intro h0
  have hre : d 0 - 1/12 = 0 := by
    rw [← Fc_re, h0]
    rfl
  have him : |d 2 - d 0 - d 1| + |d 4 - (1 - d 0 - d 1 - d 3)|
      - (|d 3 - d 0 - d 2| + |d 4 - d 1 - d 2|) = 0 := by
    rw [← Fc_im, h0]
    rfl
  have n1 := abs_nonneg (d 2 - d 0 - d 1)
  have n2 := abs_nonneg (d 4 - (1 - d 0 - d 1 - d 3))
  have n3 := abs_nonneg (d 3 - d 0 - d 2)
  have n4 := abs_nonneg (d 4 - d 1 - d 2)
  apply hne
  rcases classify d hd hmem with ⟨e3, e4, e5⟩ | ⟨e2, e4, e5⟩
  · have z3 : |d 3 - d 0 - d 2| = 0 := abs_eq_zero.2 (by linarith)
    have z4 : |d 4 - d 1 - d 2| = 0 := abs_eq_zero.2 (by linarith)
    have z1 : d 2 - d 0 - d 1 = 0 := abs_eq_zero.1 (by linarith)
    have z2 : d 4 - (1 - d 0 - d 1 - d 3) = 0 := abs_eq_zero.1 (by linarith)
    have v0 : d 0 = 1/12 := by linarith
    have v2 : d 2 = 3/12 := by linarith
    have v1 : d 1 = 2/12 := by linarith
    have v3 : d 3 = 4/12 := by linarith
    have v4 : d 4 = 5/12 := by linarith
    have v5 : d 5 = 6/12 := by
      rw [e5, v0, v1, v2]
      norm_num
    exact eq_e6_of d v0 v1 v2 v3 v4 v5
  · have z1 : |d 2 - d 0 - d 1| = 0 := abs_eq_zero.2 (by linarith)
    have z2 : |d 4 - (1 - d 0 - d 1 - d 3)| = 0 := abs_eq_zero.2 (by linarith)
    have z3 : d 3 - d 0 - d 2 = 0 := abs_eq_zero.1 (by linarith)
    have z4 : d 4 - d 1 - d 2 = 0 := abs_eq_zero.1 (by linarith)
    have v0 : d 0 = 1/12 := by linarith
    have v2 : d 2 = 3/12 := by linarith
    have v1 : d 1 = 2/12 := by linarith
    have v3 : d 3 = 4/12 := by linarith
    have v4 : d 4 = 5/12 := by linarith
    have v5 : d 5 = 6/12 := by
      rw [e5, v1, v3]
      norm_num
    exact eq_e6_of d v0 v1 v2 v3 v4 v5

/-! ### Part 3: the loop argument -/

section

open Set Metric

/-- a continuous logarithm along a path in the closed upper half plane from `ρ` to `-ρ`
increases by `π i` -/
theorem half_plane_pos (K f : ℝ → ℂ) (a b : ℝ) (hab : a ≤ b)
    (hK : ContinuousOn K (Icc a b)) (hf : ContinuousOn f (Icc a b))
    (hexp : ∀ t ∈ Icc a b, Complex.exp (K t) = f t)
    (him : ∀ t ∈ Icc a b, 0 ≤ (f t).im) (ρ : ℝ) (hρ : 0 < ρ)
    (hfa : f a = (ρ : ℂ)) (hfb : f b = -(ρ : ℂ)) :
    K b - K a = (Real.pi : ℂ) * Complex.I := by
  have hne : ∀ t ∈ Icc a b, f t ≠ 0 := by
    intro t ht
    rw [← hexp t ht]
    exact Complex.exp_ne_zero _
  have hg0 : ∀ t ∈ Icc a b, -Complex.I * f t ≠ 0 := fun t ht =>
    mul_ne_zero (neg_ne_zero.2 Complex.I_ne_zero) (hne t ht)
  have hslit : ∀ t ∈ Icc a b, -Complex.I * f t ∈ Complex.slitPlane := by
    intro t ht
    rw [Complex.mem_slitPlane_iff]
    have hre : (-Complex.I * f t).re = (f t).im := by simp
    have himm : (-Complex.I * f t).im = -(f t).re := by simp
    rcases (him t ht).lt_or_eq with h | h
    · left
      rw [hre]
      exact h
    · right
      rw [himm]
      intro h0
      apply hne t ht
      apply Complex.ext
      · rw [Complex.zero_re]
        linarith
      · rw [Complex.zero_im]
        exact h.symm
  have hHc : ContinuousOn (fun t => K t - Complex.log (-Complex.I * f t)) (Icc a b) :=
    hK.sub (ContinuousOn.clog (continuousOn_const.mul hf) hslit)
  have hexpH : ∀ t ∈ Icc a b,
      Complex.exp (K t - Complex.log (-Complex.I * f t)) = Complex.I := by
    intro t ht
    rw [Complex.exp_sub, hexp t ht, Complex.exp_log (hg0 t ht), div_eq_iff (hg0 t ht)]
    linear_combination (f t) * Complex.I_sq
  have hT : IsDiscrete ((AddSubgroup.zmultiples (2 * (Real.pi : ℂ) * Complex.I) : Set ℂ)) :=
    isDiscrete_iff_discreteTopology.mpr
      (inferInstanceAs (DiscreteTopology (AddSubgroup.zmultiples (2 * (Real.pi : ℂ) * Complex.I))))
  have hmaps : MapsTo (fun t => (K t - Complex.log (-Complex.I * f t)) -
      (K a - Complex.log (-Complex.I * f a))) (Icc a b)
      (AddSubgroup.zmultiples (2 * (Real.pi : ℂ) * Complex.I) : Set ℂ) := by
    intro t ht
    have hexp' : Complex.exp (K t - Complex.log (-Complex.I * f t)) =
        Complex.exp (K a - Complex.log (-Complex.I * f a)) := by
      rw [hexpH t ht, hexpH a (left_mem_Icc.2 hab)]
    obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 hexp'
    show (K t - Complex.log (-Complex.I * f t)) - (K a - Complex.log (-Complex.I * f a)) ∈
      AddSubgroup.zmultiples (2 * (Real.pi : ℂ) * Complex.I)
    rw [AddSubgroup.mem_zmultiples_iff]
    refine ⟨n, ?_⟩
    rw [hn, zsmul_eq_mul]
    ring
  have hconst : (K a - Complex.log (-Complex.I * f a)) - (K a - Complex.log (-Complex.I * f a)) =
      (K b - Complex.log (-Complex.I * f b)) - (K a - Complex.log (-Complex.I * f a)) :=
    isPreconnected_Icc.constant_of_mapsTo hT (hHc.sub continuousOn_const) hmaps
      (left_mem_Icc.2 hab) (right_mem_Icc.2 hab)
  have hla : Complex.log (-Complex.I * f a) =
      (Real.log ρ : ℂ) + -((Real.pi : ℂ) / 2) * Complex.I := by
    rw [hfa, show -Complex.I * (ρ : ℂ) = (ρ : ℂ) * (-Complex.I) from by ring,
      Complex.log_ofReal_mul hρ (neg_ne_zero.2 Complex.I_ne_zero), Complex.log_neg_I]
  have hlb : Complex.log (-Complex.I * f b) =
      (Real.log ρ : ℂ) + ((Real.pi : ℂ) / 2) * Complex.I := by
    rw [hfb, show -Complex.I * (-(ρ : ℂ)) = (ρ : ℂ) * Complex.I from by ring,
      Complex.log_ofReal_mul hρ Complex.I_ne_zero, Complex.log_I]
  rw [hla, hlb] at hconst
  linear_combination -hconst

/-- the same in the closed lower half plane: the logarithm decreases by `π i` -/
theorem half_plane_neg (K f : ℝ → ℂ) (a b : ℝ) (hab : a ≤ b)
    (hK : ContinuousOn K (Icc a b)) (hf : ContinuousOn f (Icc a b))
    (hexp : ∀ t ∈ Icc a b, Complex.exp (K t) = f t)
    (him : ∀ t ∈ Icc a b, (f t).im ≤ 0) (ρ : ℝ) (hρ : 0 < ρ)
    (hfa : f a = (ρ : ℂ)) (hfb : f b = -(ρ : ℂ)) :
    K b - K a = -((Real.pi : ℂ) * Complex.I) := by
  have hne : ∀ t ∈ Icc a b, f t ≠ 0 := by
    intro t ht
    rw [← hexp t ht]
    exact Complex.exp_ne_zero _
  have hg0 : ∀ t ∈ Icc a b, Complex.I * f t ≠ 0 := fun t ht =>
    mul_ne_zero Complex.I_ne_zero (hne t ht)
  have hslit : ∀ t ∈ Icc a b, Complex.I * f t ∈ Complex.slitPlane := by
    intro t ht
    rw [Complex.mem_slitPlane_iff]
    have hre : (Complex.I * f t).re = -(f t).im := by simp
    have himm : (Complex.I * f t).im = (f t).re := by simp
    rcases (him t ht).lt_or_eq with h | h
    · left
      rw [hre]
      linarith
    · right
      rw [himm]
      intro h0
      apply hne t ht
      apply Complex.ext
      · rw [Complex.zero_re]
        exact h0
      · rw [Complex.zero_im]
        exact h
  have hHc : ContinuousOn (fun t => K t - Complex.log (Complex.I * f t)) (Icc a b) :=
    hK.sub (ContinuousOn.clog (continuousOn_const.mul hf) hslit)
  have hexpH : ∀ t ∈ Icc a b,
      Complex.exp (K t - Complex.log (Complex.I * f t)) = -Complex.I := by
    intro t ht
    rw [Complex.exp_sub, hexp t ht, Complex.exp_log (hg0 t ht), div_eq_iff (hg0 t ht)]
    linear_combination (f t) * Complex.I_sq
  have hT : IsDiscrete ((AddSubgroup.zmultiples (2 * (Real.pi : ℂ) * Complex.I) : Set ℂ)) :=
    isDiscrete_iff_discreteTopology.mpr
      (inferInstanceAs (DiscreteTopology (AddSubgroup.zmultiples (2 * (Real.pi : ℂ) * Complex.I))))
  have hmaps : MapsTo (fun t => (K t - Complex.log (Complex.I * f t)) -
      (K a - Complex.log (Complex.I * f a))) (Icc a b)
      (AddSubgroup.zmultiples (2 * (Real.pi : ℂ) * Complex.I) : Set ℂ) := by
    intro t ht
    have hexp' : Complex.exp (K t - Complex.log (Complex.I * f t)) =
        Complex.exp (K a - Complex.log (Complex.I * f a)) := by
      rw [hexpH t ht, hexpH a (left_mem_Icc.2 hab)]
    obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 hexp'
    show (K t - Complex.log (Complex.I * f t)) - (K a - Complex.log (Complex.I * f a)) ∈
      AddSubgroup.zmultiples (2 * (Real.pi : ℂ) * Complex.I)
    rw [AddSubgroup.mem_zmultiples_iff]
    refine ⟨n, ?_⟩
    rw [hn, zsmul_eq_mul]
    ring
  have hconst : (K a - Complex.log (Complex.I * f a)) - (K a - Complex.log (Complex.I * f a)) =
      (K b - Complex.log (Complex.I * f b)) - (K a - Complex.log (Complex.I * f a)) :=
    isPreconnected_Icc.constant_of_mapsTo hT (hHc.sub continuousOn_const) hmaps
      (left_mem_Icc.2 hab) (right_mem_Icc.2 hab)
  have hla : Complex.log (Complex.I * f a) =
      (Real.log ρ : ℂ) + ((Real.pi : ℂ) / 2) * Complex.I := by
    rw [hfa, show Complex.I * (ρ : ℂ) = (ρ : ℂ) * Complex.I from by ring,
      Complex.log_ofReal_mul hρ Complex.I_ne_zero, Complex.log_I]
  have hlb : Complex.log (Complex.I * f b) =
      (Real.log ρ : ℂ) + -((Real.pi : ℂ) / 2) * Complex.I := by
    rw [hfb, show Complex.I * (-(ρ : ℂ)) = (ρ : ℂ) * (-Complex.I) from by ring,
      Complex.log_ofReal_mul hρ (neg_ne_zero.2 Complex.I_ne_zero), Complex.log_neg_I]
  rw [hla, hlb] at hconst
  linear_combination -hconst

/-! the reflection of the half space -/

noncomputable def absR (v : Fin 3 → ℝ) : Fin 3 → ℝ := ![|v 0|, v 1, v 2]

theorem continuous_absR : Continuous absR := by
  apply continuous_pi
  intro i
  fin_cases i
  · exact (continuous_apply 0).abs
  · exact continuous_apply 1
  · exact continuous_apply 2

theorem absR_nonneg (v : Fin 3 → ℝ) : 0 ≤ absR v 0 := abs_nonneg (v 0)

theorem absR_of_nonneg (v : Fin 3 → ℝ) (h : 0 ≤ v 0) : absR v = v := by
  funext i
  fin_cases i
  · exact abs_of_nonneg h
  · rfl
  · rfl

theorem absR_dist (v v₀ : Fin 3 → ℝ) (r : ℝ) (hr : 0 < r) (h0 : 0 ≤ v₀ 0)
    (h : dist v v₀ < r) : dist (absR v) v₀ < r := by
  rw [dist_pi_lt_iff hr] at h ⊢
  intro i
  fin_cases i
  · have h' := h 0
    rw [Real.dist_eq, abs_lt] at h'
    show dist |v 0| (v₀ 0) < r
    rw [Real.dist_eq, abs_lt]
    rcases abs_cases (v 0) with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> constructor <;> linarith
  · exact h 1
  · exact h 2

theorem absR_eq (v v₀ : Fin 3 → ℝ) (r : ℝ) (hr : 0 < r) (hr3 : 0 < v₀ 0 → r ≤ v₀ 0)
    (h : dist v v₀ < r) (heq : absR v = v₀) : v = v₀ := by
  have e0 : |v 0| = v₀ 0 := congrFun heq 0
  have e1 : v 1 = v₀ 1 := congrFun heq 1
  have e2 : v 2 = v₀ 2 := congrFun heq 2
  have h' := (dist_pi_lt_iff hr).1 h 0
  rw [Real.dist_eq, abs_lt] at h'
  funext i
  fin_cases i
  · show v 0 = v₀ 0
    rcases abs_cases (v 0) with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · linarith
    · have hpos : 0 < v₀ 0 := by linarith
      have := hr3 hpos
      linarith
  · exact e1
  · exact e2

/-- the abstract obstruction: a point at which two sheets cross is not a manifold-with-boundary
point of dimension three -/
theorem no_chart_abs {E : Type} [MetricSpace E] (X : Set E) (e : E) (he : e ∈ X)
    (F : E → ℂ) (hF : Continuous F) (δ : ℝ) (hδ : 0 < δ)
    (hne : ∀ d ∈ X, dist d e < δ → d ≠ e → F d ≠ 0)
    (hpaths : ∀ ε : ℝ, 0 < ε → ∃ (gA gB : ℝ → E) (ρ : ℝ), 0 < ρ ∧ Continuous gA ∧
      Continuous gB ∧ (∀ t, gA t ∈ X) ∧ (∀ t, gB t ∈ X) ∧ (∀ t, dist (gA t) e < ε) ∧
      (∀ t, dist (gB t) e < ε) ∧ (∀ t, gA t ≠ e) ∧ (∀ t, gB t ≠ e) ∧ gA 0 = gB 0 ∧
      gA Real.pi = gB Real.pi ∧ F (gA 0) = (ρ : ℂ) ∧ F (gA Real.pi) = -(ρ : ℂ) ∧
      (∀ t, 0 ≤ (F (gA t)).im) ∧ (∀ t, (F (gB t)).im ≤ 0))
    (U : TopologicalSpace.Opens X) (W : TopologicalSpace.Opens {v : Fin 3 → ℝ | 0 ≤ v 0})
    (heU : (⟨e, he⟩ : X) ∈ U) (φ : U ≃ₜ W) : False := by
  classical
  set u₀ : U := ⟨⟨e, he⟩, heU⟩ with hu₀
  set w₀ : W := φ u₀ with hw₀
  set v₀ : Fin 3 → ℝ := w₀.1.1 with hv₀def
  have hv₀ : 0 ≤ v₀ 0 := w₀.1.2
  -- `W` is open
  obtain ⟨r1, hr1, hr1'⟩ := Metric.isOpen_iff.1 W.isOpen w₀.1 w₀.2
  -- continuity of the inverse chart
  have hΨc : Continuous (fun w : W => ((φ.symm w).1.1 : E)) :=
    continuous_subtype_val.comp (continuous_subtype_val.comp φ.symm.continuous)
  have hΨ0 : ((φ.symm w₀).1.1 : E) = e := by
    rw [hw₀, φ.symm_apply_apply]
  obtain ⟨r2, hr2, hr2'⟩ :=
    Metric.continuousAt_iff.1 (hΨc.continuousAt : ContinuousAt _ w₀) δ hδ
  obtain ⟨r3, hr3, hr3'⟩ : ∃ r3 : ℝ, 0 < r3 ∧ (0 < v₀ 0 → r3 ≤ v₀ 0) := by
    by_cases h : 0 < v₀ 0
    · exact ⟨v₀ 0, h, fun _ => le_rfl⟩
    · exact ⟨1, one_pos, fun h' => absurd h' h⟩
  obtain ⟨r, hr, hrr1, hrr2, hrr3⟩ : ∃ r : ℝ, 0 < r ∧ r ≤ r1 ∧ r ≤ r2 ∧ r ≤ r3 :=
    ⟨min (min r1 r2) r3, lt_min (lt_min hr1 hr2) hr3, (min_le_left _ _).trans (min_le_left _ _),
      (min_le_left _ _).trans (min_le_right _ _), min_le_right _ _⟩
  -- the reflected chart domain
  set jW : (Fin 3 → ℝ) → {v : Fin 3 → ℝ | 0 ≤ v 0} := fun v => ⟨absR v, absR_nonneg v⟩
    with hjWdef
  have hjWc : Continuous jW := Continuous.subtype_mk continuous_absR _
  have hjW_dist : ∀ v : Fin 3 → ℝ, dist v v₀ < r → dist (jW v) w₀.1 < r :=
    fun v hv => absR_dist v v₀ r hr hv₀ hv
  have hjW_mem : ∀ v : Fin 3 → ℝ, dist v v₀ < r → jW v ∈ W :=
    fun v hv => hr1' (Metric.mem_ball.2 (lt_of_lt_of_le (hjW_dist v hv) hrr1))
  set Φ : (Fin 3 → ℝ) → E :=
    fun v => if h : jW v ∈ W then ((φ.symm ⟨jW v, h⟩).1.1 : E) else e with hΦdef
  have hΦ_eq : ∀ (v : Fin 3 → ℝ) (h : jW v ∈ W), Φ v = ((φ.symm ⟨jW v, h⟩).1.1 : E) :=
    fun v h => dif_pos h
  have hΦc : ContinuousOn Φ (ball v₀ r) := by
    rw [continuousOn_iff_continuous_domRestrict]
    have hEq : (ball v₀ r).domRestrict Φ =
        fun v : ball v₀ r =>
          ((φ.symm ⟨jW v.1, hjW_mem v.1 (Metric.mem_ball.1 v.2)⟩).1.1 : E) := by
      funext v
      exact hΦ_eq v.1 _
    rw [hEq]
    exact continuous_subtype_val.comp (continuous_subtype_val.comp (φ.symm.continuous.comp
      (Continuous.subtype_mk (hjWc.comp continuous_subtype_val) _)))
  have hΦX : ∀ v : Fin 3 → ℝ, dist v v₀ < r → Φ v ∈ X := by
    intro v hv
    rw [hΦ_eq v (hjW_mem v hv)]
    exact (φ.symm _).1.2
  have hΦδ : ∀ v : Fin 3 → ℝ, dist v v₀ < r → dist (Φ v) e < δ := by
    intro v hv
    rw [hΦ_eq v (hjW_mem v hv)]
    have h : dist ((φ.symm ⟨jW v, hjW_mem v hv⟩).1.1 : E) ((φ.symm w₀).1.1 : E) < δ :=
      @hr2' ⟨jW v, hjW_mem v hv⟩ (lt_of_lt_of_le (hjW_dist v hv) hrr2)
    rw [hΨ0] at h
    exact h
  have hΦne : ∀ v : Fin 3 → ℝ, dist v v₀ < r → v ≠ v₀ → Φ v ≠ e := by
    intro v hv hvne heq
    rw [hΦ_eq v (hjW_mem v hv)] at heq
    have h1 : φ.symm ⟨jW v, hjW_mem v hv⟩ = u₀ := Subtype.ext (Subtype.ext heq)
    have h2 : (⟨jW v, hjW_mem v hv⟩ : W) = w₀ := by
      have h := congrArg φ h1
      rw [φ.apply_symm_apply] at h
      exact h
    have h3 : absR v = v₀ := congrArg (fun w : W => (w.1.1 : Fin 3 → ℝ)) h2
    exact hvne (absR_eq v v₀ r hr (fun hp => hrr3.trans (hr3' hp)) hv h3)
  have hΦW : ∀ w : W, Φ w.1.1 = ((φ.symm w).1.1 : E) := by
    intro w
    have hj : jW w.1.1 = w.1 := Subtype.ext (absR_of_nonneg w.1.1 w.1.2)
    have hmem : jW w.1.1 ∈ W := by
      rw [hj]
      exact w.2
    rw [hΦ_eq _ hmem]
    have hw : (⟨jW w.1.1, hmem⟩ : W) = w := Subtype.ext hj
    rw [hw]
  -- the logarithm on the punctured ball
  obtain ⟨G, hGc, hGexp⟩ := lift_punctured v₀ r hr (fun v => F (Φ v))
    (hF.comp_continuousOn (hΦc.mono sdiff_subset))
    (fun v hv => hne (Φ v) (hΦX v (Metric.mem_ball.1 hv.1)) (hΦδ v (Metric.mem_ball.1 hv.1))
      (hΦne v (Metric.mem_ball.1 hv.1) hv.2))
  -- `U` is open, and the chart is continuous
  obtain ⟨ε1, hε1, hε1'⟩ := Metric.isOpen_iff.1 U.isOpen ⟨e, he⟩ heU
  have hφc : Continuous (fun u : U => ((φ u).1.1 : Fin 3 → ℝ)) :=
    continuous_subtype_val.comp (continuous_subtype_val.comp φ.continuous)
  obtain ⟨ε2, hε2, hε2'⟩ :=
    Metric.continuousAt_iff.1 (hφc.continuousAt : ContinuousAt _ u₀) r hr
  obtain ⟨gA, gB, ρ, hρ, hAc, hBc, hAX, hBX, hAε, hBε, hAe, hBe, h0, hπ, hF0, hFπ, hAim, hBim⟩ :=
    hpaths (min ε1 ε2) (lt_min hε1 hε2)
  have key : ∀ p : ℝ → E, Continuous p → (∀ t, p t ∈ X) → (∀ t, dist (p t) e < min ε1 ε2) →
      (∀ t, p t ≠ e) → ∃ K : ℝ → ℂ, Continuous K ∧ (∀ t, Complex.exp (K t) = F (p t)) ∧
        ∀ t, ∃ (hX : p t ∈ X) (hU : (⟨p t, hX⟩ : X) ∈ U),
          K t = G ((φ ⟨⟨p t, hX⟩, hU⟩).1.1) := by
    intro p hp hpX hpε hpe
    have hpU : ∀ t, (⟨p t, hpX t⟩ : X) ∈ U := fun t =>
      hε1' (Metric.mem_ball.2 (lt_of_lt_of_le (hpε t) (min_le_left _ _)))
    have hqc : Continuous (fun t => (⟨⟨p t, hpX t⟩, hpU t⟩ : U)) :=
      Continuous.subtype_mk (Continuous.subtype_mk hp _) _
    have hΞc : Continuous (fun t => ((φ ⟨⟨p t, hpX t⟩, hpU t⟩).1.1 : Fin 3 → ℝ)) :=
      hφc.comp hqc
    have hΞmem : ∀ t, ((φ ⟨⟨p t, hpX t⟩, hpU t⟩).1.1 : Fin 3 → ℝ) ∈ ball v₀ r \ {v₀} := by
      intro t
      have hd : dist (⟨⟨p t, hpX t⟩, hpU t⟩ : U) u₀ < ε2 :=
        lt_of_lt_of_le (hpε t) (min_le_right _ _)
      have hd2 : dist ((φ ⟨⟨p t, hpX t⟩, hpU t⟩).1.1 : Fin 3 → ℝ) v₀ < r := @hε2' _ hd
      refine ⟨Metric.mem_ball.2 hd2, ?_⟩
      intro h
      have h1 : φ ⟨⟨p t, hpX t⟩, hpU t⟩ = φ u₀ := Subtype.ext (Subtype.ext h)
      have h2 := φ.injective h1
      exact hpe t (congrArg (fun u : U => (u.1.1 : E)) h2)
    refine ⟨fun t => G ((φ ⟨⟨p t, hpX t⟩, hpU t⟩).1.1), ?_, ?_, fun t => ⟨hpX t, hpU t, rfl⟩⟩
    · exact hGc.comp_continuous hΞc hΞmem
    · intro t
      have h1 := hΦW (φ ⟨⟨p t, hpX t⟩, hpU t⟩)
      rw [φ.symm_apply_apply] at h1
      have h2 : Φ ((φ ⟨⟨p t, hpX t⟩, hpU t⟩).1.1) = p t := h1
      exact (hGexp _ (hΞmem t)).trans (congrArg F h2)
  obtain ⟨KA, hKAc, hKAexp, hKAeq⟩ := key gA hAc hAX hAε hAe
  obtain ⟨KB, hKBc, hKBexp, hKBeq⟩ := key gB hBc hBX hBε hBe
  have hend : ∀ t, gA t = gB t → KA t = KB t := by
    intro t ht
    obtain ⟨hX, hU, hk⟩ := hKAeq t
    obtain ⟨hX', hU', hk'⟩ := hKBeq t
    rw [hk, hk']
    have : (⟨⟨gA t, hX⟩, hU⟩ : U) = ⟨⟨gB t, hX'⟩, hU'⟩ := Subtype.ext (Subtype.ext ht)
    rw [this]
  have hA := half_plane_pos KA (fun t => F (gA t)) 0 Real.pi Real.pi_pos.le hKAc.continuousOn
    (hF.comp hAc).continuousOn (fun t _ => hKAexp t) (fun t _ => hAim t) ρ hρ hF0 hFπ
  have hB := half_plane_neg KB (fun t => F (gB t)) 0 Real.pi Real.pi_pos.le hKBc.continuousOn
    (hF.comp hBc).continuousOn (fun t _ => hKBexp t) (fun t _ => hBim t) ρ hρ
    (by rw [← h0]; exact hF0) (by rw [← hπ]; exact hFπ)
  have e0 := hend 0 h0
  have eπ := hend Real.pi hπ
  rw [e0, eπ] at hA
  have hzero : (Real.pi : ℂ) * Complex.I = 0 := by
    linear_combination (-(1/2) : ℂ) * hA + (1/2 : ℂ) * hB
  exact mul_ne_zero (Complex.ofReal_ne_zero.2 Real.pi_ne_zero) Complex.I_ne_zero hzero

/-! the two paths through the exceptional point -/

noncomputable def pA (ρ θ : ℝ) : Fin 6 → ℝ :=
  SA (1/12 + ρ * Real.cos θ) (3/12 + ρ * Real.sin θ) (2/12 - ρ * Real.cos θ)

noncomputable def pB (ρ θ : ℝ) : Fin 6 → ℝ :=
  SB (1/12 + ρ * Real.cos θ) (2/12 - ρ * Real.cos θ) (4/12 + ρ * Real.cos θ + ρ * Real.sin θ)

theorem continuous_SA (f g h : ℝ → ℝ) (hf : Continuous f) (hg : Continuous g)
    (hh : Continuous h) : Continuous fun t => SA (f t) (g t) (h t) := by
  apply continuous_pi
  intro i
  fin_cases i
  · exact hf
  · exact hh
  · exact hg
  · exact hf.add hg
  · exact hg.add hh
  · exact ((hf.add hg).add hh).min (continuous_const.sub ((hf.add hg).add hh))

theorem continuous_SB (f g h : ℝ → ℝ) (hf : Continuous f) (hg : Continuous g)
    (hh : Continuous h) : Continuous fun t => SB (f t) (g t) (h t) := by
  apply continuous_pi
  intro i
  fin_cases i
  · exact hf
  · exact hg
  · exact hf.add hg
  · exact hh
  · exact ((continuous_const.sub hf).sub hg).sub hh
  · exact (hg.add hh).min (continuous_const.sub (hg.add hh))

theorem continuous_pA (ρ : ℝ) : Continuous (pA ρ) :=
  continuous_SA (fun t => 1/12 + ρ * Real.cos t) (fun t => 3/12 + ρ * Real.sin t)
    (fun t => 2/12 - ρ * Real.cos t)
    (continuous_const.add (continuous_const.mul Real.continuous_cos))
    (continuous_const.add (continuous_const.mul Real.continuous_sin))
    (continuous_const.sub (continuous_const.mul Real.continuous_cos))

theorem continuous_pB (ρ : ℝ) : Continuous (pB ρ) :=
  continuous_SB (fun t => 1/12 + ρ * Real.cos t) (fun t => 2/12 - ρ * Real.cos t)
    (fun t => 4/12 + ρ * Real.cos t + ρ * Real.sin t)
    (continuous_const.add (continuous_const.mul Real.continuous_cos))
    (continuous_const.sub (continuous_const.mul Real.continuous_cos))
    ((continuous_const.add (continuous_const.mul Real.continuous_cos)).add
      (continuous_const.mul Real.continuous_sin))

theorem e6_vals : e6 0 = 1/12 ∧ e6 1 = 2/12 ∧ e6 2 = 3/12 ∧ e6 3 = 4/12 ∧ e6 4 = 5/12 ∧
    e6 5 = 6/12 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · show (((0:ℕ) : ℝ) + 1) / 12 = 1 / 12
    norm_num
  · show (((1:ℕ) : ℝ) + 1) / 12 = 2 / 12
    norm_num
  · show (((2:ℕ) : ℝ) + 1) / 12 = 3 / 12
    norm_num
  · show (((3:ℕ) : ℝ) + 1) / 12 = 4 / 12
    norm_num
  · show (((4:ℕ) : ℝ) + 1) / 12 = 5 / 12
    norm_num
  · show (((5:ℕ) : ℝ) + 1) / 12 = 6 / 12
    norm_num

theorem SA_near (a b c δ : ℝ) (ha : |a - 1/12| ≤ δ) (hb : |b - 3/12| ≤ δ)
    (hc : |c - 2/12| ≤ δ) : ∀ m : Fin 6, |SA a b c m - e6 m| ≤ 3 * δ := by
  obtain ⟨v0, v1, v2, v3, v4, v5⟩ := e6_vals
  obtain ⟨ha1, ha2⟩ := abs_le.1 ha
  obtain ⟨hb1, hb2⟩ := abs_le.1 hb
  obtain ⟨hc1, hc2⟩ := abs_le.1 hc
  have hδ : 0 ≤ δ := (abs_nonneg _).trans ha
  intro m
  fin_cases m
  · show |a - e6 0| ≤ 3 * δ
    rw [v0, abs_le]
    constructor <;> linarith
  · show |c - e6 1| ≤ 3 * δ
    rw [v1, abs_le]
    constructor <;> linarith
  · show |b - e6 2| ≤ 3 * δ
    rw [v2, abs_le]
    constructor <;> linarith
  · show |a + b - e6 3| ≤ 3 * δ
    rw [v3, abs_le]
    constructor <;> linarith
  · show |b + c - e6 4| ≤ 3 * δ
    rw [v4, abs_le]
    constructor <;> linarith
  · show |min (a + b + c) (1 - (a + b + c)) - e6 5| ≤ 3 * δ
    rw [v5, abs_le]
    have h1 := min_le_left (a + b + c) (1 - (a + b + c))
    have h3 : 6/12 - 3 * δ ≤ min (a + b + c) (1 - (a + b + c)) :=
      le_min (by linarith) (by linarith)
    constructor <;> linarith

theorem SB_near (a b c δ : ℝ) (ha : |a - 1/12| ≤ δ) (hb : |b - 2/12| ≤ δ)
    (hc : |c - 4/12| ≤ δ) : ∀ m : Fin 6, |SB a b c m - e6 m| ≤ 3 * δ := by
  obtain ⟨v0, v1, v2, v3, v4, v5⟩ := e6_vals
  obtain ⟨ha1, ha2⟩ := abs_le.1 ha
  obtain ⟨hb1, hb2⟩ := abs_le.1 hb
  obtain ⟨hc1, hc2⟩ := abs_le.1 hc
  have hδ : 0 ≤ δ := (abs_nonneg _).trans ha
  intro m
  fin_cases m
  · show |a - e6 0| ≤ 3 * δ
    rw [v0, abs_le]
    constructor <;> linarith
  · show |b - e6 1| ≤ 3 * δ
    rw [v1, abs_le]
    constructor <;> linarith
  · show |a + b - e6 2| ≤ 3 * δ
    rw [v2, abs_le]
    constructor <;> linarith
  · show |c - e6 3| ≤ 3 * δ
    rw [v3, abs_le]
    constructor <;> linarith
  · show |1 - a - b - c - e6 4| ≤ 3 * δ
    rw [v4, abs_le]
    constructor <;> linarith
  · show |min (b + c) (1 - (b + c)) - e6 5| ≤ 3 * δ
    rw [v5, abs_le]
    have h1 := min_le_left (b + c) (1 - (b + c))
    have h3 : 6/12 - 3 * δ ≤ min (b + c) (1 - (b + c)) :=
      le_min (by linarith) (by linarith)
    constructor <;> linarith

theorem trig_bd (ρ t : ℝ) (hρ : 0 ≤ ρ) :
    |ρ * Real.cos t| ≤ ρ ∧ |ρ * Real.sin t| ≤ ρ := by
  have hc1 := Real.neg_one_le_cos t
  have hc2 := Real.cos_le_one t
  have hs1 := Real.neg_one_le_sin t
  have hs2 := Real.sin_le_one t
  constructor <;> rw [abs_le] <;> constructor <;> nlinarith

theorem trig_zero (ρ t : ℝ) (hρ : 0 < ρ) (h1 : ρ * Real.cos t = 0) (h2 : ρ * Real.sin t = 0) :
    False := by
  have hcz : Real.cos t = 0 := by
    rcases mul_eq_zero.1 h1 with h | h
    · exact absurd h hρ.ne'
    · exact h
  have hsz : Real.sin t = 0 := by
    rcases mul_eq_zero.1 h2 with h | h
    · exact absurd h hρ.ne'
    · exact h
  have h := Real.sin_sq_add_cos_sq t
  rw [hcz, hsz] at h
  norm_num at h

theorem pA_facts (ρ t : ℝ) (hρ : 0 < ρ) (hρ2 : ρ ≤ 1/400) :
    pA ρ t ∈ (spectra 4 : Set (Fin 6 → ℝ)) ∧ (∀ m : Fin 6, |pA ρ t m - e6 m| ≤ 6 * ρ) ∧
      pA ρ t ≠ e6 := by
  obtain ⟨hc, hs⟩ := trig_bd ρ t hρ.le
  obtain ⟨hc1, hc2⟩ := abs_le.1 hc
  obtain ⟨hs1, hs2⟩ := abs_le.1 hs
  have ha : |1/12 + ρ * Real.cos t - 1/12| ≤ 2 * ρ := by
    rw [abs_le]
    constructor <;> linarith
  have hb : |3/12 + ρ * Real.sin t - 3/12| ≤ 2 * ρ := by
    rw [abs_le]
    constructor <;> linarith
  have hc' : |2/12 - ρ * Real.cos t - 2/12| ≤ 2 * ρ := by
    rw [abs_le]
    constructor <;> linarith
  refine ⟨?_, ?_, ?_⟩
  · exact mem_SA _ _ _ (lt_of_le_of_lt ha (by linarith)) (lt_of_le_of_lt hb (by linarith))
      (lt_of_le_of_lt hc' (by linarith))
  · intro m
    have h := SA_near _ _ _ (2 * ρ) ha hb hc' m
    have h' : |pA ρ t m - e6 m| ≤ 3 * (2 * ρ) := h
    linarith
  · intro h
    have h0 : 1/12 + ρ * Real.cos t = e6 0 := congrFun h 0
    have h2 : 3/12 + ρ * Real.sin t = e6 2 := congrFun h 2
    rw [e6_vals.1] at h0
    rw [e6_vals.2.2.1] at h2
    exact trig_zero ρ t hρ (by linarith) (by linarith)

theorem pB_facts (ρ t : ℝ) (hρ : 0 < ρ) (hρ2 : ρ ≤ 1/400) :
    pB ρ t ∈ (spectra 4 : Set (Fin 6 → ℝ)) ∧ (∀ m : Fin 6, |pB ρ t m - e6 m| ≤ 6 * ρ) ∧
      pB ρ t ≠ e6 := by
  obtain ⟨hc, hs⟩ := trig_bd ρ t hρ.le
  obtain ⟨hc1, hc2⟩ := abs_le.1 hc
  obtain ⟨hs1, hs2⟩ := abs_le.1 hs
  have ha : |1/12 + ρ * Real.cos t - 1/12| ≤ 2 * ρ := by
    rw [abs_le]
    constructor <;> linarith
  have hb : |2/12 - ρ * Real.cos t - 2/12| ≤ 2 * ρ := by
    rw [abs_le]
    constructor <;> linarith
  have hc' : |4/12 + ρ * Real.cos t + ρ * Real.sin t - 4/12| ≤ 2 * ρ := by
    rw [abs_le]
    constructor <;> linarith
  refine ⟨?_, ?_, ?_⟩
  · exact mem_SB _ _ _ (lt_of_le_of_lt ha (by linarith)) (lt_of_le_of_lt hb (by linarith))
      (lt_of_le_of_lt hc' (by linarith))
  · intro m
    have h := SB_near _ _ _ (2 * ρ) ha hb hc' m
    have h' : |pB ρ t m - e6 m| ≤ 3 * (2 * ρ) := h
    linarith
  · intro h
    have h0 : 1/12 + ρ * Real.cos t = e6 0 := congrFun h 0
    have h3 : 4/12 + ρ * Real.cos t + ρ * Real.sin t = e6 3 := congrFun h 3
    rw [e6_vals.1] at h0
    rw [e6_vals.2.2.2.1] at h3
    exact trig_zero ρ t hρ (by linarith) (by linarith)

theorem Fc_SA (a b c : ℝ) : (Fc (SA a b c)).re = a - 1/12 ∧
    (Fc (SA a b c)).im = |b - a - c| + |b + c - (1 - a - c - (a + b))| := by
  have s0 : SA a b c 0 = a := rfl
  have s1 : SA a b c 1 = c := rfl
  have s2 : SA a b c 2 = b := rfl
  have s3 : SA a b c 3 = a + b := rfl
  have s4 : SA a b c 4 = b + c := rfl
  constructor
  · rw [Fc_re, s0]
  · rw [Fc_im, s0, s1, s2, s3, s4]
    have z1 : a + b - a - b = 0 := by ring
    have z2 : b + c - c - b = 0 := by ring
    rw [z1, z2, abs_zero]
    ring

theorem Fc_SB (a b c : ℝ) : (Fc (SB a b c)).re = a - 1/12 ∧
    (Fc (SB a b c)).im = -(|c - a - (a + b)| + |1 - a - b - c - b - (a + b)|) := by
  have s0 : SB a b c 0 = a := rfl
  have s1 : SB a b c 1 = b := rfl
  have s2 : SB a b c 2 = a + b := rfl
  have s3 : SB a b c 3 = c := rfl
  have s4 : SB a b c 4 = 1 - a - b - c := rfl
  constructor
  · rw [Fc_re, s0]
  · rw [Fc_im, s0, s1, s2, s3, s4]
    have z1 : a + b - a - b = 0 := by ring
    have z2 : 1 - a - b - c - (1 - a - b - c) = 0 := by ring
    rw [z1, z2, abs_zero]
    ring

theorem Fc_pA_im (ρ t : ℝ) : 0 ≤ (Fc (pA ρ t)).im := by
  unfold pA
  rw [(Fc_SA _ _ _).2]
  positivity

theorem Fc_pB_im (ρ t : ℝ) : (Fc (pB ρ t)).im ≤ 0 := by
  unfold pB
  rw [(Fc_SB _ _ _).2]
  exact neg_nonpos.2 (by positivity)

theorem abs_add_abs_zero (x y : ℝ) (hx : x = 0) (hy : y = 0) : |x| + |y| = 0 := by
  rw [hx, hy]
  simp

theorem Fc_pA_zero (ρ : ℝ) : Fc (pA ρ 0) = (ρ : ℂ) := by
  unfold pA
  obtain ⟨h1, h2⟩ := Fc_SA (1/12 + ρ * Real.cos 0) (3/12 + ρ * Real.sin 0)
    (2/12 - ρ * Real.cos 0)
  apply Complex.ext
  · rw [h1, Complex.ofReal_re, Real.cos_zero]
    ring
  · rw [h2, Complex.ofReal_im, Real.cos_zero, Real.sin_zero]
    apply abs_add_abs_zero <;> ring

theorem Fc_pA_pi (ρ : ℝ) : Fc (pA ρ Real.pi) = -(ρ : ℂ) := by
  unfold pA
  obtain ⟨h1, h2⟩ := Fc_SA (1/12 + ρ * Real.cos Real.pi) (3/12 + ρ * Real.sin Real.pi)
    (2/12 - ρ * Real.cos Real.pi)
  apply Complex.ext
  · rw [h1, Complex.neg_re, Complex.ofReal_re, Real.cos_pi]
    ring
  · rw [h2, Complex.neg_im, Complex.ofReal_im, Real.cos_pi, Real.sin_pi, neg_zero]
    apply abs_add_abs_zero <;> ring

theorem SA_eq_SB (a b c a' b' c' : ℝ) (h0 : a = a') (h1 : c = b') (h2 : b = a' + b')
    (h3 : a + b = c') (h4 : b + c = 1 - a' - b' - c') (h5 : a + b + c = b' + c') :
    SA a b c = SB a' b' c' := by
  funext m
  fin_cases m
  · exact h0
  · exact h1
  · exact h2
  · exact h3
  · exact h4
  · show min (a + b + c) (1 - (a + b + c)) = min (b' + c') (1 - (b' + c'))
    rw [h5]

theorem pA_pB_zero (ρ : ℝ) : pA ρ 0 = pB ρ 0 := by
  unfold pA pB
  rw [Real.cos_zero, Real.sin_zero]
  apply SA_eq_SB <;> ring

theorem pA_pB_pi (ρ : ℝ) : pA ρ Real.pi = pB ρ Real.pi := by
  unfold pA pB
  rw [Real.cos_pi, Real.sin_pi]
  apply SA_eq_SB <;> ring

theorem paths_exist (ε : ℝ) (hε : 0 < ε) : ∃ (gA gB : ℝ → (Fin 6 → ℝ)) (ρ : ℝ), 0 < ρ ∧
    Continuous gA ∧ Continuous gB ∧ (∀ t, gA t ∈ (spectra 4 : Set (Fin 6 → ℝ))) ∧
    (∀ t, gB t ∈ (spectra 4 : Set (Fin 6 → ℝ))) ∧ (∀ t, dist (gA t) e6 < ε) ∧
    (∀ t, dist (gB t) e6 < ε) ∧ (∀ t, gA t ≠ e6) ∧ (∀ t, gB t ≠ e6) ∧ gA 0 = gB 0 ∧
    gA Real.pi = gB Real.pi ∧ Fc (gA 0) = (ρ : ℂ) ∧ Fc (gA Real.pi) = -(ρ : ℂ) ∧
    (∀ t, 0 ≤ (Fc (gA t)).im) ∧ (∀ t, (Fc (gB t)).im ≤ 0) := by
  obtain ⟨ρ, hρ, hρ1, hρ2⟩ : ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ ε / 8 ∧ ρ ≤ 1 / 400 :=
    ⟨min (ε / 8) (1 / 400), lt_min (by linarith) (by norm_num), min_le_left _ _,
      min_le_right _ _⟩
  have hdist : ∀ p : Fin 6 → ℝ, (∀ m : Fin 6, |p m - e6 m| ≤ 6 * ρ) → dist p e6 < ε := by
    intro p hp
    rw [dist_pi_lt_iff hε]
    intro m
    rw [Real.dist_eq]
    exact lt_of_le_of_lt (hp m) (by linarith)
  exact ⟨pA ρ, pB ρ, ρ, hρ, continuous_pA ρ, continuous_pB ρ,
    fun t => (pA_facts ρ t hρ hρ2).1, fun t => (pB_facts ρ t hρ hρ2).1,
    fun t => hdist _ (pA_facts ρ t hρ hρ2).2.1, fun t => hdist _ (pB_facts ρ t hρ hρ2).2.1,
    fun t => (pA_facts ρ t hρ hρ2).2.2, fun t => (pB_facts ρ t hρ hρ2).2.2,
    pA_pB_zero ρ, pA_pB_pi ρ, Fc_pA_zero ρ, Fc_pA_pi ρ, fun t => Fc_pA_im ρ t,
    fun t => Fc_pB_im ρ t⟩

theorem Fc_ne_zero' (d : Fin 6 → ℝ) (hmem : d ∈ (spectra 4 : Set (Fin 6 → ℝ)))
    (hd : dist d e6 < 1 / 100) (hne : d ≠ e6) : Fc d ≠ 0 := by
  apply Fc_ne_zero d ?_ hmem hne
  intro m
  have h := (dist_pi_lt_iff (by norm_num : (0:ℝ) < 1 / 100)).1 hd m
  rw [Real.dist_eq] at h
  exact h

theorem part3 : ∃ h : exceptional ∈ spectra 4,
    ¬ ∃ (U : TopologicalSpace.Opens (spectra 4))
        (W : TopologicalSpace.Opens {v : Fin 3 → ℝ | 0 ≤ v 0}),
      (⟨exceptional, h⟩ : spectra 4) ∈ U ∧ Nonempty (U ≃ₜ W) := by
  refine ⟨exc_mem, ?_⟩
  rintro ⟨U, W, heU, ⟨φ⟩⟩
  exact no_chart_abs (spectra 4) exceptional exc_mem (fun d => Fc d) continuous_Fc (1 / 100)
    (by norm_num) (fun d hd hdist hdne => Fc_ne_zero' d hd hdist hdne)
    (fun ε hε => paths_exist ε hε) U W heU φ

end

end Sol164861

theorem OMA.solution : type_of% @OMA.S_mo_164861.main := by
  exact ⟨fun n => Sol164861.part1 n, Sol164861.part2, Sol164861.part3⟩
