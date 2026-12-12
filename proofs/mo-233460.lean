import OMAStatements.S_mo_233460

/-!
# Regular triangulations by bounded integer tables

Source https://mathoverflow.net/questions/233460

For spanning trees and the Cayley background see F. Santos,
*The Cayley trick and triangulations of products of simplices*,
https://arxiv.org/abs/math/0312069. For the standard lifting viewpoint
see De Loera, Rambau and Santos, *Triangulations* (2010).

We reduce lower-face decisions to integral cut vectors. A centered
rounding argument turns a Carathéodory dependence into a nonempty
sinkless graph on tables of radius floor((nk+1)/2). Conversely a strict
separating functional increases along every edge. The final estimate
uses the Sauer–Shelah lemma on the realized sign patterns.
-/

open Set MeasureTheory OMA.S_mo_233460
namespace ProductTrees
noncomputable section
variable {ι α : Type} [Fintype ι] [Fintype α]

def vec (r : ι → ℤ) : ι → ℝ := fun j => (r j : ℝ)

def cost (w : ι → ℝ) (r : ι → ℤ) := ∑ j, w j * (r j : ℝ)

theorem cost_neg (w : ι → ℝ) (r : ι → ℤ) :
    cost w (-r) = -cost w r := by simp [cost, Finset.sum_neg_distrib]

def positiveWeights (v : α → ι → ℤ) := ∃ w : ι → ℝ, ∀ i, 0 < cost w (v i)

theorem separated_positive {v : α → ι → ℤ}
    (h : 0 ∉ convexHull ℝ (range (fun i => vec (v i)))) : positiveWeights v := by
  classical
  obtain ⟨f,u,h0,hu⟩ := geometric_hahn_banach_point_closed (convex_convexHull ℝ _)
    ((finite_range _).isCompact_convexHull ℝ).isClosed h
  rw [map_zero] at h0
  refine ⟨fun j => f (Pi.single j 1), fun i => ?_⟩
  have he : vec (v i) = ∑ j, (v i j : ℝ) • (Pi.single j (1 : ℝ) : ι → ℝ) := by
    funext j
    simp [vec, Finset.sum_apply, Pi.single_apply]
  have hp := h0.trans (hu (vec (v i)) (subset_convexHull ℝ _ (mem_range_self i)))
  rw [he, map_sum] at hp
  simpa only [cost, map_smul, smul_eq_mul, mul_comm] using hp

/-- A nonseparable family already fails on at most d+1 vectors. -/
theorem small_dependence {v : α → ι → ℤ} (hn : ¬ positiveWeights v) :
    ∃ (κ : Type) (_ : Fintype κ) (i : κ → α) (p : κ → ℝ),
      Fintype.card κ ≤ Fintype.card ι + 1 ∧
      (∀ k, 0 ≤ p k) ∧ ∑ k, p k = 1 ∧
      ∀ j, ∑ k, p k * (v (i k) j : ℝ) = 0 := by
  classical
  have h : (0 : ι → ℝ) ∈ convexHull ℝ (range fun i => vec (v i)) := by
    by_contra h
    exact hn (separated_positive h)
  let K := Caratheodory.minCardFinsetOfMemConvexHull h
  have ha : AffineIndependent ℝ (fun k : ↥K => k.val) :=
    Caratheodory.affineIndependent_minCardFinsetOfMemConvexHull h
  have hk : Fintype.card ↥K ≤ Fintype.card ι + 1 := by
    simpa [Module.finrank_pi] using ha.card_le_finrank_succ.trans
      (Nat.add_le_add_right (Submodule.finrank_le _) 1)
  have hs (k : ↥K) : ∃ i, vec (v i) = k.val :=
    Caratheodory.minCardFinsetOfMemConvexHull_subseteq h k.property
  choose i hi using hs
  have hm : (0 : ι → ℝ) ∈ convexHull ℝ (K : Set (ι → ℝ)) :=
    Caratheodory.mem_minCardFinsetOfMemConvexHull h
  rw [Finset.convexHull_eq] at hm
  obtain ⟨w,hw,hw',he⟩ := hm
  rw [K.centerMass_eq_of_sum_1 id hw', ← Finset.sum_attach] at he
  refine ⟨↥K, inferInstance, i, fun k => w k.val, hk,
    fun k => hw _ k.property, (Finset.sum_attach K w).trans hw', ?_⟩
  intro j
  have he' := congrFun he j
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, id_eq, Pi.zero_apply] at he'
  change ∑ k : ↥K, w k.val * vec (v (i k)) j = 0
  simp_rw [hi]
  exact he'

theorem weights_acyclic {v : α → ι → ℤ} (hp : positiveWeights v) : acyclic v := by
  classical
  obtain ⟨w,hw⟩ := hp
  intro S hn
  let f : Table ι → ℝ := fun a => cost w (fun j => (a j).val)
  obtain ⟨a,ha,hm⟩ := S.exists_max_image f hn
  refine ⟨a,ha,fun b hb i he => ?_⟩
  have hs : f b = f a + cost w (v i) := by
    simp only [f, cost, he, Int.cast_add, mul_add, Finset.sum_add_distrib]
  exact (hm b hb).not_gt (by rw [hs]; exact lt_add_of_pos_right _ (hw i))

end

/-! ## A bounded dependence walk -/

noncomputable section
variable {ι α κ : Type} [Fintype ι] [Fintype α] [Fintype κ]

/-- Twice the rounding error of each clock stays between -1 and 1.
Advance to the first clock at -1 and add 2 there. -/
theorem clock_step [DecidableEq κ] {p a : κ → ℝ} (hp : ∀ k, 0 ≤ p k) (hs : ∑ k, p k = 1)
    (ha : ∀ k, |a k| ≤ 1) :
    ∃ (i : κ) (t : ℝ), ∀ k, |a k - t * p k + (if k = i then 2 else 0)| ≤ 1 := by
  classical
  let F := Finset.univ.filter fun k => 0 < p k
  have hn : F.Nonempty := by
    by_contra h
    have hz : ∀ k, p k = 0 := by
      intro k
      exact le_antisymm (not_lt.mp fun h' => h ⟨k,Finset.mem_filter.mpr
        ⟨Finset.mem_univ _,h'⟩⟩) (hp _)
    simp [hz] at hs
  obtain ⟨i,hi,hm⟩ := F.exists_min_image (fun k => (a k + 1) / p k) hn
  have hpi := (Finset.mem_filter.mp hi).2
  let t := (a i + 1) / p i
  have ht : 0 ≤ t := div_nonneg (by linarith [(abs_le.mp (ha i)).1]) hpi.le
  refine ⟨i,t,fun k => ?_⟩
  by_cases hk : k = i
  · subst k
    rw [if_pos rfl, show t * p i = a i + 1 from div_mul_cancel₀ _ hpi.ne']
    rw [show a i - (a i + 1) + 2 = 1 by ring, abs_one]
  · rw [if_neg hk, add_zero, abs_le]
    obtain ⟨hl,hu⟩ := abs_le.mp (ha k)
    refine ⟨?_, (sub_le_self _ (mul_nonneg ht (hp k))).trans hu⟩
    rcases (hp k).eq_or_lt with h | h
    · rw [← h, mul_zero, sub_zero]
      exact hl
    · have hh : t * p k ≤ a k + 1 := (le_div_iff₀ h).mp
        (hm k (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))
      linarith

def possible (r : κ → ι → ℤ) (z : ι → ℤ) : Prop :=
  ∃ a : κ → ℝ, (∀ k, |a k| ≤ 1) ∧ ∀ j, 2 * (z j : ℝ) = ∑ k, a k * (r k j : ℝ)

omit [Fintype ι] in
theorem possible_zero (r : κ → ι → ℤ) : possible r 0 :=
  ⟨0,fun _ => by simp,fun _ => by simp⟩

omit [Fintype ι] in
theorem possible_next {r : κ → ι → ℤ} {z : ι → ℤ}
    {p : κ → ℝ} (hp : ∀ k, 0 ≤ p k) (hs : ∑ k, p k = 1)
    (hz : ∀ j, ∑ k, p k * (r k j : ℝ) = 0)
    (he : possible r z) : ∃ i, possible r (z + r i) := by
  classical
  obtain ⟨a,ha,he⟩ := he
  obtain ⟨i,t,ht⟩ := clock_step hp hs ha
  refine ⟨i,fun k => a k - t * p k + (if k = i then 2 else 0), ht, fun j => ?_⟩
  simp only [Pi.add_apply, Int.cast_add, add_mul, sub_mul, Finset.sum_add_distrib,
    Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum, hz, mul_zero, sub_zero, ← he,
    ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  ring

theorem possible_bound {r : κ → ι → ℤ} {z : ι → ℤ}
    (hk : Fintype.card κ ≤ Fintype.card ι + 1)
    (hb : ∀ k j, |r k j| ≤ 1) (he : possible r z) (j : ι) :
    |z j| ≤ (radius (Fintype.card ι) : ℤ) := by
  obtain ⟨a,ha,he⟩ := he
  have hs : |2 * (z j : ℝ)| ≤ (Fintype.card κ : ℝ) := by
    rw [he]
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    have hu (k : κ) (_ : k ∈ Finset.univ) : |a k * (r k j : ℝ)| ≤ 1 := by
      rw [abs_mul]
      have ht : |(r k j : ℝ)| ≤ 1 := by exact_mod_cast hb k j
      exact mul_le_one₀ (ha k) (abs_nonneg _) ht
    simpa using Finset.sum_le_card_nsmul _ _ _ hu
  have hi : |2 * z j| ≤ (Fintype.card κ : ℤ) := by exact_mod_cast hs
  rw [abs_mul, abs_of_pos (by norm_num : (0 : ℤ) < 2)] at hi
  unfold radius
  omega

def decode (a : Table ι) (j : ι) : ℤ := (a j).val - (radius (Fintype.card ι) : ℤ)

theorem represent {z : ι → ℤ} (h : ∀ j, |z j| ≤ (radius (Fintype.card ι) : ℤ)) :
    ∃ a : Table ι, decode a = z := by
  let c := radius (Fintype.card ι)
  have h1 (j : ι) : 0 ≤ z j + c := by
    obtain ⟨hl,_⟩ := abs_le.mp (h j)
    omega
  have h2 (j : ι) : (z j + c).toNat < 2 * c + 1 := by
    obtain ⟨_,hu⟩ := abs_le.mp (h j)
    omega
  refine ⟨fun j => ⟨_, h2 j⟩, ?_⟩
  funext j
  exact (congrArg (fun v : ℤ => v - c) (Int.toNat_of_nonneg (h1 j))).trans (add_sub_cancel_right _ _)

end

/-! ## Acyclicity and strict separation -/

noncomputable section
variable {ι α : Type} [Fintype ι] [Fintype α]

theorem graph_criterion (v : α → ι → ℤ) (hb : ∀ i j, |v i j| ≤ 1) :
    acyclic v ↔ positiveWeights v := by
  classical
  refine ⟨fun hg => ?_, weights_acyclic⟩
  by_contra hn
  obtain ⟨κ,inst,i,p,hk,hp,hs,hz⟩ := small_dependence hn
  let r : κ → ι → ℤ := fun k => v (i k)
  have hr : ∀ k j, |r k j| ≤ 1 := fun _ _ => hb _ _
  let S := Finset.univ.filter fun a : Table ι => possible r (decode a)
  obtain ⟨a₀,h₀⟩ := represent (possible_bound hk hr (possible_zero r))
  have hn' : S.Nonempty := ⟨a₀,Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, by rw [h₀]; exact possible_zero r⟩⟩
  obtain ⟨a,ha,he⟩ := hg S hn'
  obtain ⟨k,hnx⟩ := possible_next hp hs hz (Finset.mem_filter.mp ha).2
  obtain ⟨b,hd⟩ := represent (possible_bound hk hr hnx)
  have hm : b ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rwa [hd]⟩
  apply he b hm (i k)
  intro j
  have hh := congrFun hd j
  simp only [decode, Pi.add_apply] at hh
  omega

def value (r : ι → ℤ) := Fintype.linearCombination ℝ (vec r)

theorem value_apply (r : ι → ℤ) (w : ι → ℝ) : value r w = cost w r := by
  simp only [value, vec, cost, Fintype.linearCombination_apply, smul_eq_mul]

theorem kernel_null {r : ι → ℤ} (hr : r ≠ 0) :
    volume {w : ι → ℝ | cost w r = 0} = 0 := by
  classical
  have hn : LinearMap.ker (value r) ≠ ⊤ := by
    intro h
    apply hr
    funext j
    have hi : (Pi.single j 1 : ι → ℝ) ∈ LinearMap.ker (value r) := h.symm ▸ Submodule.mem_top
    rw [LinearMap.mem_ker, value, Fintype.linearCombination_apply_single, one_smul] at hi
    simpa [vec] using hi
  simp_rw [← value_apply]
  exact Measure.addHaar_submodule volume _ hn

/-- Strict signs survive a perturbation that avoids all the finitely many
zero hyperplanes, including tests that were initially ties. -/
theorem perturb (v : α → ι → ℤ) (hn : ∀ i, v i ≠ 0) (w : ι → ℝ) :
    ∃ w' : ι → ℝ, (∀ i, cost w' (v i) ≠ 0) ∧
      (∀ i, 0 < cost w (v i) → 0 < cost w' (v i)) ∧
      (∀ i, cost w (v i) < 0 → cost w' (v i) < 0) := by
  let U := {z : ι → ℝ | ∀ i, cost w (v i) ≠ 0 → 0 < cost w (v i) * cost z (v i)}
  have ho : IsOpen U := by
    unfold U
    rw [Set.ofPred_forall]
    apply isOpen_iInter_of_finite
    intro i
    by_cases hi : cost w (v i) = 0
    · simp [hi]
    · simp only [hi, ne_eq, not_false_eq_true, true_implies]
      exact isOpen_lt continuous_const (continuous_const.mul (show Continuous
        (fun z => cost z (v i)) by simp_rw [← value_apply]; exact (value _).continuous_of_finiteDimensional))
  have hu : 0 < volume U := ho.measure_pos volume ⟨w,fun _ hi => mul_self_pos.mpr hi⟩
  have hbad : volume (⋃ i, {z | cost z (v i) = 0}) = 0 :=
    measure_iUnion_null fun i => kernel_null (hn i)
  have hsub : ¬ U ⊆ ⋃ i, {z | cost z (v i) = 0} :=
    fun he => hu.ne' (measure_mono_null he hbad)
  obtain ⟨w',hw,h'⟩ := Set.not_subset.mp hsub
  refine ⟨w',fun i hi => h' (mem_iUnion.mpr ⟨i,hi⟩),fun i hi =>
    pos_of_mul_pos_right (hw i hi.ne') hi.le, ?_⟩
  intro i hi
  exact lt_of_not_ge fun h => (hw i hi.ne).not_ge (mul_nonpos_of_nonpos_of_nonneg hi.le h)

end

/-! ## Spanning trees and binary cuts -/

noncomputable section
variable {n k : ℕ} {T : Cell n k} {f g : Edge n k → ℝ}

theorem affine_iff (f : Edge n k → ℝ) :
    affineValues f ↔ ∀ i j, f (i,j) = f (i,0) + f (0,j) - f (0,0) := by
  constructor
  · rintro ⟨u,v,h⟩ i j
    simp only [h]
    ring
  · intro h
    refine ⟨fun i => f (i,0), fun j => f (0,j) - f (0,0), fun e => ?_⟩
    rw [← add_sub_assoc]
    exact h _ _

theorem affine_sub (hf : affineValues f) (hg : affineValues g) : affineValues (f - g) := by
  rcases hf with ⟨u,v,he⟩
  rcases hg with ⟨u',v',he'⟩
  exact ⟨u-u',v-v',fun e => by simp only [Pi.sub_apply, he, he']; ring⟩

theorem affine_agree (ht : full T) (hf : affineValues f) (hg : affineValues g)
    (he : ∀ a ∈ T, f a = g a) : f = g := by
  have h := ht (f-g) (affine_sub hf hg) (fun e h => sub_eq_zero.mpr (he _ h))
  exact funext fun e => sub_eq_zero.mp (h e)

theorem linked_iff : linked T ↔ full T := by
  constructor
  · rintro ht f ⟨a,b,he⟩ hf ⟨i,j⟩
    let u := fun l => decide (a l = a i)
    let v := fun l => decide (-b l = a i)
    have hc (e : Edge n k) (hm : e ∈ T) : u e.1 = v e.2 := by
      have h : a e.1 = -b e.2 := eq_neg_of_add_eq_zero_left ((he e).symm.trans (hf e hm))
      simp only [u,v,h]
    have hh := ht u v hc i j
    have hh' : -b j = a i := by simpa [u,v] using hh.symm
    rw [he]
    exact eq_neg_iff_add_eq_zero.mp hh'.symm
  · intro ht u v h i j
    let a (i : Fin (n+1)) : ℝ := if u i then 1 else 0
    let b (j : Fin (k+1)) : ℝ := if v j then 1 else 0
    have he := ht (fun e => a e.1 + -b e.2) ⟨a,-b,fun _ => rfl⟩
      (fun e hm => by simp [a,b,h e hm]) (i,j)
    cases hu : u i <;> cases hv : v j <;> simp_all only [a,b,Bool.false_eq_true,
      if_false, if_true, neg_zero, add_zero, zero_add, one_ne_zero, neg_eq_zero]

theorem tree_iff : tree T ↔ full T ∧ ∀ e ∈ T, ¬ full (T.erase e) := by
  simp only [tree, linked_iff]

theorem full_mono {U : Cell n k} (ht : full T) (h : T ⊆ U) : full U :=
  fun f hf he => ht f hf (fun a ha => he a (h ha))

theorem contains_tree (ht : full T) : ∃ U ⊆ T, tree U := by
  induction T using Finset.strongInductionOn with
  | _ T ih =>
    by_cases h : ∀ e ∈ T, ¬ full (T.erase e)
    · exact ⟨T,Finset.Subset.refl _,tree_iff.mpr ⟨ht,h⟩⟩
    push Not at h
    obtain ⟨e,he,ht'⟩ := h
    obtain ⟨U,hu,hU⟩ := ih _ (Finset.erase_ssubset he) ht'
    exact ⟨U,hu.trans (Finset.erase_subset _ _), hU⟩

theorem tree_minimal {U : Cell n k} (ht : tree T) (hu : full U) (hs : U ⊆ T) : T = U := by
  apply Finset.Subset.antisymm _ hs
  intro e he
  by_contra hn
  apply (tree_iff.mp ht).2 e he
  apply full_mono hu
  intro a ha
  exact Finset.mem_erase.mpr ⟨fun h => hn (h ▸ ha), hs ha⟩

def leftSide (T : Cell n k) (f : Edge n k) (i : Fin (n+1)) :=
  ∀ (u : Fin (n+1) → Bool) (v : Fin (k+1) → Bool),
    (∀ a ∈ T.erase f, u a.1 = v a.2) → u i = u f.1

def rightSide (T : Cell n k) (f : Edge n k) (j : Fin (k+1)) :=
  ∀ (u : Fin (n+1) → Bool) (v : Fin (k+1) → Bool),
    (∀ a ∈ T.erase f, u a.1 = v a.2) → v j = u f.1

theorem cut_affine (T : Cell n k) (f : Edge n k) :
    affineValues (fun e => (cut T f e : ℝ)) := by
  classical
  refine ⟨fun i => if leftSide T f i then 1 else 0,
    fun j => -(if rightSide T f j then 1 else 0), fun e => ?_⟩
  dsimp only
  unfold cut leftSide rightSide
  split_ifs <;> norm_num

theorem cut_self (ht : tree T) {f : Edge n k} (hf : f ∈ T) : cut T f f = 1 := by
  have hn : ¬ rightSide T f f.2 := by
    intro h
    apply ht.2 f hf
    intro u v hu
    apply ht.1 u v
    intro a ha
    by_cases he : a = f
    · subst a
      exact (h u v hu).symm
    · exact hu _ (Finset.mem_erase.mpr ⟨he,ha⟩)
  unfold rightSide at hn
  rw [cut, if_neg hn, if_pos (by intros; rfl), sub_zero]

theorem cut_other {f e : Edge n k} (he : e ∈ T) (hne : e ≠ f) : cut T f e = 0 := by
  have h : leftSide T f e.1 ↔ rightSide T f e.2 := by
    constructor
    · exact fun hl u v hu => (hu e (Finset.mem_erase.mpr ⟨hne,he⟩)).symm.trans (hl u v hu)
    · exact fun hr u v hu => (hu e (Finset.mem_erase.mpr ⟨hne,he⟩)).trans (hr u v hu)
  unfold leftSide rightSide at h
  unfold cut
  simp only [h, sub_self]

end

/-! ## Interpolation gaps and lower faces -/

noncomputable section
variable {n k : ℕ} {T U : Cell n k} {w : Edge n k → ℝ} {F : Family n k}

/-- Interpolation needs only the two-valued label tests of each deleted edge. -/
def interp (T : Cell n k) (w : Edge n k → ℝ) (e : Edge n k) : ℝ :=
  ∑ f ∈ T, w f * (cut T f e : ℝ)

theorem interp_affine (T : Cell n k) (w : Edge n k → ℝ) : affineValues (interp T w) := by
  apply (affine_iff _).mpr
  intro i j
  simp only [interp, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun f _ => ?_
  rw [← mul_add, ← mul_sub]
  exact congrArg (w f * ·) ((affine_iff _).mp (cut_affine T f) i j)

theorem interp_on (ht : tree T) {e : Edge n k} (he : e ∈ T) : interp T w e = w e := by
  unfold interp
  rw [Finset.sum_eq_single_of_mem e he, cut_self ht he, Int.cast_one, mul_one]
  exact fun f _ hne => by rw [cut_other he (Ne.symm hne), Int.cast_zero, mul_zero]

def gap (T : Cell n k) (e : Edge n k) (w : Edge n k → ℝ) : ℝ :=
  w e - interp T w e

theorem lower_on_tree (ht : tree T) (hs : T ⊆ U) (hu : lowerCell w U) :
    (∀ e, 0 ≤ gap T e w) ∧ ∀ e, e ∈ U ↔ gap T e w = 0 := by
  obtain ⟨f,hf,hle,he⟩ := hu
  have h : f = interp T w := affine_agree (tree_iff.mp ht).1 hf (interp_affine _ _)
    (fun e hm => ((he e).mp (hs hm)).trans (interp_on ht hm).symm)
  subst f
  exact ⟨fun e => sub_nonneg.mpr (hle _), fun e =>
    (he e).trans (eq_comm.trans sub_eq_zero.symm)⟩

theorem lower_tree (ht : tree T) : lowerCell w T ↔ ∀ e ∉ T, 0 < gap T e w := by
  constructor
  · intro hu e he
    obtain ⟨h,h'⟩ := lower_on_tree ht (Finset.Subset.refl _) hu
    exact lt_of_le_of_ne (h e) fun heq => he ((h' e).mpr heq.symm)
  · intro hg
    refine ⟨interp T w,interp_affine _ _,fun e => ?_,fun e => ?_⟩
    · by_cases h : e ∈ T
      · exact (interp_on ht h).le
      · exact (sub_pos.mp (hg e h)).le
    · refine ⟨fun he => interp_on ht he, fun he => ?_⟩
      by_contra hn
      exact (sub_pos.mp (hg e hn)).ne he

/-- A missing tree needs a strictly negative gap, even when some other
circuit evaluations vanish for the original heights. -/
theorem missing_tree (hF : ∀ U, U ∈ F ↔ full U ∧ lowerCell w U)
    (hmin : ∀ U ∈ F, ∀ e ∈ U, ¬ full (U.erase e))
    (ht : tree T) (hn : T ∉ F) : ∃ e ∉ T, gap T e w < 0 := by
  by_contra! h
  let U := Finset.univ.filter fun e => interp T w e = w e
  have hsub : T ⊆ U := fun e he => Finset.mem_filter.mpr
    ⟨Finset.mem_univ _,interp_on ht he⟩
  have hu : U ∈ F := by
    refine (hF _).mpr ⟨full_mono (tree_iff.mp ht).1 hsub,
      interp T w,interp_affine _ _,fun e => ?_,fun e => by simp [U]⟩
    by_cases he : e ∈ T
    · exact (interp_on ht he).le
    · exact sub_nonneg.mp (h e he)
  have hU := tree_iff.mpr ⟨((hF _).mp hu).1, hmin U hu⟩
  exact hn (tree_minimal hU (tree_iff.mp ht).1 hsub ▸ hu)

/-- Nonvanishing on every tree gap makes all full lower faces simplices. -/
theorem generic_lower (hg : ∀ T : Cell n k, tree T → ∀ e ∉ T, gap T e w ≠ 0)
    (hu : full U) (hl : lowerCell w U) : tree U := by
  obtain ⟨T,hs,ht⟩ := contains_tree hu
  have he : U = T := by
    apply Finset.Subset.antisymm _ hs
    intro e hm
    by_contra hn
    exact hg T ht e hn (((lower_on_tree ht hs hl).2 e).mp hm)
  exact he.symm ▸ ht

end

/-! ## Removing boundary heights -/

noncomputable section
variable {n k : ℕ} {T : Cell n k} {e : Edge n k}

def border (w : Edge n k → ℝ) (e : Edge n k) : ℝ :=
  w (e.1,0) + w (0,e.2) - w (0,0)

theorem affine_border (w : Edge n k → ℝ) : affineValues (border w) :=
  ⟨fun i => w (i,0), fun j => w (0,j) - w (0,0), fun _ => add_sub_assoc _ _ _⟩

def resid (w : Edge n k → ℝ) := w - border w
def normBlock (w : Edge n k → ℝ) (q : Rect n k) := resid w (corner q)
def pad (z : Rect n k → ℝ) (f : Edge n k) : ℝ :=
  Fin.cases 0 (fun i => Fin.cases 0 (fun j => z (i,j)) f.2) f.1

theorem norm_pad (z : Rect n k → ℝ) : normBlock (pad z) = z := by
  funext q
  simp [normBlock, pad, resid, border, corner]

theorem gap_resid (ht : tree T) (w : Edge n k → ℝ) (e : Edge n k) :
    gap T e (resid w) = gap T e w := by
  have h : interp T (resid w) = interp T w - border w := by
    refine affine_agree (tree_iff.mp ht).1 (interp_affine _ _)
      (affine_sub (interp_affine _ _) (affine_border _)) ?_
    intro a ha
    rw [interp_on ht ha, Pi.sub_apply, interp_on ht ha]
    rfl
  unfold gap
  rw [h, Pi.sub_apply]
  simp [resid]

theorem sum_corner (w : Edge n k → ℝ) (d : Edge n k → ℝ) :
    (∑ f, resid w f * d f) = ∑ q, normBlock w q * d (corner q) := by
  have hrow (j) : resid w (0,j) = 0 := by simp [resid,border]
  have hcol (i) : resid w (i,0) = 0 := by simp [resid,border]
  simp [Fintype.sum_prod_type, Fin.sum_univ_succ, hrow, hcol, normBlock, corner]

def coeff (T : Cell n k) (e f : Edge n k) : ℤ :=
  (if f = e then 1 else 0) - (if f ∈ T then cut T f e else 0)

theorem cost_all (T : Cell n k) (e : Edge n k) (w : Edge n k → ℝ) :
    (∑ f, w f * (coeff T e f : ℝ)) = gap T e w := by
  calc
    _ = ∑ f, ((if f = e then w f else 0) -
        (if f ∈ T then w f * (cut T f e : ℝ) else 0)) := by
      refine Finset.sum_congr rfl fun f _ => ?_
      unfold coeff
      split_ifs <;> simp [mul_sub]
    _ = gap T e w := by simp [Finset.sum_sub_distrib, gap, interp]

/-- Removing the two boundary lines leaves precisely nk free coordinates.
Their pairing with the integral cut vector is the interpolation error. -/
theorem cost_move (ht : tree T) (e : Edge n k) (w : Edge n k → ℝ) :
    cost (normBlock w) (move T e) = gap T e w := by
  exact ((sum_corner w (fun a => (coeff T e a : ℝ))).symm.trans
    (cost_all T e (resid w))).trans (gap_resid ht w e)

theorem move_ne (ht : tree T) (he : e ∉ T) : move T e ≠ 0 := by
  let w : Edge n k → ℝ := fun f => if f = e then 1 else 0
  have hz : interp T w e = 0 := by
    refine Finset.sum_eq_zero fun f hf => ?_
    have hn : f ≠ e := fun h => he (h ▸ hf)
    simp [w, hn]
  intro h
  have hh := cost_move ht e w
  simp [h, cost, gap, hz, w] at hh

theorem move_small (he : e ∉ T) (q : Rect n k) : |move T e q| ≤ 1 := by
  by_cases h : corner q = e
  · simp [move, h, he]
  · simp only [move, if_neg h, zero_sub, abs_neg]
    split_ifs
    · unfold cut
      split_ifs <;> norm_num
    · norm_num

theorem mem_tests (r : Rect n k → ℤ) :
    r ∈ tests n k ↔ ∃ T, tree T ∧ ∃ e ∉ T, move T e = r := by
  simp [tests]

theorem test_ne (r : Test n k) : r.val ≠ 0 := by
  obtain ⟨T,ht,e,he,h⟩ := (mem_tests _).mp r.property
  exact h ▸ move_ne ht he

theorem signed_small (b : Orientation n k) (r : Test n k) (q : Rect n k) :
    |signed b r q| ≤ 1 := by
  obtain ⟨T,_,e,he,h⟩ := (mem_tests _).mp r.property
  unfold signed
  split_ifs <;> simpa only [Pi.neg_apply, abs_neg, ← h] using move_small he q

end

/-! ## Realizing the enumerated families -/

noncomputable section
variable {n k : ℕ} {T : Cell n k} {e : Edge n k}
  {b : Orientation n k} {z : Rect n k → ℝ}

def matchesSigns (b : Orientation n k) (z : Rect n k → ℝ) :=
  ∀ r, 0 < cost z (signed b r)

theorem sign_iff (h : matchesSigns b z) (r : Test n k) :
    r ∈ b ↔ 0 < cost z r.val := by
  have hh := h r
  by_cases hr : r ∈ b
  · rw [signed, if_pos hr] at hh
    exact iff_of_true hr hh
  · rw [signed, if_neg hr, cost_neg, neg_pos] at hh
    exact iff_of_false hr hh.not_gt

theorem sign_ne (h : matchesSigns b z) (r : Test n k) : cost z r.val ≠ 0 := by
  have hh := h r
  intro hz
  unfold signed at hh
  split_ifs at hh <;> simp [cost_neg,hz] at hh

def asTest (ht : tree T) (he : e ∉ T) : Test n k :=
  ⟨move T e,(mem_tests _).mpr ⟨T,ht,e,he,rfl⟩⟩

theorem generated_iff (h : matchesSigns b z) :
    T ∈ generated b ↔ tree T ∧ ∀ e ∉ T, 0 < cost z (move T e) := by
  simp only [generated, Finset.mem_filter, Finset.mem_univ, true_and]
  refine and_congr_right fun ht => ?_
  refine forall_congr' fun e => forall_congr' fun he => ?_
  rw [← show asTest ht he ∈ b ↔ 0 < cost z (move T e) from sign_iff h (asTest ht he)]
  constructor
  · intro hm
    obtain ⟨r,hr,heq⟩ := Finset.mem_image.mp hm
    have heq' : r = asTest ht he := Subtype.ext heq
    exact heq' ▸ hr
  · exact fun hm => Finset.mem_image.mpr ⟨asTest ht he,hm,rfl⟩

theorem strict_signs (h : ∀ r : Test n k, cost z r.val ≠ 0) :
    ∃ b, matchesSigns b z := by
  let b := Finset.univ.filter (fun r : Test n k => 0 < cost z r.val)
  refine ⟨b, fun r => ?_⟩
  have he : r ∈ b ↔ 0 < cost z r.val := by simp [b]
  by_cases hr : r ∈ b
  · rw [signed, if_pos hr]
    exact he.mp hr
  · rw [signed, if_neg hr, cost_neg, neg_pos]
    exact lt_of_le_of_ne (le_of_not_gt (mt he.mpr hr)) (h r)

/-- Every regular family survives generic perturbation. -/
theorem regular_mem {F : Family n k} (h : regular F) : F ∈ enumeration n k := by
  obtain ⟨w,hF,hmin⟩ := h
  obtain ⟨z,hz,hp,hn⟩ := perturb (fun r : Test n k => r.val) test_ne (normBlock w)
  obtain ⟨b,hb⟩ := strict_signs hz
  refine Finset.mem_image.mpr ⟨b, Finset.mem_filter.mpr
    ⟨Finset.mem_univ _,weights_acyclic ⟨z,hb⟩⟩, ?_⟩
  ext T
  rw [generated_iff hb]
  constructor
  · rintro ⟨ht,he⟩
    by_contra hm
    obtain ⟨e,het,hg⟩ := missing_tree hF hmin ht hm
    rw [← cost_move ht] at hg
    exact (he e het).not_gt (hn (asTest ht het) hg)
  · intro hm
    obtain ⟨hu,hl⟩ := (hF T).mp hm
    have ht := tree_iff.mpr ⟨hu,hmin T hm⟩
    refine ⟨ht,fun e he => hp (asTest ht he) ?_⟩
    change 0 < cost (normBlock w) (move T e)
    rw [cost_move ht]
    exact (lower_tree ht).mp hl e he

theorem mem_regular {F : Family n k} (hm : F ∈ enumeration n k) : regular F := by
  obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp hm
  obtain ⟨z,hz⟩ := (graph_criterion (signed b) (signed_small b)).mp (Finset.mem_filter.mp hb).2
  have he (T : Cell n k) (ht : tree T) (e : Edge n k) :
      gap T e (pad z) = cost z (move T e) := by rw [← cost_move ht, norm_pad]
  have hn : ∀ T : Cell n k, tree T → ∀ e ∉ T, gap T e (pad z) ≠ 0 := by
    intro T ht e h
    rw [he T ht e]
    exact sign_ne hz (asTest ht h)
  refine ⟨pad z,fun T => ?_, fun T ht => (tree_iff.mp ((generated_iff hz).mp ht).1).2⟩
  rw [generated_iff hz]
  constructor
  · rintro ⟨ht,hg⟩
    refine ⟨(tree_iff.mp ht).1,(lower_tree ht).mpr fun e hm => ?_⟩
    rw [he T ht]
    exact hg e hm
  · rintro ⟨hu,hl⟩
    have ht := generic_lower hn hu hl
    refine ⟨ht,fun e h => ?_⟩
    rw [← he T ht]
    exact (lower_tree ht).mp hl e h

end

/-! ## The counting bound -/

noncomputable section
variable {n k : ℕ}

def patterns (n k : ℕ) :=
  Finset.univ.filter fun b : Orientation n k => acyclic (signed b)

theorem pair_vec (z : Rect n k → ℝ) (r : Test n k) :
    Fintype.linearCombination ℝ z (vec r.val) = cost z r.val := by
  simp only [Fintype.linearCombination_apply, vec, smul_eq_mul, cost, mul_comm]

/-- On a shattered subset, choose an orientation according to signs of
putative dependence coefficients. The dot product would be strictly positive. -/
theorem independent_shattered {S : Finset (Test n k)}
    (h : (patterns n k).Shatters S) :
    LinearIndependent ℝ (fun r : ↥S => vec r.val.val) := by
  apply Fintype.linearIndependent_iff.mpr
  intro g hg i
  by_contra hi
  let t := (Finset.univ.filter fun r : ↥S => 0 < g r).image Subtype.val
  have hs : t ⊆ S := by
    intro a ha
    obtain ⟨r,_,rfl⟩ := Finset.mem_image.mp ha
    exact r.property
  obtain ⟨b,hb,ht⟩ := h hs
  obtain ⟨z,hz⟩ := (graph_criterion (signed b) (signed_small b)).mp (Finset.mem_filter.mp hb).2
  have hb' (r : ↥S) : r.val ∈ b ↔ 0 < g r := by
    have he : r.val ∈ b ↔ r.val ∈ t := by rw [← ht]; simp [r.property]
    rw [he]
    constructor
    · intro hm
      obtain ⟨r',hr',h'⟩ := Finset.mem_image.mp hm
      have hr : r' = r := Subtype.ext h'
      exact hr ▸ (Finset.mem_filter.mp hr').2
    · exact fun hm => Finset.mem_image.mpr ⟨r,Finset.mem_filter.mpr
        ⟨Finset.mem_univ _,hm⟩,rfl⟩
  have hp (r : ↥S) (hr : g r ≠ 0) : 0 < g r * cost z r.val.val := by
    rcases lt_or_gt_of_ne hr with hr | hr
    · have hn := hz r.val
      rw [signed,if_neg (mt (hb' r).mp hr.not_gt),cost_neg,neg_pos] at hn
      exact mul_pos_of_neg_of_neg hr hn
    · exact mul_pos hr ((sign_iff hz r.val).mp ((hb' r).mpr hr))
  have hh : 0 < ∑ r : ↥S, g r * cost z r.val.val := by
    refine Finset.sum_pos' (fun r _ => ?_) ⟨i,Finset.mem_univ _,hp i hi⟩
    by_cases hr : g r = 0
    · simp [hr]
    · exact (hp r hr).le
  have he := congrArg (Fintype.linearCombination ℝ z) hg
  simp only [map_sum, map_smul, pair_vec, smul_eq_mul, map_zero] at he
  exact hh.ne' he

theorem enumeration_card (n k : ℕ) :
    (enumeration n k).card ≤
      ∑ i ∈ Finset.Iic (n*k), (tests n k).card.choose i := by
  have hv : (patterns n k).vcDim ≤ n*k := by
    refine Finset.sup_le fun s hs => ?_
    have h := (independent_shattered (Finset.mem_shatterer.mp hs)).fintype_card_le_finrank
    simpa [Module.finrank_pi, Rect] using h
  calc
    _ ≤ (patterns n k).card := Finset.card_image_le
    _ ≤ (patterns n k).shatterer.card := Finset.card_le_card_shatterer _
    _ ≤ ∑ i ∈ Finset.Iic (patterns n k).vcDim, (Fintype.card (Test n k)).choose i :=
      Finset.card_shatterer_le_sum_vcDim
    _ ≤ _ := by
      rw [show Fintype.card (Test n k) = (tests n k).card from Fintype.card_coe _]
      exact Finset.sum_le_sum_of_subset (Finset.Iic_subset_Iic.mpr hv)

end
end ProductTrees

open ProductTrees

theorem OMA.solution : type_of% @OMA.S_mo_233460.main := by
  intro n k
  exact ⟨fun _ => ⟨regular_mem,mem_regular⟩,enumeration_card n k⟩
