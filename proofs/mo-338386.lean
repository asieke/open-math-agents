import OMAStatements.S_mo_338386

namespace OMA.P338386

open Finsupp

variable {V : Type}

abbrev Ch (V : Type) (n : ℕ) := (Fin (n+1) → V) →₀ ℤ

noncomputable def bdG (n : ℕ) (σ : Fin (n+2) → V) : Ch V n :=
  ∑ i : Fin (n+2), ((-1 : ℤ) ^ (i : ℕ)) • Finsupp.single (σ ∘ i.succAbove) (1 : ℤ)

noncomputable def bdF (n : ℕ) : Ch V (n+1) →ₗ[ℤ] Ch V n :=
  Finsupp.linearCombination ℤ (bdG n)

noncomputable def augF : Ch V 0 →ₗ[ℤ] ℤ := Finsupp.linearCombination ℤ (fun _ => (1:ℤ))

noncomputable def coneF (a : V) (n : ℕ) : Ch V n →ₗ[ℤ] Ch V (n+1) :=
  Finsupp.linearCombination ℤ (fun σ => Finsupp.single (Fin.cons a σ : Fin (n+2) → V) (1:ℤ))

lemma bdF_single (n : ℕ) (σ : Fin (n+2) → V) (c : ℤ) :
    bdF n (single σ c) = c • bdG n σ := by
  simp [bdF]

lemma coneF_single (a : V) (n : ℕ) (σ : Fin (n+1) → V) (c : ℤ) :
    coneF a n (single σ c) = single (Fin.cons a σ : Fin (n+2) → V) c := by
  simp [coneF]

lemma augF_single (σ : Fin 1 → V) (c : ℤ) : augF (single σ c) = c := by
  simp [augF]

lemma val_succAbove {m : ℕ} (p : Fin (m+1)) (i : Fin m) :
    ((p.succAbove i : Fin (m+1)) : ℕ) = if (i : ℕ) < p then (i : ℕ) else (i : ℕ) + 1 := by
  unfold Fin.succAbove
  split_ifs with h1 h2 h2 <;> simp_all [Fin.lt_def]

lemma cons_comp_succ_succAbove (a : V) {n : ℕ} (σ : Fin (n+2) → V) (i : Fin (n+2)) :
    (Fin.cons a σ : Fin (n+3) → V) ∘ (i.succ).succAbove = Fin.cons a (σ ∘ i.succAbove) := by
  funext k
  refine Fin.cases ?_ ?_ k
  · simp
  · intro j; simp

lemma bdG_cons (a : V) (n : ℕ) (σ : Fin (n+2) → V) :
    bdG (n+1) (Fin.cons a σ : Fin (n+3) → V) = single σ 1 - coneF a n (bdG n σ) := by
  rw [bdG, Fin.sum_univ_succ]
  simp only [Fin.val_zero, pow_zero, one_smul, Fin.succAbove_zero, Fin.val_succ, pow_succ,
    cons_comp_succ_succAbove, bdG, map_sum, map_zsmul, coneF_single]
  have : (Fin.cons a σ : Fin (n+3) → V) ∘ Fin.succ = σ := by funext k; simp
  rw [this, sub_eq_add_neg, ← Finset.sum_neg_distrib]
  congr 1
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [mul_neg_one, neg_smul]

lemma bdG_cons0 (a : V) (σ : Fin 1 → V) :
    bdG 0 (Fin.cons a σ : Fin 2 → V) = single σ 1 - single (fun _ => a) 1 := by
  rw [bdG, Fin.sum_univ_two]
  have h1 : (Fin.cons a σ : Fin 2 → V) ∘ (0 : Fin 2).succAbove = σ := by funext k; simp
  have h2 : (Fin.cons a σ : Fin 2 → V) ∘ (1 : Fin 2).succAbove = fun _ => a := by
    funext k; fin_cases k; rfl
  rw [h1, h2]; simp [sub_eq_add_neg]

theorem bd_cone (a : V) (n : ℕ) (x : Ch V (n+1)) :
    bdF (n+1) (coneF a (n+1) x) = x - coneF a n (bdF n x) := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]; abel
  | single σ c => rw [coneF_single, bdF_single, bdF_single, bdG_cons, map_zsmul, smul_sub,
      Finsupp.smul_single, smul_eq_mul, mul_one]

theorem bd_cone0 (a : V) (x : Ch V 0) :
    bdF 0 (coneF a 0 x) = x - augF x • single (fun _ => a) 1 := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy, add_smul]; abel
  | single σ c => rw [coneF_single, bdF_single, bdG_cons0, augF_single, smul_sub,
      Finsupp.smul_single, smul_eq_mul, mul_one]

lemma face_face {n : ℕ} (I : Fin (n+3)) (J : Fin (n+2)) (h : J.castSucc < I) (k : Fin (n+1)) :
    I.succAbove (J.succAbove k) =
      (J.castSucc).succAbove ((I.pred (Fin.ne_zero_of_lt h)).succAbove k) := by
  apply Fin.ext
  simp only [val_succAbove, Fin.val_castSucc, Fin.val_pred]
  rw [Fin.lt_def] at h
  simp only [Fin.val_castSucc] at h
  split_ifs <;> simp_all <;> omega

lemma pair_cancel {n : ℕ} (σ : Fin (n+3) → V) (I : Fin (n+3)) (J : Fin (n+2))
    (h : J.castSucc < I) :
    (((-1:ℤ) ^ (I:ℕ) * (1 * (-1) ^ (J:ℕ))) • single ((σ ∘ I.succAbove) ∘ J.succAbove) (1:ℤ)) +
    (((-1:ℤ) ^ ((J.castSucc : Fin (n+3)) : ℕ) * (1 * (-1) ^ ((I.pred (Fin.ne_zero_of_lt h)) : ℕ))) •
      single ((σ ∘ (J.castSucc).succAbove) ∘ (I.pred (Fin.ne_zero_of_lt h)).succAbove) 1) = 0 := by
  have hf : (σ ∘ (J.castSucc).succAbove) ∘ (I.pred (Fin.ne_zero_of_lt h)).succAbove
      = (σ ∘ I.succAbove) ∘ J.succAbove := funext fun k => by simp [face_face I J h k]
  rw [hf, ← add_smul]
  have hI : (I:ℕ) = ((I.pred (Fin.ne_zero_of_lt h) : Fin _):ℕ) + 1 := by
    rw [Fin.val_pred]; have := Fin.pos_iff_ne_zero.mpr (Fin.ne_zero_of_lt h)
    rw [Fin.lt_def] at this; simp at this; omega
  have : ((-1:ℤ) ^ (I:ℕ) * (1 * (-1) ^ (J:ℕ))) + ((-1:ℤ) ^ ((J.castSucc : Fin (n+3)) : ℕ) *
      (1 * (-1) ^ ((I.pred (Fin.ne_zero_of_lt h)) : ℕ))) = 0 := by
    rw [hI, Fin.val_castSucc]; ring
  rw [this, zero_smul]

theorem bdG_bdG (n : ℕ) (σ : Fin (n+3) → V) : bdF n (bdG (n+1) σ) = 0 := by
  simp only [bdG, map_sum, map_zsmul, bdF_single, Finset.smul_sum, smul_smul]
  rw [← Finset.sum_product']
  refine Finset.sum_involution
    (fun x _ => if h : x.2.castSucc < x.1 then (x.2.castSucc, x.1.pred (Fin.ne_zero_of_lt h))
      else (x.2.succ, x.1.castPred (Fin.ne_last_of_lt (Fin.lt_of_le_of_lt (not_lt.mp h)
        (Fin.castSucc_lt_last x.2))))) ?_ ?_ (fun _ _ => Finset.mem_univ _) ?_
  · rintro ⟨I, J⟩ _
    dsimp only
    split_ifs with h
    · exact pair_cancel σ I J h
    · have h' : (I.castPred (Fin.ne_last_of_lt (Fin.lt_of_le_of_lt (not_lt.mp h)
        (Fin.castSucc_lt_last J)))).castSucc < J.succ := by
        rw [Fin.castSucc_castPred]; rw [not_lt] at h
        exact Fin.lt_of_le_of_lt h (Fin.castSucc_lt_succ (i := J))
      have := pair_cancel σ J.succ _ h'
      simp only [Fin.castSucc_castPred, Fin.pred_succ] at this
      rw [add_comm]; exact this
  · rintro ⟨I, J⟩ _ _
    dsimp only
    split_ifs with h
    · intro he; have := congrArg Prod.fst he; simp only at this
      rw [this] at h; exact lt_irrefl _ h
    · intro he; have := congrArg Prod.fst he; simp only at this
      rw [← this, not_lt] at h; exact absurd h (not_le.mpr (Fin.castSucc_lt_succ (i := J)))
  · rintro ⟨I, J⟩ _
    dsimp only
    split_ifs with h h2 h2
    · exfalso; rw [Fin.lt_def] at h h2; simp [Fin.val_pred] at h h2; omega
    · simp
    · simp
    · exfalso; apply h2; simp only [Fin.castSucc_castPred]; rw [not_lt] at h
      exact Fin.lt_of_le_of_lt h (Fin.castSucc_lt_succ (i := J))

theorem bd_bd (n : ℕ) (x : Ch V (n+2)) : bdF n (bdF (n+1) x) = 0 := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy, add_zero]
  | single σ c => rw [bdF_single, map_zsmul, bdG_bdG, smul_zero]

lemma bdF_single1 (n : ℕ) (σ : Fin (n+2) → V) : bdF n (single σ 1) = bdG n σ := by
  rw [bdF_single, one_smul]

lemma aug_bdG0 (σ : Fin 2 → V) : augF (bdG 0 σ) = 0 := by
  simp [bdG, Fin.sum_univ_two, augF_single]

noncomputable def phi (f0 : V → V) (B : ∀ m : ℕ, (Fin m → V) → V) :
    (n : ℕ) → Ch V n →ₗ[ℤ] Ch V n
  | 0 => Finsupp.linearCombination ℤ (fun σ => single (f0 ∘ σ) 1)
  | n+1 => Finsupp.linearCombination ℤ (fun σ => coneF (B (n+2) σ) n (phi f0 B n (bdG n σ)))

noncomputable def Dh (f0 : V → V) (B A : ∀ m : ℕ, (Fin m → V) → V) :
    (n : ℕ) → Ch V n →ₗ[ℤ] Ch V (n+1)
  | 0 => Finsupp.linearCombination ℤ
      (fun σ => coneF (A 1 σ) 0 (single σ 1 - phi f0 B 0 (single σ 1)))
  | n+1 => Finsupp.linearCombination ℤ (fun σ => coneF (A (n+2) σ) (n+1)
      (single σ 1 - phi f0 B (n+1) (single σ 1) - Dh f0 B A n (bdG n σ)))

variable (f0 : V → V) (B A : ∀ m : ℕ, (Fin m → V) → V)

lemma phi0_single (σ : Fin 1 → V) (c : ℤ) : phi f0 B 0 (single σ c) = single (f0 ∘ σ) c := by
  simp [phi]

lemma phiS_single (n : ℕ) (σ : Fin (n+2) → V) (c : ℤ) :
    phi f0 B (n+1) (single σ c) = c • coneF (B (n+2) σ) n (phi f0 B n (bdG n σ)) := by
  simp [phi]

lemma D0_single (σ : Fin 1 → V) (c : ℤ) :
    Dh f0 B A 0 (single σ c) = c • coneF (A 1 σ) 0 (single σ 1 - phi f0 B 0 (single σ 1)) := by
  simp [Dh]

lemma DS_single (n : ℕ) (σ : Fin (n+2) → V) (c : ℤ) :
    Dh f0 B A (n+1) (single σ c) = c • coneF (A (n+2) σ) (n+1)
      (single σ 1 - phi f0 B (n+1) (single σ 1) - Dh f0 B A n (bdG n σ)) := by
  simp [Dh]

lemma aug_phi0 (x : Ch V 0) : augF (phi f0 B 0 x) = augF x := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | single σ c => rw [phi0_single, augF_single, augF_single]

theorem phi_chain (n : ℕ) (x : Ch V (n+1)) :
    bdF n (phi f0 B (n+1) x) = phi f0 B n (bdF n x) := by
  induction n with
  | zero =>
    induction x using Finsupp.induction_linear with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]
    | single σ c =>
      rw [phiS_single, map_zsmul, bd_cone0, aug_phi0, aug_bdG0, zero_smul, sub_zero,
        bdF_single, map_zsmul]
  | succ m ih =>
    induction x using Finsupp.induction_linear with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]
    | single σ c =>
      rw [phiS_single, map_zsmul, bd_cone, ih, bdG_bdG, map_zero, map_zero, sub_zero,
        bdF_single, map_zsmul]

theorem D_htpy0 (x : Ch V 0) : bdF 0 (Dh f0 B A 0 x) = x - phi f0 B 0 x := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]; abel
  | single σ c =>
    rw [D0_single, map_zsmul, bd_cone0, map_sub, aug_phi0, sub_self, zero_smul, sub_zero,
      smul_sub, ← map_zsmul, Finsupp.smul_single, smul_eq_mul, mul_one]

theorem D_htpy (n : ℕ) (x : Ch V (n+1)) :
    bdF (n+1) (Dh f0 B A (n+1) x) = x - phi f0 B (n+1) x - Dh f0 B A n (bdF n x) := by
  induction n with
  | zero =>
    induction x using Finsupp.induction_linear with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]; abel
    | single σ c =>
      rw [DS_single, map_zsmul, bd_cone]
      simp only [map_sub, D_htpy0, phi_chain, bdF_single1, sub_self, map_zero, sub_zero]
      rw [smul_sub, smul_sub, ← map_zsmul, ← map_zsmul, Finsupp.smul_single, smul_eq_mul,
        mul_one, bdF_single, map_zsmul]
  | succ m ih =>
    induction x using Finsupp.induction_linear with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]; abel
    | single σ c =>
      rw [DS_single, map_zsmul, bd_cone]
      simp only [map_sub, ih, phi_chain, bdF_single1, bdG_bdG, sub_self, map_zero, sub_zero]
      rw [smul_sub, smul_sub, ← map_zsmul, ← map_zsmul, Finsupp.smul_single, smul_eq_mul,
        mul_one, bdF_single, map_zsmul]

end OMA.P338386

namespace OMA.P338386

open Finsupp

lemma jung {d : ℕ} {m : ℕ} (hm : 0 < m) (v : Fin m → EuclideanSpace ℝ (Fin d)) (δ : ℝ)
    (hv : ∀ i j, dist (v i) (v j) ≤ δ) :
    ∃ z ∈ convexHull ℝ (Set.range v), ∀ i, dist z (v i) ≤ 4/5 * δ := by
  have hne : (Finset.univ : Finset (Fin m)).Nonempty := ⟨⟨0, hm⟩, Finset.mem_univ _⟩
  have hFc : Continuous (fun x => Finset.univ.sup' hne (fun i => dist x (v i))) :=
    Continuous.finset_sup'_apply (f := fun i x => dist x (v i)) hne
      (fun i _ => continuous_id.dist continuous_const)
  set F : EuclideanSpace ℝ (Fin d) → ℝ := fun x => Finset.univ.sup' hne (fun i => dist x (v i))
    with hF
  have hHc : IsCompact (convexHull ℝ (Set.range v)) := (Set.finite_range v).isCompact_convexHull ℝ
  have hHne : (convexHull ℝ (Set.range v)).Nonempty :=
    ⟨v ⟨0, hm⟩, subset_convexHull ℝ _ ⟨_, rfl⟩⟩
  obtain ⟨z, hzH, hmin⟩ := hHc.exists_isMinOn hHne hFc.continuousOn
  refine ⟨z, hzH, ?_⟩
  have hle : ∀ x i, dist x (v i) ≤ F x := fun x i => Finset.le_sup' (fun i => dist x (v i)) (Finset.mem_univ i)
  obtain ⟨i1, -, h1⟩ := Finset.exists_mem_eq_sup' hne (fun i => dist z (v i))
  set z' := z + (1/4 : ℝ) • (v i1 - z) with hz'
  have hz'H : z' ∈ convexHull ℝ (Set.range v) :=
    (convex_convexHull ℝ _).add_smul_sub_mem hzH (subset_convexHull ℝ _ ⟨i1, rfl⟩)
      ⟨by norm_num, by norm_num⟩
  have hFz : F z ≤ F z' := hmin hz'H
  obtain ⟨i2, -, h2⟩ := Finset.exists_mem_eq_sup' hne (fun i => dist z' (v i))
  set ρ := F z
  have hρ0 : 0 ≤ ρ := le_trans dist_nonneg (hle z i1)
  have e1 : ‖v i1 - z‖ = ρ := by rw [← dist_eq_norm, dist_comm]; exact h1.symm
  have e2 : ‖v i2 - z‖ ≤ ρ := by rw [← dist_eq_norm, dist_comm]; exact hle z i2
  have e3 : ρ ≤ ‖(1/4 : ℝ) • (v i1 - z) - (v i2 - z)‖ := by
    have : dist z' (v i2) = ‖(1/4 : ℝ) • (v i1 - z) - (v i2 - z)‖ := by
      rw [dist_eq_norm, hz']; congr 1; abel
    rw [← this, ← h2]; exact hFz
  have e4 : ‖(v i1 - z) - (v i2 - z)‖ ≤ δ := by
    rw [sub_sub_sub_cancel_right, ← dist_eq_norm]; exact hv i1 i2
  set A1 := v i1 - z
  set A2 := v i2 - z
  have s3 : ρ ^ 2 ≤ ‖(1/4 : ℝ) • A1 - A2‖ ^ 2 := pow_le_pow_left₀ hρ0 e3 2
  have s4 : ‖A1 - A2‖ ^ 2 ≤ δ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) e4 2
  have s2 : ‖A2‖ ^ 2 ≤ ρ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) e2 2
  rw [norm_sub_sq_real] at s3 s4
  rw [norm_smul, inner_smul_left, e1] at s3
  rw [e1] at s4
  norm_num at s3
  have hδ0 : 0 ≤ δ := le_trans dist_nonneg (hv i1 i1)
  have key : ρ ^ 2 ≤ (4/5 * δ) ^ 2 := by nlinarith
  have hρ : ρ ≤ 4/5 * δ := by
    nlinarith
  intro i
  exact le_trans (hle z i) hρ


section Supp
variable {V : Type}

def SuppIn {n : ℕ} (P : (Fin (n+1) → V) → Prop) (x : Ch V n) : Prop := ∀ σ ∈ x.support, P σ

variable {n : ℕ} {P Q : (Fin (n+1) → V) → Prop}

lemma SuppIn.zero : SuppIn P (0 : Ch V n) := by intro σ h; simp at h

lemma SuppIn.add {x y : Ch V n} (hx : SuppIn P x) (hy : SuppIn P y) : SuppIn P (x + y) := by
  classical
  intro σ h
  rcases Finset.mem_union.mp (Finsupp.support_add h) with h | h
  exacts [hx σ h, hy σ h]

lemma SuppIn.smul (c : ℤ) {x : Ch V n} (hx : SuppIn P x) : SuppIn P (c • x) :=
  fun σ h => hx σ (Finsupp.support_smul h)

lemma SuppIn.neg {x : Ch V n} (hx : SuppIn P x) : SuppIn P (-x) := by
  intro σ h; rw [Finsupp.support_neg] at h; exact hx σ h

lemma SuppIn.sub {x y : Ch V n} (hx : SuppIn P x) (hy : SuppIn P y) : SuppIn P (x - y) := by
  rw [sub_eq_add_neg]; exact hx.add hy.neg

lemma SuppIn.sum {ι : Type} (s : Finset ι) (f : ι → Ch V n) (h : ∀ i ∈ s, SuppIn P (f i)) :
    SuppIn P (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (SuppIn.zero (P := P))
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (h a (by simp)).add (ih (fun i hi => h i (by simp [hi])))

lemma SuppIn.sgl {σ : Fin (n+1) → V} (hσ : P σ) (c : ℤ) : SuppIn P (single σ c) := by
  intro τ h
  have := Finsupp.support_single_subset h
  simp at this; rw [this]; exact hσ

lemma SuppIn.mono (hPQ : ∀ σ, P σ → Q σ) {x : Ch V n} (hx : SuppIn P x) : SuppIn Q x :=
  fun σ h => hPQ σ (hx σ h)

lemma SuppIn.cone {a : V} {x : Ch V n} {Q : (Fin (n+2) → V) → Prop} (hx : SuppIn P x)
    (h : ∀ σ, P σ → Q (Fin.cons a σ)) : SuppIn Q (coneF a n x) := by
  rw [coneF, Finsupp.linearCombination_apply, Finsupp.sum]
  exact SuppIn.sum _ _ (fun σ hσ => (SuppIn.sgl (h σ (hx σ hσ)) 1).smul _)

lemma SuppIn.linear {m : ℕ} {Q : (Fin (m+1) → V) → Prop} (L : Ch V n →ₗ[ℤ] Ch V m) (x : Ch V n)
    (h : ∀ σ ∈ x.support, SuppIn Q (L (single σ 1))) : SuppIn Q (L x) := by
  have : L x = ∑ σ ∈ x.support, x σ • L (single σ 1) := by
    conv_lhs => rw [← Finsupp.sum_single x]
    rw [Finsupp.sum, map_sum]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [← map_zsmul, Finsupp.smul_single_one]
  rw [this]
  exact SuppIn.sum _ _ (fun σ hσ => (h σ hσ).smul _)

end Supp

abbrev Eu (d : ℕ) := EuclideanSpace ℝ (Fin d)

section Geo
variable {d : ℕ} {K : Set (Eu d)}

def Pw (δ : ℝ) {m : ℕ} (σ : Fin m → K) : Prop := ∀ i j, dist (σ i : Eu d) (σ j) ≤ δ

def Hu {m : ℕ} (σ : Fin m → K) : Set (Eu d) := convexHull ℝ (Set.range (fun i => (σ i : Eu d)))

lemma pw_cons {δ : ℝ} (hδ : 0 ≤ δ) {m : ℕ} {a : K} {τ : Fin m → K} (hτ : Pw δ τ)
    (ha : ∀ j, dist (a : Eu d) (τ j) ≤ δ) : Pw δ (Fin.cons a τ : Fin (m+1) → K) := by
  intro i j
  refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j <;>
    simp only [Fin.cons_zero, Fin.cons_succ]
  · simpa using hδ
  · exact ha j
  · rw [dist_comm]; exact ha i
  · exact hτ i j

lemma pw_comp {δ : ℝ} {m k : ℕ} {σ : Fin m → K} (h : Pw δ σ) (f : Fin k → Fin m) :
    Pw δ (σ ∘ f) := fun i j => h (f i) (f j)

lemma hull_comp {m k : ℕ} (σ : Fin m → K) (f : Fin k → Fin m) : Hu (σ ∘ f) ⊆ Hu σ :=
  convexHull_mono (by rintro _ ⟨i, rfl⟩; exact ⟨f i, rfl⟩)

lemma hull_ball {m : ℕ} {σ : Fin m → K} {c : Eu d} {r : ℝ} (h : ∀ i, dist (σ i : Eu d) c ≤ r) :
    Hu σ ⊆ Metric.closedBall c r :=
  convexHull_min (by rintro _ ⟨i, rfl⟩; exact Metric.mem_closedBall.mpr (h i))
    (convex_closedBall c r)

lemma mem_hull {m : ℕ} (σ : Fin m → K) (i : Fin m) : (σ i : Eu d) ∈ Hu σ :=
  subset_convexHull ℝ _ ⟨i, rfl⟩

structure Setup (d : ℕ) (K : Set (Eu d)) where
  δ : ℝ
  η : ℝ
  R : ℝ
  p : Eu d
  g : Eu d → Eu d
  snap : Eu d → K
  zc : ∀ m : ℕ, (Fin m → K) → Eu d
  hδ : 2 + η + 4/5 * δ ≤ δ
  hη : 0 ≤ η
  hsnap : ∀ x, dist (snap x : Eu d) x ≤ 1
  hg : ∀ x y, dist (g x) (g y) ≤ dist x y
  hgη : ∀ x ∈ Metric.closedBall p R, dist (g x) x ≤ η
  hz : ∀ (m : ℕ) (σ : Fin m → K), 0 < m → Pw δ σ →
    zc m σ ∈ Hu σ ∧ ∀ i, dist (zc m σ) (σ i) ≤ 4/5 * δ

namespace Setup
variable (S : Setup d K)

def f0 : K → K := fun v => S.snap (S.g v)
def B : ∀ m : ℕ, (Fin m → K) → K := fun m σ => S.snap (S.g (S.zc m σ))
def A : ∀ m : ℕ, (Fin m → K) → K := fun m σ => S.snap (S.zc m σ)

def PhiP {m n : ℕ} (σ : Fin m → K) (τ : Fin (n+1) → K) : Prop :=
  Pw S.δ τ ∧ ∀ i, ∃ x ∈ Hu σ, dist (τ i : Eu d) (S.g x) ≤ 1

def DP {m n : ℕ} (σ : Fin m → K) (τ : Fin (n+1) → K) : Prop :=
  Pw S.δ τ ∧ ∀ i, ∃ x ∈ Hu σ, dist (τ i : Eu d) x ≤ 1 + S.η

def InB {m : ℕ} (σ : Fin m → K) : Prop := ∀ i, (σ i : Eu d) ∈ Metric.closedBall S.p S.R

lemma δ_nonneg : 0 ≤ S.δ := by have := S.hδ; have := S.hη; linarith

lemma z_close {m : ℕ} (σ : Fin m → K) (hm : 0 < m) (hσ : Pw S.δ σ) :
    S.zc m σ ∈ Hu σ ∧ ∀ x ∈ Hu σ, dist (S.zc m σ) x ≤ 4/5 * S.δ := by
  obtain ⟨h1, h2⟩ := S.hz m σ hm hσ
  refine ⟨h1, fun x hx => ?_⟩
  have := hull_ball (c := S.zc m σ) (r := 4/5 * S.δ) (σ := σ) (fun i => by rw [dist_comm]; exact h2 i) hx
  rw [Metric.mem_closedBall, dist_comm] at this; exact this

lemma phi_ok (n : ℕ) : ∀ (σ : Fin (n+1) → K), Pw S.δ σ →
    SuppIn (S.PhiP σ) (phi S.f0 S.B n (single σ 1)) := by
  induction n with
  | zero =>
    intro σ hσ
    rw [phi0_single]
    refine SuppIn.sgl ⟨fun i j => ?_, fun i => ⟨σ i, mem_hull σ i, S.hsnap _⟩⟩ 1
    rw [show i = j from Fin.ext (by have := i.2; have := j.2; omega), dist_self]; exact S.δ_nonneg
  | succ n ih =>
    intro σ hσ
    rw [phiS_single, one_smul]
    obtain ⟨hzH, hzc⟩ := S.z_close σ (by omega) hσ
    refine SuppIn.cone (P := S.PhiP σ) ?_ ?_
    · rw [bdG, map_sum]
      refine SuppIn.sum _ _ (fun i _ => ?_)
      rw [map_zsmul]
      refine SuppIn.smul _ ((ih _ (pw_comp hσ _)).mono ?_)
      rintro τ ⟨h1, h2⟩
      exact ⟨h1, fun k => let ⟨x, hx, hd⟩ := h2 k; ⟨x, hull_comp σ _ hx, hd⟩⟩
    · rintro τ ⟨h1, h2⟩
      refine ⟨pw_cons S.δ_nonneg h1 (fun j => ?_), fun i => ?_⟩
      · obtain ⟨x, hx, hd⟩ := h2 j
        have e1 := S.hsnap (S.g (S.zc (n+2) σ))
        have e2 := S.hg (S.zc (n+2) σ) x
        have e3 := hzc x hx
        have := S.hη; have := S.hδ
        calc dist ((S.B (n+2) σ : K) : Eu d) (τ j)
            ≤ dist ((S.B (n+2) σ : K) : Eu d) (S.g (S.zc (n+2) σ)) +
              dist (S.g (S.zc (n+2) σ)) (S.g x) + dist (S.g x) (τ j) := dist_triangle4 _ _ _ _
          _ ≤ S.δ := by rw [dist_comm (S.g x)]; unfold B; linarith
      · refine Fin.cases ?_ (fun k => ?_) i
        · exact ⟨_, hzH, by simp only [Fin.cons_zero]; exact S.hsnap _⟩
        · simpa only [Fin.cons_succ] using h2 k

lemma phiP_DP {m n : ℕ} (σ : Fin m → K) (hb : S.InB σ) (τ : Fin (n+1) → K)
    (h : S.PhiP σ τ) : S.DP σ τ := by
  refine ⟨h.1, fun i => ?_⟩
  obtain ⟨x, hx, hd⟩ := h.2 i
  refine ⟨x, hx, ?_⟩
  have hxb : x ∈ Metric.closedBall S.p S.R :=
    hull_ball (fun i => Metric.mem_closedBall.mp (hb i)) hx
  have := S.hgη x hxb
  linarith [dist_triangle (τ i : Eu d) (S.g x) x]

lemma D_cone (n : ℕ) (σ : Fin (n+1) → K) (hσ : Pw S.δ σ) (y : Ch K n)
    (hy : SuppIn (S.DP σ) y) : SuppIn (S.DP σ) (coneF (S.A (n+1) σ) n y) := by
  obtain ⟨hzH, hzc⟩ := S.z_close σ (by omega) hσ
  refine SuppIn.cone hy ?_
  rintro τ ⟨h1, h2⟩
  refine ⟨pw_cons S.δ_nonneg h1 (fun j => ?_), fun i => ?_⟩
  · obtain ⟨x, hx, hd⟩ := h2 j
    have e1 := S.hsnap (S.zc (n+1) σ)
    have e3 := hzc x hx
    have := S.hη; have := S.hδ
    calc dist ((S.A (n+1) σ : K) : Eu d) (τ j)
        ≤ dist ((S.A (n+1) σ : K) : Eu d) (S.zc (n+1) σ) +
          dist (S.zc (n+1) σ) x + dist x (τ j) := dist_triangle4 _ _ _ _
      _ ≤ S.δ := by rw [dist_comm x]; unfold A; linarith
  · refine Fin.cases ?_ (fun k => ?_) i
    · exact ⟨_, hzH, by simp only [Fin.cons_zero, A]; linarith [S.hsnap (S.zc (n+1) σ), S.hη]⟩
    · simpa only [Fin.cons_succ] using h2 k

lemma D_ok (n : ℕ) : ∀ (σ : Fin (n+1) → K), Pw S.δ σ → S.InB σ →
    SuppIn (S.DP σ) (Dh S.f0 S.B S.A n (single σ 1)) := by
  have hsg : ∀ {n : ℕ} (σ : Fin (n+1) → K), Pw S.δ σ → SuppIn (S.DP σ) (single σ 1) :=
    fun σ hσ => SuppIn.sgl ⟨hσ, fun i => ⟨σ i, mem_hull σ i, by
      rw [dist_self]; linarith [S.hη]⟩⟩ 1
  induction n with
  | zero =>
    intro σ hσ hb
    rw [D0_single, one_smul]
    exact S.D_cone 0 σ hσ _ ((hsg σ hσ).sub ((S.phi_ok 0 σ hσ).mono (S.phiP_DP σ hb)))
  | succ n ih =>
    intro σ hσ hb
    rw [DS_single, one_smul]
    refine S.D_cone (n+1) σ hσ _
      (((hsg σ hσ).sub ((S.phi_ok (n+1) σ hσ).mono (S.phiP_DP σ hb))).sub ?_)
    rw [bdG, map_sum]
    refine SuppIn.sum _ _ (fun i _ => ?_)
    rw [map_zsmul]
    refine SuppIn.smul _ ((ih _ (pw_comp hσ _) (fun k => hb _)).mono ?_)
    rintro τ ⟨h1, h2⟩
    exact ⟨h1, fun k => let ⟨x, hx, hd⟩ := h2 k; ⟨x, hull_comp σ _ hx, hd⟩⟩

lemma step_ok (n : ℕ) (R' : ℝ) (hgp : ∀ x ∈ Metric.closedBall S.p S.R, dist (S.g x) S.p ≤ R')
    (z : Ch K n) (hz : SuppIn (fun σ => Pw S.δ σ ∧ S.InB σ) z) :
    SuppIn (fun τ => Pw S.δ τ ∧ ∀ i, dist (τ i : Eu d) S.p ≤ 1 + R') (phi S.f0 S.B n z) ∧
    SuppIn (Pw S.δ) (Dh S.f0 S.B S.A n z) := by
  constructor
  · refine SuppIn.linear _ z (fun σ hσ => (S.phi_ok n σ (hz σ hσ).1).mono ?_)
    rintro τ ⟨h1, h2⟩
    refine ⟨h1, fun i => ?_⟩
    obtain ⟨x, hx, hd⟩ := h2 i
    have hxb : x ∈ Metric.closedBall S.p S.R :=
      hull_ball (fun i => Metric.mem_closedBall.mp ((hz σ hσ).2 i)) hx
    linarith [dist_triangle (τ i : Eu d) (S.g x) S.p, hgp x hxb]
  · exact SuppIn.linear _ z (fun σ hσ => (S.D_ok n σ (hz σ hσ).1 (hz σ hσ).2).mono
      (fun τ h => h.1))

end Setup

def IsCyc {V : Type} : (n : ℕ) → Ch V n → Prop
  | 0, z => augF z = 0
  | m+1, z => bdF m z = 0

noncomputable def zcOf (δ : ℝ) : ∀ m : ℕ, (Fin m → K) → Eu d := fun _ σ => by
  classical
  exact if h : ∃ z ∈ Hu σ, ∀ i, dist z (σ i : Eu d) ≤ 4/5 * δ then h.choose else 0

lemma zcOf_spec (δ : ℝ) (m : ℕ) (σ : Fin m → K) (hm : 0 < m) (hσ : Pw δ σ) :
    zcOf δ m σ ∈ Hu σ ∧ ∀ i, dist (zcOf δ m σ) (σ i) ≤ 4/5 * δ := by
  have h : ∃ z ∈ Hu σ, ∀ i, dist z (σ i : Eu d) ≤ 4/5 * δ := jung hm (fun i => (σ i : Eu d)) δ hσ
  rw [zcOf, dif_pos h]; exact h.choose_spec

theorem fill (δ : ℝ) (hδ : 20 ≤ δ) (p : K) (snap : Eu d → K)
    (hsnap : ∀ x, dist (snap x : Eu d) x ≤ 1) :
    ∀ N : ℕ, ∀ n (z : Ch K n), SuppIn (fun σ => Pw δ σ ∧ ∀ i, dist (σ i : Eu d) p ≤ δ + N) z →
      IsCyc n z → ∃ w : Ch K (n+1), SuppIn (Pw δ) w ∧ bdF n w = z := by
  intro N
  induction N with
  | zero =>
    intro n z hz hc
    refine ⟨coneF p n z, SuppIn.cone hz (fun σ hσ => pw_cons (by linarith) hσ.1
      (fun j => by rw [dist_comm]; simpa using hσ.2 j)), ?_⟩
    cases n with
    | zero => rw [bd_cone0]; simp only [IsCyc] at hc; rw [hc, zero_smul, sub_zero]
    | succ m => rw [bd_cone]; simp only [IsCyc] at hc; rw [hc, map_zero, sub_zero]
  | succ N ih =>
    intro n z hz hc
    have hN : (0 : ℝ) ≤ N := N.cast_nonneg
    set R : ℝ := δ + ((N + 1 : ℕ) : ℝ) with hR
    have hR' : R = δ + N + 1 := by rw [hR]; push_cast; ring
    have hRpos : 20 ≤ R := by linarith
    set t : ℝ := 1 - 2 / R with ht
    have h2R : 2 / R ≤ 1 := by rw [div_le_one (by linarith)]; linarith
    have h2R0 : 0 ≤ 2 / R := by positivity
    have ht0 : 0 ≤ t := by linarith
    have ht1 : t ≤ 1 := by linarith
    set g : Eu d → Eu d := fun x => (p : Eu d) + t • (x - p) with hg
    have hgL : ∀ x y, dist (g x) (g y) ≤ dist x y := by
      intro x y
      rw [dist_eq_norm, dist_eq_norm, hg]
      simp only
      rw [show (p : Eu d) + t • (x - p) - ((p : Eu d) + t • (y - p)) = t • (x - y) by
        rw [smul_sub, smul_sub, smul_sub]; abel, norm_smul, Real.norm_of_nonneg ht0]
      exact mul_le_of_le_one_left (norm_nonneg _) ht1
    have hgη : ∀ x ∈ Metric.closedBall (p : Eu d) R, dist (g x) x ≤ 2 := by
      intro x hx
      rw [Metric.mem_closedBall, dist_eq_norm] at hx
      rw [dist_eq_norm, hg]
      simp only
      rw [show (p : Eu d) + t • (x - p) - x = (-(2 / R)) • (x - p) by
        rw [ht, sub_smul, one_smul, neg_smul, sub_eq_add_neg]; abel, norm_smul, norm_neg,
        Real.norm_of_nonneg h2R0]
      calc 2 / R * ‖x - p‖ ≤ 2 / R * R := mul_le_mul_of_nonneg_left hx h2R0
        _ = 2 := by field_simp
    have hgp : ∀ x ∈ Metric.closedBall (p : Eu d) R, dist (g x) p ≤ R - 2 := by
      intro x hx
      rw [Metric.mem_closedBall, dist_eq_norm] at hx
      rw [dist_eq_norm, hg]
      simp only
      rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht0]
      calc t * ‖x - p‖ ≤ t * R := mul_le_mul_of_nonneg_left hx ht0
        _ = R - 2 := by rw [ht, sub_mul, one_mul]; field_simp
    let S : Setup d K := {
      δ := δ, η := 2, R := R, p := p, g := g, snap := snap, zc := zcOf δ,
      hδ := by linarith, hη := by norm_num, hsnap := hsnap,
      hg := hgL, hgη := hgη, hz := fun m σ hm hσ => zcOf_spec δ m σ hm hσ }
    have hz' : SuppIn (fun σ => Pw S.δ σ ∧ S.InB σ) z :=
      hz.mono (fun σ h => ⟨h.1, fun i => Metric.mem_closedBall.mpr (by
        have := h.2 i; show dist _ _ ≤ R; rw [hR]; exact this)⟩)
    obtain ⟨h1, h2⟩ := S.step_ok n (R - 2) hgp z hz'
    have h1' : SuppIn (fun σ => Pw δ σ ∧ ∀ i, dist (σ i : Eu d) p ≤ δ + N)
        (phi S.f0 S.B n z) :=
      h1.mono (fun τ h => ⟨h.1, fun i => by have := h.2 i; linarith⟩)
    cases n with
    | zero =>
      have hc' : IsCyc 0 (phi S.f0 S.B 0 z) := by
        simp only [IsCyc] at hc ⊢; rw [aug_phi0, hc]
      obtain ⟨w, hw, hbw⟩ := ih 0 _ h1' hc'
      refine ⟨w + Dh S.f0 S.B S.A 0 z, hw.add h2, ?_⟩
      rw [map_add, hbw, D_htpy0]; abel
    | succ m =>
      have hc' : IsCyc (m+1) (phi S.f0 S.B (m+1) z) := by
        simp only [IsCyc] at hc ⊢; rw [phi_chain, hc, map_zero]
      obtain ⟨w, hw, hbw⟩ := ih (m+1) _ h1' hc'
      refine ⟨w + Dh S.f0 S.B S.A (m+1) z, hw.add h2, ?_⟩
      rw [map_add, hbw, D_htpy, hc, map_zero]; abel

end Geo

section Transfer
open OMA.S_mo_338386
variable {d : ℕ} {K : Set (Eu d)} {δ : ℝ}

def valS (n : ℕ) : Simp K δ n → (Fin (n+1) → K) := fun σ => σ.1

lemma valS_inj (n : ℕ) : Function.Injective (valS (K := K) (δ := δ) n) :=
  fun _ _ h => Subtype.ext h

noncomputable def ιc (n : ℕ) (c : Simp K δ n →₀ ℤ) : Ch K n := Finsupp.mapDomain (valS n) c

lemma ι_bd (n : ℕ) (c : Simp K δ (n+1) →₀ ℤ) : ιc n (bd K δ n c) = bdF n (ιc (n+1) c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp [ιc, bd]
  | add x y hx hy =>
    have : bd K δ n (x + y) = bd K δ n x + bd K δ n y := by
      unfold bd
      exact Finsupp.sum_add_index' (fun _ => zero_smul _ _) (fun _ _ _ => add_smul _ _ _)
    rw [this]
    simp only [ιc, Finsupp.mapDomain_add, map_add] at hx hy ⊢
    rw [hx, hy]
  | single σ a =>
    unfold bd
    rw [Finsupp.sum_single_index (by simp)]
    simp only [ιc, Finsupp.mapDomain_single, bdF_single, Finsupp.mapDomain_smul,
      Finsupp.mapDomain_finsetSum, bdG]
    rfl

lemma ι_aug (c : Simp K δ 0 →₀ ℤ) : augF (ιc 0 c) = aug K δ c := by
  induction c using Finsupp.induction_linear with
  | zero => simp [ιc, aug]
  | add x y hx hy =>
    have : aug K δ (x + y) = aug K δ x + aug K δ y := by
      unfold aug
      exact Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)
    rw [this]
    simp only [ιc, Finsupp.mapDomain_add, map_add] at hx hy ⊢
    rw [hx, hy]
  | single σ a =>
    unfold aug
    rw [Finsupp.sum_single_index rfl]
    simp only [ιc, Finsupp.mapDomain_single, augF_single]

lemma ι_valid (n : ℕ) (c : Simp K δ n →₀ ℤ) : SuppIn (Pw δ) (ιc n c) := by
  classical
  intro σ hσ
  have := Finsupp.mapDomain_support hσ
  obtain ⟨τ, -, rfl⟩ := Finset.mem_image.mp this
  exact τ.2

lemma ι_pull (n : ℕ) (w : Ch K n) (hw : SuppIn (Pw δ) w) :
    ∃ w' : Simp K δ n →₀ ℤ, ιc n w' = w := by
  refine ⟨Finsupp.comapDomain (valS n) w ((valS_inj n).injOn), ?_⟩
  ext σ
  by_cases h : Pw δ σ
  · exact (Finsupp.mapDomain_apply (valS_inj (K := K) (δ := δ) n) _ ⟨σ, h⟩).trans
      (Finsupp.comapDomain_apply _ _ _ _)
  · rw [ιc, Finsupp.mapDomain_of_notMem_range]
    · by_contra hne
      exact h (hw σ (Finsupp.mem_support_iff.mpr (Ne.symm hne)))
    · rintro ⟨τ, rfl⟩; exact h τ.2

lemma bound_exists (p : K) (hδ : 0 ≤ δ) {n : ℕ} (x : Ch K n) (hx : SuppIn (Pw δ) x) :
    ∃ N : ℕ, SuppIn (fun σ => Pw δ σ ∧ ∀ i, dist (σ i : Eu d) p ≤ δ + N) x := by
  refine ⟨⌈∑ σ ∈ x.support, ∑ i, dist (σ i : Eu d) p⌉₊, fun σ hσ => ⟨hx σ hσ, fun i => ?_⟩⟩
  have h1 : dist (σ i : Eu d) p ≤ ∑ i, dist (σ i : Eu d) p :=
    Finset.single_le_sum (f := fun i => dist (σ i : Eu d) p) (fun _ _ => dist_nonneg)
      (Finset.mem_univ i)
  have h2 : ∑ i, dist (σ i : Eu d) p ≤ ∑ σ ∈ x.support, ∑ i, dist (σ i : Eu d) p :=
    Finset.single_le_sum (f := fun σ : Fin (n+1) → K => ∑ i, dist (σ i : Eu d) p)
      (fun _ _ => Finset.sum_nonneg (fun _ _ => dist_nonneg)) hσ
  have h3 := Nat.le_ceil (∑ σ ∈ x.support, ∑ i, dist (σ i : Eu d) p)
  linarith

end Transfer

theorem mainThm :
    ∀ (d : ℕ) (K : Set (EuclideanSpace ℝ (Fin d))),
      K.Countable → K.Infinite →
      (∀ x : EuclideanSpace ℝ (Fin d), ∃ y ∈ K, dist x y ≤ 1) →
      (∃ r : ℝ, 0 < r ∧ ∀ x ∈ K, ∀ y ∈ K, x ≠ y → r ≤ dist x y) →
      ∃ δ₀ : ℝ, ∀ δ : ℝ, δ₀ ≤ δ →
        (∀ c : OMA.S_mo_338386.Simp K δ 0 →₀ ℤ, OMA.S_mo_338386.aug K δ c = 0 →
          ∃ b : OMA.S_mo_338386.Simp K δ 1 →₀ ℤ, OMA.S_mo_338386.bd K δ 0 b = c) ∧
        (∀ n : ℕ, ∀ c : OMA.S_mo_338386.Simp K δ (n + 1) →₀ ℤ, OMA.S_mo_338386.bd K δ n c = 0 →
          ∃ b : OMA.S_mo_338386.Simp K δ (n + 2) →₀ ℤ, OMA.S_mo_338386.bd K δ (n + 1) b = c) := by
  intro d K _ _ hd _
  choose snapF hsnapK hsnapD using hd
  let snap : Eu d → K := fun x => ⟨snapF x, hsnapK x⟩
  have hsnap : ∀ x, dist (snap x : Eu d) x ≤ 1 := fun x => by
    rw [dist_comm]; exact hsnapD x
  let p : K := snap 0
  refine ⟨20, fun δ hδ => ⟨?_, ?_⟩⟩
  · intro c hc
    have hv := ι_valid (K := K) (δ := δ) 0 c
    obtain ⟨N, hN⟩ := bound_exists p (by linarith) _ hv
    have hcyc : IsCyc 0 (ιc 0 c) := by simp only [IsCyc]; rw [ι_aug, hc]
    obtain ⟨w, hw, hbw⟩ := fill δ hδ p snap hsnap N 0 _ hN hcyc
    obtain ⟨w', rfl⟩ := ι_pull (δ := δ) 1 w hw
    refine ⟨w', Finsupp.mapDomain_injective (valS_inj 0) ?_⟩
    change ιc 0 _ = ιc 0 c
    rw [ι_bd, hbw]
  · intro n c hc
    have hv := ι_valid (K := K) (δ := δ) (n+1) c
    obtain ⟨N, hN⟩ := bound_exists p (by linarith) _ hv
    have hcyc : IsCyc (n+1) (ιc (n+1) c) := by
      simp only [IsCyc]; rw [← ι_bd, hc]; simp [ιc]
    obtain ⟨w, hw, hbw⟩ := fill δ hδ p snap hsnap N (n+1) _ hN hcyc
    obtain ⟨w', rfl⟩ := ι_pull (δ := δ) (n+2) w hw
    refine ⟨w', Finsupp.mapDomain_injective (valS_inj (n+1)) ?_⟩
    change ιc (n+1) _ = ιc (n+1) c
    rw [ι_bd, hbw]

end OMA.P338386

theorem OMA.solution : type_of% @OMA.S_mo_338386.main := by
  exact OMA.P338386.mainThm
