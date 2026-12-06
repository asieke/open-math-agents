import OMAStatements.S_mo_300386

namespace MO300386

open LieAlgebra Module

section PartA

variable {L : Type*} [LieRing L] [LieAlgebra ℂ L] [Module.Finite ℂ L]

/-- For a regular element, the Engel subalgebra is a Cartan subalgebra. -/
lemma engel_cartan_of_regular (x : L) (hx : LieAlgebra.IsRegular ℂ x) :
    (LieSubalgebra.engel ℂ x).IsCartanSubalgebra := by
  have h : (finrank ℂ L : Cardinal) ≤ Cardinal.mk ℂ :=
    Cardinal.natCast_le_aleph0.trans <| Cardinal.infinite_iff.mp inferInstance
  refine ⟨?_, LieSubalgebra.normalizer_engel _ _⟩
  apply LieSubalgebra.isNilpotent_of_forall_le_engel
  intro y hy
  set Ex : {LieSubalgebra.engel ℂ z | z ∈ LieSubalgebra.engel ℂ x} :=
    ⟨LieSubalgebra.engel ℂ x, x, LieSubalgebra.self_mem_engel _ _, rfl⟩
  suffices IsBot Ex from @this ⟨LieSubalgebra.engel ℂ y, y, hy, rfl⟩
  apply engel_isBot_of_isMin h (LieSubalgebra.engel ℂ x) Ex le_rfl
  rintro ⟨_, y, hy, rfl⟩ hyx
  suffices finrank ℂ (LieSubalgebra.engel ℂ x) ≤ finrank ℂ (LieSubalgebra.engel ℂ y) by
    suffices LieSubalgebra.engel ℂ y = LieSubalgebra.engel ℂ x from this.ge
    apply LieSubalgebra.toSubmodule_injective
    exact Submodule.eq_of_le_of_finrank_le hyx this
  rw [(isRegular_iff_finrank_engel_eq_rank ℂ x).mp hx]
  apply rank_le_finrank_engel

lemma rank_le_ker_of_regular [IsSemisimple ℂ L] (y : L) (hy : LieAlgebra.IsRegular ℂ y) :
    LieAlgebra.rank ℂ L ≤ finrank ℂ (LinearMap.ker (ad ℂ L y)) := by
  have := engel_cartan_of_regular y hy
  have : IsLieAbelian (LieSubalgebra.engel ℂ y) := inferInstance
  rw [← (isRegular_iff_finrank_engel_eq_rank ℂ y).mp hy]
  have hle : (LieSubalgebra.engel ℂ y).toSubmodule ≤ LinearMap.ker (ad ℂ L y) := by
    intro w hw
    have h1 : ⁅(⟨y, LieSubalgebra.self_mem_engel ℂ y⟩ : LieSubalgebra.engel ℂ y),
        (⟨w, hw⟩ : LieSubalgebra.engel ℂ y)⁆ = 0 := trivial_lie_zero _ _ _ _
    have h2 := congrArg Subtype.val h1
    simpa using h2
  exact Submodule.finrank_mono hle

/-- A linear-algebra semicontinuity statement: along a line `t • A + B`, the rank is
generically at least the rank of `A`. -/
lemma exists_finrank_range_le {V : Type*} [AddCommGroup V] [Module ℂ V] [Module.Finite ℂ V]
    (A B : Module.End ℂ V) (S : Set ℂ) (hS : S.Finite) :
    ∃ t : ℂ, t ∉ S ∧ finrank ℂ (LinearMap.range A) ≤ finrank ℂ (LinearMap.range (t • A + B)) := by
  obtain ⟨s, hs⟩ := LinearMap.exists_rightInverse_of_surjective A.rangeRestrict
    (LinearMap.range_rangeRestrict A)
  obtain ⟨p, hp⟩ := LinearMap.exists_leftInverse_of_injective (LinearMap.range A).subtype
    (by simp)
  set C : Module.End ℂ (LinearMap.range A) := p ∘ₗ B ∘ₗ s with hC
  have hfin : {t : ℂ | C.HasEigenvalue (-t)}.Finite :=
    (Module.End.finite_hasEigenvalue C).preimage (neg_injective.injOn)
  obtain ⟨t, ht⟩ := (hS.union hfin).exists_notMem
  rw [Set.mem_union, not_or] at ht
  refine ⟨t, ht.1, ?_⟩
  have hAs : ∀ w, A (s w) = w := fun w => by
    have := LinearMap.congr_fun hs w
    simpa using congrArg Subtype.val this
  have hpw : ∀ w : LinearMap.range A, p (w : V) = w := fun w => by
    have := LinearMap.congr_fun hp w
    simpa using this
  have hinj : Function.Injective ((t • A + B) ∘ₗ s) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro w hw
    by_contra hw0
    apply ht.2
    have h1 : p ((t • A + B) (s w)) = 0 := by
      have : (t • A + B) (s w) = 0 := hw
      rw [this, map_zero]
    have h2 : C w = (-t) • w := by
      have : p ((t • A + B) (s w)) = t • w + C w := by
        simp [hC, hAs, hpw]
      rw [this] at h1
      rw [neg_smul]
      exact eq_neg_of_add_eq_zero_right h1
    exact Module.End.hasEigenvalue_of_hasEigenvector ⟨Module.End.mem_eigenspace_iff.mpr h2, hw0⟩
  calc finrank ℂ (LinearMap.range A)
      = finrank ℂ (LinearMap.range ((t • A + B) ∘ₗ s)) := (LinearMap.finrank_range_of_inj hinj).symm
    _ ≤ finrank ℂ (LinearMap.range (t • A + B)) :=
        Submodule.finrank_mono (LinearMap.range_comp_le_range _ _)

/-- Non-regular elements on a line through a regular element form a finite set. -/
lemma finite_not_regular_line (x y : L) (hy : LieAlgebra.IsRegular ℂ y) :
    {t : ℂ | ¬ LieAlgebra.IsRegular ℂ (t • x + y)}.Finite := by
  classical
  set b := Module.Free.chooseBasis ℂ L with hb
  obtain ⟨P, hP⟩ : ∃ P : MvPolynomial (Module.Free.ChooseBasisIndex ℂ L) ℂ,
      ∀ u : L, LieAlgebra.IsRegular ℂ u ↔ MvPolynomial.eval (b.repr u) P ≠ 0 :=
    ⟨_, fun u => isRegular_iff_coeff_polyCharpoly_rank_ne_zero (R := ℂ) (x := u) (b := b)⟩
  set q : Polynomial ℂ := MvPolynomial.aeval
    (fun i => Polynomial.C (b.repr x i) * Polynomial.X + Polynomial.C (b.repr y i)) P with hq
  have key0 : ∀ t : ℂ, q.eval t = MvPolynomial.eval (fun i => (b.repr x) i * t + (b.repr y) i) P := by
    intro t
    rw [hq, ← Polynomial.coe_aeval_eq_eval, ← AlgHom.comp_apply, MvPolynomial.comp_aeval]
    simp only [map_add, map_mul, Polynomial.aeval_C, Algebra.algebraMap_self, RingHom.id_apply,
      Polynomial.aeval_X]
    rw [MvPolynomial.aeval_eq_eval]
  have key : ∀ t : ℂ, q.eval t = MvPolynomial.eval (b.repr (t • x + y)) P := by
    intro t
    have aux : (fun i => (b.repr x) i * t + (b.repr y) i) = b.repr (t • x + y) := by
      ext i; simp [mul_comm t]
    rw [key0, aux]
  have hq0 : q ≠ 0 := by
    intro h0
    have h1 := key 0
    rw [h0, Polynomial.eval_zero, zero_smul, zero_add] at h1
    exact (hP y).mp hy h1.symm
  refine (Polynomial.finite_setOfPred_isRoot hq0).subset ?_
  intro t ht
  have ht' : ¬ LieAlgebra.IsRegular ℂ (t • x + y) := ht
  rw [hP, not_not, ← key t] at ht'
  exact ht'

theorem rank_le_finrank_ker [IsSemisimple ℂ L] (x : L) :
    LieAlgebra.rank ℂ L ≤ finrank ℂ (LinearMap.ker (ad ℂ L x)) := by
  obtain ⟨y, hy⟩ := LieAlgebra.exists_isRegular ℂ L
  obtain ⟨t, ht, hle⟩ := exists_finrank_range_le (ad ℂ L x) (ad ℂ L y) _
    (finite_not_regular_line x y hy)
  have ht' : LieAlgebra.IsRegular ℂ (t • x + y) := not_not.mp ht
  have h1 := rank_le_ker_of_regular _ ht'
  have h2 : ad ℂ L (t • x + y) = t • ad ℂ L x + ad ℂ L y := by simp
  rw [h2] at h1
  have h3 := LinearMap.finrank_range_add_finrank_ker (t • ad ℂ L x + ad ℂ L y)
  have h4 := LinearMap.finrank_range_add_finrank_ker (ad ℂ L x)
  omega

end PartA

section PartB

variable {L : Type*} [LieRing L] [LieAlgebra ℂ L]

/-- Generalized weight space of `ad h`. -/
abbrev wt (h : L) (a : ℂ) : Submodule ℂ L := (ad ℂ L h).maxGenEigenspace a

lemma lie_mem_wt {h y w : L} {a b : ℂ} (hy : y ∈ wt h a) (hw : w ∈ wt h b) :
    ⁅y, w⁆ ∈ wt h (a + b) :=
  LieModule.lie_mem_maxGenEigenspace_toEnd hy hw

lemma mem_wt_of_eig {h w : L} {a : ℂ} (hw : ⁅h, w⁆ = a • w) : w ∈ wt h a := by
  rw [wt, Module.End.mem_maxGenEigenspace]
  exact ⟨1, by simp [hw]⟩

lemma lie_h_mem_wt {h w : L} {a : ℂ} (hw : w ∈ wt h a) : ⁅h, w⁆ ∈ wt h a :=
  Module.End.mapsTo_maxGenEigenspace_of_comm (Commute.refl (ad ℂ L h)) a hw

/-- A nonzero vector in an `ad h`-stable subspace of a generalized weight space yields a
genuine eigenvector in that subspace. -/
lemma exists_eig {h : L} {b : ℂ} (S : Submodule ℂ L) (hS : ∀ w ∈ S, ⁅h, w⁆ ∈ S)
    (hSb : S ≤ wt h b) (v : L) (hv : v ∈ S) (hv0 : v ≠ 0) :
    ∃ w ∈ S, w ≠ 0 ∧ ⁅h, w⁆ = b • w := by
  classical
  have hex : ∃ k : ℕ, ((ad ℂ L h - b • (1 : Module.End ℂ L)) ^ k) v = 0 :=
    (Module.End.mem_maxGenEigenspace _ _ _).mp (hSb hv)
  have hstab : ∀ k : ℕ, ((ad ℂ L h - b • (1 : Module.End ℂ L)) ^ k) v ∈ S := by
    intro k
    induction k with
    | zero => simpa using hv
    | succ k ih =>
      rw [pow_succ', Module.End.mul_apply]
      simp only [LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply, ad_apply]
      exact S.sub_mem (hS _ ih) (S.smul_mem _ ih)
  have hk0 : Nat.find hex ≠ 0 := by
    intro h0
    have := Nat.find_spec hex
    rw [h0] at this
    exact hv0 (by simpa using this)
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hk0
  refine ⟨((ad ℂ L h - b • (1 : Module.End ℂ L)) ^ k) v, hstab k, ?_, ?_⟩
  · exact Nat.find_min hex (by omega)
  · have := Nat.find_spec hex
    rw [hk, Nat.succ_eq_add_one, pow_succ', Module.End.mul_apply] at this
    simp only [LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply, ad_apply] at this
    exact sub_eq_zero.mp this

lemma pow_e_mem {h e : L} (he : e ∈ wt h 2) {b : ℂ} {w : L} (hw : w ∈ wt h b) (m : ℕ) :
    ((ad ℂ L e) ^ m) w ∈ wt h (b + ((2 * m : ℕ) : ℂ)) := by
  induction m with
  | zero => simpa using hw
  | succ m ih =>
    rw [pow_succ', Module.End.mul_apply, ad_apply]
    have h1 := lie_mem_wt he ih
    have h2 : (2 : ℂ) + (b + ((2 * m : ℕ) : ℂ)) = b + ((2 * (m + 1) : ℕ) : ℂ) := by
      push_cast; ring
    rwa [h2] at h1

lemma wt_neg (h : L) (b : ℂ) : wt (-h) (-b) = wt h b := by
  ext w
  simp only [wt, Module.End.mem_maxGenEigenspace]
  have h1 : ad ℂ L (-h) - (-b) • (1 : Module.End ℂ L) =
      -(ad ℂ L h - b • (1 : Module.End ℂ L)) := by
    rw [map_neg, neg_smul]; abel
  have h2 : ∀ k : ℕ, ((ad ℂ L (-h) - (-b) • (1 : Module.End ℂ L)) ^ k) w = 0 ↔
      ((ad ℂ L h - b • (1 : Module.End ℂ L)) ^ k) w = 0 := by
    intro k
    rw [h1, neg_pow]
    rcases neg_one_pow_eq_or (Module.End ℂ L) k with h3 | h3 <;> simp [h3]
  exact exists_congr h2

/-- Eigenvalues of `ad e ∘ ad f` on genuine weight vectors. -/
lemma eig_formula {h e f : L} (t : IsSl2Triple h e f) :
    ∀ (m : ℕ) (w : L) (b lam : ℂ), ⁅h, w⁆ = b • w → ⁅e, ⁅f, w⁆⁆ = lam • w → w ≠ 0 →
      ((ad ℂ L e) ^ m) w = 0 → ∃ j : ℕ, lam = ((j : ℂ) + 1) * (b + j) := by
  intro m
  induction m with
  | zero =>
    intro w b lam _ _ hw0 hm
    exact absurd (by simpa using hm) hw0
  | succ m ih =>
    intro w b lam hh hef hw0 hm
    by_cases hew : ⁅e, w⁆ = 0
    · refine ⟨0, ?_⟩
      have h1 : ⁅e, ⁅f, w⁆⁆ = b • w := by
        rw [leibniz_lie, t.lie_e_f, hew, lie_zero, add_zero, hh]
      have h2 : (lam - b) • w = 0 := by rw [sub_smul, ← hef, h1, sub_self]
      have h3 : lam - b = 0 := by
        rcases smul_eq_zero.mp h2 with h3 | h3
        · exact h3
        · exact absurd h3 hw0
      simp only [Nat.cast_zero, zero_add, one_mul, add_zero]
      linear_combination h3
    · have hfe : ⁅f, ⁅e, w⁆⁆ = (lam - b) • w := by
        have h1 := leibniz_lie e f w
        rw [t.lie_e_f, hh, hef] at h1
        rw [sub_smul, h1]; abel
      have hA : ⁅h, ⁅e, w⁆⁆ = (b + 2) • ⁅e, w⁆ := by
        rw [leibniz_lie, t.lie_h_e_smul ℂ, hh, smul_lie, lie_smul, ← add_smul, add_comm]
      have hB : ⁅e, ⁅f, ⁅e, w⁆⁆⁆ = (lam - b) • ⁅e, w⁆ := by
        rw [hfe, lie_smul]
      have hC : ((ad ℂ L e) ^ m) ⁅e, w⁆ = 0 := by
        rw [pow_succ, Module.End.mul_apply, ad_apply] at hm
        exact hm
      obtain ⟨j, hj⟩ := ih ⁅e, w⁆ (b + 2) (lam - b) hA hB hew hC
      refine ⟨j + 1, ?_⟩
      push_cast
      linear_combination hj

variable [Module.Finite ℂ L]

lemma exists_bound (h : L) (a : ℂ) : ∃ m : ℕ, ∀ k : ℕ, m ≤ k → wt h (a + k) = ⊥ := by
  have hfin : {k : ℕ | (ad ℂ L h).HasEigenvalue (a + k)}.Finite :=
    (Module.End.finite_hasEigenvalue (ad ℂ L h)).preimage
      (fun k1 _ k2 _ hk => by simpa using hk)
  obtain ⟨m, hm⟩ := hfin.bddAbove
  refine ⟨m + 1, fun k hk => ?_⟩
  by_contra hne
  obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  obtain ⟨w, -, hw0, hw⟩ := exists_eig (wt h (a + k)) (fun w hw => lie_h_mem_wt hw) le_rfl v hv hv0
  have hev : (ad ℂ L h).HasEigenvalue (a + k) :=
    Module.End.hasEigenvalue_of_hasEigenvector ⟨Module.End.mem_eigenspace_iff.mpr hw, hw0⟩
  have := hm hev
  omega

lemma ef_inj {h e f : L} (t : IsSl2Triple h e f) (b : ℂ) (hb : ∀ j : ℕ, b ≠ -(j : ℂ))
    (w : L) (hw : w ∈ wt h b) (hef : ⁅e, ⁅f, w⁆⁆ = 0) : w = 0 := by
  by_contra hw0
  set S : Submodule ℂ L := wt h b ⊓ LinearMap.ker ((ad ℂ L e) ∘ₗ (ad ℂ L f)) with hS
  have hSstab : ∀ v ∈ S, ⁅h, v⁆ ∈ S := by
    intro v hv
    refine ⟨lie_h_mem_wt hv.1, ?_⟩
    have hv2 : ⁅e, ⁅f, v⁆⁆ = 0 := by simpa using hv.2
    have key : ⁅h, ⁅e, ⁅f, v⁆⁆⁆ = ⁅e, ⁅f, ⁅h, v⁆⁆⁆ := by
      rw [leibniz_lie h e, leibniz_lie h f, t.lie_h_e_smul ℂ, t.lie_lie_smul_f ℂ]
      simp only [smul_lie, neg_lie, lie_add, lie_neg, lie_smul]
      abel
    show ((ad ℂ L e) ∘ₗ (ad ℂ L f)) ⁅h, v⁆ = 0
    rw [LinearMap.comp_apply, ad_apply, ad_apply, ← key, hv2, lie_zero]
  obtain ⟨u, hu, hu0, hhu⟩ := exists_eig S hSstab inf_le_left w ⟨hw, by simpa using hef⟩ hw0
  obtain ⟨m, hm⟩ := exists_bound h b
  have hpow : ((ad ℂ L e) ^ m) u = 0 := by
    have h1 := pow_e_mem (mem_wt_of_eig (t.lie_h_e_smul ℂ)) (mem_wt_of_eig hhu) m
    rw [hm (2 * m) (by omega)] at h1
    simpa using h1
  have hu2 : ⁅e, ⁅f, u⁆⁆ = (0 : ℂ) • u := by simpa using hu.2
  obtain ⟨j, hj⟩ := eig_formula t m u b 0 hhu hu2 hu0 hpow
  have hj1 : (j : ℂ) + 1 ≠ 0 := Nat.cast_add_one_ne_zero j
  have hbj : b + j = 0 := by
    rcases mul_eq_zero.mp hj.symm with h1 | h1
    · exact absurd h1 hj1
    · exact h1
  exact hb j (eq_neg_of_add_eq_zero_left hbj)

lemma fe_inj {h e f : L} (t : IsSl2Triple h e f) (b : ℂ) (hb : ∀ j : ℕ, b ≠ (j : ℂ))
    (w : L) (hw : w ∈ wt h b) (hfe : ⁅f, ⁅e, w⁆⁆ = 0) : w = 0 :=
  ef_inj t.symm (-b) (fun j hj => hb j (neg_injective hj)) w (by rw [wt_neg]; exact hw) hfe

lemma surj_of_inj_on {V : Type*} [AddCommGroup V] [Module ℂ V] [Module.Finite ℂ V]
    (T : Module.End ℂ V) (W : Submodule ℂ V) (hT : ∀ w ∈ W, T w ∈ W)
    (hinj : ∀ w ∈ W, T w = 0 → w = 0) (y : V) (hy : y ∈ W) : ∃ w ∈ W, T w = y := by
  have hinj' : Function.Injective (T.restrict hT) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro w hw
    have := hinj w w.2 (by simpa using congrArg Subtype.val hw)
    exact Subtype.ext this
  obtain ⟨w, hw⟩ := (LinearMap.injective_iff_surjective.mp hinj') ⟨y, hy⟩
  exact ⟨w, w.2, by simpa using congrArg Subtype.val hw⟩

lemma decomp {h e f : L} (t : IsSl2Triple h e f) (a : ℂ) (y : L) (hy : y ∈ wt h a) :
    ∃ c w : L, ⁅e, c⁆ = 0 ∧ w ∈ wt h (a + 2) ∧ y = c + ⁅f, w⁆ := by
  have he : e ∈ wt h 2 := mem_wt_of_eig (t.lie_h_e_smul ℂ)
  have hf : f ∈ wt h (-2) := mem_wt_of_eig (by rw [t.lie_lie_smul_f ℂ, neg_smul])
  by_cases hcase : ∀ j : ℕ, a + 2 ≠ -(j : ℂ)
  · have hstab : ∀ w ∈ wt h (a + 2), ((ad ℂ L e) ∘ₗ (ad ℂ L f)) w ∈ wt h (a + 2) := by
      intro w hw
      have h1 := lie_mem_wt he (lie_mem_wt hf hw)
      have h2 : (2 : ℂ) + (-2 + (a + 2)) = a + 2 := by ring
      rw [h2] at h1
      simpa using h1
    have hey : ⁅e, y⁆ ∈ wt h (a + 2) := by
      have h1 := lie_mem_wt he hy
      rwa [add_comm] at h1
    obtain ⟨w, hw, hwy⟩ := surj_of_inj_on _ _ hstab
      (fun w hw h0 => ef_inj t (a + 2) hcase w hw (by simpa using h0)) _ hey
    refine ⟨y - ⁅f, w⁆, w, ?_, hw, by abel⟩
    have h3 : ⁅e, ⁅f, w⁆⁆ = ⁅e, y⁆ := by simpa using hwy
    rw [lie_sub, h3, sub_self]
  · push Not at hcase
    obtain ⟨j, hj⟩ := hcase
    have ha : ∀ i : ℕ, a ≠ (i : ℂ) := by
      intro i hi
      have h1 : ((i + 2 + j : ℕ) : ℂ) = 0 := by
        push_cast; rw [← hi]; linear_combination hj
      have h2 := Nat.cast_eq_zero.mp h1
      omega
    have hstab : ∀ w ∈ wt h a, ((ad ℂ L f) ∘ₗ (ad ℂ L e)) w ∈ wt h a := by
      intro w hw
      have h1 := lie_mem_wt hf (lie_mem_wt he hw)
      have h2 : (-2 : ℂ) + (2 + a) = a := by ring
      rw [h2] at h1
      simpa using h1
    obtain ⟨w, hw, hwy⟩ := surj_of_inj_on _ _ hstab
      (fun w hw h0 => fe_inj t a ha w hw (by simpa using h0)) _ hy
    refine ⟨0, ⁅e, w⁆, by simp, ?_, ?_⟩
    · have h1 := lie_mem_wt he hw
      rwa [add_comm] at h1
    · rw [zero_add]; simpa using hwy.symm

lemma lie_ker_mem {h e f : L} (t : IsSl2Triple h e f) (T : Submodule ℂ L) (b : ℂ)
    (hT : ∀ n : ℕ, wt h (b + n) ≤ T) (z : L) (hz : ⁅e, z⁆ = 0) (w : L) (hw : w ∈ wt h b) :
    ⁅z, w⁆ ∈ T := by
  obtain ⟨K, hK⟩ : ∃ K : Submodule ℂ L, ∀ v, v ∈ K ↔ ⁅e, v⁆ = 0 :=
    ⟨LinearMap.ker (ad ℂ L e), fun v => by rw [LinearMap.mem_ker, ad_apply]⟩
  have hKstab : ∀ v ∈ K, (ad ℂ L h) v ∈ K := by
    intro v hv
    have hv' : ⁅e, v⁆ = 0 := (hK v).mp hv
    rw [hK, ad_apply, leibniz_lie, hv', lie_zero, add_zero,
      ← lie_skew e h, t.lie_h_e_smul ℂ, neg_lie, smul_lie, hv', smul_zero, neg_zero]
  have hdecomp : K = ⨆ μ : ℂ, K ⊓ wt h μ := by
    have h1 := Submodule.inf_iSup_genEigenspace (p := K) (f := ad ℂ L h) hKstab ⊤
    have h2 : ⨆ μ : ℂ, (ad ℂ L h).genEigenspace μ ⊤ = ⊤ :=
      Module.End.iSup_maxGenEigenspace_eq_top _
    rw [h2, inf_top_eq] at h1
    exact h1
  have hzK : z ∈ ⨆ μ : ℂ, K ⊓ wt h μ := by
    rw [← hdecomp]; exact (hK z).mpr hz
  refine Submodule.iSup_induction (fun μ => K ⊓ wt h μ) (motive := fun z => ⁅z, w⁆ ∈ T)
    hzK ?_ ?_ ?_
  · intro μ z' hz'
    by_cases hz0 : z' = 0
    · rw [hz0, zero_lie]; exact T.zero_mem
    · obtain ⟨u, hu, hu0, hhu⟩ := exists_eig (K ⊓ wt h μ)
        (fun v hv => ⟨hKstab v hv.1, lie_h_mem_wt hv.2⟩) inf_le_right z' hz' hz0
      have hprim : t.HasPrimitiveVectorWith u μ := ⟨hu0, hhu, (hK u).mp hu.1⟩
      obtain ⟨n, hn⟩ := hprim.exists_nat
      have h1 := lie_mem_wt hz'.2 hw
      rw [hn, add_comm] at h1
      exact hT n h1
  · rw [zero_lie]; exact T.zero_mem
  · intro z1 z2 h1 h2
    rw [add_lie]; exact T.add_mem h1 h2

theorem sup_eq_top {h e f : L} (t : IsSl2Triple h e f) (x : L) (hx : ⁅e, x - f⁆ = 0) :
    LinearMap.ker (ad ℂ L e) ⊔ LinearMap.range (ad ℂ L x) = ⊤ := by
  set T : Submodule ℂ L := LinearMap.ker (ad ℂ L e) ⊔ LinearMap.range (ad ℂ L x) with hT
  have main : ∀ m : ℕ, ∀ a : ℂ, (∀ k : ℕ, m ≤ k → wt h (a + k) = ⊥) → wt h a ≤ T := by
    intro m
    induction m with
    | zero =>
      intro a ha
      have h0 := ha 0 le_rfl
      simp only [Nat.cast_zero, add_zero] at h0
      rw [h0]; exact bot_le
    | succ m ih =>
      intro a ha y hy
      obtain ⟨c, w, hc, hw, rfl⟩ := decomp t a y hy
      have hTn : ∀ n : ℕ, wt h (a + 2 + n) ≤ T := by
        intro n
        apply ih
        intro k hk
        have h0 := ha (2 + n + k) (by omega)
        rw [← h0]; congr 1; push_cast; ring
      have h1 : ⁅x - f, w⁆ ∈ T := lie_ker_mem t T (a + 2) hTn (x - f) hx w hw
      have h2 : ⁅x, w⁆ ∈ T := Submodule.mem_sup_right ⟨w, rfl⟩
      have h3 : c ∈ T := Submodule.mem_sup_left (by simpa using hc)
      have h4 : c + ⁅f, w⁆ = c + (⁅x, w⁆ - ⁅x - f, w⁆) := by rw [sub_lie]; abel
      rw [h4]
      exact T.add_mem h3 (T.sub_mem h2 h1)
  rw [eq_top_iff, ← Module.End.iSup_maxGenEigenspace_eq_top (ad ℂ L h)]
  refine iSup_le fun a => ?_
  obtain ⟨m, hm⟩ := exists_bound h a
  exact main m a hm

end PartB

end MO300386

theorem OMA.solution : type_of% @OMA.S_mo_300386.main := by
  intro L _ _ _ _ _ h e f t hrank x hx
  have hx' : ⁅e, x - f⁆ = 0 := by
    have hx2 := hx
    rwa [LinearMap.mem_ker, LieAlgebra.ad_apply] at hx2
  have hsup := MO300386.sup_eq_top t x hx'
  have hker := MO300386.rank_le_finrank_ker x
  have h3 := Submodule.finrank_sup_add_finrank_inf_eq (LinearMap.ker (LieAlgebra.ad ℂ L e))
    (LinearMap.range (LieAlgebra.ad ℂ L x))
  rw [hsup, finrank_top] at h3
  have h4 := LinearMap.finrank_range_add_finrank_ker (LieAlgebra.ad ℂ L x)
  have hrank' : Module.finrank ℂ (LinearMap.ker (LieAlgebra.ad ℂ L e)) = LieAlgebra.rank ℂ L :=
    hrank
  have h5 : Module.finrank ℂ ↥(LinearMap.ker (LieAlgebra.ad ℂ L e) ⊓
      LinearMap.range (LieAlgebra.ad ℂ L x)) = 0 := by omega
  exact ⟨disjoint_iff.mpr (Submodule.finrank_eq_zero.mp h5), codisjoint_iff.mpr hsup⟩
