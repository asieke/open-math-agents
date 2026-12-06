import OMAStatements.S_mo_251956
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_251956.main := by
  intro n hn G hG hcomm hfree
  have hGfin : Finite G := hG
  let f : G → Module.End ℂ (Fin n → ℂ) := fun g =>
    Matrix.toLin' ((g : Matrix.GeneralLinearGroup (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ)
  have hfmul : ∀ a b : G, f (a * b) = f a * f b := by
    intro a b
    simp only [f, Subgroup.coe_mul, Units.val_mul, Matrix.toLin'_mul]
    rfl
  have hfone : f 1 = 1 := by simp [f]; rfl
  have hfpow : ∀ (g : G) (k : ℕ), f (g ^ k) = (f g) ^ k := by
    intro g k
    induction k with
    | zero => simp [hfone]
    | succ k ih => rw [pow_succ, hfmul, ih, pow_succ]
  have hfapp : ∀ (g : G) (v : Fin n → ℂ), f g v = Matrix.mulVec ((g : Matrix.GeneralLinearGroup (Fin n) ℂ) :
      Matrix (Fin n) (Fin n) ℂ) v := by
    intro g v
    simp [f]
  set m := Nat.card G with hm
  have hmpos : 0 < m := Nat.card_pos
  have hss : ∀ g : G, (f g).IsSemisimple := by
    intro g
    have hsq : Squarefree (Polynomial.X ^ m - Polynomial.C (1 : ℂ) : Polynomial ℂ) :=
      (Polynomial.separable_X_pow_sub_C (1 : ℂ) (by exact_mod_cast hmpos.ne') one_ne_zero).squarefree
    apply Module.End.isSemisimple_of_squarefree_aeval_eq_zero hsq
    have : g ^ m = 1 := by rw [hm]; exact pow_card_eq_one'
    have h2 : (f g) ^ m = 1 := by rw [← hfpow, this, hfone]
    simp [h2]
  have hcommf : Pairwise fun a b : G => Commute (f a) (f b) := by
    intro a b _
    show f a * f b = f b * f a
    rw [← hfmul, ← hfmul]
    congr 1
    exact Subtype.ext (hcomm a a.2 b b.2)
  have htop : ⨆ χ : G → ℂ, ⨅ i, (f i).maxGenEigenspace (χ i) = ⊤ :=
    Module.End.iSup_iInf_maxGenEigenspace_eq_top_of_iSup_maxGenEigenspace_eq_top_of_commute f
      hcommf (fun i => by
        rw [(hss i).iSup_maxGenEigenspace_eq_top_iff]
        exact (hss i).iSup_eigenspace_eq_top)
  have : Nontrivial (Fin n → ℂ) := by
    have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    infer_instance
  obtain ⟨χ, hχ⟩ : ∃ χ : G → ℂ, (⨅ i, (f i).maxGenEigenspace (χ i)) ≠ ⊥ := by
    by_contra hcon
    push Not at hcon
    have : (⨆ χ : G → ℂ, ⨅ i, (f i).maxGenEigenspace (χ i)) = ⊥ := by
      simp [hcon]
    rw [htop] at this
    exact top_ne_bot this
  obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hχ
  have hveig : ∀ g : G, f g v = χ g • v := by
    intro g
    have h1 : v ∈ (f g).maxGenEigenspace (χ g) := (Submodule.mem_iInf _).mp hv g
    rw [(hss g).isFinitelySemisimple.maxGenEigenspace_eq_eigenspace] at h1
    exact Module.End.mem_eigenspace_iff.mp h1
  have hχmul : ∀ a b : G, χ (a * b) = χ a * χ b := by
    intro a b
    have h1 : f (a * b) v = χ (a * b) • v := hveig _
    have h2 : f (a * b) v = (χ a * χ b) • v := by
      rw [hfmul, Module.End.mul_apply, hveig b, map_smul, hveig a, smul_smul, mul_comm]
    exact smul_left_injective ℂ hv0 (h1.symm.trans h2)
  have hχone : χ 1 = 1 := by
    have h1 : f 1 v = χ 1 • v := hveig _
    rw [hfone, Module.End.one_apply] at h1
    have : (1 : ℂ) • v = χ 1 • v := by rw [one_smul]; exact h1
    exact (smul_left_injective ℂ hv0 this).symm
  let φ : G →* ℂ := ⟨⟨χ, hχone⟩, hχmul⟩
  have hinj : Function.Injective φ := by
    rw [injective_iff_map_eq_one]
    intro g hg
    by_contra hne
    have hgv : f g v = v := by
      rw [hveig]
      have : χ g = 1 := hg
      rw [this, one_smul]
    have hu := hfree g g.2 (fun h => hne (Subtype.ext h))
    have : Matrix.mulVec (((g : Matrix.GeneralLinearGroup (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) - 1) v = 0 := by
      rw [Matrix.sub_mulVec, Matrix.one_mulVec, ← hfapp, hgv, sub_self]
    have hdet := (Matrix.isUnit_iff_isUnit_det _).mp hu
    exact hv0 ((Matrix.eq_zero_of_mulVec_eq_zero (Matrix.isUnit_iff_isUnit_det _ |>.mp hu |>.ne_zero) this))
  exact isCyclic_of_injective_ringHom φ hinj
