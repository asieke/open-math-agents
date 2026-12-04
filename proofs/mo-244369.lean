import OMAStatements.S_mo_244369

open Filter

namespace OMA.S_mo_244369

theorem memBinarySupport {n : ℕ} {w : Word (ZMod 2) n} {i : Fin n} :
    i ∈ support w ↔ w i ≠ 0 := by
  classical
  simp [support]

theorem binarySupportSingle {n : ℕ} (i : Fin n) :
    support (Pi.single i (1 : ZMod 2) : Word (ZMod 2) n) = {i} := by
  ext j
  rw [memBinarySupport, Finset.mem_singleton]
  by_cases h : j = i
  · subst j
    simp
  · simp [h]

theorem fullBinaryMinimum (n : ℕ) : minimum (⊤ : Code (ZMod 2) (n + 1)) 1 := by
  let i : Fin (n + 1) := 0
  refine ⟨⟨Pi.single i 1, Submodule.mem_top, Pi.single_ne_zero_iff.mpr one_ne_zero, ?_⟩, ?_⟩
  · simp [weight, binarySupportSingle]
  · intro w _ hw
    obtain ⟨j, hj⟩ := Function.ne_iff.mp hw
    exact Finset.card_pos.mpr ⟨j, memBinarySupport.mpr hj⟩

theorem fullBinaryMultiplicity (n : ℕ) : multiplicity (⊤ : Code (ZMod 2) n) 1 = n := by
  let f (i : Fin n) : Word (ZMod 2) n := Pi.single i 1
  have hf : ∀ i, support (f i) = {i} := binarySupportSingle
  have hinj : Function.Injective f := by
    intro i j hij
    simpa only [hf, Finset.singleton_inj] using congrArg support hij
  have hrange : {w : Word (ZMod 2) n | w ∈ (⊤ : Code (ZMod 2) n) ∧ weight w = 1} =
      Set.range f := by
    ext w
    constructor
    · rintro ⟨_, hw⟩
      obtain ⟨i, hi⟩ := Finset.card_eq_one.mp hw
      refine ⟨i, ?_⟩
      funext j
      have hj : w j ≠ 0 ↔ j = i := by
        rw [← memBinarySupport, hi, Finset.mem_singleton]
      by_cases h : j = i
      · subst j
        have hwone : w i = (1 : ZMod 2) := Fin.eq_one_of_ne_zero (w i) (hj.mpr rfl)
        simpa [f] using hwone.symm
      · simp [f, h, not_not.mp (h ∘ hj.mp)]
    · rintro ⟨i, rfl⟩
      exact ⟨Submodule.mem_top, by simp [weight, hf]⟩
  rw [multiplicity, hrange, Set.ncard_range_of_injective hinj, Nat.card_fin]

theorem fullBinarySymmetries (n : ℕ) :
    symmetries (⊤ : Code (ZMod 2) n) = n.factorial := by
  have h : {σ : Equiv.Perm (Fin n) | ∀ w : Word (ZMod 2) n,
      w ∈ (⊤ : Code (ZMod 2) n) ↔ w ∘ σ ∈ (⊤ : Code (ZMod 2) n)} = Set.univ := by
    ext σ
    simp
  rw [symmetries, h, Set.ncard_univ, Nat.card_perm, Nat.card_fin]

theorem eventually_le_two_rpow_rpow {β : ℝ} (hβ : 0 < β) :
    ∀ᶠ x : ℝ in atTop, x ≤ (2 : ℝ) ^ (x ^ β) := by
  have hlog := (isLittleO_log_rpow_atTop hβ).bound
    (Real.log_pos (by norm_num : (1 : ℝ) < 2))
  filter_upwards [hlog, eventually_ge_atTop (1 : ℝ)] with x hx hx₁
  have hxpos : 0 < x := zero_lt_one.trans_le hx₁
  have hbound : Real.log x ≤ Real.log 2 * x ^ β := by
    simpa only [Real.norm_eq_abs, abs_of_nonneg (Real.log_nonneg hx₁),
      abs_of_nonneg (Real.rpow_nonneg hxpos.le β)] using hx
  calc
    x = Real.exp (Real.log x) := (Real.exp_log hxpos).symm
    _ ≤ Real.exp (Real.log 2 * x ^ β) := Real.exp_le_exp.mpr hbound
    _ = (2 : ℝ) ^ (x ^ β) := (Real.rpow_def_of_pos (by norm_num) _).symm

end OMA.S_mo_244369

open OMA.S_mo_244369

theorem OMA.solution : type_of% @OMA.S_mo_244369.main := by
  intro α β hβ hβα _
  have hlength : Tendsto (fun t : ℕ => t + 1) atTop atTop := tendsto_add_atTop_nat 1
  have hcast : Tendsto (fun t : ℕ => ((t + 1 : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hlength
  refine ⟨ZMod 2, inferInstance, inferInstance, (fun t => t + 1), (fun _ => ⊤), (fun _ => 1),
    hlength, 1, 1, 1, 1, one_pos, le_rfl, one_pos, one_pos, one_pos, ?_⟩
  filter_upwards [hcast.eventually (eventually_le_two_rpow_rpow hβ)] with t ht
  simp only [one_mul, Nat.cast_one]
  refine ⟨?_, fullBinaryMinimum t, ?_, ?_, ?_⟩
  · simp [Word]
  · exact Real.one_le_rpow (by exact_mod_cast Nat.succ_pos t) (hβ.trans hβα).le
  · rwa [fullBinaryMultiplicity]
  · rw [fullBinarySymmetries]
    exact_mod_cast Nat.factorial_le (Nat.sub_le (t + 1) _)
