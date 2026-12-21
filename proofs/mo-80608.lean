import OMAStatements.S_mo_80608
import Mathlib.RingTheory.Kaehler.Basic
import Mathlib.FieldTheory.Perfect
import Mathlib.Algebra.CharP.Reduced
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.Ring

namespace OMA.S_mo_80608

variable {k K I : Type} [Field k] [Field K] [Algebra k K]
open Module LinearMap


lemma frob_li {k K : Type} [Field k] [Field K] [Algebra k K] (p : ℕ) [Fact p.Prime]
    [CharP k p] [CharP K p] [PerfectRing k p] {ι : Type} [Fintype ι] (y : ι → K)
    (hy : LinearIndependent k y) : LinearIndependent k (fun i => y i ^ p) := by
  rw [Fintype.linearIndependent_iff] at hy ⊢
  intro g hg i
  set d : ι → k := fun i => (frobeniusEquiv k p).symm (g i) with hd
  have hgd : ∀ i, g i = d i ^ p := fun i => by
    rw [hd]; exact (frobenius_apply_frobeniusEquiv_symm k p (g i)).symm
  have : (∑ i, d i • y i) ^ p = 0 := by
    rw [sum_pow_char]
    rw [← hg]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [Algebra.smul_def, Algebra.smul_def, mul_pow, ← map_pow, ← hgd]
  have h0 := hy d (pow_eq_zero_iff (Fact.out : p.Prime).ne_zero |>.mp this) i
  rw [hgd, h0, zero_pow (Fact.out : p.Prime).ne_zero]

lemma poly_indep {k K : Type} [Field k] [Field K] [Algebra k K] (p : ℕ) [CharP K p]
    (δ : Derivation k K K) (x : K) (hx : δ x = 1) :
    ∀ m, m < p → ∀ a : ℕ → K, (∀ j, δ (a j) = 0) →
      ∑ j ∈ Finset.range m, a j * x^j = 0 → ∀ j < m, a j = 0 := by
  intro m
  induction m with
  | zero => intro _ _ _ _ j hj; omega
  | succ m ih =>
    intro hm a ha hS
    have hd : ∀ j, δ (a (j+1) * x^(j+1)) = (((j+1 : ℕ) : K) * a (j+1)) * x^j := by
      intro j
      rw [Derivation.leibniz, Derivation.leibniz_pow, hx, ha, smul_zero, add_zero]
      simp only [smul_eq_mul, nsmul_eq_mul, Nat.add_sub_cancel, mul_one]
      push_cast; ring
    rw [Finset.sum_range_succ'] at hS
    have hδS : ∑ j ∈ Finset.range m, (((j+1 : ℕ) : K) * a (j+1)) * x^j = 0 := by
      have := congrArg δ hS
      rw [map_add, map_sum, map_zero] at this
      simp only [pow_zero, mul_one, ha, add_zero] at this
      rw [← this]
      exact Finset.sum_congr rfl (fun j _ => (hd j).symm)
    have ih' := ih (by omega) (fun j => ((j+1 : ℕ) : K) * a (j+1)) (fun j => by
      rw [Derivation.leibniz, ha, smul_zero, zero_add, Derivation.map_natCast, smul_zero]) hδS
    have hsucc : ∀ j < m, a (j+1) = 0 := by
      intro j hj
      have h1 := ih' j hj
      have hne : ((j+1 : ℕ) : K) ≠ 0 := by
        rw [Ne, CharP.cast_eq_zero_iff K p]
        intro hdvd; exact absurd (Nat.le_of_dvd (by omega) hdvd) (by omega)
      exact (mul_eq_zero.mp h1).resolve_left hne
    have h0 : a 0 = 0 := by
      rw [Finset.sum_eq_zero (fun j hj => by rw [hsucc j (Finset.mem_range.mp hj), zero_mul]),
        zero_add, pow_zero, mul_one] at hS
      exact hS
    intro j hj
    rcases j with _ | j
    · exact h0
    · exact hsucc j (by omega)

theorem main_proof : ∀ {k K I : Type} [Field k] [Field K] [Algebra k K]
    (p : ℕ) [Fact p.Prime] [CharP k p] [CharP K p] [PerfectRing k p]
    (A : I → Subalgebra k K) (h : I → K), (∀ i, h i ∈ A i) →
    ∀ x ∈ sec A h 1, ∀ δ : Derivation k K K, δ x = 1 →
    ∀ n : ℕ, (∀ m, FiniteDimensional k (sec A h m)) →
    FiniteDimensional k (forms A h (p*(n+1))) →
    let M := p*(n+1)
    let E := range (diff A h M)
    (∀ w ∈ E, ∀ i, ∃ f ∈ A i, h i^M • w = KaehlerDifferential.D k K f) ∧
    (p-1) * finrank k (sec A h n) ≤ finrank k E ∧
    finrank k E ≤ finrank k (forms A h M) ∧
    finrank k E + finrank k (sec A h (n+1)) ≤ finrank k (sec A h M) := by
  intro k K I _ _ _ p _ _ _ _ A h hA x hx δ hδ n hfin hforms M E
  have hpp : p.Prime := Fact.out
  have hp0 : (p : K) = 0 := CharP.cast_eq_zero K p
  have hM0 : (M : K) = 0 := by simp only [M]; push_cast; rw [hp0, zero_mul]
  have hDpow : ∀ (a : K) (m : ℕ), (m : K) = 0 → KaehlerDifferential.D k K (a^m) = 0 := by
    intro a m hm
    rw [Derivation.leibniz_pow, ← Nat.cast_smul_eq_nsmul K, hm, zero_smul]
  have hδpow : ∀ (a : K), δ (a^p) = 0 := by
    intro a
    rw [Derivation.leibniz_pow, ← Nat.cast_smul_eq_nsmul K, hp0, zero_smul]
  have memsec : ∀ m y, y ∈ sec A h m ↔ ∀ i, h i ^ m * y ∈ A i := by
    intro m y; simp [sec, Submodule.mem_iInf]
  have P1 : ∀ w ∈ E, ∀ i, ∃ f ∈ A i, h i^M • w = KaehlerDifferential.D k K f := by
    rintro w ⟨f, rfl⟩ i
    refine ⟨h i ^ M * f, (memsec M f).1 f.2 i, ?_⟩
    rw [Derivation.leibniz, hDpow _ _ hM0, smul_zero, add_zero]; rfl
  have hEF : E ≤ forms A h M := by
    intro w hw
    simp only [forms, Submodule.mem_iInf, Submodule.mem_comap]
    intro i
    obtain ⟨f, hf, he⟩ := P1 w hw i
    simp only [LinearMap.smul_apply, LinearMap.id_apply]
    rw [he]
    exact Submodule.subset_span ⟨⟨f, hf⟩, rfl⟩
  refine ⟨P1, ?_, Submodule.finrank_mono hEF, ?_⟩
  · -- part 2
    have := hfin n
    set r := finrank k (sec A h n)
    let b := Module.finBasis k (sec A h n)
    have hbK : LinearIndependent k (fun i => ((b i : sec A h n) : K)) :=
      b.linearIndependent.map' (sec A h n).subtype (Submodule.ker_subtype _)
    have memM : ∀ (y : K), y ∈ sec A h n → ∀ j : Fin (p-1), y^p * x^(j.1+1) ∈ sec A h M := by
      intro y hy j
      rw [memsec] at hy ⊢
      intro i
      have hx' := (memsec 1 x).1 hx i
      rw [pow_one] at hx'
      have hj : j.1 + 1 ≤ p := by have := j.2; omega
      have : h i ^ M * (y ^ p * x ^ (j.1 + 1)) =
          (h i ^ n * y) ^ p * (h i * x) ^ (j.1 + 1) * h i ^ (p - (j.1 + 1)) := by
        rw [mul_pow, mul_pow, ← pow_mul]
        simp only [M]
        have e : p * (n+1) = n * p + (j.1 + 1) + (p - (j.1 + 1)) := by
          rw [add_assoc, Nat.add_sub_cancel' hj]; ring
        rw [e, pow_add, pow_add]; ring
      rw [this]
      exact mul_mem (mul_mem (pow_mem (hy i) _) (pow_mem hx' _)) (pow_mem (hA i) _)
    let v : Fin (p-1) × Fin r → E := fun ji =>
      ⟨KaehlerDifferential.D k K (((b ji.2 : sec A h n) : K)^p * x^(ji.1.1+1)),
        ⟨⟨_, memM _ (b ji.2).2 ji.1⟩, rfl⟩⟩
    have hli : LinearIndependent k v := by
      let L : KaehlerDifferential k K →ₗ[k] K :=
        (δ.liftKaehlerDifferential).restrictScalars k
      have hcomp : ∀ ji, L (E.subtype (v ji)) =
          ((ji.1.1 + 1 : ℕ) : K) * (((b ji.2 : sec A h n) : K)^p * x^ji.1.1) := by
        intro ji
        simp only [L, v, Submodule.subtype_apply, LinearMap.coe_restrictScalars,
          Derivation.liftKaehlerDifferential_comp_D]
        rw [Derivation.leibniz, Derivation.leibniz_pow, hδpow, hδ, smul_zero, add_zero]
        simp only [smul_eq_mul, nsmul_eq_mul, Nat.add_sub_cancel, mul_one]
        ring
      apply LinearIndependent.of_comp (L ∘ₗ E.subtype)
      rw [Fintype.linearIndependent_iff]
      intro c hc ji
      simp only [LinearMap.coe_comp, Function.comp_apply, hcomp] at hc
      rw [Fintype.sum_prod_type] at hc
      -- coefficient of x^j
      set Y : ℕ → K := fun j => if hj : j < p - 1 then
          ((j + 1 : ℕ) : K) * ∑ i : Fin r, c (⟨j, hj⟩, i) • ((b i : sec A h n) : K)^p else 0 with hY
      have hsum : ∑ j ∈ Finset.range (p-1), Y j * x^j = 0 := by
        rw [← hc, Finset.sum_range (fun j => Y j * x^j)]
        refine Finset.sum_congr rfl (fun j _ => ?_)
        simp only [hY, dif_pos j.2, Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl (fun i _ => ?_)
        rw [Algebra.smul_def, Algebra.smul_def]; ring
      have hYδ : ∀ j, δ (Y j) = 0 := by
        intro j
        simp only [hY]
        split_ifs
        · rw [Derivation.leibniz, Derivation.map_natCast, smul_zero, add_zero, map_sum]
          rw [Finset.sum_eq_zero (fun i _ => by rw [δ.map_smul, hδpow, smul_zero]), smul_zero]
        · exact map_zero δ
      have hY0 := poly_indep p δ x hδ (p-1) (Nat.sub_lt hpp.pos one_pos) Y hYδ hsum
      have hj := hY0 ji.1.1 ji.1.2
      simp only [hY, dif_pos ji.1.2] at hj
      have hne : ((ji.1.1 + 1 : ℕ) : K) ≠ 0 := by
        rw [Ne, CharP.cast_eq_zero_iff K p]
        intro hdvd; have := ji.1.2; exact absurd (Nat.le_of_dvd (by omega) hdvd) (by omega)
      have hz := (mul_eq_zero.mp hj).resolve_left hne
      have hfr := frob_li (k := k) p _ hbK
      rw [Fintype.linearIndependent_iff] at hfr
      exact hfr (fun i => c (ji.1, i)) hz ji.2
    have := hli.fintype_card_le_finrank
    simpa [Fintype.card_prod, Fintype.card_fin] using this
  · -- part 4
    have := hfin M
    have := hfin (n+1)
    rw [← (diff A h M).finrank_range_add_finrank_ker]
    refine Nat.add_le_add_left ?_ _
    set r := finrank k (sec A h (n+1))
    let b := Module.finBasis k (sec A h (n+1))
    have hbK : LinearIndependent k (fun i => ((b i : sec A h (n+1)) : K)) :=
      b.linearIndependent.map' (sec A h (n+1)).subtype (Submodule.ker_subtype _)
    have memM : ∀ y : K, y ∈ sec A h (n+1) → y^p ∈ sec A h M := by
      intro y hy
      rw [memsec] at hy ⊢
      intro i
      have : h i ^ M * y^p = (h i ^ (n+1) * y)^p := by
        simp only [M]; rw [mul_pow, ← pow_mul, mul_comm (n+1) p]
      rw [this]; exact pow_mem (hy i) _
    let v : Fin r → LinearMap.ker (diff A h M) := fun i =>
      ⟨⟨((b i : sec A h (n+1)) : K)^p, memM _ (b i).2⟩, by
        rw [LinearMap.mem_ker]; exact hDpow _ _ hp0⟩
    have hli : LinearIndependent k v := by
      apply LinearIndependent.of_comp ((sec A h M).subtype ∘ₗ (LinearMap.ker (diff A h M)).subtype)
      exact frob_li p _ hbK
    simpa using hli.fintype_card_le_finrank

end OMA.S_mo_80608

theorem OMA.solution : type_of% @OMA.S_mo_80608.main := OMA.S_mo_80608.main_proof
