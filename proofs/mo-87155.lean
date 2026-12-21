import OMAStatements.S_mo_87155
import Mathlib

open OMA.S_mo_87155 Polynomial Filter

theorem OMA.solution : type_of% @OMA.S_mo_87155.main := by
  classical
  have hy : ∀ r : R, r ∈ y.asIdeal ↔ r.val.1.eval 0 = 0 := fun r => RingHom.mem_ker
  let E : ℕ → R := fun N => ⟨(0, fun k => if k < N then 1 else 0),
    Filter.eventually_atTop.mpr ⟨N, fun k hk => by simp [show ¬ k < N by omega]⟩⟩
  have hEy : ∀ N, E N ∈ y.asIdeal := by
    intro N
    rw [hy]
    simp [E]
  have h1E : ∀ N, (1 - E N) ∉ y.asIdeal := by
    intro N
    rw [hy]
    simp [E]
  have hEidem : ∀ N, E N * (1 - E N) = 0 := by
    intro N
    apply Subtype.ext
    refine Prod.ext ?_ ?_
    · simp [E]
    · funext k
      show (if k < N then (1:ℚ) else 0) * (1 - if k < N then 1 else 0) = 0
      split_ifs <;> simp
  have hEp : ∀ (p : PrimeSpectrum R), p.asIdeal ≤ y.asIdeal → ∀ N, E N ∈ p.asIdeal := by
    intro p hp N
    rcases p.isPrime.mem_or_mem (show E N * (1 - E N) ∈ p.asIdeal by
      rw [hEidem]; exact zero_mem _) with h | h
    · exact h
    · exact absurd (hp h) (h1E N)
  let P0 : PrimeSpectrum R := ⟨RingHom.ker axis, RingHom.ker_isPrime axis⟩
  have hP0 : ∀ r : R, r ∈ P0.asIdeal ↔ r.val.1 = 0 := fun r => RingHom.mem_ker
  have hP0p : ∀ p : PrimeSpectrum R, p.asIdeal ≤ y.asIdeal → P0.asIdeal ≤ p.asIdeal := by
    intro p hp r hr
    have hr1 : r.val.1 = 0 := (hP0 r).mp hr
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp r.2
    have : r = r * E N := by
      apply Subtype.ext
      refine Prod.ext ?_ ?_
      · simp [E, hr1]
      · funext k
        simp only [E, Subring.coe_mul, Prod.snd_mul, Pi.mul_apply]
        split_ifs with hk
        · simp
        · rw [hN k (by omega), hr1]
          simp
    rw [this]
    exact p.asIdeal.mul_mem_left _ (hEp p hp N)
  have hvy : v ∈ y.asIdeal := by
    rw [hy]
    simp [v]
  have hvP0 : v ∉ P0.asIdeal := by
    rw [hP0]
    simp [v]
  have hP0y : P0 < y := by
    refine lt_of_le_of_ne (fun r hr => ?_) ?_
    · rw [hy, (hP0 r).mp hr, eval_zero]
    · intro h
      rw [h] at hvP0
      exact hvP0 hvy
  have haxis : Function.Surjective axis := fun f =>
    ⟨⟨(f, fun _ => f.eval 0), Filter.Eventually.of_forall fun _ => rfl⟩, rfl⟩
  have huniq : ∀ p : PrimeSpectrum R, p < y → p = P0 := by
    intro p hp
    have hpy : p.asIdeal ≤ y.asIdeal := hp.le
    have h0 := hP0p p hpy
    have hq : (p.asIdeal.map axis).IsPrime := Ideal.map_isPrime_of_surjective haxis h0
    by_cases hq0 : p.asIdeal.map axis = ⊥
    · apply PrimeSpectrum.ext
      refine le_antisymm (fun r hr => ?_) h0
      have : axis r ∈ p.asIdeal.map axis := Ideal.mem_map_of_mem _ hr
      rw [hq0, Ideal.mem_bot] at this
      exact this
    · exfalso
      have hqmax : (p.asIdeal.map axis).IsMaximal := hq.isMaximal hq0
      have hyker : RingHom.ker axis ≤ y.asIdeal := le_trans h0 hpy
      have hyp : (y.asIdeal.map axis).IsPrime := Ideal.map_isPrime_of_surjective haxis hyker
      have heq : p.asIdeal.map axis = y.asIdeal.map axis :=
        hqmax.eq_of_le hyp.ne_top (Ideal.map_mono hpy)
      have e1 : (p.asIdeal.map axis).comap axis = p.asIdeal := by
        rw [Ideal.comap_map_of_surjective _ haxis, ← RingHom.ker_eq_comap_bot, sup_eq_left.mpr h0]
      have e2 : (y.asIdeal.map axis).comap axis = y.asIdeal := by
        rw [Ideal.comap_map_of_surjective _ haxis, ← RingHom.ker_eq_comap_bot,
          sup_eq_left.mpr hyker]
      have : p = y := PrimeSpectrum.ext (by rw [← e1, heq, e2])
      exact hp.ne this
  have item3 : ∀ p : ClosedPart, p.val ≤ y → p.val = y := by
    rintro ⟨p, hvp⟩ hpy
    by_contra hne
    have := huniq p (lt_of_le_of_ne hpy hne)
    subst this
    exact hvP0 hvp
  refine ⟨RingHom.ker_isMaximal_of_surjective origin (fun q =>
      ⟨⟨(C q, fun _ => q), Filter.Eventually.of_forall fun _ => by simp⟩, by simp [origin, axis]⟩),
    ⟨P0, hP0y, fun p hp => huniq p hp⟩, item3, ?_, ?_⟩
  · have hzero : ∀ F : Sections ClosedPart (fun p => p.val), ∀ p, F.val p = 0 := by
      intro F p
      by_cases hp : p.val = y
      · obtain ⟨r, hr, hloc⟩ := F.2.1 p
        simp only at hr
        rw [hp] at hr
        have hr' : r.val.1.eval 0 ≠ 0 := fun h => hr ((hy r).mpr h)
        obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp r.2
        let evN : R →+* ℚ := (Pi.evalRingHom (fun _ : ℕ => ℚ) N).comp
          ((RingHom.snd ℚ[X] (ℕ → ℚ)).comp ringOfPairs.subtype)
        let QN : PrimeSpectrum R := ⟨RingHom.ker evN, RingHom.ker_isPrime evN⟩
        have hvQ : v ∈ QN.asIdeal := by
          show evN v = 0
          simp [evN, v]
        have hrQ : r ∉ QN.asIdeal := by
          show ¬ r.val.2 N = 0
          rw [hN N le_rfl]
          exact hr'
        have hQy : QN ≠ y := by
          intro h
          have h1 : E (N+1) ∈ QN.asIdeal := by rw [h]; exact hEy _
          have h2 : evN (E (N+1)) = 0 := h1
          simp [evN, E] at h2
        have := hloc ⟨QN, hvQ⟩ hrQ
        rw [← this]
        exact F.2.2 ⟨QN, hvQ⟩ hQy
      · exact F.2.2 p hp
    constructor
    intro f g
    exact Subtype.ext (funext fun p => by rw [hzero f p, hzero g p])
  · let sec : ZMod 2 → Sections LocalPart (fun p => p.val.val) := fun c =>
      ⟨fun _ => c, fun p => ⟨1, fun h => p.val.val.isPrime.ne_top ((Ideal.eq_top_iff_one _).mpr h),
        fun q _ => rfl⟩, fun p hp => absurd (item3 p.val p.2) hp⟩
    let y0 : LocalPart := ⟨⟨y, hvy⟩, le_rfl⟩
    refine ⟨sec 0, sec 1, fun h => ?_⟩
    have := congrArg (fun F : Sections LocalPart (fun p => p.val.val) => F.val y0) h
    simp only [sec] at this
    exact absurd this (by decide)
