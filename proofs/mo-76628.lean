import OMAStatements.S_mo_76628
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_76628.main := by
  intro d hd h4 hdom hufd
  have hd5 : (5 : ℤ) ≤ d := by omega
  have hnorm : ∀ x : ℤ√(-(d : ℤ)), x.norm = x.re * x.re + d * (x.im * x.im) := by
    intro x
    rw [Zsqrtd.norm_def]; ring
  have hnn : ∀ x : ℤ√(-(d : ℤ)), 0 ≤ x.norm := by
    intro x; rw [hnorm]; nlinarith [mul_self_nonneg x.re, mul_self_nonneg x.im]
  have hn2 : ∀ x : ℤ√(-(d : ℤ)), x.norm ≠ 2 := by
    intro x hx
    rw [hnorm] at hx
    have h1 : x.im = 0 := by
      by_contra h
      have : 1 ≤ x.im * x.im := by
        have := mul_self_pos.mpr h; omega
      nlinarith [mul_self_nonneg x.re]
    rw [h1] at hx
    have : x.re * x.re = 2 := by simpa using hx
    have h2 : x.re ≤ 1 ∨ 2 ≤ x.re ∨ x.re ≤ -2 := by omega
    rcases h2 with h2 | h2 | h2
    · have : -1 ≤ x.re ∨ x.re ≤ -2 := by omega
      rcases this with h3 | h3 <;> nlinarith
    · nlinarith
    · nlinarith
  have hirr : Irreducible (2 : ℤ√(-(d : ℤ))) := by
    have h2norm : (2 : ℤ√(-(d : ℤ))).norm = 4 := by
      rw [hnorm]; simp
    refine ⟨?_, ?_⟩
    · intro hu
      rw [Zsqrtd.isUnit_iff_norm_isUnit, h2norm] at hu
      have := Int.isUnit_iff.mp hu
      omega
    · intro a b hab
      have h := Zsqrtd.norm_mul a b
      rw [← hab, h2norm] at h
      have ha := hnn a
      have hb := hnn b
      have ha2 := hn2 a
      have hb2 := hn2 b
      have : a.norm = 1 ∨ b.norm = 1 := by
        have : a.norm ∣ 4 := ⟨b.norm, h⟩
        have hle : a.norm ≤ 4 := Int.le_of_dvd (by norm_num) this
        generalize a.norm = m at *
        generalize b.norm = n at *
        interval_cases m <;> omega
      rcases this with h1 | h1
      · left; rw [Zsqrtd.isUnit_iff_norm_isUnit, h1]; simp
      · right; rw [Zsqrtd.isUnit_iff_norm_isUnit, h1]; simp
  have hprime : Prime (2 : ℤ√(-(d : ℤ))) := hirr.prime
  have hdiv : (2 : ℤ√(-(d : ℤ))) ∣ (⟨1, 1⟩ : ℤ√(-(d : ℤ))) * ⟨1, -1⟩ := by
    obtain ⟨k, hk⟩ : ∃ k : ℤ, (d : ℤ) + 1 = 2 * k := ⟨((d : ℤ) + 1) / 2, by omega⟩
    refine ⟨⟨k, 0⟩, ?_⟩
    ext <;> simp <;> omega
  rcases hprime.dvd_or_dvd hdiv with ⟨c, hc⟩ | ⟨c, hc⟩
  · have := congrArg Zsqrtd.im hc
    simp at this
    omega
  · have := congrArg Zsqrtd.im hc
    simp at this
    omega
