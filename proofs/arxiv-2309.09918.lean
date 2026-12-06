import OMAStatements.S_arxiv_2309_09918

namespace OMA.CF2309

open OMA.S_arxiv_2309_09918

/-- A nonzero integer stays nonzero in `ℚ`. -/
theorem castNe (n : ℤ) (h : n ≠ 0) : (n : ℚ) ≠ 0 := by exact_mod_cast h

/-- An odd integer is nonzero. -/
theorem oddNe (n k : ℤ) (h : n = 2 * k + 1) : n ≠ 0 := by omega

/-- One step of a continued fraction, on a fraction of integers. -/
theorem cfStepZ (a p q : ℤ) (hp : p ≠ 0) :
    (a : ℚ) + 1 / ((p : ℚ) / (q : ℚ)) = ((a * p + q : ℤ) : ℚ) / (p : ℚ) := by
  have hp' : (p : ℚ) ≠ 0 := castNe p hp
  push_cast
  rw [one_div_div, add_div, mul_div_assoc, div_self hp', mul_one]

theorem cfCons (a b : ℤ) (l : List ℤ) : cf (a :: b :: l) = (a : ℚ) + 1 / cf (b :: l) := by
  simp only [cf]

theorem cf2 (a b : ℤ) (hb : b ≠ 0) :
    cf [a, b] = ((a * b + 1 : ℤ) : ℚ) / (b : ℚ) := by
  have h := cfStepZ a b 1 hb
  rw [cfCons]
  simp only [cf]
  simpa using h

theorem cf3 (a b c : ℤ) (hc : c ≠ 0) (h1 : b * c + 1 ≠ 0) :
    cf [a, b, c] = ((a * (b * c + 1) + c : ℤ) : ℚ) / ((b * c + 1 : ℤ) : ℚ) := by
  rw [cfCons, cf2 b c hc]
  exact cfStepZ a (b * c + 1) c h1

theorem cf4 (a b c d : ℤ) (hd : d ≠ 0) (h1 : c * d + 1 ≠ 0) (h2 : b * (c * d + 1) + d ≠ 0) :
    cf [a, b, c, d] = ((a * (b * (c * d + 1) + d) + (c * d + 1) : ℤ) : ℚ) /
      ((b * (c * d + 1) + d : ℤ) : ℚ) := by
  rw [cfCons, cf3 b c d hd h1]
  exact cfStepZ a (b * (c * d + 1) + d) (c * d + 1) h2

theorem cf5 (a b c d e : ℤ) (he : e ≠ 0) (h1 : d * e + 1 ≠ 0) (h2 : c * (d * e + 1) + e ≠ 0)
    (h3 : b * (c * (d * e + 1) + e) + (d * e + 1) ≠ 0) :
    cf [a, b, c, d, e] =
      ((a * (b * (c * (d * e + 1) + e) + (d * e + 1)) + (c * (d * e + 1) + e) : ℤ) : ℚ) /
      ((b * (c * (d * e + 1) + e) + (d * e + 1) : ℤ) : ℚ) := by
  rw [cfCons, cf4 b c d e he h1 h2]
  exact cfStepZ a (b * (c * (d * e + 1) + e) + (d * e + 1)) (c * (d * e + 1) + e) h3

/-- Equality of two integer fractions from the cross-multiplied integer identity. -/
theorem fracEq (p q r s : ℤ) (hq : q ≠ 0) (hs : s ≠ 0) (h : p * s = r * q) :
    (p : ℚ) / (q : ℚ) = (r : ℚ) / (s : ℚ) := by
  rw [div_eq_div_iff (castNe q hq) (castNe s hs)]
  exact_mod_cast h

end OMA.CF2309

open OMA.S_arxiv_2309_09918 OMA.CF2309

theorem OMA.solution : type_of% @OMA.S_arxiv_2309_09918.main := by
  intro w v u h
  simp only [le_abs] at h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- case 1: v, u > 0
    intro hv hu
    refine ⟨rfl, ?_⟩
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    omega
  · -- case 2: v = 1, u ≤ -2
    intro hv hu
    subst hv
    refine ⟨?_, ?_⟩
    · have hc : 2 * u ≠ 0 := by omega
      have h1 : 1 * (2 * u) + 1 ≠ 0 := by omega
      have hb : -2 * u - 1 ≠ 0 := by omega
      rw [cf3 (2 * w) 1 (2 * u) hc h1, cf2 (2 * w + 1) (-2 * u - 1) hb]
      exact fracEq _ _ _ _ h1 hb (by ring)
    · intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      omega
  · -- case 3: v ≥ 2, u = -1 (so w = 1)
    intro hv hu
    subst hu
    obtain rfl : w = 1 := by omega
    refine ⟨?_, ?_⟩
    · have hc : (2 : ℤ) * (-1) ≠ 0 := by omega
      have h1 : v * (2 * (-1)) + 1 ≠ 0 := by omega
      have hc' : (2 : ℤ) ≠ 0 := by omega
      have h1' : (v - 1) * 2 + 1 ≠ 0 := by omega
      rw [cf3 (2 * 1) v (2 * (-1)) hc h1, cf3 2 (v - 1) 2 hc' h1']
      exact fracEq _ _ _ _ h1 h1' (by ring)
    · intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      omega
  · -- case 4: v ≥ 2, u ≤ -2
    intro hv hu
    refine ⟨?_, ?_⟩
    · have hc : 2 * u ≠ 0 := by omega
      have h1 : v * (2 * u) + 1 ≠ 0 := oddNe _ (v * u) (by ring)
      have hd : -2 * u - 1 ≠ 0 := by omega
      have h1' : 1 * (-2 * u - 1) + 1 ≠ 0 := by omega
      have h2' : (v - 1) * (1 * (-2 * u - 1) + 1) + (-2 * u - 1) ≠ 0 :=
        oddNe _ (-(u * v) - 1) (by ring)
      rw [cf3 (2 * w) v (2 * u) hc h1, cf4 (2 * w) (v - 1) 1 (-2 * u - 1) hd h1' h2']
      exact fracEq _ _ _ _ h1 h2' (by ring)
    · intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      omega
  · -- case 5: v = -1, u ≥ 2
    intro hv hu
    subst hv
    refine ⟨?_, ?_⟩
    · have hc : 2 * u ≠ 0 := by omega
      have h1 : -1 * (2 * u) + 1 ≠ 0 := by omega
      have hc' : 2 * u - 2 ≠ 0 := by omega
      have h1' : 1 * (2 * u - 2) + 1 ≠ 0 := by omega
      rw [cf3 (2 * w) (-1) (2 * u) hc h1, cf3 (2 * w - 2) 1 (2 * u - 2) hc' h1']
      exact fracEq _ _ _ _ h1 h1' (by ring)
    · intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      omega
  · -- case 6: v = -2, u ≥ 2
    intro hv hu
    subst hv
    refine ⟨?_, ?_⟩
    · have hc : 2 * u ≠ 0 := by omega
      have h1 : -2 * (2 * u) + 1 ≠ 0 := by omega
      have hc' : 2 * u - 1 ≠ 0 := by omega
      have h1' : 2 * (2 * u - 1) + 1 ≠ 0 := by omega
      rw [cf3 (2 * w) (-2) (2 * u) hc h1, cf3 (2 * w - 1) 2 (2 * u - 1) hc' h1']
      exact fracEq _ _ _ _ h1 h1' (by ring)
    · intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      omega
  · -- case 7: v ≤ -3, u ≥ 2
    intro hv hu
    refine ⟨?_, ?_⟩
    · have hc : 2 * u ≠ 0 := by omega
      have h1 : v * (2 * u) + 1 ≠ 0 := oddNe _ (v * u) (by ring)
      have he : 2 * u - 1 ≠ 0 := by omega
      have h1' : 1 * (2 * u - 1) + 1 ≠ 0 := by omega
      have h2' : (-v - 2) * (1 * (2 * u - 1) + 1) + (2 * u - 1) ≠ 0 :=
        oddNe _ (-(u * v) - u - 1) (by ring)
      have h3' : 1 * ((-v - 2) * (1 * (2 * u - 1) + 1) + (2 * u - 1)) + (1 * (2 * u - 1) + 1) ≠ 0 :=
        oddNe _ (-(u * v) - 1) (by ring)
      rw [cf3 (2 * w) v (2 * u) hc h1,
        cf5 (2 * w - 1) 1 (-v - 2) 1 (2 * u - 1) he h1' h2' h3']
      exact fracEq _ _ _ _ h1 h3' (by ring)
    · intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      omega
  · -- case 8: v = -1, u ≤ -2
    intro hv hu
    subst hv
    refine ⟨?_, ?_⟩
    · have hc : 2 * u ≠ 0 := by omega
      have h1 : -1 * (2 * u) + 1 ≠ 0 := by omega
      have hb : -2 * u + 1 ≠ 0 := by omega
      rw [cf3 (2 * w) (-1) (2 * u) hc h1, cf2 (2 * w - 1) (-2 * u + 1) hb]
      exact fracEq _ _ _ _ h1 hb (by ring)
    · intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      omega
  · -- case 9: v ≤ -2, u = -1 (so w = 1)
    intro hv hu
    subst hu
    obtain rfl : w = 1 := by omega
    refine ⟨?_, ?_⟩
    · have hc : (2 : ℤ) * (-1) ≠ 0 := by omega
      have h1 : v * (2 * (-1)) + 1 ≠ 0 := by omega
      have hd : (2 : ℤ) ≠ 0 := by omega
      have h1' : (-v - 1) * 2 + 1 ≠ 0 := by omega
      have h2' : 1 * ((-v - 1) * 2 + 1) + 2 ≠ 0 := by omega
      rw [cf3 (2 * 1) v (2 * (-1)) hc h1, cf4 1 1 (-v - 1) 2 hd h1' h2']
      exact fracEq _ _ _ _ h1 h2' (by ring)
    · intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      omega
  · -- case 10: v ≤ -2, u ≤ -2
    intro hv hu
    refine ⟨?_, ?_⟩
    · have hc : 2 * u ≠ 0 := by omega
      have h1 : v * (2 * u) + 1 ≠ 0 := oddNe _ (v * u) (by ring)
      have hd : -2 * u ≠ 0 := by omega
      have h1' : (-v - 1) * (-2 * u) + 1 ≠ 0 := oddNe _ (u * v + u) (by ring)
      have h2' : 1 * ((-v - 1) * (-2 * u) + 1) + (-2 * u) ≠ 0 := oddNe _ (u * v) (by ring)
      rw [cf3 (2 * w) v (2 * u) hc h1, cf4 (2 * w - 1) 1 (-v - 1) (-2 * u) hd h1' h2']
      exact fracEq _ _ _ _ h1 h2' (by ring)
    · intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      omega
