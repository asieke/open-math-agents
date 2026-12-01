import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R2_H2_R2_H3_R1_H2_R41

/-!
For a unitary perfect number prime to three, its odd components are distinct numbers
congruent to one modulo six. Their product of ratios is bounded by using the smallest
possible components, starting at seven. Cross multiplication keeps the bound in ℕ.
-/

namespace OMA.UnitaryModThree

open scoped BigOperators

-- Product of k terms beginning at t + b with step six.
def progression (b : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1
  | k + 1, t => (t + b) * progression b k (t + 6)

lemma progression_le (k t : ℕ) : progression 0 k t ≤ progression 1 k t := by
  induction k generalizing t with
  | zero => rfl
  | succ k ih => exact Nat.mul_le_mul (by omega) (ih (t + 6))

-- Removing the smallest component leaves room for the next term of the progression.
lemma odd_product_bound (k t : ℕ) (Q : Finset ℕ) (hc : Q.card ≤ k)
    (hq : ∀ q ∈ Q, t ≤ q ∧ q % 6 = 1) :
    (∏ q ∈ Q, (1 + q)) * progression 0 k t ≤
      (∏ q ∈ Q, q) * progression 1 k t := by
  induction k generalizing t Q with
  | zero =>
    have hQ : Q = ∅ := Finset.card_eq_zero.mp (by omega)
    simp [hQ, progression]
  | succ k ih =>
    by_cases hQ : Q.Nonempty
    · let m := Q.min' hQ
      have hm : m ∈ Q := Q.min'_mem hQ
      have hmin := hq m hm
      have hrest := ih (t + 6) (Q.erase m)
        (by rw [Finset.card_erase_of_mem hm]; omega) (by
          intro q h
          obtain ⟨hne, hmem⟩ := Finset.mem_erase.mp h
          have hle : m ≤ q := Q.min'_le q hmem
          obtain ⟨_, hmod⟩ := hq q hmem
          exact ⟨by omega, hmod⟩)
      have hpoint : (1 + m) * (t + 0) ≤ m * (t + 1) := by
        simp only [add_zero, Nat.add_mul, Nat.mul_add, one_mul, mul_one]
        omega
      rw [← Finset.mul_prod_erase Q (fun q => 1 + q) hm,
        ← Finset.mul_prod_erase Q (fun q => q) hm]
      simp only [progression]
      calc
        _ = ((1 + m) * (t + 0)) *
            ((∏ q ∈ Q.erase m, (1 + q)) * progression 0 k (t + 6)) := by ac_rfl
        _ ≤ _ := Nat.mul_le_mul hpoint hrest
        _ = _ := by ac_rfl
    · simpa only [Finset.not_nonempty_iff_eq_empty.mp hQ, Finset.prod_empty, one_mul]
        using (progression_le (k + 1) t)

lemma residue {n x : ℕ} (h3 : ¬ 3 ∣ n) (hx : x ∣ n) (hs : 1 + x ∣ 2 * n) :
    x % 3 = 1 := by
  have hz : ¬ 3 ∣ x := fun h => h3 (h.trans hx)
  have hneg : ¬ 3 ∣ 1 + x := fun h =>
    h3 ((Nat.prime_three.dvd_mul.mp (h.trans hs)).resolve_left (by decide))
  omega

lemma card_bound {n : ℕ} (hn : n ≠ 0) (Q : Finset ℕ)
    (hodd : ∀ q ∈ Q, Odd q) (hs : (∏ q ∈ Q, (1 + q)) ∣ 2 * n) :
    Q.card ≤ n.factorization 2 + 1 := by
  have hd : 2 ^ Q.card ∣ ∏ q ∈ Q, (1 + q) := by
    rw [← Finset.prod_const]
    exact Finset.prod_dvd_prod_of_dvd _ _ fun q hq =>
      (odd_one.add_odd (hodd q hq)).two_dvd
  have hle := (Nat.factorization_le_iff_dvd (pow_ne_zero _ (by decide))
    (mul_ne_zero (by decide) hn)).mpr (hd.trans hs) 2
  rw [Nat.prime_two.factorization_pow, Finsupp.single_eq_same,
    Nat.factorization_mul (by decide) hn, Finsupp.add_apply,
    Nat.prime_two.factorization_self] at hle
  omega

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
lemma finite_bound : ∀ i : Fin 50, Even i.val →
    (if i.val = 0 then 1 else 1 + 2 ^ i.val) * progression 1 (i.val + 1) 7 <
      (2 * 2 ^ i.val) * progression 0 (i.val + 1) 7 := by
  decide +kernel

end OMA.UnitaryModThree

open OMA.R_Erdos1052_erdos_1052_R2
open OMA.UnitaryModThree

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R2_H2_R2_H3_R1_H2_R41.H1 := by
  intro n hn h3
  rw [← Nat.factorization_def n Nat.prime_two]
  let a := n.factorization 2
  let seed := if a = 0 then 1 else 1 + 2 ^ a
  obtain ⟨Q, hodd, _, hnprod, hsum⟩ := odd_component_data hn
  change n = 2 ^ a * (∏ q ∈ Q, q) at hnprod
  change seed * (∏ q ∈ Q, (1 + q)) = 2 * n at hsum
  have hd : (∏ q ∈ Q, q) ∣ n := (dvd_mul_left _ _).trans hnprod.symm.dvd
  have hs : (∏ q ∈ Q, (1 + q)) ∣ 2 * n := hsum ▸ dvd_mul_left _ _
  have he : Even a := by
    by_contra h
    have ho := Nat.not_even_iff_odd.mp h
    have ha : a ≠ 0 := by
      intro e
      simp [e] at ho
    have hseed : 3 ∣ seed := by
      simpa [seed, ha, add_comm] using ho.nat_add_dvd_pow_add_pow 2 1
    have hdiv : 3 ∣ 2 * n := hsum ▸ dvd_mul_of_dvd_left hseed _
    exact h3 ((Nat.prime_three.dvd_mul.mp hdiv).resolve_left (by decide))
  refine ⟨he, ?_, ?_⟩
  · change 50 ≤ a
    by_contra! hsmall
    have hc := card_bound hn.2.ne' Q (fun q hq => (hodd q hq).1) hs
    have hgrid : ∀ q ∈ Q, 7 ≤ q ∧ q % 6 = 1 := by
      intro q hq
      have hq3 := residue h3 ((Finset.dvd_prod_of_mem (fun x : ℕ => x) hq).trans hd)
        ((Finset.dvd_prod_of_mem (fun x => 1 + x) hq).trans hs)
      obtain ⟨⟨r, hr⟩, hlo⟩ := hodd q hq
      omega
    have hbound := odd_product_bound (a + 1) 7 Q hc hgrid
    have hstrict := finite_bound ⟨a, hsmall⟩ he
    change seed * progression 1 (a + 1) 7 < (2 * 2 ^ a) * progression 0 (a + 1) 7 at hstrict
    have hpos : 0 < ∏ q ∈ Q, q := Finset.prod_pos fun q hq => by
      have := (hodd q hq).2
      omega
    have hfalse : (2 * n) * progression 0 (a + 1) 7 < (2 * n) * progression 0 (a + 1) 7 := calc
      _ = seed * ((∏ q ∈ Q, (1 + q)) * progression 0 (a + 1) 7) := by rw [← hsum, mul_assoc]
      _ ≤ seed * ((∏ q ∈ Q, q) * progression 1 (a + 1) 7) := Nat.mul_le_mul_left _ hbound
      _ = (∏ q ∈ Q, q) * (seed * progression 1 (a + 1) 7) := by ac_rfl
      _ < (∏ q ∈ Q, q) * ((2 * 2 ^ a) * progression 0 (a + 1) 7) :=
        Nat.mul_lt_mul_of_pos_left hstrict hpos
      _ = (2 * (2 ^ a * ∏ q ∈ Q, q)) * progression 0 (a + 1) 7 := by ac_rfl
      _ = _ := by rw [← hnprod]
    exact (Nat.lt_irrefl _) hfalse
  · intro p hp _
    apply residue h3
    · exact (Finset.dvd_prod_of_mem (fun x => x ^ n.factorization x) hp).trans
        (prod_primeFactors_pow_self hn.2.ne').dvd
    · have htotal := (sum_udiv_of_isUnitaryPerfect hn).2
      rw [sum_udiv_eq_prod hn.2.ne'] at htotal
      exact (Finset.dvd_prod_of_mem (fun x => 1 + x ^ n.factorization x) hp).trans htotal.dvd
