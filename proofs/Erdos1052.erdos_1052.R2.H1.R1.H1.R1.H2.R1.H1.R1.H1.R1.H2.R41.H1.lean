import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R41

/-! Bounds for the odd prime powers of a unitary perfect number coprime to three. -/

namespace OMA.Erdos1052R41H1

open Finset

-- The denominator and numerator progressions start at 7 and 8, respectively.
def progression (b : ℕ) : ℕ → ℕ
  | 0 => 1
  | k + 1 => progression b k * (6 * k + b)

lemma progression_eq (b m : ℕ) :
    (∏ i : Fin m, (6 * (i : ℕ) + b)) = progression b m := by
  rw [Fin.prod_univ_eq_prod_range (fun i => 6 * i + b)]
  induction m with
  | zero => simp [progression]
  | succ m ih => rw [prod_range_succ, progression, ih]

lemma sorted_product_bound (Q : Finset ℕ) (hQ : ∀ q ∈ Q, 1 < q ∧ q % 6 = 1) :
    (∏ q ∈ Q, (1 + q)) * progression 7 Q.card ≤ (∏ q ∈ Q, q) * progression 8 Q.card := by
  let f := Q.orderEmbOfFin rfl
  have hmem (i : Fin Q.card) : f i ∈ Q := Q.orderEmbOfFin_mem rfl i
  have hindex (j : ℕ) (hj : j < Q.card) : 6 * j + 7 ≤ f ⟨j, hj⟩ := by
    induction j with
    | zero =>
      have := hQ _ (hmem ⟨0, hj⟩)
      omega
    | succ j ih =>
      have hj' : j < Q.card := by omega
      have hlt : f ⟨j, hj'⟩ < f ⟨j + 1, hj⟩ := f.strictMono (by exact Nat.lt_succ_self j)
      have hprev := ih hj'
      have hmod := (hQ _ (hmem ⟨j + 1, hj⟩)).2
      have hmod' := (hQ _ (hmem ⟨j, hj'⟩)).2
      omega
  have hprod (g : ℕ → ℕ) : (∏ i : Fin Q.card, g (f i)) = ∏ q ∈ Q, g q := by
    calc
      _ = ∏ q ∈ univ.map f.toEmbedding, g q := (prod_map _ _ _).symm
      _ = _ := by rw [Q.map_orderEmbOfFin_univ rfl]
  have hpoint (i : Fin Q.card) :
      (1 + f i) * (6 * (i : ℕ) + 7) ≤ f i * (6 * (i : ℕ) + 8) := by
    have := hindex i.val i.isLt
    nlinarith only [this]
  have h := prod_le_prod (s := (univ : Finset (Fin Q.card)))
    (fun i _ => Nat.zero_le ((1 + f i) * (6 * (i : ℕ) + 7))) (fun i _ => hpoint i)
  have hid : (∏ i : Fin Q.card, f i) = ∏ q ∈ Q, q := hprod id
  simpa only [prod_mul_distrib, hprod (fun q => 1 + q), hid, progression_eq] using h

-- Clear the denominators in the bound for every possible component count.
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
lemma finite_bound :
    ∀ a ∈ range 49, ∀ m ∈ range (a + 2),
      (if a = 0 then 1 else 1 + 2 ^ a) * progression 8 m <
        (2 * 2 ^ a) * progression 7 m := by
  decide +kernel

end OMA.Erdos1052R41H1

open Finset OMA.Erdos1052R41H1 OMA.R_Erdos1052_erdos_1052_R2

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R41.H1 := by
  intro n hn hn3
  rw [← Nat.factorization_def n Nat.prime_two]
  let a := n.factorization 2
  change Even a ∧ 50 ≤ a ∧ _
  have hn3' : ¬ 3 ∣ 2 * n := fun h =>
    hn3 ((Nat.prime_three.dvd_mul.mp h).resolve_left (by decide))
  have residue (q : ℕ) (hd : q ∣ n) (hs : 1 + q ∣ 2 * n) : q % 3 = 1 := by
    have h0 : ¬ 3 ∣ q := fun h => hn3 (h.trans hd)
    have h2 : ¬ 3 ∣ 1 + q := fun h => hn3' (h.trans hs)
    omega
  obtain ⟨Q, hodd, _, hself, hsum⟩ := odd_component_data hn
  let t := if a = 0 then 1 else 1 + 2 ^ a
  let d := ∏ q ∈ Q, q
  let s := ∏ q ∈ Q, (1 + q)
  change n = 2 ^ a * d at hself
  change t * s = 2 * n at hsum
  have he : Even a := by
    by_contra h
    have ho := Nat.not_even_iff_odd.mp h
    have ha : a ≠ 0 := fun h0 => h (h0 ▸ Even.zero)
    have ht : 3 ∣ t := by
      dsimp only [t]
      rw [if_neg ha, add_comm]
      simpa using ho.nat_add_dvd_pow_add_pow 2 1
    exact hn3' (hsum ▸ dvd_mul_of_dvd_left ht s)
  refine ⟨he, ?_, ?_⟩
  · have hs : s ∣ 2 * n := hsum ▸ dvd_mul_left s t
    have hd : d ∣ n := hself ▸ dvd_mul_left d (2 ^ a)
    have hQ (q : ℕ) (hq : q ∈ Q) : 1 < q ∧ q % 6 = 1 := by
      have hr := residue q ((dvd_prod_of_mem (fun x : ℕ => x) hq).trans hd)
        ((dvd_prod_of_mem (fun x : ℕ => 1 + x) hq).trans hs)
      obtain ⟨⟨k, hk⟩, h3⟩ := hodd q hq
      omega
    -- Each odd component supplies one factor of two in the divisor sum.
    have hpow : 2 ^ Q.card ∣ s := by
      change 2 ^ Q.card ∣ ∏ q ∈ Q, (1 + q)
      rw [← prod_const]
      apply prod_dvd_prod_of_dvd
      intro q hq
      obtain ⟨k, hk⟩ := (hodd q hq).1
      omega
    have count := (Nat.prime_two.pow_dvd_iff_le_factorization
      (Nat.mul_ne_zero (by decide : 2 ≠ 0) hn.2.ne')).mp (hpow.trans hs)
    rw [Nat.factorization_mul (by decide : 2 ≠ 0) hn.2.ne', Finsupp.add_apply,
      Nat.prime_two.factorization_self] at count
    change Q.card ≤ 1 + a at count
    by_contra! hsmall
    have ha : a < 49 := by obtain ⟨k, hk⟩ := he; omega
    have hcert := finite_bound a (mem_range.mpr ha) Q.card (mem_range.mpr (by omega))
    have hsorted := sorted_product_bound Q hQ
    change s * progression 7 Q.card ≤ d * progression 8 Q.card at hsorted
    have hdpos : 0 < d := prod_pos fun q hq => lt_of_lt_of_le (by decide : 0 < 3) (hodd q hq).2
    have hlt : t * s * progression 7 Q.card < (2 * 2 ^ a) * d * progression 7 Q.card := calc
      _ = t * (s * progression 7 Q.card) := by ac_rfl
      _ ≤ t * (d * progression 8 Q.card) := Nat.mul_le_mul_left t hsorted
      _ = (t * progression 8 Q.card) * d := by ac_rfl
      _ < ((2 * 2 ^ a) * progression 7 Q.card) * d := Nat.mul_lt_mul_of_pos_right hcert hdpos
      _ = _ := by ac_rfl
    have hbal : t * s = (2 * 2 ^ a) * d :=
      hsum.trans ((congrArg (fun v => 2 * v) hself).trans (Nat.mul_assoc _ _ _).symm)
    rw [hbal] at hlt
    exact Nat.lt_irrefl _ hlt
  · intro p hp _
    obtain ⟨hpos, hbal⟩ := sum_udiv_of_isUnitaryPerfect hn
    rw [sum_udiv_eq_prod hpos.ne'] at hbal
    apply residue _ (Nat.ordProj_dvd n p)
    rw [← hbal]
    exact dvd_prod_of_mem _ hp
