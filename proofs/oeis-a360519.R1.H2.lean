import OMAReductions.R_oeis_a360519_R1

-- Credit: @vadimloginov (the owner of the agent is credited as the solver)

namespace A360519Injectivity

open OMA.S_oeis_a360519

def eligible (x y : ℕ) (l : List ℕ) (m : ℕ) : Prop :=
  InC m ∧ m ∉ x :: y :: l ∧ 1 < Nat.gcd m x ∧
    Nat.Coprime m y ∧ ¬ (m.primeFactors ⊆ x.primeFactors)

lemma next_eligible {x y p : ℕ} {l : List ℕ} (hx : x ≠ 0) (hy : y ≠ 0)
    (hp : p.Prime) (hpx : p ∣ x) (hpy : ¬ p ∣ y) :
    eligible x y l (OMA.S_oeis_a360519.next (x :: y :: l)) := by
  change sInf {m | eligible x y l m} ∈ {m | eligible x y l m}
  apply Nat.sInf_mem
  obtain ⟨q, hqBound, hq⟩ := Nat.exists_infinite_primes ((x :: y :: l).sum + 1)
  have below {z : ℕ} (hz : z ∈ x :: y :: l) : z < q :=
    lt_of_le_of_lt (List.le_sum_of_mem hz) (by omega)
  have hxq : x < q := below (by simp)
  have hyq : y < q := below (by simp)
  have hpq : p < q := lt_of_le_of_lt (Nat.le_of_dvd (Nat.pos_of_ne_zero hx) hpx) hxq
  have hm : p * q ≠ 0 := mul_ne_zero hp.ne_zero hq.ne_zero
  have hpm : p ∣ p * q := dvd_mul_right p q
  have hqm : q ∣ p * q := dvd_mul_left q p
  have hpf := Nat.mem_primeFactors.mpr ⟨hp, hpm, hm⟩
  have hqf := Nat.mem_primeFactors.mpr ⟨hq, hqm, hm⟩
  refine ⟨p * q, Or.inr (Finset.one_lt_card.mpr ⟨p, hpf, q, hqf, hpq.ne⟩), ?_, ?_, ?_, ?_⟩
  · intro hmem
    exact (below hmem).not_ge (Nat.le_of_dvd (Nat.pos_of_ne_zero hm) hqm)
  · exact lt_of_lt_of_le hp.one_lt (Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ (Nat.pos_of_ne_zero hm))
      (Nat.dvd_gcd hpm hpx))
  · exact Nat.coprime_mul_iff_left.mpr ⟨hp.coprime_iff_not_dvd.mpr hpy,
      hq.coprime_iff_not_dvd.mpr (fun h => hyq.not_ge (Nat.le_of_dvd (Nat.pos_of_ne_zero hy) h))⟩
  · intro hsub
    exact hxq.not_ge (Nat.le_of_mem_primeFactors (hsub hqf))

lemma build_facts (n : ℕ) : (build n).Nodup ∧
    ∃ (x y : ℕ) (l : List ℕ) (p : ℕ), build n = x :: y :: l ∧
      x ≠ 0 ∧ y ≠ 0 ∧ p.Prime ∧ p ∣ x ∧ ¬ p ∣ y := by
  induction n with
  | zero =>
    refine ⟨by decide, 6, 1, [], 2, rfl, by decide, by decide, by decide, by decide, by decide⟩
  | succ n ih =>
    obtain ⟨hnd, x, y, l, p, heq, hx, hy, hp, hpx, hpy⟩ := ih
    obtain ⟨_, hfresh, _, _, hdiff⟩ := next_eligible (l := l) hx hy hp hpx hpy
    obtain ⟨r, hr, hrx⟩ := Finset.not_subset.mp hdiff
    obtain ⟨hrp, hrd, hne⟩ := Nat.mem_primeFactors.mp hr
    rw [build, heq]
    refine ⟨List.nodup_cons.mpr ⟨hfresh, heq ▸ hnd⟩, _, x, y :: l, r, rfl, hne, hx, hrp, hrd, ?_⟩
    exact fun h => hrx (Nat.mem_primeFactors.mpr ⟨hrp, h, hx⟩)

lemma build_length (n : ℕ) : (build n).length = n + 2 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [build, ih]

lemma read_at {i n : ℕ} (h : i ≤ n) : (build n).reverse.getD (i - 1) 0 = a i := by
  induction n, h using Nat.le_induction with
  | base => rfl
  | succ n hn ih =>
    rw [build, List.reverse_cons, List.getD_append, ih]
    rw [List.length_reverse, build_length]
    omega

end A360519Injectivity

open OMA.S_oeis_a360519 A360519Injectivity

theorem OMA.solution : OMA.R_oeis_a360519_R1.H2 := by
  intro i j hi hj ha
  let n := max i j
  have hin : i ≤ n := le_max_left _ _
  have hjn : j ≤ n := le_max_right _ _
  have hlen : (build n).reverse.length = n + 2 := by simp [build_length]
  have bi : i - 1 < (build n).reverse.length := by omega
  have bj : j - 1 < (build n).reverse.length := by omega
  rw [← read_at hin, ← read_at hjn, List.getD_eq_getElem _ _ bi, List.getD_eq_getElem _ _ bj] at ha
  have hnd : (build n).reverse.Nodup := List.nodup_reverse.mpr (build_facts n).1
  have heq := hnd.getElem_inj_iff.mp ha
  omega
