import OMAStatements.S_mo_264315

/-!
# A uniform quadratic congruence estimate for the reduced form count

Source https://mathoverflow.net/questions/264315 (Will Jagy)

We bound the number of reduced triples even before imposing primitivity.
The input from arithmetic is uniform in both lower coefficients of a
monic quadratic F. If R(n) counts its roots modulo n, we prove

  ∑_{n ≤ X} R(n) ≤ X ∑_{squarefree r ≤ X} 1/r.

At p, majorize R(p^i) by one plus the cumulative sum of nonnegative
increments g(j) with ∑ g(j)/p^j ≤ 1/p. A repeated root costs p−1 at
level two, then we rescale and apply the same argument to a new monic
quadratic. In the global sum all positive levels can therefore be paid
for by the single squarefree factor p. This includes the prime two,
arbitrary conductors, and even polynomials with zero discriminant.

The argument is independent of class number formulas and of the
continued fraction period estimates of Hickerson and Cohn mentioned
in the question.
-/

namespace MonicCount
open Finset OMA.S_mo_264315
noncomputable section

structure Quad where
  u : ℤ
  v : ℤ

def F (f : Quad) (x : ℤ) := x^2 + f.u*x + f.v
def roots (f : Quad) (n : ℕ) := (range n).filter fun x : ℕ => (n:ℤ) ∣ F f x
def R (f : Quad) (n : ℕ) := (roots f n).card

variable {p n m x y k : ℕ} {f : Quad}

theorem mem_roots : x ∈ roots f n ↔ x < n ∧ (n:ℤ) ∣ F f x := by
  simp [roots]

theorem root_one (f : Quad) : R f 1 = 1 := by simp [R,roots]

theorem diff (f : Quad) (x y : ℤ) :
    F f y - F f x = (y-x)*(y+x+f.u) := by unfold F; ring

theorem mod_mem (h : (n:ℤ) ∣ F f x) (hn : 0 < n) : x%n ∈ roots f n := by
  refine mem_roots.mpr ⟨Nat.mod_lt _ hn,?_⟩
  have hv : (n:ℤ) ∣ (x:ℤ) - ↑(x%n) := Nat.modEq_iff_dvd.mp (Nat.mod_mod x n)
  have ht : (n:ℤ) ∣ F f x - F f (x%n : ℕ) := by
    rw [diff]
    exact dvd_mul_of_dvd_left hv _
  simpa using dvd_sub h ht

theorem crt (hc : m.Coprime n) (hm : 0 < m) (hn : 0 < n) :
    R f (m*n) ≤ R f m * R f n := by
  unfold R
  rw [← card_product]
  apply card_le_card_of_injOn (fun x => (x%m,x%n))
  · intro x hx
    have h := (mem_roots.mp hx).2
    rw [Nat.cast_mul] at h
    exact mem_product.mpr ⟨mod_mem ((dvd_mul_right _ _).trans h) hm,
      mod_mem ((dvd_mul_left _ _).trans h) hn⟩
  · intro x hx y hy h
    have h₁ : x ≡ y [MOD m] := congrArg Prod.fst h
    have h₂ : x ≡ y [MOD n] := congrArg Prod.snd h
    have he : x ≡ y [MOD m*n] := by
      rw [Nat.modEq_iff_dvd,Int.natCast_dvd]
      apply hc.mul_dvd_of_dvd_of_dvd
      · exact Int.natCast_dvd.mp (Nat.modEq_iff_dvd.mp h₁)
      · exact Int.natCast_dvd.mp (Nat.modEq_iff_dvd.mp h₂)
    exact he.eq_of_lt_of_lt (mem_roots.mp hx).1 (mem_roots.mp hy).1

def Singular (f : Quad) (p : ℕ) (x : ℕ) :=
  x ∈ roots f p ∧ (p:ℤ) ∣ 2*x + f.u

theorem reduce_root (hk : 0 < k) (hy : y ∈ roots f (p^k)) :
    (p:ℤ) ∣ F f y := by
  have h := (mem_roots.mp hy).2
  rw [Nat.cast_pow] at h
  exact (dvd_pow_self _ hk.ne').trans h

theorem simple (hp : p.Prime) (hk : 0 < k) (hs : ¬ ∃ x, Singular f p x) :
    R f (p^k) ≤ 2 := by
  by_cases he : (roots f (p^k)).Nonempty
  · obtain ⟨x,hx⟩ := he
    have hq : ¬ (p:ℤ) ∣ 2*x + f.u := by
      intro h
      apply hs
      refine ⟨x%p,mod_mem (reduce_root hk hx) hp.pos,?_⟩
      have hv : (p:ℤ) ∣ (x:ℤ) - ↑(x%p) := Nat.modEq_iff_dvd.mp (Nat.mod_mod x p)
      rw [show 2*(↑(x%p):ℤ) + f.u = 2*x + f.u - 2*(x - ↑(x%p)) by ring]
      exact dvd_sub h (dvd_mul_of_dvd_right hv _)
    have swap : ∀ y ∈ roots f (p^k), y ≠ x → ((p:ℤ)^k ∣ (y:ℤ)+x+f.u) := by
      intro y hy hn
      have hd := dvd_sub (mem_roots.mp hy).2 (mem_roots.mp hx).2
      rw [Nat.cast_pow,diff] at hd
      have hpr := Nat.prime_iff_prime_int.mp hp
      by_cases ha : (p:ℤ) ∣ (y:ℤ) - x
      · have hb : ¬ (p:ℤ) ∣ (y:ℤ)+x+f.u := by
          intro hb
          apply hq
          rw [show 2*x + f.u = (y:ℤ)+x+f.u - (y-x) by ring]
          exact dvd_sub hb ha
        have ht := hpr.pow_dvd_of_dvd_mul_right k hb hd
        rw [← Nat.cast_pow,← Nat.modEq_iff_dvd] at ht
        exact (hn (ht.eq_of_lt_of_lt (mem_roots.mp hx).1 (mem_roots.mp hy).1).symm).elim
      · exact hpr.pow_dvd_of_dvd_mul_left k ha hd
    rw [R,show 2 = (univ : Finset Bool).card by simp]
    apply card_le_card_of_injOn (fun y => decide (y=x)) (fun _ _ => mem_univ _)
    intro y hy z hz e
    have he : y = x ↔ z = x := by simpa using e
    by_cases h : y = x
    · exact h.trans (he.mp h).symm
    have ht := dvd_sub (swap y hy h) (swap z hz (mt he.mpr h))
    rw [show (y:ℤ)+x+f.u-(z+x+f.u) = y-z by ring,← Nat.cast_pow,← Nat.modEq_iff_dvd] at ht
    exact (ht.eq_of_lt_of_lt (mem_roots.mp hz).1 (mem_roots.mp hy).1).symm
  · rw [not_nonempty_iff_eq_empty] at he
    simp [R,he]

end

/-! ## Descent at a repeated root -/

noncomputable section
variable {p k x y : ℕ} {f : Quad}

theorem same_residue (hp : p.Prime) (hx : Singular f p x)
    (h : (p:ℤ) ∣ F f y) : y%p = x := by
  have hx' := mem_roots.mp hx.1
  have hd : (p:ℤ) ∣ ((y:ℤ)-x)^2 := by
    rw [show ((y:ℤ)-x)^2 = F f y - F f x - (y-x)*(2*x+f.u) by unfold F; ring]
    exact dvd_sub (dvd_sub h hx'.2) (dvd_mul_of_dvd_right hx.2 _)
  have he := (Nat.prime_iff_prime_int.mp hp).dvd_of_dvd_pow hd
  have hv : x%p = y%p := Nat.modEq_iff_dvd.mpr he
  rw [← hv,Nat.mod_eq_of_lt hx'.1]

theorem single_residue (hp : p.Prime) (hx : Singular f p x) : R f p ≤ 1 := by
  have h : roots f p ⊆ {x} := by
    intro y hy
    obtain ⟨hl,hv⟩ := mem_roots.mp hy
    rw [mem_singleton,← Nat.mod_eq_of_lt hl]
    exact same_residue hp hx hv
  exact (card_le_card h).trans_eq (card_singleton x)

def descend (f : Quad) (p x : ℕ) : Quad :=
  ⟨(2*x + f.u)/p, F f x / (p:ℤ)^2⟩

theorem after_shift (hp : p.Prime) (hx : Singular f p x)
    (hy : y ∈ roots f (p^(k+2))) :
    y%p = x ∧ ((p^k:ℕ):ℤ) ∣ F (descend f p x) (y/p : ℕ) := by
  have hr := same_residue hp hx (reduce_root (by omega) hy)
  refine ⟨hr,?_⟩
  have he : (y:ℤ) = (x:ℤ) + p * ((y/p:ℕ):ℤ) := by
    exact_mod_cast (show y = x + p * (y/p) by rw [← hr,Nat.mod_add_div])
  have he' : F f y = F f x + ((p:ℤ)^2) *
      ((((y/p:ℕ):ℤ))^2 + ((2*(x:ℤ)+f.u)/p)*((y/p:ℕ):ℤ)) := by
    have ha := Int.ediv_mul_cancel hx.2
    unfold F
    rw [he]
    linear_combination - (p:ℤ) * ((y/p:ℕ):ℤ) * ha
  have hd := (mem_roots.mp hy).2
  rw [Nat.cast_pow,show k+2 = 2+k by omega,pow_add] at hd
  have h₂ : (p:ℤ)^2 ∣ F f x := by
    have ht := (dvd_mul_right _ _).trans hd
    rw [he',dvd_add_left (dvd_mul_right _ _)] at ht
    exact ht
  have h₃ : F f y = (p:ℤ)^2 * F (descend f p x) (y/p : ℕ) := by
    rw [he']
    simp only [F,descend]
    have ha := Int.ediv_mul_cancel h₂
    unfold F at ha
    linear_combination -ha
  have hp' := hp.pos
  rw [h₃,mul_dvd_mul_iff_left (by positivity : (p:ℤ)^2 ≠ 0)] at hd
  rw [Nat.cast_pow]
  exact hd

theorem lift_count (hp : p.Prime) (hx : Singular f p x) (k : ℕ) :
    R f (p^(k+2)) ≤ p * R (descend f p x) (p^k) := by
  unfold R
  rw [← card_range p,← card_product]
  simp only [card_range]
  apply card_le_card_of_injOn (fun y => (y/p/(p^k),y/p%(p^k)))
  · intro y hy
    have ht := after_shift hp hx hy
    refine mem_product.mpr ⟨mem_range.mpr ?_,mod_mem ht.2 (pow_pos hp.pos _)⟩
    rw [Nat.div_lt_iff_lt_mul (pow_pos hp.pos _),Nat.div_lt_iff_lt_mul hp.pos]
    exact (mem_roots.mp hy).1.trans_eq (by ring)
  · intro y hy z hz e
    have hm : y/p%(p^k) = z/p%(p^k) := congrArg Prod.snd e
    have hd : y/p/(p^k) = z/p/(p^k) := congrArg Prod.fst e
    have hv : y/p = z/p := by
      calc
        _ = y/p%(p^k) + p^k*(y/p/(p^k)) := (Nat.mod_add_div ..).symm
        _ = _ := by rw [hm,hd,Nat.mod_add_div]
    have h₁ := (after_shift hp hx hy).1
    have h₂ := (after_shift hp hx hz).1
    calc
      _ = y%p+p*(y/p) := (Nat.mod_add_div ..).symm
      _ = _ := by rw [hv,h₁,← h₂,Nat.mod_add_div]

end

/-! ## The weighted prime-power estimate -/

noncomputable section
variable {p k x L : ℕ} {f : Quad}

def I (k : ℕ) := Icc 1 k

theorem split_two (k : ℕ) (g : ℕ → ℝ) :
    (∑ j ∈ I (k+2), g j) = g 1 + g 2 + ∑ i ∈ I k, g (i+2) := by
  unfold I
  induction k with
  | zero => norm_num [sum_Icc_succ_top]
  | succ k ih =>
    rw [show k.succ+2 = k+2+1 by omega,sum_Icc_succ_top (by omega),ih,
      sum_Icc_succ_top (show 1 ≤ k+1 by omega) (fun i => g (i+2))]
    simp [add_assoc,add_comm,add_left_comm]

def LocalBound (f : Quad) (p L : ℕ) : Prop :=
  ∃ g : ℕ → ℝ, (∀ i, 0 ≤ g i) ∧
    (∑ j ∈ I L, g j / (p:ℝ)^j) ≤ (p:ℝ)⁻¹ ∧
    ∀ k ≤ L, (R f (p^k):ℝ) ≤ 1 + ∑ j ∈ I k, g j

theorem ordinary (h : ∀ k ≤ L, 0 < k → R f (p^k) ≤ 2) :
    LocalBound f p L := by
  refine ⟨fun i => if i = 1 then 1 else 0,fun i => by by_cases hi : i = 1 <;> simp [hi],?_,?_⟩
  · simp only [ite_div,zero_div,sum_ite_eq',pow_one,one_div]
    split <;> first | exact le_rfl | positivity
  · intro k hk
    by_cases hp : 0 < k
    · rw [sum_ite_eq',if_pos (show 1 ∈ I k from mem_Icc.mpr ⟨le_rfl,hp⟩)]
      norm_num
      exact h k hk hp
    · have : k = 0 := by omega
      simp [this,root_one,I]

def renew (p : ℕ) (g : ℕ → ℝ) (i : ℕ) : ℝ :=
  if i = 2 then p-1 else if 2 < i then p*g (i-2) else 0

theorem renewed (hp : p.Prime) (hx : Singular f p x)
    (ih : LocalBound (descend f p x) p L) : LocalBound f p (L+2) := by
  obtain ⟨g,hn,hw,hb⟩ := ih
  have hp' := hp.pos
  have hn' : ∀ i, 0 ≤ renew p g i := by
    intro i
    unfold renew
    split
    · exact sub_nonneg.mpr (by exact_mod_cast hp')
    · split
      · exact mul_nonneg (by positivity) (hn _)
      · exact le_rfl
  have hshift : ∀ j, 1 ≤ j → renew p g (j+2) = p*g j := by
    intro j hj
    rw [renew,if_neg (by omega),if_pos (by omega),Nat.add_sub_cancel]
  have h1 : renew p g 1 = 0 := by simp [renew]
  have h2 : renew p g 2 = p-1 := by simp [renew]
  refine ⟨renew p g,hn',?_,?_⟩
  · rw [split_two,h1,h2,zero_div,zero_add]
    have he : (∑ j ∈ I L, renew p g (j+2)/(p:ℝ)^(j+2)) =
        (∑ j ∈ I L, g j / (p:ℝ)^j) / p := by
      rw [sum_div]
      apply sum_congr rfl
      intro j hj
      rw [hshift j (mem_Icc.mp hj).1,pow_add]
      field_simp
    rw [he]
    apply le_trans (add_le_add_right (div_le_div_of_nonneg_right hw (Nat.cast_nonneg p)) _)
    field_simp
    linarith
  · intro k hk
    match k with
    | 0 => simp [root_one,I]
    | 1 =>
      rw [pow_one]
      apply le_trans _ (le_add_of_nonneg_right (sum_nonneg fun i _ => hn' i))
      exact_mod_cast single_residue hp hx
    | l+2 =>
      rw [split_two,h1,h2,zero_add]
      have he : (∑ j ∈ I l, renew p g (j+2)) = p * ∑ j ∈ I l, g j := by
        rw [mul_sum]
        exact sum_congr rfl fun i hi => hshift i (mem_Icc.mp hi).1
      rw [he]
      have h : (R f (p^(l+2)):ℝ) ≤ p * (R (descend f p x) (p^l):ℝ) := by
        exact_mod_cast lift_count hp hx l
      apply h.trans
      linarith [mul_le_mul_of_nonneg_left (hb l (by omega)) (Nat.cast_nonneg p)]

theorem local_bound (hp : p.Prime) (f : Quad) (L : ℕ) : LocalBound f p L := by
  induction L using Nat.strong_induction_on generalizing f with
  | h L ih =>
    by_cases hs : ∃ x, Singular f p x
    · obtain ⟨x,hx⟩ := hs
      by_cases hl : 2 ≤ L
      · obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le' hl
        exact renewed hp hx (ih l (by omega) _)
      · apply ordinary
        intro k hk hk'
        rw [show k = 1 by omega,pow_one]
        exact (single_residue hp hx).trans (by decide)
    · exact ordinary fun _ _ hk => simple hp hk hs

end

/-! ## Products over primes and squarefree supports -/

noncomputable section
variable {p k n X Y : ℕ} {P : Finset ℕ} {f : Quad}

theorem mem_I : n ∈ I X ↔ 1 ≤ n ∧ n ≤ X := mem_Icc
theorem pos_I (h : n ∈ I X) : 0 < n := (mem_I.mp h).1
theorem le_I (h : n ∈ I X) : n ≤ X := (mem_I.mp h).2

def Primes (P : Finset ℕ) := ∀ p ∈ P, Nat.Prime p

theorem crt_many (f : Quad) (e : ℕ → ℕ) (hP : Primes P) :
    R f (∏ p ∈ P, p^(e p)) ≤ ∏ p ∈ P, R f (p^(e p)) := by
  induction P using Finset.induction_on with
  | empty => simp [root_one]
  | @insert p P hn ih =>
    have hp := hP p (mem_insert_self ..)
    have hs : Primes P := fun q hq => hP q (mem_insert_of_mem hq)
    have hc : (p^(e p)).Coprime (∏ q ∈ P, q^(e q)) := by
      rw [Nat.coprime_prod_right_iff]
      intro q hq
      exact Nat.coprime_pow_primes _ _ hp (hs q hq) (by rintro rfl; contradiction)
    have ht : 0 < ∏ q ∈ P, q^(e q) := prod_pos fun q hq => pow_pos (hs q hq).pos _
    rw [prod_insert hn,prod_insert hn]
    exact (crt hc (pow_pos hp.pos _) ht).trans (Nat.mul_le_mul_left _ (ih hs))

def M (f : Quad) (P : Finset ℕ) (n : ℕ) : ℝ :=
  ∏ p ∈ P, (R f (p^(n.factorization p)):ℝ)

theorem M_nn (f : Quad) (P : Finset ℕ) (n : ℕ) : 0 ≤ M f P n :=
  prod_nonneg fun _ _ => by positivity

theorem R_le_M (f : Quad) (hn : 0 < n) (hP : Primes P) (h : n.primeFactors ⊆ P) :
    (R f n:ℝ) ≤ M f P n := by
  have ht : n = ∏ p ∈ P, p^(n.factorization p) := by
    apply (Nat.prod_primeFactors_pow_factorization hn.ne').trans
    apply prod_subset h
    intro p hp hx
    have hd : ¬ p ∣ n := fun hd => hx (Nat.mem_primeFactors.mpr ⟨hP p hp,hd,hn.ne'⟩)
    rw [Nat.factorization_eq_zero_of_not_dvd hd,pow_zero]
  have he := crt_many f (fun p => n.factorization p) hP
  rw [← ht] at he
  unfold M
  exact_mod_cast he

theorem M_same (f : Quad) (hp : p.Prime) (h : p ∉ P) (k : ℕ) (hn : 0 < n) :
    M f P (p^k*n) = M f P n := by
  apply prod_congr rfl
  intro q hq
  have hne : p ≠ q := by rintro rfl; contradiction
  rw [Nat.factorization_mul (pow_pos hp.pos k).ne' hn.ne',Finsupp.add_apply,
    Nat.factorization_pow,Finsupp.smul_apply,hp.factorization,Finsupp.single_eq_of_ne
      (Ne.symm hne),smul_zero,zero_add]

open scoped Classical in
def support (P : Finset ℕ) (X : ℕ) :=
  (I X).filter fun n => Squarefree n ∧ n.primeFactors ⊆ P

theorem mem_support :
    n ∈ support P X ↔ n ∈ I X ∧ Squarefree n ∧ n.primeFactors ⊆ P := mem_filter

def H (P : Finset ℕ) (X : ℕ) := ∑ n ∈ support P X, (n:ℝ)⁻¹

theorem H_nn (P : Finset ℕ) (X : ℕ) : 0 ≤ H P X := sum_nonneg fun _ _ => by positivity

theorem H_mono (P : Finset ℕ) (h : X ≤ Y) : H P X ≤ H P Y := by
  apply sum_le_sum_of_subset_of_nonneg _ (by intros; positivity)
  intro n hn
  obtain ⟨hn,hf,hp⟩ := mem_support.mp hn
  exact mem_support.mpr ⟨Icc_subset_Icc_right h hn,hf,hp⟩

theorem one_le_H (P : Finset ℕ) (h : 1 ≤ X) : 1 ≤ H P X := by
  have h1 : 1 ∈ support P X := mem_support.mpr ⟨mem_I.mpr ⟨le_rfl,h⟩,by simp⟩
  simpa [H] using single_le_sum (f := fun n : ℕ => (n:ℝ)⁻¹) (fun i _ => by positivity) h1

theorem H_insert (hp : p.Prime) (h : p ∉ P) (X : ℕ) :
    H P X + (p:ℝ)⁻¹ * H P (X/p) ≤ H (insert p P) X := by
  let A := support P X
  let B := support P (X/p)
  let C := B.image (p*·)
  have not_dvd : ∀ {i t}, i ∈ support P t → ¬ p ∣ i := by
    intro i t hi hd
    obtain ⟨hi,_,hs⟩ := mem_support.mp hi
    exact h (hs (Nat.mem_primeFactors.mpr ⟨hp,hd,(pos_I hi).ne'⟩))
  have hd : Disjoint A C := by
    rw [disjoint_left]
    intro i hi hc
    obtain ⟨j,_,rfl⟩ := mem_image.mp hc
    exact not_dvd hi (dvd_mul_right ..)
  have hsub : A ∪ C ⊆ support (insert p P) X := by
    intro i hi
    rcases mem_union.mp hi with ha|hc
    · obtain ⟨hl,hf,hs⟩ := mem_support.mp ha
      exact mem_support.mpr ⟨hl,hf,hs.trans (subset_insert ..)⟩
    · obtain ⟨j,hj,rfl⟩ := mem_image.mp hc
      obtain ⟨hl,hf,hs⟩ := mem_support.mp hj
      have hpos := pos_I hl
      have ht : p*j ≤ X := by
        rw [mul_comm]
        exact (Nat.le_div_iff_mul_le hp.pos).mp (le_I hl)
      refine mem_support.mpr ⟨mem_I.mpr ⟨Nat.mul_pos hp.pos hpos,ht⟩,
        (Nat.squarefree_mul (hp.coprime_iff_not_dvd.mpr (not_dvd hj))).mpr
          ⟨hp.prime.squarefree,hf⟩,?_⟩
      rw [Nat.primeFactors_mul hp.ne_zero hpos.ne',hp.primeFactors]
      exact union_subset (singleton_subset_iff.mpr (mem_insert_self ..))
        (hs.trans (subset_insert ..))
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg hsub
    (f := fun i : ℕ => (i:ℝ)⁻¹) (by intros; positivity))
  rw [sum_union hd,show C = B.image (p*·) by rfl,
    sum_image (show Set.InjOn (p*·) (B:Set ℕ) from fun _ _ _ _ => mul_left_cancel₀ hp.ne_zero)]
  simp only [Nat.cast_mul,mul_inv,← mul_sum,A,B,H,le_refl]

end

/-! ## Summing over all moduli -/

noncomputable section
variable {p j n X : ℕ} {P : Finset ℕ}

def mass (f : Quad) (P : Finset ℕ) (X : ℕ) := ∑ n ∈ I X, M f P n

theorem multiples (f : Quad) (hp : p.Prime) (h : p ∉ P) (j X : ℕ) :
    (∑ n ∈ I X, if p^j ∣ n then M f P n else 0) = mass f P (X/p^j) := by
  have hp' := pow_pos hp.pos j
  rw [← sum_filter,mass]
  symm
  apply sum_bij' (fun n _ => p^j*n) (fun m _ => m/p^j)
  · intro n hn
    apply mem_filter.mpr
    exact ⟨mem_I.mpr ⟨Nat.mul_pos hp' (pos_I hn),
      by rw [mul_comm]; exact (Nat.le_div_iff_mul_le hp').mp (le_I hn)⟩,dvd_mul_right ..⟩
  · intro m hm
    obtain ⟨hm,hd⟩ := mem_filter.mp hm
    exact mem_I.mpr ⟨Nat.div_pos (Nat.le_of_dvd (pos_I hm) hd) hp',
      Nat.div_le_div_right (le_I hm)⟩
  · exact fun _ _ => Nat.mul_div_cancel_left _ hp'
  · exact fun _ hm => Nat.mul_div_cancel' (mem_filter.mp hm).2
  · exact fun _ hn => (M_same f hp h j (pos_I hn)).symm

theorem exponent_le (hp : p.Prime) (h : n ∈ I X) : n.factorization p ≤ X := by
  have hd := (hp.pow_dvd_iff_le_factorization (pos_I h).ne').mpr (le_refl _)
  exact (Nat.lt_pow_self hp.one_lt).le.trans ((Nat.le_of_dvd (pos_I h) hd).trans (le_I h))

theorem expand (f : Quad) (hp : p.Prime) (h : p ∉ P) (X : ℕ) :
    ∃ g : ℕ → ℝ, (∀ j, 0 ≤ g j) ∧ (∑ j ∈ I X, g j / (p:ℝ)^j) ≤ (p:ℝ)⁻¹ ∧
      mass f (insert p P) X ≤ mass f P X + ∑ j ∈ I X, g j * mass f P (X/p^j) := by
  obtain ⟨g,hn,hw,hb⟩ := local_bound hp f X
  refine ⟨g,hn,hw,?_⟩
  calc
    _ ≤ ∑ n ∈ I X, (1 + ∑ j ∈ I (n.factorization p), g j) * M f P n := by
      apply sum_le_sum
      intro n ht
      rw [show M f (insert p P) n = (R f (p^(n.factorization p)):ℝ) * M f P n from
        prod_insert h]
      exact mul_le_mul_of_nonneg_right (hb _ (exponent_le hp ht)) (M_nn ..)
    _ = ∑ n ∈ I X, (M f P n + ∑ j ∈ I X, g j * (if p^j ∣ n then M f P n else 0)) := by
      apply sum_congr rfl
      intro n ht
      have he : I (n.factorization p) = (I X).filter (fun j => p^j ∣ n) := by
        ext j
        rw [mem_filter,mem_I,mem_I,hp.pow_dvd_iff_le_factorization (pos_I ht).ne']
        have := exponent_le hp ht
        omega
      rw [he,add_mul,one_mul,sum_mul,sum_filter]
      simp only [mul_ite,mul_zero]
    _ = _ := by
      rw [sum_add_distrib,sum_comm (s := I X) (t := I X)]
      simp only [← mul_sum,multiples f hp h,mass]

theorem mass_bound (f : Quad) (hP : Primes P) (X : ℕ) :
    mass f P X ≤ X * H P X := by
  induction P using Finset.induction_on generalizing X with
  | empty =>
    have he : mass f ∅ X = (X:ℝ) := by simp [mass,M,I,Nat.card_Icc]
    rw [he]
    rcases Nat.eq_zero_or_pos X with rfl|hx
    · simp
    · exact le_mul_of_one_le_right (by positivity) (one_le_H _ hx)
  | @insert p P h ih =>
    have hp := hP p (mem_insert_self ..)
    have hs : Primes P := fun q hq => hP q (mem_insert_of_mem hq)
    obtain ⟨g,hn,hw,hb⟩ := expand f hp h X
    have hj : ∀ j ∈ I X, g j * mass f P (X/p^j) ≤
        (g j / (p:ℝ)^j) * (X * H P (X/p)) := by
      intro j ht
      have he : p ≤ p^j := Nat.le_of_dvd (pow_pos hp.pos j) (dvd_pow_self _ (pos_I ht).ne')
      have hv := H_mono P (Nat.div_le_div_left (a := X) he hp.pos)
      calc
        _ ≤ g j * ((((X/p^j:ℕ)):ℝ) * H P (X/p^j)) :=
          mul_le_mul_of_nonneg_left (ih hs _) (hn j)
        _ ≤ g j * (((X:ℝ)/(p^j:ℕ)) * H P (X/p)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul Nat.cast_div_le hv (H_nn ..)
            (by positivity)) (hn j)
        _ = _ := by rw [Nat.cast_pow]; ring
    apply hb.trans
    apply (add_le_add (ih hs X) (sum_le_sum hj)).trans
    rw [← sum_mul]
    have h₁ := mul_le_mul_of_nonneg_right hw
      (mul_nonneg (Nat.cast_nonneg X) (H_nn P (X/p)))
    have h₂ := mul_le_mul_of_nonneg_left (H_insert hp h X) (Nat.cast_nonneg X)
    linarith

open scoped Classical in
def sh (X : ℕ) := ∑ n ∈ I X with Squarefree n, (n:ℝ)⁻¹

theorem uniform (f : Quad) (X : ℕ) :
    (∑ n ∈ I X, (R f n:ℝ)) ≤ X * sh X := by
  let P := (I X).filter Nat.Prime
  have hp : Primes P := fun _ h => (mem_filter.mp h).2
  apply le_trans _ ((mass_bound f hp X).trans _)
  · apply sum_le_sum
    intro n hn
    apply R_le_M f (pos_I hn) hp
    intro p h
    obtain ⟨h,hd,_⟩ := Nat.mem_primeFactors.mp h
    exact mem_filter.mpr ⟨mem_I.mpr ⟨h.pos,(Nat.le_of_dvd (pos_I hn) hd).trans (le_I hn)⟩,h⟩
  · apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply sum_le_sum_of_subset_of_nonneg _ (by intros; positivity)
    intro n hn
    obtain ⟨h,hf,_⟩ := mem_support.mp hn
    exact mem_filter.mpr ⟨h,hf⟩

end

/-! ## Encoding a reduced form by one root and a sign -/

noncomputable section
variable {D : ℕ} {a b c : ℤ}

def Loose (D : ℕ) (t : Form) :=
  let (a,b,c) := t
  b^2 - 4*a*c = (D:ℤ) ∧ a*c < 0 ∧ |a+c| < b

def poly (D : ℕ) : Quad := ⟨D%2,-((D:ℤ)/4)⟩
def half (b : ℤ) := b.toNat / 2

theorem parity (hd : b^2 - 4*a*c = (D:ℤ)) (hb : 0 < b) :
    b = 2*(half b:ℤ) + ((D:ℤ)%2) ∧ F (poly D) (half b) = a*c := by
  have h : b = 2*(half b:ℤ) + b%2 := by unfold half; omega
  rcases Int.emod_two_eq b with he|he
  · rw [he,add_zero] at h
    have hd' : (D:ℤ) = 4*((half b:ℤ)^2 - a*c) := by
      calc
        _ = b^2 - 4*a*c := hd.symm
        _ = _ := by linear_combination (b+2*(half b:ℤ))*h
    have h1 : (D:ℤ)%2 = 0 := by omega
    have h2 : (D:ℤ)/4 = (half b:ℤ)^2 - a*c := by omega
    simp only [F,poly,h1,h2]
    constructor <;> linarith
  · rw [he] at h
    have hd' : (D:ℤ) = 4*((half b:ℤ)^2 + half b - a*c)+1 := by
      calc
        _ = b^2 - 4*a*c := hd.symm
        _ = _ := by linear_combination (b+2*(half b:ℤ)+1)*h
    have h1 : (D:ℤ)%2 = 1 := by omega
    have h2 : (D:ℤ)/4 = (half b:ℤ)^2 + half b - a*c := by omega
    simp only [F,poly,h1,h2]
    constructor <;> linarith

theorem dims (h : Loose D (a,b,c)) :
    a.natAbs ∈ I D.sqrt ∧ 0 < b ∧ b ≤ (D.sqrt:ℤ) ∧
      (D.sqrt:ℤ) < b + 2*(a.natAbs:ℤ) := by
  obtain ⟨hd,hac,hb⟩ := h
  have hpos := (abs_nonneg _).trans_lt hb
  have ha : a ≠ 0 := by intro he; simp [he] at hac
  have hl : a.natAbs ≤ D.sqrt := by
    rw [Nat.le_sqrt]
    have he : (a.natAbs:ℤ)*a.natAbs = a^2 := by rw [Int.natCast_natAbs,← sq,sq_abs]
    have hl : (a.natAbs:ℤ)*a.natAbs ≤ D := by
      rw [he]
      nlinarith [sq_lt_sq' (abs_lt.mp hb).1 (abs_lt.mp hb).2,sq_nonneg c]
    exact_mod_cast hl
  have hb' : b.toNat ≤ D.sqrt := by
    rw [Nat.le_sqrt]
    have ht : (b.toNat:ℤ)*b.toNat ≤ D := by
      rw [Int.toNat_of_nonneg hpos.le]
      nlinarith
    exact_mod_cast ht
  refine ⟨mem_I.mpr ⟨by omega,hl⟩,hpos,by omega,?_⟩
  have hu : D.sqrt < b.toNat + 2*a.natAbs := by
    rw [Nat.sqrt_lt]
    have ht : (D:ℤ) < ((b.toNat:ℤ)+2*a.natAbs)*((b.toNat:ℤ)+2*a.natAbs) := by
      rw [Int.toNat_of_nonneg hpos.le,Int.natCast_natAbs]
      rcases lt_or_gt_of_ne ha with hn|hp
      · rw [abs_of_neg hn]
        nlinarith [mul_pos (neg_pos.mpr hn) (sub_pos.mpr (abs_lt.mp hb).2)]
      · rw [abs_of_pos hp]
        nlinarith [mul_pos hp (sub_pos.mpr (abs_lt.mp hb).1)]
    exact_mod_cast ht
  omega

abbrev Code := Bool × (Σ _ : ℕ, ℕ)

def code (t : Form) : Code :=
  let (a,b,_) := t
  (decide (0 < a),⟨a.natAbs,half b % a.natAbs⟩)

def choices (D : ℕ) : Finset Code :=
  univ ×ˢ ((I D.sqrt).sigma (fun n => roots (poly D) n))

theorem encodes (D : ℕ) : Set.MapsTo code {t | Loose D t} (choices D : Set Code) := by
  rintro ⟨a,b,c⟩ h
  obtain ⟨hl,hb,_,_⟩ := dims h
  obtain ⟨hd,_,_⟩ := h
  have he := (parity hd hb).2
  apply mem_product.mpr
  refine ⟨mem_univ _,mem_sigma.mpr ⟨hl,?_⟩⟩
  apply mod_mem _ (pos_I hl)
  rw [he,Int.natAbs_dvd]
  exact dvd_mul_right _ _

theorem unique_code (D : ℕ) : Set.InjOn code {t | Loose D t} := by
  rintro ⟨a,b,c⟩ h ⟨a',b',c'⟩ h' e
  obtain ⟨hl,hb,hu,hv⟩ := dims h
  obtain ⟨_,hb',hu',hv'⟩ := dims h'
  obtain ⟨hd,hac,_⟩ := h
  obtain ⟨hd',_,_⟩ := h'
  have hn : a.natAbs = a'.natAbs := congrArg (fun x => x.2.1) e
  have hs : 0 < a ↔ 0 < a' := by
    simpa [code] using congrArg Prod.fst e
  have ha : a' = a := by omega
  subst a'
  have hm : half b ≡ half b' [MOD a.natAbs] := congrArg (fun x : Code => (x.2.2 : ℕ)) e
  have h₁ := (parity hd hb).1
  have h₂ := (parity hd' hb').1
  have he : half b = half b' := hm.eq_of_abs_lt (by rw [abs_lt]; omega)
  have he' : b' = b := by omega
  subst b'
  have h₃ : a ≠ 0 := by intro ha; simp [ha] at hac
  have h₄ : c' = c := mul_left_cancel₀ h₃ (by linarith)
  subst c'
  rfl

end

/-! ## The uniform bound on all cycles -/

noncomputable section

theorem count (D : ℕ) (S : Finset Form) (h : ∀ t ∈ S, Loose D t) :
    (S.card:ℝ) ≤ 2 * D.sqrt * sh D.sqrt := by
  have hs : (S:Set Form) ⊆ {t | Loose D t} := fun t ht => h t ht
  have ht := card_le_card_of_injOn code ((encodes D).mono_left hs) ((unique_code D).mono hs)
  rw [choices,card_product,card_sigma,show (univ : Finset Bool).card = 2 by simp] at ht
  calc
    _ ≤ 2 * ∑ n ∈ I D.sqrt, (R (poly D) n:ℝ) := by
      unfold R
      exact_mod_cast ht
    _ ≤ 2 * (D.sqrt * sh D.sqrt) := mul_le_mul_of_nonneg_left (uniform ..) (by norm_num)
    _ = _ := by ring

theorem sh_upper (X : ℕ) : sh X ≤ 1 + Real.log X := by
  apply le_trans _ (harmonic_le_one_add_log X)
  simp only [harmonic_eq_sum_Icc,Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast]
  apply sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (by intros; positivity)

theorem form_bound {D : ℕ} (hd : 2 ≤ D) (S : Finset Form) (h : ∀ t ∈ S, Loose D t) :
    (S.card:ℝ) ≤ 4 * √(D:ℝ) * Real.log D := by
  have hp := Nat.sqrt_pos.mpr (show 0 < D by omega)
  have hx : (D.sqrt:ℝ) ≤ √(D:ℝ) := by
    rw [Real.le_sqrt (by positivity) (by positivity),sq]
    exact_mod_cast Nat.sqrt_le D
  have hu := Real.log_le_log (by positivity) hx
  rw [Real.log_sqrt (by positivity)] at hu
  have hl := Real.log_le_log (show (0:ℝ) < 2 by norm_num) (show (2:ℝ) ≤ D by exact_mod_cast hd)
  have hs : sh D.sqrt ≤ 2 * Real.log D := by
    linarith [sh_upper D.sqrt,Real.log_two_gt_d9]
  calc
    _ ≤ 2 * D.sqrt * sh D.sqrt := count D S h
    _ ≤ (2 * √(D:ℝ)) * (2 * Real.log D) :=
      mul_le_mul (by gcongr) hs (sum_nonneg fun _ _ => by positivity) (by positivity)
    _ = _ := by ring

theorem primitive_subset (D : ℕ) : {t | Reduced D t} ⊆ {t | Loose D t} := by
  rintro ⟨a,b,c⟩ ⟨h₁,h₂,h₃,_⟩
  exact ⟨h₁,h₂,h₃⟩

theorem finite_forms (D : ℕ) : Set.Finite {t | Loose D t} :=
  Set.Finite.of_injOn (encodes D) (unique_code D) (choices D).finite_toSet

theorem family_bound {D L : ℕ} (hd : 2 ≤ D) (family : Fin L ↪ Form)
    (h : ∀ i, Loose D (family i)) : (L:ℝ) ≤ 4 * √(D:ℝ) * Real.log D := by
  have hs : ∀ t ∈ univ.map family, Loose D t := by
    intro t ht
    obtain ⟨i,_,rfl⟩ := mem_map.mp ht
    exact h i
  simpa using form_bound hd _ hs

end
end MonicCount

open MonicCount OMA.S_mo_264315 in
theorem OMA.solution : type_of% @OMA.S_mo_264315.main := by
  refine ⟨4,by norm_num,?_⟩
  intro D hd hn
  have ht : 2 ≤ D := by
    by_contra! h
    have : D = 1 := by omega
    exact hn ⟨1,by simp [this]⟩
  have hf := (finite_forms D).subset (primitive_subset D)
  refine ⟨hf.toFinset,fun _ => hf.mem_toFinset,form_bound ht _ ?_⟩
  exact fun _ h => primitive_subset D (hf.mem_toFinset.mp h)
