import OMAStatements.S_oeis_a272620

/-!
# Ordered four squares with a square signed sum

The proof of Legendre's three-square theorem comes from
proofs/oeis-a273458.R2.H1.lean. The construction below uses signed
rows of sum s = k² and squared norm n. We seek a permutation (x,y,w,−z)
satisfying the inequalities in A272620. In particular z < x+y iff w < s.

Choose k so that D = 4n−k⁴ is a sum of three squares, and use a Hadamard
matrix to construct a row. For n ≥ 3k⁴ we arrange that D/m² is 2 modulo 3
with m equal to 1 or 3. Each entry u satisfies m ∣ 4u−s. The normalized
entries (4u−s)/m have sum of squares 4D/m². Exactly two vanish modulo 3.
Either such entry may be fixed while the other three are reflected about
their mean, preserving integrality, divisibility, sum and squared norm.

If no row works, a decreasing row a,b,c,d has one of three defects.
* P means c ≥ s.
* B means b+d > 0 and either b ≥ s or c < 0.
* I means b < 0.

The linear inequalities in the cut lemmas rule out these possibilities
in that order. The digits in their names give the fixed positions, starting
at zero. The deepest cases follow three successive reflections, always
changing the position held fixed.

For even n congruent to 1 modulo 3 we can instead take k⁴ ≤ n < 7k⁴.
Complementing every entry u to s/2−u gives an extra symmetry. In this
range one reflection suffices. Factors of 16 are handled by scaling.

The small cases use explicit witnesses checked by the kernel. The odd
progressions of step 54 store x, 15−w and the code 3y+(k−1)/2 as mixed
radix digits with radices X, U and 46. The other progressions store
x,y,z,k in 8,8,8,4 bits. In both cases verifyRow checks the actual
integer identities and inequalities after decoding.
-/

-- Legendre's theorem, from the merged proof proofs/oeis-a273458.R2.H1.lean.
/-!
Step oeis-a273458.R2.H1: the hard direction of Legendre's three-square theorem.
This is Legendre's three-square theorem, the hard direction (Legendre 1798, Gauss 1801), proved
here in full by Dirichlet's method: `red` (reduction of positive ternary forms of determinant
one), `of_sqrt` (a form of determinant one taking the value m), `caseE`, `caseO` (Dirichlet's
theorem on primes in progressions and Jacobi reciprocity give the square root), `three_squares`,
`sorted_three`, then the step as `cor`. No table, no kernel computation.
-/

namespace ThreeSquares

/-- The ternary form with coefficients `a b c` (squares) and `d e f` (halves of the mixed terms). -/
def Q (a b c d e f x y z : ℤ) : ℤ :=
  a * x ^ 2 + b * y ^ 2 + c * z ^ 2 + 2 * d * y * z + 2 * e * x * z + 2 * f * x * y

/-- Every value of the form is a sum of three squares. -/
def P (a b c d e f : ℤ) : Prop :=
  ∀ x y z : ℤ, ∃ u v w : ℤ, u ^ 2 + v ^ 2 + w ^ 2 = Q a b c d e f x y z

theorem round_ex (f a : ℤ) (ha : 0 < a) : ∃ k : ℤ, -a ≤ 2 * (f + k * a) ∧ 2 * (f + k * a) ≤ a := by
  have h1 := Int.emod_add_mul_ediv (2 * f + a) (2 * a)
  have h2 := Int.emod_nonneg (2 * f + a) (by omega : (2 * a) ≠ 0)
  have h3 := Int.emod_lt_of_pos (2 * f + a) (by omega : 0 < 2 * a)
  refine ⟨-((2 * f + a) / (2 * a)), ?_, ?_⟩ <;> linarith

/-- Reduction of positive ternary forms of determinant one (Gauss, in Dirichlet's short form). -/
theorem red : ∀ n : ℕ, ∀ a b c d e f : ℤ, 0 < a → 0 < a * b - f ^ 2 →
    a * b * c + 2 * d * e * f - a * d ^ 2 - b * e ^ 2 - c * f ^ 2 = 1 →
    (a + (a * b - f ^ 2)).toNat ≤ n → P a b c d e f := by
  intro n
  induction n with
  | zero => intro a b c d e f ha hA _ hn; omega
  | succ n ih =>
    intro a b c d e f ha hA hdet hn
    by_cases h1 : 4 * (a * b - f ^ 2) < 3 * a ^ 2
    · obtain ⟨k, hk1, hk2⟩ := round_ex f a ha
      have hf2 : 4 * (f + k * a) ^ 2 ≤ a ^ 2 := by nlinarith
      have hab : a * (b + 2 * k * f + k ^ 2 * a) = (a * b - f ^ 2) + (f + k * a) ^ 2 := by ring
      have hb' : 0 < b + 2 * k * f + k ^ 2 * a := by
        have : 0 < a * (b + 2 * k * f + k ^ 2 * a) := by nlinarith [sq_nonneg (f + k * a)]
        exact (mul_pos_iff_of_pos_left ha).mp this
      have hlt : b + 2 * k * f + k ^ 2 * a < a := by
        by_contra hc
        have : a * a ≤ a * (b + 2 * k * f + k ^ 2 * a) := by nlinarith
        nlinarith
      have key := ih (b + 2 * k * f + k ^ 2 * a) a c e (d + k * e) (f + k * a) hb'
        (by nlinarith) (by linear_combination hdet) (by
          have : (b + 2 * k * f + k ^ 2 * a) * a - (f + k * a) ^ 2 = a * b - f ^ 2 := by ring
          rw [this]; omega)
      intro x y z
      obtain ⟨u, v, w, h⟩ := key y (x - k * y) z
      exact ⟨u, v, w, by rw [h]; unfold Q; ring⟩
    · by_cases h2 : 4 * a < 3 * (a * b - f ^ 2) ^ 2
      · obtain ⟨k, hk1, hk2⟩ := round_ex (a * d - e * f) (a * b - f ^ 2) hA
        have hH2 : 4 * (a * d - e * f + k * (a * b - f ^ 2)) ^ 2 ≤ (a * b - f ^ 2) ^ 2 := by
          nlinarith
        have hid : (a * b - f ^ 2) * (a * (c + 2 * k * d + k ^ 2 * b) - (e + k * f) ^ 2)
            = a + (a * d - e * f + k * (a * b - f ^ 2)) ^ 2 := by
          linear_combination a * hdet
        have hpos : 0 < a * (c + 2 * k * d + k ^ 2 * b) - (e + k * f) ^ 2 := by
          have : 0 < (a * b - f ^ 2) * (a * (c + 2 * k * d + k ^ 2 * b) - (e + k * f) ^ 2) := by
            nlinarith [sq_nonneg (a * d - e * f + k * (a * b - f ^ 2))]
          exact (mul_pos_iff_of_pos_left hA).mp this
        have hlt : a * (c + 2 * k * d + k ^ 2 * b) - (e + k * f) ^ 2 < a * b - f ^ 2 := by
          by_contra hc
          have : (a * b - f ^ 2) * (a * b - f ^ 2)
              ≤ (a * b - f ^ 2) * (a * (c + 2 * k * d + k ^ 2 * b) - (e + k * f) ^ 2) := by
            nlinarith
          nlinarith
        have key := ih a (c + 2 * k * d + k ^ 2 * b) b (d + k * b) f (e + k * f) ha hpos
          (by linear_combination hdet) (by omega)
        intro x y z
        obtain ⟨u, v, w, h⟩ := key x z (y - k * z)
        exact ⟨u, v, w, by rw [h]; unfold Q; ring⟩
      · have ha1 : a = 1 := by
          by_contra hne
          have h2a : 2 ≤ a := by omega
          have h3 : 3 ≤ a * b - f ^ 2 := by nlinarith
          nlinarith
        subst ha1
        have hA1 : 1 * b - f ^ 2 = 1 := by nlinarith
        have hb : b = 1 + f ^ 2 := by linarith
        subst hb
        intro x y z
        exact ⟨x + f * y + e * z, y + (d - e * f) * z, z, by unfold Q; linear_combination (-(z ^ 2)) * hdet⟩

open scoped NumberTheorySymbols
open ZMod

/-- Dirichlet's construction: a positive ternary form of determinant one that represents `m`. -/
theorem of_sqrt (m δ t s : ℤ) (hδ : 0 < δ) (hb : 0 < δ * m - 1)
    (h : t ^ 2 + δ = (δ * m - 1) * s) : ∃ u v w : ℤ, u ^ 2 + v ^ 2 + w ^ 2 = m := by
  have hs : 0 < s := by
    have : 0 < (δ * m - 1) * s := by nlinarith [sq_nonneg t]
    exact (mul_pos_iff_of_pos_left hb).mp this
  have hA : s * (δ * m - 1) - t ^ 2 = δ := by linarith
  have key := red _ s (δ * m - 1) m 0 1 t hs (by rw [hA]; exact hδ)
    (by linear_combination m * hA) le_rfl
  obtain ⟨u, v, w, h⟩ := key 0 0 1
  exact ⟨u, v, w, by rw [h]; unfold Q; ring⟩

/-- From a Jacobi symbol equal to one at a prime to a square root. -/
theorem sqrt_of_jac (δ p : ℕ) (hp : p.Prime) (h : J(-(δ : ℤ) | p) = 1) :
    ∃ t s : ℤ, t ^ 2 + δ = p * s := by
  have := Fact.mk hp
  obtain ⟨r, hr⟩ := ZMod.isSquare_of_jacobiSym_eq_one h
  obtain ⟨t, rfl⟩ := ZMod.intCast_surjective r
  have : ((t ^ 2 + δ : ℤ) : ZMod p) = 0 := by
    push_cast at hr ⊢
    rw [sq, ← hr]; ring
  obtain ⟨s, hs⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp this
  exact ⟨t, s, hs⟩

/-- The symbol in the even case: `δ = 1 mod 4`, `p = 1 mod 4`, `δ ∣ p + 1`. -/
theorem jacE (δ p : ℕ) (hδ : δ % 4 = 1) (hp : p % 4 = 1) (hd : δ ∣ p + 1) :
    J(-(δ : ℤ) | p) = 1 := by
  have hpo : Odd p := Nat.odd_iff.mpr (by omega)
  have hδo : Odd δ := Nat.odd_iff.mpr (by omega)
  rw [jacobiSym.neg _ hpo, χ₄_nat_one_mod_four hp, one_mul,
    jacobiSym.quadratic_reciprocity_one_mod_four hδ hpo]
  have : J((p : ℤ) | δ) = J(-1 | δ) := by
    apply jacobiSym.mod_left'
    exact Int.ModEq.eq ((Int.modEq_iff_dvd).mpr (by
      have : (δ : ℤ) ∣ ((p + 1 : ℕ) : ℤ) := Int.natCast_dvd_natCast.mpr hd
      have h2 : (-1 - (p : ℤ)) = -((p + 1 : ℕ) : ℤ) := by push_cast; ring
      rw [h2]; exact (dvd_neg).mpr this))
  rw [this, jacobiSym.at_neg_one hδo, χ₄_nat_one_mod_four hδ]

/-- The symbol in the odd case: `δ = 1, 3 mod 8`, `δ ∣ 2 p + 1`. -/
theorem jacO (δ p : ℕ) (hδ : δ % 8 = 1 ∨ δ % 8 = 3) (hd : δ ∣ 2 * p + 1)
    (h4 : p % 4 = 1 ∨ (δ % 4 = 3 ∧ p % 4 = 3)) : J(-(δ : ℤ) | p) = 1 := by
  have hpo : Odd p := Nat.odd_iff.mpr (by omega)
  have hδo : Odd δ := Nat.odd_iff.mpr (by omega)
  have h1 : J((p : ℤ) | δ) = 1 := by
    have e1 : J(-2 * (p : ℤ) | δ) = J(1 | δ) := by
      apply jacobiSym.mod_left'
      exact Int.ModEq.eq ((Int.modEq_iff_dvd).mpr (by
        have : (δ : ℤ) ∣ ((2 * p + 1 : ℕ) : ℤ) := Int.natCast_dvd_natCast.mpr hd
        have h2 : (1 - (-2 * (p : ℤ))) = ((2 * p + 1 : ℕ) : ℤ) := by push_cast; ring
        rw [h2]; exact this))
    rw [jacobiSym.mul_left, jacobiSym.at_neg_two hδo, jacobiSym.one_left,
      χ₈'_nat_eq_if_mod_eight] at e1
    have h2 : δ % 2 ≠ 0 := by omega
    rcases hδ with h | h <;> simpa [h, h2] using e1
  have h2 := jacobiSym.quadratic_reciprocity_if (a := δ) (b := p) (by omega) (by omega)
  rw [jacobiSym.neg _ hpo, ← h2, h1]
  rcases h4 with h | ⟨h, h'⟩
  · rw [χ₄_nat_one_mod_four h]
    have : ¬ (δ % 4 = 3 ∧ p % 4 = 3) := by omega
    simp [this]
  · rw [χ₄_nat_three_mod_four h']
    simp [h, h']

theorem cop4 (r : ℕ) (h : r % 2 = 1) : Nat.Coprime r 4 := by
  have e := Nat.gcd_rec 4 r
  show Nat.gcd r 4 = 1
  rw [Nat.gcd_comm, e]
  rcases (by omega : r % 4 = 1 ∨ r % 4 = 3) with h | h <;> rw [h] <;> norm_num

/-- The case `m = 2 mod 4`. -/
theorem caseE (m : ℕ) (hm : m % 4 = 2) : ∃ u v w : ℤ, u ^ 2 + v ^ 2 + w ^ 2 = m := by
  have hc : Nat.Coprime (m - 1) (4 * m) := by
    apply Nat.Coprime.mul_right (cop4 _ (by omega))
    apply Nat.isCoprime_iff_coprime.mp
    refine ⟨-1, 1, ?_⟩
    have : ((m - 1 : ℕ) : ℤ) = (m : ℤ) - 1 := by omega
    rw [this]; ring
  obtain ⟨p, -, hp, hmod⟩ := Nat.forall_exists_prime_gt_and_modEq 0 (q := 4 * m) (by omega) hc
  have h1 : p % (4 * m) = m - 1 := by
    rw [hmod, Nat.mod_eq_of_lt (by omega)]
  have h2 := Nat.div_add_mod p (4 * m)
  rw [h1] at h2
  set j := p / (4 * m) with hj
  obtain ⟨x, hx⟩ : ∃ x, x = m * j := ⟨_, rfl⟩
  have h3 : p = 4 * x + (m - 1) := by rw [hx]; linarith
  have hδm : (4 * j + 1) * m = p + 1 := by
    have : (4 * j + 1) * m = 4 * x + m := by rw [hx]; ring
    omega
  have hJ := jacE (4 * j + 1) p (by omega) (by omega) ⟨m, hδm.symm⟩
  obtain ⟨t, s, hts⟩ := sqrt_of_jac _ p hp hJ
  have hz : ((4 * j + 1 : ℕ) : ℤ) * m - 1 = p := by
    have : (((4 * j + 1) * m : ℕ) : ℤ) = ((p + 1 : ℕ) : ℤ) := by rw [hδm]
    push_cast at this ⊢; linarith
  exact of_sqrt m ((4 * j + 1 : ℕ) : ℤ) t s (by positivity)
    (by rw [hz]; exact_mod_cast hp.pos) (by rw [hz]; exact hts)

/-- The odd cases: with `c * m = 2 * r + 1`, `c = 1, 3 mod 8` fitting the class of `m`. -/
theorem caseO (m c r : ℕ) (hcm : c * m = 2 * r + 1) (hc : c = 1 ∨ c = 3) (hr : r % 2 = 1)
    (h4 : r % 4 = 1 ∨ (c = 3 ∧ r % 4 = 3)) : ∃ u v w : ℤ, u ^ 2 + v ^ 2 + w ^ 2 = m := by
  have hm0 : 0 < m := by
    rcases Nat.eq_zero_or_pos m with h | h
    · rw [h] at hcm; omega
    · exact h
  have hcop : Nat.Coprime r (4 * m) := by
    apply Nat.Coprime.mul_right (cop4 _ hr)
    apply Nat.isCoprime_iff_coprime.mp
    refine ⟨-2, c, ?_⟩
    have : ((c * m : ℕ) : ℤ) = ((2 * r + 1 : ℕ) : ℤ) := by rw [hcm]
    push_cast at this; linarith
  obtain ⟨p, -, hp, hmod⟩ := Nat.forall_exists_prime_gt_and_modEq 0 (q := 4 * m) (by omega) hcop
  have h1 : p % (4 * m) = r := by
    rw [hmod, Nat.mod_eq_of_lt (by rcases hc with h | h <;> subst h <;> omega)]
  have h2 := Nat.div_add_mod p (4 * m)
  rw [h1] at h2
  set j := p / (4 * m) with hj
  obtain ⟨x, hx⟩ : ∃ x, x = m * j := ⟨_, rfl⟩
  have h3 : p = 4 * x + r := by rw [hx]; linarith
  have hδm : (8 * j + c) * m = 2 * p + 1 := by
    have : (8 * j + c) * m = 8 * x + c * m := by rw [hx]; ring
    omega
  have hJ := jacO (8 * j + c) p (by omega) ⟨m, hδm.symm⟩ (by omega)
  obtain ⟨t, s, hts⟩ := sqrt_of_jac _ p hp hJ
  have hz : ((8 * j + c : ℕ) : ℤ) * m - 1 = 2 * p := by
    have : (((8 * j + c) * m : ℕ) : ℤ) = ((2 * p + 1 : ℕ) : ℤ) := by rw [hδm]
    push_cast at this ⊢; linarith
  have hδ0 : (0 : ℤ) < ((8 * j + c : ℕ) : ℤ) := by
    have : 0 < 8 * j + c := by omega
    exact_mod_cast this
  have hb : (0 : ℤ) < ((8 * j + c : ℕ) : ℤ) * m - 1 := by
    rw [hz]; have := hp.pos; positivity
  obtain ⟨l, hl⟩ : ∃ l : ℤ, (p : ℤ) = 2 * l + 1 := ⟨(x : ℤ) * 2 + (r / 2 : ℕ), by omega⟩
  rcases Int.even_or_odd' s with ⟨k, rfl | rfl⟩
  · exact of_sqrt m _ t k hδ0 hb (by rw [hz, hts]; ring)
  · exact of_sqrt m _ (t + p) (k + t + l + 1) hδ0 hb (by
      rw [hz]; linear_combination hts + (p : ℤ) * hl)

theorem three_squares : ∀ m : ℕ, (¬∃ s t : ℕ, m = 4 ^ s * (8 * t + 7)) →
    ∃ u v w : ℕ, u ^ 2 + v ^ 2 + w ^ 2 = m := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro hm
    rcases Nat.eq_zero_or_pos m with h0 | h0
    · exact ⟨0, 0, 0, by rw [h0]; rfl⟩
    by_cases h4 : m % 4 = 0
    · obtain ⟨k, hk⟩ : ∃ k, m = 4 * k := ⟨m / 4, by omega⟩
      obtain ⟨u, v, w, h⟩ := ih k (by omega) (by
        rintro ⟨s, t, hst⟩
        exact hm ⟨s + 1, t, by rw [hk, hst]; ring⟩)
      exact ⟨2 * u, 2 * v, 2 * w, by rw [hk, ← h]; ring⟩
    · have h7 : m % 8 ≠ 7 := fun h => hm ⟨0, m / 8, by omega⟩
      have key : ∃ u v w : ℤ, u ^ 2 + v ^ 2 + w ^ 2 = m := by
        by_cases he : m % 4 = 2
        · exact caseE m he
        · by_cases h3 : m % 8 = 3
          · exact caseO m 1 ((m - 1) / 2) (by omega) (Or.inl rfl) (by omega) (by omega)
          · exact caseO m 3 ((3 * m - 1) / 2) (by omega) (Or.inr rfl) (by omega) (by omega)
      obtain ⟨u, v, w, h⟩ := key
      refine ⟨u.natAbs, v.natAbs, w.natAbs, ?_⟩
      apply Int.natCast_inj.mp
      push_cast [Int.natCast_natAbs, sq_abs]
      exact h

theorem cor : ∀ m : ℕ, (¬∃ s t : ℕ, m = 4 ^ s * (8 * t + 7)) → ∃ u v w : ℕ, u ^ 2 + v ^ 2 + w ^ 2 = m :=
  three_squares

end ThreeSquares

namespace SqRows

def Sol (n : ℕ) : Prop :=
  ∃ w x y z k : ℤ, w^2+x^2+y^2+z^2=n ∧ -x ≤ w ∧ w ≤ x ∧ 0 ≤ y ∧ y ≤ x ∧
    y ≤ z ∧ w+x+y-z=k^2 ∧ w<k^2

structure Row (n : ℕ) (s m a b c d : ℤ) : Prop where
  total : a+b+c+d=s
  norm : a^2+b^2+c^2+d^2=n
  ma : m ∣ 4*a-s
  mb : m ∣ 4*b-s
  mc : m ∣ 4*c-s
  md : m ∣ 4*d-s

def legal (s m x : ℤ) := 3*m ∣ 4*x-s

def r (s a b : ℤ) := 2*((s-a)/3)-b
def Sort4 (a b c d : ℤ) : Prop := a ≥ b ∧ b ≥ c ∧ c ≥ d
def Wide (s a d : ℤ) : Prop := 3*s ≤ 2*a ∨ 2*d ≤ -s

variable {n : ℕ} {s m a b c d : ℤ}

theorem Row.sw (g : Row n s m a b c d) : Row n s m b a c d :=
  ⟨by linarith [g.total],by linarith [g.norm],g.mb,g.ma,g.mc,g.md⟩
theorem Row.tw (g : Row n s m a b c d) : Row n s m a c b d :=
  ⟨by linarith [g.total],by linarith [g.norm],g.ma,g.mc,g.mb,g.md⟩
theorem Row.fl (g : Row n s m a b c d) : Row n s m a b d c :=
  ⟨by linarith [g.total],by linarith [g.norm],g.ma,g.mb,g.md,g.mc⟩

theorem Row.exists_sorted (g : Row n s m a b c d) :
    ∃ x y z w, Row n s m x y z w ∧ Sort4 x y z w := by
  suffices ∀ x y z w, Row n s m x y z w → y ≤ x → w ≤ z →
      ∃ x y z w, Row n s m x y z w ∧ Sort4 x y z w by
    rcases le_total a b with h|h <;> rcases le_total c d with j|j
    · exact this _ _ _ _ g.sw.fl h j
    · exact this _ _ _ _ g.sw h j
    · exact this _ _ _ _ g.fl h j
    · exact this _ _ _ _ g h j
  intro x y z w G H J
  rcases le_total y z with h|h
  · rcases le_total x w with j|j
    · exact ⟨_,_,_,_,G.tw.sw.fl.tw,by unfold Sort4; omega⟩
    rcases le_total x z with l|l <;> rcases le_total y w with k|k
    · exact ⟨_,_,_,_,G.tw.sw.fl,by unfold Sort4; omega⟩
    · exact ⟨_,_,_,_,G.tw.sw,by unfold Sort4; omega⟩
    · exact ⟨_,_,_,_,G.tw.fl,by unfold Sort4; omega⟩
    · exact ⟨_,_,_,_,G.tw,by unfold Sort4; omega⟩
  exact ⟨_,_,_,_,G,by unfold Sort4; omega⟩

theorem legal.dv (h : legal s m a) : 3 ∣ s-a := by
  obtain ⟨k,hk⟩ := h
  exact ⟨a-m*k,by linarith⟩

theorem Row.turn (g : Row n s m a b c d) (h : legal s m a) :
    Row n s m a (r s a b) (r s a c) (r s a d) := by
  have t := g.total
  have e := Int.mul_ediv_cancel' h.dv
  have er : 3*((s-a)/3) = s-a := by omega
  have go (x : ℤ) (hx : m ∣ 4*x-s) : m ∣ 4*r s a x - s := by
    obtain ⟨l,hl⟩ := h
    obtain ⟨k,hk⟩ := hx
    refine ⟨-k-2*l,?_⟩
    unfold r
    linarith
  refine ⟨?_,?_,g.ma,go _ g.mb,go _ g.mc,go _ g.md⟩
  · unfold r; omega
  · unfold r
    linear_combination g.norm + 4*((s-a)/3)*er - 4*((s-a)/3)*t

theorem sq3 (x : ℤ) : (x^2%3=0 ∧ 3 ∣ x) ∨ (x^2%3=1 ∧ ¬ 3 ∣ x) := by
  rw [pow_two,Int.mul_emod]
  have : x%3=0 ∨ x%3=1 ∨ x%3=2 := by omega
  rcases this with h|h|h <;> rw [h] <;> norm_num <;> omega

def Pair (s m a b c d : ℤ) :=
  legal s m a ∧ legal s m b ∨ legal s m a ∧ legal s m c ∨
  legal s m a ∧ legal s m d ∨ legal s m b ∧ legal s m c ∨
  legal s m b ∧ legal s m d ∨ legal s m c ∧ legal s m d

def Split (n : ℕ) (s m : ℤ) : Prop :=
  0 < m ∧ ∃ u : ℤ, 4*n-s^2=m^2*(3*u+2)

theorem Row.pair (g : Row n s m a b c d) (h : Split n s m) : Pair s m a b c d := by
  obtain ⟨hm,u,hu⟩ := h
  obtain ⟨x,hx⟩ := g.ma
  obtain ⟨y,hy⟩ := g.mb
  obtain ⟨z,hz⟩ := g.mc
  obtain ⟨w,hw⟩ := g.md
  have e : x^2+y^2+z^2+w^2=4*(3*u+2) := by
    apply mul_left_cancel₀ (show m^2 ≠ 0 by positivity)
    rw [mul_add,mul_add,mul_add,←mul_pow,←mul_pow,←mul_pow,←mul_pow,
      ←hx,←hy,←hz,←hw,←mul_assoc,mul_comm (m^2),mul_assoc,←hu]
    linear_combination 16*g.norm - 8*s*g.total
  have go (t p : ℤ) (ht : 4*t-s=m*p) (hp : 3 ∣ p) : legal s m t := by
    obtain ⟨k,hk⟩ := hp
    exact ⟨k,by rw [ht,hk];ring⟩
  have E : 3 ∣ x ∧ 3 ∣ y ∨ 3 ∣ x ∧ 3 ∣ z ∨ 3 ∣ x ∧ 3 ∣ w ∨
      3 ∣ y ∧ 3 ∣ z ∨ 3 ∣ y ∧ 3 ∣ w ∨ 3 ∣ z ∧ 3 ∣ w := by
    have X := sq3 x
    have Y := sq3 y
    have Z := sq3 z
    have W := sq3 w
    omega
  unfold Pair
  exact E.imp (And.imp (go _ _ hx) (go _ _ hy)) (Or.imp (And.imp (go _ _ hx) (go _ _ hz))
    (Or.imp (And.imp (go _ _ hx) (go _ _ hw)) (Or.imp (And.imp (go _ _ hy) (go _ _ hz))
      (Or.imp (And.imp (go _ _ hy) (go _ _ hw)) (And.imp (go _ _ hz) (go _ _ hw))))))

end SqRows

namespace SqRows
def Loss (s a b c d : ℤ) : Prop :=
  a < 0 ∧ b < 0 ∧ c < 0 ∨
  a < 0 ∧ b < 0 ∧ d < 0 ∨
  a < 0 ∧ c < 0 ∧ d < 0 ∨
  b < 0 ∧ c < 0 ∧ d < 0 ∨
  a ≥ s ∧ b ≥ s ∧ c ≥ s ∨
  a ≥ s ∧ b ≥ s ∧ d ≥ s ∨
  a ≥ s ∧ c ≥ s ∧ d ≥ s ∨
  b ≥ s ∧ c ≥ s ∧ d ≥ s ∨
  (a + c > 0 ∧ a + d > 0 ∧ b + c > 0 ∧ b + d > 0 ∧ (a ≥ s ∧ b ≥ s ∨ c < 0 ∧ d < 0)) ∨
  (a + b > 0 ∧ a + d > 0 ∧ c + b > 0 ∧ c + d > 0 ∧ (a ≥ s ∧ c ≥ s ∨ b < 0 ∧ d < 0)) ∨
  (a + b > 0 ∧ a + c > 0 ∧ d + b > 0 ∧ d + c > 0 ∧ (a ≥ s ∧ d ≥ s ∨ b < 0 ∧ c < 0)) ∨
  (b + a > 0 ∧ b + d > 0 ∧ c + a > 0 ∧ c + d > 0 ∧ (b ≥ s ∧ c ≥ s ∨ a < 0 ∧ d < 0)) ∨
  (b + a > 0 ∧ b + c > 0 ∧ d + a > 0 ∧ d + c > 0 ∧ (b ≥ s ∧ d ≥ s ∨ a < 0 ∧ c < 0)) ∨
  (c + a > 0 ∧ c + b > 0 ∧ d + a > 0 ∧ d + b > 0 ∧ (c ≥ s ∧ d ≥ s ∨ a < 0 ∧ b < 0))
def NoHigh (s a b c d : ℤ) : Prop :=
  a < 0 ∧ b < 0 ∧ c < 0 ∨
  a < 0 ∧ b < 0 ∧ d < 0 ∨
  a < 0 ∧ c < 0 ∧ d < 0 ∨
  b < 0 ∧ c < 0 ∧ d < 0 ∨
  (a + c > 0 ∧ a + d > 0 ∧ b + c > 0 ∧ b + d > 0 ∧ (a ≥ s ∧ b ≥ s ∨ c < 0 ∧ d < 0)) ∨
  (a + b > 0 ∧ a + d > 0 ∧ c + b > 0 ∧ c + d > 0 ∧ (a ≥ s ∧ c ≥ s ∨ b < 0 ∧ d < 0)) ∨
  (a + b > 0 ∧ a + c > 0 ∧ d + b > 0 ∧ d + c > 0 ∧ (a ≥ s ∧ d ≥ s ∨ b < 0 ∧ c < 0)) ∨
  (b + a > 0 ∧ b + d > 0 ∧ c + a > 0 ∧ c + d > 0 ∧ (b ≥ s ∧ c ≥ s ∨ a < 0 ∧ d < 0)) ∨
  (b + a > 0 ∧ b + c > 0 ∧ d + a > 0 ∧ d + c > 0 ∧ (b ≥ s ∧ d ≥ s ∨ a < 0 ∧ c < 0)) ∨
  (c + a > 0 ∧ c + b > 0 ∧ d + a > 0 ∧ d + b > 0 ∧ (c ≥ s ∧ d ≥ s ∨ a < 0 ∧ b < 0))
def Low (a b c d : ℤ) : Prop :=
  a < 0 ∧ b < 0 ∧ c < 0 ∨
  a < 0 ∧ b < 0 ∧ d < 0 ∨
  a < 0 ∧ c < 0 ∧ d < 0 ∨
  b < 0 ∧ c < 0 ∧ d < 0

end SqRows

namespace SqRows
structure Large (n : ℕ) (s m : ℤ) : Prop where
  sq : IsSquare s
  pos : 0 < s
  big : 3*s^2 ≤ n
  spl : Split n s m
  fail : ¬ Sol n
variable {n : ℕ} {s m a b c d : ℤ}
theorem Row.wide (g : Row n s m a b c d) (h : Large n s m) (l : Sort4 a b c d) : Wide s a d := by
  have T := g.total
  have N := g.norm
  have P := h.pos
  have H := h.big
  unfold Sort4 at l
  unfold Wide
  by_contra! bad
  by_cases j : a ≤ s
  · nlinarith only [N,H,show 0<s^2 by positivity,
      mul_nonneg (show 0 ≤ s-a by omega) (show 0 ≤ 2*a+s by omega),
      mul_nonneg (show 0 ≤ s-b by omega) (show 0 ≤ 2*b+s by omega),
      mul_nonneg (show 0 ≤ s-c by omega) (show 0 ≤ 2*c+s by omega),
      mul_nonneg (show 0 ≤ s-d by omega) (show 0 ≤ 2*d+s by omega),
      congrArg (fun t => s*t) T]
  · nlinarith only [N,H,
      mul_nonneg (show 0 ≤ 2*b+s by omega) (show 0 ≤ 2*c+s by omega),
      mul_nonneg (show 0 ≤ 2*b+s by omega) (show 0 ≤ 2*d+s by omega),
      mul_nonneg (show 0 ≤ 2*c+s by omega) (show 0 ≤ 2*d+s by omega),
      mul_pos (show 0 < 3*s-2*a by omega) (show 0 < 2*a-s by omega),
      congrArg (fun t => t^2) (show b+c+d=s-a by omega),
      congrArg (fun t => s*t) (show b+c+d=s-a by omega)]

theorem Row.classify (g : Row n s m a b c d) (h : Large n s m) (l : Sort4 a b c d) :
    b < 0 ∨ c ≥ s ∨ (b+d>0 ∧ (b≥s ∨ c<0)) := by
  have T := g.total
  have W := g.wide h l
  have P := h.pos
  obtain ⟨k,hk⟩ := h.sq
  have E : s=k^2 := by rw [hk,pow_two]
  unfold Sort4 at l
  unfold Wide at W
  by_contra! bad
  apply h.fail
  by_cases j : b+d ≤ 0
  · exact ⟨c,a,b,-d,k,by nlinarith [g.norm],by omega,by omega,by omega,by omega,by omega,by omega,by omega⟩
  exact ⟨b,a,c,-d,k,by nlinarith [g.norm],by omega,by omega,by omega,by omega,by omega,by omega,by omega⟩

theorem transfer {P : ℤ → ℤ → ℤ → ℤ → Prop}
    (sw : ∀ a b c d, P b a c d → P a b c d)
    (tw : ∀ a b c d, P a c b d → P a b c d)
    (fl : ∀ a b c d, P a b d c → P a b c d)
    (ord : ∀ a b c d, Row n s m a b c d → Sort4 a b c d → P a b c d)
    (g : Row n s m a b c d) : P a b c d := by
  suffices ∀ x y z w, Row n s m x y z w → y ≤ x → w ≤ z → P x y z w by
    rcases le_total a b with h|h <;> rcases le_total c d with j|j
    · exact sw _ _ _ _ (fl _ _ _ _ (this _ _ _ _ g.sw.fl h j))
    · exact sw _ _ _ _ (this _ _ _ _ g.sw h j)
    · exact fl _ _ _ _ (this _ _ _ _ g.fl h j)
    · exact this _ _ _ _ g h j
  intro x y z w G H J
  rcases le_total y z with h|h
  · apply tw
    rcases le_total x w with j|j
    · apply sw; apply fl; apply tw
      exact ord _ _ _ _ G.tw.sw.fl.tw (by unfold Sort4; omega)
    rcases le_total x z with l|l <;> rcases le_total y w with k|k
    · apply sw; apply fl; exact ord _ _ _ _ G.tw.sw.fl (by unfold Sort4; omega)
    · apply sw; exact ord _ _ _ _ G.tw.sw (by unfold Sort4; omega)
    · apply fl; exact ord _ _ _ _ G.tw.fl (by unfold Sort4; omega)
    · exact ord _ _ _ _ G.tw (by unfold Sort4; omega)
  exact ord _ _ _ _ G (by unfold Sort4; omega)

set_option maxHeartbeats 3000000 in
lemma toLoss (h : Large n s m)
    (g : Row n s m a b c d) : Loss s a b c d := by
  refine transfer (P := Loss s) ?_ ?_ ?_ ?_ g
  · intro a b c d h₁
    unfold Loss at *
    rcases h₁ with u|u|u|u|u|u|u|u|u|u|u|u|u|u
    · apply Or.inl; omega
    · apply Or.inr; apply Or.inl; omega
    · apply Or.inr; apply Or.inr; apply Or.inr; apply Or.inl; omega
    · apply Or.inr; apply Or.inr; apply Or.inl; omega
    · apply Or.inr; apply Or.inr; apply Or.inr; apply Or.inr; apply Or.inl; omega
    · apply Or.inr; apply Or.inr; apply Or.inr; apply Or.inr; apply Or.inr; apply Or.inl; omega
    · apply Or.inr; apply Or.inr; apply Or.inr; apply Or.inr; apply Or.inr; apply Or.inr; apply Or.inr; apply Or.inl; omega
    · apply Or.inr; apply Or.inr; apply Or.inr; apply Or.inr; apply Or.inr; apply Or.inr; apply Or.inl; omega
    · apply Or.inr; apply Or.inr; apply Or.inr; apply Or.inr; apply Or.inr; apply Or.inr; apply Or.inr; apply Or.inr; apply Or.inl; omega
    · apply Or.inr; apply Or.inr; apply Or.inr; apply Or.inr; apply Or.inr; apply Or.inr; apply Or.inr; apply Or.inr; apply Or.inr; apply Or.inr; apply Or.inr; apply Or.inl; omega
    · apply Or.inr; apply Or.inr; apply Or.inr; apply Or.inr; apply Or.inr; apply Or.inr; apply Or.inr; apply Or.inr; apply Or.inr; apply Or.inr; apply Or.inr; apply Or.inr; apply Or.inl; omega
    · apply Or.inr; apply Or.inr; apply Or.inr; apply Or.inr; apply Or.inr; apply Or.inr; apply Or.inr; apply Or.inr; apply Or.inr; apply Or.inl; omega
    · apply Or.inr; apply Or.inr; apply Or.inr; apply Or.inr; apply Or.inr; apply Or.inr; apply Or.inr; apply Or.inr; apply Or.inr; apply Or.inr; apply Or.inl; omega
    · apply Or.inr; apply Or.inr; apply Or.inr; apply Or.inr; apply Or.inr; apply Or.inr; apply Or.inr; apply Or.inr; apply Or.inr; apply Or.inr; apply Or.inr; apply Or.inr; apply Or.inr; omega
  · intro a b c d h₁
    unfold Loss at *
    rcases h₁ with u|u|u|u|u|u|u|u|u|u|u|u|u|u
    · apply Or.inl; omega
    · apply Or.inr; apply Or.inr; apply Or.inl; omega
    · apply Or.inr; apply Or.inl; omega
    · apply Or.inr; apply Or.inr; apply Or.inr; apply Or.inl; omega
    · apply Or.inr; apply Or.inr; apply Or.inr; apply Or.inr; apply Or.inl; omega
    · apply Or.inr; apply Or.inr; apply Or.inr; apply Or.inr; apply Or.inr; apply Or.inr; apply Or.inl; omega
    · apply Or.inr; apply Or.inr; apply Or.inr; apply Or.inr; apply Or.inr; apply Or.inl; omega
    · apply Or.inr; apply Or.inr; apply Or.inr; apply Or.inr; apply Or.inr; apply Or.inr; apply Or.inr; apply Or.inl; omega
    · apply Or.inr; apply Or.inr; apply Or.inr; apply Or.inr; apply Or.inr; apply Or.inr; apply Or.inr; apply Or.inr; apply Or.inr; apply Or.inl; omega
    · apply Or.inr; apply Or.inr; apply Or.inr; apply Or.inr; apply Or.inr; apply Or.inr; apply Or.inr; apply Or.inr; apply Or.inl; omega
    · apply Or.inr; apply Or.inr; apply Or.inr; apply Or.inr; apply Or.inr; apply Or.inr; apply Or.inr; apply Or.inr; apply Or.inr; apply Or.inr; apply Or.inl; omega
    · apply Or.inr; apply Or.inr; apply Or.inr; apply Or.inr; apply Or.inr; apply Or.inr; apply Or.inr; apply Or.inr; apply Or.inr; apply Or.inr; apply Or.inr; apply Or.inl; omega
    · apply Or.inr; apply Or.inr; apply Or.inr; apply Or.inr; apply Or.inr; apply Or.inr; apply Or.inr; apply Or.inr; apply Or.inr; apply Or.inr; apply Or.inr; apply Or.inr; apply Or.inr; omega
    · apply Or.inr; apply Or.inr; apply Or.inr; apply Or.inr; apply Or.inr; apply Or.inr; apply Or.inr; apply Or.inr; apply Or.inr; apply Or.inr; apply Or.inr; apply Or.inr; apply Or.inl; omega
  · intro a b c d h₁
    unfold Loss at *
    rcases h₁ with u|u|u|u|u|u|u|u|u|u|u|u|u|u
    · apply Or.inr; apply Or.inl; omega
    · apply Or.inl; omega
    · apply Or.inr; apply Or.inr; apply Or.inl; omega
    · apply Or.inr; apply Or.inr; apply Or.inr; apply Or.inl; omega
    · apply Or.inr; apply Or.inr; apply Or.inr; apply Or.inr; apply Or.inr; apply Or.inl; omega
    · apply Or.inr; apply Or.inr; apply Or.inr; apply Or.inr; apply Or.inl; omega
    · apply Or.inr; apply Or.inr; apply Or.inr; apply Or.inr; apply Or.inr; apply Or.inr; apply Or.inl; omega
    · apply Or.inr; apply Or.inr; apply Or.inr; apply Or.inr; apply Or.inr; apply Or.inr; apply Or.inr; apply Or.inl; omega
    · apply Or.inr; apply Or.inr; apply Or.inr; apply Or.inr; apply Or.inr; apply Or.inr; apply Or.inr; apply Or.inr; apply Or.inl; omega
    · apply Or.inr; apply Or.inr; apply Or.inr; apply Or.inr; apply Or.inr; apply Or.inr; apply Or.inr; apply Or.inr; apply Or.inr; apply Or.inr; apply Or.inl; omega
    · apply Or.inr; apply Or.inr; apply Or.inr; apply Or.inr; apply Or.inr; apply Or.inr; apply Or.inr; apply Or.inr; apply Or.inr; apply Or.inl; omega
    · apply Or.inr; apply Or.inr; apply Or.inr; apply Or.inr; apply Or.inr; apply Or.inr; apply Or.inr; apply Or.inr; apply Or.inr; apply Or.inr; apply Or.inr; apply Or.inr; apply Or.inl; omega
    · apply Or.inr; apply Or.inr; apply Or.inr; apply Or.inr; apply Or.inr; apply Or.inr; apply Or.inr; apply Or.inr; apply Or.inr; apply Or.inr; apply Or.inr; apply Or.inl; omega
    · apply Or.inr; apply Or.inr; apply Or.inr; apply Or.inr; apply Or.inr; apply Or.inr; apply Or.inr; apply Or.inr; apply Or.inr; apply Or.inr; apply Or.inr; apply Or.inr; apply Or.inr; omega
  intro a b c d G L
  have C := G.classify h L
  unfold Sort4 at L
  unfold Loss
  grind -ring (splits := 80)

set_option maxHeartbeats 3000000 in
lemma toNoHigh (h : Large n s m)
    (u : ∀ a b c d, Row n s m a b c d → Sort4 a b c d → c < s)
    (g : Row n s m a b c d) : NoHigh s a b c d := by
  refine transfer (P := NoHigh s) ?_ ?_ ?_ ?_ g
  · intro a b c d h₁
    unfold NoHigh at *
    rcases h₁ with u|u|u|u|u|u|u|u|u|u
    · apply Or.inl; omega
    · apply Or.inr; apply Or.inl; omega
    · apply Or.inr; apply Or.inr; apply Or.inr; apply Or.inl; omega
    · apply Or.inr; apply Or.inr; apply Or.inl; omega
    · apply Or.inr; apply Or.inr; apply Or.inr; apply Or.inr; apply Or.inl; omega
    · apply Or.inr; apply Or.inr; apply Or.inr; apply Or.inr; apply Or.inr; apply Or.inr; apply Or.inr; apply Or.inl; omega
    · apply Or.inr; apply Or.inr; apply Or.inr; apply Or.inr; apply Or.inr; apply Or.inr; apply Or.inr; apply Or.inr; apply Or.inl; omega
    · apply Or.inr; apply Or.inr; apply Or.inr; apply Or.inr; apply Or.inr; apply Or.inl; omega
    · apply Or.inr; apply Or.inr; apply Or.inr; apply Or.inr; apply Or.inr; apply Or.inr; apply Or.inl; omega
    · apply Or.inr; apply Or.inr; apply Or.inr; apply Or.inr; apply Or.inr; apply Or.inr; apply Or.inr; apply Or.inr; apply Or.inr; omega
  · intro a b c d h₁
    unfold NoHigh at *
    rcases h₁ with u|u|u|u|u|u|u|u|u|u
    · apply Or.inl; omega
    · apply Or.inr; apply Or.inr; apply Or.inl; omega
    · apply Or.inr; apply Or.inl; omega
    · apply Or.inr; apply Or.inr; apply Or.inr; apply Or.inl; omega
    · apply Or.inr; apply Or.inr; apply Or.inr; apply Or.inr; apply Or.inr; apply Or.inl; omega
    · apply Or.inr; apply Or.inr; apply Or.inr; apply Or.inr; apply Or.inl; omega
    · apply Or.inr; apply Or.inr; apply Or.inr; apply Or.inr; apply Or.inr; apply Or.inr; apply Or.inl; omega
    · apply Or.inr; apply Or.inr; apply Or.inr; apply Or.inr; apply Or.inr; apply Or.inr; apply Or.inr; apply Or.inl; omega
    · apply Or.inr; apply Or.inr; apply Or.inr; apply Or.inr; apply Or.inr; apply Or.inr; apply Or.inr; apply Or.inr; apply Or.inr; omega
    · apply Or.inr; apply Or.inr; apply Or.inr; apply Or.inr; apply Or.inr; apply Or.inr; apply Or.inr; apply Or.inr; apply Or.inl; omega
  · intro a b c d h₁
    unfold NoHigh at *
    rcases h₁ with u|u|u|u|u|u|u|u|u|u
    · apply Or.inr; apply Or.inl; omega
    · apply Or.inl; omega
    · apply Or.inr; apply Or.inr; apply Or.inl; omega
    · apply Or.inr; apply Or.inr; apply Or.inr; apply Or.inl; omega
    · apply Or.inr; apply Or.inr; apply Or.inr; apply Or.inr; apply Or.inl; omega
    · apply Or.inr; apply Or.inr; apply Or.inr; apply Or.inr; apply Or.inr; apply Or.inr; apply Or.inl; omega
    · apply Or.inr; apply Or.inr; apply Or.inr; apply Or.inr; apply Or.inr; apply Or.inl; omega
    · apply Or.inr; apply Or.inr; apply Or.inr; apply Or.inr; apply Or.inr; apply Or.inr; apply Or.inr; apply Or.inr; apply Or.inl; omega
    · apply Or.inr; apply Or.inr; apply Or.inr; apply Or.inr; apply Or.inr; apply Or.inr; apply Or.inr; apply Or.inl; omega
    · apply Or.inr; apply Or.inr; apply Or.inr; apply Or.inr; apply Or.inr; apply Or.inr; apply Or.inr; apply Or.inr; apply Or.inr; omega
  intro a b c d G L
  have C := G.classify h L
  have D := u _ _ _ _ G L
  unfold Sort4 at L
  unfold NoHigh
  grind -ring (splits := 80)

set_option maxHeartbeats 3000000 in
lemma toLow (h : Large n s m)
    (u : ∀ a b c d, Row n s m a b c d → Sort4 a b c d → c < s)
    (w : ∀ a b c d, Row n s m a b c d → Sort4 a b c d → ¬ (b+d>0 ∧ (b≥s ∨ c<0)))
    (g : Row n s m a b c d) : Low a b c d := by
  refine transfer (P := Low) ?_ ?_ ?_ ?_ g
  · intro a b c d h₁
    unfold Low at *
    rcases h₁ with u|u|u|u
    · apply Or.inl; omega
    · apply Or.inr; apply Or.inl; omega
    · apply Or.inr; apply Or.inr; apply Or.inr; omega
    · apply Or.inr; apply Or.inr; apply Or.inl; omega
  · intro a b c d h₁
    unfold Low at *
    rcases h₁ with u|u|u|u
    · apply Or.inl; omega
    · apply Or.inr; apply Or.inr; apply Or.inl; omega
    · apply Or.inr; apply Or.inl; omega
    · apply Or.inr; apply Or.inr; apply Or.inr; omega
  · intro a b c d h₁
    unfold Low at *
    rcases h₁ with u|u|u|u
    · apply Or.inr; apply Or.inl; omega
    · apply Or.inl; omega
    · apply Or.inr; apply Or.inr; apply Or.inl; omega
    · apply Or.inr; apply Or.inr; apply Or.inr; omega
  intro a b c d G L
  have C := G.classify h L
  have D := u _ _ _ _ G L
  have E := w _ _ _ _ G L
  unfold Sort4 at L
  unfold Low
  grind -ring (splits := 80)

end SqRows

namespace SqRows
variable {s a b c d : ℤ}
set_option maxHeartbeats 2500000 in
lemma cutP01 (_hs : s > 0) (_ht : a+b+c+d=s) (ho : Sort4 a b c d)
    (_hw : Wide s a d) (_h : s ≤ c)
    (_dv0 : 3 ∣ s-a)
    (_u0 : Loss s a (r s a b) (r s a c) (r s a d))
    (_dv1 : 3 ∣ s-b)
    (_u1 : Loss s (r s b a) b (r s b c) (r s b d))
    : False := by
  unfold Sort4 at ho
  unfold Wide at _hw
  unfold r at *
  unfold Loss at _u0; rcases _u0 with u0|u0|u0|u0|u0|u0|u0|u0|u0|u0|u0|u0|u0|u0
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · unfold Loss at _u1; rcases _u1 with u1|u1|u1|u1|u1|u1|u1|u1|u1|u1|u1|u1|u1|u1
    · omega
    · omega
    · omega
    · omega
    · omega
    · omega
    · omega
    · omega
    · omega
    · omega
    · omega
    · omega
    · omega
    · omega
  · omega
  · omega
  · omega

set_option maxHeartbeats 2500000 in
lemma cutP02 (_hs : s > 0) (_ht : a+b+c+d=s) (ho : Sort4 a b c d)
    (_hw : Wide s a d) (_h : s ≤ c)
    (_dv0 : 3 ∣ s-a)
    (_u0 : Loss s a (r s a b) (r s a c) (r s a d))
    (_dv2 : 3 ∣ s-c)
    (_u2 : Loss s (r s c a) (r s c b) c (r s c d))
    : False := by
  unfold Sort4 at ho
  unfold Wide at _hw
  unfold r at *
  unfold Loss at _u0; rcases _u0 with u0|u0|u0|u0|u0|u0|u0|u0|u0|u0|u0|u0|u0|u0
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · unfold Loss at _u2; rcases _u2 with u2|u2|u2|u2|u2|u2|u2|u2|u2|u2|u2|u2|u2|u2
    · omega
    · omega
    · omega
    · omega
    · omega
    · omega
    · omega
    · omega
    · omega
    · omega
    · omega
    · omega
    · omega
    · omega
  · omega
  · omega
  · omega

set_option maxHeartbeats 2500000 in
lemma cutP0330 (_hs : s > 0) (_ht : a+b+c+d=s) (ho : Sort4 a b c d)
    (_hw : Wide s a d) (_h : s ≤ c)
    (_dv0 : 3 ∣ s-a)
    (_u0 : Loss s a (r s a b) (r s a c) (r s a d))
    (_dv3 : 3 ∣ s-d)
    (_u3 : Loss s (r s d a) (r s d b) (r s d c) d)
    (_dv30 : 3 ∣ s-(r s d a))
    (_u30 : Loss s (r s d a) (r s (r s d a) (r s d b)) (r s (r s d a) (r s d c)) (r s (r s d a) d))
    : False := by
  unfold Sort4 at ho
  unfold Wide at _hw
  unfold r at *
  unfold Loss at _u0; rcases _u0 with u0|u0|u0|u0|u0|u0|u0|u0|u0|u0|u0|u0|u0|u0
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · unfold Loss at _u3; rcases _u3 with u3|u3|u3|u3|u3|u3|u3|u3|u3|u3|u3|u3|u3|u3
    · omega
    · omega
    · omega
    · omega
    · unfold Loss at _u30; rcases _u30 with u30|u30|u30|u30|u30|u30|u30|u30|u30|u30|u30|u30|u30|u30
      · omega
      · omega
      · omega
      · omega
      · omega
      · omega
      · omega
      · omega
      · omega
      · omega
      · omega
      · omega
      · omega
      · omega
    · omega
    · omega
    · omega
    · omega
    · omega
    · omega
    · omega
    · omega
    · omega
  · omega
  · omega
  · omega

set_option maxHeartbeats 2500000 in
lemma cutP0331 (_hs : s > 0) (_ht : a+b+c+d=s) (ho : Sort4 a b c d)
    (_hw : Wide s a d) (_h : s ≤ c)
    (_dv0 : 3 ∣ s-a)
    (_u0 : Loss s a (r s a b) (r s a c) (r s a d))
    (_dv3 : 3 ∣ s-d)
    (_u3 : Loss s (r s d a) (r s d b) (r s d c) d)
    (_dv31 : 3 ∣ s-(r s d b))
    (_u31 : Loss s (r s (r s d b) (r s d a)) (r s d b) (r s (r s d b) (r s d c)) (r s (r s d b) d))
    : False := by
  unfold Sort4 at ho
  unfold Wide at _hw
  unfold r at *
  unfold Loss at _u0; rcases _u0 with u0|u0|u0|u0|u0|u0|u0|u0|u0|u0|u0|u0|u0|u0
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · unfold Loss at _u3; rcases _u3 with u3|u3|u3|u3|u3|u3|u3|u3|u3|u3|u3|u3|u3|u3
    · omega
    · omega
    · omega
    · omega
    · unfold Loss at _u31; rcases _u31 with u31|u31|u31|u31|u31|u31|u31|u31|u31|u31|u31|u31|u31|u31
      · omega
      · omega
      · omega
      · omega
      · omega
      · omega
      · omega
      · omega
      · omega
      · omega
      · omega
      · omega
      · omega
      · omega
    · omega
    · omega
    · omega
    · omega
    · omega
    · omega
    · omega
    · omega
    · omega
  · omega
  · omega
  · omega

set_option maxHeartbeats 2500000 in
lemma cutP0332 (_hs : s > 0) (_ht : a+b+c+d=s) (ho : Sort4 a b c d)
    (_hw : Wide s a d) (_h : s ≤ c)
    (_dv0 : 3 ∣ s-a)
    (_u0 : Loss s a (r s a b) (r s a c) (r s a d))
    (_dv3 : 3 ∣ s-d)
    (_u3 : Loss s (r s d a) (r s d b) (r s d c) d)
    (_dv32 : 3 ∣ s-(r s d c))
    (_u32 : Loss s (r s (r s d c) (r s d a)) (r s (r s d c) (r s d b)) (r s d c) (r s (r s d c) d))
    : False := by
  unfold Sort4 at ho
  unfold Wide at _hw
  unfold r at *
  unfold Loss at _u0; rcases _u0 with u0|u0|u0|u0|u0|u0|u0|u0|u0|u0|u0|u0|u0|u0
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · unfold Loss at _u3; rcases _u3 with u3|u3|u3|u3|u3|u3|u3|u3|u3|u3|u3|u3|u3|u3
    · omega
    · omega
    · omega
    · omega
    · unfold Loss at _u32; rcases _u32 with u32|u32|u32|u32|u32|u32|u32|u32|u32|u32|u32|u32|u32|u32
      · omega
      · omega
      · omega
      · omega
      · omega
      · omega
      · omega
      · omega
      · omega
      · omega
      · omega
      · omega
      · omega
      · omega
    · omega
    · omega
    · omega
    · omega
    · omega
    · omega
    · omega
    · omega
    · omega
  · omega
  · omega
  · omega

set_option maxHeartbeats 2500000 in
lemma cutP12 (_hs : s > 0) (_ht : a+b+c+d=s) (ho : Sort4 a b c d)
    (_hw : Wide s a d) (_h : s ≤ c)
    (_dv1 : 3 ∣ s-b)
    (_u1 : Loss s (r s b a) b (r s b c) (r s b d))
    (_dv2 : 3 ∣ s-c)
    (_u2 : Loss s (r s c a) (r s c b) c (r s c d))
    : False := by
  unfold Sort4 at ho
  unfold Wide at _hw
  unfold r at *
  unfold Loss at _u1; rcases _u1 with u1|u1|u1|u1|u1|u1|u1|u1|u1|u1|u1|u1|u1|u1
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega

set_option maxHeartbeats 2500000 in
lemma cutP13 (_hs : s > 0) (_ht : a+b+c+d=s) (ho : Sort4 a b c d)
    (_hw : Wide s a d) (_h : s ≤ c)
    (_dv1 : 3 ∣ s-b)
    (_u1 : Loss s (r s b a) b (r s b c) (r s b d))
    (_dv3 : 3 ∣ s-d)
    (_u3 : Loss s (r s d a) (r s d b) (r s d c) d)
    : False := by
  unfold Sort4 at ho
  unfold Wide at _hw
  unfold r at *
  unfold Loss at _u1; rcases _u1 with u1|u1|u1|u1|u1|u1|u1|u1|u1|u1|u1|u1|u1|u1
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega

set_option maxHeartbeats 2500000 in
lemma cutP23 (_hs : s > 0) (_ht : a+b+c+d=s) (ho : Sort4 a b c d)
    (_hw : Wide s a d) (_h : s ≤ c)
    (_dv2 : 3 ∣ s-c)
    (_u2 : Loss s (r s c a) (r s c b) c (r s c d))
    (_dv3 : 3 ∣ s-d)
    (_u3 : Loss s (r s d a) (r s d b) (r s d c) d)
    : False := by
  unfold Sort4 at ho
  unfold Wide at _hw
  unfold r at *
  unfold Loss at _u2; rcases _u2 with u2|u2|u2|u2|u2|u2|u2|u2|u2|u2|u2|u2|u2|u2
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega

set_option maxHeartbeats 2500000 in
lemma cutB01 (_hs : s > 0) (_ht : a+b+c+d=s) (ho : Sort4 a b c d)
    (_hw : Wide s a d) (_h : b+d>0 ∧ (b≥s ∨ c<0))
    (_dv0 : 3 ∣ s-a)
    (_u0 : NoHigh s a (r s a b) (r s a c) (r s a d))
    (_dv1 : 3 ∣ s-b)
    (_u1 : NoHigh s (r s b a) b (r s b c) (r s b d))
    : False := by
  unfold Sort4 at ho
  unfold Wide at _hw
  unfold r at *
  unfold NoHigh at _u0; rcases _u0 with u0|u0|u0|u0|u0|u0|u0|u0|u0|u0
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega

set_option maxHeartbeats 2500000 in
lemma cutB02 (_hs : s > 0) (_ht : a+b+c+d=s) (ho : Sort4 a b c d)
    (_hw : Wide s a d) (_h : b+d>0 ∧ (b≥s ∨ c<0))
    (_dv0 : 3 ∣ s-a)
    (_u0 : NoHigh s a (r s a b) (r s a c) (r s a d))
    (_dv2 : 3 ∣ s-c)
    (_u2 : NoHigh s (r s c a) (r s c b) c (r s c d))
    : False := by
  unfold Sort4 at ho
  unfold Wide at _hw
  unfold r at *
  unfold NoHigh at _u0; rcases _u0 with u0|u0|u0|u0|u0|u0|u0|u0|u0|u0
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega

set_option maxHeartbeats 2500000 in
lemma cutB03 (_hs : s > 0) (_ht : a+b+c+d=s) (ho : Sort4 a b c d)
    (_hw : Wide s a d) (_h : b+d>0 ∧ (b≥s ∨ c<0))
    (_dv0 : 3 ∣ s-a)
    (_u0 : NoHigh s a (r s a b) (r s a c) (r s a d))
    (_dv3 : 3 ∣ s-d)
    (_u3 : NoHigh s (r s d a) (r s d b) (r s d c) d)
    : False := by
  unfold Sort4 at ho
  unfold Wide at _hw
  unfold r at *
  unfold NoHigh at _u0; rcases _u0 with u0|u0|u0|u0|u0|u0|u0|u0|u0|u0
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega

set_option maxHeartbeats 2500000 in
lemma cutB12 (_hs : s > 0) (_ht : a+b+c+d=s) (ho : Sort4 a b c d)
    (_hw : Wide s a d) (_h : b+d>0 ∧ (b≥s ∨ c<0))
    (_dv1 : 3 ∣ s-b)
    (_u1 : NoHigh s (r s b a) b (r s b c) (r s b d))
    (_dv2 : 3 ∣ s-c)
    (_u2 : NoHigh s (r s c a) (r s c b) c (r s c d))
    : False := by
  unfold Sort4 at ho
  unfold Wide at _hw
  unfold r at *
  unfold NoHigh at _u1; rcases _u1 with u1|u1|u1|u1|u1|u1|u1|u1|u1|u1
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega

set_option maxHeartbeats 2500000 in
lemma cutB13 (_hs : s > 0) (_ht : a+b+c+d=s) (ho : Sort4 a b c d)
    (_hw : Wide s a d) (_h : b+d>0 ∧ (b≥s ∨ c<0))
    (_dv1 : 3 ∣ s-b)
    (_u1 : NoHigh s (r s b a) b (r s b c) (r s b d))
    (_dv3 : 3 ∣ s-d)
    (_u3 : NoHigh s (r s d a) (r s d b) (r s d c) d)
    : False := by
  unfold Sort4 at ho
  unfold Wide at _hw
  unfold r at *
  unfold NoHigh at _u1; rcases _u1 with u1|u1|u1|u1|u1|u1|u1|u1|u1|u1
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega

set_option maxHeartbeats 2500000 in
lemma cutB2330 (_hs : s > 0) (_ht : a+b+c+d=s) (ho : Sort4 a b c d)
    (hw : Wide s a d) (_h : b+d>0 ∧ (b≥s ∨ c<0))
    (_dv2 : 3 ∣ s-c)
    (_u2 : NoHigh s (r s c a) (r s c b) c (r s c d))
    (_dv3 : 3 ∣ s-d)
    (_u3 : NoHigh s (r s d a) (r s d b) (r s d c) d)
    (_dv30 : 3 ∣ s-(r s d a))
    (_u30 : NoHigh s (r s d a) (r s (r s d a) (r s d b)) (r s (r s d a) (r s d c)) (r s (r s d a) d))
    : False := by
  unfold Sort4 at ho
  unfold Wide at hw
  unfold r at *
  unfold NoHigh at _u2; rcases _u2 with u2|u2|u2|u2|u2|u2|u2|u2|u2|u2
  · unfold NoHigh at _u3; rcases _u3 with u3|u3|u3|u3|u3|u3|u3|u3|u3|u3
    · omega
    · unfold NoHigh at _u30; rcases _u30 with u30|u30|u30|u30|u30|u30|u30|u30|u30|u30
      · omega
      · omega
      · omega
      · omega
      · omega
      · omega
      · omega
      · omega
      · omega
      · omega
    · omega
    · omega
    · omega
    · omega
    · omega
    · omega
    · omega
    · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega

set_option maxHeartbeats 2500000 in
lemma cutB2331 (_hs : s > 0) (_ht : a+b+c+d=s) (ho : Sort4 a b c d)
    (hw : Wide s a d) (_h : b+d>0 ∧ (b≥s ∨ c<0))
    (_dv2 : 3 ∣ s-c)
    (_u2 : NoHigh s (r s c a) (r s c b) c (r s c d))
    (_dv3 : 3 ∣ s-d)
    (_u3 : NoHigh s (r s d a) (r s d b) (r s d c) d)
    (_dv31 : 3 ∣ s-(r s d b))
    (_u31 : NoHigh s (r s (r s d b) (r s d a)) (r s d b) (r s (r s d b) (r s d c)) (r s (r s d b) d))
    : False := by
  unfold Sort4 at ho
  unfold Wide at hw
  unfold r at *
  unfold NoHigh at _u2; rcases _u2 with u2|u2|u2|u2|u2|u2|u2|u2|u2|u2
  · unfold NoHigh at _u3; rcases _u3 with u3|u3|u3|u3|u3|u3|u3|u3|u3|u3
    · omega
    · unfold NoHigh at _u31; rcases _u31 with u31|u31|u31|u31|u31|u31|u31|u31|u31|u31
      · omega
      · omega
      · omega
      · omega
      · omega
      · omega
      · omega
      · omega
      · omega
      · omega
    · omega
    · omega
    · omega
    · omega
    · omega
    · omega
    · omega
    · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega

set_option maxHeartbeats 2500000 in
lemma cutB2332320 (_hs : s > 0) (_ht : a+b+c+d=s) (ho : Sort4 a b c d)
    (hw : Wide s a d) (_h : b+d>0 ∧ (b≥s ∨ c<0))
    (_dv2 : 3 ∣ s-c)
    (_u2 : NoHigh s (r s c a) (r s c b) c (r s c d))
    (_dv3 : 3 ∣ s-d)
    (_u3 : NoHigh s (r s d a) (r s d b) (r s d c) d)
    (_dv32 : 3 ∣ s-(r s d c))
    (_u32 : NoHigh s (r s (r s d c) (r s d a)) (r s (r s d c) (r s d b)) (r s d c) (r s (r s d c) d))
    (_dv320 : 3 ∣ s-(r s (r s d c) (r s d a)))
    (_u320 : NoHigh s (r s (r s d c) (r s d a)) (r s (r s (r s d c) (r s d a)) (r s (r s d c) (r s d b))) (r s (r s (r s d c) (r s d a)) (r s d c)) (r s (r s (r s d c) (r s d a)) (r s (r s d c) d)))
    : False := by
  unfold Sort4 at ho
  unfold Wide at hw
  unfold r at *
  unfold NoHigh at _u2; rcases _u2 with u2|u2|u2|u2|u2|u2|u2|u2|u2|u2
  · unfold NoHigh at _u3; rcases _u3 with u3|u3|u3|u3|u3|u3|u3|u3|u3|u3
    · omega
    · unfold NoHigh at _u32; rcases _u32 with u32|u32|u32|u32|u32|u32|u32|u32|u32|u32
      · omega
      · unfold NoHigh at _u320; rcases _u320 with u320|u320|u320|u320|u320|u320|u320|u320|u320|u320
        · omega
        · omega
        · omega
        · omega
        · omega
        · omega
        · omega
        · omega
        · omega
        · omega
      · omega
      · omega
      · omega
      · omega
      · omega
      · omega
      · omega
      · omega
    · omega
    · omega
    · omega
    · omega
    · omega
    · omega
    · omega
    · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega

set_option maxHeartbeats 2500000 in
lemma cutB2332321 (_hs : s > 0) (_ht : a+b+c+d=s) (ho : Sort4 a b c d)
    (hw : Wide s a d) (_h : b+d>0 ∧ (b≥s ∨ c<0))
    (_dv2 : 3 ∣ s-c)
    (_u2 : NoHigh s (r s c a) (r s c b) c (r s c d))
    (_dv3 : 3 ∣ s-d)
    (_u3 : NoHigh s (r s d a) (r s d b) (r s d c) d)
    (_dv32 : 3 ∣ s-(r s d c))
    (_u32 : NoHigh s (r s (r s d c) (r s d a)) (r s (r s d c) (r s d b)) (r s d c) (r s (r s d c) d))
    (_dv321 : 3 ∣ s-(r s (r s d c) (r s d b)))
    (_u321 : NoHigh s (r s (r s (r s d c) (r s d b)) (r s (r s d c) (r s d a))) (r s (r s d c) (r s d b)) (r s (r s (r s d c) (r s d b)) (r s d c)) (r s (r s (r s d c) (r s d b)) (r s (r s d c) d)))
    : False := by
  unfold Sort4 at ho
  unfold Wide at hw
  unfold r at *
  unfold NoHigh at _u2; rcases _u2 with u2|u2|u2|u2|u2|u2|u2|u2|u2|u2
  · unfold NoHigh at _u3; rcases _u3 with u3|u3|u3|u3|u3|u3|u3|u3|u3|u3
    · omega
    · unfold NoHigh at _u32; rcases _u32 with u32|u32|u32|u32|u32|u32|u32|u32|u32|u32
      · omega
      · unfold NoHigh at _u321; rcases _u321 with u321|u321|u321|u321|u321|u321|u321|u321|u321|u321
        · omega
        · omega
        · omega
        · omega
        · omega
        · omega
        · omega
        · omega
        · omega
        · omega
      · omega
      · omega
      · omega
      · omega
      · omega
      · omega
      · omega
      · omega
    · omega
    · omega
    · omega
    · omega
    · omega
    · omega
    · omega
    · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega

set_option maxHeartbeats 2500000 in
lemma cutB2332323 (_hs : s > 0) (_ht : a+b+c+d=s) (ho : Sort4 a b c d)
    (hw : Wide s a d) (_h : b+d>0 ∧ (b≥s ∨ c<0))
    (_dv2 : 3 ∣ s-c)
    (_u2 : NoHigh s (r s c a) (r s c b) c (r s c d))
    (_dv3 : 3 ∣ s-d)
    (_u3 : NoHigh s (r s d a) (r s d b) (r s d c) d)
    (_dv32 : 3 ∣ s-(r s d c))
    (_u32 : NoHigh s (r s (r s d c) (r s d a)) (r s (r s d c) (r s d b)) (r s d c) (r s (r s d c) d))
    (_dv323 : 3 ∣ s-(r s (r s d c) d))
    (_u323 : NoHigh s (r s (r s (r s d c) d) (r s (r s d c) (r s d a))) (r s (r s (r s d c) d) (r s (r s d c) (r s d b))) (r s (r s (r s d c) d) (r s d c)) (r s (r s d c) d))
    : False := by
  unfold Sort4 at ho
  unfold Wide at hw
  unfold r at *
  unfold NoHigh at _u2; rcases _u2 with u2|u2|u2|u2|u2|u2|u2|u2|u2|u2
  · unfold NoHigh at _u3; rcases _u3 with u3|u3|u3|u3|u3|u3|u3|u3|u3|u3
    · omega
    · unfold NoHigh at _u32; rcases _u32 with u32|u32|u32|u32|u32|u32|u32|u32|u32|u32
      · omega
      · unfold NoHigh at _u323; rcases _u323 with u323|u323|u323|u323|u323|u323|u323|u323|u323|u323
        · omega
        · omega
        · omega
        · omega
        · omega
        · omega
        · omega
        · omega
        · omega
        · omega
      · omega
      · omega
      · omega
      · omega
      · omega
      · omega
      · omega
      · omega
    · omega
    · omega
    · omega
    · omega
    · omega
    · omega
    · omega
    · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega

set_option maxHeartbeats 2500000 in
lemma cutI01 (_hs : s > 0) (_ht : a+b+c+d=s) (ho : Sort4 a b c d)
    (_hw : Wide s a d) (_h : b < 0)
    (_dv0 : 3 ∣ s-a)
    (_u0 : Low a (r s a b) (r s a c) (r s a d))
    (_dv1 : 3 ∣ s-b)
    (_u1 : Low (r s b a) b (r s b c) (r s b d))
    : False := by
  unfold Sort4 at ho
  unfold Wide at _hw
  unfold r at *
  unfold Low at _u0; rcases _u0 with u0|u0|u0|u0
  · omega
  · omega
  · omega
  · unfold Low at _u1; rcases _u1 with u1|u1|u1|u1
    · omega
    · omega
    · omega
    · omega

set_option maxHeartbeats 2500000 in
lemma cutI02 (_hs : s > 0) (_ht : a+b+c+d=s) (ho : Sort4 a b c d)
    (_hw : Wide s a d) (_h : b < 0)
    (_dv0 : 3 ∣ s-a)
    (_u0 : Low a (r s a b) (r s a c) (r s a d))
    (_dv2 : 3 ∣ s-c)
    (_u2 : Low (r s c a) (r s c b) c (r s c d))
    : False := by
  unfold Sort4 at ho
  unfold Wide at _hw
  unfold r at *
  unfold Low at _u0; rcases _u0 with u0|u0|u0|u0
  · omega
  · omega
  · omega
  · unfold Low at _u2; rcases _u2 with u2|u2|u2|u2
    · omega
    · omega
    · omega
    · omega

set_option maxHeartbeats 2500000 in
lemma cutI03 (_hs : s > 0) (_ht : a+b+c+d=s) (ho : Sort4 a b c d)
    (_hw : Wide s a d) (_h : b < 0)
    (_dv0 : 3 ∣ s-a)
    (_u0 : Low a (r s a b) (r s a c) (r s a d))
    (_dv3 : 3 ∣ s-d)
    (_u3 : Low (r s d a) (r s d b) (r s d c) d)
    : False := by
  unfold Sort4 at ho
  unfold Wide at _hw
  unfold r at *
  unfold Low at _u0; rcases _u0 with u0|u0|u0|u0
  · omega
  · omega
  · omega
  · unfold Low at _u3; rcases _u3 with u3|u3|u3|u3
    · omega
    · omega
    · omega
    · omega

set_option maxHeartbeats 2500000 in
lemma cutI12 (_hs : s > 0) (_ht : a+b+c+d=s) (ho : Sort4 a b c d)
    (_hw : Wide s a d) (_h : b < 0)
    (_dv1 : 3 ∣ s-b)
    (_u1 : Low (r s b a) b (r s b c) (r s b d))
    (_dv2 : 3 ∣ s-c)
    (_u2 : Low (r s c a) (r s c b) c (r s c d))
    : False := by
  unfold Sort4 at ho
  unfold Wide at _hw
  unfold r at *
  unfold Low at _u1; rcases _u1 with u1|u1|u1|u1
  · omega
  · omega
  · omega
  · omega

set_option maxHeartbeats 2500000 in
lemma cutI13 (_hs : s > 0) (_ht : a+b+c+d=s) (ho : Sort4 a b c d)
    (_hw : Wide s a d) (_h : b < 0)
    (_dv1 : 3 ∣ s-b)
    (_u1 : Low (r s b a) b (r s b c) (r s b d))
    (_dv3 : 3 ∣ s-d)
    (_u3 : Low (r s d a) (r s d b) (r s d c) d)
    : False := by
  unfold Sort4 at ho
  unfold Wide at _hw
  unfold r at *
  unfold Low at _u1; rcases _u1 with u1|u1|u1|u1
  · omega
  · omega
  · omega
  · omega

set_option maxHeartbeats 2500000 in
lemma cutI23 (_hs : s > 0) (_ht : a+b+c+d=s) (ho : Sort4 a b c d)
    (_hw : Wide s a d) (_h : b < 0)
    (_dv2 : 3 ∣ s-c)
    (_u2 : Low (r s c a) (r s c b) c (r s c d))
    (_dv3 : 3 ∣ s-d)
    (_u3 : Low (r s d a) (r s d b) (r s d c) d)
    : False := by
  unfold Sort4 at ho
  unfold Wide at _hw
  unfold r at *
  unfold Low at _u2; rcases _u2 with u2|u2|u2|u2
  · omega
  · omega
  · omega
  · omega

end SqRows

namespace SqRows
variable {n : ℕ} {s m a b c d : ℤ}
theorem large_done (g : Row n s m a b c d) (h : Large n s m) : False := by
  have banP : ∀ a b c d, Row n s m a b c d → Sort4 a b c d → c < s := by
    intro a b c d G L
    by_contra! H
    rcases G.pair h.spl with ⟨e0,e1⟩|⟨e0,e2⟩|⟨e0,e3⟩|⟨e1,e2⟩|⟨e1,e3⟩|⟨e2,e3⟩
    ·
      have G0 := (G.turn e0)
      have G1 := (G.sw.turn e1).sw
      exact cutP01 h.pos G.total L (G.wide h L) H e0.dv (toLoss h G0) e1.dv (toLoss h G1)
    ·
      have G0 := (G.turn e0)
      have G2 := (G.tw.sw.turn e2).sw.tw
      exact cutP02 h.pos G.total L (G.wide h L) H e0.dv (toLoss h G0) e2.dv (toLoss h G2)
    ·
      have G0 := (G.turn e0)
      have G3 := (G.fl.tw.sw.turn e3).sw.tw.fl
      have V : legal s m (r s d a) ∨ legal s m (r s d b) ∨ legal s m (r s d c) := by
        have U := G3.pair h.spl
        unfold Pair at U
        tauto
      rcases V with e30|e31|e32
      · have G30 := (G3.turn e30)
        exact cutP0330 h.pos G.total L (G.wide h L) H e0.dv (toLoss h G0) e3.dv (toLoss h G3) e30.dv (toLoss h G30)
      · have G31 := (G3.sw.turn e31).sw
        exact cutP0331 h.pos G.total L (G.wide h L) H e0.dv (toLoss h G0) e3.dv (toLoss h G3) e31.dv (toLoss h G31)
      · have G32 := (G3.tw.sw.turn e32).sw.tw
        exact cutP0332 h.pos G.total L (G.wide h L) H e0.dv (toLoss h G0) e3.dv (toLoss h G3) e32.dv (toLoss h G32)
    ·
      have G1 := (G.sw.turn e1).sw
      have G2 := (G.tw.sw.turn e2).sw.tw
      exact cutP12 h.pos G.total L (G.wide h L) H e1.dv (toLoss h G1) e2.dv (toLoss h G2)
    ·
      have G1 := (G.sw.turn e1).sw
      have G3 := (G.fl.tw.sw.turn e3).sw.tw.fl
      exact cutP13 h.pos G.total L (G.wide h L) H e1.dv (toLoss h G1) e3.dv (toLoss h G3)
    ·
      have G2 := (G.tw.sw.turn e2).sw.tw
      have G3 := (G.fl.tw.sw.turn e3).sw.tw.fl
      exact cutP23 h.pos G.total L (G.wide h L) H e2.dv (toLoss h G2) e3.dv (toLoss h G3)
  have banB : ∀ a b c d, Row n s m a b c d → Sort4 a b c d → ¬ (b+d>0 ∧ (b≥s ∨ c<0)) := by
    intro a b c d G L H
    rcases G.pair h.spl with ⟨e0,e1⟩|⟨e0,e2⟩|⟨e0,e3⟩|⟨e1,e2⟩|⟨e1,e3⟩|⟨e2,e3⟩
    ·
      have G0 := (G.turn e0)
      have G1 := (G.sw.turn e1).sw
      exact cutB01 h.pos G.total L (G.wide h L) H e0.dv (toNoHigh h banP G0) e1.dv (toNoHigh h banP G1)
    ·
      have G0 := (G.turn e0)
      have G2 := (G.tw.sw.turn e2).sw.tw
      exact cutB02 h.pos G.total L (G.wide h L) H e0.dv (toNoHigh h banP G0) e2.dv (toNoHigh h banP G2)
    ·
      have G0 := (G.turn e0)
      have G3 := (G.fl.tw.sw.turn e3).sw.tw.fl
      exact cutB03 h.pos G.total L (G.wide h L) H e0.dv (toNoHigh h banP G0) e3.dv (toNoHigh h banP G3)
    ·
      have G1 := (G.sw.turn e1).sw
      have G2 := (G.tw.sw.turn e2).sw.tw
      exact cutB12 h.pos G.total L (G.wide h L) H e1.dv (toNoHigh h banP G1) e2.dv (toNoHigh h banP G2)
    ·
      have G1 := (G.sw.turn e1).sw
      have G3 := (G.fl.tw.sw.turn e3).sw.tw.fl
      exact cutB13 h.pos G.total L (G.wide h L) H e1.dv (toNoHigh h banP G1) e3.dv (toNoHigh h banP G3)
    ·
      have G2 := (G.tw.sw.turn e2).sw.tw
      have G3 := (G.fl.tw.sw.turn e3).sw.tw.fl
      have V : legal s m (r s d a) ∨ legal s m (r s d b) ∨ legal s m (r s d c) := by
        have U := G3.pair h.spl
        unfold Pair at U
        tauto
      rcases V with e30|e31|e32
      · have G30 := (G3.turn e30)
        exact cutB2330 h.pos G.total L (G.wide h L) H e2.dv (toNoHigh h banP G2) e3.dv (toNoHigh h banP G3) e30.dv (toNoHigh h banP G30)
      · have G31 := (G3.sw.turn e31).sw
        exact cutB2331 h.pos G.total L (G.wide h L) H e2.dv (toNoHigh h banP G2) e3.dv (toNoHigh h banP G3) e31.dv (toNoHigh h banP G31)
      · have G32 := (G3.tw.sw.turn e32).sw.tw
        have V : legal s m (r s (r s d c) (r s d a)) ∨ legal s m (r s (r s d c) (r s d b)) ∨ legal s m (r s (r s d c) d) := by
          have U := G32.pair h.spl
          unfold Pair at U
          tauto
        rcases V with e320|e321|e323
        · have G320 := (G32.turn e320)
          exact cutB2332320 h.pos G.total L (G.wide h L) H e2.dv (toNoHigh h banP G2) e3.dv (toNoHigh h banP G3) e32.dv (toNoHigh h banP G32) e320.dv (toNoHigh h banP G320)
        · have G321 := (G32.sw.turn e321).sw
          exact cutB2332321 h.pos G.total L (G.wide h L) H e2.dv (toNoHigh h banP G2) e3.dv (toNoHigh h banP G3) e32.dv (toNoHigh h banP G32) e321.dv (toNoHigh h banP G321)
        · have G323 := (G32.fl.tw.sw.turn e323).sw.tw.fl
          exact cutB2332323 h.pos G.total L (G.wide h L) H e2.dv (toNoHigh h banP G2) e3.dv (toNoHigh h banP G3) e32.dv (toNoHigh h banP G32) e323.dv (toNoHigh h banP G323)
  have banI : ∀ a b c d, Row n s m a b c d → Sort4 a b c d → ¬ (b<0) := by
    intro a b c d G L H
    rcases G.pair h.spl with ⟨e0,e1⟩|⟨e0,e2⟩|⟨e0,e3⟩|⟨e1,e2⟩|⟨e1,e3⟩|⟨e2,e3⟩
    ·
      have G0 := (G.turn e0)
      have G1 := (G.sw.turn e1).sw
      exact cutI01 h.pos G.total L (G.wide h L) H e0.dv (toLow h banP banB G0) e1.dv (toLow h banP banB G1)
    ·
      have G0 := (G.turn e0)
      have G2 := (G.tw.sw.turn e2).sw.tw
      exact cutI02 h.pos G.total L (G.wide h L) H e0.dv (toLow h banP banB G0) e2.dv (toLow h banP banB G2)
    ·
      have G0 := (G.turn e0)
      have G3 := (G.fl.tw.sw.turn e3).sw.tw.fl
      exact cutI03 h.pos G.total L (G.wide h L) H e0.dv (toLow h banP banB G0) e3.dv (toLow h banP banB G3)
    ·
      have G1 := (G.sw.turn e1).sw
      have G2 := (G.tw.sw.turn e2).sw.tw
      exact cutI12 h.pos G.total L (G.wide h L) H e1.dv (toLow h banP banB G1) e2.dv (toLow h banP banB G2)
    ·
      have G1 := (G.sw.turn e1).sw
      have G3 := (G.fl.tw.sw.turn e3).sw.tw.fl
      exact cutI13 h.pos G.total L (G.wide h L) H e1.dv (toLow h banP banB G1) e3.dv (toLow h banP banB G3)
    ·
      have G2 := (G.tw.sw.turn e2).sw.tw
      have G3 := (G.fl.tw.sw.turn e3).sw.tw.fl
      exact cutI23 h.pos G.total L (G.wide h L) H e2.dv (toLow h banP banB G2) e3.dv (toLow h banP banB G3)
  obtain ⟨x,y,z,w,G,L⟩ := g.exists_sorted
  rcases G.classify h L with j|j|j
  · exact banI _ _ _ _ G L j
  · exact (not_lt.mpr j) (banP _ _ _ _ G L)
  · exact banB _ _ _ _ G L j
end SqRows

namespace SqRows
variable {n : ℕ} {s a b c d : ℤ}
def Axis (s a b c d : ℤ) : Prop :=
  (2*a>s ∧ 2*b>s ∧ c<0 ∧ d<0 ∧ a+c>0 ∧ a+d>0 ∧ b+c>0 ∧ b+d>0) ∨
  (2*a>s ∧ 2*c>s ∧ b<0 ∧ d<0 ∧ a+b>0 ∧ a+d>0 ∧ c+b>0 ∧ c+d>0) ∨
  (2*a>s ∧ 2*d>s ∧ b<0 ∧ c<0 ∧ a+b>0 ∧ a+c>0 ∧ d+b>0 ∧ d+c>0) ∨
  (2*b>s ∧ 2*c>s ∧ a<0 ∧ d<0 ∧ b+a>0 ∧ b+d>0 ∧ c+a>0 ∧ c+d>0) ∨
  (2*b>s ∧ 2*d>s ∧ a<0 ∧ c<0 ∧ b+a>0 ∧ b+c>0 ∧ d+a>0 ∧ d+c>0) ∨
  (2*c>s ∧ 2*d>s ∧ a<0 ∧ b<0 ∧ c+a>0 ∧ c+b>0 ∧ d+a>0 ∧ d+b>0)

structure Middle (n : ℕ) (s : ℤ) : Prop where
  sq : IsSquare s
  pos : 0 < s
  even : 2 ∣ s
  lo : s^2 ≤ n
  hi : (n:ℤ) < 7*s^2
  three : 3 ∣ 4*(n:ℤ)-s^2
  fail : ¬ Sol n

theorem Row.bounds (g : Row n s 1 a b c d) (h : Middle n s) (o : Sort4 a b c d) :
    s ≤ a+b ∧ c<s := by
  have t := g.total
  have N := g.norm
  have P := h.pos
  unfold Sort4 at o
  constructor
  · by_contra! e
    have key : s^2+(a+b-c-d)^2+(a-b+c-d)^2+(a-b-c+d)^2=4*(n:ℤ) := by
      rw [←N,←t];ring
    have X : (a+b-c-d)^2<s^2 := by
      nlinarith only [mul_pos (show 0 < s-(a+b-c-d) by omega) (show 0 < s+(a+b-c-d) by omega)]
    have Y : (a-b+c-d)^2<s^2 := by
      nlinarith only [mul_pos (show 0 < s-(a-b+c-d) by omega) (show 0 < s+(a-b+c-d) by omega)]
    have Z : (a-b-c+d)^2<s^2 := by
      nlinarith only [mul_pos (show 0 < s-(a-b-c+d) by omega) (show 0 < s+(a-b-c+d) by omega)]
    linarith [h.lo]
  · by_contra! e
    nlinarith [h.hi,show s≤a by omega,show s≤b by omega,show d≤-2*s by omega]

theorem Row.middleAxis (g : Row n s 1 a b c d) (h : Middle n s) :
    Axis s a b c d := by
  refine transfer (P := Axis s) ?_ ?_ ?_ ?_ g
  · intro a b c d H; unfold Axis at *; grind -ring (splits := 50)
  · intro a b c d H; unfold Axis at *; grind -ring (splits := 50)
  · intro a b c d H; unfold Axis at *; grind -ring (splits := 50)
  intro a b c d G L
  have aux (x y z w : ℤ) (r₀ : Row n s 1 x y z w) (o : Sort4 x y z w) :
      (y ≥ 0 → y+w>0) ∧ (y+w>0 → z<0) := by
    obtain ⟨t,u⟩ := r₀.bounds h o
    have T := r₀.total
    have P := h.pos
    obtain ⟨k,hk⟩ := h.sq
    have E : s=k^2 := by rw [hk,pow_two]
    unfold Sort4 at o
    constructor
    · intro j
      by_contra! l
      exact h.fail ⟨z,x,y,-w,k,by nlinarith [r₀.norm],by omega,by omega,by omega,
        by omega,by omega,by omega,by omega⟩
    · intro j
      by_contra! l
      exact h.fail ⟨y,x,z,-w,k,by nlinarith [r₀.norm],by omega,by omega,by omega,
        by omega,by omega,by omega,by omega⟩
  have X := aux _ _ _ _ G L
  have T := G.total
  obtain ⟨t,ht⟩ := h.even
  have E : Row n s 1 (t-d) (t-c) (t-b) (t-a) := by
    refine ⟨by omega,?_,one_dvd _,one_dvd _,one_dvd _,one_dvd _⟩
    nlinarith only [G.norm,congrArg (fun x => t*x) (show a+b+c+d=2*t by omega)]
  have Y := aux _ _ _ _ E (by unfold Sort4 at *;omega)
  have P := h.pos
  unfold Sort4 at L
  apply Or.inl
  omega

theorem middle_done (g : Row n s 1 a b c d) (h : Middle n s) : False := by
  have impossible (x y z w : ℤ) (R : Row n s 1 x y z w) (H : legal s 1 x) : False := by
    have A := R.middleAxis h
    have B := (R.turn H).middleAxis h
    have T := R.total
    have E := Int.mul_ediv_cancel' H.dv
    have P := h.pos
    unfold Axis at A B
    unfold r at B
    grind -ring (splits := 70)
  have X : ¬ 3 ∣ 4*a-s := fun e => impossible _ _ _ _ g (by simpa [legal] using e)
  have Y : ¬ 3 ∣ 4*b-s := fun e => impossible _ _ _ _ g.sw (by simpa [legal] using e)
  have Z : ¬ 3 ∣ 4*c-s := fun e => impossible _ _ _ _ g.tw.sw (by simpa [legal] using e)
  have W : ¬ 3 ∣ 4*d-s := fun e => impossible _ _ _ _ g.fl.tw.sw (by simpa [legal] using e)
  have Q := (sq3 _).resolve_left (fun u => X u.2)
  have U := (sq3 _).resolve_left (fun u => Y u.2)
  have V := (sq3 _).resolve_left (fun u => Z u.2)
  have F := (sq3 _).resolve_left (fun u => W u.2)
  have D : (4*a-s)^2+(4*b-s)^2+(4*c-s)^2+(4*d-s)^2=4*(4*(n:ℤ)-s^2) := by
    linear_combination 16*g.norm - 8*s*g.total
  have E := h.three
  omega
end SqRows

namespace SqRows

variable {n : ℕ} {s m : ℤ}

def Clear (D : ℤ) : Prop :=
  D%8=3 ∨ D%16=8 ∨ D%64=32 ∨ D%128=16 ∨ D%128=48 ∨ D%128=80

lemma Clear.exclude {D : ℤ} (g : Clear D) (a b : ℕ) :
    D ≠ (4:ℤ)^a * (8*b+7) := by
  intro e
  unfold Clear at g
  by_cases ha : a < 4
  · interval_cases a <;> norm_num at e <;> omega
  obtain ⟨j,rfl⟩ : ∃ j, a=4+j := ⟨a-4,by omega⟩
  rw [pow_add,mul_assoc] at e
  norm_num at e
  omega

theorem sqFour (x : ℤ) : (x^2%4=0 ∧ x%2=0) ∨ (x^2%4=1 ∧ x%2=1) := by
  rw [pow_two,Int.mul_emod]
  have h : x%4=0 ∨ x%4=1 ∨ x%4=2 ∨ x%4=3 := by omega
  rcases h with l|l|l|l <;> rw [l] <;> norm_num <;> omega

theorem sqEight (x : ℤ) (h : x%2=0) : (x^2-2*x)%8=0 := by
  have T : x%8=0 ∨ x%8=2 ∨ x%8=4 ∨ x%8=6 := by omega
  rw [pow_two,Int.sub_emod,Int.mul_emod,Int.mul_emod 2]
  rcases T with t|t|t|t <;> rw [t] <;> decide

theorem hadamard (par : s%2=1 ∨ n%2=0) (x y z : ℤ) (hx : m ∣ x) (hy : m ∣ y) (hz : m ∣ z)
    (h : s^2+x^2+y^2+z^2=4*n) :
    ∃ a b c d, Row n s m a b c d := by
  have X := sqFour x
  have Y := sqFour y
  have Z := sqFour z
  have S := sqFour s
  obtain ⟨t,ht,h₁,h₂,h₃,h₄,h₅⟩ : ∃ t : ℤ, m ∣ t ∧ 4 ∣ s+x+y+t ∧ 4 ∣ s+x-y-t ∧
      4 ∣ s-x+y-t ∧ 4 ∣ s-x-y+t ∧ t^2=z^2 := by
    by_cases E : 4 ∣ s+x+y+z
    · exact ⟨z,hz,E,by omega,by omega,by omega,rfl⟩
    have odd : s%2=1 := by
      by_contra Q
      have X₁ := sqEight x (by omega)
      have Y₁ := sqEight y (by omega)
      have Z₁ := sqEight z (by omega)
      have S₁ := sqEight s (by omega)
      omega
    exact ⟨-z,dvd_neg.mpr hz,by omega,by omega,by omega,by omega,neg_sq z⟩
  obtain ⟨a,ha⟩ := h₁
  obtain ⟨b,hb⟩ := h₂
  obtain ⟨c,hc⟩ := h₃
  obtain ⟨d,hd⟩ := h₄
  refine ⟨a,b,c,d,by omega,?_,?_,?_,?_,?_⟩
  · have e : (4*a)^2+(4*b)^2+(4*c)^2+(4*d)^2=4*(s^2+x^2+y^2+t^2) := by
      rw [←ha,←hb,←hc,←hd]; ring
    nlinarith only [e,h,h₅]
  · rw [show 4*a-s=x+y+t by omega]; exact dvd_add (dvd_add hx hy) ht
  · rw [show 4*b-s=x-y-t by omega]; exact dvd_sub (dvd_sub hx hy) ht
  · rw [show 4*c-s=y-x-t by omega]; exact dvd_sub (dvd_sub hy hx) ht
  · rw [show 4*d-s=t-x-y by omega]; exact dvd_sub (dvd_sub ht hx) hy

theorem obtainRow (par : s%2=1 ∨ n%2=0) (hm : m=1 ∨ m=3) (H : Clear (4*n-s^2))
    (u : ℤ) (hu : 0 ≤ u) (h : 4*n-s^2=m^2*u) : ∃ a b c d, Row n s m a b c d := by
  have hu' : (u.toNat:ℤ)=u := by omega
  obtain ⟨a,b,c,G⟩ := ThreeSquares.three_squares u.toNat (by
    rintro ⟨j,t,eq⟩
    have e : u=4^j*(8*(t:ℤ)+7) := by rw [←hu']; exact_mod_cast eq
    rcases hm with rfl|rfl
    · apply H.exclude j t
      rw [h,e];ring
    · apply H.exclude j (9*t+7)
      rw [h,e];push_cast;ring)
  have E : (a:ℤ)^2+(b:ℤ)^2+(c:ℤ)^2=u := by rw [←hu']; exact_mod_cast G
  apply hadamard par (m*a) (m*b) (m*c) (dvd_mul_right _ _) (dvd_mul_right _ _) (dvd_mul_right _ _)
  linear_combination -h + m^2*E

theorem solveLarge (k m : ℤ) (hp : 0 < k) (par : k%2=1 ∨ n%2=0) (hm : m=1 ∨ m=3)
    (hb : 3*k^4 ≤ n) (hc : Clear (4*n-k^4)) (he : ∃ t : ℤ, 4*n-k^4=m^2*(3*t+2)) :
    Sol n := by
  obtain ⟨t,ht⟩ := he
  have hs : k^4=(k^2)^2 := by ring
  rw [hs] at hc ht hb
  have U : 0 ≤ 3*t+2 := by
    rcases hm with rfl|rfl <;> nlinarith [sq_nonneg (k^2)]
  obtain ⟨a,b,c,d,G⟩ := obtainRow (by have := sqFour k; omega) hm hc (3*t+2) U ht
  by_contra bad
  exact large_done G ⟨⟨k,pow_two k⟩,by positivity,hb,⟨by omega,t,ht⟩,bad⟩

theorem solveMiddle (k : ℤ) (par : n%2=0) (hp : 0 < k) (he : 2 ∣ k)
    (hl : k^4 ≤ n) (hu : (n:ℤ) < 7*k^4) (hc : Clear (4*n-k^4))
    (h3 : 3 ∣ 4*(n:ℤ)-k^4) : Sol n := by
  have hs : k^4=(k^2)^2 := by ring
  rw [hs] at hc hl hu h3
  obtain ⟨a,b,c,d,G⟩ := obtainRow (n:=n) (m:=1) (Or.inr par) (Or.inl rfl) hc (4*n-(k^2)^2)
    (by nlinarith [sq_nonneg (k^2)]) (by ring)
  by_contra bad
  exact middle_done G ⟨⟨k,pow_two k⟩,by positivity,dvd_pow he (by decide),hl,hu,h3,bad⟩
end SqRows

namespace SqRows

lemma findGap (q r : ℕ) (hr : r=0 ∨ r=2) (hq : 16 ≤ q) :
    ∃ k : ℕ, 14 ≤ k ∧ k ≤ q ∧ q < k+8 ∧ k%4=r ∧ k%3≠0 := by
  have : q%12 < 12 := Nat.mod_lt _ (by decide)
  rcases hr with rfl|rfl
  · interval_cases h : q%12
    · exact ⟨q-4,by omega,by omega,by omega,by omega,by omega⟩
    · exact ⟨q-5,by omega,by omega,by omega,by omega,by omega⟩
    · exact ⟨q-6,by omega,by omega,by omega,by omega,by omega⟩
    · exact ⟨q-7,by omega,by omega,by omega,by omega,by omega⟩
    · exact ⟨q-0,by omega,by omega,by omega,by omega,by omega⟩
    · exact ⟨q-1,by omega,by omega,by omega,by omega,by omega⟩
    · exact ⟨q-2,by omega,by omega,by omega,by omega,by omega⟩
    · exact ⟨q-3,by omega,by omega,by omega,by omega,by omega⟩
    · exact ⟨q-0,by omega,by omega,by omega,by omega,by omega⟩
    · exact ⟨q-1,by omega,by omega,by omega,by omega,by omega⟩
    · exact ⟨q-2,by omega,by omega,by omega,by omega,by omega⟩
    · exact ⟨q-3,by omega,by omega,by omega,by omega,by omega⟩
  · interval_cases h : q%12
    · exact ⟨q-2,by omega,by omega,by omega,by omega,by omega⟩
    · exact ⟨q-3,by omega,by omega,by omega,by omega,by omega⟩
    · exact ⟨q-0,by omega,by omega,by omega,by omega,by omega⟩
    · exact ⟨q-1,by omega,by omega,by omega,by omega,by omega⟩
    · exact ⟨q-2,by omega,by omega,by omega,by omega,by omega⟩
    · exact ⟨q-3,by omega,by omega,by omega,by omega,by omega⟩
    · exact ⟨q-4,by omega,by omega,by omega,by omega,by omega⟩
    · exact ⟨q-5,by omega,by omega,by omega,by omega,by omega⟩
    · exact ⟨q-6,by omega,by omega,by omega,by omega,by omega⟩
    · exact ⟨q-7,by omega,by omega,by omega,by omega,by omega⟩
    · exact ⟨q-0,by omega,by omega,by omega,by omega,by omega⟩
    · exact ⟨q-1,by omega,by omega,by omega,by omega,by omega⟩

lemma chooseWindow (n r : ℕ) (h : 65536 ≤ n) (hr : r=0 ∨ r=2) :
    ∃ k : ℤ, 0 < k ∧ k%4=r ∧ k%3≠0 ∧ k^4 ≤ n ∧ (n:ℤ) < 7*k^4 := by
  let q := n.sqrt.sqrt
  have hq : 16 ≤ q := Nat.le_sqrt.mpr (Nat.le_sqrt.mpr h)
  obtain ⟨k,hk,le,gap,rem,p⟩ := findGap q r hr hq
  have low : k^4 ≤ n := by
    rw [show k^4=k*k*(k*k) by ring]
    exact Nat.le_sqrt.mp (Nat.le_sqrt.mp le)
  have high : n < (k+8)^4 := by
    rw [show (k+8)^4=(k+8)*(k+8)*((k+8)*(k+8)) by ring]
    exact Nat.sqrt_lt.mp (Nat.sqrt_lt.mp gap)
  have cmp : (k+8)^4 ≤ 7*k^4 := by
    obtain ⟨t,e⟩ := Nat.exists_eq_add_of_le hk
    rw [e]
    have E : 7*(14+t)^4=(14+t+8)^4+(6*t^4+304*t^3+5328*t^2+34240*t+34656) := by ring
    omega
  exact ⟨k,by omega,by omega,by omega,by exact_mod_cast low,by exact_mod_cast high.trans_le cmp⟩

lemma fourth128 (k : ℤ) (h : k%4=0 ∨ k%4=2) :
    k^4%128=if k%4=0 then 0 else 16 := by
  by_cases H : k%4=0
  · obtain ⟨j,e⟩ : ∃ j, k=4*j := ⟨k/4,by omega⟩
    rw [if_pos H,show k^4=128*(2*j^4) by rw [e];ring]
    omega
  obtain ⟨j,e⟩ : ∃ j, k=4*j+2 := ⟨k/4,by omega⟩
  rw [if_neg H,show k^4=128*(2*j^4+4*j^3+3*j^2+j)+16 by rw [e];ring]
  omega

theorem evenWindow (n : ℕ) (hn : n%2=0) (h16 : ¬16∣n) (h3 : n%3=1) (k : ℤ)
    (hk : 0<k) (hr : k%4=0 ∨ k%4=2) (hp : k%3≠0)
    (ha : n%8=4 → (k%4=2 ↔ n%32=28)) (hl : k^4≤n) (hu : (n:ℤ)<7*k^4) : Sol n := by
  apply solveMiddle k hn hk (by omega) hl hu
  · have hk4 := fourth128 k hr
    unfold Clear
    clear hp h3 hl hu hk
    have : n%32=2 ∨ n%32=4 ∨ n%32=6 ∨ n%32=8 ∨ n%32=10 ∨ n%32=12 ∨ n%32=14 ∨
        n%32=18 ∨ n%32=20 ∨ n%32=22 ∨ n%32=24 ∨ n%32=26 ∨ n%32=28 ∨ n%32=30 := by omega
    rcases this with h|h|h|h|h|h|h|h|h|h|h|h|h|h <;> split_ifs at * <;> omega
  · have x := sq3 k
    have y := sq3 (k^2)
    rw [show k^4=(k^2)^2 by ring]
    omega
end SqRows

namespace SqRows

def verifyRow (n x y z k : ℕ) : Bool :=
  let w : ℤ := (k:ℤ)*k-x-y+z
  decide (w*w+(x:ℤ)*x+(y:ℤ)*y+(z:ℤ)*z=n ∧ -(x:ℤ) ≤ w ∧ w ≤ x ∧
    (y:ℤ) ≤ x ∧ (y:ℤ) ≤ z ∧ w<(k:ℤ)*k)

theorem verifyRow_ok (n x y z k : ℕ) (h : verifyRow n x y z k) : Sol n := by
  unfold verifyRow at h
  dsimp only at h
  obtain ⟨a,b,c,d,e,f⟩ := of_decide_eq_true h
  exact ⟨_,_,_,_,k,by simpa only [pow_two] using a,b,c,by positivity,d,e,by ring,by simpa only [pow_two] using f⟩

def codeOdd (n X U p : ℕ) : Bool :=
  let x := p%X
  let y := p/X/U/3
  let k := 1+2*(p/X/U%3)
  verifyRow n x y (x+y+15-p/X%U-k*k) k

def codeEven (n p : ℕ) : Bool :=
  verifyRow n (p%256) (p/256%256) (p/65536%256) (p/16777216)

def chunks (f : ℕ → ℕ → Bool) (r step n : ℕ) : ℕ → ℕ → Bool
  | 0, _ => true
  | k+1, p => f n (p%r) && chunks f r step (n+step) k (p/r)

theorem chunks_ok {f : ℕ → ℕ → Bool} (H : ∀ n p, f n p → Sol n) (r step a k p : ℕ)
    (h : chunks f r step a k p) :
    ∀ n, a ≤ n → n < a+step*k → step ∣ n-a → Sol n := by
  induction k generalizing a p with
  | zero => simp; intros; omega
  | succ k ih =>
    rw [chunks,Bool.and_eq_true] at h
    intro n hl hu hd
    rw [Nat.mul_succ] at hu
    by_cases hn : n=a
    · subst n; exact H _ _ h.1
    have := Nat.le_of_dvd (show 0<n-a by omega) hd
    exact ih (a+step) _ h.2 n (by omega) (by omega) (by
      rw [show n-(a+step)=n-a-step by omega]; exact Nat.dvd_sub hd (dvd_refl _))

theorem odds (X U a k p : ℕ) (h : chunks (fun n => codeOdd n X U) (46*X*U) 54 a k p) :
    ∀ n, a ≤ n → n < a+54*k → 54 ∣ n-a → Sol n :=
  chunks_ok (fun _ _ => verifyRow_ok _ _ _ _ _) (46*X*U) 54 a k p h

theorem evens (step a k p : ℕ) (h : chunks codeEven 268435456 step a k p) :
    ∀ n, a ≤ n → n < a+step*k → step ∣ n-a → Sol n :=
  chunks_ok (fun _ _ => verifyRow_ok _ _ _ _ _) 268435456 step a k p h

end SqRows

namespace SqRows
private theorem shiftDvd {step n a : ℕ} (h : step ∣ n-a) (b : ℕ) (hab : a ≤ b)
    (hbn : b ≤ n) (hv : step ∣ b-a) : step ∣ n-b := by
  rw [show n-b=n-a-(b-a) by omega]
  exact Nat.dvd_sub h hv
set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
theorem odd5 (n : ℕ) (hl : 5 ≤ n) (hu : n < 243) (hd : 6 ∣ n-5) : Sol n := by
  exact evens 6 5 40 0x309010b308000c307000d10a000b303010e107000c109000b106020b303020d307000a107000b106000b3070109306000a305000b3060008306010930601081070009305000830502091070008304010910600083030109104000830300073020008303010630200063010007104000630101061040005103000510402031030203103020210100031010002 (by decide +kernel) n (by omega) (by omega) (by omega)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
theorem odd19 (n : ℕ) (hl : 19 ≤ n) (hu : n < 1875) (hd : 54 ∣ n-19) : Sol n := by
  exact odds 40 32 19 35 0x7b8ffad7e15e9f61bb952f8154d60c04b7297bfcebdc0c7ee8c6dacdcc5d94b4b31a6c5820f147ea27eda87c6b4d0fce92901bd22998db74db7f8e5f858f1688e7cc9e855b (by decide +kernel) n (by omega) (by omega) (by omega)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
theorem odd31 (n : ℕ) (hl : 31 ≤ n) (hu : n < 7203) (hd : 54 ∣ n-31) : Sol n := by
  exact odds 75 47 31 133 0x69d78e5df83712d9b6a06d568d315524f1c1b40000e5c765b16850330e3f162993934589385599f87197cbcab8b8b86ba709fcfb28d863562110e37851e65312c10a42884edba3b72810de2f507f5cc42926c3b07fbf4617870ae1ec33421a65702446a75c648027ef2dfda2523b964027c50351ea7dd70e3aa56cd1dd7c6aef33abed1944c34197c5f60aee8024d87e62d3c7e99282a822dc024ee9087ffd21c80df0262aba8e354ab0b616f42877e59944e9efd6e4206db412a4bb5c4020ecfd00af1d4920857c24503d43701fddb01788b3272bab8b75fa90eecc0e4fb95ba9dd6e68db8eca4225f9a550d6da47329e448871ae174faef6081b2c153bff67e8935243ab1de91c478d5e63d7186218d1ae4708629f45e19fed9bb6f18700f (by decide +kernel) n (by omega) (by omega) (by omega)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
theorem odd13 (n : ℕ) (hl : 13 ≤ n) (hu : n < 43923) (hd : 54 ∣ n-13) : Sol n := by
  by_cases h407 : n < 21991
  ·
    exact odds 128 72 13 407 0x88834b7a9320dfc1ab1b7a352b07be151dd838ad701adf93d7d83ea2328c3039770508878701014530a1818dec6b52d5aabd059c9c20b282925f81c7158ee4e70eadd640623a95882517fca034f8e8accd30e94a40814e85e4a3ab31e0df276d54318ada4832196a27246ae2d524c7a2e11e0fd48bad39dd2df385449bcf7a9a44dcd66b11132636b46e6cd1aabeec034915272bee4d6a867f2834a42c6946a8b56c2943aedf63a5b396695ebc934683e3351b59ecdd4332ee0bd8bf3395e2e2a5fea470478572357d0d9f65f3772a9cc5462ce8a9178da866586aff630dd68f713d9e46beab8687785bb0a8504eb17001483f70b75d46303b9f49fcf4a3c64c9c2e266e091bc16c11cf30383eb743e4e82bc558b4297f8bd9cf596376c8f7d23997dfb4e1cf008a52e38c74c4ffca6f74622bee011e96893d3fd7ce86612b780c929284e37fbe53ec62108c3166bbea6321c207e0656765944032d2af871ade7e0b0480be70958d03486a43c890626622960f42b6461dc40c1e00c5c7b2c81c7f6a39e1a79fb08505cb60b32fef6646ff489af0159ae0e08502a2409ba243e69fb83f97dba26efd9ad22fa55d002175f66ae82093a6d3d70a1e6cbec687a6181c49c591dbf5b5cac22bd99d448eaa48f0f6abc26b818c1cf8fc2453f1b68329ff7ff46a3da532bcf14ee1fd6d1d7635479ae6d60e9883a19bd5b93562c403d02de1572afbbfb1ae03d300102af9f2bfe22b91871e4a96a6623cbbc88c01351ade77fa61ff0f26eb03471ee35bdaf94ac273faafbe023a1c8937480d36701e70cb88453ed0b59d0667f4247dadd3c719d56bf923147eb1dd374c968b11f7007b44f1f44af32d3f86a204808d06375f24cbf28b8500ce9e3a27dc3d079be181e7e81bc793411a860fd9e258a098ddc6453b255341a50ff4ecfafbf2ff772937c797def0e3925e9229db57c951745bf05b64dfebfd3246b69dd57cf2612fec83d861e838cc05f2e145a0774390c05588505fb159e474ac0bc05a4baaa510472eb36f60cb94f62c5020965285dcbb0ab2cd468f00953c5671562fcdd99858c0bb05b656c0907b529a32d3f48b63867fd791b145680486acbadca967f284d1db6ae53f07dbf72303e1ada05c61a19717e2ac78def16914d1cb8eea545cdf8c14214763445b6cbc3ff1332f634b3cf2070a5213fb63d77d20295c83323a5e7eaef485e939fccd4442f307a4b85cf208d0fb173b4f564303e3904c676d3c683ed6834904fe858c5590f12bf592ada9520bcb878bce4ec995fd3c197d648e3cd204ab0a1e739c1bb5148761cb1a78c1edbe462cf42fd2f4a54f83 (by decide +kernel) n (by omega) (by omega) (by omega)
  exact odds 177 100 21991 407 0x12305db0d6cf7d9179f8d63247bb504992f65bcf454e09360b0803a8f8182812fde0b85b272109ee46f07692c5eabaa351db621314ef3b30f9380942acc15d6e9492d61fb93e47bace053aab11fb377d9d7c4c38261a9905b2686659efb4c660ba6c3dc18dc5728da4a0cc63896b1a1fa152061d0becf205b019cfc062171d2d8bedbbb51643ac7792947bee6e5471d18262886eee96db89568eb25388b5cc1918db3a19e35d701e96e38177180e0c02e82f2f0d21a0ee77148f40c79e363254316a201b54e98296c81f4118a6345525f6abf7a7e3a2e01790ec54531949114b1b82695d25affb36ebd7e7eaef7f101eeccb2cee2ecf3b8e2967547fa0b159630182375bf9ca0ba1f76883d0ecc7a09febe42bebaf585b1251c4b36d81b4040b3511329fa28dfd24069899253f203daee7c309affdd124ca449b8075034394d0a3cdc01967b35bccfc8cf8bbd260d1aed88c4551104973b59eb0d60f7e594fe03474aa1e88d1e436df9d063602e3ce337360552ab540faf7f1da2fe4d0e79dd170e7cfba0e950ff897fa596095d107237d20dc836a58d5aa63d94ba204ab1b1f4f0e1a206ad16d8c4e0b8b613f3886b389e9a15384ebe9e350d205c517951b96f455f92ff61eb9f2110ee86547de2de67b9d1f5b2eb579dcb20cc9005e8a101e57f6771c87aa1e5450020f7114cf6151d8a4039121d2dfc0cac1c939211bad4d8d571c0c2be39bcb32eb5044b5820914fa134144fd6cacbd774fc995e117ffcb9c0fb23f5b73d794a56d1a8b456bf7b5517b0592310c7a3e17066bc4323f2a4eff7e033c264f7b32c7115579b30554abc2cd5ac84d5be2fa38cd97e0328a487754bdbb5e6d292963e927692ce9f3a44bd987534208c8cca362144f8d3c63d9cb3d9447e4a493353a1827688293bd4fc384a4481b44046322288471f6460bb1250f22fbe6771276f9912e01b4b475cacd018d63dd3c72b3734cfa67b45a96e314c86e2f71a1c4c18d25dbec82acb786fcdf5bf61ca4705cb4f2520c5ba8a45b445b0cb87235512a4390a7bc3e5e116f201f0f7493dbc220dbf7f2972a96f9b21706366b84a245af80eea7c8c4cdd1906107e60022fd2bda086f5b8701d8ac0bccc13236f4ec619fbbc5b76ef39997a317516de117e7a28b5f44a565a337ede5393283173e3b99cfd0b9c71997dcb6a914704124625320856e1e7b375e1456a0c6f7f7d4833f77b69bd10e098d543576329b0671629fca1cc3299bb15d3b83ef2de5e9f4e8fc051daab6d938fba915ee5e9b169acd888ca6f3b0620d61f30ae1399730cd141ddbe1b84b32885a29e33f1e187edef035dd1cc8d1724c92e1897c4bde14e733993056c30a70c112bc45cd161ca107a00e6e568ac9b935148926d55a2be45fbbbbaf2b (by decide +kernel) n (by omega) (by omega) (by omega)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
theorem odd37 (n : ℕ) (hl : 37 ≤ n) (hu : n < 85683) (hd : 54 ∣ n-37) : Sol n := by
  by_cases h793 : n < 42859
  ·
    by_cases h396 : n < 21421
    ·
      exact odds 127 73 37 396 0x81e11d506ba7527be58e2212dd76851e61e5738741bda791f8b1b7b7bb05eb652edd2596847bb8a837d6e4878bf6abb273147b1b4aaae89e5b6a9ceb6f1d610695c333e2f2f01ad83b16682c2ae2a97f4e00e8146d74f39bae9eaba9329317e24a5494ee9709eb6874a7c04a6dcc5c20c9dd087e5a911a98714f961377f97530b473e4863f39049909c68775df1f5381a4c5283bc92da52c30f5fc46239b165c2064663f6c6215bb488a65460bec9d20c7b57c85337685087e9c691b75a3cf724b889f9da276e3a40e0c0bb8b4c138660efa97d2e9b042abd711d6ad3a598b4ddd57443b9f96e2aa84f7c557f8ea06ee0e64ef8d614b45aef70f964c78485278d3eb008a91a432dc673033cab1ffc0197e6d6f4982cd30692386b472845dedf1268f1ceea453d24802dbf2969b10ac08282e33bb61ba1e48177edf91011dea1520fab005219e146a7226e2fc1b89273c7a6937a18273a983af3d6d9199177d2db1a860ec07ed77cb34398a8daa8f6e521d022c507dac88c63285618ef82df06584ca6f2bd1822b0e76f47341f544af6955108a6909f53652b7ac7e35cdba95328ef5d2d9b8a7c373783f015c2fef2e076ac6cb8e308f41c6f494bc4f60d6af3376f4abc3b34807420da6006c20661c30e8519a259eafe8da002c606e07fedfcf9b352f5a5fb02d12ab58ff82bb8e8a9eddcc800acf3444508075d0cd2d0082df67617df79e035f1a187e92d1aeadb2f28afb0a88fed8a5d0aa46b88c6b898531d87a3b6f39a32b22da5f41fa9c42d553c715b1616f29f02b62aa27dca69bdda503d2b7b0661a78fd511fec19ca15b11176c9e77c81482e85da18b01113fd488257995d5f8a99aed28976470c1089354a1fafd3d72558b3a4fb51482123fe3834617c19300ade75b552d19c570e034225919446bf696a57e663ee549d569fb68341744b58c89afb646e341b9376430907959f03c8349203b9e6f53b171b8e4ff582bffb842e8fa38beb533de4c74eacca0c04fd861ea2da159bf4f3898b827c28048ff8a54619eefd07b3524ae0c60dd231d802cc758d8dfd3b0da22a1f632aada8b38d19879f84aff5ef66cf7b89de6be28f9211030a5c7b7764b11fadcb5c771cade72fbc50a2bdf84ac7134a50fde379963b8fac2eac047e06d815948055d69cbc0421cef6d3ad46316498e88d605f2585a822cdd529947a40a629ab71997803d70c1af4de56f4d16c4d3c8d048da3bea0a7a3e336a2e304556a4bbaa2cd623b79d535660db23d6fd0ad1d8659fc53047bf8cfa7614fb94dd74a17f30 (by decide +kernel) n (by omega) (by omega) (by omega)
    exact odds 173 95 21421 397 0x3a8cbac8992e88142ef376cd71b9d69bc172cca1a27116fc5557c31b5fd026355ac26c8218b563115c55a85bbd3bccac064d063324e376bebcd9706278f76996d120ab04d09acdb387ad0dbfdb0b06d3dad2a17f68403fa8ca147404fc455f00f0aa4cfca00c0def86d747d5644821300661141f5f00a7d975439b615d9d98da2aa3235de5878d67faa14bcfd3944796dd31eb8f41a87820ebda0f0d803f944ba7e6ed92b10426d5e9433928f163d12f9f1a8cbd6aaa91ac95bd6642cd36bf08705a32fe271921a0269d53694de5497b528acbcb1a2d729e500cd07cc337fb0b834ca8a67340de1bf5e8129b5db5f86ecf0b40acf0b429ff5e57bcc77403446f0ee3fd573275be4a79e71a0b9fcf5ff7096c52982862b35d72ba3de1811a9ed9d2cd18d375536cd02831a34184d6304b5dd6f365de807c2654e015d10b5af4057693961a8287171b596adefdcb7e8ddbaecdd8ec019da223a2ef7cc7eddc1ce0fdf2d6ff9221097e2ea1d096780f5d87d2e756491a2c5ac1ad0d955f5683769300ab6fb3ce398a0594972fd1ec79654c2de500bf135cb4327d3b8ae87f759c02f0f4c9b53a888570e5bf67b7a4c68e134a35336c1b1203fcd9ca3c833120e1410c73f9d69e601c5fc891beb3092462e7f1a7aab25768390e91af76f0032613dfa97e85a208176e1a2d125ffdb7800d83b80efbffc7fb88e0160eef802e945eaa1a3086c418cd3114af3b8034fcd68ca1e688012ac69be8fa02da0592d3ea4c8f81a5b2d031e62f797b10373d053ae97998d7d5c1d3956bcf3385990e16335f245e584d1ea08f4303922ed8e8b8c6ccdc3dba53c457f82b5d808df6850c296803b67f13f0f95d75b0015303da2a65f77a78b617491be00ad1d55956f04b72e1f7b49e772fd253c7434d4a38d6440467430b267437b31c48a1739769dfa6afd53a9bd7680a2373ad51098115b53af368b850b38ce4fe87afb1ef68dae475511d217a99492d5317890681e0552cbf3343fd81431243a8cb5a126e2e07d9d5980d904ceeeb89f67113a49889eaada5315af912d8fee4419995a2bab6cf40888ab953c544f8685011058636dab91fc02188b91d523644d1cc1603b0a1e7c758681b67026fa324a19c4b281bf9016dcded50abd56598e5bebdd2addd6ec6f9e0f13c951e2117861e3a912bbe057d21e1fb2eb41b565215ba9853510c1f1ba40ea89bfcbd7a8778e2a893f5f1148e2de4411351cd694f590f10b4db85c779f7cae62b5ad174a85ad9e79d433be88f8729a35b81720fba9196f2c88409a93426d06d393319bf0142d7a064cb8314cbf6b02c065a42e800b30052aa220a4d46dda125dd64c93b34b643c41c69a8 (by decide +kernel) n (by omega) (by omega) (by omega)
  by_cases h397 : n < 64297
  ·
    exact odds 215 116 42859 397 0x126aa4b30040683192f7dda6bf4d36da60fb1c2fef01f2eaa7aa30873f7fb715924b48d0d433e86a21db4c31891dfb7ca12945120c334e4b200c640f6ea52ebcd5cb399d876d06543c88f858d9afcd504f1fb29cd0f5d022f3ecab59626b8ea6a2b74d99dd4bb22784f3ca6da98da45da5824d6deecd04501a962101474c90d0218a551d053a0630b347356d09dd00c3e87b8cc1826e78c1ba0fcb94ab4a9fe61ea909a882ee3b53dc40f389cbecb6b866089bd732935bdde25d76813d00c40a642934fb6139e91c1a5ccfc64c8f1acef29b59b76e6eca458818e596ece7c681b39b7e85e66e8f50b6154a8429e2a8db1b017681f5b4159e91ae5483e9b251c7ed7328a4b41ae8c6018c5d1f989e6b453ad6000b41b7e06d710bbabe4bcbbbb0a65f68eaa16a982536e745ada7266c9b2201acce062b124510dfafad2533f06fdc9980eb1e38b716fb640a5b2d863b36f0dededf8cb9e41e80213a1f6d860cc7e836a2dd26b5505ec368198c65c600cc54b78f4f741fc239e1825852a0a2d50ca4d263e9bd0c414e3a7a7a0b12720ba52fe4690557be828128e25162bacd3c7c02bdce0a12cbb8306f9ce2296128f80ff84ccd67dac42a7bf56230680a7f1ab929442cd9a6348891dfebdb83a272d3ca3160607f42b50bcc5cec9d939aeb921b22fc80e87014350bb0f986063aac8ddd20a130e03d349a32b45c8d589f74ad125bc67d82c9ae89f1d7cc97d066efc637f43274e90caeaca4a1e4a69d7d1288ec83b71e73b2419ec0fed664df665444db37e7050509cff256edb03c0393da6e2306f1cffc041364a877da1f9fb9267a20e1b1492455723be5a5336bcedfce35c3ff92ee1e96445106aea3caff654cf2340bd12dca7bb77a52441b8638c54c170455db554b380caddb31c793f45f6b4987c9999a04d19086fb3ff362a05671d16bcd9c881b0ba902c361cf399a4d75833f8a304c040eda539d5122d58c94ad54310dad15260daa6f8a3aeb8296804ed88a478dde2219a8b643b7220f83d59688f71100ab03d93ce21a03f3451ae0311893f0c3451e69e4cc76ff6e7ec092473144897c6cbda6e49a27b4827881935e4ec9083f06765b5d030a4536fe824db5220e01af4b63f3e48400713448d9735be544ca95c3a50715bc69de16a2b2ff1efdc6bec2d2072a2c456102cca2a7d3739a21c848a9ed9dde102203bee2e57fb308db0f5f07d7e4913344bb7ad9745cd345d77942dbe31677a8304c6c6f6a61519b1c97c489650be8928473ee8a63f2cb69cd88a7850d96e6cf157b7a9d3825532547fa88d626a94b6db99d5c3983b21952c8aa2f424b0b4e8b415be200984b0e1b0211648993ec3e4f137864c7fe2752df8441980897d63f6f005a54e14786b5498b545e4335516b09 (by decide +kernel) n (by omega) (by omega) (by omega)
  exact odds 247 133 64297 397 0xae46688663705bd7f4429d27e8f86caa220162cd1df0204078b1dc4dad266c2ab358f4b78998da847c05cbe31016f0624b99a9804ba33e0b1ba540e3414fcf3eb14a263af29262dcdf66fe58a5be8f9bb73dc84408e3bb29ebffdafca8d61e7c74b4e95850a67131adb339b99b94cf0746782f65355944217d73e0421ef82ebc7aa14ba8da6f5a9328df8abce423f0f1c28ec6df2cfa5bbd5e8f7faf7ad903396c171f50a3177dfd78c3661c323667199bff4e76404c292cd62e03d0e8a47b1a47499412f5012155f63b10cb17a5e3c8ce2534d42243813e1cae28548a879b793251f89f0004bd8f8993c9a0ecf1ba527d5843ff923c01e5db7111418c87882ba93b4e8849638ae6c940150de8a2ce5e07de8cfa5bafe72b58fff589f98b87d46ad81fa55f93272093c7e9681360c5bded77303174da98d669062e5b36030e33a1c6135f4898e35982fffcc0600152c8a4309c143b4b8e406afd0b3139e3eda296bcd9e8ebea40e4776a50481785fb55f2240c2f7931112209f9c36c46fd5b14bb0b43d74539350051e8ebb1bb395f12304fca820c9893aa8bc8ec2ff2ac225a5c4509820ffce4707b8e018baa82cf7a72661dad4b626e3eb0933e03924c1f67ebec74f238c44c0e600bdbf63e8a251a08dd85849bf1a840df084d7647ef8d0376314fd802e347e24478dc2cea05105731e870fb84d3bf8a3b37df93e340e4266adec99f0e59929d0b33fa27db849f543026347867d7d03b77886932b68b194d3f2d8e5e6bf2380894541107582bb19776208e74b0beed86df8abd3b74aeced7f5e46b321fff2b030b73e8aba45bd774a7fc86b5ba4dd1a58b6c8acbf0ad9f556324788959a67a69afff9f86024f55ab80ab89cf654549535be5e570c67389768db2e6fc19449f432e7fe9f14baedaab7a60cfd61e590e1ca99f4735298d2c71e4726b5eab90d0c70986aec17af7adbcf16dea11cc55e2e419b847c8fe8b173dacbc34fcff357a3d0c4910c13a0c963241f3fd5f00e2bdb9abd0bf1de54a522d12c1d786e1123287ece0f54daa0ef3546aaba578284d3be6e1aa344eee7a30c384a5b5dfb0e70816ed12aa575ca81793723b29dc60ebb639cc70890c246bea09b0379ff1fb5918db2d13074e0ec2f0a0f57ff0513b238dd37c12f63545acdecc26975444a353ff65f4c3eb10c852f075ea7bf59353e3e6e859749811f8aeb20106b8751eb6cb6467fc9dbfbb315c9d8b35ca786f3e9b6b1a7552933f26c65098b0160ba2f1cf03ac17a6d82616d249415c6d100e65ca0b7a6c12be68ac0b75f8b4e0d109b1ed4ca4d7e5e9cabf87cc2c9ff1128f18e5d95c0bdda2e9c93df4435d2f5403e956969377c8149d03c970694b253d7c065a3f35610f2edaf1a5b575f9301bb31007e74f2e94c76869d08eb6e8e6a0a0c7437fe7b0b4a (by decide +kernel) n (by omega) (by omega) (by omega)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
theorem odd7 (n : ℕ) (hl : 7 ≤ n) (hu : n < 250563) (hd : 54 ∣ n-7) : Sol n := by
  by_cases h2320 : n < 125287
  ·
    by_cases h1160 : n < 62647
    ·
      by_cases h580 : n < 31327
      ·
        by_cases h290 : n < 15667
        ·
          exact odds 109 63 7 290 0x348e8ca706476fd3b9b66a6523032e72a9bbb04f61b3e3abb5c8681fc1ecc72b54183aa28571f91f29f9b76f1da821ef29168ed9f2a77757550b27142e930f11b013c480b1be3b5e7d809f2eab5bd8d57c6dbc71653c87d272edb6ef289ad98c959be1034c70a5b19c2908224cd6762d649b7b6c038d0aba31438ca36710a61c5f2408e553717b083b8b896cfa9aeb6ce7b5f3cef5703c8fd2198bae9b84d41468985640dae21ee745e81406f9f0fa8ccef182982000f5b863ec02577f433b89f2a027d657db9c773b523d7bd62da323db4fb7dbea514a4d208d46f77f8768a470e7930ac052d8e34b66378e812ab8d1eb782618ba781e2a0e97724ea39bcb328db3888cb0444da91aa91d178cf887df881589147226fb3fb042d5d87064ac80bf6964ebccb371070b095add62d7b62333df4c0cb2065b8c48370ade9327d326cbbc6116e3780590dc838465606c15cc8d08200b9ee9742313ee8f2015590292e16d1c480d50aff8e0ba20477ce6e61b268edc9fe8f4d7a9a8e541ef33f95da60c5d75766d6772fc9b9a70609548c7f1d59af6c6a235728b3c14d1a9902b40dd5686f6ff56b631735192961dc3b66ec7d937bf8b2f28e9773281240330482f63a146dedcc764a823e994e49a0cc02910f597f44ce75587c2130feb44d67221d946d15ddbdfc831707b929657093c03629d892205d40041a13d465fa53532968bf44f36878c4769f1b37d04657207926c986360bac979487a6b95f3a15f89816ff36e596286351561fed3f320d6562ad45cc8755bf288c2845c35ff4b8b9ae679c1d18ebfd5cafb5d867e64b261ccb6a61b50a44d2b558d988423f702c40497e6bb1391ad268a310fddae2db9b019ad89a158bf6db48f4bfb720928633e2ddf6a0ba1c5950c44693233afb5943d55328ed3d246ccdf51 (by decide +kernel) n (by omega) (by omega) (by omega)
        exact odds 151 87 15667 290 0xcdd752523a2a558580cb3dd8f031ac485c815e4f802d75661eca46c487f3906110cd27b9b117e5c456d41ce5a4dcd21e564b2ee254ae03843049a8079cb8a888d10cbe8c59de8958b18b7718a570e71c0101cd23043cd4bf35d08af245edfb9dc5992a23962afc83c0e796b18ecf75fcffbaa2d8f58e7f93eb8aa38c9643bcb7627d200b409eb068f9b51e1a8f78c54b9a986e381a015d0df8b83cc7a6b66ecc33811419773fd5e721c087816e04264f548d977851a64e845e5e9e95bb9cf641caaf91e19bec56c396393c65aec99d39e9bf911aba269c8b23304e2fe7c9789759a3242aa10563bcb358d74a37b32eea21a7f083689ebe281baca5d451fcf58fdda5fc16dc0d6b09e5b06bf9127e90f108371498e66b0385e7e441803fdb184490a3416b7842f28b3acd89ca297f3c412ffcda8cccb663fbd0448fa39f56f9f387b1f7f35a17b3a88922dece2fd913363bbf0bf3d79684d10d89d36faf2ccd2e6648c8cd0f30072caebaccb5fc97c145e9fa97afedc65acfd9a0a4d46f52ecddf76044ae3df0fd97ee14f83ac8fbcdde6cc2990b98ae3d784090a29228d051aeae5c11b6b8b349aa2d318721905ce51777f9825f8892b7377e0ed2a8138a2ab45dc9f25a91e0beb6d3f422cfb40069cf39462759015af1a81cdb8777bd65186056ceb070e862f44898d20d9feaf5b0d7cab8e1ffca3be4c6fe7db2c66e332945d936439ad71d0dc1bcbebb214d48004031887be61623c3032e661cdb6b410af5a4e682e8298cc1ecf740d3859da698a38e6092c3c3f36d249d57c18037c8d7d578ae9ea542c836838a9df01fbf569b1d432241d8038285e27ebbb4e11ce4a7c7f2e535e40574ebc12a36b50f20949b090ff31debf3e94dab2e42c9502a11820b5197e34bc53c9df0019f7cf372897e05b50d2d81a07dec5c4c3282fa50ceed42295adabcd03e2a30b809297ec49dde59764f4f9c64169da (by decide +kernel) n (by omega) (by omega) (by omega)
      by_cases h290 : n < 46987
      ·
        exact odds 185 102 31327 290 0x1b5d4a5ef2267c9059e9cc5db1234e1536b89299d2491c0320d599cfb5482107f6001b3987fb17863184f5b83735a8cd506bb3ec10a67c74e7846c525cb586c90dfd5b5ac55c6c06a4edda4937ab8313559fcfc8d8dc8cb15682767356bce9cdb1d79f04f63b50692bce6f7ca683eeae2caf558b84db547edf11ade540a0c8d5ef92e7f0c95ff282e7eb1735fa053ae5e1e8d83ca864d65f92f728b7104001db8847f7d1f2099a6137d2e26978e2b50a190a9ea6c4e1a27c0973cd643419032fb4ef974c5b806f86ea58fbeccc3791a56b908ec16bb4ab835eafb7a1b3ef13f0db4aae3d102fbb91d89a41fd8fa7437d6a2b1be3852d18960c93616c2d9f8718cfa26b3889dc75d983caa156cfd95375a67aa7aeec91595a0ca41e17fa89ace4576f8255696e02f809b481723d1265227ef42df7082ae8ed59e0646370468a0bf5edd360f47186e5ace1d106c18d524bee602f8f797c2fe6b84dd02605aad76c42ee81fbff20772b30e27679fb0fe9197e5e784528c179e5fdd4ae62eea65402c6342832d3c3b0d64b27309f02dcfd75e33a0fb2faa1bda62ec8ec00689ee91446a3265b895eddc00234c3179e17bcd6e0c68a83cf913ddea33bdbb3a6563b96b3b1f099b771b2fb2d4aa73186e6de36ce0d5e0b541abc0cd72bd4a3de7457712b32818c24ff3dba792fbacdae4a51c8162f0a385446036cfe12393c8826061ea27230f190ccf0eae3a2986b222b374d66344e7b5aa571442f30ff62b5d0759b0f697d3e7c52000e7d8590a4a506c1d1ed4e91cee973276b5f307aa902fcd9ca3f77f64f695d689be58e9d500faa4e2084cbb44fef7c138aa881bec0c3ae3899b078d00f629722d2dbdebff6118b81304408f9fe13afbfc54480c9735af69406a1f493b4f70c33fa0a4aafd8e1819151e1ec4ad6339c4ffbd55639927f3110111f16b9ca5ed66191d84ea149407ec0a990e102725e3efa1020bd6414ad102f0eb24c3e1caf28c94babcdaa (by decide +kernel) n (by omega) (by omega) (by omega)
      exact odds 212 116 46987 290 0x11328b87f916ccbc28adf85432c4ac2baa9ff59c117b82d50a826d5429afcf32343dc0cf445ef4116e63010e81bfd22220d331478f7a512958aa4abe0405b305d6b96a39947e36dadf89500f40ff9f402370aa900ec3268339fb978bfbb7f5650c8b14a581c8dd45d1a9b106ef2f9f7d7d3fa271c4715a46526fe3f17024aac058534d8d268d00e90a8f903753e001eed384d65c656c24ad098d7f57e0f57a91c752f546fee5c2fae4883f9325a5f77ebc765b658cc30b7330a51d7d71522b88491d8de73a09cc6e25f4f4499405e4ee5e0d0241c733a4957769abf5ccc90275e4f647c3ed9f0cc2e7d47f64723dd9990d54cf2b71a7035b1983eb3c1037d42ee2d6fea990e0f33d6bec1cdde525ee8962c721a0dab130ec62ea73001665bd6cfbb15d90268eb4a02eb1df57017c6f8d68b57e9fffdde87f743cbc31bdbcd02504026741cf44f8f5a003fbef8d0a37f9fcb256ed9683bcac93a18a3db3ea9c365ada635814d6ff86e3f45ba05f306c241378424606dec7f87582a4d56a5b1a0a976e6067381c50bf265d1ff0c6c75a6c4676f729dc464cf1532b12386960c9d017996c73795da505c46ecceeff3ecd522f9f04f25708d05839e426277aece3c62d441037d0d04f3991d18df2f8dd533f3357cfb00b6205a6e4dce8d2aedcd853bc435dcf70e6241a328820e26601e9246348e58f933a088e41056e996b7b9fcaf0dbb0fd9aa20394de414c361651917a5d9f18e0858764b1f85d030a9ac797b46ab9a58a6fcb2911c371a53ac12b45915f7e906d9e77ba24757cdb5428ce86cfdbb8b0c8e7a2ec896438717736489bc885fcd7110f572102046ff3bc844d7a7893b638bcf5ceaae43d97ace5a7e70c15483d85236be4a59b87cdfa54bf0f30ac402af4529fc607b3e9c0b0325f75b753d5ae78b835f23eff637be0eb301a480057d75f89b8502311be6002e353742fdbe57716ef7d724a4efdde57f9ee4d99bc4088eb5f6b9e5405a4c779bbf7b6bd9eb0300c52aac0b2b54d (by decide +kernel) n (by omega) (by omega) (by omega)
    by_cases h580 : n < 93967
    ·
      by_cases h290 : n < 78307
      ·
        exact odds 235 127 62647 290 0x4a91d79fe71151b6d31694b48364f184b2d5fffe63b0f8a32773e535cfccabeec97451848b93469b5af865a008930287060559b0d02055d312f50dbe9e302c2cd287a730e6217e3cf5e4a1e56421c9839242caf68aa48d49e74f7d3752fe5e8cb66ca0529108d52e6912f6a626091dc28590e40643d3a64f1aeac64d0a776687adedc72aae7844906acaafc3598b7901f16eb1e9ec835fff825b8a70f7b47a451cd3b27f04ff980ee8dce3703139b044882bd0c3c36c963756f5bf438f3f0ec7e903bd38df8893e23464b06dc7794a6f5d03dba9d61fc0b91da7046aad06402f134a7d66b7fec30e4ca56042871099431bce9324d4c5c2548c9b03871531beb0a6d117bc532d7ef70758bc98f22a8878bfd721ec9b97d723c3de5ddcace509d3f2a137de8ecf0aafe907559c4ec7b0eaefe2fd53e235cda5014a6e6577be8a3fccd0f08dd4342cc18b2b35f24e7837e7c6286a0ada256d49cec3b2a53c8cd303b4c20b632f38b0261536be1a5c5778383074088c76f5d97969539dc86a3d5bf4e51f0bdf9128f42b6aeea318f1813580ad5a60db86ba71aa6fc0b9e7abbada2644fe1410f932cac917ea5fb8f72dc2b66ea2552a9684b4ff16b879811914a4e250ba7ab47c02524dcf53c8e4c55e0f11d36110e621c44eda82f4d749638382e0587c4f7b30241ae3c46699967c5d886f49ebd4e2520552f6440eee35d2d833ab6688dfcc64136a01a706540b054a38f665dcce90182e60031c7db994217f5ecf97c12d66daf14f7cdb53209116f3f61e17f02e87357295c1678f83b2dbd714871167b8322413fcb288bcc2403c00dde10a0cbf1e97a389e1df1d7b5ab1ce2cc2c15481e8794a525760cd768516a247e17f9363878d63cc836ea847c0c0a2449f5d18864d22f5b5fb40a0faec3aa4a40e73148825f804f3bab7ebff05b913d34c969d9a4bff9cb6bf286f2535925be13b64376fb69a7385b1617199d21f085d418a354d3fc13e2f16bc404767395c292d2d0a2af34171ff7eb508042c49fa8971a752fb (by decide +kernel) n (by omega) (by omega) (by omega)
      exact odds 256 141 78307 290 0x2ac794b0d0a5bc07101c3deb7575cf95e6b5033707ce9dc1777c37d7d4cee22cfc452a774dd5d8ac66dbec23dc9a72cb109db0b2f9e7974df61ab51e7276f4d304fe78c25b2066eb905329bd07696423297ce758517a8ba0788ff8784e5ec3852ed177869432a8b9f0d525749d31589e072cbfe0425b0f7903897e6706eb34c510525a326d8f21aa49f64ec3f2ea61aa13b3d7e42fedbb2b9a64ac2ef640c902fb77271c7768c482da960f1d5ce1934f1c63d864ffe71afbafdeb85f6f03e954967d5ae6e75679f5ee5edc753ef67d3e48a948a22c380a18cb87994a22ac47dfcde73260143417f69ca57fc7df57b41e33b016e76c9b8c4a3ea55ab0bb2143577a991ba036df6e1949a77edfb5764aafca91d05e424d9c360ffc63f3577dfec2a7c306e750957239ab9e0115feecc777bc5f1c7b42ca5577f0f1937d3b355ba6e86493a3249b9d04db1b2180e784ecd95cf32241e4d577699e2e10e1e8ae502074145ae253484b503b35145dbbbc8b7de1bd3190b4a7a288dffe3ae02847072ca524a520137ef049e8298aab032146898b2291d1366b1da7cd9477196a58f9e6af778ab802701129760c3e8326536d19518c06ab17475c143b09e835c60601a44e73afceb111eefe13c464ff0fdd8a49b81c6bba818a064d6a1633a360b13a9e2031a0108de128d0be222072035e0ad2d12490aa22e8533a1c5febbb4f91f88806e4839c5ae756cbc43e6c1accb28848ce11b91bd145e2743d35d3cc2f66f3bfe60de9aa8161c3e62695de5f0b891b23795081b2489b5737f29d21b049cc62e6df821a0fa6ba006162a3d145f4165fed6564d31272944dffeed84d12cef28d5c85c866ee30001636969b6548b14f2162bd9d61598c2d99d42cd5957879dfc859e8563bffefd242a137dd969d45ba2b0a39562af5a606d06aefc8e2e708b0ab1ff25a8ff6641b3cd2709e62752a419d18bc58713dcfc5a34c418eddef4501321bb611877b4065e77f5ac394ecb0baedd6cdfa54edcc45cc9d4a5f40feef153bd694a6309451ead12152c1897e0 (by decide +kernel) n (by omega) (by omega) (by omega)
    by_cases h290 : n < 109627
    ·
      exact odds 275 150 93967 290 0x4bbf8ea247318d4d7d80a312e4a18ae7f1ae355d93683302c5c5e2a6a150deb087c298d43ed2c3e817d616732ee53f1e3b736c14d6dd1eae13352c17f06a54991cb7bda61265b72e7cfea237eb257d9798b7c989e32c3fd555959c2c818b782181a7c3d45eec34021f0eadbee1fea56127dcd49017b55fd20fc870b5dbcbbcc24a8a2265404fa6a7ee8bc40b49a6517b35f2ec77e9e54096af0ec508e27eb810e068e433a8654a9a3633daf74afb90b17474e0f77c8fa1cb347c2d94698532720ad026c07c3660f951a3313650428233e1f87b5674b190f10598edf7a3f3aad8d629202fe5dd60764c1d7340badf0af12b2fb549c6363de41ec68e8188d1d597073ba1438d6a2790503f84f1652c85e042571ace37c284f804eb06babec16295824cf07e8c0fbe40b2005211776c0b6f370d71f13ba1fc14cff4dcd5ad3833ae8a2e382f1747aad51608e1bdd3112ae5f1f28c0af096a112231016f2880dbc12b53d565c9daacc980590de600f088374d7aa76a180a8e54a108645b56e5751f93daf889d5cf239ef9043c0a4b59b4d7afce6a5a2294388204e3c3d954de456d8b2d2783d8b2a09d35dc3ab5948cde80e61a50ea2c5650b9d00b99a5c5978b33132e197d7ca3b0e7607164fdb7454c2c0e438bd6676f0f01571e26f3a88148a82c00a3af0ef44bdcb07b9dec6de30a4522991e6d71239bb59495e40aabb28432a887052b1cfe189d50bf9e8e12a9ca2cda147eb720f85129f64b56c5e63cf098d3c54b8fc9346fe151056a0c71b78d7e1f32cbb5d3568397b8447a9119cd9aa451ee433a38fecf7c5418029fc678003be0da4f463efede8c94fd2c0b26d53a00093476668bddbf2963d3665fed43414f4b5196cb1b462700d00f2bfc50ed2bba4754690554478c6c66ee53ec909d8b72783802d844f87653b008f2ffa2914a375925363a7b2c4fd251425f9888f58d84d06c6d384344b19d69f488c43eb18fddf5fd4a433b5bb4bd7e7f6617c621dfdd71e8596ea5e9f92a7a24ef914b30f4a4aa35ecbbf7c3707e1c0b2ab6529c4bd5e9d42e132 (by decide +kernel) n (by omega) (by omega) (by omega)
    exact odds 293 158 109627 290 0x65beb67c31849cbd8d3dd66d07d7e49bc9024eb523395914793cb31f21c1ac5f3375a9a10bc782af7e725104099e05d5917a7636a15b0fc90ef23fc235bf9ca6c413bc62a574cd56a5a08ce92d12fd258b42be368c25735550dbb283e7b4d861cf67d8a81cf9b61b4125602bdc0da778d6974bb0e2a601f52ff697583879915552eb458eec3e392467971acc99de118d71893c9bba69c72bbb60cec1cb7bb1eebd2eeccf931533bd4ad98eb697122363815861e858aac763bf900752b4bfee72b6cf965f74c054fc84209dab7403a4c970421ab4e0c6ca5b1e3724bebf5a186567408d0a33f802ca20556453b5987019ef83551fee0bd7f09381bb8e68124e127d3790a5d04f12a967e6275dfe15640931838b385ba6aaf68ebad89a6828259857a6a0d9e4359df5ecec28c39675709922aef02e0e1490f2f472671a66b03ceb8958333c60e3071f5da8910424f639ee8f9f080f8e7059548e816f07e82d87460d5a22c5e55e06be0a80f65a08386af671c730fdea5dcf8a4e9ce7f9815b69b6ef28d105f0488db7e55024812133feb76e08c5c3354b18a715b16dd913fc73ce3728656a824a317fb53d286d000605004e54bc5a151d7086796472000c79283acb452b18b586b6d9c23c8f8e65e7913ccadd1c0383123021dd2dffbfba71248d633524afa710323b16f6bc596dae54ecff26ade3d97eaa1cafaa6bf9d54bc85d63cc810474759c8b0f4fef210f3bcc4464475117f252a180a45480c38ec09e33859c9b774dc83c965f83fa4805140c1e198bbd59ce0a117d068ee3c530c4783f525725f64529e8641272023305a34282a4b5da2708d3d4238f79ba41fe1f19c263de2412f503850584026179ff9318b33c4ea15ba07450a04354eccb359851e1a643f2c29ae14d714df60e624a2dfecb4db3e82a35d5004445ef7a4f97ab4b2a83f54597273b42d2f7ab94d7f4f66c8c9d8ece17343988e0ce159c82ab47bea5fba9ffe20c1598210ee041d10c6947bacadc19cf17438c7424f7fa4f78620752baedb1f8aa08cae6480aa197daf873f42901ebe66507ac41b36 (by decide +kernel) n (by omega) (by omega) (by omega)
  by_cases h1160 : n < 187927
  ·
    by_cases h580 : n < 156607
    ·
      by_cases h290 : n < 140947
      ·
        exact odds 313 167 125287 290 0x17d858cdb1c0f79df38be6b44bd53f1f44bcf7b8b8d64cf7e4b5d50d16cde37e9520bab75cb3357db0055f498345b3b085f0ef39c4070954388f702a29da609b2c38f002efe0e36b122bb43f71c3a36a80ce64734d3857433b46245ce23141bf1539883b0a36ffa38c9c934228d8fa89ba505e1711e7df8c0499089b8a93efa411ad2dda3ca83adaf20c29e26eb502b5e53a375a9ff6aefe8028396efa394630b423223ff1b6d0975a5fc54f0f1f50f9489a736fe37c03d102ff174a9c45003767abbd577016dbe6078d461f1d67f1a9ad86fb5216843ad02496d035f520ccb213282d7da1f5dd3ba5d0a57f4aec3d872ea5b3c4d1f65403fa6a34678d2035fd947895c856374c68966466d303fba0ad21429838f12db96362befb6157c534d3039fa06f35a74c804c3ca1d84d461eb539b4ca3b0767969125f9bf08c4060f5c2464adedffb3fc8647e2266d568e5e97e3be70e2a2f6c5863ba2d5d29bb04f9d3e053626024dbb3425a6d43d92330ac25ee7b48b177b138e98273246d3571c8a56234da4b00b7a4ea5f00a2bc67e98465f3c5c212845e60afb2d55e53d82389a85841170ba93c3c9e011300c7babd247e5ce2932038cd5dc069071028ba5ea7e203af76d55f5c7f18cba5401527a59a1be8bffe8fceb2410bd1a441316522c23dbaaeb6636e14536ca151f70a0fd4fd81d60486227628a4407def4e7f0578f3765c55382112dc67ce55ab39151169a45c849e8d72ec43028fdff302e15d33620a736cda603c282679e836546aeb6ea9c5ca37251bb0963c168eb6016647a11362d4fff9b8f7fd48971746ca2ba83cc3303442cdb2fd144ece8b19ea8ba706684b34756f49bdb7e96d24120e8a745022d9d8e11c28adaf1251955e1da2f692b9a6b0c2bd3fb1fb8fbd773143d37d530b95e98d3f2bd75982e2a8b39330b7f7c407d99db08736465299691fbcca3de3f28dd3dfe441b6d7278560862f8aade192427d8211a5d9a098c2d409fe24697285402982faedf90b10f4b56d27bccf3479856d2fbfe25088d4b3a3944567c89ce4ffcdcef2d22db117ed6e40b393e60597c0 (by decide +kernel) n (by omega) (by omega) (by omega)
      exact odds 331 174 140947 290 0x3ea230ad549b45957fd3811cd8b0e03b6ca42099678c58317450b41b021e3863b051def8434dacd5c09b13d8751cdfd3c41ade65baba4138afaccef2831a50ea828928d5c9c6f7e8bbf52945c8aceabbb5f1564bd0e75898f619c806c68c8a8e959ffe6aa3d4831bdd1755d61ccf44e2dcdb15ce3cee087af9fbf12a8169f95099bef3bf38a54609d213b2594ab369666873c33352029f0df636f72e1a473bb6559de58f131d82978b87d6452eed694a67d589d9fb129dc493f58a0c9725dda9a5fa7f4273ae1094915c5cd0d331203963949c120191b80b6bfbb4235a041ad346f40af72642fa944e0b1cdb3ba09ccad2adec30b6d7738634dcd3f0e48fb77fdf8799918e5d83467c064ae34ccd387068ee339bd7cfa7fae188900f5aa2b8802125dd9f2eab0027c0d27c7839f9159941d4e0f792cd85cddbf2f13a189c1c8db850646721224fa93d90d35702b9e23b0031d18b98f09c5f23e8e96e0da1a8aebf1a915d65d84311e4e1bce9f8ca45311a90916ddf911660e6404f7f02d3edf8ddd2ac444588be58c42f6b865e0a31b316e48417a22cc4e9e804a97b279ac2a7e65a2bbc6083beab4294c4bafef5f6d809d854f349a30b47366e07b8e93df14b306438a187a3abc50f4435b4a2000639cb4e9ecfd61f515ed58067727147445ce2f55615916c53c62de86a3fe107ff75e41bad7afcc393ba02493c8b0cf6c7a11fd2418607aa044a16b538cd68256e9f12d7da15af8f1c3dc3667321836f88c0552bb95e904ccd715db8785319b7f4cbeb23209c9b8c85010dad0cb3c2153fd77d7d6b02a046d3812c2f28170ff15f83ea01b366da602f41d27fc2ae95e53778f288eca9ae8b1814f57d16af5b895680831d66d5bb79475a81b71bbe1e8e65ac9cdac73607c34fb639bd2808ce39cdfd3d35d8cf7e87c0fddaaaff88c69bb749591bdd981929fba0592e7a6cb006444797310df32bd3aa0e0f6ecf1a713bc4e0ee4bdb4c42a0f52eabefe349e3e3697192eb0454522707e0bfb6d35417bc4b38cf159a084eee844373047131b8adb93b9ec42b73c1d11d0eb571affa534e09e199864d1e58 (by decide +kernel) n (by omega) (by omega) (by omega)
    by_cases h290 : n < 172267
    ·
      exact odds 347 181 156607 290 0x3724d1efd141daa84bf93a5d14fd46155ea74c55b53f4aae4ff4cd3b07de10b2765892741510caae7fe71ac4683130cc3b56f654ccfc9d1aca78e1c72e6d11a8e3f31d963e9a2c127521975b0150b3965523e7856e434964f2fa5b4cceda5ad28971dcbc9a9f622ff921ab785ab8f57950ebb15a2a9d9e5fa78b38374b2b1784e61eaaf755c8b72a57db8521f5f617c92ed0d117c49ccc19259c46dfbdd30361db1e42cfedf9dddf62a0979801c2801819007b9c8f929ece186f4b7422447582df57e8048684b75681a754b63f2cd53c66099e1ff79dfa3e58a0c00fbd84bc32f4da5e1271289448cce2b9c7f47aa5d9299abdaa1be7ecdb2916d4592e1d5e338f0a98ee5c9f9ffb79cb5fcae5c259ffcaf36dfa93bf00da25ff4c46e29e976558ee0b85184422dd559b63ee7fa11429d2c2c08897c9f0c46b115c0a5a9c6bb34c2bb5c759738c9f00e8d9da76c793937d26c671392e58dc78edd639eaed15cba9391423ba44fe34fb3bead4b3de61036634a85e9d58c846ced0e6f9cf3dc7f23291233e8c7605330f7243314dfad3884ec59d9a3b57f614b1f9c1d3cdd6a1af1e83aeb682dc6fa3919d9db1b49609a9ebf25621da280cc08d6303c9282b31883f91973eddf90fa974f8c099df9a9027df8534fedff522f1b51e016b771507aff742355df55b81a27f2ad4bdc54543b6f91cf106cc2dff1939e2681c9d37d28607bb7e43462b28c38049f0591fc05662d85a41f475ac529ef6f3c3bab0001bea629fde1432ecd510c52d04cc570f6406dd4b657a994dfb2b890f633b498537a8bf68415f028d6803ca85004e7d003cd67d78a57c35aaef4fbb8c2e8452fc7a453458d8a0a18c0bc86a5415f92ae9ea3c91fb5d78b09463bff41f0e1558c6f815575d1ea67bbb1a9b0ad8a1285e90f74fab6d2465a46c21421e7af4ba49f647448f223251e30443515c5f0744c3e29cc7c961326901dec9d695bfb192101ae93dbf6566dec9dcf3e7bc02f9f5ff6407759050869137591da15deb63e893b216fad8674868b24c11935a65c6406729ae366791e6f5b52941ccb77156e94a5a573e1300653b598e05f31d6b (by decide +kernel) n (by omega) (by omega) (by omega)
    exact odds 361 189 172267 290 0x71dca426f2dcddf6fbd5dd99cf0da0369f5c378a849c25b941338866afe9df361ae3d1f7917fc7a9377637c65a51b55317d941c2da7b257668b2603244505836a00d52ea1d6143a4c2a671c5b08c8ee5e72e4175aa81704f7cbe4e327324fb904eac47fb2e3099456fbc6b1f2decf5880c52b065d218af7bd141d2f517b6b9ccd7c02f803f34cef2cc97bcc3f1db73a1814423b817ceda1e7f4294af2ec60b6bb44a55cae2f9fcc49d5e9f6fb4681ddd15cf456af1adc4a3d66d1f092a3e81bca5d93ed331efb6efccea1cbf9e10183ebc9917dedf515ce682e7d780aee2d29dbf23817ea32983abe4b5d57021368eea22505245cfb9e893133086e7f658587d4381f493726e41ad2a1e3aec799b35ffe8737a10fd99a07a152ad9771b0f28f44ec6939412b2ec7039ae30ebd0bdb6729a6a6c3ea5d3230927ed3b44c1c2306c4cb6cafe68c675d92343e5a5b7b07281f6bbcdbafe1fa85afa0125f887287e0da82e7c038a16b88c114c5aa604549c8d2123dd5d7308674b6345ca01bcd8b06485c32ca5cc19f02d1cfc44a59c42c2abd8b75dc0bb3ac9b9a9d7249d09cca1b5f1eab355837881ed1d073f7b773e7f11239ad962928dba4c3a27733e1accc92034d9ce2679f67b981466e32fba41ddca4a78c7a591b925fbce9c1972711df688ea0e86b219a58a55e457333bc324e7e2e8aa16c665b1cfedfda23c505fb9c02e74adfa6db34c3d48cabf2b795f2a4849f7c1b6c53eca9573af6c09ce58ac64712e3d7fb2ad96cdd7a4b02631f95d3dc769e7667e328658d101f11d93847284b009755f28d22e5c1b98d8cbe716c82e2a17f309b09e438f28a6e660e7acd3bbce1cb53740a95881fa03e22a635c1b51b5650d29cfbaed5aeac28df4d27f102a268c10121dc56ceef69fd6cecfd9cdd4c6917d65ad2d01279c4966bc3e26dfadb898b1795b2d863993bb59d0d4d341e47a91442c8d7f9583edb271827d300247fd4720d4251c3cceb2b03a8eab461d644f94e244507b251d8291b735ffd8bdf77cd239cee39f4acf746890cb06468570ed0f6f1930fbd3eb2da7c597cc7114ede13fb569cb04c74eac133c6fadef25 (by decide +kernel) n (by omega) (by omega) (by omega)
  by_cases h580 : n < 219247
  ·
    by_cases h290 : n < 203587
    ·
      exact odds 376 195 187927 290 0x7e4446180bb549ebd123f58ed8121812261c6c97f615e6a451709a0ce3814297a2df8c12306762e19bd28e534f4086a2ec9f932415ed71b66beed3ab1d0ed661b8fb356341106b82cf837093e60a0dc182ca0d2766102f5391fa6ca34895593bbc5960c87bc1af0cdbddc6959eb853cc1b71e89e0d0c328e3daa5ffcf9389fb9ca2d1f471742379a6bc3e995e5aae528e2a5e049570c617d4794cba92d7bb1555614bd3fc98c5b22ec32c30e9878e7ab7470af078113269a44c0f416586e797850c5afbf524c674149d3f43ece476b7b0de304bb9d7b72dbfdb7481e7314edf00f97166caefacf872d68195d8d0ff1ee756fa5356da475236176e1af402c20324d760e7ce82bf18f9be87d0cb7be36de3f727311f8887be3eaa4321db49f26e03ca4403f310aa840e481b189d49456529f62da8f57e5b9c2b3fb4cc5a6fd74e1ed6a5b1f1c66d2083ccd6441ec10081ffedff8e8762e1a760eb48fefe9914c6e5a48ac09c5fc2f6f021a3452609a36ca3a3431c4c84433e8952ec3f6fa324463421c1d9672a8ea129f9d4312465353a3e716444ef62c2af0bdf5efa5c9087f993cfd5573b231e7970cb11e7467c49cff98b43906d06ae8b9ed0e02c6b2da5dc9926ed54ed1f3c818aad6b5908d6db077ee38027e7ab2bb60f306a06a7724ea150171ab1487b8122bdd90ac4bbbb5846b5ca2972112f95bb954f52a7024169de668581da9d12092a83b0c8e5bfdc7fbb3eee1b7ecbd6935e69bed819736304d058f0b65a73d674fef28df99fac8947d896ee017d9b10bf2257135861ee0bcaf6aab115734eae87a4360432e8bceaac1470e7f02db806528fb0fec1c924c5976ba0856d9a17ee4b1a3684180ad0959b06c76ea24c8ea01b11b028d4fdb3f0492c97ac5ff115074e89831c7d779108a0e8bb924823da6662593537f4182667095fad33656d376995834bae67d3999a03e816d2bfb497d927ecaa40b1fd62ba291af2914fe24e1e3e4926a9671d1c12960e228ccb98813004e9bb23dbef64b00d63d1e874999c4bcbc1c88dc166f91811ce7dd64d219b8be27405c55ffa307d1f2f134d7f5882077c8be88b56d14454e02c0961 (by decide +kernel) n (by omega) (by omega) (by omega)
    exact odds 388 206 203587 290 0x51d242bdcf800be5b2cacdc7a0e66f22e48d6004dc9cbcce3bce8dad828acaf118b7bed3220e36f016a3f6c75e4ee883fedc79d712ccbba3ca0e8b175b669fce4186c60862435b039ac57bd27c678e29ce6cc72dd260c1b68a36ed8415ef12bf0b974389848238a235e1db286579122fa9ba74f44e038b0dc46dfa330f7a7912f06a11c4ac83eee52feb9b102aca430f5f5a6a251b65d8f666f264ba1f37c882e1bccd52719096629c02d10125b947c68ef903c922af85d1beeafbf322fef47ee13dc3523c0b27fb43be97881b3a0386c5929df2182a2f37a60c356d7a8f4eb3b6ff00951179fb85549d7d4149d489b4667beb354d3dba327d8b5551ad358750e8131b034306da4b2356c46fc2dc3895aee1eae501ee4248bd9e6fbf946b176f5b672d99bbd79083debd620da0f8093d6bdcb857b5e89ea13fcb31e31ce830c1c67f82c977ca84fd4a2e0ca71d8bb6db947d3684e8c714eebcf519870047668f1a96672bb4626c5799f80e739e7bf8545dc05162afb337d0ce611bf98f426955da2d17477ee4e110f455e45759c532785e6e7cfa59ef6371e1b6e43795291b905d404d92338d3ffabb7c9048599e4fd138160910a4f348fc67a5197599643808159237325bba0d05c7cdf978f649f3c137aab03bc4d5bbd120fdfe5560bbb9dc2c67b5a46b62377932d803f2129d1b46c2ef92cd2e339aaac890983ab06c93052bd55adcb8961e75403b7532b7e5646197979b6c06a03e94c722fdb72a3b48b6854b4581ff26711d102dd55150a91af238d84697496b4e1538ef8826d09f8722f44ab64927e82d1467db6fc49148d93186e2c15a7a093102c77a090a2c3d2561db6080c19b1d210c717248083ab8a2e19571ceea7de303f42189e3baad543f777c0337107a1dc66d1ab1c1156d6bad0e6f459042991ef39414f3e72964523f9bfec2c8755ee05c3b662bb2dd53c92d89961d4e63d414aaaf660a4bed5041a8f6e6228cabb3cdd67a92d6274fc6ac059dda7ed3d53d41992a6595844d3cca2bc5a3ad9e408459c4061df553444f0325a742c4684664ea86606d936bfd0ac2dfaa54cd9cd35a1f9af127dc2526d8afe74cebbb1c2def98 (by decide +kernel) n (by omega) (by omega) (by omega)
  by_cases h290 : n < 234907
  ·
    exact odds 403 213 219247 290 0x24bc0462853e8ebfb6bf1e6f5d556d8492b00879b23e57694863b2d375d19d74e2153c70836c725cda70d3e43845f9d37efbf3f0650794a70b5b17e516ae13facf5b7ccebee946c0b0e766306e68c634b7af1d6d16b6947aedbfa51f23c09bae5aee2c5e0516fb497d04fc699f89a880b276caaa9798d03b53dee49ee27e137154fa5d2e3e88e15a8d2aee34c174bc228b552deb070520d91756e210f11ff8d9a99f9eb60ec5fa0a38f2fadc7235d19f92286a50faddd3aec62c4b6bd37531de048d598001fd85830544de77a1cb6e39b516843ef5434c540189a0fea1cca704a40d12ded0c89e7912027bedba2627fed737e3e87e571b0f2179019484583f46313e2fe7c36d6fbe870f334502432fd7deba0a1ac179b13d61a2682126f0aaffcf9155301314ea34151ba1fba02c7e0f30c1ba4d161d3b5e7c456c8797a4f0ef2da94e0900abcf396a132fc6f0b24d6c9d1adf4cc9297833138f9bf71700ede10df3573808143146eb96cab0add29099cf635f53c6df0f7e05645fdd2107998746b5a544d74e9c674d4e7fe2a7931834001418407aa55198370ef74184b221f0f8a2b6f82c28d775cc8b17f32b8326abfd26c5bec22e81f86674b015f45ad4dfa41bb4e9bce3b2a9548fe9467b56168f60846ea208f380eb952550458edd18f3eb9ab41a4dd7f15eb5576caa02fc59641d312d1715caec222ed92aaa66c90ae21ce5963b898c02f8310cea59553900aeadc01cdc84610996ee2fb76db5acaac58a3db1b5d1740f9beb207f9738f507e46ba4362d4e4eb8f3ede6681d82a765bc97f9ae8c064df46325a5d4aadf24a126de685b24c47ffcea0f48c791aaab4f83be001e134a8725a81ae11bfb17cdc1475623bac1b3ca5494e3c64d5eec09e8cf7f77a3f469fad1528f6a50247a1fb4deda4a6c9e67ee80fd8e2e57e2e3cf1bc13967c8f64f362cf93c5be2e8c283e6e98c8ae76d35eb2626158a389ec160b51ad67667539ee72217ead9c3871b281a6fd50f9c7c93ff0cfc8f03be70fbb5a597ffe6409bd44cff1e72bd6ac941c66b5d55977dfdec73d07bf88964ed51aa20bd9e7392ede0e276a68eaf707f41f9984c98ac208e69574290b5df (by decide +kernel) n (by omega) (by omega) (by omega)
  exact odds 415 220 234907 290 0x822a8c9bb1401aa62a601f4d020cb676d00b98b312a2fbdb7831b06a092fc8f6a2f3cf3766560a196b37e6089f700afdf878d6b0b590fcba420deb79732014d49fe616016eec07892f754bfb01bde0c2e2a172323e6cdb9a1fec28d1b9be50d8bef248f252b8863a7aa6565fdee2b8b6376b526004eda3eafdce50d23378b7f68f37d189c4eacf46fcacbc28736c862a90d968224ec47811b9b710cfd6a4fae714161d828759a32613cb75c202e07655a1356d66095bafcc8a5225a650714c5a8f3c54ca604bdb62311180ae45d2ea66a5fa085ec0d5ec9823ab38b548e517bda81896fb384ae1e6c0202f46b1f7a0863c1b73a3007b0c273fe094234fd72fe4421cbb1e7c1a65de690eab2ebe658b6af49920ddb38e856e6ee8dab98d23e1b33030258a2e6362bb06b46665a07dcef586fb133e4f29fd7ca69033b71e0bb3241d728a5e62d777340d188687edd0b999edb9a6b86293b204586e4e8bddc41017e460c9278e485aae4bc42851ae886dc85507afbcb424d39c9a28f23d5d36c80d8dc76c2b22dafdccfec7097b7522b214c32fa7ea8812b6137f1d29058d4960c0d6b1abfced3f05cb034d84c460e6ee2e5220203d4441da2880bf4683c4847d0a1bb3b3cb7643d123c009449a693233cd4738708067a1ca1570cd2695a5bc53cd037dcfa6faf9ea05f8b7320deca08338f3516f2c2bc1e485c26858726482db76b1ca7d48e009f185935e51698cff17f4405cbb787053db91f92d1ba2c7f189eb6702e30fe9d958be8c4ea7dd1bb1718713cb2be0b6fb7b271bb81be79772eb34486477a09d1d82fa7c83f29306dbeb41b6771d91591e779a7a3c3915b869aa9bebcfb423193abc9b5342fd8eedda502509adf1ee4dce1b0b346fc8b754f52c4d18b1fb2f0ee38bf780830f6562a87496c6f4d86f7dfbf303b71d34decd3a758574b622ba1145084dd049befc1cbf93d7466b18dd5843e00879b6302f00caf7d3d890ec38342fe8f3d7ff70d9beeeaf9ea48bcd0bd3067f78c153949a024d3dfa0afa2f7ab93fd2921c7dd209021618c1847b7310b185902454e04f5e27e601f2e8ce3a202621f429425d03d3d8b8ce3c4e4982094551a229f79b5f96ad (by decide +kernel) n (by omega) (by omega) (by omega)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
theorem odd43 (n : ℕ) (hl : 43 ≤ n) (hu : n < 390963) (hd : 54 ∣ n-43) : Sol n := by
  by_cases h3620 : n < 195523
  ·
    by_cases h1810 : n < 97783
    ·
      by_cases h905 : n < 48913
      ·
        by_cases h452 : n < 24451
        ·
          exact odds 133 75 43 452 0x1d0064999d9637c3f34139dce63909b41a8adaae715c2d1b72fb1c8407bd0b46b9bfd4cb0dd2a84565d67f52f1bf241c4f2a5c435e8d2df29c9ece8364bd3b3b720909d389a14f63534d79d4b59301be8a49788ddceb14ef1568246804ded48e02df6614a42a91ae620b3d168fd23c685f8e4cfc1996f63a32b0eb40a5319e2f9e0261ff838d16af9433ed6645e896a1e47052a11b23a12c9b178f745470249e06a2bc765dbfb3a014b93dc41e17c97d1f29084875ad5ea9a16d7a699b3cf06909ae482b6ae12dabf9dee654f711fc75337926d9fecb29cd0e1843b3e97e883fed92d90830b3191fcb64192ea3f03f6491cb5153920b771128e985d971805ed1b9913c37d1503107020c35d0b44038f1abd21db17b3fd462e7754227ea72ced9c0bdb0349aed564c1fbcdb32d334e4bb0cb702105b7f3ded72d90be388a1787d61c818ac436b16f9a12f0b735bcb64f05c472ed6d81f358ed74a4757f86f9aba4a207e9ca7e7d4b24038c8e29a0ac3afb18f1ddeb83032c3a11fa51fbc02ea7a987c30b05a30f8bbd88d5af3a286a67a1e0df0affcffae97811286a6c084be8881835fff0348f23eb2adc4f92b267050e7b20283596d14d45c41d5e626109b14b4ad7b4880e6a3368c2e651d2041d98f0de8bd36d6095672a7fc42aa2c244c46d0f2246bd1ef10433217eaa038234754202b2583bde7f6640330e283dfe9f1ade274a319acb6df1a704c3f8022057790c02968e27c127ec9a76cc7c6141f94de97f4019db5accc2ebb808ead66e9cad581e6d08cc0f72e698185a6113c859d5d98e64f9b2ab8b854cef18903e98a556008ee1b8d37ad05e7900571bd970b949d28d72df3508a49c26ddfe9c331b764f7ce4f2ca98ba579de6f4cc44cde1b41944846f9a132c7bde286b4a73931709280cf0c59e89442a165532ef9ab0f98a78c9a0cc9e9829a386a438a0b6ac94770dc899834b8b8ba3c4e77a129a157606981dfca7f3d45dca47d093c3fbcabd95d0d771520d44765c0c37569c136478f67037c59c57165ba47b87faa1222c54b7451ae2c7c929939faea8f8256efa0ea2e5ce2d1ef607fa3601a3d94cf0f6a1f9b51e8733a6684b4783f3d4a5982e3fe95d49882e2991da02152cc8d66cd1138b50758b52009a4bb2e0e080721f76e8ace461c1bfab00409cda8eb4676bcb64e0c4e2266d9be9a2c4de34e7a63708cd70ebf9ae3bd8497d009ff809002915cfb9a18c9b20427710cca62924234c2e82d8980c2deac61365fb2f5b83dc5644e497a82885beec9ec04bd090706702d5edee7f9d9ddcef8a42f43ebb9a6a14e20a9174df976190f3f4cef484e7eab004c341376d62260a51e62d5b46b4b17d21a61b7a3db8c56882a150053136e82db402a5b92b568ae719cf3113d1df49b38cb0a2c306141639c9f90df379e3d2a472273473465c22e04828a89c30143b0b7c8fa26ba04fe9902af04ab9b6c621b89b69d05bcce187b609c0ce (by decide +kernel) n (by omega) (by omega) (by omega)
        exact odds 185 102 24451 453 0x141c65101f3575dbeda115dd8166fb8e36b7ec353851efc825ce080ad23e4551c63db7171e117e5b7297be6ce8041b7ae71da866e344a8087a9e617b522acc197518976dfb9f219b49f3d370af88d9d75fb7134b39a30234b0efe71e51a9102cea2571a90490c51fd2c3df2d225f5cb7a48b2ff631525a513cf6d2f0f22e4b9f140b9e2c5a5627ae1dc1763e1ded67b68f6cdbb67eb23a08dfbced140ae6e66b90cb4e5f5dbd2fe0adafc65305b8ed6168c1a0bf1b3258022ba7f31a051a52aa842672a2f758d815f319885528c98d6742dc7aff62f9e3a5b2e75b734e9824dee007c583c58bc507c2effb4bb4f78f5c98873fcc2df15e2ada9cd0b9b16cf87d7e38d133a31c338abc39bfa0a087248c64eeb9de4b85787c69cb9c8d2019d99c47b7d1b712f872bd209f3dc8cb8ec0fbd30a575c54f89627db62c0a5ebcaf2d6720ffb75ddc2daed7f763a9874b17b750fe677ac7f747f97ba57c5c329a3591a9ad2a0a7ad95a345d489f5bd2c13db95f548bfab14580a1e1236d6cd771810c4144a5e9ff7a4d376b71efa6686dc488dbd1455709aa3b5a10106b4f0f95529a43ef272f2922eca379dcca92176ec71668a37fd00d0728efc2e3d8639322716f8ddb5d64a1a332b785d13b5a7842971ca9d92acd01595f47caf1eeefc32f46e20814015c9fc177d2ce82486822e83c892f14f64cb79f9514468449967abb3af995fd48ed92dba1567fe28b59e900d4a9ecd427d8d6cd6c52f5ad8022c02e550f3a0957017135a15e514e5a878105dcab5e7245955983345e49db1af27452479811a59465bbf3543cd31943024b1c0f03da5c1ceaca30f4d8a636a6513adfe5ab863a6ee64577448380726402aba3543edfc7b64ad1c0d8716caaf0644274cc1a8e70d71bf29f2027950bc4d199150c8cae150f9506a9d00d822f80807a5bc4a57289d4ec6c3c3e2166a3d340a7b508cd791bc7e18fa9678537a8ba24ad85ead8f56888b5da49408fc7baa61e88f2014f6b088b1511b025a0ded500a4147cd214e10b47d34be4388eb26d0f15535a37c57004c556c46b025bf56f646a4d00948f203cb966d8dcec5b3cc3b95c5893044e5391fee410a6a6c5ab539db9c29768e9a1b4254756ee6e514d4aaf50ca29addadfe6312ac818807d6a194380c828a7cec143a036e9077797a14f50448f13d60e3d6d5ec5a6a741969b5c75b2ac8af278f77ff3335cc9038667f7774562570857fd7304df9aef1abac9c15aa373dc5ec271404f2ead495906d1e0e698e2665d23d4874b226a5e5dba5915e29417b08e331da5ed44ebf7d264e66bca9d8e7153def326eff1b9f3c69d351a1074aaff5540364b47d90581bad12b041f93b91489fb188a686635e88b029e17b7eadab10f03aa23d3d32eefee70f2cd4fcc82c8976849055a1b6d622e49daf9fb79a631f8c7fb2f00e090af7da0007369b4de599b6cc81bc04c593ee3147126d9fe87ab34bb90d54a1814af67daedf6455bc9aa734422b804e810294874d83e4783f516ce458f568fe74e3a9e202e4a631d45b946c91ec34398b0088219c400eb286bd (by decide +kernel) n (by omega) (by omega) (by omega)
      by_cases h452 : n < 73321
      ·
        exact odds 230 123 48913 452 0x1cff32891258de4c15b1ee38d12dbd7ec8c0e2d6bbf05700e6eedbb9b5e6d34394e651f9b3707c86eb4df9a32dccc6d714fe1714adf9ef9950133d67afc695d97c681b689f07a309b4a18c4037a992a757f5017f3928c5baa05bafb92b3adc4641c4047697a9a97223bb5c86bd527612a345262de48200022db7d3159b595474af3d0f6f3e27e76e5afe539cf4f26af0c6ea3521057cbc0bb8dbb6e2c30752936d17be992064f33103065e33c32917d94a132b71c7a6d27aff80288496cb207254c628737a5a39bbc3e58ed7f689a749d20cb6524725119fb55973f501ea195ef6c31fa02a0d2b480e687138735502c5f413044dd1d64e68e142fb71faeb5fb74eec3cf344adbf71852c0a85ea57146393e0a1791efc930dad68a03b2a924893833d0f696ba41af7e75cb89c01bf0abaab5724c1512840c14d3602c01f0372e0b530d851942e08c55f7c1b06cf6e70169eb061c3a151eda1349d93ad02d0e4031d4329a4bc25379bf336033d3c9a35c05ad479699ed1efad183e2e16af8332f98ab0b5b1ba703e0f33847116e303c8c2c7e1549ba1548562e470551116b83c74532c5d3eeaf8a90f4fefb066be997cadad0c1e9ce25353f9133954083f622c9a7bafb732e0e7e7ccb0a1201ce89604c811245debee2fd43702949ca61305b5968d62f72f37d080ea4937f4698618a9a6e8637ba6f489e2fbd28062d882f8109da006867075a04a8d3ec9bf361fc52cff713e1d22fddf9a2649f9cc0e727e702660fd248dc5a657f3c8f3e032bbd580e8c6feda44bc0cfa2d48c13706e8e7e9f02bfb91347cdc04f9648b14d97b4ac56b1d3585f8b3992d51cffc04b875b7923f5bb27a589985ed3d5f9ace7553c6cf7486245ce9fcce81739dff267db8420e5c95899693fa40a8457574ec552aea18950474460ced3de175e1663d455fa80f1a084eb6f26a68ef62094897794b34d45abb0f95a8573aca44633cadd6d2618aacdd1e09218771dfb55565064334d93e064292554df03214ba934dfcecd086718ab316c9200349655e77330efefd3907483d1f68f2ddc44b86777a6407b7e389b2fcc886107089a04e823434ea1a987e875b43571e7b4eacbb224d1f132b6747269cf8c4f9a09d968506f203750fd2eb9e148abf093c3353a80390157d150ff3099667dffd874641cc8baa7a6bdd17d9fbc3576c4b2790320b32e50db47e22f6aa14678bf45aec24a7ace432d5e7a027f65c20bf2db7aab925dda9375ff33a26de3aeb72ba3df782f62f6a325604a175ebbdc235698b9059555e1d1a897f6397b85e7023571325e7d40f0f42972387901b6965a2c2d9be2dca955b741ba387ecf79f2fcebcd72da9eb05f606259baaec343a3b91b50bc514b5627c62e2fb57da3ba96af4903c85e84a2042746d97de7b90617b62a5f1122d775758fbee31f2a4fe7c19ba1a0b73fa8e173219eb98ce788117a51f6041f5069c364b23ddeb21be3bdd2f77c7819530d240f25bdd37c9665434c42f0c9d8ae1b9326db81342a0e10c8027b499c51471ae22c50dbcf6b2deb596b814149567c55e9bbc5d623307119f14ec4dea22902dfa30c317a02637ce9a129c459c7b4c6a0bcb766b6 (by decide +kernel) n (by omega) (by omega) (by omega)
      exact odds 262 143 73321 453 0x17a7eb9471078b04425049fa3f8ab697352eafe50aaf0a01ea20e839676176b90a41e39ff2b992aaa094dc22d868ebc91b5be9d3e8b8f0afcf9c97cad2dbb28ee70d735239020ca73efae410bacdc6c29aec990c5ce119fd4e37155caf33773c80da73cf9a96ee6853d1d4c7cdc751e3c1c460c20ad14c5b82082eea5f795753993a1a9f5ade6683cf027c0412997f5f1e26e53def052e2f335793d462e9ab8dcc152e386c7af7a656c1065326a91018af350dfec398eff87a60914da50ea7ed59fd1a23ab1541d2a7178b438d2ee12a4a987ac1e6dad28f76127e03842b6194bd99bc40bf70115f23e11165083e4681ca1e82800489826e6d72dfb539c61d69de2f28ef112e7fd29becb356262c54e476f48abbd80e3e6e103026aa5e69f4294c5fec61b694225da4950276a94ca6b942784c6020a706892a625efc3de3d0e986b8cb10463b69c48786ad233fa91f94a5abab9d07817e22fcf81c03dbb54b6cd17d285a358c83ef35df60248a149b38bc65dadd8a2730c1f3700031fbd9df27d89c0aea7bf70484233b33090d7568ac27fa90b98df96061f90a10d0ad20721ee371cc7aa3b3466613945a14ad743f75c479434098932478ad54a764795b6cde6f902dc244d9a18c9481a1417da69b8a42a2b53d4baf95c7ac8a2bff72c7ed62e823f498fd3c7280d296ff496a0ba280f0760b64306c4740d39dcbb496155361648bf00a5a390fea85b6e69b887a304ef02996f21dc562f2b0110066923c88f3d3c136e4e723f0c546da85a3d1cf26471d599003e3053fe9fa5b6852d6c22226126e5daa4c7dedda89c85b57d8699f9ad7ea39ee70c35e9a15994c4e4f09c9b7d4413ad0f8e9e06a5462d8ee2705929cda0f40c33bb01709b246b128b81e22cb9f47ed225311ce18d2e1fe579a521c7607d737453cff2f9b883c342955a267b552ae1b29c8a63fd4cb648b7f274c30efe4eab2e4446debeab526f0ab1f76d9b131ba897d033f4f72274119efbdef744ca13ebf17f7f5681fede6d1dc713a7cf9f03733504425f669b9c654da4fc6e589029ee8362a9ab5e3bc0993852881fe760409140eefc0fed9185680e93af453aed4461ac6ceba26aa05632aeba18efa996f4d3d5df4f8abe80595d750071d84894bc47ecb1aab620c11c9e65acec83dfb7a2734339ea80e1806692e48a6317a7c866463bfcd075190728d493e925490ae5c571092ffcaf801e9ee2a985fde06ebd561f71100ff61a420faca3b8a3d07d6a201d94a570e43e9992561088374c7ea1ca86b595f38f6925c9a288b4839e69e8bc66f42b4d215ec3c69bd5e9cdfffcdda279c921df43a91c5a7dc30614db6ae9a7bfcc32cc79c58d5ea5cac87ff89dae27a8fdd0d80ddd5a4e802b0e2c015ce11c116b02d9771132b7dd213f1c7c93c83e38055db6554f588659fcac9bde82a468e13b4a904fe95ef715e0d61d8a4b0cf6d5588c34d9b72c877f4ca848b1d123228cea95bbd61838d188086f9631b52155a5b6854bb5eff9efdde23fd09753f58df1b4b6a080de97be1b690fb8d545330ee00445bf828fb220660ac162bf580ce7d9082a579c04b8c3cb5751f055887802a557de4acaed98d881123ebf22e66667c68838165b9fbede44881c0034906e98a615d18 (by decide +kernel) n (by omega) (by omega) (by omega)
    by_cases h905 : n < 146653
    ·
      by_cases h452 : n < 122191
      ·
        exact odds 293 156 97783 452 0x3f2cf6f1813f085bbcb7c5578131b8de2c426b78d671357e5c9776d34790981f0786bfbce0f4cf9705ee6a5b72d480bffed63aabd0c511cae0a39f7ad4cd5d8ca69330cdee76da051051754a9a55e5b7b1d4a6caf59a78c8777dc6364c2caad88da4ce7456a2cbd0970f72ebc4d100421677c53c3fad129333a751f421add9f57eb4658e6a1121d8f439ad94b1b39d8a1f297d169d5194c92582170e88c8c3b3292c7d4dc25f37ed69b9d88f85c8c0be4483f4f685b23c2b703ea985873cfdd33e445872788e3e49f31cebabb24f7b46001db89374dff89064606f2fcba1a914aa361b1ff535bd4650e1101c917b9fc66b780d650f085f85975c75d7ae8b35cbfb85e7aa88520233db1df0fc8d4b4394892380b84949ad6d1863cc38230d0d52cdfbd6737b96108214d3c1e3d8a1dbbca81b53d5298305f861ef3c282c50ecc91ea15dc15481d9929c83f976ae9dbe5feec507f39e52580a19cd180135e10af7f9ded361b62148755f7eb69f7ea71833ec46dd88801f8066303e1d945d0b917a4d547239190b383b027c9d2633d6396a7a8fb2bd544095121d8e40add51cf0bb0b820f09d558d592517e9124109ab63fb5b5c191250fbda11d91c58a1a60afc25da5ea49b3119d66361057e2c1d73709d158ac75cb73e4176dee4182f0c7c7a6df9d8fc51937cfc5bf925eaca8dcc11cb50afc27dd9e2fdc55f7ad34da518a118d8d0810d8e080819bc35b32a727b04f54eddfdd6eb7e6dcb9fc76a28b6003acb2e5e4ad1bf390b7b1adaac1220248fc4bd1115fcc66e2f5be8f53be646917e54b89436ae0c4dfa72e8cc8a902ab6006f501e9cb7c45819852b54b33c2479cb26cbdcdb1e948a5f78d4e8df63404a8c4a012b98c30562a620cbcd9f2cd7c59619e0fa45981c03c0d129ffef13a6eadcf4aaba1f24725e807ef9211c6335bc2eb33ea73563c5d4cba7020749dacb73c2cf56eefcfed7ad1fc0d1df1a52152379c12affdf8c9c83e3770190d0b56ca09c0134855063d2468d2f5691f0f902e80ea9cb833a41f5fb09b347a029cb00e10306624758d80bb653682361cde0b9e585ecfd0df5faff3d1ee0e80408ca42ff5a03da1442ccaf901a853e1aab59377119625ce433e5786bc45a554a70be66c055f5b5ddf2afc0df8a59aab1b6165778a23f3e92fa94c5a13d84f7199563c220366bd1e59e752f8159fe455247d39ad6ce26d46ef45dc51c0152c2844bbb6d991a9211f3b482e53b14cadb292bfd1f623cdd960902169bc743d4e2250524b80369573ef6cd5b07163f95fb2d1ed241d01f0c252a54b8436a85018c51a331091d5b296f0e9ac33ec78fa39523324fc78fbe73aeda39193fc36341d5fbf5e31d2e8ec2a49296265dd66da2d5c5a82146da4b80f3ec33766e61d58008a8a1a45b6e393d408a819af85884425d86630c58921e4c7268f1e5f28d1c0ffceae924fc943bde849008fa5101a8c9f572ea7b60054d24ddd32d3c122f44a99ff982e870df6d447ca3458498b516e82dd166199f63cd695968d63a4681bde0ccad59a5c0b6aba5925454cb00d3f0acdf9be9862932c2ad84030c3c17717d8f19dbd0837a771f21c010a1a5969068f6e8c763dbc0abbaa186d47e270960d2a2c42da4e24a4c47c8d10b23069807e094b3bdb918ce8a0aad0dec (by decide +kernel) n (by omega) (by omega) (by omega)
      exact odds 320 170 122191 453 0x42eb9a0a7c617e156b6c988de242b209df7ed99c39afd3b70af6efa82380ebcfb94ad476f54dc871981cdd07bc68d7393587b520855b0bc877fd8670dbd6aaa52bc228ffa4f736507f0ce1b5d19fefa9665c8fc8d1ced77eb79d2699d8dac5b2929a7f85d40374ec85fe1a37990b26d97c725b990a6bef5e9709e2a06ae12666ffaab67dcd78c5877da86440a6a45a350fe484371f8bd271d3d8670e8e4684363d43e03aa24de1b446e61d9dfebc7c5ae4273930a3c68fe8691e435adf0c3aaf76eeba40a97ebe990daa2123960fcf936af0e566ea24974ec58052b01cf5a7218ceffbae04a2b484f95550da01f83020c14b368a00a69eb2569e24b39020a5c930a924483094ed1aa1ab670675b2d204b56ef9918a4a019b8e818ef0669e12d712d72e3895e367d377d24e3b4f177ba6319fc166fd0be3004441fa86ae7c09f9de6bc1eaf4cdf653205e384c5555f0c6bc9992872b49072e86b342ae3abc5cb84d4f92d6cd8b9774d1bc9c58ad197c6e59d4a23aa7b0e5c09e72e65835a202cce638e11a37e7aa9f1d231e9bead2898e9f90b9bb5499ef09133c948cf9120709e8600ed55f9687993a6eb1704b79cc6ed409beddddb8caad8c70de3da5e56a878fabd0b3cc6ff5caab8fa27351c3ec0816afddbd202bb3e98e59e334d17af3fd4df87b44e0fb50ef5f71f92e4cb4fdf0b51f262d0ed26078578ebe8ab8401c2208923bab6638210f473f2331d106abf314ed8d574c0876e9606aa8f16fe1c744893c5954020432a399060a4de80d1a81f7211911261fe2aff6e61ec4f776348b69a77c8428df30521cdfef2ee43e1b4ecd1a7cbd9595ef6132b91556db3f369d7ba4a03a8908c144c1e1ef2c879ab6009a125a547b55e99f786bc847474095df9c0cb451187dde0da81ea8c661e2e99d5d1d6ae05c225930f6bd46baa0eaafcc4c89de98f3efc8e9d377240365a2dbfd380d5cb8003190a1e10419b0384e3bd0dc292e5e484ac865a9a449ecaa9d3adc06dc2c328857e2c031fc51081da32edf2287d3a433e6549d221e22cb00c6a256bd30d10a7d1ef66731499fa203db23853e7166cf2b62a9031771ac26c0acb6cc0930a28fe14983756298c58ee52e53b8d859de373553cb094b4901bffe9592e33e778d288453b16de876d06041f99bff27647d53bcb37614235a851a4acc450eb1eff5c3d887472f1e3f9ecc712f24c265ef2cb1df064812d406813ea6189f7f313cf4746789172d9e64d1111e522bd67607f407db610b0b53ee5f652d0a9602df895e5b5866fdea8eaa56dba7f72f42346de350253649f612a92c8fc823c804f3e8ed3af77dd11072fa58250401f0d092e7195d9c74b7801d0a57325066aeefe7821ff6c27cc700fac9c5f8626bea262010c0e231e16a154491e13d4d2aa9aebcfacb305217be5a047904c1a0d7b4cb3ee594e23b122addfa4def02d98402f8985dc803059b54be65a4875ea70bdd6c2372df99ff8c1357d5a6f991d867d1ab817a62b4c1f5fe7b66f6fd4412fff18d4cda135cf623b99be63ea512cce97854f1b659f1f9f4513b84f3056cc71e772bdff4a42242f0d2d001e2063b23fc51663706ff20f92d1e15e395002f49d1511f50beebe59150dacbcdf7a376e110fd71c4aaa61eab182117bd9cb6a40a9869153663eee4c87d1395eb6002f6380944873aa07bf (by decide +kernel) n (by omega) (by omega) (by omega)
    by_cases h452 : n < 171061
    ·
      exact odds 340 183 146653 452 0xb9034fea074828c75cb7ed8d38d00f6213d1cbe5b0611db611469c394fa695af128e1657c68e9a37ca1927c9cbbabb4fc7ea3c7b16e328fb06c73a1a5567a959427730718c1c7eb63309d24198c0190066e4ae6a6230c3c3aad788439057f6a7e613bb701d8bf561b65c4353ebefd14d0368c3e8c3eba3d886c1e274b3b0543be480e8036461b22fdfc58c249eae6914916e2eed29138776f6ac8a14b60174abe38d3b2882bd06f56f1ddc474e958ac1cc0e47e020c84e4cd5eb4c2929a1216f92fc2f2d4d1a2d6b5ff9998e10fb7747841e013756fbeb771e886d2ed9a5a6870c0d6826f17b65af1d26deaee1118b11b43f3abd604a80be861f89cc76f42bdfa66b68a05e5d6181365ccfc68acb6a9632a1a3a17f162545df3c16a95321b9313a8356a385e6edb05069d36b79ff514a0102be554b19a45198bd87c78f8fe6780a3932d07fd2a6974b04b0447a57fbc0693cd0f91ea220bec1d42392dcfedd7ef2eeb9d38f356aaf9ac2b292e6952b0eee454e8bed8f35f136329b40b64b46c3e786377a1d31a3be3bec617073630178951adc8949df498cb93118d871a401a02980fc5189238922b4f469927f7c35dd69cf414d8fe0fa30aee4ea75801555944d7a55718471d4615e70f4f56cebf807bff8570dedba0b8bf0a3e9b5fce872ee3f37bedd3bc690c2fd26ab20f1d177e9feac92b9a10bf42d7d21440955a08cd9aeb786947dee63b04f6019bba4fc4fbfd5e5b9b79111d71c4829041b45c8fba718119105a7a892d65b11a2899f609ee59e47700c9fc53ec77d1a2d1ee28960186979faa38994e2d0d99e2cd45ecb211885a6356cb543fc0feaed78a7dba2872f56f40351839a6721690635fb088d4bbc4f50a0a715cf8c6a77c22cc8fe70d8d13f9ad5bfa93ecd926afe31fe7b4abdccb474711b5462a5d34cb93b8959172a1bc657d2d342f0ae8faffe85ef005db8b7c05fa93018473c1b2686a2d2b557ed2b043273befbf622192b9368d912b09849664635f01c9fbabfbda45421530a09af99a4a9e05022d088931ed4c6e17ee6ef026bd408c9f5566d1b8509a76feeb046c54f0e48c83cadd27f38b4b5de60ac91ab44f522e557c5d59a3e56ba975794b0156f6d56f7998a512b524017aa8377cf7a42dc1d0ef8ce1a4891d9e8f61bae2159c4e96039cf0f784b0e86843c182eb54fd9a59c414e546c361ea7fba89e1b7d3af6a6543ae7a5b24f3a4d3bc650429675a9071a3f86a9050ec1d983fedbf4609fad12f9b49a2062fcb955348ef6085a9c9a7162b9f103d4b47a86520301cd3cc807de450893cbfeb48c178f1d4abfadeb45d63f035684d40ddad262f74201c82cec4f8c40a3a381017f9e0fbd0f21e9b7e841a05852dd09132d7c61d7cd75160084b231126ff44076ed68bd47c9bfceb786ee6f6e53d77b60a88e0999886016f94409fc239f05246aa47993ac7b139230e1088bc687a5018eb8fb2b8dbfadb16757e45518b9e01ecc9dc89eeffe05a19acf0c4bb64388d888d4a3dfcd2c953240f937f4a23ad5519fa45ef8bfdcf96180a8be01bd2c3bc9bd11645de8785aafd26b0c8b95f7bf248ea370313f4c4e6268fb624bc8411c3f998b88178a7e0791b463d1f9550d225fedef79a635ec5bd8413c66e9d374fede6e9657ed07a23fb15e01588fea437f8ad97010544d76579edc4e1ba217e5c548c6a62ce (by decide +kernel) n (by omega) (by omega) (by omega)
    exact odds 367 191 171061 453 0x375e5849144d117ccd5e67a98241499e58d4760a5789f104e2efcc4450f73393d99eca3abd5d0922137cad98c08ddf87af46b127c94c75a37ecfcf545960378e63430a6347edb4bebf06ced80b66f37239b46b0c56b370202f6a0c71963ddce816e79759330806a95fe4cc2c3d386e6f1e9a145dfc3f22dce956dd73ab2045076cd21a38cf33954a8e4c964a45f9bdf9c94340b07b8c3164998c97116caddc9e3071a0a7b322028f3c827b7660b1fd4c57787e325995cd41e6dccbea97229ebb506f71eadfe07e2273f10d2823bc7ab6e1f7e2afd8dbc1113b862f5679cc179ebbd6b34233f5d388f3b907b991e0d41c6bfbb89a332b616c462d76fbb6725070edf9c5afa62e9d1f37aaded5c1694b85b56d4417f3a2c4826b6eebe735bb6141af83af35397a442787e41214b9c2b66dd6bddd7c64b9813c972a11ba9feed98d47bdd9b1da11b323e244ab686c5b22b2f6eea38dec993e8c24a20a721fe10253012137cb2c4a2acc69bd70b1fe2a5f7fb727a809ae5228058c838c4d59410ecea6a46bccdcfb8133fd24ee6abf4e6a3a234735b13aecb6055681d357b8f0c28914f1599a58f5773d8f24af8f9a565111784b2c08527182ac36aee5f58e08b205797fe03e8f86bba2f945c48187940e9ac9f7ed9702e6bdc3a740bd0fec90bdf88a36fe1d8adec2218e221dda360a2ec0f32a49b9f4a8105ab51ea6472b46d14fdeb1ff08f24b6805be804735cf252c2824cd872579a0fd3152f3f0bdbe02df517b04be56fb495a33381f5d5c95b810b17f8570039c275e315ffe9b097676bfd3d6d3462af97e9ddb503bed22fc32c3b1024b147890174cb2fc0c444a57a28ff29c0b6b07f7ce33ca316c36c0650f4bc7b9a26eedc060f5326f4ff61003af761b12b553cda258f3cdca3597278572ca23bcf4f7d6e48653bc499b8c6403d18fc62465b5f0a625d531d3baafc7983665b17459671a92549c4aa0394ef5111a4016cd6a11704ce56bf45c5b290199f4fd23136105029650f2d34237755952700005f01325850c75f1b5019d4eddc2047e9afc247eb11d718b963fec75f76d0e8edb395711040ed59844460c59d5fb636e5bad41807e24bc61983619a930c66e02da23112fdbb073df6b2598c633d0cfe2a7837e20c37693e5378ad387dd6e6d703e8793293d896b1802fb9371b99c5d676421dfd8c594246982a2bae77d428914b69cf70a49eb5e009738f9c956b5b4cf8a000d3f5164a73e017b877a1376cab67922dcf4b785745a2166a75fcdee92011da005f2f53fd27821e8c23aa112f1fa3c34542e52b3f859d4f854d042f5e055e08fb2bfa02bf97aafaf16f070be7c8e83c3297e5c3971c52b2c5907c0f61a16e753b99e3d49723238df230ca1326dcf848369967c2095ff3ff296fcee14434df60b4b1d718226432d9efbd19123dbcf4d186cf3d3223be1668d4da75ab2d527c6ff4e1015d51ca55d0c87985ba56443b8de1a8e3d9f5b45da759b9c5378b9183a663cb14f17eb44654d46a004389a9d9d3856859047e3346d7352dea889eed1b4aa5b4f0b3919294c71dfbfee9235133449d6f0c113efe18d43623b9311129f87a605ea77beb0c71e3780ce2692c247709f68753b79b0efd8029b8f757dca6152fccf5b0c156c24118a6ef77d08dbbc5315e982d8cf14c2c6f7cae7003732a1042a7eb4f2713870fad7c546d85c7063be751e1105da687010 (by decide +kernel) n (by omega) (by omega) (by omega)
  by_cases h1810 : n < 293263
  ·
    by_cases h905 : n < 244393
    ·
      by_cases h452 : n < 219931
      ·
        exact odds 392 208 195523 452 0x8c2a5a1c41b1dc3f356ee15682a80192ca417a308c48df5985be659806bf5383476cff381a8f62af297dcd53f9f99765d2ffb197a8663587a2d63e1a0371e06ded48938f303e9ebb90739a11ead72e6787d78fb20251ccd735bc6874a8f2e078d159cda924c24877e1b6a034b8f4088ba93734d7791985b72b416c2c21aded7f2f260757cf0497d0ef35c690c99b22bf28292bd4a699cd3215fd65c14b26f5c47e7d1fb7d122b4224695b8074851a4b33e4ebc4c67a1dfd1416b1ee17953ccb0179bd3415b47ae169d99d23a1a7a17d7d5556e252f63166db0a5011bd057dfc57fa8aebe89443711c15b3e11e94503684f358768d00140ae1386a00c8442886833c894e92c57e77a5f041ed7c62cbdb384f58a8768e03d1c3a9b423535e0b1ffd9385e3ceea71b16c44649275da344eb9b70ec9bf5ad2744d33833f32c9e6fcb12e073f66862eab4bdc7ab598adbec1e6566f4a4bd141816ae246c30a9599a06a23073f8794d1911af822e1feaf406204d8d99e542c2e6e7839da65073aed2089b5f04652130259885b5258b220336bc300752efd66ca680b63d4b1ab32e22a8a8f59aa610429f4528f1036bd4444b84c23ec7f271bc83723661d823649e798220f2c7511713b569a7b71647f93017ce8166e870df9933b75f68711765e074c2cfd34a05dac83f4a4e0f87736d64482381c20da4836d5736f1ab82e8abd0d0cf72c08c2f32a59181f5850f8c91c0971633ec107f8528db292037e6d0ba0c182698b7364fad3733ff69d884bfb677f39be5c2ef4f8818c4f212d80417ba6b2dbd3e0ae226a07b598eb17e99739c888b17b213d324cecd7ae59c3afa99f7d8217e84362036c4e7f109b91999a0734bcad05617a22fda9219e11ddf074caf437f283c9ae62a44ffea9005ebb19ff805e7beadd97259872647f37c919bfb76f9c38a4761b51bf3958cb956172abfae1fd74cd3a47228224b32d282ea8f14320ad1f9871fe526f527852d659da6a2b7b9fa8f1d00d8eb20fb64932ec9603bb47e9554a4735cddb909957185a8ca637e5d7a9687b9faa4395c95627bee1781de5f2c280c225b53c9340a2fc7a798dbd619d5112da1f3c1374772fd57efc9aaf35803024a55ea6f7117f3a2dfc3eed60504f175042a38bc1bd23df4b91bda9eb0c88a489dff159b06ca9b22aa0f000ffbb08df97a51dc7873e8dc2c9a6a467f30f86e4cbf1d257d637ed3a532e89712bd65126c4698371707a98540d0a10d082e71c6281829d0541d4898221563d43458faa7a731269707ae37dd347b6e71670154dc092436f7673d90f23fc038c029ee68194bb529e2baa412bbb76068c24b5c3c0964f9ad4b82b5b105d68c2aefc9dc15d417f8cab22eb0d1db20096d31d3f7b633a8c5ab026a36856c9d8a32f1027019473ba6ae78f1ceb1bfaf8f42924b9498491963485acc6dc1d15078c2a808f12ecd7b64ea2478276700a3e4c0cfe37f71ab45f7a5321d839e7319986eb9e33c91ebf7d839f2e75f605ae4cc11debd863e6ffe33fbae015451a17dc125cd9167e9a992fb2d82db195e2f8cb377b2d7fa655521205c7424b0b586eaaf8bf8b296f477919b1fc9f5f4c7e90de4695876e8fa55e95fc7e22024a1d71136edfb2bc52db532771b6967fd312547dd91107174e6beca01755a35ac270b22a0becd7fad822381934db739bff84583ad8f7a4ea120153a6e2a656e7d939ec450b72011a642a0f1ca1 (by decide +kernel) n (by omega) (by omega) (by omega)
      exact odds 410 213 219931 453 0x3c19256cc3c9c8855fe1365352c48db846e48b1b197454a22647c2bc626e9c89244488d2ad40c8710db4bc93cb57cef532a112dd74b45bb085f374881addc8a1ac3b7356cfc2962a1879bf7bdf0c7529d4d6575a6d1e80f74a6f7daff032365ae10d8bbea6ef68a8e26d65a8d9d2a49ee0c5c7ce44eb944ee2b218d3359be6e547dfaa9d11db7861cba871f8072c8f442227c822ed42b472d8403e59bed8d04c3672dad22a417d32c9bd416e65e87a464878bbde7ed125a094f718f9735007b43c4db0b9bba1aa49df00d7594d8f845c1753168e42828ea32c15ebfd2b7ab94529dea73cfe1fa60e9bb57a5c736231270a584770ffac4f771121305bbd5ba8a1495b35d9fdc6ac4ffad1e369aa12c3f5c33362276427e6821c15d1ea3e800d40ce8387bf77e5cfa087b4ea16ef0e027330862d0d6e7887f90a52b4bbafca8681193c6bbae4dafb7aa3526f41a7a5a44001c3c5c0a859a4e3fa862e5767f025301244f6dadef3770fbc270106a1e3e118815a2f6e866cd3bb7b420c903d0eaae88d9c5f57ab78f5403b4fac1f2274a5e46de8d6d3ed5a11664bb2259c4c5d656be52745259fa8e01ab5143940f6838f3b34b19089ca8eecb79f09adb035c40e41520b22842df671ad87cb48dc76af8e35ffb58a6bbd12fcb79deda48ba6f3b1de8e74561448e22f2bcd8b8d3e9c9d3e3efa103b0e2b72540f2b45280338d3d855d5078924eed1fd993967eedcafab0cba2271d868154f26590ec92d895d45a06b19b3502310759e6f4d48863d7cfe4de48e19da696140ff2550cc409467ff671722ab11a6f7dfe9ba2c841d1191f4c505d360a5ba3dd45b28efb1c9ecfdb6328f9cdcfe66c90638b1964966d0b8770273a3be27676804a0f6cb2b6884f697c880d95239a16d21bde46c327793b2c1132ddc9f0ff49aa127ff776ca641a7dad7a7ee2cfc1db5d62650c5e985d0de12ccce5328470e56a78a5b4d3c5dbcdd6cbecffdffd9f2c6a19616ca25bf9b48dd3931e8e28f3bff32c2d7e957169383a5cb1428e166db18a3f760d324b0e1b132afdf3d9ad362439ca0e28b174e7d7069fb94af5639f1721b7ac53d937ef21e36c643cc49f2606e69231ddc51b2e11e0042211d38d871a3a01537ff50f7f48cd67a683414b13bd9fdd054504237961db2d4ee6032a996988176f0af52a6d346b239131803a99fb56b0fb7d9b6b63fc704a5b30319f91a4b8153778e665df259286d55efa29d255ab681e6549d246a931afcb257049196178cd062f2fdacf4c7db8060b85b947593653c61d97995baab6d630311c62aaa3a06ee233930fdbfaf599fd5f44f1043f9e9ecf4ae6fa4f95dfc7b23ff63e889aef921b73ddb936a07ba80111c67e4d04cf28b98d20a27bd71009e89fbed1e7dd9d84fcccc673aabfd131d4774e58edca88ed7aa6b9a1b3976391189b9c158289715d91163b5b1d9e06ec6ebab3890165ffe2538df797540b38788695d79dda9b81e433b1ed1573bf1c15cf45b3efe009a2a6e2ebaedfe64bc0310212584b333b2588bf9bb7510682421faf18b799913335d8fb1123ae5cf28d703dc26b559a578dc5dd1bbf10ec332937e11395362587f8fd42bb0aa7ea99747b33cf17e09baafdf5b82b02f03674f9b53e9a688cc18b5131a449021bb9c1a5a9503e9d4756c59db402d68222d1e895c920a03fe912d512666b935546ee7c1a3a27bfaf80c10a3c7cca04cf390b6cf3a556e71e08fd1e1dd1015105f (by decide +kernel) n (by omega) (by omega) (by omega)
    by_cases h452 : n < 268801
    ·
      exact odds 430 224 244393 452 0x3b5f431d36d85c1115dcb6f6c85a308205ea114ab23aa2a88199e76a8b4372ec99fbe385a8f9db1c45192f3d8bcedddf16b09b66c024924d098faa1f7a0cfd38b064deaf5ad22078132c8091eabb364bd01922ae2f1af122d55fd6ed26d83a7eaa242c256645a7a9b86937b9e3c772e14fbdd54bb5765e495fa803d4d2f2b50946a1aa543d8b84308a07532dcd2f0a7c75b9310fc2fc18491961382d09e6983c266f8245c3dacef6d5576a284f09c6da0b58f2efbd0b95530e6d57cda4f3dc8c20e2a36db6bdb51d2aae24a22320161222f2656cbe80adcfc284b85c3035cb2aae4b803ed5bdc73b3e972b7f43578cd1fe3408dab197f605e92d8da9cd44a409014e0a429f16f48baf46fd025f21531b20b12070a4f256b954a0f972f3bf9f22a4a7ee1689828ba7779e6c17cdac222391f3b70816566cea547cdf36d5b55b8cf9f944ba54c212266a221cdc084c8d4150f5f34eaaaf5d620bbee6507f311351abf534f7c91514be1c0f2d17156c7fc85a602d02533d7228596e8a99545273325f20ceb946843e2ab2bc2ce932f3205b203773179cfe9b6cd078b44cb4674e0cbc2dda356f1bad02b008f689fba51e44eca46b6ae2432339c55403258591380a7d9e5a52b3a0988dcf1d2c2804a2029a58e9778696ba55176b05350624fe72f3ca4c810a93c88f984376eda20443b80e1fd029f071688cf2d78a4e11f49d9bca21992b88a8b83cf9d44916820ab04c8a11c138d0b0026326dd25f692c60e10d714c04c789623694d99263d837ea98ad81a8fd3df391726c4832f1781ba9d9e5256f8efe4f3be9567787a36bca7141a2160b9712fcf081e78dea68b26056690642cd6cd07542b99a58122ed3c77ba6cf4e2617fe7bc593b8ae9a73caa6187a0ddd4f83d6da115408617b796d418634f0a56363c85df710d5ec1a3126819240d2d29808598a6cc89301fde0e00d3b75ef7314e2348f74774fd21ed58180e23798859484c060e93da7e70fa8d793607ef567caa5be1021b9a0e950a6531a8d9c3e62966fb43192e1bfcf40f4126ad47c8bb6f075b909f4099956828dcbf620873a4709d3b338c2959839f7077584accdc30422ede4acd352d83aa4305c3be8afa1bcce4c4427d23565db4a79b8e7c7b9cdeb33fbc9b4fbda485fdde72d3f07aa69c6a2484b101fb89ef89a978c30be9b1957b140c555be056a7ae1a3a3943d0b507f67081165b39aea493a1edbbd203e4341a2b992e80c94daa9c3b4af408dcbbe18e834919c22a5fad59ad49cd945b45a32b28a4a9c136e35fcfde462d45ef9a40835fb779d915bc766c4183f3ea625ff0385a42c3dfa62e93b8cf0f36064ef367b24d61853ee26c8ff1fcf08928e2d693a91512ee928d28818e4eed835b0d859190f762ba58723bd36f562903784354916b038af2e5a7d8d2c87f3fefe8223d14230cd77f529c2a977571c945e546925c8d425be67363b237d277c77a46566c6b35d24089ca6771fd3f0600e4c7e06693be18e0383b472ca3cb3068c48f11d0b681ace0f349fd0f6a33173b23dc01899b54f39ff484843b4e3efdfd6d8030cb4345e7343b91fba019fcca4eb8ee65c5dd8dfb6dd0d6d5c17ddd50b49c947c28b8311a63599abe29a4c15ce49d5ed6ca4fc437cb232b97e2c75cbc8dcec41576017a88cc73aa5bbaf5178aa2b9a4582c987db64045a19efdcfb1ca4e36835036addfc6d6e5ec89915c97d66231b5a6b270cc518bec3df3cf7926ebe223d074d6c (by decide +kernel) n (by omega) (by omega) (by omega)
    exact odds 446 231 268801 453 0x4684592c9791614f89d44109ad17d810f049dca3dd159cb07f516b96f5e4cc7ed84cbbaeb2bc08099e3aaae7db67dafe2fe3a6ba44e8834792f4ae9a1c403be7a6523e8c15f48a4c1c36e5e3c5cf73fe49fec102290eab77734addd18ad3a6dd9df143b97791dd319a4212319084ecc1b0f2d43212be8254af051911ecf6aa817dd3ff7b1d271d1d609359cc2a8adfa0fe094cfd264223f010542e234d44b6566d4e0ae9f6b7174acf21f64a6a1d18e9fd639fe3eaba09f82e12c52baea9690000be011f5d291d458dd68516a8ce7b6cee6fb04696cc89916c33027b0079c7edeba3b42e63808030097c6de092c8bc4b44652e6136e75ee660a669ad1c874c6817452b114a652f5389602cd58d077f2cf91984f942e89325484d46bf4e70ab977411b6d06b9b07388b01c74dadade8d7f02f3f633e0f9c800aaec4242109e91423ad23482cc6be780b87e98ed964e6b32082f956a669206eb96f5a2e4e844de7705192a687a1492fdb9ce02b0c2483a1b9df5f79c7c3c89d47e665e14ea951ab0bb28de859ac42de89dda7a83e24e7b3abcedb6ca4cdcbf3c963b4ab029598ba8649b6d5e8ffdb1d6f3c9232f8fec0643fc1f9288a7cd7f6843bf38bbad6e91383abebbd99bdb690aaf60a29caa94dbb826caf2a0bb195c633cfb06c40b28d804b39eb4ff197d754050854af0ff3d2df77e15908f9f338704e86968124a5ce09d36a3a02f091897bdbfd30431c4417bcfadab187325b54e2e4423d43eefd073b6119cc6c9b4d35e9a90b753b03e9fac705c3c109b53405e14c017fba470a9895ff1f5951b6306ae87a235323a1d33a5a87e7391e18c7331d1edacff69ac41c674117db3359ad52f45e2603596f5d0b3eb534bc89e27b42403b43e354dbdeb2d599d864f7db7c203ed409bcceb0b10a3bbbf4900750a9a51dfcf788c8a5c87bddb48d9a39ade7d42b7aab77e39cee6a904210a4db96ab6189efbe89973aeb01bf9409f13d0834dc02f119bb5fe6b6dbac3c6ab8363b898a50a3b7ee48797e66748606b39da80066859f5a18af5fdba9365c197f4f0fc92e78082ae5e65dadd41482784f3819c25eb354d31f469fa1d42550004d80dfce0e7cd9a35adcd03e3a1808c336987881dfa008dffd69a86901ab47cfdca0bd819be94ae87475e16f6f71a9784be9a6659c79ab33b2c0fcb1d0ce0588eb7cb3aad3c44318bbd6b9e7e798a1fe9ba46d629e7f223cbd5c799dc9ab5416eab8c96879b56b9cbc411604cfddf4162329fe4b474902ac6d7436bad8babc90fd1f7c96b44a38517a26163c63fbdcb16596385e839e4011db94a5f427a31f018bce9e0af40fb4067a0afb5fb198ac800891b43182edf1110bf39da27e1e20cbd9cfc61eb7dbff27a664900789f07ab13b95e4c72ff41a348559b3b8e953042498bb153fcdfea15c7abcd7c20a08fe074cc444f47af69d3f88e8ff7d7cee0205c87ae66ddb10c19eb03fb459a0db614c1002e2cecb3f2bd189a3a08d7d3896133d8cbfbe8639659497bc51f0ef4d28aa6d5a970ba2a8f41608932e55c0c1132115a82d757572022158706d98a16904b8d2ef2fa967382d52323bd29143c338140fa0ad40398946626f64d37520ddcc7ea72cde32f4df139c22f937580a4564588b0ce3e7729562ee0d008abfa113a4426ed25d53fab92f0073c2fddca757e41d53622b892d46e4146c702e1b91e59a6393e1481ba1b7dc78c3873c210dab41dc1d1a150e17a36696610f3ca8111c809bbb0c00c8264 (by decide +kernel) n (by omega) (by omega) (by omega)
  by_cases h905 : n < 342133
  ·
    by_cases h452 : n < 317671
    ·
      exact odds 469 240 293263 452 0xb0744ecf8d7a3250a46f14c7f661bc8a9d701aaffc99de09aab3898a91690bf00e53d6c4fabbac7c10182fafd9a9142c732a8420248dddb3dc1639bf94f0823e246ceb1f85ce0f4575b23bc18a39ad50b53507902da2a8b547f870b89cc9109fa66769f9ad9bc936bb5d4f3241c63d9a7dedd4ee1d45a597109ce3cef99f844f4833ab983a5b9c9755efbec00c6663e4ddba2668330f3fd275a03dc6d27d2be0cbb9a9ecfad1d1584830b82ac5ddbd46959aa2748edf78d07e0bb8ae397363174eb87e0e5b2702fd3efb32f0b4e319f768c4dfaa31c30c3ec32d097c35470c1a59ac8b1a806dfa4c54b13b4801c2314cbcb3d7d22cd89cb418cd597e7576061d608c10cb661b64a195e863ea2c0cd1f301eaac0e29e2a947715fd0334056027d13570d191d70447cef0487f68bb03a804c0d03750822e78023716630183aa472c8107bb25e4945941eee9cce72594901ab7fb441902c8bb90df04398735d1755f0b1c248e3a2a5dc4fe75d5be0fab752ddd18702639bfc8685915d8f9a0b9a96f4e47962ecfeb6c52ff3ae8917ffcce7bbf4a2c3f4fd35a1ed386ea3ad50e3f9f5cf8b0b6bb9a21fc4ac63f5d278ca9706784ff35066661aee432e818081d890cb414abb6d6d4f68c0cccf969d2661a5d3a89967dde481a770ff12a53045e045d20889f757a6bab7c05e4be5048c35e8c694d72d47914ea2c3977b85d7a05cb00856248efe96a83ce48e36c6e5e4eeb65201676d4879cb620487dd97925b19405ac85dee597c6aec5eb1d258e752b61975818cc6ba4b744dd053dd30892d664fc247f7f0baf5f6dc1fa81cffce16fa5b4c617c33d109d786ad8c328b9d098fa31f274407d1a33805cff93c3b96ac3d455352d170c02d75d8e0163c8fd5aa986e53d0090797bf0cea69391113baef47b70c6684b34ac7fb6870169a409555f575c0eb287695d2477ce2387ef7e671079051453409c21152440d81a85ec19d5591878417c224426ee54d0731d4874101849d62822acc3255b879e1f27191363c19aeb81898ad56e636776e96908dc601a67bbc1b064fab794caecf6228c7e7dcd45db6768c8a988503c75fdd68742561db446a932d39ca9c35c2f2958490a0d0bdf91c5567debb958e88da8901c471a24e552d185534d1f933f496eedaa8f92ec490cf91296927353a234a4af249ffa1827526c0959ccb441302fedea1bc596364bec73be6963b4e87383f02a3cd698847671dc4d7849a16e44474c872c206f041e67869885fdd6e3fb93dd673bba711a254e5266252d02efd746d4866441fa41e054c62be485519888ba6144106468a4483a06509cf2dcee1f96f90d45b76811409d5663f1491953028e7a778481eeade5f595b31a42e716ec6a419e5b1806e45d92df52e43b7cac8296a159591a2308528d8362ad5452d4348fcd1d3622d4cf7d952a76e52013d95d90389dadd0d3c4947fae53e239bf74238df9a97e32f30b9cf9751a8fc263a6805a444c161d46c26ab901f71f8883f06f96d2cace4b76a588d4fb685ba2656572d86d8cdddc4d6a89894ccb0c53b0658fb40f06293f2b6c17f3635cca2f5a5805d42aa879e626bad32374c2153b2b033036818a2e8557dd22b1c9b17c40e85838d832c4f10cb0d056c60435c7403d8167edd56b9819b354378164831c4bc096b0fba057071840063c4e7aaaf15587f790d04b7fcac5c10126db19e49f9842e377a1ffc5fd8db8e02b7846adbc4ab0281b8bbe34cc13bff90d2ba1ff74ec92340c111761b (by decide +kernel) n (by omega) (by omega) (by omega)
    exact odds 484 251 317671 453 0x8c9767e2ccc717a082890c62d8494594dc0f3b2dd6876201a11fe937b3ffa8f52e0ea368b1c026573f661d996acd24d8f726fa945aac97f0a73be5f0411f84ff040a22c2dd08c7ba85c89f737faba34a58b339c7a3894e797ef0518d4a6edeb49130fd214357a2619bb3a1a5387d6bc4a1d8648ef47e13cd34575a71c4935dab8caeb16d37318700967d8211b08dbb021aa4eb9385b93b02e414d4738cc83742fba182ff350a8ec9c02d177eba0c01106b231b7965cc0b101a18e2dbe775ac830c9fddc47f30abfbe53ccfc84602e5f5d105805210cf96abee140f3f71eb5ec00f39e19a47a55b7c1090ff25c1e623d0f23e980d01aa598739a8888a88f7956b43c51da934ccdd1870218e7568534f1cb0f9c20469ee4cea2d406c3fc05bd49ec88625f08b00338dba88eea82c5cef5c89e5b0fcd7de211cbb3f4a2ef18ff9dcc6c6d3ca7486346053f3a1e04997315e0067e4e9d865b7d9f3e47744057d4feb730129eff512f8563f60999bc764e1a220eb1387f98485b8eb61b33828f240314df0fede0b9b3b1fa0ca7d956893458079dd65626f6360d3b41a0e39391a3e1140f814d2243b6953d9babdcd9030e4bb3f3483c2c3dba82e9203a9d1d20f4875a42da4a228231d5053fca5b6420d47808efe1e4dc84ec2bc0043d2baf1ebc0a094c5172221de6903bdc24dba222911075aabfd97fe8d6e21af69c8c9657ba63d017d0654e476ee20a335fbafb8c862d0736eea8f76fa2536638166133f5ce64478b094a80ca6224b97c8ff2b1ba26d6f32fbe161c29b98fe7d4fdcc2d18ae06970f4fffca59e62dc0e5a8c00eb03d676bdaec6aca41831e84047facbd6a8618b967bdac91b89ac4d8092aefa749ad9625a3072a10361fea69cacf1cfc5b4fd6859d514f0830602f6b3c73d05b9ca8b580df0ea24ac5a5815c2ca407c8af315dfcca79e2691ed90bd17a229ba0da85d4ea9a435c3473a58194ee9f6228cdaa0e32b2015ca28745e7bc9bf6a0582dcb8cae79b7e7694b1a05a67e8fabd3ea248ef8dd876742e73ed85f4377bd955c4fbbffdc783ae235aafba7e9b43807b59db8a2801082d1aaa9a5e46388a17f452d83174c4f835ed9a218c8ec4f1805cb80f672282dcecec926bcf023f5b04ca870a79fc6be7d7b0100097b2860254a12a811d452a989696412d2ca4b757d4cc761e7e4d658ab52ccfe0744b7634ffde4cf1a1a27dd855424eb7403dcb24408d41c6b26342bf976a343fa5ab3389640c96e53406f8e790bee58c1d818bbaf1ee2009bdc17fe1567bc1b7d37743a377c13e25851e1d22c0ef686d1f1f5e26dab53a9919adaf8850eea54afb2b490010efe949979f7893a0568f8e79cc55cd3d6cb5cea7e2cea124db85f353872dc5f09b8870a6ad2ddef28522180847dcb72049c4769aa58c8b99a4e767c4ec015d12c0cfd5b8eb1e246017808392f7fee2ffe00cff211820df99867964f74d08937e98896fe6d9d868a945ee0a1752dcaa02915a3b293f74343b3ebe5debf240ad34fa75056736abd6fed5b73ad891a238bdc4c3b8360285edc9974a643e91f8fa2951400dd1dc0bc9b6b4bc76c8e3ae3447b5cdcf59efbc42a751cbd2d8ca6e3b580c8e6fc239cf67742c8a49a31dedf6e8afab1eeab5a7d26df48768f5fe1e20af6d81ecb36ef3ed5b0fff01dcfb58ae4abfa8f80eaba8bb2b038d6a03a53c09d3a3d660d02684b6656d911d4196796b1e4f47d9f084df8d76d199a29c76f4af1b67f6295ae2b96e8cc3de64871b53903d024fa047813513f2cf (by decide +kernel) n (by omega) (by omega) (by omega)
  by_cases h452 : n < 366541
  ·
    exact odds 502 256 342133 452 0x821bbc0626776d39af3d43cfb851c239cf6f71ba86ccaa58bfe472255986000222936e565a29debad2a78f983cf67dc5128cfbbe7e3248a233488edfa2ea38fd80d5eaaf973ee0e9ed276f37507b04942cf8ccc05dc83e1e5cc54110c42c704e3698fbe6eaf65d8e67dda31f47ebb56905dbd8d4292e0db4fcbfd01f1f9bf020cb5874fdf20c4caa7488eb43286b0d4f01b8fa9a9cc6ad88f312e63eeee6a594a7ba51546ec390cca7b5a2b9ab881392d933768f4e6b77a59af573f07121dafd2e37342fb2293f2c7594a29709149388455d0f5c61f100a10c9bda62d5f491a431868538d6fced5d37aec1a685864d720e6da6f97517327f4da6d20f40c80481bed596b9c7f954101412d4fc5c985d71880223f6a0276cd25d359c4203850e4d316e35dcb74e61d1f29b7134361066c57c9ce279f8035dfbf4d5e4df62fc3095fc6fe5b5ed72820204799abd2d3eedd9a4924f1cc5df5e800fc60b472b5714f7b9cfcedcf3dec5dcea618996db7ce488a136d27af69aa53e9f81c7c4c7600e9db0c308d9bb8877a049ec208ddebde571a5c2d8ae730f88f2cc5da891e26328f6061ab2975d64c9961e71163b0596069402de47411bbeca80b433efd4f222a6a97442a4e7357a4d3d2abd74437f8f27f8a8d268622d9cf6f69907feeb45d84aaf441c9116a03d9c137c59f37ccc6df5e712c346f56818e3ae66c1399f6f0a689744264e803f639d9489b2876edda7b4ae1f9a9f33fb88ba49965024234c967b42bdc7bb7ccf2a8151d4c1ab56f93b09147791351ce5f4efe4ae283c98e4faebf586a48e4e985e9f967c4d31aab02443604282f8fabf18bc86edc0729f1744738c9f38e3d4908bc06d52dc9712f89f73307c8b07fa5d8956bbdb06dd86264081336adb81b604813849eb39e929b68aa3c619039d78a6acb6792bcd10ba38254f62b8ae1d6517880fc900307805d507fad28f971fc68234e3d7cd88e2a2a6136c352f330f31987b807b3682873655ba0a91f5aff65b5343497b5e8f599bd2de19d9855d56d694fe547b2f5dbc975514ca866469432cf1b24b41edf18c0f71ce560f048b23872e92ec633e8e5c4651d1e9b87bf066a4e7e18ad7d6b13b2f2a106dc5cd0bbf5b6db90b86db2d8df93dddf03e165b45da82bf8ab336c0759e4e5951b7f354f0edc901882c7f89aa63acfb7601ca61d7a951e5b7e22950d397892283bbca58ebce2f29cdce1d805d81330e9b171f93fab2e8c2962fd1c681201e1a453f21613479a621968aebf435b2cff2e90a374f8c066832730507427db5b165c8f71fb21c7ec93c990da1e9addcc53a65c2c4592208f6d9dd3e849ac04e0613c8fcbdbc5340476b4b40a2f8b5059584b2f86a45cce273974038f4beaa53bb490a65805f67bb042e16deec7cd086b2162b6bce9060257096d1ebb8e53845137cf51bd47a804c812b6ada71520208a55c43da2aca424c8d2617330850ba23ab2cfbf8baf2557f0a601ab64970f9cb9d7590d3bf8a9016e3131be529e1aafce9cd16b1758a30fa28a1a1067db4101cb807d08faef898719dab9b81eac8797ca0ad30452d0de0d663d8cffade5c1d638aa2ff55ed51d30bc678d2d151f8d4dd602251fe4fbf3fb65d2feb3c180b316a0c2565e3a0c340e022d2b4670460aa9163bf50420a07190002c22d1c8f60573bf7761505946f291ded43751a345c9fafda101a72aaa0b14f6f5708e0e670fc92ab729c318e437160932ffe44e94cce29b39a0cca853c32f6dfabd8f847bd2e7dd2d9f5c5627908444c087c (by decide +kernel) n (by omega) (by omega) (by omega)
  exact odds 518 268 366541 453 0x3ab3c7e7471764a6c2a4880e745ff600629924ede27cdfbe2832404b5c28e2ab19ad69e131636beab134d8a8e9b6fce7d16d9cda8b3ae3a29872ec86c524d828b00be00e56927afbb5db154a165661532f8d0211061b2982f38aabed4a21b06f0f0060759b1fcdac232ca97df35f9f477c95c7772dec1d9b9466663c2c31aeecbee2d74f097f9aa999469a2948ac4be480f719ced624e6f21ca658094e71122be2354868e9a714141e5a703ccb1eb535bd7a02448a571302844f38a3e12a144a0ed0374dae32657cfae2ff8003783c147fdafa34c936f4e5148aa4fb710132770070a84e9119c7aba74d2605c66a2d32d7508b56ba4662f81fd0dbe6962ef2df2c0cd410ff986f06bc068ee732be410057ce1c0aead36afc0b8c5f24d2d6dc884ba1ad47845cafe6ad6c069b50ba5a267326c3fd809fe91c1add865eb195240c309204fe33e83fb28b65f98935aac923dcdf9f54fcb14b25c6da31180f7b8f0ef3db80b27ba2d4d7cad9f390675b5fe6026693ddc28f4d625f4478aeda9af9d9b171b9a1a66032d18eaacfdcd6bde986fc6531962b4f97be02f2ada5e2c2779cf6941bbf8b3cac0eec82e79cb2af5dd93b5fbc658e4e30e5b007f6648fe1ff6f3ea6d02a1206af80f1fd65760663b06ab51660241cb6385afb7357cb9584edfcbc997f914c8a5e5601a0995925edebfa0c88b639b97bf35d35e6c6ee2ebfe608111b8cd4b9150d211e88174aa5bf81edec646b342e6ceac075a56fa1a98f5c09d05b33af8530b4a01d685854e59b0f70b076840ca337cd31a422dd1cfd69fe9399bfe21c23c45680851dce1f5457e014ff3f5235aedba81ef8cac3d0f8f6040c422dfaff45e18da873b469bdc844647a2412d3bddef993b94dcfae868f9187b9390f0b9f7a579d16b07880dfa877cc1025f7be48dd8bf39ed6181c2afa516cd998e0857b977aa09689f526755848b24aaae75da27a3985be903beda4dcee474e033d02c55e801901f95892b296445f7937c9cf99d5ddbf750e261d131a94a662d51e7e9ebd56451c90cced25da6743a02d4eb49351b24ca4ed9a5153dc701d772cc5804654dfe1154ffb47dc835728674ffa0ee1e1f6b8a1832683541e235e76918ca4276ad2383d13759e330c0fd7020f92dd34c0e73d7348cef49d38a6a7a4c39d514eeb4bf9a7d4bd2f13877b0ca001d1c74181f557c209554784d671e31f542c5d45be53d5843bc02a7c18ed468fa25bd18f44310426f88d36599b1859859f7729e286d69ffedb71405de5e38a98be3a274227b6e5d0b087581a23a00db996fe03996623bc395c9d382ff859d27eb1da5831b99c1ca94e9c5b2b2f133dcdff77076e17cd88acf48ce9b0f2150067800bf1a7d9934735e7838adff24205e6d4c7d0f858b5d9e4e171e07394c466101fa0e2e2c11331abaada130a7bb70d664b443291c164f28791a8651f96734ee0bbe58ded1a4f14d2e41f2ff8259b928161051f58c0721cc0e50a86965a32c0e42a0869818c3a549e4b4eda7fe5a6f495e7452db5db6293be419c68c31d71b4c389a9bdd3b9c1545ebba18b436249f389d8a2c8c582128278bc742bd22afef4e4de69d6af36bd7423841d8e74761238936cace592b783f0b9f7b99cfb24395b080bcddbe8bad8aee2ddfa35a029fddeba95e44c58f196f2a0c9a86ac4e733b19718dd6efb5c2d86309585a99a4b55d0655ecf5f5551163c6244bfb7aba9754ac40991a43970034a409c1017697161e9a3d9290e70ec5aa65f9484defea246478e4382701e8517e6b7687f660462656989 (by decide +kernel) n (by omega) (by omega) (by omega)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
theorem odd1 (n : ℕ) (hl : 1 ≤ n) (hu : n < 839523) (hd : 54 ∣ n-1) : Sol n := by
  by_cases h7773 : n < 419743
  ·
    by_cases h3886 : n < 209845
    ·
      by_cases h1943 : n < 104923
      ·
        by_cases h971 : n < 52435
        ·
          by_cases h485 : n < 26191
          ·
            by_cases h242 : n < 13069
            ·
              exact odds 97 61 1 242 0x2fc221aefb25b6407414b83eb8d93dec653a8fbf318a1761226734aaf6ee6e14b2b07832716d208f1ee246d77a4db6c4cdc05bfa9c88e4dbf5eb20947068b0614c2db079a314ef67c1434b284b8907d293f790221e0729e92a1d215086e64eeac400854fd8050cc23b58a65a1359b69c54ad071836bf12515bd7e0ac658093b9199d8b993b21d406ce908291ff541ccbe061b0799600b1de02792aefcb1548734c89f3ad99281aff649bc823d6115bf6f4d9da548ec797c1441230d6ac9b5abb4fb1be3b51ba4e1677f28400025348188b33d355885c22054255b984e01a2af7d6a721125bab9f7e7abeed504dc2f69c885716962731813312eb3f46a21f12893a790ae65ff11499cf88b9203749f7dc723800dbbfc11ca586109f026764ef3c0b3a55635f1cc67721e8cb8351fe562657bcd90c41dc57c1fd1431a9c3aa46445bb791745ab7130697a53e535185be5bc7337c03a3d11733ca1b86a5c5cd6c5f7be4800225ebe8d563c1d91240849f605dcc2ab0e09fcbe638d189dadaef37373d071a28406d7174f79ab27082bde5bb293ca21a6a642ac2b171c95e584ce662df8dfb49ea02847b4e08d0f08e8ac4c093ca61ac8104d9563bb383dbecc49d2894b061d55f6d1a2947d836a5a1339df595d2ca95c3e4c2bf96cd2269d6b860d1097ad719a9a36cf86823b48dc9a4201d036429aca01f6bbee51875a5defbedce0ed0d452daceb70adffdc65a4b5df325d74d698a04a3153a0efed72397ec5158de86 (by decide +kernel) n (by omega) (by omega) (by omega)
            exact odds 139 82 13069 243 0x2cedf1aa11e6a099343a235e629038eac89d8914af4d0299dd036f5a31f07c8aaa9aabbbe201cac759862a664f61c1f67bf774d31319c643658f64f49c3f78baee7abeabd6d5ea84b7f303495aed52c967afe22adf460f0047c944aeb65bca10cc7ff4c1adee0995fdf7772d13fe4f5c3b6e758cb3a05f4af5c451d7fb2d6dcca7566f8f598cc747617308229f0ed1093c69ab3ddfc19fe725209439564516673cd6c63736fa3a95f35f5e41b1df0a1f3298a6b535c1fc149f15d052dac2752948945d349a74861a01be5c6a663deeb85410b2e4f3d2c25b3c798395d950ad1abb7aa129d5526da0cb77d7a0261790fd8aa9c79cb47055be2a5e77d695f771a199ac085b9a7244750804af5ef5541342e44a3a14212cc44c2cb3c79dad3d7126ecfb79b4e595332286234e6fe1713402aefa91dca853cbb97e95c9a0887a8f4d2eb3a622883fcfdd2e343f63112b471b48d6b0afd04bcca3e1331e95b718583ed54e062ba5d24cd2cd6c4f405870d39e61ca694e7dccf30fe73583b26f4c2a58c06d01e3ee4d4f8cf7cc0f652d82a695672729a00877f2fec1e7b38c8b1bd69d7f86e472d38e43d1f158492ce412e7315906e4f7a695d279c38505041844498cbaa564bee525c7a9766fc55e5e0f748721558cfbbc26bf1e0da0b76951a74a2bf4dc8d1b27d99a18401a9f87fac3da59ad75a09a5a716fc8668f82a16d5a7fa837bd142089f3d5f75a637719536a2abdc51aa4c288a338dbef2e41e2dba7334b59c869382b6d60f922ba6bfd472027fc7bf999a9fbcd54a995438bd70513678ce3 (by decide +kernel) n (by omega) (by omega) (by omega)
          by_cases h243 : n < 39313
          ·
            exact odds 169 91 26191 243 0x35cf4b53f62eec8dc1bf57f51aca25f8a9b81762986ca82bf579126dbc33a564b6669471b35c0e645836429085d44aa0f0b009b2693ada2d25cf386e63892371aad9dc7e7ed9926b8807849fd1c0cff03e7505c4049e335d5e09eafa7bf32306dea5e8c99a05c7d8db95ade32f31c9d821a51fb1874307fbc386b39d81f27729e009fdaa4b8f3e4a9b9f32ac1483978e225a7f09f76836b726c3b05ca097c99f6e24a76902fa00bf717535d415b6339989c38591c7f5fb21728fe728c7c78968555765dc21315302ba0d27595c3e5492cf8524650d585456e24fa3df94fbe61338077fa72e110ab11d500ab2953187eda083b8a7ccc58401dcfba617be2a53b00db5c2327afcf79a63ab1ee609e2bada63df874d6a9af1d28795597215189de60b304461b5869ce570d3ccae1ea2ec3ad538e5651fe0aab30cfeffc7ebfc0ac52f8acf37888a708c1c432f6c25da477c43496afcc90bb8b7bc6b35658da06a98ae2b6891857804516702a83b87b5cfecdb099a01a6fa8dd1b933fb99f4f2931e600e71412b6866990cefcf87688d57baecd36b46ce531f74943a6247eb705763b954987e90776a43e3c1bd1b0ac1204af14e37c156bdbedf171bdc820f5416ccb1b4b8293900ee39d21ac4edd80eb6fe159e926fa9184cf02550f269ccb2ab6c0855d69c82b58b3b3fb4d826c6f980636f676e893477e7d2cf278c77237589019c2d85aa2bd620156762161c041b22e2d2d8b7ec55cfe3b0ab973d1250849039dafb1ffaee52f2af85ede583a3dcc78304df29561b3578f3ff5b64f1cb6a32c66e8fecb9ab362034607af0869f09 (by decide +kernel) n (by omega) (by omega) (by omega)
          exact odds 193 110 39313 243 0x19c3771b7db299cb831f25274862f394a53ed6bd5dc29562869a5f557d07d1ed147e080ed9319019d704cebbdd1cff54eaba5157998e11c903541bb52b44f6d502deb2b36c9aaffdee46f1ead2479d9f6356824497461a213a39af23a91e92160a00346582a63aa9366623aef5b40dfb48fdc90b1ecaa24f828699bfd9c36cda385dae7b2acd4c090ac575a017f28919eb2e46bf94fc3ca526c44a7a453a645fe615157624669acdd8cf72ab061af8e46ea23a35c6165bbdeb553a5efe994b181fb4c10a5fcae72b2f003947d38fbae0729c9119ee634b96cb8208fa231e8d68e47456db3ebc20b64dd5b7a9fd2e5bb895e5868dc7cd64604b54bb177dc9c3747389971b9c6f306b5a2d5e9664adaf5795f640f0477df134de303bb5400bb1b63b6e40da38377739dc4de454a5d31d433923c51d8ef5be229f266050587821730132a4b55a8eb958801acad4a60964edbd704ace63bfd6be4b7288992ddc0c6c7a57817d57c41322fa027ff74c564352d9ee52c68972bfb3dd8a10154a9b9b000c73ca5b079dd935f86d04ed7d068b29fddd9ac27c0ff580500caa3a8184351a986eeb281c1062a0c593d647c6456fdd2f9ad09159fcc8390c3baa4903a229742a42a841019964c1038a91b7e03e58d375af2df58da99cb9ffc912af21cb759751e5209bcdff9da333256be5e912c3f9d14edf87993b302065dbad456fd6f863a9e197f02218c5994ecd0a52b289b421a2d0df351e4c21c1b430e0d105e31080f51c1f02c750ca5f5f03df970a2025475577f86cbf2127589cf889d698b891b477f8a724475a61f9b35bc421adcfcc69e8dee90719d436c650181792 (by decide +kernel) n (by omega) (by omega) (by omega)
        by_cases h486 : n < 78679
        ·
          by_cases h243 : n < 65557
          ·
            exact odds 214 118 52435 243 0x12529a3eeb6bd774e030595adb3a45d23ff6678d0bf1b1fd14389f4b026ba134d9ad71ae0328245a97cd204278dd8c9f8198e40931dd013403869ac395f4b8eb6cc617310dcb986067f2865ab2f4089297543d04c91c88dd200d2fbf210167dd68a061a638cc228156ee616fa6a6adcc5f4893928a1b8b7b3707403ad5da4e537c817a1fa66bfc0d9554ca0fd086048a927315026f65eed6bbd1fb4bffe323ad53ca9f745c2d22e3bb799e03816a8f6b548f31213839d017a560f60e11816aced7e39f2b1a6607c9bcd50ba8957c6fa3bd3f5a46556c21d860f1cd667e98b85be60b3b73788454026487d44100bb1dcf341755a3beac09cd0a0a4514becf6031ddc46ba0e37b2be8268712a87aa2adf7382f00fc2409e3893efd410a90a14d191f7e3d31c4ad8667f88773380e68ddd3bb45a7f9e340d057c0c55509be4e923c4351e8cf2e8654135cb09978dd76b64c476d25d540955a697a62be487b65b3415ff2e1cb4030b927fa11af124dbf516db84b86c42022ef1194d30d3ce4dbc5606355c30e936d54e94d7e97e80155d99c87b8a5c2f814df059cf9cc96db75fec72bf7e0915b65b31449f52e422d53b99d28c86e357e7d9fd0a8173f217e1cea667db53600779411b520abfcc9d7c3603f0a4bee189659d43103eab491e33ebe48a597c5cf425e5008b3db57c93133dd96e4fb1e4ae10cf99a981a2d21eac221d4164efbba4f2c63eda42e1f45071a8ea4328cbe8923cada9bf2e6d88159451b641e63846e03f7d73d00638d91988c3903d39fcddffde1bfbb0a4ce4f1a32631806e535d498e93ade334ca4b37440952195b08db74d7c3a9e96281a158f83e8aca122c41c5 (by decide +kernel) n (by omega) (by omega) (by omega)
          exact odds 236 126 65557 243 0x28cf5dd025e2d795edd445839a1cdc67a2c1186ced72e1e6dab43c1935a7029b888402178cf2f77c7ed6530d3fc7c650971569773983937dd66ee561a5e20b56752ea6aff90b1e3a66a93a87eb7acb0fffd15efc0887a1be635bdb6468a333e4f3af829a91995e21a2611b766f5ad9f2ced0b38e71081324e6c0aa16dbe3eb3638547f249d98cf470879fa6666641b53a4388fc1471092cca2dea1ab9b5d19a3346598ddfd019079fa0f8b525bbe2897d36d4b2ebe567c77b1a0383b1c69c92784479ad09c74a9e7e8388465f5fc30bb6e386ed1cbea782944c7459a013610a0f13723ad9d3685afec74bd6d8b27ddca2df0e345b1612bea9628d2713886063274ac085af341eabab514f2cb46cd5c7165b4476cc3c96e3169aed6a768fd4190c4b815ff4b81af612459927c9bdef8e7bd5c4c11e9e2dd3eaa327c06482ff400e14e9d131b449e5fa93ef74189735035838067cb7db5dca040aa0cff88ae12dbb19f5c49f2eb30412f9b91034f3cef871162f9701a45649236b745f4f49006cfe9a3b81822fa2c9b77c6a0243cefe75700cacc54903bfe2f40d8e617be6eab10f780290d9c128634ccffa2cdb81805ea93f5e83559cc0c016935fd0b4f5d8c17f24fd845a635cff6e9d07b86d17546428c0b59b8257461389bc34e41ee676e83a36d967c028e0f8a20325174b82a391eb5e3f2f186f1b8be44136a9c9dc65fb2837150f698c5b5a257bac1674a26d58e45a407e2e80892f07774b973f080931abc20903de5faa8aaade638f8bee599713827523d514885ed32fe08d3738af2e76d36adfe5b4761fdf91f6fcba75af637c5e86b29277bb4365b8d80c5c43518ee2113d5051589da143d0a50 (by decide +kernel) n (by omega) (by omega) (by omega)
        by_cases h243 : n < 91801
        ·
          exact odds 254 139 78679 243 0x3120ced54813502f77830a244bbd3fc7ffa006eb51e49fd704ef43283572137cb02bf5c6437f5be2f6fd122485b611c2649926a099e181cd313bcbc93aeb6dfeff12d52821625013be441070e83737576a67be70eb948b151cacff59ce7ff570381cea5bd3b1f469851c9f54b84225c42bfb18979b93eb6cf1db8472bec748dfd891211eceed6e8c6a449ff2e50c471d966b6f82cf3549925f2c605a8bfa06dab4047e5a5f2488f68ebda6c9f7b12fe1098247bfc782a0e9d9188031f6f9a240151fa32e43b3ca7ab2e4b12b71fbfbb5142b21285f1dea489c8d7af09d8f1efd8843f9a0fb1226c7610dfc57c4a95221914116ef0346377292dd8583a730a7b29f07694555e0ebfc418840bd45028877361b26b63dd3e7867e55ba6db20b5c786fab9a3973762abdb05d0783be3c4995a2aac7abcb0eb7fdb7e56c049a24e375d49ceed7c60e5265e6fe161276563605906dfa82b68721bc7e1a664ce4f5d4bf8701dcbca147c6ba0a49172853fa58c3eaa0b320e88b5efa082c1c0b9e1771acbe21b4ac19b493268d28be479c3f1d1104489764bb221b8616be9e7222918a2ad06100b8423b3f831aca628cc5164b1d1d7b37da797c9727af4f0b83f959c92903470c30618aca150292f96bbfd55ffff431bc392bb8753fad79240aae5feb9d3f4508fd4df321381096923bdff7efd2ef6a68e48ceffb74b5410b1ee426fcd52673f3f7b9029e1da013accdb1b5c7434c415de81ecc874de1f59b82507f0c345b27ae5e6313d07cc6436b358aabd26c19585bf6bb40c7583e2a6952c2dff15a9d80c981e8dda90f5b64a17069db39e935afe032de0137e68ac51152831a3c56387a2d3d95cb68391f919a579e8722740adb1 (by decide +kernel) n (by omega) (by omega) (by omega)
        exact odds 269 145 91801 243 0x117e9e052029b25dbbacfc2f453e168281280aa6efa3bf6205aed155f5334c6e16055b6526e212b9b23fa71ced15cade22a15896d20b7221a19173e25d4f6b21b54a2433d5ebf0babe424d9cd8a4eb33768e2f8ec87064295e48d228b6638cb715a6e3797c0a8f4adadaa515dd82a250a59af9a5d38a570c0bab220f6956f9f40216e246c243678f82a767505bea7e39a14e59096f53f4a27c233fddf760317321c03fbcbd85ea571e1c483a6c99fec61bfd5d38471d86efff2af340e658d5deff3c96758c2fc370f473b714cf96a6ba62d67965e3072b0ee3a11fd2f096cf3fcb1153c0730bb252ce64ab0fb3d673c0ccdbb502ec2f3d1c50415cac3e8b1238288e7b68756248b2e25f768f15c3ff55c73a0a2a0f5423870ccd78089b9a33b4255a586309da3e9d199484e37035535ffc2357a3fd354baa3971f14716771862541b5d3a8f64eb576e59d6222b4ed793f7f6753f1e804005acb0c267f48975954c0689ed646129c73bd22adc46012454817459b1da60e7a68c3398f272ae20ad90d4da1d19b1596249267c902d0a8139bc7624b93b027eb199b96fee036c2770fedb766727feb20a5edc05bc76e08fa5ba37a4f16f3f7f7fb8ada96aca2956b5837e8ca6fc800f31135a20d8dc2b1779cea2dd33867f73b3b381dfe73de892acd11dfa4f88039d61caa68c4e97f25170fbcee96847a2ba24d8728717945aaefc8cf7118c1306ccb71eec9bae6e35d672a846e9798fa92e784efdc3520c5dd6b37426ad6e09f798295e54b3433f274cab47d6d6e9b7f83aa5053383a29b7ca3d6ba166fdd9e9040dd48c445aa9abc47ded1e9bb83291381c1d7dc6907ef799e28972819943281fbfc4c36eb6692e059b5f309b5c303a6aa (by decide +kernel) n (by omega) (by omega) (by omega)
      by_cases h971 : n < 157357
      ·
        by_cases h485 : n < 131113
        ·
          by_cases h242 : n < 117991
          ·
            exact odds 286 155 104923 242 0x3025a642b260186d14f598f0b2aeff071e8f6f92e8814cd1365628fc9bff9c9fd7e8167bb763e421d85da3f49983c4846125983de83805d9dc5f8d5b6b0704cffffc02eacd0056b3d9ec37e5f29c8bbb4461354cdf04a88650794b634b7344bc7e3d39dec8726e6dceb6c2a36dd056e402141d6fd8d3c189aefb372d591a013cc7e2216eb15d5e4d5ce4abd3716d04543f850acc40e76f3085b190b5f438e6afbfa8c36f16ee12848050eb66a356a7261bc137755a3cd6e3a46f23e5be4e633492cf302562d797dc49df8768c74c2d870dca42b939b57fc2d53cc7379411ffe9e3c990f18727acdeea9e330c99c965aded89d9f07b0830007dbb80403ba714f723c5fdd3ee9e17dd212415ccbafb47f2c026c584b100a0bb5749b71c283b495ca4f8df8850f71696a4bce22983d3411c14a7b58ccf82ba3f2b0e36eb68a6dbfff8eb071af30620a281048201cfa6c33d74ae5854a3e9aafc0af3b63b13528ad3c29aeb9b9a384dfa76b474d1f1c7f0e51e060ff8dfd7d1160c3f76d7396d963718c08adbf2e903e97765c855028d79e2616944f24853bbe77b114e5ff24c85ff952afb2c2feaa751e16478619a1b2f664f37b93a8d8d2169e53a83b6bb9625db46560ff7f55358f5630c61a15e8546f4a6d0e61db201fb063a4d6adfefb863b588c1516d8b36ee9b9c0a067787803daae0d4a63d52c9a27b3da1184e6160a126e69bce15b93c751404a635bb88055e7670110a306f6aaf7ccf1a753b61ac9b0ab46556c495fca897f613ea871052d77c0c2690d29621ad74a2480005adc5af6a3ddb13164f78c4c2a60fd479c78da8fdb764d387888346e19417f2c186cbdab97fc8c545608ac681d316fa891d8dc028e66915d9dbdc0df2073b (by decide +kernel) n (by omega) (by omega) (by omega)
          exact odds 304 161 117991 243 0x3219e9192b0ea5215ed8b431db3def8aa0a45409a09e109ab91a6b0efc43229a6a4dab0f46845c859d7a49cee9610909fa1ab291107c50c700890bd2b2662d76000fd32db47cad8a85e72c78d440aa661c2957894ef7b14c58d2e6b4131c39ed9f560cb5adf5b5d16300b20af18dbb83afd5acfd8bc1787240ae3c48211747c4aa887db3002d1dce0f66bd39bf0f7baf46af999dc428c2dd60a915ac2103918c2d964c873129f292fd3d9081ee682d2d38b5b80ccc73838d7a8c2e23fd8d6ecc31e1ab95ca439a1cd4ff15d7a6f4323f00afe75021388ffc12380fac87d8bb48a0c7418c90a9a9ecc94d9e021ac1136c1eec686aec0d663935893539195657d789de642d1cfe8efd14411dcc9c8f02cbfab13d7fbc0e51cd18eedf9f038076659fd9a9b8ae79f9141042cf8d222891d881569feccec860a34d89f5c49193dfc2d5139c37e85e74f826b18b9f6d6d7f531fa2682225797757352d1d8a24ae629625f8cfb98e6e3ab5cdc35eb1556f30dbbadf762b004a1fae7c660a24f4201541f2fdf8ff03f35e31bc9c1ae9560eb72410368dcc84bec32f62ba23aabb02fddccf8bfc40d7bad2fb41fbe6d7f00c0a2da815f9193862ffd0830f8b4f6819b1e37ea53a3cac9f8069099333d98158cc4860e0e78d933dc96d9f38950d1f339c743d361a19c6e6c874056a9186b2c58419980212df3f00a151e93f62a8ad6e9fb0346ea28c5747bbf264c6e6143b3ebae7ef4fcb9f5cf4037c693f30566e76f5b3cca1855048c69fb263b24baa459a295acc5a9d77d1932727b748eb3da4e1841be12b4d6fef17a77bdeb8a4aff282b1862001abc58bb5be5e69e17b06fb41d1f63d99f6eb7c54ed43f580d7f04af10e70a49a9b70fb8c663cdf475936db22a0cfeb (by decide +kernel) n (by omega) (by omega) (by omega)
        by_cases h243 : n < 144235
        ·
          exact odds 319 169 131113 243 0x34944b037e7d066839c09a86103e1f2d7fdacec6fc5cebee64ac4e0b4fbb18c202df784a9d3f5da4fe202248f7bf03c7eb2c9e1f35afbc9c282a8cc1aa128fbe19b0a8db769edafe9510931ff9c3a19843ad7db1b5d93d07240ad2de81a3701477af226aeb1ca9bc15a5321a7a2ec9bd3c54031aa2c8854ad75a7c1031859200cbd0ce00670edfb1fb54ca5bcfb36f51d8d865b5041255a9b1ae23afcd28618290f7adb8671624401f8aa15fd479e3f1b5adc3660ac9eb4eb6c729d3750cc65af48759889cb8dc89734b6aeb259a37c0a7d3afb5f9ffc979d21d27d8ae95b0b8faa2e62b493bbccb08ef58ba01bd8dadf07ce90f88124c372901f96f6cde0ceececd14d36aef96c722b58091ebd711257d37b61c6e0468ed6fcbb7f0ddbf5bbb99c563bd41b81a448ca6efaf26bf89066ffa21a2a572f3b07ea19cd7c3e9563c79107fb6e09c43e33a63de1e7fdd578d3d5e7dc73eb27b5a7e0596f6d40bda08348e9e56c5a89bdcac93039e81a207d3953e51867c19e4296a620d4578345a65be8181d6674cd45d24ca0d8a397bf41c77bd489542f7bc92006d1d8f035e2d3c097e7660f7c7256814e7a5841576a4bda212b8179be32112811fc49518ac67cc051848fa4042915f6d1a6bcef92bf8819ef396bb64d275073010dc06d1bf4e6f97c1fbcedbf22b7c5fda1277d774a6d0ee685fe28f733c5118df422192202fda18a3b92df5004b8fbcc42d927c4acb73bb10a07d05052037169e51884a4946d10e5795d231df22d06a65eb1a0f77892d010570e09abe6ecd86d4376f0ddcc5072a09b76b045468c52b23de5c8ea198812a937db6d997b3a88a79667f7ce6bb1ce1c08c0e556cb1bfc2518fba983dec184018f1569170cb81ccce41b8156c4fa5030a0718d8 (by decide +kernel) n (by omega) (by omega) (by omega)
        exact odds 331 177 144235 243 0x10cbb5375bbeb85847a766c6dafe7b00738624779241b4ba28facdc0f6bb34979d15929f4c2feccdd4eb81bea13a8ff2ee78e79dff57a23fe7050736dface4a252b971832f95a60a552142c2ae9db05d807add5a3bfabb4ab3f70234e2d6af5164f1a3b3234179a7901445da87bb8c4a4dfa9ce64edc0e26759914f7498ed7daf316f90dff75b744037ba3e39e4d6f079fc33c6cb8fdbcddfe9b1eb49d3ee5bd7b77827f84443658a17bc8e23c997d107806ae0e97d93406b8b70210220b40601385c9dd9b47e2151ed985a8f675695f37c9f6d8325c99131b36d576584d5454fc492249169afce376533e3f83e13bb6a005e9ffe956707333fac2b46f4e769fc8db5a4c960de81d7288f0228836376287a5de015d95fde5ecaf2d0b4b4aaba5508004909f67690c5c558c9d4740942c4d35ab4d58fdaf08dbd2e5043030a570e15a860191611a94bdf077eb1fa0deb0115dda11861ec9e7a627f134c2fc2985868d1231d4e5f1149a1ed10118e75932f7a4c6247dfab8de6ed488af28d59e23a5b09adb5a6aae2921203e72c283e4ed8d5478a83cfb528236a8a22c46f27e69b08951a54e60f6ac7f1418e610bb4ab0cb869dedc9b101974d38f2a37ee947d6c69594399dd5cf5b61984fca9166502b3de44435cc810941dc9c74d55c3737ac854ddeb87576ba0521ac271e8f3ec1e5e9ac9510a08129c6c22a69a244d0ef6577071dd93c57b15d9a117b03978d33431da6bae97960aaa6f5f73209c6d7a8642cae81aeae8488eaadd72fb31fab64f0707984edebba28ceb5e207cad41d8434ceca0bcaf828c8af4de78edb6c3e003667f8068870706fedbb0776bc9794ed113af550c2b57f327a92205c6ed2dab3cd2eaac8b6e9e471f92342db9b7d6bdec97dcf4f8fbd658aee13 (by decide +kernel) n (by omega) (by omega) (by omega)
      by_cases h486 : n < 183601
      ·
        by_cases h243 : n < 170479
        ·
          exact odds 344 181 157357 243 0x38ee49b24d232aa29b4e0f00acecf3881bd5b093f5bdfb79903a95f86574793dc3d0a334e20a4292305db63300bcc2c710e3ebf625e501532486e1b249377350793679e6d1ee15a8a4a26ac84fc43e66345c39605517252fc1206d47ed3bf8a6ed0c41942601cdf1899f626c53bbc7c0e9a7f10aba82295aa0ec037f0801dfd8421eb3edfa168e9851014a34299fbfd1df6c863dbec2e295939a4de791befaedce0645e543cf567899d9c15f388d7a53df64ce7850b2505b36363d01e2d8c8dfa7bc29ee72c0d5c389fcca4a894323808d7c6ee8a3996398850c4a8ee3530ea749b43703d1697645439be453b20efb8841a0b811a62a0b548d3b7fa7f0cc6f64a6f1886ac440d8806c85378055ecedceb145b839380fde9df8119eeaa585b2be6760e9c54777701446088f456a4602f2c1e33cd44ea93ea3f20e3d92e948474431031dc0d62ee899e8d8fcc9ffc7a7b7aca8fb6bf063f09846afa2db81e97a49327c0a2502509735205b16c6d7c9048c1499bf2f11c26ea9ee433d838b4c9e4124e4feffcb711e694db811946f2d84c485a3e76c2f037bac287a3888ea78f2744b026d313885d1e7773633ee78e701dea2a58b8c6367c30face4e6d56f191aa2783fe76c6904fd49a91f70c22ccda95b3ba2ad450ad2eb616438055135cadf219912bb5cb0c3a82b12aab772d92eb05739be3de73849d9cc258734f076e3c8642551b90423da480ff4d876aab441bd28ecd26328ba1f5790e0544065b13dc84f5acb0ceec80fb3c72640a88f7e07d1ca964c4bddaf59fe65a55bf7749d54770324b5f6924a38c7c197674b91660fd8eb5575f05fd79072b86b9ea6a3cc8ccad31b0cabe9b0229c5a564c5c3a634d584fe0b2465824c08d40dc21824ff8849c165ff3ecefdd1b5030bb64d3 (by decide +kernel) n (by omega) (by omega) (by omega)
        exact odds 358 190 170479 243 0x1216bbd02ec6f280be1b20991fa56096728c708676b5f0c1c8d2c97815413e49d6e2d7f2a8e629136fcdba83733eda80975da180876a2dc979109afda6fdc00a161712c884bbc06d5f2b702dbb0e88ba17b455b11b039341b080b654d45c677e6bcf0f927f6ea79ed6fbbe4797fcdfc74af7440b223141c13271552a362d61ee6e65a5b820544ca1a9014daa3c36fd81a19eace94e89b9970d237256484980a3901e0ad39edf88cea93b554f3614b67d2d9634db31c6bab28fd0c69879bf2d852db50a19964acc2857e2d5c3fbd7990b5d9469462dfe3562629d7cad37916965bb899efcf40f5264bbc95efa20f6f20d211233c534b5b9f3011bb25d42c9e388e992a6775d96d5b0073e43ced41402f6a2c1a31e1565d999973ea52178a199e530531d106f43509030f28dcbd3fcb0b8b844bff532c3cdd9e9e9600805e2a30297afff032cef9b97d50fe75761d1ec7fe2729179ba8b38c68d52ce251915e8596992023b590280f14bbfd66e0cbc6ee476ef2747421e44dcb8dd36dd015e1e0e246a9af28f5647babe77285aed2905b23a8fc4840b67662a1a558937a3fba43a8eee1fa409c608c07e39dc7a50645abbedec0d5148512aa2398fa969122aeed8fc38e942756d27f40fdcf9c9ce5736e5aa92f0cb9660093f3b1da4c3f93148a426a1892037567cf311bf62c65815b25b2ad8f44c1c729b53c331f73d1a55197bffd10ce2b6953a3c1a30be93fb6bc716f6f1cf99140db58162275660afe98553079770252059392de8ccde8480eeeaf99af705463fe4ff697e2ec4a5da8ab91afa439e1684c5b6e1a3f7058381562c1b212bde4f9505974dddf43cfc61bdcaf8555d31c50e6289a0dc3deab37d8c4ae4a049fcb7bd660baff22330444f7106a6f5ca0e3e67ff2924b763e593571aae6 (by decide +kernel) n (by omega) (by omega) (by omega)
      by_cases h243 : n < 196723
      ·
        exact odds 371 193 183601 243 0x1a71b3b5629b8c4d8eb9ceea4e2a8990b84e0ebd188375d66f4ac9203e298279a567f1b4b78292050188e51897a2cd5c0f8563e17b4ee73fe5a9c72f89e25183ca2ba185aaf1ffa2895704c86f3efc91c4fe0b354498455c7864fb405c83866b5f644ba6c0fb4e2cd36b5f49eeec4afcb9d851e20a729505cbf36d4224d07e57cfcb97065d2b86803863d27434f5e9d2e18e8da48115ee34ed117541d898e1d9f17209002dfa686c8097cd5178444feb42d992b20227ce6fc71ec482daf2d2f0c279e6ba57fbd8076fa2b6ff7e11b7c8f2fed3871bb4dac28be65bba27532524fa07da673081762fc0108fdc52eb1ba51859204439f40ec99674a2a50a75c1ecbf78f6c31433d640c3fd699520945328cfade9d1239fa97bf108092b81881b2df674e7bfd1b451a3704f955061f34c30a4f887b69b64e799b71e0e09d076b85d35e5b0b4c8f450bb26fe5c926d205227e92fd678da2a77cdb701609307256224ee9448f7a3bc01b20819a06a8d5fc75091aec94547c2a966b3df8127be38ece5a2d038716a3b8a28c15976bad9ede1e2061fe8cb6087fca9e2c30eead9e6b807bd8ff3620bea4bf95af11423c9d56a6094dfa24ecee106881c0c525b485dbdc410fe375db8ead66145a71c6d620aa4ddb6b61feed5e3d9823e06f3981c81616fda095ca69189bbcc22f1e6a3bd441e07e396c01fa99bec86721e1c037d87e54e5d672c7a58b53c674a1ec9d99a077d95e904162ec2e7aa448e728e93098318f5dd4afc751302866532ad2dcea289d46e31929d1519d1aeece23f8ab326cef8c675c6b0b64e4b44dac12a56a543df3871d1e8c961a34a51ffcd1814834f60d39575fdfdae98bcf7031b20deaa8b9fab8511a74ac77d02e3bc887004b5e790a5ee55f41590481530d9f728bcef4f2da7cbbe (by decide +kernel) n (by omega) (by omega) (by omega)
      exact odds 382 200 196723 243 0x1df318e6737580b345538baf9b0938a4b61d5019fdd59efab7670676a96b591bb03132e4f4f22986f7e318489a572af4fac9624b5fceeadd01334bb30a5f3eef7c35fa34d89a28b5ff567b5db68bff1c74317f3b7d7948c4347a8856bde90a4152bed5869018d260a196f7349befadfdbd2aa07174b5248c9cbbc8906b48f6a6ddb473ea2cee4fc67fbaba57eefce3c1fb76af4d89c7f975ed7c8d211ee16fdc320a5fcb965bbef6dc19714a4df1c52a3b80c65c0c4b12b44fd1e81383da558e574a7905ee34f8dd5788b22bfbd95f5cd1b3b65e6f43d0b795777b90ab5f7137796f6bf9cd16ee177d9e487f8546919c70d984ac4703af8be46f8b7a51068774ba0d1918a3f7906dab2d8d581a5f0ba1b60e1f77cbe4e0a835d0c26a38ba41b177e493512d9dbdb42a24c868183d61c5d6accb953c744e2173fa2d4889a34aa99b8ab7531e38746415f8126ced4f3fd2e2038aad301d3349e9dc4f792c4fb7f303fef7e65baeff8364fbd92e16530b766d0853cad9ffdc039a101c43977f5989565d2927d08f3efe2260facbb58cee3af89019d1270d8c544027ddc8c627f145331eed8acd41e5e7122b53d8e6b5a29bbcb63739329936c5f5b631cd3a7bd806284781398869f69bea04642a9d0b5b6611c7c8afa923096f8d6347346c565fd7569b3194a0b40b8ad2b5390831b36ac93406c887745750906360a2b32eb1046e32c863fcd9ca0a9fc40d35cc25ca789f80a063820ae5c10f29cbc1429b92ba7fbd749d5097163a39fac6c2bd66681e47a4200d1c771d2decd9d95b92302da45450ca7822f5b5c4694bba848373969bb77cbd15a0d5415fb99a73cfa412ed88352ef995b8497de3fe4af070380dde8ee98bc192cd2e635c403c45959c0fcd4a0620c6c598d9bb7c6c41fbd3d8cc350a3b9232f2dfc (by decide +kernel) n (by omega) (by omega) (by omega)
    by_cases h1943 : n < 314767
    ·
      by_cases h971 : n < 262279
      ·
        by_cases h485 : n < 236035
        ·
          by_cases h242 : n < 222913
          ·
            exact odds 394 205 209845 242 0x114f47e6708083e0f889dea2160264c0f12afa6bbcb02d3f92dad10205cfde8531e3e02452f36ba545ee809a3be89a000966107537b4f11c58dda99b3abebd68914da0cafbf111490c7b5af918075f8589db254c18827aa34ce04a5b59e437b993e46c160ad162e72fc0ee6125a76d1b065803872767c41a1a0d0f3bcbf46a8514e5fdfbada99ebe5c4ea627a1bba7694b7eb9feec0bbf51b0330fbef0bae30bdb6d901b6e71f46ffd4f48d6e1e817a6661e64bcfa5ee95d77c7a0e5c30b70d3360decb9f14c5b865d880cf9cba454623cefc21d6472a9d0a5d6bb27cc5bafbd489847b64738f79404a480e190d3d43379de92c881cfddc55e39e8f6e00018efe4b3ad73ba4d3a0106992faf8c275d931929922413c093881ba6e56b9a91082c7aa1e146532b10a7790fa218e33fbe8f806ab4cab49680d05c746574bde3b9a2c5759e3441ab8b8f5b6ced8c58a2a14086a9da9e8cacb78998bb4ea71fc5c1cd50e7365f723f1d8ed34e034d0cc1ee9ad5030f2e5345198f8317f53374949b30e2ecf58eb4a8807e35f7031426b42cef92c7e256a87d7e1b7c4fb2330fa2559259fef0811246b9c18505984c321c42c2a0fcdf40d386409ccf2084dffc9c3fdd1a361e6606f7a3d013b3b8224cc89c0fd036a1ee7a7654f3fcea3dc8cacf5a977788bad7f391bbd5b1b3bc7d9d049c4af2aeb9f51d340fcbf85b4b4927f9d30ae04146e1e79dcedd89a7514432466e0941ad57c629e1a80229b3eb1413b0e345f16f7277cd5c68fddd404bcd33d0d1560cb4411a8819a5c268ef4da0a7d2c0a8dfe16177436fe929d677de93e2f06560a8a87e5e5cbe74f977087bc2bf5f1b4248d5bebca599dfc0a41e1a8c61be808b4c7c2c8eb241c0f0bf54d80a6f4a1e9464fbd1737bf10d9f6001f64d6eb6e840bdbcd9e10 (by decide +kernel) n (by omega) (by omega) (by omega)
          exact odds 404 208 222913 243 0x290659bc689ea4c00552f5d3cf44629616d47202f2ffb2468e38b9e8f607d3bfe347f412a45af5d392f741ebe92d8d2adaf5a88c5842228f504a5688f76c12959abdd93502afa75dfe712961161ead3917d38a93ab2876eed757408e5fdcfea6f26f0d251f5fdfeae75bb033adee99afc0ac8e694b84747304ab0703ac63d9f0d884cd97ecc20ba07c8a393e72287625088a9b7756dcd6c8cfb231d1058b0d7f6720867e88062cd66505b433d87e154ea862a8bb87c7e782215e889a8d0c4179736961bb98ef8dd7fb76ecb9a542e76465f5d81e4e18ba4ef959989ba6bc5a4d77bba6fe650e4595e3b5e248ee865760b8b954f7438890db7afa0e483685cb148a79c42b0ac1c65b1484e22cd6d973c7244325e780ea76abdba26627a4b30d4957f37de82f85cb8a62cece0bc59cc0cd4217f054dff320381fde1847d03a95b4bcacc176527034b2b3df9d40b3a4746d30760022eb1704bb0c6410c7f16cbeccf5001a57c0d092303f2c4fe581e6467d6a7b0410da3ab490273125089c3f7206485fd18fb0a91a928e79b900560d7d6640d8c56a94a2bd5e987b8a61d0f510c06ca24978d9ad0add1729a5a1028e458f90fd331f3665b084992b12a13c77c7715aa28139c42e4572e0085c83b750cfb192301a33a312030d1ac16c649959f3e01fe26f4f661b38a9c100016ae50c3391b9dbc08a46302228d8bf6947c036841c522c67184c6924a3321a5e05c35e08595ade2f0ed618320be44e8b18dee9d603a5a21ace677010b9b614cce4915604d3e23b1749f621aa01cb3e53852d181f92b53d5faaa0a4bbae042597d13be004b65602413f56a0a4f5d3a2aae803ba1132ca78b7cfa850c310e48f9cd98739d15303c23b33ab7e98fc503c5331f9f865435ebedb1106c7e7122a1168a7944002acfe575530fbbb8a98 (by decide +kernel) n (by omega) (by omega) (by omega)
        by_cases h243 : n < 249157
        ·
          exact odds 416 214 236035 243 0x54514ee3e84198b9d6e548b4f17489025cc1ef6d62c8147128201fadd7237e90f8d2e7b449dfb7021bbd8d88d3872f24d99dbbbcc4edf83123e464cd38973d6ab1476b45f3212e4f0e4c30ad8b2d2ca992cece58f107083a8e3d457060723d603b401bff52f8b1a9cda74b825857551de29e7a560bdc245b217db674cf7db655e4aaab179eaf88b7ff0f229f1164fbb4ce473b6cb1fbbbab6a665fb868fbe652bc718356fb2ee1ab0a259977a8e7254185e0fcf4203d5e7058e315f55789251fe0e340b43c20d88ed31fb0c8416e7eae9fd1587246a579f090254ab96bda5e0afc2c7353cef642f2f374d8b5ed90344afba4bd786b03918670d6e8ffe8480103504a69d25545b94c2305eb459aeb31fa6b577ced2f11716b5ddef234e1b8f2383cdad97762cbd78dddd63fed9d293c3fa879a6396c055ed86841aa1786013f6a5e747cdc83fb62ff18aa09393deb7566e514a7ed31242d67aaeb3aad6420e53d54460cac02215cdcf98684cb776d08625347254220c7136b65fcf41e3dba92fe6e47d395d22d4e4cf5ca34f5f23068b742f21aec97a5d3f291a8d46488e81f9d87ebd4cde65cb9c3e6fc7aac7def72cf9a1a341267023f3fed819bbdca7bf1546c6b44b8ea1eee7ba898f64946d7fc693b260560d49cd970fbd7c5450e2807d379045fad61ebe1ef21e237a26f4b49023be213249b82bde904343f208c23058313f359e7058906fdedfe05d611b2dd56ed51c6edbc40581bbb44b3a68e185235674bd30a26dba1b4f8fde36074055516e3f133e16ab2b9381a52f3ab1534d846b6c80d6417a615008b3e50b8bb0225db2667bb062c1cf2a576d05d574c1484749e29a9bb43f5d6140bb3c7485bcd1ee696e3647e0d3b0e68837ad01132382802dc59161ab02b26c1dc68d25565c53ab482d10244c4a48d7d4604cd (by decide +kernel) n (by omega) (by omega) (by omega)
        exact odds 425 223 249157 243 0x91bafbaaa73b2deb3f9bd5ebef437abce8cbbfebb08a9018f1f7bdcb841ac42a546466949bb6c40a45811a0628e6c85f74558cc5f853e9a2bd086edc39475e5a82b5abc831f63937b91a604f65665087ed8db26eda5dfe01e312142f920191ca8405412cb17819f9a622047243f4c51e2a277a44ef3d72ce56f2acce5ffc6fd86974713beb2aefb536dfff419ea5055f39a45f31d2b81dbe63857b1dd1a4eca73dd30a5f0e6f600e77bc83917a37f36c3ee9b52a91803502e5e3ce381a56a48f439760d338f08c43c24c85659c76fcc5ab34e797076e342ad434b610b4ab0f02a86a37d88b699cef0add69e5f06377c240f248fb6a0b77fe40530c628e04e96c1ea82714e5860948aa2f006daa026144714746b6a6ee95b853bd8d3a85877aa328b899e2889ec93050e847ed9a4ef62f64b20f424a501bb701ee7740abb42d0197f89ff58e21def3e7efc7b7d50f54150fc0356178fe6dcd93e7357519e9d467c1304356dd638a51e2c5c985901b0365f8d3e070271fdaa8efb3de9f8433e902203d05a9281bad2fd23abbf438f2f480d16ee0391307212a55964b4786b4b970bf6e4d58c504e866527e096afd4fd82b9127037773d16305513cf8ff86043ad7c3871b9eeaf04561180b648c79f567ea17bdc1dbf7231817a73c77146f29c247a68998ed913d7294741566570fe97760ee28e0a325cc151581fd7ed6ae0da48cc4e74753d68740208ffa300b7d6ba52e99e31a4b51525c0cdb6806103d9d04cd297fadc08df6cda825408d38c36f5d61c068bfb6eef90d1be0e8a1a0ac519a664beea404bfc7831c24325f536a6b829f759ee4f0d6a208bd1bb9ad75f9f231dc5cbe2329a08823d019145f2e9118fcd845d96ccef46ff26829c18e508506a0ead54f78cf16a5397ea1687f7dce4c51978be2b0b124d4c94bece4b47e128 (by decide +kernel) n (by omega) (by omega) (by omega)
      by_cases h486 : n < 288523
      ·
        by_cases h243 : n < 275401
        ·
          exact odds 437 229 262279 243 0x4c3e2250dd1f43ff6b483ab4f4350ad83b0bd7a549c9d915afebeb6bfd8a6f7c5a3c6a007c835b7f04a2c0ab74ad26f00e455c54de55a5e9fa33573ae0f0084106990f5a4589bc71cb0afba9615064c7fc493ed2565b142f883b8a513b9cf54865a38d818fcaef00ef4196533fd8620e518ccf66855a1e0bceadd2232c340e0cb65f6feb0db416a37cb56a6ce1c8c3fad2d57d9fb473e93518855e520aef6177d0496f3fe26d905043b8cf2df789c24f22a744cbc95dfaaa525b53dc42a06a9df3b2d767cecc1259e194c5d73dd80f6a83863f4e3e7f9c8d9c90d9116ec8483d984d2b3c086b2b44a0222c68e169db49cb3b0e46bc3c0b4d92e2d8d7bf801e8a916bf92ff45ef63105d10402980e51193c5295dff4416223672079e976999045a263de82fa510f01bccee4a2b81a07161d4c53d9943d5cbbcebbb2cd53fc341e206ac6aaf48a04f9f9e4028387533d54613f98cf0d5732a87ae299d07a437bfe8cf5da5743bd9eeda9d65fd416cf6eb545747a5ff0379e162471feaa6c11680410c84066bb1416fa5632a432700e049ced5c2b83f8cca96d31251be9db1fd15a870f177b45232c376e3999b58074b4c23d8c2c79275dccaf0683f361f3705ca11d8801c0fc3fcaba5c3c48e64967d140e03cc3c615608e7e352ecf38919b568755947223292ae64902699621b2dc670961e0baf6f39419b7762ecb58d63d1e157715ddc111295b911cc136c28244324b18e8c2601bf5009f79bdccc520e6187c3a8ee02e889e8091351d037957c6b75ead7f204e9160ba1e0463c318bf5ab599934485f15e73cd8b2626162cda8ca7d1553f9cd59d45d9a5013c6432bb0ecdc5f048e8d3015be61779c606517d5434ec71223da7a148e9425431e904f8804ac8365d3b517ddeb4efa1a8e8ba3c8b0ae7b64e64be723a6192d1995eb70fc9014a (by decide +kernel) n (by omega) (by omega) (by omega)
        exact odds 446 232 275401 243 0x4c89d354435298eb7809142f693473d69bbb0bb1ce16ea7d042f606925017a8a76c5bc1d307ee4497f7737496298b0717d6680ac2b2d70d8f83d795df33521ff50a29c14be5a339dcecf84ce5d6fe9e900ee91661bab0beb4f310e1aa7189a16874cd2a91348460c81c5a14185415b8bf7103b49eea1bdd3f7d24b1b353c3f603c280cc21deed039e86c695afc692e8cd4849e1face85786f58afe2307132b436420cb8440ebdebac309f91182b0a560492cba0d90a4731df214d3289331f83dd5aa252b0a3c7edb85c26ba269ccc914b292730c2b327c2893bb9d474da90d5a5d6f854bc0851b6093c1b9070f83159eef2a239cfc3ed60ff397a6ad0612791378bdf66ab00e270c72e41fdce71c33e19f48045155e605914c8e01fb1000824177a9c18f4269b4dce76de9eef1a2324716ddba7bde74fb1c5291c864d7333058771086ace1c82fc15f011ab472dfb75e524440b3e631c97257e1534e3ef0fa994db5e84371ab41007f14e962945c99d060cf957b98c3e822f06bf9a0bc3f0aa357a7868969f6e95c4c239eed8b1ec310f4982439deba0b4ccebaa01252ae7ba70b1d3b171c5ec826caffce4a3f9216090207f53b843716b60f1ebe4bb75066f5731b4ffa28c9d0f524484f8f108876cbfad78938cc93f67171c60aea1d9ade138551f1f75cc958d066a9723f3b50bfa615f0ea2f3e6eba9328d2743b699f1a7e30916d21109b39848850d77c911a452455f53218d630a130227222570fcef204627cc32a867d59803305703b42f600b24eb4f9e52a030c7a9f4c2dfd486e0f9d0e420c2f5f77d94607e7dfe245aa0a1eb305740a2673d0d8a259b74102b6dbd0e1be3de02bfb88610101486c010c8dbee967c473364008bbbe6ca0edfbc5b1932b3cbfbd7b1a19df158459e433285175d5934ada32970be2c4390326db703c68937 (by decide +kernel) n (by omega) (by omega) (by omega)
      by_cases h243 : n < 301645
      ·
        exact odds 457 235 288523 243 0x1d4f41865cdfed4373087cf6050a3bf48a992e2aef39f962f5dcef0bc4cb146ea2925638fd7e0f0f7071ca03798aca71c7d6e3337be72f2da11c254d06434f9938f81c74f6e6368f4c757fb3266df616e1a727b21d4a8ab40f59d0899f94eca6d140fca23a2bf3f516bea320974fe8fb77ad6b51dc01561f3f167cd5cc245617adf6f87be0f673e94c09f71907442bcc1ae66900586b127de016457a6fd4efafaf71b203bd420a350bde22b63304b24d1de5b7fa96090245fb57d5b629af03373ea08aeb81c19209723ab082f8029d3d1e3ec26f26d3dad1d9b012683235c1be2cabee2d4a8eb19930539a25f5cb7c257f30fd45ef190267b2471e4cc6feecbfd69a643e885e39419f6596ed0cce4849ccc485b60cc0eecaf4758deea891f1d565942d46a7d5a0f42066c0a716ff5e930e169bac615ee9cd840a3eb1f113a91c8576b7aacf81c602a182fab3399d00787e66ff630f936d7e8262d457758beb6fade462413aa0ec4abb3997a1e9a22908097e0e6ffb272121ab24d3c934d3d972dce2738fd2acdd41f22293046a5e179d3d7706ee41a9b729be7c7a44d66d466afba661a35bc6e4972650132ecabdfb28731ab32f8a1ab445be5f93b0212182024e7f5ae27b9a3f14a5b2180560695890967668dc9a7567825e895d54a9f4c54adee1d4e7bbac45aa330b3ca25788401888d9557140fd815f95990c72cd44a62a0afe37a45dd7477618b053690a3b809a5d1c4422b266cbd64d943113a7c6008917a095bf9943800979ddac89ef05516f3afcf0bc119e5233ad7898cd3f80e3bf47da6051f030277a76f813a6b35f7f94696b36b85343fb267cb769e60bc011d3d65974fe25e87f055b396edc886714694c75c5d39e3a03b490297a170a22efca0e0fd28b0997257ee5212b82e5ea44830dee31c490d6b61dad8f0055dd53736d2dad7cc (by decide +kernel) n (by omega) (by omega) (by omega)
      exact odds 463 242 301645 243 0x8e9f73f4fec5b13588cc00a9e21974d4a78f608b3dd9e9978e5425470c596cd5589fbb23e529baa69e266276d182b4ac02c61524ea0283992682cf2aff44670bfb33d04f826c64c0cbf6ef99383b852ed9796f88c1c289bc984d34e1b5b85b74236bbdab801bfbe2cd0e9b1f6c76b8aab1b047d43de63905c3ce7ebf4b2887662eb954ab4c028e1ab9a16cde8b0cf29030e22ad910e09ac2d94fee69f266e4613f68e952c1f9a589bde250916572f753082d81a48b797bef8c72b1b7cd7c6e1443cc5071cf646f5a632d919f990893b942f921cff5594650e4f202f6a4c77f476c4c21822146a112e29edb8b9c6d505bc69f13daa5276c4609dc797b470758e8d50134bd64cd45b7eef4413354ae5f4dd4970e44ec6859a54dc64e72748f96e409d5c12c90c56486898e10f4abe58ae99a60fb62ea97bee5d5e3227cc9cdd20df69ff16166a3a27fd196e1125ca69d614e8d48b8929569ae9f7f8b94548f5dc628d10fc073aa908b4e12da2e6add8f5111497583e53d22dae9bca41eef5836a2dc4259078596da65bb6c11718f123237d608dc40d434566d8900f4d0c8bdc8baebd561aed49d28eeba351bff24c28a7c5691f10cc35592112d754b59d9e855e667ca6cd2d7cd198d1917eb736d24afee6028dec7c4e49ed649c3535cb3e607cfd0e2a68fbb656fc6eee7812d59beb0eb41ba876c482ef420d6c2e7a62fad4fa11ff021e5c9120333a91a1f517d954fb7b4f62c785cebbb9dc2ab8f7e0bf02dc1bb0810fd8c9d23141d0e9f4acc2755d63113808469a1032056a8507e39ffb7c253fd1cb7470e9c533bf7a2f29a066c07d01d79229eefda0f181f9a34e48e55834a3cae9e31e90ba9d33190baa2a37c3cae76e74401e45f07fc1aa9c95e021c64988085a623e81f68082a6d4c87ac4f1b58009ec8d8a89dd237487b37d777e5c83dce86ca4 (by decide +kernel) n (by omega) (by omega) (by omega)
    by_cases h972 : n < 367255
    ·
      by_cases h486 : n < 341011
      ·
        by_cases h243 : n < 327889
        ·
          exact odds 476 246 314767 243 0xeef08fc114e37f4bcb7f04e063cecbf5cc0cfa16e46beccb255fce2e4cf470f155db847f1feed5e2d59e9a4e4e73a0f8f354d349598993d8a27fe21a68362ac0eca0f144f47aba1b1247a76bd81d2931f63840e8abf8bac3e54a7a8af4ec7011ad344e7bc49150cd950df6cb36629e71561f3961b404cd0f4c8621fad4be94197408f84f88d1ba7302dbb0a8240f4230fe792f24ffadf7ce06f3d6ce8a07663f919571212d4b8ad65b604bcc2dc6e0d806fa5b1ec38b357728dd1724438b4ce0bf8c1c4e6bdad4e65954af397fa3b5d0a0913bd6f26748efc921e09714fbd9ddc98deed38769049ba9c082194256899a58d47628f9a89ff572e9096511abcd0eeac5f42d458a0d2d670a57933c94bc2ae726b4eb9a0de8f004734fa62a2ad56c560e0d0fd846d85afc2b1accbebaa5f80e0a5487e956e27952d071bc18028de5a03b0b6e15cdd8abe2d932d81ae4a029660727b2e0364cf24fdf9ef5608b0981db55aa03d833571e88dbc1ca632a70c0fa0c5361359afa44c2597f4db3f01053758317370be52ef22859a126f6b83ee437b067e624ed52e58225d0b451b479416472fde782824052b95fa1dc6601b6008e5d34a853321808bcc0f3c5aa3c5fe694c76893b1a65a8a0927783b9959c1fe2dbd9eb908a58075ed147d27451a01171f40b5facf975e740b7908730fb340e15cbce7e5814dd1578398ef2507b4fedc21944b49562f014578822cd0b63353a1a3da72c0e1d1b8bc9e98ec56318f4ed5f3a061a9a077617d13c45858fd845b96be83c41fd92fa9a4d7e7cc705acb56964286cf9d712b9eed5febd1b4efc9aac6f2b61c88a71df53a16a19cfc8b0e6d039847bebf04a8acae8720159e9ebb3440edc3a057f54e6eaae62b7ff37830258efdbffcf04f8f09925bec460a88a1dfcfd5f0009271e74ba522ad368be530fe2eaac27912f6307a (by decide +kernel) n (by omega) (by omega) (by omega)
        exact odds 484 250 327889 243 0x1d59b89183881e1ef145a0c3804099f89c240097d820282cf0301824213abf4236491d69bd3c8639550231f250394b2dc7268d215241ba0a43c4c721173fd62a3fed79c5d91a238b0355e8d32007afe0e05cd5fa8707028294818a93e69ab5f958be03475ea7b459edfbcfd4212953090d746ed953e0b08648edb242386f384f9d2f0202a44edc0ba8b1ac689f7a683fdca5d7ef01471ff0b723bb9c8ac9a2085fa775bfd33f9cb55de560d44b7483fc072af3246f31e9fd7dcc35146ee6d1f656bc486460525681c0abb3ed25fa766f216e8c97f98d33f71e4bfe8dd5479a2e9cc28084a0c7548398aa09d3dc1c5c5a84735555abd420930410ab496b91fb64fd8f75b989d527b2b7a8e22eec6a26c39fd12b0d36840b5b6db4cb640b50e1f62e484e8a0f195c9dab63b5482d20cb5850170142d5a6612269778cce1e4a43442e156d0a7e0001cc2aed43cb4646e7ad1bbe5cff01bd4c215ad5acd4f4fd80bcd56c6167abcba4b3352ee8173c130fcbd62c0d73a0fff23c1683a37f2bb2e6e0f9dcbc7dd1ff1c0a8a6f4da73ac89c33de41038fac9486113b2651678293730a2c1b330093e8662f7c3146f1267b7074d49be6d4995774e89515cada021952656d9626032802fe7b904f695056124b3337f363b9d98863853c979bb8f312fccbe54c92819ea10720997cffbccf0798c7b196bed1b2f0c40e402ec20251fc6135513ce07f0804250895738dc696e718002853d8f87ee76dcc54bb5475df65fa1b4ec48bb1cdc82eeb19ad2dcc4b17efc0d27e0e4e7cd6594ea5fe1bb2fb8fe8b249e5629b7559655f1c5f6b96c95c625ac61b810d7b90e969ef3e7aae384744449bf0476b975065b9417b4c225c7effcb52de02662af069a7a0ac7ab5c9c4c3c9df8b75420b04851f34692d377bdc4e188c4ec64fb16f84f01aae724d9e5f8d879e67f1837e22a4139 (by decide +kernel) n (by omega) (by omega) (by omega)
      by_cases h243 : n < 354133
      ·
        exact odds 493 258 341011 243 0xbc5a013a40ac0ef8e67a5463165bd1f5abfb693df1f40f65afc0c7ecf2afb0ff97898938211c53d070d617634ab08070f75a309e272a06198aa4895a620a31de1e5a8f292d75f7b9d4071a001f7c943eec9b563c22b76771c8942c5acfe2e68af0321723dc60b1c0997bac10b98f7da82f746b8d3d1c71a8730544485af03110536aa88a615b30e219f06e5edd9170a347e93f635d3267b894de0784cb7236140f5ab13d0f4148b1e2e87f52875c962d8eaacf0cead13759e48b6ba092c38fa9a6a634d78c0d4f5088dd39b999e6ccae1dedd799795cad2b98791d38ae8847033fc4975ace5f91cae888f2139d333c2b680eb574f5ffcc456b934c9ead6465decbb9a7ab51b91f25ad56e82be6c1bd24db62d7238d0efe02ba74e5389df02820bf662367b54dae20419c7ec3c094d56fbe399f2142778cc0ab20c452410e39f3eb4e7cd5ab7630fbc58ed4bd963814ed8a063b0b9f3f3d5e8b28aac319e9ad2388d1dd6532fdc60ea2527f774517d4007a7f4043ee0856fff7c292d466de1cdaf7c95fec33cfda39b3fc1975bfe7ebf08e023c7587c1380f4306c8a2eddc6bd3f0c9ceb50d86c369fc9813cd4669ff47a18b2539d476c19f253608f23c91f3faec1e61fc7a68d474d5b34eea16a677965a65db1eb077b6a412b1351b4b57b9b1e3778f99df056c2811ab37722552078b62d4b290c0958ecec3c6ac7b8309ab6d5934cb2bf4c50f1ec232219b8309c5c6714751549031fe375da6823ccfbc7d6cd35d0d1dab70f70839c5de7b404e7de520b1bcef1f4c9f3c2f5de5977fc408d102f613edaec341c2442d745532c9b3f4300e4631fa7b2b562216193b7773f0e262a7df8638b0ad6013e7c57069db0cf969aaa3021b9be39290b359df77cdaa1e4cf7bf05e441af99553120872b3f4abd94f88e106a7e04975f20d8fc3067d9e012e9bff575450bbcc3180 (by decide +kernel) n (by omega) (by omega) (by omega)
      exact odds 502 259 354133 243 0x43ce5dc00b584673a96dfac5aaf460052f67b258800e273a3454595c850281cee13fa91f8f741149bbc42076cb524e5f52888b735dff66cd0fe6f130dbc78f80b9aa3279de6628722dca0c1adc14c7251196e03bd9e58aef3fa09875297ea9c2bc9cb8506c902218573702da9091c9dfbd69fbc7415780ae00dc8aa3c082678652d3dfaeed7ef55ef0264b145d137db0153d2352d29a0eda74047ace88521e6b87398cd9299e694c9bb5a7a61d535ee6bc5adb45f401581eb6d492ae508cb7b97eb89c37d9d1ad308058a8606c0c58474686283e872c25585efd5e0a27184428fe3db632f6b1b19d6a0c4d2e31ce57b16330628eca2e9b5c1dc2876a7297470dba3f380efee93d6e8b01043f9a822a7d69305aaa1fef8898c2b01b63a656453dae9bbb2ae14210d9360c0a70b83e70e79e39439a36af8a4fcb9ceeba77ddf46ff5617a22c130edf5289c4808b30509e0472867416becf0359a78da04cbe81b2fb759d8377bfee1f0239829260de1f8c6ba3a552164a03d1bb66964d3d15e6844d7efaab8ca344b325ab2226798534743f47c6bdaab87d104a4d1d55624073094af3412b29344e157a00a9f2d099d27b178f9af7e67f77bd9608149fefbf4d6ccd577500f1c14462596480a568e8d6526a4020ce3af8864ed898f8c8a7a47ea70c35c29d95c6ac0ab537f4bb24eaa0286c572d4f504d69651d90916960e47f26eae66a32d0da85ae6eb20467b8e1b2f1d9bb8d362d7d4c33e5c8000c8e0a29977b7b94d72a81566d37a5b5df26800e6096e06fc58e8d37b3fbd495a8bbfe4ddd2778af02c0ce92c90a9608d47b061777e2981af13316e54edc9273f110973ce69de19db6b3ec897731e6c65dcd4ac4f565dffe62ef75c10e91e172a636a6ee3eb9c32d850274cd6e90649791501f3086588e4325e37040ba6772d39eda9402e6da89e97f02480ca05d9bb861 (by decide +kernel) n (by omega) (by omega) (by omega)
    by_cases h486 : n < 393499
    ·
      by_cases h243 : n < 380377
      ·
        exact odds 511 265 367255 243 0xd23d2a61ca09c9513f2de414e40f2018220e6b6c68a65aa97b8101cd71ad849ab3394407d583617957b13a0bd790c63f71a7aca441f1c494cc02de22c25f5bbd34bebb6da8de047a1e2aa7a7c2c5f6af46164d0e5afb650fa99e22b1af27d64853a3d6d0bea54252a55e9085c25d9c9da0ee84398db154f299b5bca7dade3bb64200605676bb2cc76861077a0fc9fbcbc7a3c9adcabc4bc4199e04e3f5e6034199830ad92696dcb4ac97ff0d649d202fc06aed59acaea955313ecfc7c1f94db7ccc948fa988f268c7145febc0edad989ff9143032b174feb99b8d0baf9f28d8359f6e51ea7e2e6d65b2e95c0dd9ea1fd7f1f8c9dc26cdf71b9b2d1667da33c0535f7f2a875fe26d6af3b5aa7619dd833e48fcbe8318c5e88d3cb63071c6cd3492723014036005d4756c8faa8b1b65fad4ab91a73d2e01b8556e51242b82795e0182f956c20d783bf3dad497f91f421bb11f3fba89f73554c2c5c51a9677d79d7723c84a43c41e0527bc9fe52bc8ce29dd5e35b59bdb8b0ab89ef0bec62d42111fc4e5b2f5664084c3778069c49413d2a0f17fb01a71a255b55e91ad7bef3fe527828029a7ad7f1836c490609364a01ff4fe077513216c0c4badae10a51c53676eb01a2d6d7679f3ad73654e3d0f76fef5e0afe2a75fce9358b048d2c77d960a1cfa509dd91f296af975d2da3b03f4552ccf66b9fd80563fcac43ea08369ad97d0adc05a34ef62ddc3e0f6c7f825015e323b5b8cd29320dcaa9b30436fafb67a402d618386cf8f442f57f357a763abd41d362e36b0f77d3da8200debd601ced5f6605b7fe0cafec32b9d38f0a7bd836cdb9dbda743882a02a9740265e2604af68a005bd1603567c64543f787d1f70e0c8fe62c5802b9a4e17b003c0cb92de4db0f05cf466dcbc440a50213600c74ac7667ab5fb441cdac6ea2fd7b9a72f17362f80aa5cd26af99224b3b030abc (by decide +kernel) n (by omega) (by omega) (by omega)
      exact odds 520 271 380377 243 0x2c405c1cbe31c7b2a7d3c5c436aae286cba6af31a171ab34aaea17c167a427a7ac4a821fb192e96d2281cb37837f78ee778d7edfa6dd0e8cbc0c93ceff33e9c0df6a84216bdeacce72af0e5d4b8435af5d15c34f83c6446a9634cabd111f886df31bb4482aad6d6122bb3dcdc7cba4bdf6ee4913a5304bc7d81923e3dacecbafbad92312b44a7fd92730e1f27339a76dca6c351f85eca00c441318bc946b4faf00041dd21d1472d9015ed888231b5040e7eda8efbb2325f099ef04c6f6c667567ea3287752aa8244abf9b780fcee7d6323f553ea9365afa2d7bc826aac2a71f771eddfd0fe5cb6864fcc72b1f2ef9380ddf4f399c5cf644f8f465d51d2e07df1faa824a72572c267cbb4da9a4c3c86db7ff17ce1ea0e63a7a387124d2536773c1065ae79298bc277eaeb366c5a0499a2e15e1501dc058a21e77f20a9540d9bf62896a1d2c1fd839ac098ab41b81b9fa6aa9aa5563625617fc51310a99aee014a8606938f3798d0daa912d092278824898c0752fa72500bbb29d133b3c2734f5b0335b945d2cc6d723f078a9f8c8af19546e089566b960f859682f939d7bb5e2d0d17a087f5bc34654d0b1cab9a90599952adaee20dd3d573341a8bee4b519351eb460b18b098a826112b5d684173e67385cd691345b6df6c2ecc5ae862cb61eb0b82bad542f0f2f51ba568450eae69bd8baf50bd93139137ed286b8cb1ae4860a7812858be5d4c5c46346786a1b098d394f88bc92cc93980413c8ed9257f3bc6244bec2bc661c7a2c0b26b4731810d561763567ad856f34990578a12748ef1213ed478ea481a0a2f6e1172dae76d7b4eb562570eb178eb50ce327e4d88c4df7ec66b85f7598fed9b2e1b1fe1eeb2732a60e37d8d7267f17d6ccc38d61c2c46afbc410ecb671c9dc79c83e8ee1529bd73e1ba05e04908477bd0d3c85dfe1692e5fa994240d155c34addf73aec8bf76 (by decide +kernel) n (by omega) (by omega) (by omega)
    by_cases h243 : n < 406621
    ·
      exact odds 529 268 393499 243 0x28c8dc2c5a51a9de4623d10198a4558ef1e18e87d9362c2f1bd89674a0ae58929218719d52f8ea04cfca9dcd52e329e6364224a0318b1daac811e50240fb61f9b8c1c3b4809d39b5dd291b50b9e4bbbdb310578608c1d224d1d8f0ec77f31d4a175d0ef5dba92a4709c575dc80b7d20068858bf9506ef728326c3f54a1fc6d109701d8782b5feb233f5319791bc0688af00b0a2a5957fb2f11063a1eadd4f47eaf69b490cc7e72feefdc2a1482ab29ead2f89523a362efd7dca643c77043e6fcd58788c4390336c4856e55d8cb95cd08c3867d99998127b88ae7adbb0dc7fc8beb5d9a5bf3ba6c58d96bcee4a3ec165e2dc8757678d2558ebb0900a2907dc815b9e9cec8bb52b61aa4aacd1f3762f151536e4ef43bc486356535e510af891813184cd911f1391a09d35bb6abddbfdb8835154cb1ee3983badea44006e22f733a7d98bbc6366fb143dcfb5dc92eba2d6a533c8e4d84ded68fb0d8692b52cd97c1b63821da701d859d7741591505bacfec0c511b6ac907ed4d2b87d2e506fab9871cd0e07a700bbd3ded2e20b683fa37fdda80ef6c8a35622c814a3b66fd71de389cc16a32a209e0ca3673b206e6c595504de0223128597475d9d29dab6378e2ce53b4c851b1c10b321ba3d484e4329bba6d041b64b0413b0e8b5e9bd8779a32988037f4bdd4327f3d4e5e51bab40520aa0f7e5ffad4e6d1d56e362f6c465947c63b6cb1de830a980ed9d389b1147213bff73ee0cd5c2a875e6b4c08ea0ab28f445f26cf57a6386c53d88d8472399488ae98cde0d329b999d462f4e8aece2b7eb6d13e318bafcc0a3c91e58c0a1f85adf16d066dc624f36d3e09ff1c6f1df6e637d901887149006d4eb84299cc27803818e66f6495e6246f17c8f6e7f0a381662e48dd715c94b9747206f5f7c826f5ce86dfdc0a1a9f8e43ad452c7d35b9360179bef2fcf21e8668b9bdf21f9f5b713ff (by decide +kernel) n (by omega) (by omega) (by omega)
    exact odds 535 280 406621 243 0x5c70803378422de76c5e47eb53834bc95ee52cd492588ea9e6ff464f8e88e1f629b1bd78a2bf1cf8f01d3ce4b1c47a4694f7eae7fa8d7860ed523406842a08592b0ab31c5f66ece2211aad67c2dde640b2b6f2a007eacadea1aaf6e553fa2809903c14587728851c78a7ab2b78617df73ecf71e683d15089546c33cc65e6d023d55a28dd7cffa390e87a659038dc2e1f55c7ceb35d02ee67ee290345a6e1e3a4ebedc2cf1e2333ff6c3bf30620ea962171346099b640dd71f84eeac63f3d0fe97a9ac52d4351b5bc88940a785f7a21da760e6c0919fe8112f8cbb0eae735aed5b985340a0b74b0e73dcfec53e0d46cac018d0cc33f8b487b699efef038d7933167cc591c6e7113161e527d34e92d9fdfdddb50db6cd68b6b99adba04009995a01cc95a252fd4e67d3ecaf293ebb323ba7e8d3769d8a3e5c7448d98ec13000612ecabba0b310e530cd03250316820408c5e4f4b875efb204569e7ac01f93bfb11e1b7f6ed1cf0559108c55774ef23be69b08f2f91d8617be969140591d8226a4bfa4e184107da8167927e048b65968dea38890474ae2f52a4b2a0b71268437b4806b525aa3cdc2508562c09b0d9fa17a780b6855e51f04cb861797557be6b55d3096bdf49a73da9b0338f7ecb6e6444371a1d7ac738307308a8d474fd107b1e03c1511273f4d0a36c50d3de3d6adb1825e7f2212f19589a2d016f377d9048787a2260427b968c8fefc9357d286641c84a3538f7697c796a2546285ed97f727f5d9d4acad59aefedd4caa5d9e40a578f563aa81bffb794c0dd311233f594eecc950403b8c08f8ce091d9b906b9cd8161d0590c71508fa1a8a36adb0a0fac31468d624553f930df387c541b421f66b15be8f81fcbea5ccf119d59194acca505833d4e620fe44aaf6d0dfc2c49f7d0526b69c0f97f9cd06354b702f54963866134f917cc0ade1b78d80f6923484b2a984ea75adf (by decide +kernel) n (by omega) (by omega) (by omega)
  by_cases h3887 : n < 629641
  ·
    by_cases h1943 : n < 524665
    ·
      by_cases h971 : n < 472177
      ·
        by_cases h485 : n < 445933
        ·
          by_cases h242 : n < 432811
          ·
            exact odds 545 283 419743 242 0x3b90eac0ad2ffabbb650e46d52759315a20dc43e8a0ef3132f22f051fd536ff1ca0dce1bfec8bf13e7a2deab47bde96c73e024b51bd39d0dc7fe09a3bc385f51d31d29633d98d61612f9f0d486a5bef848636f8c7174dd46818aaede279d43ed709679fd7d05a739bc9236cd360667262e2a055e118567856d3762603137fd69f1345560bf60758abca318984c16050f81eae69912265d3b9e9f3e627f5793a907474bc72c3fcb471fc61ea628c88ae4bba7c4086da54d8c3a8c11e6716af5d4657891b50c423df922c21bd8e76620bdc2b6bd8a4f0dc82c0457b9cb6f605877faa95277f8385b795bc6d494da4232257cd350862a0e1a01b8d4980eb0fdbb513f71d54d226435dbb1732acd8c0df4ef8d0d4aff8e7793183145094998a67c88aea250d6168368d9ff0f4ee2b126ded3aa20f3d843f8d12eea954675f80cd8cfbed63d3842557792fac88d4140cb21d3fb4fd46da31fa41c40f82de9d7b04dbbeb83cd287d18d466dfea66b79f8c08e2f27d3b1c04a748ffa7daaef84e2837961d0ad02fb10baf8321c5c9f83744dcdba70f6f6ef98dc010fad20b46d98856c98ab87457c253a2636e9c8472df4eb50f86446bad480a0b127da3a7dd960835603283c2174363fb9b90306ea982fe2fec98f1681b2abb9d584c35a4ab4ad2b19bc60c5073bd1ef78030f3b22ade4adb93b028af6224c74490ee0b9b1ff7b0dbabca296ad47ec6aaba8f19dd851ea28e92c9257a805b00d7b947e1a10ada064d127cc24c4f93a1fc933bad95a7fefb3dfc1b46301952979ce2e0843488e37062c76a3f30bca80de1f5ddcad5a8c815476a5ea9cf5353619468d181db96d213a7aa0984715e0b8e6571d277b36b385e729cca7a559b569309f11c63b62c28c9f64cd2f5d3e5a3f72fe0fa671aa634f0cfe0677b0c7badabd6a7a919ba76d9ee95fc29f9b8850f733332199774f530e2a02f3 (by decide +kernel) n (by omega) (by omega) (by omega)
          exact odds 553 286 432811 243 0x138da4fe82e62ef45d41f29e22f87d957030452077a8c6c7ce4fff1d4c4154b5f7ac7014e95b5665678acc33de18caa7b2817f9a9942086ac20de97b37b5cc8fcca98d544e017223842e88e691d01968ff6239cfee7cfac6e55f1cc744be1331d6741180efdf55fa0c4f230917690581742e39c06b310e5c9d0bd0a4177aa209c413f1d05bacddb2f816f68e847cb9f0ac6888fe8250bb25a4e8e4f7d0ab0d140aaa9a19ae25df0bf1947ffb94064e7950b1a57475245ffbab3fe24ab17e007a8f79cea0bba8b6652ab70855cacab97f0c8b2cce41642735867920fc705bd1ea9091cdb4201192fa39677d74c003be58cc4e21fd5f19818183bc88a6cc6edd31d4d07a01c17e171af5979c701b2c46a8d0ba6abf99478278b1f0e790e82c6e0819aa5bf3dd4586db3370ede2f5fd55b0356579cc2c92c922e6beca7768c3b82ba946b42c3619c5c057a0dc214a922e55e0d66da2d60020db04b75e1469cc975c8cf41e4bd97fc3db1665314e056e89211e07763c40eeb346a954283a5b6b341d9d865c53d76e272e7886f8bad5805538eea85d06c60ac7b13372eedc41ef8f285cc8003c7e3173f8d9f0dcd9a6c8c62ca4844a47e37527207600f5c6e03d9cc75aa7befce2d7f315c82a2a070405587ba016b84c176b0318c5a9d8529808e1240ebf58003ba3afc49f430a08109da7aa1469ae787ec712c3aa4fe9e954b0586c770cdff45d2931492f01382316d19b34cc8836daa28da703b6c9c072c4413e75939067e9c34d3faf8a6ab8aca8dd9afc41b02ca4bbc88a697d8aff95ab1e0dcf6040e23ae34245093e8c8bc5c23d71b0d97fef671219cfbc0693479b045b8eaa9a5a7309d388e8af800e3beecac83ea9cca6be079f6008b89b0ebf07333f85ee1e2803668f2649689080bc6ad43179aa6a8425b59a1e6ab42663a555b3fbf4041aa2a642cfed779c1c07868a5dff2ca6f8c245453 (by decide +kernel) n (by omega) (by omega) (by omega)
        by_cases h243 : n < 459055
        ·
          exact odds 562 286 445933 243 0x1569caa42569383a3fe6fe37ab2e982e55e5be776a6f2ae3961f09c1da4fc470a2f216d07186ece70967ac77220928b05cfc2700faeccbaac369ff37843460440d45ab6b94383a1c7e6c66262d9dc6edaea40ad937e68d4a3ad9f23d4a1718988f5a54be3b59a3b188255ec06431d0f040b01d1aeca81b18ce1dc98939aad55f80f95c8e0dc076d02ed7d41115515868c08c53c793678a17cd1b40d7f463cebd12847562f58e523f5a28db5350a58e40ccf767afa2eb5fc66c560b89a4962680029fc3c0db3b5af9312d0838e953552cdbe302468302523486b1695e6a355538dc171ac273319b7fa5c3dfb2eb6ab08a292df56fb75068d5dc923919696b9053128024924606f8d8b3802da76f382c328cf7ed9b73f2822e73acd6e6031d795095c83fdbe08fc49967922a12759d105073e2340bb3768e474ae5ba60f51d6f91559b6318fbfc0b59989e80c56499523155e75a08623f5bd5d92d501427cbad63886a8bfb2c53c505151b0e86390b12f7f7e73845931318366c2a4e639cd545ce82981fdbe2cdc33e2f2b7cc750ea87ec819a93afd2161677cafee345400e76649b3e17ce48982a422525f97cd5c75c17f955620774234309c49bf43bf03f15f29bf815dd4702e87e24e550102f6e547e6202e7d055f5fc074fe8316a03c275f7d1fe8926f85bd2b04520eb371e445bb9b8e0bb4e1d1639d9bf668c1992783f07022f40c0c198d02eac48e6dc9219196fa17432cc419d405f165e359ebc14626cce2e95fccae5dcd999b5b1dba0033e6918536c8551fa408a22a93b61b86c9cf62b97584ac24cf23a1df3bbfc8c34a4687aa3f26728cd53abb07c66f7a260aa0d0b71b468a4259813038076f85181bfb887e21983e3cfe4329df7d2f4c78a780befca84b8746cd8e1b212eb6f5fe4b11a11791df61852add6370402bb5f68c576701accd2684021dc4d75f9f7364a080100dc8657e6 (by decide +kernel) n (by omega) (by omega) (by omega)
        exact odds 569 294 459055 243 0x7bfd83c1c11150baa4de7b481a9ba09b267cd8a1a58052ab8c78c7380b32690fb220eeefa6f18d7916e1e2c246769c8292557b850ef9649f704473314817c89e8d4ad00e52edd1a7d5848ba21b47643e24bb7f723b02ddeb476deffb7ed8bd582083ddf1d7b2254ccf699344cb31f42a0d72954bfaae2ee89eae1d98605aa979a06d2bf2de9bc3ca4344ccb06e144d79283db2823050db4d7e9b17a0bb9693648c9ff9a5ede43ff50e927cff6bb8cffb60c6d4237fd8a69301c962ef1432cab51febad455429e021551502143c1f7188d690a23eecf7c0101e37e7c3ab727f8f5313b23efd103754b780ba88fd624b57e96f1db1ab3260a1d5d00e806e7f5c2b41980d35cb3a0a0b8d685c3a60b749e0fab49e242eed21b96870cb4874e515a16436ccb3045b0afcf5210c42c0062e6e2c5f4bf03b3551f3bf61637c5314d3869c88fad19a301758bcbdb85ba85db1bf60022528033409626a365235ccb9824ccecc24db7cdd72d51d13feefdb67e633e75aee797dfb7b2bff642efe6a1068a08116f72a7e612f0ab940ccdd3db7acfb8c9ee66648062e972c9a3bfb2512f803310f002663b1e37e4d60cd2ab6996ae10f210a8b658466cc2e9b0d000dc729eb0f7a89e983f9d6d7042984655433c7fb10e6ebd6a6a91119d2eab6882144426b8b1f78d93c3aa2ea3b191424b7f94c6be6a06651f8437339cb5a1225e50b5dd40be11f4a5a3abb67d5a52ea8c0f59703a25b09dcff1586626e7c19aa943d7b8d84c43a446ba5a89e6005f81dbc6b4d7c76bfa1bd18688b56b3d4ccac859c4ba386ea15b7876d0b445951a309dca1ea243af28fa82603714b361bec35354c0f2001b199f093759a5be161c6a104dc1a409742ede9c14ea3e2013dbc5505685e6193577a8536bd5b434a42308e2f5c905eab8fd65505d48623b1ea26f1ad1f71040166f8dc8af36051e5c87ac58ad85931bfee158346171 (by decide +kernel) n (by omega) (by omega) (by omega)
      by_cases h486 : n < 498421
      ·
        by_cases h243 : n < 485299
        ·
          exact odds 577 299 472177 243 0x35634da6e4a0a8da256f57798a143da57b9426671f77174d2e3337ab8762fe66ba9bad0ef00e194e238eeda74234528e872b5cc74a77f4429512444d9db9ed6a8c94dfce225525dbe84c813b4f4e366dd80ba38f44c84c4d699771623c0434e7503bf7cea67cc69c51d26b8e87404e4f186f92f7e6fe2e5be72e3ff1a6fb32d94f48cccbb83bad9269980b4fefc774d6887124353f391ebff654b2e98ce5fe578b6a23f9d7f4e6e918ca6f7214683e1a31393a49eaaf3b45574f76b327efcc897fb10732e6871522739a191974cfa23bfca6019825ac8b7301fe732f7d022cd74ac8796ae7bcdc8c817b40355fa28bdcc05c97e218a9e1064b1a2c183d46d9dd3e9b10a72e190672957efc4addddcd902d188313345036886bd54efb126ab27217b07602e182d5fa5a6af7499f59bee21cad2f5a8e33f01138b69f9948abc08398a868ec5c21e57d198a5f505629e5c57aac77c8a15cde3a77747199431ea4b954219a7ff73c777800ae43b03f3c9a45074906bf3acfdaff8d0e15900178886261079f25104daad91323f2c5a2ccd8fb22902d9d4b0c43023fce2bef87c116979c795ee4c44a3530000ba1e62c39b3cb3d0c2c56498b52cd194a3b469df854c9d11619470d92f077a7548a18b5007972e530c8f81de0ef56932201c9a4742674f0c6421f6a6c002f042c2b6b3b6d14a6094382fb1b19903bf899e82a9981212969e15452a4909a005cc31712bc4002d5ce759abe373cb131bc6ea9f539cc0311325581d7d12b1dfc66bbeb91793452de7bb78cee62239b30f2df658608df3b8758cd0c3910b9d81ff4966880454d8e319f54d2bcf51399cd47d449dea1d12b3d50aea7423ec1a80006510cb428f19780eca0c17882aad349ce8430f77b8a6ced5b597c4b505abef2da8f1726c0b00499382d59b99aef69847b770545be53ab992437ba9fb7076bea0394fec1b80affd5bfe7687063434bf (by decide +kernel) n (by omega) (by omega) (by omega)
        exact odds 583 304 485299 243 0xd3fcacc7cc764704c8fe4daf1442a00dd8fab410a88a16063a87f44b54428dcb32eb22ee01fc505ff1641898ec5c02f04190d8b1ff08bb43ae8d499b49530f1d77ceb4ad59c5a0e43cce4b630589b5bce4a77170b187b34e44054d9c61e49073105ce7f7ca48535c4bfeed0707f6b5f7a58d79f18f33e89c560f5b79503ac7520a8acefcf56b2304d447350fdb70acebff98d4343c571db4787821d322bff856819e9e3455d946a512b57f0d0b77d195d3cad0416a9e5557f0645eb3880f2b83da1be3bc491ea0e0e81c53eac05e634d92de2e26147d8b2f4589f8a69749faa2b7c1fc9cd2e3cd9d863a141cf077e80f67c5762fc0e38b0b88dfdc4a6f055891e89dae49d3e6eaa166678eb2d6fa40fd2113b4a14a9fa8f15ff33ede6beedfbb115795504269e33d04696f2825f3f247c7884f63c6ec6de0dd99a2da77e76f63c777f30574a56d3540eb35719401c3d193cf4792ac877fa4478bdafd3a9c4c5df82a6c0aff2d24269c996b7fc030e405c12c5d9e9bacaca4271cfdfc554edae495754668e532d4e7e87d715c09309ec742df33697c49de30ca1ef8e608ef262d6227ff20e4007b83c7e126bab84cd2cfcc664e624769e9c2f21d4c30081039ed4b367b395750cec251b11af5b19e1e63abc43694943ecc944afb874344ad975de00d74a5acb7ed15e23ab7c5dbc8980663eea43530e846820a3c99cc1c672a0d744fe06c7033e5ffee55938fbfba105d3bc71d5bbd1ca08291ec6601e5a5c54a1017229ca9677335364eb9ec2373988025d68c3c45a7acc84df2712cae857ed94594bf78d5dac530ade779e7dd5f5952928c6c581e6c0fa4a211354a4fd0d9aecfc6d941965f51360cb299aca266d7b82bd52585977856fdf5b29d7bc9d88bd8f8c8e25aa05dd3216424ef27b26a29d5d53f4fea2b834ae089dc7a6c23b6ff1f0e1c13045bdd0892242ac6cf29a50136949079f8179b9b5df9 (by decide +kernel) n (by omega) (by omega) (by omega)
      by_cases h243 : n < 511543
      ·
        exact odds 592 295 498421 243 0x3fccba1f53cc3adc69dea0d6dea0480a48b6a6fd291119a12551e202d3140376623ed6c14d18020c6bd10d4c3f5f186448982b3504e38e164963119696b129f691b8d0ed50bf76897da89569be49071da32e5008b2174d3a4245a1ff483a77c950c3a61eeaf063cd81b79d2322a8fd7eb56ddea1d57b0cf60506b899790be4dd70d8e3fa926503d7967f4cbeace1a0608c80a7f9c1ba48fe2741abcc0dccaa99d274e0662541a37e071ca16a66b92b06c0a8e4152b082204532aa8a17b21e058c5e51f1eb3dd4bb935fc87836fe597a59f7f6a01d7cb5c9d60113c791d663a5840d303af5cbc8cf42b09be39261a7b7bc1e5d6cd6a49ea50d2a8d97e75cea7150019bdc519e225cb7a66cc9852f97d85e5d2885720a27377bdc07a182d5107b5edab3da9f827e15d2152489e5b3c3964676ff6851881013cbd69ac1ed3c67f17c44b356e790f0720d2f222d76f0aa1a751b21bb104dd7c4dc2d78b735e5bb4522c88bf4a4883060a2359bf6e5e38eb1a84f3adc008315208d5bc2ef0d07d4cd85c6660d559d4df4958fc0bcb1941af212b14ca22143c36a7a985e0f5575c58f9e3bdd308084b9d42a91e65293b42c0cc5e2107c0f31b25a50e86ee6be05103ec02068e1eca4d623413f921911b62e8c8636444e6eaac3448fa7f5fc7caae669c1910a13824d90704e2f62cf9b85228990843d9c96886532f8057a805cc49695439283f0cdd27bc916e476c9f44e69d800ede37c35d938302e51bcb99d4717c268842533eebd8b5c0615a75713ef5b0477a5b2f965055de693693ff82dae6bde5c8cc7e40dd5363b9776d22ff06e4375e7709b9902f0376f3441f7f2f4abb19379d4e6a5a492b6e2cc857ab6545281f9dab828eaeb6336424759164c3069f5d98220a00751195f2b5ad61b1d6e7b8ac2cca887ab4dd3ee8c253c72838d83e3d6831dcf11e23b4cca5fa250934937dfc0215ed6ee2b70d8dc7f (by decide +kernel) n (by omega) (by omega) (by omega)
      exact odds 599 307 511543 243 0x2323d81826a220d87946e4cb077ff1a60e9a76a431dce8cf5450d4b258de5d6623509bbd4f48e1826261128f12631e5f944a8e9587ab8a614d4c250803cf335d398088367bb7e8c3b2b8bdc46ae339d6e68ef9bd9f3f5dbd96c467a6cde49b9716395fb80609db03286064c168660c23ee4e2c39afe27ca349c0cf92f367665ca8938799e91a44dd243de444e566283131f5e31adcde1ec5bef192b0c8fd7086996be8b97a0f85ac85113593fe61996a21ed9ab183605367b21ff0e9767279e3f2e4e5fddaccfca8774012454eeddc13b144c4bbf25088486460a20e4c0d57fa9bac4367f937f663306175e0b94cd8072f183643e46b6ce2ab033631856076a389ce8c6b104847d1064e46b03f561c55e331ee34d1c241a04c2078c39f6af121bb1f403cd4e91979c982a0c4323372950a78502dcdaa8cfa6fac4a4851d12e5cfc54a4dce4736a016c90bb3482b341d459401f695767864814acd2e937bd6d84df2738cf364d685da52d66f86130cf8be708024ce8166343fd8bee1859d43d86cffeaa4f31167a342e330d6be797e99866b6130e9fbfe1766db8615856493a0d00b4849614e69d260148b36d8f9ff589bf7ecdb18b86da21c255fc6a0d5bbe5652cade03dfe2bb5679f9ed814d8ef80dcfac50fb91ba793211d77098a61e290dc4f540d589ac4de247138dbfe6c6497d0c51236bf7c606fe81c705c8e3930fc12e9e1f22ca088134b938e4a6f7f7d8762fa79ef28a8ad6f06384a9a7c6b7fee84a17c6fd51efc686619191764911aadfa45b5b0eaff3349603f33bea71f82775276905d07a1787cc77e423237481d5d203d700ba58208d115f7fd715bac6344ac2e771b3f21df24862ba7a63e94991d540ec5140bdc0d015d2f28b5b38aee17359d359b3b710dd369a868352454935388bd3b9638a9b6f45f5ee21c6f6698b9fc410caccb0c62ee26b42e9768935791ea907b400213858547f854 (by decide +kernel) n (by omega) (by omega) (by omega)
    by_cases h972 : n < 577153
    ·
      by_cases h486 : n < 550909
      ·
        by_cases h243 : n < 537787
        ·
          exact odds 607 313 524665 243 0x195e42767711b36831f260a08fc45142d56cbdf7cebb496cda2f8cc97f617cb4e3dfee5e8321d79053c045bb2c110ed7d10ba46b2383c441081d4575f2d2402f527d0177e2fb516d2ab252c17c388cedb4232b2e347979facf320dc2284dc6fa3fb0492c298490523bc720be2989de297494cb670a3f569c3e15743fba225699b4e88cde979cc491eba9b6267cdd28c6bbabde70440a0a771e303838f0940386576be8f99893f5ba2a1d74cc65f26275830571d9d3136b66bf0a03f12f11c89eb32096d934728aa972ff3fa59dd5d84432c0131953069d14f200e83d3ecbed08d84f72bb8e859c304d196a6dadf923cab4e8cda29569b6f9cac904509e49c687f3a2b3a5f8fa3e2838c9835c609be1b747f025fe1b893043d704b81e483ce838d5509afb6905e0adaad38f724535702628bed5118859008695fca4dbad60bdabbf967831678f865ae7ea5c37d17701702c02fede6d2df8f75742657bc2383f06c373d8b33a02e9266ac7f9d64e76d1c243502d237a1ccbd42474a7818ae9aeb1976864607cbf63102ee30c79a6681d7f03dd0758b57e42e19b0bac3ab2b3606f0f880e1e50e340c36d4aae0acbe6e44a3a0c5e9f99ee6a697e1a9a76440ff6656e59654a1fb703f2cc54e97d8e7291af1e620fabde1042a62a3951a9340d801ec98fd58de723bece40cd0111a8e852b8034bb6f3b042e3bee71268ff3c2c5d2fc330aeb7e4e85ddbfba34f27e4aee2598ec59b24c56be39f44cfe564a7142f0554e5b00ed6ac0522b52b015b20166dbab489f068e5b8ceda76e1725ca7ce1f8d992df7ba5e19a610054d3bc787db21de827bbbee0c629a73048e8093938120618c6c0aba7f8bbe521ddfef789a0b17d316e81d798f821f33082f4ae767876555339ca2fca2b85c2e7c561b54d3a6ebdbc09aeabb516bb3c63588c830c9d090ae7266407b4234d9458825ef8fb9e572df7c9a12832088b22c1ceed95d0 (by decide +kernel) n (by omega) (by omega) (by omega)
        exact odds 614 319 537787 243 0x5beb43bc8e7059c7bb71553857316a2c86af2bfd88167aa079fbbf46a54f8c51010c4b5b8bfe23619f56f14cfe2d16b6f0bd2e232e0f899beeb24029acb3466def99d9212f600bc7a69f0334895f998488d3e3c4aee411be886278e2cac56c06650e95d828a8c370f7eda0666795ae39d84e815beaa8625d10fcfd8efc64fa34e284fe8dd9bbb820d9f4ff6cf49e68e00e60c3aa837dc3b7096afd897fe9f7e2bd69d6143c8974526e86651a6a959872d1c325beb519970e20b4a3ba67096bfcd6e92690857d99a66ff7f54a2a4cd5ecdd82b820466d5f4de0780fecb20c7559d537881d72da5c5c10fb609d55bf67de7893bf841f33a2524eefe8d2732c5cac0aa2fa31366327c0e4e712bf039c4549c68daedcb0a919affb343a1cfb93d15a76915ec7c0dfd5075f988771e52fa395731754ee775d3d0384485477dae7fbc0f3014e8373c8e51ce410f5cd528bde0139740c557bb4f9e6aab9aea2d13675840b7500ce1bbad55eaaaf0d4867a5a07895f5bb64a8ba3d8af0d49a81680c23beb7684f8b4ddf2c972deb7589bddfcb6d7496cd4654fac9abf17f6bdb9694cbe343fe9bf898dedd7db71f4c06a2337a369c1e6072b4101190de14909bb8903eb027ae04107329057dde15087c5bcdd660cc64d75404a8e322b66b76cfd7fac4b18c5b2962c33ac661e692069464577c296e0b45692c75bef6347872b9c474600bd2436e9b689136588c9c6b5348c83a4fd07cf83f71f075d5152efb8ee31bd76063b96a94044b854d6f465e1edf816242fab210efc6afec7b0d14a738b8237f827e8424f69ae43e47fa32ae791eb8bc2d75a06f8cf06f6cf545d818223a8846787e19b1da42113a64c9bca427c5c47f043bbda17cef17a5f604565bb445f4814b31b9b9bd68882abc21583cdcbde0ce747382fa9daee3383a71bde1ff8f85f4dcf6ff7c65212d3e6624cff8f76d4acf50349d0ae11387024fc6bf8223fed (by decide +kernel) n (by omega) (by omega) (by omega)
      by_cases h243 : n < 564031
      ·
        exact odds 622 320 550909 243 0xa3157f04e170752a1a674f9a118c530642aa968b1ccf6f0ad52114fe8971cbce94b08884cea9d340cec4850ca62d895bb950e3d51f507a14099cc96e385784fcf07701400fe29388dbb4d54641cc851a16ff091dc8acd3288c859e9dbafa7e8d1cf3ce110f12112e60e64af4767cd402537bc8667230de9b33f0422de4c8f4a3534dd6f87c160658cf7db944768249cbca99b3bac81cc214e7a4dbd73d11f55dadf9c0952c16639f8fbc6777fc8bba220934ae58a0f8006a10b0ee1560c6f773de51951901b11f5deac1b13fbf4c704b8527686111c73c838b2ef8b9c7fa8a22d06eb923ada2e95267f6171db469f7262c3d8375b989f23220028c1db2b2fe27937aa97660d97b67e14b0ed85dd27cf289081cae24f5649e586d1339a4d68256d0b1637820b76441093de1c908db7feec80d2e5ca2621b3248563c4dcc633e6a6e723dd8c44109883e19ac1b2c79d9c51f8a0ed97a28d091e92ca1e3ec6c2565dac23097ccc95d46dbadb2584a9fae1cc8cb68b661559fab3c29da2400e1ab58a03da736b148daf82dd627197cc1018808fce410962ed837a7bb895dd445ca89a870621ad33809ae4d9f6e00198a2b3323b1daf391b641bdb15ff986ead6fe8f154e018bcc099ee4c4543b5ca2f1b52b85ee14489ef665de73ee29cf343ef838f3918c5c178286832a9c95ce448294de476c9d241700479f5fedc47a14f4ed177b040cf636a6700c61baf41425c674185a3b6ba9610552d7e6395519eba405d3aa17b6c9ff8f1b1cc659ef2831c2268111c1698a27fefd1fd0e71cef7c5d43e2beeabbf505933b2f37bae595eae9b84fa712f653e0419a3d4c94ffb226b666cc3fe39f78fa9691b1a3310434c9d26fe44cac3952d01f872de05d5332c68e2736b52746eda8763d2e0448ab63fab78b5d6a52792cc8fd38e3a39a71a0e5e642ef72e1a3810f3e3b087ff86ba8b3a47ee28c9409e55f2790ce047973c608fd (by decide +kernel) n (by omega) (by omega) (by omega)
      exact odds 626 321 564031 243 0x9b3ceeaabbbf818b931b35a19f13a9e318d6ad27498bab917870dcc37fb864e61fcce4654e1176f953a76fc1fd196f384d3942f3f75f451a4afed7bc95936c7e587f29061626b5d7eb6a0e4d14afc94871c17d819b38f04f5ce234c373a8586cc77d45e26586f6348bb5f0c269f03410ba5fd37ae38168c02bf77463e46f89005d1638f829c2c68361da9cb98a01048ac7bf91a8e04f728f1ec367ff9d85b13646617e41ab9b840d46e9f95c9424e65c94a68e40663b5edaf305d7cc8e06126badbd5a2b650914461fd6f3c315019245366d3f2da94b046017a11517e3a4ac729afd745e31edb4c57cc50e13b8439016a201f6ec5f22470731cc14261d3951f073fdb09b496eca3d427e8e1022e353de5ed3975c0fd476fd0175cdc1d67827feae4ea84a375a037b10840f769c0b2dfd814fcc9ed9b1bb682506268abd5524a80b14c2190fa7f24374dafcbc2af897e1f39566b1320628af5622f8ab90953060f02ee96b52ac300c40dd99614df1fa84a58b8b2292612297e53517b4ecbb1136db14528e12bc53b772551b9bf5c9f8586f2c77c126359006f6ee86d45c76acebb9d7bfa6f3b60840e6c4ab29fadb3e3b33c0d58cba524b579cd36e0d34a4afc2d251fb1653078ed241cfad2459f3a76143296c8ec2dfed5423ed53fcfd1f80e555a313fad38c9bfcbeaacb7e5063c138b18f395a486420e3e3b5d3a835603aa2b9074a33af1d55c821f9f60dfc74c095155c20462956b39c889e7099d51eb606b2477cdca30b5bd0559e56792bd90406a78ea32466e8a9fef4b5bc8811915bb27dfa0b868c1373a1c31a69b1b2bef7d92445a74f5680a96dddbddf95276427a9702362b7faa6215d7f6553eb265940259de4463a70e4252ebbad39cead21ae1fef98a16d95ed30c5b464e4a0158034d0358e9d03ad1b1b52218ba2f8e37f12aecb0604f7673f2632647981ef476bcdd591ba8efaf66674543800b6d49fab7 (by decide +kernel) n (by omega) (by omega) (by omega)
    by_cases h486 : n < 603397
    ·
      by_cases h243 : n < 590275
      ·
        exact odds 635 323 577153 243 0x3a09e1602215059cf8536ad9fb09d3a39d3f4f54db4a655bbb679235d37e8119e2fb5ea8e3e481d1c0bdc1602ed9d9a2cf764633792183c06f304ecf6627547c80f4ef6119470b8175deec58c3815cd2a2fe7359a08987bb8e9d30bf0abcbeafca9cadb9a9357fe24d4652520f7b339274e265414264e4749028c168288f9e958bd36aad4c28cb0a3fd26ca5ebbd2becd3080e8cdeb2d877e33ba24b93c48469204d1dee045c194f792143da0181374508334d1548769ef6289521b410aff6bc44903c5915187f9dd3ec96cb175681177ab2a6a8c5257f13c3665308d0a5e686639b9d28265f8b34a4b1b1f5469cc9ab4888ce9afc3fc5b0e331d84a15714b1554fa9663e5e8c800bb6af7971e6a29982e560eab70963ce6e7bc774e3ea51f696cf7b55e18ac4f5a2b7797f0c77498ed21fcaf797f17413e20708a861a8a64c69932960399dec559742e1d365ba1b53883d49c97bbdf04998bc737477350d0f1e58fddd586519ffb7c1f2e8060536270cca17591df1ce83072562b4d0e50b93c17b915c9284881cf068e986463e4b34c2f29fb8b7fca999717c7feade21e905cc3b9131360598e5d3dbfab5a4488b3f39c20259ece4bb01e2637f9ab159caa479cbf51160cb68792b33a559be1a80fa9e383002ec5ac9f4f97a1b2e61c1de285c810ec13d1d22ddc100492daec964f1d6654fcceffe69aa865eceb10409b71c6780e821f13e57c9da7b29398ece46cfdf3952e999c5e9663adb7be58b4bc4e190b6989d566790ba6a1ef3748bbb59b54bd77e8c1a5dbd5e8e61d058c0bd071766f6f1e5a8f2e5bb0697828f08c936e402945043b342ac92764582b330c9512a8283ce0ba2ad9ac08731880d788771ab7418fc52cd81e1b669a76377b38304e53e2bcfc541f95ca274d80b469f15f3b618b9acf3bebbacdec959a4c50a716f92d309b75b3717a8cdfbd8ecd1ee16a0c28a0cd232cd875dc8403368614cc8e21c (by decide +kernel) n (by omega) (by omega) (by omega)
      exact odds 643 328 590275 243 0x13132639da361f948fe661d42076c1c58fdfc66d294903abb397c8743c335a49fda6078cffa0eec328802f80a78cb67a06d5d4cde5e738d77b8fdeab2bcc0ac7d9ec9143890e63906474d115322d6b7254e1caa3dfd74b10e4b87f50291b94627ea7ac59d10c43bf605287451665e1302c9dcacb4cd62e41a3da6a1b7a95cc1b1cdb88c41c3551350dc7689f9469b673dce624c1be2f5ee714f45cfd12018624da75d3b397c3e77e19b9e0816dc647eb7fcaad4516ca7483c4e1d4444de444d522563787eacbebe9e30f140873170921021d7c0655476b9374b4e14375ad54568283a9687c6c1a3f397d5726f7f0ce641727bcc600b6504be08f27f8fe658dd90dc082dc58b60003f056205752eea9edcd6a61f6e0e4f4f5d0a81527acee6c7d011e0440069d90b7c7195a0284c7db0620fa8d9a38234871e47fe1bf4d64a91183ee12bcc9e8d1800fdabd7b7405ed8be80438bccbe6a244de58073337f0fef9abf854c25579746a0a59012c724ecc3ef44345fd094da5df4f6bc11fd757aae9174fe409b68298564934195de8f9f92bc3641a17a17e81bd484637e15186c4c833a68ee86c22009cd925cca818df79aeffce5297550dfe7c3ef5934bee153bd0e92b8614ac0fca131388ad93cd5817a2a89b4821d5ab3ca5aca975e2d324ede6f5697fbbdf1c15e18a04303bc19783f68f9b0c6ae04b9408b056e8e31c7cfb81b38d45f77c3ae73214e640a892c5b0669ae8ab02a4fc3ec224d06a430e0ccbcef7961294d94532d790945200054b2f7ffafe53e1ffae6cc9153686766551bac1dddc0def5fbf45f0a8ca2ec0a55f4568b4a19cfcba49727cb4223616b37c1560d15c6136bbff4297de9108ffb931ebf9d817ae2a1708672b3c5672261dd634cde7480fd472fb590f263919b1fff6a5406aa8f000c8e57ec8d24067dd76a28624fd07173ec0535167de24d236f6a7ce794c874101b5d7d5718a0e6a1930f2f9d4ac (by decide +kernel) n (by omega) (by omega) (by omega)
    by_cases h243 : n < 616519
    ·
      exact odds 649 331 603397 243 0x11fc869309cb3d02f1650d55b4b1f297b3b96f823f7405a6d0e36157bc756475d8f4b67f8e4979184701f5557c92377f73c72105a75e31b054d519354399c360bcafe383d6352f66d470723bc6f3a867396915b5bcff3e4c64ec7068a61a40088e50d5456316f9d919edcbb0c9033b270c74bfe5e30151d49f1e70b9c00d9e9011485ea56699e6a83d83b695987473c52fa485408f7d6daa18f07e8cd18b5ec2902a0d109b9f13e9848d7450ac19060125bab7baf3d56927751a399fd785832c805dadd5cae6740af870bc283fc51329d12475c3bf6090c6ed55459e20fc33efe2c854964966675c6df7c0ef7c90e77e011ef698060b7275a1cddc16204ca72217642d649c952d3a78ef483c724f0be325eb23551ba78f713c63088d296a6019b88ac0a4ca89f2fec03f25bf74876efbf1186d643045b61706ae4f7f1f5eeb855388c8b7446bc47a9f5306ecd09cb8e437b1d6128082ac1ba9e357579779a7fcee2e79db8b79d68e173ffe83547d37085d04044ea994530ee4f5890feec01557f0b9f1a4be604eb157d0dff08ab197ca97f24863f4db2cdfd5ec8941b536bb7b61a2d3d95fb436aa9a889f6b2fd6d6f3491f414078b90585a3e6b83f2f421c7a59ab1be0cba53f38d6c5d71b1911007bbddf4e2b4c451ed22b6bef9b4fff8d0a376b6807a126338c6f04d67ca716c35e18796e576e356c7f863b4688cbbcbb53cc28b1dd840480469060f5b895e2d763e0d8c2f690af76911588e3c5a494ef843572df51560aae8277b9f93ba42d9dbe081322557f5d725ef68e3e7377353a592f96e2f26ccf220ac72c4b16dc13b67d247d7fc4524480e7e829cd22530712a9e7de29941ed6c51bca08ce030cd325f3b681a5a719602025503b0b5971817ab4f6e3a5763723229e3292fc6ec1776c14d578c02f497302b5b6ee3abc231e23b4bd49d2d2f9eab1149554c7411620f2f47aad94938d53f50d6664497498cacd34cdd (by decide +kernel) n (by omega) (by omega) (by omega)
    exact odds 655 337 616519 243 0xdde94801caf66f1425e9b6a9904137aa16ac07ee600c95f872272505c61fbde263f118692ee887adf7d37428088bc93966258d9d9d529a9662e13b82ea4954a8cdd5ab03207cee7c89d448778c5cb23f81b0e4b526dcc33ea44cc51b32f4294f0dd8016bc73607381b7c7138c1ae9d01b65fa7195a876d8d31e1b14e783b2599876ec08e20cd39c55b8dbfbaeacdde4ceb3e0b9216c92d87211530973b791370defa3412828624c4300f2cb6f62205ac2771a9df1a6f8aa32fb818328fb8b24e86307a10b1c4ef62980fd7afe97e0e42ba37a25ea9c4fc32fb1c8c1eef21f6abfc7558b856e5da5bcd4687ce1dec4b3bb9a28e3dfc3093ca6c413da9b92c675844bbfb30539fce676a8c19a679618ee125f954345b158cedf8174df822e8e45272d89911acea95b41aa9db8adb8b8108430262875c36364d885267872e799cabfff44f484eec247485afa983faa1c5c942f8a3d318e1ebc02cf9a80c307b9248ade3db36119bd1ee665bf99bd12b9908ed7c35df6adf60abe1602c24d813f97702fe50035a43cdd8d6e2798bd8a35deded8555faad7eb4d6de7ca7d7892945679400283b41ba0d8c94cdafd2f5cbbab1cdc8dbe515bceb230280810f69f3aa71b9d7a9db5b76906729dc8a386010b063d414c16a61726ef21c5c81af70d38947b91a75893bffa5f2216842ac9024c0a63cfe456428d2bcc308e234a7a47fd877a4e0dae8d44d15320da4934755cc3dc3b6b2f0064ee1230c94e391e532d0074f2a46287a4b85c9a4d9f5908965e3292a103e4dbe5cba65e653e177948ced2fa99c9d2da90f8c33786ca67696bbde19266f16a00b709c4b0bc486898feabfeb961c9f0b2383603ffa6bca7ff166667c984621dd77d0baf573e03b2eec2c1f3bbefcc5d69495b03d52bf37bdfbabfdbeaba044483336603978a6808ed6577264aca785ef6396bb2fbf79434388d72fa7d36b14a1f239e63db5e5d023ec6ddc774547e27 (by decide +kernel) n (by omega) (by omega) (by omega)
  by_cases h1943 : n < 734563
  ·
    by_cases h971 : n < 682075
    ·
      by_cases h485 : n < 655831
      ·
        by_cases h242 : n < 642709
        ·
          exact odds 662 337 629641 242 0x17eb975b6d09f929e77c6ee9ff26d676f072c9c4ef635d8f3c1f74a82ed7859f415465abdb48375d8e73fdea9250f699766a2ea961e8519317ea185aa517a7c9c5fc42f40eb1650a380793f46010ad3fd58ed519904a0d2a6288b6fdda03ebf1293d3904f2f923eb1219d74d784efb0ee4cc8fe16415524ede41c4e3ccce3738f080f7a9141bb118bab528be2747a403e8886ad7db81e8d4f27094dcc9ae0db76586683804bd0f3d6a2f2f189059248045038bb30d3291ab28a2a8d3712c4ef1e97afcb36f7c80ee59ddb1a4defd1682a784f640dacb84eafc0d5e200d0457326c7b3bde44724a626176b53941b9774d37c1d6436fe2417b1c535c349e3e5fd617d5949118fa6608757a191a6c109943e48228efe507c2ecb58bd6e0920c4f6d90786aa301fd9cd125bceb544609dbf5adc6f22333747b512bd0a671cab06b550537d3b0bb447bb6acb5d0c9bb757817c3bebbe7885cc1a95606cd8e653ed64d7e0dc370a3b61562170cbd2264d7806c51a092f6142418c23469d32ea3141d4f14dd52621bf952aa12e631b91744823e9891dc8ca0aee9a4987a6126ddf61ff0f22e0ccee5d8451ad2fafa0c266a9b7eb747c044646d35d5f530d03ca2afe529f84e15965671cd8be72901119b4c74276d2de26632e7432d469e62aba096b4c032d61d9e19d4330514c52d890588b1bb8999d7e58a815284165ae53c34d06e12a8f82bba457516c7c1d82878035fad55f1df9842869684a3ace9aea277fb88e039b1700b166e69046c7e9808e5afc2a1a110aca004409909152b4d8cfe32fcc2e0f5657fb04bfcf66908505f975659b3fabf56f0f80f602e84f49dd6b60da044070044219226366b8e1ca9b450ddf7940759066cb10fc20daa3f3ab7193ed4b0eaac79167aafffd00847e85e631d48bf4558c7ac9166bc9d85fb15baa5af987f993d4c18c09337ec241deac5d308af7b02b204cff9eed50902f7db611c43cce80 (by decide +kernel) n (by omega) (by omega) (by omega)
        exact odds 670 346 642709 243 0x35964995fb22dd88ef9e301a80ff36ab2b1ad530fd5c874367aed3620a9255903d17e8923be3800c971bb0f09eb1c2bbac8c64b41aaa3324a4d5d7ddc2107b7d887b4b301f563d746fb7229152f7d216d348560f64c34b3f0997c34e8dcb456cfa9619047b1435911176af9a41916c1f8ac9b9e907af17436bc13b606ccdc236472f13cbedfa5a645807e7946e1e11f5f1a78315f8be8a95837159900e4ba1b7feee1c6bb80fafa01f633802f5cfd52e043831d5121871f157c8539760dc31640c4d623def3d1de6770ae41a523eab78cd779ff5e40918735c7c8e0c9f65aaee1b6cefd9fdeb08a8ec618cd37e3f6d24a1a5fd2cc82fc4ca28a7aaa3b40cdcc2cbe0fef7482e71b301dfc9761057c9bbe2fd35f0ae4a28cc0688eb54e76de557e8ecdb19f2f0237a956c8e967770b03e291b40c616fb7c7515a0d7220e81abab08b0a3b532b8dadfd3f6d5a06e17adff91ccb2d57f423b6eb555f09e1087c5355f75e0e054307692df1a646d90042b3eaa44aedf43d72e6999493e0438dedf9b7d82af12a1d5d1a9d0ddd8b69fbd40fcb73fe803d77cdda6b7869997736e67779abd4ab0bd7aaa8419c5c6d104f8cb35607a64ab706002246c3064a04501f89a11c659c728329ac939c3e3f0770dea9765601f1e35fe02e1be3b0d52dddab07b7c2db517c38f88e61a91c621cec4f2ae495395bce5b81a7f829828783e8056bcb976359236a0b89d0f51c299db1cd85e5c7a461a3471f44968a680c642e4148bb90f81461bcf44ad657e402d9dbca7844860ba761b5661a3ecae2a9447e141b424e0849cf86ac77d63c7a90b7bbe1fb4cc83c386163f1a126aefd9b4799afa202bde11cb8eba090cf65b59084653445328480fc89f309b4a6f0d273e27747c5ddc5f10544d680b404052404e2a8bda000ccf3e0ecd0ae68a2dc0ec17b44c401fcaad24cf98e7a3dd4b169a6c3dbc8baa6bfd3e6fed55a7281aa26ee8891df3bb937630136c (by decide +kernel) n (by omega) (by omega) (by omega)
      by_cases h243 : n < 668953
      ·
        exact odds 676 349 655831 243 0x8a5cc6379a613d0a3ec5457f0a6508eccba4af022ed35215cab4cff6ae5c35501a6dce6e1199824ba7adfbe071d9f4df294960cefa2ba19170d9e3b5126ff592c6cfef9297ab7bf7884f9c1a557d507dd1c423fb2fbb593b8f1f5151c3fd486402b46480d7552777b9d6f61c9b810cfb4323e6a8052b59cde547fe4ecbb9ec4977765a233cf309256ab4e3b62263b5746c2cf10ff6926d235d45ced4479a4517e20d69bc5083fad43805a79da5982435bb33cd9e8142da978e6c7ef262e27f93f6620151402c7aa08e09e44dcbdb0734fed876ba9ca1ea73947c26cc972a29e4a0caea72f34140ee3410a080dfd063f56ead4aaf4ea502abcb2f1d2396c8eedf97d5e3f2105b7ba8db219e89b48e92a8ea9bff923242d313f02a50170ced8c0e65ad91284d52119a42011af390e9e883290deb4ebf0dc03df27dd7ba4cac6310112ce7dc4572f02b718459ed96ac1223b9759f45b51e090fec4ae608cbb2ccaa3cf7d8da81adc45fe5492bfd7aa307e96b4746cf1deb1bad48c94fc5a5a8c129ea31947b3591773f4aef16deea804b693698ca1a0c2138645cab5d2b5d9490ad60bdb0e81ca383873924fa777f208e1e92ba5ec98b901fb65ca069ff00f663f15e88b59764043d19be22f4ac2da53eddf8a41371213d292ae3c89424ab34a8fc1203c0e12a2195f273b40403d28fbb6415cd0e7a977167f63a0dd48201e60c871a2448fec297f6e33fda37c86d8a3e91022adab8efecbea0b071c60f2c0b4be200add569d602a7b13d455d9c36573e24fd896498416e661f060cc96754d33b4d4c9e723e70359cbc454ab14e5140936b8315b55e692b45df71696c1c3d53dc6a8ea40f744b01a8719d77adb0a7e6a9fcdeb2bf96028f65d24841407a080d121942ea945c889ea714ac94f537a7a56ef73d7bb900323850d1e995a81c0cfd24dc4d74f4817448d3e1ad842c31f2af3d39a7417210a2f1fefc4b3374e2707a16604b5f4dc755f (by decide +kernel) n (by omega) (by omega) (by omega)
      exact odds 682 350 668953 243 0x1d5236d52ad32d84b2b4d98f2b7dc41596b7b40b91abeadbcbc357d2af143e0a456c1925a8169e6281b40d05a74214219b366e6739c1baae7588dd370decc33473c855c14ac31991737f934302675268644e81075ec0e61fa579c220f1cb0b9d17e41e40c76674e96ca6f34bfdb16a6cd9e0fb9e5294f3ffefcb5a6c3e431e3e62d9b0288086cc04f4883e2a66648de39acc378078cebf1bbe2d90ed6443044dbe8072c64d1121685abc883dfda01c2638471be793b273b016aba20f3bbcacabbfa6df3111183bc02fc4ad1b010bbf673474991db9651510b231071b182a5909e519908dd1c317460334e4c1e4826c44d02c06921f88ad6ca88bf59579e4f970d5e9efb6b1a088f4e28bbd2e3d9165af1ebd86f1ed42e0f11fa38acf4b6208defba82ccdc3a89118fabf7834b7afc88c5e88e2b5cb620d2f9e4d81adf02e4201249f35c0ffa3344efcad776ea3a0d2273d846bced95db2014711cc024ee14a7ee318c3e978637031d2335d10c6e79adda3de473db16ac7374fc4399f51741dfe52e890a7175bc823f5fd1369741469c2887ab88ab4a921c98607c827a227758ad968292c8a61104e998e034c6ec4fce20db0181c16eca564153bd3f9844979003112a2704b0ebf75d13fc785d19625b4d0ee68eae1cbcb8c4c573adf3db701a300f023dd81cb17f03a12812783bba12dcfe8c8713679cf0cc74dd2589d72f3c8d8120d045a74eb0a9b5a0b17c5974ff58ae49d7131f39916dd22400fa7060fb4cc17b70881524a1a399d14ca9ab3547876aee3aa8eaf2f5059f7c06fa918de2464d8dcd80162ae024a422843033f7e9fd372adc7266e2890a3419ca78f5cf739318646faf21ccd16c579ec4a612c037de1c8096b43b4a778a144ff7bba6ee2f4e0059342cb892b4733a8fa6a1af070842c49c19190a324936a32e713217787877e08add5c762f8ace84124c7ff85279dd01ed00a7cb18558bf95a2635a71a77319763c1dea0e (by decide +kernel) n (by omega) (by omega) (by omega)
    by_cases h486 : n < 708319
    ·
      by_cases h243 : n < 695197
      ·
        exact odds 686 355 682075 243 0x5a73847404f4003183dcaed459ffa86791973188378e37a7322237e45128be86de0f7edd186416e7c57b1b87afebedf126bd40680d798e74dbeac565dbc79f8ff57412772730ad95a6149762f3b8d09a78d74eec0f5d3fb540bdb315479ddce9b45d841f2453ba09133f83ff3075205aa45dc765d45c6fe78df7563c70adde9988bc2acb07acfd09d3611803f1569b49cb054c31e3d7c90537df7a87b19d53866e713fc3c5339cb2d787463c16c4f55087cc6d4f1ca5665befc69c46124ee71797ffa8550d85c18b25fd0fc0aa2257b3b51aa0771b6b808c0994cb660888ded18a68b5d744259517fb3414fdf8e4573f3891b02da65256462d37f8f3a41f415c0beaef90e6f856c780354812cf3665ffedaed826948cb5c2c2faf8127ddb50c00a01d2ab6ffdfc4d7e6683df2d619cb4f55a6b2414e15c21f3fb7d8a889e70f19ec8e39757134dc29c3b69d1f28aba69da50ec65cf670824627461bacda397044763c792c1b66c050e1fd4694bba866973d180d7b5e6733d635fd9aa1f400ebff7cbecee68a5a562ace82f2090a9f438545e5b6d6a683d7b83359f842cb45f644aa6d02b704d265ccd923685478ce8ace308565823722129b893c1d909029d204542f453a8690bb671b064c502c1c72a2bc30505b9612ce697a25f87086a2a122c5c52f2edf73f965037e506d46140d3847996b67416ebc26230d75880d98b59a21cb5e018fb00cde7535944e6568497fad1370be22e0e53732b902e37b182407d328bc8ce5c3a92f9eb943b9cd254529df051eef3964e3a80e6a2efeebf58e573442c93f7948be49dc7997fbb2414ad10f98da0159fe26ee48efedb02dbcb556f5a682349c4ea95ef0c07e3ea7055ce225e1bc3182da59d63e79246115c35f31cc6275ed17d9d20ad5dbccbd585221dfb694ccd864b150b55dce3414d72f1e98839bc19b832222a27302dcddaef34f48350fe4485e89ec8732ce9d016d47ecc62710a28a75428 (by decide +kernel) n (by omega) (by omega) (by omega)
      exact odds 695 354 695197 243 0x835b74cdf11569a85513ed94715f936da280f514119d39dcbe56baf441073fabd8440b6da97721c9dd96770583fe7c1cbaa92a64fb5af8754a20d489d39e9f243bc73e128b288e936d0a7142edb00eca18b982d88fc04a8a261abb344e45426a0ee5404344fc9e3525105f7d19d92cc089407a7b56add6ef2cfbadcef99c16590979f444bb836bb48fc37bc0ff6dde8ce12c212e3b0f305d184300e823340d31541fd8f5ec6f61ac2fecad443fe8ac2e03dd3bbdcdc91ce67a113d805514aee672589931e875d93ffefe75f021c5f8f25e181f898baa2c210f0625cb78716da267a6c317dc4c9e2a659d13ea8124451b798e02b2c83a69f55235c8db9e3955609112394dbf28de3fe23315e24ec1fc414abf03ae60d79a32a2826263603838baaed9ad8d706768216ff704945f4adac312a5ad3ad773505d410c3935fef68321f1aa531df0084829d259530416b97db7ab07061c22175378a01e9e801676d929e35131a45b072e2843f2610bc68f9aeda503e8e0e41e24087de0bd7dfb1a23a530c2e997998c067e247c4b76d7859b692ef89164a0ea5880e35129e13a62043ec854f341060fb3f91eb06727afa90e5b0a52f980fcf45e262339e95249d6f3771d5689dad6cb6d931fb729448f130c7a1c21d5b398deb17ec74553f24be87fdeddf30fcfee2245dee8029ff1ec267d97dbe29c8830a656d61ce2d97df7d3c890335a20706b68f929cbb7c4051a7d8cb441da437ba25c9f042127c9ccbdc9fbcda9d51319f2bba0d18956bcd1f9f03c94839300440b1fac2499300df4f5851d922632cb95e4f3d3c7bdb31d32233eb1404538634ad68b06609d032d49fc7c4494d918761fa4d72ca0257fcd66edd7a6f551d54cab717e688cefe02648b25325a2eb1a94602e8f7cdac8e0be6dd69f4d3bacaadd126f7dd682fa5715f37ed44aa6d3edb07feaf5c7513a59f922498bc6bd5e92e36dd01e994c170bc7d7e0ae676f187b0dd933f0f6 (by decide +kernel) n (by omega) (by omega) (by omega)
    by_cases h243 : n < 721441
    ·
      exact odds 701 361 708319 243 0x12d0a8df99628751197a5c12ef5d2f243adc0b16be050325a2ee5fdfb1cfb21aadc7b52a6af0b0b1ebd030d9fd69bc02975e6a300f1c4c0e3b8811aacdd8903b7c65e91b1cd7bdc6388ab9bbd93c16f82b3b0b18e6ddd5478a5ffd8c1556158353137e85d45819c7c8686078f3cfff76da30305b60953759d4c6e4ab13d5259e244a64db3879fbb8ffd291b578cf0269313678c5ce616e61912f18f2b14db357d8b43ec52d94e5ac12c60e8e117b5bc388c6c00cb611497d6fb50670c24baa842938717381afc91c98ab1143d0ca6428aa1360d23876968f97ec101e50344f5ce4f18e32e95f8e6a89254df6c6e0a959389842cc2cb62ce6ddaf6d08761550bc4d8e637c18c0df2f14a7985d5d139ff9f343da68749755704b856bb87d0a352ffcb19680b7f059bef74d6416e8a0b83475206b540275a085ebc182c4fd9d28e65cf7ddd04099ce6d08f5a407aff8ebb82e0c5ca9edf02845887b7c8282b942e9305ef77439ab2c8ac777301accc947a9c44e88d1297404d13a89befb7f0182b74630cabed76e5f5424525106b36768cdd1c76e2d5e9e082a6cfe29f5cf0fbe5cf36472ebf2ee493e2c163eb70b33dc6a07f3e67ac5d10584617b7917438988feda8995d2b751ff1ed8b4c6921d64506dfd561a55c6c66bbc66c1111b889e1f32616922f922a46c9da79059c5c32129846c94d33bbebefa0f3ba41650da09d3d529ef5f4940a7940faf371149cee2c811783490e41b157d7fcdae993e60f75c5f3d9278b98cd73bf5fe7c3c8d830a3359704bc2bb829ff89559978ac4fac9666c6cf66b24c9ecdea72dc053eb93aa585fccb326545cef93c99a299888c015a99ba4847f2aa483bd04b4bbabc80c0baad6eb82a25a3ff983285e0134e78c2d5927f1d6236bb36815d292aa331448ed70e0883124c1a90bb36ade03b758323ace5a55898141ac051cdb9f8b67b6c1fe702c42f5fb0b24fa7e636d346774e70fec1773fce9c76113cce551 (by decide +kernel) n (by omega) (by omega) (by omega)
    exact odds 707 364 721441 243 0x612e74f7280f71d25732fd14b51116241903fc8507ea22bca08fec0627fd0ccd5f6c9a21f2e61b4af61af45547781b4c4a3dd1c33bb8397189f39439a539fbcb2ed978a7353a3104f05d1ea9faa4aee515543d354a560aeeba501b8f41ed21b4cfcb57ce2d1908f71fb8a345ddb4a43098b641bb31016d024c3fe987728b1c99d113087231e0bc0716db1ca946bb782e6d36a39846308261ead0d325abe2423d3582ecc95ef649cf0cfc958095c20fce3376feb61e8f5a53624ce03de0622d7b2091d3e6e70cbf82e866ffc5d256fb8351d12c0ba21559a4312ac8a11e08f31eea93b671ad221c5d5666af6eb248efb198856e3e7d603a67156948e402d5ec709d5a1e4c617c9194804a9595b4cdc4324fe382b682e8e6ac790d99fe20fecb97a729f284785db09f50d6d397e1eca33b13a860beb67796d54236ebe3832583a1b0db6a153d0718e810bb85765e2e48623bb5e2ee920993cbc356e675078cc36ee6698515184469b316abf7e399ee017630b52181619d1240e863efd6ce0899e2752c6c4ca6cc5096fe17e2dd4c988246689060d4aa00c812b3f95f8c0b906337812dd96db2538c37122d9052c2d5110f154e5a8fe9b0771c41b84e10daf9b9a286996922258237c6e7efff6f3c183efcbb6f26583b7d227defd567368dbb62ea69c1c9b76bcc747364823b5251795e576b7675b1f67832637db3075b63928c0bc024e316b9a0ad8c8e98f825a4db612dc578ef33b727c3dcb16fa4dab42b57f88c9758c3ff86637b97143afc4953fb9284191a68bc5e8916df0f1b3843fc0ee5ef24684aee72a45dcee1f75239b5f08c2736acf5597727191c1076f01b656f04c1772372bc6eec4a04848c7910a80e68c18614e99387dc8aeb26ef3168462d1752d0a66081461b41ee856bca70aa250bf415b0d3f643a9d9c8c66555545fd4609a552aa40fcda6a606ee752b8237155f0f04f6d41fe4797923f368a0d147768e45097cffe10175daf8 (by decide +kernel) n (by omega) (by omega) (by omega)
  by_cases h972 : n < 787051
  ·
    by_cases h486 : n < 760807
    ·
      by_cases h243 : n < 747685
      ·
        exact odds 713 364 734563 243 0x5a37857b4d2f8e28951c4ecfdee84e8b3e68fe650cfef67f6c49783b09dce3aa4220fff90645d2c249fcbb236000e7a601562bebc339653c7b2f1920f7aae58073e9b45b2d24990123a7bb9a5eff98df2a9aad805aedc669af6615396022e700236c8d38e7031220578a4c2229b945f2ba64a222b94e2a855a415a67ebdf85945954d875855f647bce2861061f9933a3f3ade5ad2447d5969ef05055c817092aac2ab9e820dd22780cf6f6e4cb56f64ed2dcd1e75dc067db0e296cfe33efda53c578fdffe0e26bb1a79065ed27f7723e3f6773e89b4b57f8ba76924721d535ccd5dbda418a4f6d86719bec031c4cb1a24b5a01b464ea0e1eca678b1f60339a712f1d073f806b1b2595d39692ec1d1a5754db9d0651801a189df1094bbc232d308295754d2ca50ab960108878df382869ac1f875e47dd8d8683590b486f9bacb0dc3fdd2d3e178c6aae75e54ba611e0b2906a59c05f27a7962e27e019fc705b9282ea978d4c6518661f926d0634dce86851b2558f32e424ace1decf37ae9275ae65bb2322fb694469b1e77a76fe9c9f42857cf5960faff6a1a7e01e3f00d720ad395ffd1f97854eda3fbe5505d4a2022d64b3aa52a8abb7b30611bdf6231226626cca6843094a7574e2662dfc3616c3317bb2d0a7b4b4a4a8b58fb73d7ec6a53b94854f6133e3c1610fead2a642875221a083ef134388d2a5afc2e4b89a13148fd3a6cc29f389b679ca2fcb8886092a8cdafd56eeabc6a74c0d37a19191a52cae53e7c87d4e055b63ef4f91dbd3ac22d4cc95b7bbbc329a9ce57d971715b039a019cb44a0dc69d6ee6d7324429a3619565d38d30d18fa1f8db60e1d1d40ab5b32802a2ef00ced53d5013e825c9bde2cf6acd1765b20aff5f291603c763f54eebd55e55f21a5e84a1488b1c36ed7fb7724f7fc2ddf24c2d167b5ff461232516b9b17f3e946a354937eb259826c12278dbc9130df52dbe5924cabf22863b68e112a8c992a73f09ddabc5ae9 (by decide +kernel) n (by omega) (by omega) (by omega)
      exact odds 721 370 747685 243 0x3ae85267009ceb2c12057a38afd430ccf50d2fb0695ffb99320f4e536efafbf3758671415eedf91753563182911ec13cec76e170c04dae4e78d9f1caf7dd9467287441d65b1fc009d7275ede2e33b2cd4a025333d3018919cd669a54dd7616eab4d72dd9b130685c09647641d1cd80d7e688ac943a234fc35d4e40cf5102776f0fdce2fd850bed0a04bc338b7b896b78b7347ea7c81a1d8fc3b37a0faaa1c753e3eb6c81045133e3a4bfadd6865872e2ac270c9d1cc26636aff8690d9c290ff8ac8dad4454dfc947b417e59e65288ce1a9374a62e0bab0a256af3e99e4ce9544f110ec37d0bf4de821169ffd5f62b2caab82a9a3c341add0e761195a0b00e3374988e0c0c869a54ed934c4b9a88b59aff95d7d085e7112a151fa00e270596f1c7da265ff395941e49930615624935b370bf05adccc26acf0100dab8bb5fbb85c787dc1c0cb912f14f1caa8d623728697dadd25e0be5af3a4ca7dc4ef1e02208d6fd6f367b8c0a71e6599c99a16bc4c194e16c2056dc7241169d6a6ef185741616066ab8f8380ffa2ecc30fe9510d46b8af758017e440f409ea7a685ce57844284401c95c71a2232584e5b9fdce34a20b7a527aead2a65f42c6b86aa9bddd5f6cb2f083a39de4e846c3587c119e9b739086f4213833ee87d467f5e4583e6658a4860f000a08a2334472ac1266dc9fb3561f2be879d2c7bb00a818b234ce838a3101e23f0f5599c4f3538718c5058d8caef312e751c522120bb3bbba8fe437c679b617c8dd084426dd5f787950ca27144985eb53c164afc3e6272e9ef9d1f95ea13eb52ab49e74e93e244d368402eb72d407b75b537a99028147f21740ce77c1df1932ecd8502a3f42b641499df91cb0c9effd766e2c011554c27a2174040c710b000750ae28a0b981ddc6171b12679d733f91ca68a8480ae597dee9f0ccab76701ee6e68aea67b3d36eb2522353fbb1a57e46a8df8ed68c05a51643d14fa56cf9a8e97636f40a2518a974de (by decide +kernel) n (by omega) (by omega) (by omega)
    by_cases h243 : n < 773929
    ·
      exact odds 727 374 760807 243 0x3a6720c8bf978c50d32605f8719d8ae0a6ee2d0f2df6f9f597fa3f8e9384e40478351e23e6e56e9d727bca49d99da8607e44d8bdd38fcb7fa4c0a113c3982cb482ab7d716447f786e2f6c4f209527fc6b5c44e36ce6066407012037f17eece0ab8bea590946206f6e4cf2d6227b343374b62e443a1a1c6beda1d5e63c04a050b083fc618f337ac6859768a1044574b4ebba6e7ba3167af1f7cb7dbe9cbcd846e6ce2f289cb42770b18c77062f02538605002927447702c90a8b9516541efd69d5b545b65de321f6e40161b7974bd6d102eff7438ded9c6612ce61ac002c5eb83b1437d9f452e0b0589cb8bfd9518b9aee7b2619ee7a3a4c2937da1079d23139e7ec93d729d2c144ae0816109080237a15dfc27f8fd9f6ae884fc17721595f9d520c61061ce32b444bc06405d2d1f17295306df958d958449c250da495cb8748ad3aaccf8add45fd69f35be4223cbbce9d6c5ffbe77976243dfaec67c276420f0b36c1fb77b9226b5c9d2c778150b8246efd3e0f782a11a3b1d067503cc01872d3254a85f32b66dd40cc337bab42294bf5a28db653025839da2d6d8096111448426c74db443dfe678d950b28f076ef6cefd999307e785e0f53768e15407a8e42c9acc97fa2c4cc0ff06081a9c1af7ad3db14913313ebc52ee8e4b3d94efa1992a14a1b2eb6af27fdd5b6aaf87e3a7378e24a3e0865d15ae37905f74f2b6c05952e3cef4e1280a7cc64d80dc2ad245e12dbea41f99737fd8cca2dc0907ad46294c1c3ab1b08456a91d6ebaa82fcf590cedfbfebed7b0bacde683e233353d436ab17731c97f6a0e19184f8aa53b49d308f4043618a0d90b8ed41ed463e998faff349c395de7023a46ebab6ce6e1ce952315e64737fe58b20c5aabf1007752b43c812fdea0d543e722593000dbf9719290e0f8d68a374b1206137528bc1915fd60bb3a882f7fc104b32dd1f228a5956814ba8f4840b661aa8842d367f65572fc239f3214ff4dbb82555cb4c9f161 (by decide +kernel) n (by omega) (by omega) (by omega)
    exact odds 733 377 773929 243 0xffdd5257eb66cfd837e442d482fc88d769323fcea9a714741b7dedb3f70c774da503c45e1821bab7742c986b0086d07315225f8c7d70d5ce6d9af83016fa2d71efd7aba1e41ecdf9ae80f9efeceac84e216a41fa8ca4ab4bf4248671784b90ff323d77a7b9921fab59fb8354c8f0bd4ae99041e88283d0bf8f627584072b645e918e7a19b830d15c8b82b76f318924d780a0a8d507a2b0dd8a40bde63bbd10ebadd6e875edaa6840b629c795fc2d6e80584826d302c190aef897d7f78b18a1cc424ee4c9f3af1afd6b83da4590b0ff9573111d90efc066678b68ddd3bd109cb007478d262eb1e41d312f516efe1474fd212e15916e6e52b126b89573a9c8fcf2c96dbc1e33cb0ce7ecf0ae5d2f3e249426064c49feb48155f51341e05919d5470d4077d3671f86decb434aae49a1df80df53bb33192d8ca1e932cf286acc265cf32563aef4adf8a7f5cd9f46c2524290151d98b72e0ff739bf5f5049a3267cfa88ddaa056315ebacfef2e8d2fd7c8e5ed5f0d1fc7a40978719c2f807fba1ab074d3d5f3f2db353ecd55f3381596cbb3eefca02e1bedb33f6b751ade23bb67c999909bd64f90df8dc931a603acaec199b4ed31f18dfd1f876406c67f62d0db7e86802528b98f553944ef5e97147d1dbdf003d0c6cb973df28bf337da678c48c916503268b47c390261c244acc71552f868b70a909e826d74545397a1902948567bff5a471dfff84ff18bc9f36aac4bd77261fa409d23b7a72ca037c2ca9fa9b63058aabbcfb8e247c9a693d35a69873bad864b04c3383bf8920fa2d7c10715bf2032e545e3f99f10e48c04a798104694b0c528ebda54f070707a2395aa8f8877a4b886b5112e672c96e71ce23201e8a9d6084ab822dba2ac052a4bb0c0f3433c190ee3494901807c5c6f95152f14819f715fc459c11669bea9f284db15c4d075beea9af4d8e3fdd4bc3265a4cf5bfcc1755df71e770329b2ae86299507308dfc2bbc53c18e443602af58067c64 (by decide +kernel) n (by omega) (by omega) (by omega)
  by_cases h486 : n < 813295
  ·
    by_cases h243 : n < 800173
    ·
      exact odds 739 379 787051 243 0x14ce78f629399fb87bca5dcbd99620d31f35c35cabd130fa35321257f23718d26e3262577cc48e0b838b0229666e8aca5fc5c94d95a4945a5c0fdeda5a7e01d8f55d639faf87b72f4e6f2e742bc8f556d2acc6dac84d5bd165a7fddd8ee987e0811543c167f5dbf2594e7570b5ce6fc6bfe111ccffac87af93d8c564feb29585bf66b5058648d55da0ea4fa67761dd5490d492a40be2c218a38a0a60939541318e827c6f8123053b548f5c02ac41d779c98fcaaa4ed90e036cea6d047275031b8759f849a8eb829b6b7c5c498e9d03d83c46ced499775b004df04aa47152c07dd35a7b8faf483eeae6c8a61c96009d9a174e0d55a86d78c9bd8f5fec590db03b50656ed98ce0d3ff5cd462cedc6c061f15697ffc5b692165e2730ca5ca428a018283ae8010d45e15e8feaa8633f5ba7aa02bcda23e27ad7260eedfce2d10b4d918253d197a1c4cae3f286aef1049d6b9b5987bc5b07f1535c308b4d4e97bdfc402696a87faccbf32c0663505ca7435297665596c82ee3252e69a11f1d211c56420321f9ea442099511e1a11207330930d9944c5f236f34452c6e8cc0e7c295ffdf2642aac062062b2bd90140f2b629f8d01fea9f2289843938fcc5cc702c0b64d6b1ab09e89dd4f21abf5f567ecde67e2e7ee218f4ab13a2df7e66cb00e32c7b3dd620d2d8de9db0c89514fecf2b6617f952d512c0a86bf48786da76c72a35eb8ad3f7fb9847369150d38e7c8910630747eda48f2fe971ef792aa21870c044b415c15d9a62cc46d6ff86d728332dbbc87b3f46b6b4c029d1f3f9aac0ddfae79b9a5b615345e5d3f12999350d311b2f1fae02bb9e28209d564e5a8f81f56c9bcf1f3a3ae729dbc7b65eb144d8ff66292b05fcd090eb619f6d8f750854e09229e8b3b2005354e172a91110ba174e319d71332532692f5fe7023a2a2c85fc6115978d00decee2f11792a66fcc64b496d53276a9c595230a0ff2349e4863cc6e7a01b93f8d387db86c17d3eac011b90 (by decide +kernel) n (by omega) (by omega) (by omega)
    exact odds 745 375 800173 243 0x19859dca04076f9da35d6c96854003cae73a22807707dfc1d62e7a392caa637d9461dc95e7fa18426864b0411fb59cc10e30f9d5d6e788fbcfdd79c6d9b6dd98e7abf1b078e08849661f4d5544b4cb0acc04d6423e2e7abf4adab7c9d50a709a176e8c9722c0110ccec1ad116f1a26ef0884b44ab9e7772cfaf18c46b14af3df7b05652f3eedc2d3ca9b58e96f200a6a16bd47e6894e5dd36579ae9a78824877a1f1a8fcc9d5077d14395919e646162ad5871f31551adee32a8d6a464c4e0eedce64ff9c7192831e776b835bdc8a7bad3adfd7382283ffadf4ddfadc86b6dcb5bfc46831bd182d3fafa26d37b9881c7095a224f37682511e99bba6093ded22f57779a0b9379ef193663be17359af3206cc1817b92d3a7a01dae6ef8a7fb9b9c6584546eb6c96cb855c4a1908cf525a46bd1fb5fa21d45f4d1388a7ab2591eda9fcf3d3bd40fbc650b44c8a14db2d88dee8c4574da7717fc0bed48e527a0d18d3dfe0045c3679208620b5ad03601f3437dd922b1c72aac3221978e54ef92126256a697977a8f536e62d86344f138f3559c4305c44b36a09d03f7003957779a5f13feef66c563f111d739d53e91d1b796791189e6225c49223085be7b32b5aad0bb5a23aeb45c055f8535d6d7160ecb315de7492a212a5eed672a2661c7f3488ba033ee4d4f311e8e1c92e8b811561da88db62f99c2804ff318e89e5ca0ac721cc8e82a8beb2d55687787594d174f5ac8408e4c59b3e0dd4b1607fef238b7e8aeb4f13f1dd0ae502fd3ecc08dfcc65d8104f50f5e5bf8bc65f5738fd0ddaeb17a30609bb4d2a779625a16a84ac31345948cb7e0494e18b2fd70ce1e31c8420554d4897788f058d3bfddf75e70b204eba6b9445a68051ecfaa40063c65e38ac6bcafb56b1529f514194f1827d9e776e1ce1a2751281ce2a7c57f312fe1202676322fdcd2b804f33d213245f38c11145ebd8ac550f2c6109d0ddd0ddadd45564148d9c5b2ffc0e3a96750459a563a9 (by decide +kernel) n (by omega) (by omega) (by omega)
  by_cases h243 : n < 826417
  ·
    exact odds 751 385 813295 243 0x74221e3dcde95cc5b524ff779e572563ad1301560c6731bd06246105424c759bab84dd3cc3a30fb0b291f1d026fb76dd9a8844536c5713d080cd7fac05a9693160c46abdf9bba96379c715b2b316ec3eb56aef56aa5abeeb7b160d3cdb8629cbb568550efdb579331bb04c1d93809035cd0d954de4485186ae7d6b5528a572f02aa996d7e631254e948f4efb489a32e3a121ea27fc54aa2e47481d346ca167f27335d896432fe6d69170464638f358f91618c1c1285cbd3e0fa0b9aecbb1438bfe3d17d30f8395e679058c658ae22c081ce2058c36fe35aa2bc46fa1b27e04aa122ea0a6508ec7b2efe9ddf2b52e86b0d0365f19dc2a11ec64e63b4aca7dbf1e2a5b7406f2b5387e906344f41aa9971852a0a1c7e2229e346a345d32b8cc9a17ffd307c422c74af908ff96acf2a0eca7a60c85d699ff56984fb8e72424d34f575336615707fbbb6c43958ae0853c780039caee1943c9eb492fe3f49fa7fc36a562e650c0bbd1f162343af949250523860d17e97bd37057324aff0d8dbd63bbe39ec74a4c0b5d210943c0eb921fc45000a68e775a853ac6ee9299ddf3d742a8721f454bdfebdeebdbb542d32042884d070093f0977e216f33759427ba18f37751647f3e0b25d3dfba9006ebefabe35bdcf90d6a593e915804b963c08106cf1a60747842de71ee615488160c22412d233c7d209b2e850d12b852f9e5add82f2342aca657fda996492301753a423dd49e82eac8efe21d62113d300ecc909140d5f690727a4e30d255aac67d653ac0a7972843187f7fd10393a9956a6ca9dca2559cee77cf0c6511ba55a7a8344ccb75fa9c848c1accd53cfc457ce0d68d54cc99843cfb19a8f6284231467dc9caecb24561c7fed2d915a24b49955ef049e69ecd00cf851cfb9e9d313985230616ed91aee7e2aa7ac3adab0e93e9cb5975f3d78eba271a8973311fdba77c40d8092cc8b81d303ce856b13fb4c8b2b3cffa56f71e5e90402e6a40d6c81746b5d7368d473 (by decide +kernel) n (by omega) (by omega) (by omega)
  exact odds 755 386 826417 243 0x6208e6382b6735fb5d38c20b89db6c1bca9dfd17a4699deeb2d59b334277805fafc5bcb4dc04450fa4906ebb1cfe5f8230bc93e5016bf6b66d13488c9f001d75a7c6fe9bdc69865a236486e7f5d44a175296f79376e9e26d0ab7a919640976bcc72397943545eec79417cbf8d59264c7b01ff632c73cc7954bfe5787df797c79a6ce2f94f3776c189bc18d9cefa5adc048d0a7959363995fcd6b1237a6151449f68679cca64b1c3f19ebef555990e7c5e3be6c63edc4d9ab33eabd5581c67a49314f55596f44fa642a977bbc5e3745a9136d112ad5f543a6daa3e2fa209557d8a1f550fafb2905af9aecfbf6b6d8752a74dfc59ab05b80f667a418a295cfd7a470d8528a73c867787850bc3e5689000c67b947dd5ca6da6c7670cb4d1855c1e2158fd36b8fbf64505a868a6ca43f2d1085e30404576e8e2eb1f5aad8938ce091edfecac258eebe09581fa0038f1bc8c9f208b028f752d63e5ad8bd7018487f9fe9af6db39b2efe06cfce9516c11c43d772f68499b75ab6e9643f2c48298838b9bf80891b1d77df8fca26e980b1553db346c9a99b6b1692196f2f3cfa90ecb1f738b25b0ccc3f215a49fc4b3d17aa5fa16d1cce793c26279109692e9c8ab2b09101a2a5027f21160103fa3505fcb0ab664d8a3fe0325b4fad20c9ca81b2bdb8228056091ee32b66be736a9d75acc7177fc1bc561226837439ec78ebcb8d1b155d4217bbafd8095bb0c38dec506e17203a91691682e666152d8c09f33758ac5674cc9d345c39d81f3c41ce3c71887a34dae071bfc495b34147e06316f47334565258cc55b742dbbaa0977241c5e96561eec9acd79506ca53cf9934a94f7de1e002bf0687c7d30a8c7592067637e577db8243c1bd9205f6130f933af63c2e1b9d817a7b1559ba8c514b497dfb6f3d74f5730a1f9db3a9ec0551e38f38c04f25e5eb049ade1c43a085b779cb26267792ad68a8a24b4ab7a93128c3dc4e8987f8e40ce5be41b855ef8014390dcded73c764 (by decide +kernel) n (by omega) (by omega) (by omega)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
theorem odd49 (n : ℕ) (hl : 49 ≤ n) (hu : n < 1171875) (hd : 54 ∣ n-49) : Sol n := by
  by_cases h10850 : n < 585949
  ·
    by_cases h5425 : n < 292999
    ·
      by_cases h2712 : n < 146497
      ·
        by_cases h1356 : n < 73273
        ·
          by_cases h678 : n < 36661
          ·
            by_cases h339 : n < 18355
            ·
              exact odds 116 65 49 339 0xe37f6a27d2129e5c02dacb88af340e2a176c851b03d8601ed29a49110f363bbe1582cd866edcfcbb627c8833e766dc4c9d6b49ae968af497bed22d45d592ad545de4540c7246513bcdcbe770599be747c3b586de3f06f7273ef4759f16c38ded6c69427d7661c7c4ed863444e59e13c9d08072d5813a67567005b8397d3b918b2bdf0aa76424a722685793622b3aa8df51ca428ad757423c28e981b895c5e76a3ecd83b7cf52109173360873dbca45d0f15635c9b321db4d77399491e0a915ab9f35327e10d74968d653fbeb622ce5ed405a5728cd6cc5344b85b2ee9effd0d524d8c792fed4c9efbe80653e5d1928c29a5f80d8fc4501405953897e2de41cbf634415390764d06baabcb5176042652951f5771836569cc9525d0f92e8ee6a35ee70516f153e547dc7f1ab24f3e356fe213be077ba1a6a0ed6b557db021b56c5998a3016d55c6ffd863269f470f516f6bf6057da4717c0e5013a0373a8ca4cab4392b8b8eedd3d7b3583b43640571f24913b04fd795f1bbe60d98f25deb6465d89f70ddd28f5d868d9c2f6f2736e943e0c239ed9a2ee011862ff0f1065cf060a07ba9c41bc6ac74e201e9a67bb79e6df08228674c70045a1d4638459d5a9cef5d3a0f2e63d7bf8ac6550cf2d66f938cc6db53efee7377b12ab6ab0e094ac0e7ebf95415c7e47dd94cdd6fa8cbd9c7d600ec06ff0a91e5b3979d79b0d221689a59db7cc7eb07e8b90e92deb70009658b90dd52198d44ead8933d88a6d551f88bc49e3969afef789f5cb3c2ca20551b56359160e0a4b812478b11e4ac175a967d6a9ece44b2293dfe145234dc6e3134f707263c1c0f15efd271758d21383540f340cac2d12a0ad6221acfd3c74025f5ec2cb25f22639b820604902b947bb29b3e23210673c885f7b9ab0337bc926141dafb982477d083e2e8fdc41a058d6e32d40b217f756918b3c99cc4f3a2b396ea0406cc17d50c4add3f1403f164e74bd2c5b34341c168f4868aea62923ec77962478a6650bf052ec35a53450b75166e6ff00cf03ba6ee02f37cd0c3efa07b35aac95002b3b3e8ad8c37ff7e8369b6e98a7c175b660c36b979ebfcfd66a (by decide +kernel) n (by omega) (by omega) (by omega)
            exact odds 164 89 18355 339 0x6a28840ee4774cd8815b5a95500afb77624caa262ecbf7f5f71413379c2d93cb86176a23cabb325c9b17314329912646806ac3cda7c584a67f6bb8ddbd81089d9da50cb159f7ac75f164b40df6caa36d5c34fca84693293a4bfb5dfacc0bdc9129b5e45715550843ba4985b16f8a3bfddf178a43afacd0acb0b219bf4a3a5b292c9bf86299fe44ea0ebe6a8e008c1b97d4158f6522cbeaf7c06935557822308a9c15f6a56794987e0a5cdcd717c6f6b16c043ba230bffd44c148784220d1ad77f370c012a69fde6e8d1dd82b45dd259b88acda268ce7600f3fbf4f34bde5f26af12a644a0bcb8275e2c263327013902522503819937af3c5f479975fcf4daeb52402a8e35a1a8983489475d56f008c2557d895bce2c7c4ba90682545280767a52d2e03ba487960a925402f27770c5ad9d32ede7dd292a5b91a5f0a0cf3345d888a25d0a3c69fdeeab89cf467ad8734051d0d8c0f40d203d6007ddae4b0e80e496c22679296f064212a18eef058b2e44a5033f57dec5cf5f0fff8bc37c4e71d8211945c6812366cda25ad68799509b2b3579b962294e18678d27d9a39578f3493529bdc236cfa7621669d5a214ad055df5732b23f07c3a271ef3aa06455bfbf159154ad0b4298f2411a24f202368563eb87f1469e07fcc317db9c6ad8530ee6bc4557f38cb2e89c642442a33f2a212a9fc220d4b5c312785159e4f705677441411e78136ad930c68c89dad1d5ed4be9362be0d5fed7c3007a41c6ecd969e96fc70a5be41fa51bb49872fa4ef3fd6649965fd4e0e788b107a110c4fb9abcc1336ea1a7ad3c7d78b92ecb8354fe4582a07d7e506b45317d0057bb482f54363e77037e87c4c73f624a375d9efde87e8fd10b5f9613a44c7e2e20a4b6cea232debd4f3ec099599a29db077e4b6d3e860d78be2e8ebe178da7c0108f9f71efd6daa783cf4096850ada9d9559333975e91c842a4fce539bae96ce5c34f529795b2bbf7bdffff4607bbf0041fb9b73c72e168eef96697e31c453ae2b85642f2f6e3eb40a78296b7e9a0e2375efb258b8a0feef1b1e7696c3762ceaac63e39830660c7e0d4497e6c1d8fd6982d4af819efe06d1d2fb93f994b45e3fcb94466e263028e2934e2e4399f2ecb482a120da35f3ecd5872cf214c9 (by decide +kernel) n (by omega) (by omega) (by omega)
          by_cases h339 : n < 54967
          ·
            exact odds 199 110 36661 339 0x27737a1a490dcb0930ae1643adf022a3079776df7ca809e4d919685a30dcc0d355d82fb5e8a537955dce3e925c53b2663895e24f1963ff2d78f3fe9d106864ca92f23464032fd4ac4e244ca16697b61377268f819572682448b12f49241c0b63241fefbe0684fb1d779febc89d4dfc8bd61efdae75158906a92a757a08829fccc0840c4577b18dbb46011b64f65868208c139ed42aa2bf1e070a26f63e984d8b8f39cdc1274e289097a302ef4fd95b39846b076e481e90c306636861b2e46cdffcb6e0403f159e6db89b65faa7bd72f6cadbc6fdca15bcfe55654e4d2ef48d1cedad16e7c9613214485fa0e811bb2ea238357220de9d1981c91a732dc41ae94f6893b1f5fe67bde42c5408407d53816ffcb979a77a2b7f47f2e5227200b6a417613f92faf782d07bccad9d4f33c7d4896636919a905d9e76b4589bc8f393ed9ec6bdadc1e2bf4babdb477421280e84e68a4ffa174e4f0b35abe66df799faae7bcf7f83f6ef7783a09cbc347a715f1a8aa5b53d1a807cbbae6fae8cdd07b3c4b23b476c201c84775b13ed3df3da8a558ebab7ba14e539d7599fdd8266c9f1422d70a47873a362379ba251cf58bd6229ced28d03f511d0b5c6281e667d4c7d974281db9569fa5c21bf6acb2a19814babf4eae41e38cf25a7398c4ae0ebec207fe50606352d096b7307caefa1d118bd2c71c89499db85b40d9688ec55ac47e578e8836ca2fe5b379e11e722d6983df3c4dce00d909d850f2c4f7b18889de48d14b5cdb261b21281ed1113d1ba45a14e31ddec23ae7a6a4ac3bfd2b3462f6d93912ee5a3245c6edd9225d3c92dd52a3801f6418900f0ef7226427e1cf20950381734030171dd8034cf9ee064c89830fedd203217e3813d98620819e44a1563c4fdc26ecb7db0c1b57b00a160a51b2fcc12207417458b3c9370af1cae51d36ef330932dbff4956a5f85d84b1363c960e738619387405967982c376c625383d9ccb0b076909ba435d0a6a954b049a2768d73335bb8679dd81e7f94d7797eb55d6feac6d1fa99c042bb668b664f88a3a6739778d3cadb10441bbb21dba8eeefb6fb9dbf1ba5d7ec3eac61cada02c2de853217b40d4bed1c07d6843340c3a6efabf5e38f5e6d083d3cbfc3f67e89cbb4b9a5a8d35b6e6b7d73bf01b55a40ad4891af4f84ff43892c386c33bb178f7a2bc (by decide +kernel) n (by omega) (by omega) (by omega)
          exact odds 228 122 54967 339 0x504838ced6401dbda045eb97460a0e562ded215df47e244cf2ee54c9363f4f02436e5bfabc85f40d3b0b577f2a905548e3280c8041bc2a1e995a8a62efa5570dba6af606b992e5ccfc4ee1e947da5c7f5463f05ee77530d482bf5bd8c378e17e0acbe611c05eb9edf74e15b9adbf896b415e4af7fd795ecc47a1b9f8d4e877c8171e6b332329e13e3ed9fa61aa01fd63236131f8c30e69da57d749a0a74c573c2b299aeab4dd5c195bcf315813ea1fd28134f85dfbd8040394d513c91f7aa3b6c05b1047775a7308d13c21092222fd0452432d143e19051a17510f2882b50bc1d6b93a5695fe77894443d0ddce073b21ac3c0f95451b438f5261f3d7d154c9ac5cdf63dd6ca8a1afa547f15a3320143bfe1a1398a8b919fd0d495ed606392d1bacfd6d42e3d5d6f14f2c73a2a0c673b5dcda5b9fb68adada896d0eb168e6f5f678bc61bade85720e08b3fc00e651af6d9b326a6687d06df07b3845790cd32b7b760a577af4088a1c83e371762c0359269571f399b61c7ef3a6e41d6f3b9c9a56d023c410b047c2e3f718b590e95f5aea7c9272be4a29767930bfae3f1589a1a69d77453b075abed1295e236e9bcddf811da984d3b9adeb35c7ae56434c8c3466dc87db31c57e66264799639fa952081d5152f000c7e0de45eea0ef3f0deaf0acfd8ac70df6d1b5dbe767d02d047f5168ee4962de11231469265e4f53a5ce64c21aab60da20ed9e6a0164ec073d0e01ed35f34fa81f4c715e42943537b4289dfc86873678ca17e4ff7884737d2297019bfefd0e040547ea33b9c0a604bba0d53ebc9791a048b8a4dc8f39dbbab3acabd45b12907cc86bb223c5ee19d013858cf671bd08e782c3aaf2022359031abe93947aba0124404562be56ae64ae51974ad5c4a5ea46a04cff2c91d7b614fafc7db250749a4dc34db7d590c692d92f0949118e8398ef88b1559cac9686e20fe1d015ade6daef663225fd43ae7dff5723bf9076f343cb44b50ae4076fb13594d363a2d8a83cdbc226c776ca2582c6b91798fef8e24c8d0bc4b0b3c69f670f6aac5c8694be9dc9e82f5ee81102538f03a719b29d883daf428148893921d159a053efaa7f24a7fe484345224055ab0eb94fb89b7a9b78caaef4fd9eb6478d70f0daa5e9788187868a497f0771ba9ac03af0b75cf953dffd7d4af5dbddaa15eb7aceada938b2b0974e2127e001eb673 (by decide +kernel) n (by omega) (by omega) (by omega)
        by_cases h678 : n < 109885
        ·
          by_cases h339 : n < 91579
          ·
            exact odds 256 135 73273 339 0xbc4f13c03c2c609d111900501445e32b260212025d37f362bec9d35d410e6efe63ae5bb63b32f95ff645d9972d36bf7db134bbc28bcb392b9c51cfd75e0de16ff563b8e5a09b192aa5651405b6a663e5045572fe01bd9defa4389bc90eccbe53b30cfa3f680dc128a2e1268a0746a7a851d5d2868d99dc211929b2d95537f954a0fcf0a7aa748e646ebefe0e3a21e749bbf4e43db15279e49873d50f3b39c9529bc8dfd4273b00b29ccb95daae6590aaa4853f103aefe12f2b3fc8f1f5ce69152559a754ddd8bbb62976732598741427cc6ad37d194af3d4d47b2c46248c9a79b53f986c5c29fb89597cbc24822070df836780e3adf3981d81926ceb1169c7cc7c12ee6ce544d74ae37c302e531e4ee19a790eaa49d41f7e1ad71cc1c360af2d697a03ea3d82674e0416f552fd07db04c7933cf82513c461c18ec8fdb47123a5fc2cec3184ee43aea0ecbb0749cd54bade98105559a295c834f05adcf96729e6093e03b2963cf3dc68ab3b39e4ed01738c838cee81757bcc19ae8173a3a4e7f327ebe2dc14a22789613e1b852da9c483440f0067991d2e7349e56249c2667d194aa9a496396adc98846e465c251e8ad237263b892ada72eccdee1a89d3b7752300b6445a8c2d054d3d96bd4c0484758c4244e66d6bb970bbd2af81f922843d3632248b02ae44a40cc8aa35929b303611cd23f858b0b06c1ea47d3d48e39d791b6f885050b49c55277baa239b90d89cbcdaae219857997f034af2430f5d531083bc59df031ed2b41ef6b94cffe8760544b7f8430ddb070b0c2270a22b35960291be07759c9e850c5683f5c04038c3e6d656db741df75eef7e41713399197ccac4ceb9925e5000e5dd65a7836acae10c86e7ca28cdf9077097bc128fb3b61415b6ef4e8a43338f32df7f01d14cbfe2a55146ce1f31e2b46fac242d92b8f2ab46bfb6cc55ad987f4521580ddcc5e496d43e30d921160504a9100d8ee2a3ca0ae8345a3faabba3d7ba3209b43d18b9f3dff7f2416eeed6617eb3013280aece0288f9d2e8cf86cc98079fe151a9ab80122efebd9d870aa0f65a09641c8a8506fe3d1ab580f6f3b5e22e9e3d2720ce51fc346fb6d0ebd78001090094c61c290b90777fcfe83c040c84bb27fbd8f746b3428daf9b2afa3653cc0f09a5ee1ed42512695cf67b5e2e7e46f8d8679a4be731370e1ea9c50c2c5fcf15901fac4ae7c8e336dae111603bf5208dee4 (by decide +kernel) n (by omega) (by omega) (by omega)
          exact odds 279 146 91579 339 0x1ef1e7fc0a4b05b222a88c3a63ecb21f60f400ff31d1d53f77e30f1a2a853a98bd3168d236df33a5f3ffc9beae674f875f0d53520c4aad59da9c3830cef83121f22f1497fb09fe15227e6a52fd886235e7ff58f83c7afdea81ea2a120bd33776419810f07f41786dda87ef2534d948764ee754f8b3fb53c7df74b7b401e1fe9168767e6593d33a96bed691d2d38c5c942f3a0bf056234e7cae7598cbed1b80ff0e18461624dfa94e33fdf209fd476869b237e4f7b52422641dd13f94e5b0b80aed15ff321ee512bb6e82297099b9b4afb64c59fb81124763dd73d154e0df0f41b4f798d9d3ae7fde19a1343afcea671797c2d4cab6ecb518d683561edcd42e61380c1c795d22f6d32c4fde428b35602129b7d0ba5919fb8e089b7d41c73f9ce91dc910591953f5b45246af5423c443f224885d8129e0a77755a9a818b24cb257dc23139dffc95a7559dc4ecb0aafabcfe391303133c88dd87eeef0e39594fa0248a5e266cd0e768cb52d2a82df2ca3baa3a5c356007210d5f20cf715e216b8376644aed6d03132d90784bdb7b7e2b602bbab0478b6c969994335547e9ac535c5356ae3f0436b4a86672bad188f28809bd5a2edabf62d5fa88ca527b5307e4ddb4a6d08b9e55a018bbb76f0b03274630f036c2f29629c2798ee9b4ae5a80e2f18036dfd7c6ab15a82cf77b9e3df62871a4bda7110c0ebadb0604c4dda76985cd31c4bcd1db86a6a485ad96b4ccc7398479329ba2ea5410598455744d7bbcd115eab5d1961818e0e413acdbc584d7e50e6ca0f869905a6bcbdb50854dd3bc7ac2882b5c259786a5cea44ccfdc78e714095586977005033f44c54de89ce26ac10fe576a2dfcdd5810423c6d7b39062723272269cad61515e3c8d04e1922adc9e6884a40864a86b6047099335ddb37f8c0196ecc822795c51504d5548f76b77a8a1a2b1f664693f44392c129744d4f095dff8526774d04fb9da7cc118402747723ed0c841404b19d228163d4b69a2dcaeb4693889028496b9e0e68e6e4b1c778a081c34880f762855de340453ce99b766b250b24b31f8e5a6af6f654e719e47c2aa82e8533879757dc4f2ef441a8fa566eab1c5bab3490097a0b07a083a752b7a89a808a76be8b6b3f92a4e796692107ec3c89239d1783c89eff5049e08567d83176a142327583e7e210dce30d089a334cf61a87c6c9f246668d4bdf1d0a5ac18de3383787936ac2618a5b943e6520bc4e6e2cfd4e (by decide +kernel) n (by omega) (by omega) (by omega)
        by_cases h339 : n < 128191
        ·
          exact odds 301 158 109885 339 0x19272b8fe575d9e20ce07f653486fe23729eda9f88fa81404f758f4e4997fcf98da40cd1f38b2fc65834f5b433d6774b06312b37a10761a9f955ffa0650f01bdaf60736b623e002e817a1f16d349c4b82fbac2f6d8876d57c2634f698d6aa4938953bd64b8e97a07ce89285d59adacc4d5d32240cb3a835cafba7c795949ca90079f4849918b08578bb2d333f0bdb3ff4475f5b215d8e3601118956af469733f8f1424637a04feb7ecdcb1a541dbe31019514c347787ac351a727c177bfc94423ffc50a6963f1671f37e0a4dfd2fd5a8e8e65ebc587fa74a9e1872ebd69289055e2dd62a8e16b08cad54e0a2da10a6f6fca9ec2ba7b648d67f5b1f37702f82950ecf4fe8a4ae20754a7b673c0aee5499fd0bba2fc3847487934d13e3988b82c8fae124448b68fa67e788a1a5abbf0261a72cefbdad789b556c19e248f3277a571d341dd53234cdf522786c6a330d5353beddf91e85db6c016842438414aae74c3cf6f759b47d150810d516d42212ef6e8b1702aa0b2bad5e65d0e46f7cb87c5f8da905aa0da24b6d9b105cb553608a0926e2fc619bef40d242021434e12009a8a2af720fd2e9079275b284887553ad894cca5af9eb828b7b0df964371dbd3725ef314ecbf9d75863ad6373060639cf96da87cbeef5e591355b00877682ae7bd6a4a994bcee5adec14317f1bbc438a35fb7bc245db42e0b31083e6663a7cd8267affbee3a414b6f37f8f2f076179cbd19ed5502a1ea274231fa537b5b994a1b5a17c7caca4e53859fa94e69e29f1861f0768bedb401e2c7733896f95345a677023cc34f2fc5301a112648459cddd5cf3a3111b86f8bb07a17c0d92e76cb2291f7e72ddf263ac293fc7f5435c03df8deec2e8fd07e33ef0a46cf5385c1836f74413be1c0a454ab993ab9c72b865cbef06c87007d75131f54605f48b964135afa0b3968c24c2a09516dfe3246cf93943f6e9ffa8782abfac0c2e54873ad91ae62e762b40fa83fd29636e4d31399395329d57815c7344790c7ed36af477a7bd2b62e1fcedecee180d4d32db8cc51ac18b509a520ae2859363655e417103d3cc2c6273db8648caf52e93311cbe5daf84796bf0d1a3776f23dcbaea8af0a5635e56cdd2a363a1d133f36580ac910a1bed90cc9964ede8722209667fcf3b9eac18750eb75e36e8aa32515a8d86a7db2bebe473837fb8ac597c4c6da40594c47f4129a1fb5b925812fe77264083d9e9f0fc811357639d2270c15baea401dc6f4e (by decide +kernel) n (by omega) (by omega) (by omega)
        exact odds 318 168 128191 339 0x389bc684176cb8ed82e165b23a112ed232cb841766f0eee08bdbb2b0cb503a0336a7e77d8e9bf5a4031dc9eb792b4a26596bdb8466a726767f2a34aef9b5a0acb7818588ee09f63eb9960074d4450692df09411189abb2f3b471bbb8bfaec8627b1c9a1aefc4232277c7c4c78100939711595b16d84f7f84d17e058651e5b1d995fdcd773218a2de34f1ec0a17ea662e1523e0d727a2630a8ec6c221ae2e8908b96079b1a3d1057d9f7b6601946f9017ce3e727cc994530577eadcf11cd9fd2d0e322303d468f6ceb28298a1138fce552fc339ddea37c7062dbdc3b4cf3a9d141f1002f86bdb34a905f680583de71235783a9e6b90882f844e2d05847ebe18efd78e735e7645b92be02e12ed7c15258e338db767571a1b32cccaea4d09a0f1cdd3697f39b4a29605ef19db3aa79f31cc40ba143b0007a5012cd2bf9af118404817071a8bce022ef9f31874b6f60ee147bba12d89f711fc0d45946b21e64d98f305bd767eadf360c0bf2b53a6a4dbeb0a59dc942895b63cbde8fad4aa61075d02e4a2ae62d80b21ed9f2b66d89e4c08a7efaf70de032b32bf467d3ce1304e66e64329529bbe7b49ed0359fd0ec9ecbb57b173fc22a5b7f8d80482c812efdc7513af7d870e013c0bf9345ef906f7245d312cad879d799e95a5c6385257e6f3dfd927463dacaca9f56d40663f6b1f53d7e9a0c229a3b50defc78f041762665dcff90ffc356cc7cd0c45f8d7bc035ec4823986df465ce58e76c83cfed375e592a22d543e39bb00d57d8df8b393b3123e4285232a034f60ef03924830dd2abaefb4c2cb0a615b690b802bb0c230f688d37a2aa8552bb2f31f62d5d8a7d7b083d513404821dcef9ab1705fa630c50472feb937069d489ab744c6aa7d1ab7a68082d173b61629ced0258f8bf3c22ee799fb10d8b5124ccbd1571ce91d68304ceacd9811c3bc81c9cebd9ddba4b268b841efa423e407ecc34573e1d69aeea08e5f33dd69e210864fc6f33ca764529e2f9321c51fc65808d82710270e767a4698ca64000e683fe952b88e7353bdcfce503976d747967e306b53bd2e4a0d3eafb23ac50a77f490ebb53b99e98519ba54012f7a6790833a69c5775c37b14bed8e9ce4217c66840a00ecb16a766cb5eecc74279630fe79608172e821ed32dcc119c79e19dbfff7866d361f5921e80b99b1370a17f12acf50b62f192fc393b2072730b5cac4f14ba4105c0e8686a48c50fab5ca020f157d11c2510f9f95aa7162922a4aacdb52ce37ae (by decide +kernel) n (by omega) (by omega) (by omega)
      by_cases h1356 : n < 219721
      ·
        by_cases h678 : n < 183109
        ·
          by_cases h339 : n < 164803
          ·
            exact odds 339 179 146497 339 0x59f2174818a5d82ac4a8d0be37efff24c9af3dbb330e542b12a57b4fbcf2704b075fbd5500a1aa98d9257fa39886a1d42a6f5d9baef33b575e9bd3022420f2da53ae380d168ffe19ab27803bc645bb04f1e70f3f107d30b559cf30e8c308c95d0ccacd2d51e95ed69c45e487815682af13c43c2011a40c9e30c8c15ed72cf140a3b1699e2a400fb904903d5dee02aca8bd10d9a9159c4c8fa84662edb4522e5d42137e0397815a8d8db7f388c9386a20a6dff2f5452d8ed7737b3f92f97dd197cd66ec4137b6c41f53fb5d95a559fc218b10b84c301a8f1114f60bfc018883e757122c5639ea79bf5203d4f3d624ecbb2571295e98e2418521e7f3be34defe29e40d929b45b5cf1cbbc5bcd66f76fa9e6d3b45368c7052c0fa443fd788fc17a0b853f09fb4bcaf2643d38a683b24dd066da07b7b5c0be7ccdc261bc76b4c11a91128886c6527717b1221f192a33246a23243a4f264152d04bf92a11d5ab458aed6446b6df3deb8779ebd7a52a388d3fd6c688524bcec8bdd27b0cb20227246d122daabd35d3f050bebabb527be0a850f87bac60337ea00e2d93d349afb0b85acfacd4a3884be1eaab7678c34a8aae7c72d00a5db1dcc2fd9af6a52de91703c3ccda9ed3c0c29490a56efab54611e9501c9316cf08b3d9c8530b77a3b518dcf060681df5308e6e350fb8ae7c3e1e175e6f04e7c59793c6bfe40455b061298d18cb3a84622e0e1aa11eaa7219e6b7cf5b7cbad463daa664091a79dcdba190eeda263558a8cbc2a9d526778ab7067e3aa3613912c7e028468a4c19f0672a7dbe7cfd081c52722d24fe93a8154711715b8cf4cc5bc6b30229b9252eca156ae57469f22d38a0fc46427cec9b4971cdff1f100d9a09393642f4aa51f3fb7c9f81cffdd2095c42cc0463e0b705a0392c684ca83015dd73d731c89afb754a4e3670f0d12990017f880f25427552e512f647f8f164e0eb5478b1c9600bbb2e110828bee303c413e8f37d3185487b0749eb6ad97984f55c647ebc3dcb3e9903165773359855dd003aea668b1510391c81168da327063cb5f99dd3d49462e75603d4e0b475f6c249f1b6de529ed86f932388bafacfd9dcce1d6352304bef7f5484f182a256fcfc683c4e3147c05de89f9b837b44c9bcfb762d17ce1d263082f4b13a88d2357fa94e9d0fd65ad684be7ddefb5259d1ca643b5ba4e2135ef8f8cb430021a401ab6e47af3d6cba5b1f0d52c675f692e303d89266c2816d0263cc92a0caf99fe00cfc45ba2dd526eada24e5e (by decide +kernel) n (by omega) (by omega) (by omega)
          exact odds 358 190 164803 339 0x92098276bbed1beead256c6faa594a1b5b01f2299c7d85534d95f2f639aa250e767c4052f3ccfe065e9a59fee9da3de8fe3008c4c1e6d01be5b61abeb9f9ce07049840722b1eee1aec09ffd70bf33d4adf86bb2ff29ad50e63859c711f1a030603005bb7c674c096bb5028207afa058fb5856dadf983e48642cb74fff3290359f39cb8499b7b6674be4d662a89e093946889d471bd74ecd9a36a000fd660e8892d7aac7c0a06462c384a970443c3d61695430fbe1232ab63981a5bbcf33c8b668e23d4bf5e70be6d63c0618335519c17a95d1ab426e6ee41ec2f49af40efd888709b38990bc8c819fd720c2583de672102a7e5b9f8a2dfd16e597a3649d794a342a8ccd33b03a6080cf0740573e69d22ed110ecc513c3ac415f4ff7eec1445dbcce49518b327e0645ac09ae703f304391d3c7bd9d2ac0cb9395f786c6ab1fb68b0502bc45be9c581068e2a867763d78e25bf5189aee2165c6a26101c8e79dc2ca152cfa930d8307fa0d11dc73588e978cc7ad9f177b4cd2507cb1b8d70a0302730a58ecc3a89a0217dc6e0db44de1ad1d68318e83a1dd7ed1eb476b02d1ae68ac20677959b4fe5bf01200a562e09ef49531d94a3f6beb72ddb98d9a0bb8c8fa12fa0de017e068dd0c160c69d3926f68a30465139889826a8510f5657fddd559c81a110c7e7c1b89d41da951a92736c045f74fe9865cbb73cc3b919512bdc3333e4d04b0e60f0fef296366356f8c3048f1cb7c721d6d6967907e2933611df5d64c1f6b480f09494a434a330be85bd59f7ec079283a26a2f1c7e1d69280fcf8b5150b01103cc8a8000d15c97523628363b298a9b4172395693598b43bb2f9341f80e4d6a4973266340c7eb807dda737e4fbdb1e028d24751e6b0cfcaee00c4727111c9a6b6dd46faf76bb41b962e0819ffe09a9b028d52db9c489a0a60fd7e4a90747590e8b8c60e59f61afcfdba3f0082e854deb5df432f67aee61f4762917997876c8365c128eaeb7c293af26161ff544b4f72c187aecb7250d23f29c58d22d12fa62c037820fb6e1a727af584e28c4ccc8566faedfaa58890d56d1e073d0be82734fddf51bcd5109450cb161a630b2a1a458e022585ae0ba24bb2a7af588c9928a05733e7ea0f6896c5aa4798f037ccd98c2e6bfd6618c412bd49a92f7053303fc2b8bc3773d10f7b585513042b4be1a010a79963718b15f03e6913a5cfdbe597de987b76aa77e2304379149b05b89d9c53cc12544a7501a1a272d0861615d0432f17f93b9c2e4a54f62699f4326d958a59 (by decide +kernel) n (by omega) (by omega) (by omega)
        by_cases h339 : n < 201415
        ·
          exact odds 372 195 183109 339 0x11106d8e3aa240c689535b55cdce8fc392adcace59d8467e3637481d0ee299eaa2a20bad30e1fe4cc0df4b304693fd2eff57256007cb3db13ee55c10244ac914dafa0f1fa128cdfa79bdce7ce79a8e5ab036713bedbde4305e5f2ec548bcacf2dd2f2d169ebade9f2b1cbd2b0700e9f4a6ada30ef7f42c52f6d83bfa18d73e03e566bd9a2b8cfcd773454ee4b219005c5dfa0fa6cbe343949da2b2c7fcc455e524d9c02b348f7fdb331ffdbf86e2b92f2f757196c4dd79bf6071c88d24ecf817c0561a7eace4fbc4c2297a5f3ddedbfb139a6b5164c232ac684bae94eeb5bf914990b1dd62699fdfb8bc21cde91bac8189d25a834e990f1d2767e5ead005af6548417804ca70b77eee519b2dbf07ac7588a41044f41b0747d5e59850d3044510fb7975726cadad321b7c3f014c30b84dfb71b3b0de9c97872aadc99b857985829502e8bf5a02c9a240c5a28a54c004c5d6881f26545a1a912061a6998a665cf189ada07f28d29eecb3127c60b949084e2cbb250488c1673a81f3e99661ba9241ae9907ec7a8e40570412c667a1fbd9038b13c40220e25ad2a374cd8e8e18c65cba6de3e6b62decc15caffe87dc86ec8ee35bb81d7f7dfaedcb6be782a77ab32b64c61ddf76d734b85a9fbc3960b77a4916ebd471a66a4c9d75b7174bbe98138af153da2eccbf0cb614befae616c97e759d2f7a6f489bdad909a6b4f0d3635d45df8fb720c9b8232fd842a887a4dfedb773d37699e9c81a9c4158f644dac01b5a6bc218c2ce4a362477462cbe9caca76c0f1d1ba6b25f5bc38384ddb703b54531f86f2e080b723da2e665c3d0117672688b058bb8b43b34dd68c34e5a6ac7173cd970e07e4fdcc2316aa229ac957dd40317b142b9c571661dd38673cdb750666c7c82b11cdf1c1a5c0d5dd31a832a07ce353b92671086ddea9d5af04871a1c18f8cae8542de02359079dca0e23aca0e94fb05db61edbe30606dd8ccdf07ad86ca8f8ba68222528a2365841c82c32985657c60954900b64a6ee1ec1014eed3ab6c481bb6577bcd0d8bbd64a76fbd573e62ebfa54edded43a433580cf997e71c253729520740c202ae05f3bb0734cc9e010874633427748f5f3df18097b857de41a4791a5255ddb036e8c057b90b3c9cfec7ff2f62318a2031dfdf8c72f744f1d0db3144f8d5f349c3d3c2ee870d835091271318e4f563735f746f355f6c6b101c5c354b5d140c0327b820db048bf160c46facc3ece454efdacdbc129e43225ea8fd40db666c0c8b7927105d27f01a457994200cc20e1f7 (by decide +kernel) n (by omega) (by omega) (by omega)
        exact odds 390 199 201415 339 0xd308261f1fd23b16d2c1809f968f41726ed04fc0224091d6485a9d7372977a96bacaff97ac72a0db72cbf9aeff7fef942cd4617e85fd3ad871bf0da4fcc04da9f11872fd005d25b451328035b6535da3d548eb244a57ab8f3cc1320e60ff10fc032f6549d58fd56f876cc4d108c98a4d95735b861b1f55a1b77c137af712e5e25101e3d749f3aa5f475626855e20665afe7aeee7f2d223a3575e0dd66009386b6cf63a78223af38b627a42a135003b278bfa818fdbd9dd53df8c5cb4b0bd8c8d1b7680cf6a5107f76e731816c34cb16cf469f5eb61bc165bd21172cbc34d3233d6a1b5b2266ce0f40e11b4b89cbe708f125595ad51b7468d604a782f6a0974db112fe5864ba9df7a19fea6fd7a28cf2a6a2fa4b67c82190f07b20e39937c34bfa940d4dc1a35130fbcf2b6f1df6e38a1a2e2495446589189d3caedfbe912f5444f1969c91e9fd6479a5219d762bac346236241de6f4855608a44f86aff25bcd2e1e793512e4a6f8d02c3320a6d3a2229e8ecdc29851193a9a6e1fa91a88bbab1407b9a10c667b5fd33dac3fe43aab2097c4af6148edccffd09a222550fd5097e30592e6584db1de02973d0f24bd8bbb19e7d4babb8de395359e947b484fcaaec3d1ebeb00de11e184a741f8d3eb07043e605458efcd9c7fd4c91a301dd1aca472427f7c00773220fcd9824678066047b8e87e0f306394846e83ca3ebed332654e3d521dd15be90a5f4628382fbc5f16a90831507c4deb29c64d95a77efbfe113774138782225c545748bf2e04194b381c4699b9a85f932c428b857e7207a642e29f5a46c5e7ae65e1a6000424a443cc86626ec5c1193127551ff320c2eb1237680d86417fb3c24f20bc46142ba240bd0cbb3da9f7a4fee56ac3b084304dd9b404b39c7d6f03866dea11a2033e681fecadfbbcccbdbf3c1fe46f28db30086da1018ba0fdc053d8c31b90b8a0f5e417119afbe09e4f021e452f66535dffd486e99ddffb523afcda8e205ddd3aed3008ab001f125d73caf8d22eaa837e8b7fbc4e388979bf5f85cee4968d126aadd72da93eed1debe0f74f7fe167a6805897de8d7435aad4a2a05d67baaf1204ab22fc4113f17dd7dda46c3bc624252938cd3ed4f87f3798ba570e631d477a975e934638464f6f45657a58381fa25a69ef05393138d7f3bedcfb01b64e5763bb96c86e7820c2e2a4eca6ab2ddd7f04504ae133d8ba65db013216e45222c7da73b1383fbfb0c83b9902f1532a763bdbb4cd5d562fd6e20af2acb988533d696550ff7963968385230e580604edf37eb (by decide +kernel) n (by omega) (by omega) (by omega)
      by_cases h678 : n < 256333
      ·
        by_cases h339 : n < 238027
        ·
          exact odds 404 209 219721 339 0x5aeecdbaa34090a9b6a2aeb6030984ed0a41513e02e05a561b5d383d7da0782c5ad2d3622775d17a46be160c150385997c0226dd70865e718bbc052a17c12318d8c302c271a9c4e743a8a05a44088fed840b0687f1dbbe45e82662859a9b0b02d30b375f42d8aeeaa5f088af3a86168435e46e7c62c28b5f39aed2f9e6b9263d54ef180868f7dc8f2aaf712c9fff7450ae3d7e980f95ba4d9cd6c8039b1fea3cd100d2c98e269da7f7225998715b430d30a9b3d8c5177bc8fbc6336cae0fc23da2934bece6a91d12731db5a0cbd1f61e2c65716f58e5494666fe39dc2529336efc40381ca2102a2e8f9fa921befa7e9fb826e792e952db8b2328389e01dfd4d08f5e8e70f9e5d31fed1f4ffcb39bc1a1cd122ca50be3a30a7d1c29729be1f5190e3c031d001f3dda8100507d187c9208570bb4ebcca5ee00535fda782815f3440141c1330c717e7333cf21f843308c5e39320e52295c84a28882e876ca1493c9b61c1dea59effae84221ab37602b0363cdd3dbde82084e5782684b60ed9db7e3ba29a5dc84f799446199084c1507a1c2feb53faacfd81ac220f61fc99066e6c3630a1aec994c346e403b7062dfb8b1bbec5b6d13e2c96b49f81b7cccc6f0db6e4477b2e103a65c4c9d2329b65716718e57fb94526ee374e0ceae01e60b9bc70b4677bf42899995016b5cd9da90e8bced96059227a0607c337ebe0ef90558e4376c548c3c78ba1b38285e6b98f9142d52c2f5a10c7d953be111083b961ace5245f971747861140e913ad07df31eb1e91f13a075b286bee724270eb3c3bcb82db8761ab3b2dfb6c8d9f75850c8a641d84d98f663a6fdef92627a7027bb22c1cde949b0c2ba41d4c17b67f330b19021fae7f56663cff245cca0ef620c136d9f71084715d578093a592cb7e034d806e234267d06eeb240fa696cb38669815962a703f35d1caee68533c817691a5e99e97943c28abd357b66d5b29810e748fc8c2cfe15badb719d0d2e44657d3965b1b702dc573b1ccc64117f3550cbd2df97433cb4bed4c174b86b1d159cdbc77a458bbd56073837b0a65c6ccb534649a605cf194cfed5cbb0c98731401a06f6de3dc8a1241a8430c45d4973cf8d0b815ac78377ad848935793c9c70f31f8b393a82a1e1fe44507f7656ed4169989d6e2e8520421ba152f1791fc60dac161c1342bcee0b32e7e9e66bf070babafe373d113616c73dd27e9da24d1364c467154ee20419de0858a9275b2a9c2625aa1cbbea6973dc5f72b24af0014d2efae4f2fe3b2adc7eeb181f4242f303a8d4bd9ef1da5fb7b4 (by decide +kernel) n (by omega) (by omega) (by omega)
        exact odds 421 221 238027 339 0x23d107df4808bbbabdf2a8a45cc309d059ffc874015c30023d0e85e8375e30c57a5e8e9fcdd5032df9b74794a65e34035517d995ca9fb85123c0558709d2d690c375b31074e9b1ee450692eee3e34853f5d3514cdf6f747431d35d4495b42caf1700318a7a3c470ae5849709ede43078a2bbffa57353e033ab1b1c36cf80f81acf13dfed38aac625d20698756c007600a4fae2e71e5d6f9d653bb614c98f003cf886ebd05043c2cbed5fb643b2c48973f55cd3c8eb20b06d89cebf35b11d94e4821dbf478555ff150718445cb8c465e64cb04fe0fd8698e4da4aa4a8fa58fb926a2db2da20b135ca3dc9333e7700d0fe5b5d3d30757d5f68d4d514a21bc09113fae37260eb43002d16f128496fa9906fa1a4aaa40fa38ab46fad79afe4afd2801e7b7dd86b24cf08c0a7f636543e1d4b716c7c76560cd2a5cdb977ae2ef9b6de87ea215a2d07c8a8812f3f8eff3918a193951a1bc4c3cca0f455a36335e5ef50c50115122aa71a7286af80622ba7f234e3f6887d4d4729a174b4f2eb0edff6ca14102faa3c24be31f2d38d37c07867a561850878c8716f33dd2e7f8597b10028d9d0eed92df67a0b7958bd169e403f72c30457946663d1f389845e5e431ce314725917f3fbf3d6b9d8dc280c1d6c1c445de02193cc3dfc0f70d1198e6a10b7507b5006e2ae5355a0a97edb26cb71e69dd8c008f90a9356b23487f671896e9aef0e348503eaa7a5353fe2871c0dd3d2b2bca6088e9721e01458fe06d231c0517325b1c2452f12735e8c4f7f1c4cc5c86dd6b9198607d7eaad9759158579a284e755b59ca403d697e4366057a1ade9fc4d942264fc0a43b6cf66ef296122fdec1446b919f8d80991c0ecc6551b65da30aace64fae4192f1ef6b914a7c7b1263a73d3d00f6740be30e04523353c5184e6405806e399967fa45deac31afb375600cdad08dad51d5c749f32fb3879484fd1a9e283e09b93d336aaa2478c6999c60a17f19fd06dc1d131f7d0f69bbfc5c4a9842d543b56906e943537a2efa3b68ea689b370a3465206ca2ed8eabba1cc160d89103ba6f2641753b5d77b79f4b99bca02c36fd4ea04c6962952c9d577ba6fd26635cf1bc56be424ccc6db26781c1ce1c1fb186e844be89b2669a9cd8f84a12281d05371f8d5309f17c7ecf9da4402ac4fa5b0120d0cb4b0be6308e3f8d6541b6585c0fb3094cba9092098aaa4f051e601ab6129921c7c7fcec420b61efdc1da398c5f1362e8a253021a0ea1ffdb623e533edd34b575a06beebed2df423d5ca0d8be3b22b578f134a72b248e090b7660b85188d6f7cda (by decide +kernel) n (by omega) (by omega) (by omega)
      by_cases h339 : n < 274639
      ·
        exact odds 436 227 256333 339 0x7322b13e429db000dcba1cbd1f62a9a39488a8d739b23cc836bb247741d6a43cd61758e38525ba156d173097eb2abda09a7f4048722ca229701b5a2cb4ba02a60dcd8cdc7233dcc60dc70933ad5f35ae755a279a3db84c84e48958ffc952b1d421727eb6bf69b4e39c3dee822813fbedb43a7e1c060c7a7ac0cab2d4ad060554286d08d85954209dd241f01d5ecf6dd26ae42a942f866b0fff9e39faba7054dd91c4bb786e968b1ff14b763ba6ee5517a76c3df0aff4e57661a3d153c6f02a2c14ac81dcf285619880a27ddda42075f6b22d65e035ca0bc5720b973f54abe54ccfcff6b42c6e679c73c92572cd7214f46ea2f46ce001e592967b0224ed5dc603a0ef97ed344c47db7a5f2adbf4e774aca0f97c501ac7dc0ca12592d41889578c78038c9c61a66050d1988a003c50f43a402bb9e52050f2cfaf0d4a0178abeac17dc01813807d03fa99d4c1925d7dd1ed490a99a225fe7a9a8b1ee63108663aff4e7397e9cc7f52c62045bfc47ab3e4d59ae6d4e1862aa926c3e7fc804f38fd8650738da5182f800b8185059170fe2f00df4c637790b4ab16fc10a666f6beaaf709f9c2801e99b73a546353412407404ae3ac40e659847c4d8cdaac0078f26ee61b0650a95c114a90e443d5cab0d5ac6f350307b911cef9cf09a78922deb04b1767afdfc8605f6608bac31e431b5eb3354df46ff91ef88fd16b08efc780a125ab3a470e6f7239f7729dbea62f410bbccc2b2479653459f4c0c4093191430487f752ae4dfc740e106115d8b5a9af9752da38c321eb01ac5ce0c4ebd0920675aa4835f0c48ddc771d4c6a8dfa4faca495b8dbae781e4bf5eaaf70b41352058438e8b4cb60bf9bf7b07210d2ebc84e3576eb77594c2644fc23b3710414a2312a42a87ffb81b75252cbc07fbc8a22f87fd29274a7bba97783804f13e15241223bba6addf5873f65dbe740414986b3bbf7c7d80a54acec9d3b01b435aafa668546d2def965b248517171ebe65ad89795e1d7ec676a67e8b69136f2e98c077582d9d13a15d14e7ff13c92b1285097021577ae0c47255d2947fd0a852995edac4147a72f58f925ab5fc6d8c8745103f5574623c15935097cf81c2d0853df9d22037e1883c30238e8b45a3c1810134781ec572f763d7c3cb7583ce91371e1f651c45950cac32d8989a455c1f7e63a708c4871c8de76cd4121b5e9beefea9568a4b313af20cc5371c120c4a3c8c9374198e5a127b05f22f18ba136a5fe4019befeb76ceb10e5fe4293a6119fb450f353456b86bc900a3a6f8108bf2133240a923798b1085bfaec41e5fb241e4eff (by decide +kernel) n (by omega) (by omega) (by omega)
      exact odds 451 233 274639 340 0x72f3cb98378febe012a04449f8d97b7cd00003369cfa0adae3c19a3c895cd8da396514117fb31e8a4dedbb92510138f7ffe47c5ca3aad2d788cc58b9ce727d5a5c71f6731cb5de458e91d0aef0683b632b8b31554c4b994f1d1c594f98172d2d36666103295c10341fe2fcd926e1b2ca744fe220c4c86d4cfb320999f15b52e4c7e649a7c16664c244f1d5ab4211e7668830d7c21c1cd191dc4a5784970b078e10783289e89a1938987264040faebaa10539b1631a0a087accc837904e2cb91e92dd8367edbc45546f39e29fc03ccbf127717add02eee95d510e0870194050ecc03e552f47d50f19bc9b81c3298522378b7b9f972be4a04dbe9be7578820615aaccff64f9230a0f4d30d4f7495678bc2a2dc71709d37aca79cc28e57108ac250f0aa7c5379e18933dc0f478750c0dccb37e10c72a95fb79f81b55bc3815667bef2bd28e35e4c896549ded8bb431d4f92929919795b4a03d25eae988acf832935b572bdd332af8554417487be32555c7ca265870a8e771c44f17637c6899d10ae9a96a0374be1cb7bb34b30b377b842cd3ed426ba94b2803624d7e1208c8c8abf95826fa14a622490f38e4ec490760373671ad85e5510fd58750d5f79ad7a1b3b982175a1b82231ab6663cc59585953d08562a50af00854b4f7362ab860a19c16eb4c23e4e8e0121c1e245e9fc916a5577591cdd5ad4b3326494730553fce79cf40ccf1c6d8074ab52f5a8c3e982e3a80237feb3f558286c6af17dbab6761d99569a7e5e729ca64d98c892250c31bfa4e15684ef9e45566550c1c64248fb888e8c95dc0dbfa95144ed04fe2b54a5e385c790dc667bb908d69cc0fef62311b818878c2838f51e788763bb9354b17f081f55aee714a6fcc61560d7dc13cfad9d6bcafa7c5f4276e8076cd0901d253c0a7cd39d010ab9b085199bc1ef11cbee2200b052c0a49df1a51600efb79fec3f08d5242b591fa7d181036b22793837fb77f865ccac3cdd13d47e05706d67fdc4286b588631ce98e44892f096d87290c1a5061b83223545b6abc37b04d86c6a937e1b6c75106f76c35a5b2443bf692b0f432058f2b815696dbbddd0569da183c69ebb5ff188f77753f61b81ec498bbf2e366f95678c646aa4169f1c56bb67925c6e77a349fcc03013419b65c791f7c0a96496e832b971eb1c07648b7935683c01ceb025884ad3dd889f44a3dd25d42ed1ba4692dda8a3186c7f90009b2fc59651202ee3708f2c508a5da3c46412735bbb5439e1bf8179f54f16115ebb135d886126d46d3cb0ebc4ed441f88c0e3811bd59f6ca72c305a1b3870bd575298d6adad2915 (by decide +kernel) n (by omega) (by omega) (by omega)
    by_cases h2712 : n < 439447
    ·
      by_cases h1356 : n < 366223
      ·
        by_cases h678 : n < 329611
        ·
          by_cases h339 : n < 311305
          ·
            exact odds 463 241 292999 339 0x47c97a68af1eb4cb3a1a55816c217fee142d66aa69d5a609631175c2e3f03793a77591c944395fc87d09b83a28a413e8845c315b4975bd677c9e77c630839a3318b06a71158de30225899c29dbeb184d8cee9d976e2c0dece47c0f6e16d9bcf9678b785361a1336d454d2d2607092228c21daeeb8567f86b47c8877518eaec164e324fa08ca0ed679055f39c17b08857ac2e3924f9460c297d2aefdd967a86cf8f6fca76630237eee20671379579b442ef63b0154c14d47ab9277506b2110967bb065d761915b028f8c333e4a5fea64fab0d260be6bf2b00d94537ddc0749c62657c21ae569f412f313b7f7a963937f6bb4068bd7816a26ff78afd0021eb210ea8471e68b6c7beb6689607b9d4283e61a91df896b117b15b438a9cbd857240c19d91e0f6afca4b9f810cf6ff1ba27a2660c0c773666af72c757deac4960b2580fabb37795e7dd24d4f11de5230361b653d0f301909701e7546b9bba1a62ea6481dfd671dfa6ac4892263853e02192aa328370f00e31d4e4b41bd31de4ec042f90b22d07b09b3176f0a3aa2f64c462e98e8e5ff823a2af1d06ad39083c806a39e4bc8aba46e47ce63a9c6c4e1f89de052ffbf19dd2b584d8de9c0cafde328ec90302ac944cc557b2071fa450b2e320efda1cf04598fbef4862e5ea697ae96b1b7f7dcd7a42a065dee3db78a3cdef22352658f5f82c2d0d20d9c48c71bf02cd4253184c8dbad4c16040283628df710369df33ded4cb238c841f6d04a50a49ace7dd5696874ce558a30275effd0dece1066b28292d13b6adb27d7d79049695de683d74812f25a83afd83611956c298e240c4f36d3eae2eab0bc10239ef06d5eab156ef7022045fff2a82909eae0a1d1c1b0ec4ab5f4256ca5a149853991294d1a84e18a94bee834f1c7749039e713e302fbdf78a39fe0024a0009fde092e9eeb81c954607e25e567eed52770d17c3386e627f9cc284d693d9fdd194e3354d215acb9e0af022411875ad4ea02e5a276f757e23ab6b24b465404bf2e2e6367fcc1e58fbd040dd6ebef24d5f8cb07ef478dd776e91dd76f72831e98fcbf9a297f616b81565da98f2af0c39b8daaefe9b1c223a9adda951407ca315ee001e2fd153fdce9206b3bb7ea28dea276587576391042f66b15a7c28ed3afbd224d0b8bcc40f72464ebc31574a53e6e32af19df3eb565bf3904c496b18e083b4803fda10ca153b9edbbdd35827721c1838c21945d5934d37b89c761dd5b3fe89482bb2833c7221efb063d0322abec1dd696d3748ca65dacafefa29fb5d24fe58c57d8dd96db9af84ca921359d392c3396af7e558cfa942 (by decide +kernel) n (by omega) (by omega) (by omega)
          exact odds 477 244 311305 339 0x135b6ca549cf7c1474d63f7e6913b3589be9456349bb8936e9dda849d793b479138e76fabca84a556ffd61d0934042c12227a4676fcfd8bf6d49fb9a02e463a42a3594169906c5989568a38c74bda1d5e74cdbe2c3aa881bb2b4ac30534c3254f40eab8fede7d1b51d10ca8425163504c61789b58ef24dbaecf74733b1e95b64ebae25eef8ed0a8af1318ee28e7ca28e4cbc8d000befff8ef4926b3a5df2fada90bef3aab7095b6467613bad72cdc1770e0e6aa6eda4a1e5f155c830af0e7e45e5dd90159ad9a6f8f8742920d54395de74130c36ee9a72ce0a6b68b319dde0bb7943c5cfb58a877e1864f494c721a93d085ff5d724b9562d014ec5a22e8f06cee334d80f2cc7dc8b16512395561d8a3634132ae7b3dff54e0eec420db914b6b3aa8f4267067f2410c0c6f209dec76aff84e5bd56720261f67ec22ea0d4e89fcb373593eb6780012cab9613f8863228c838169aa39d3a805cd2c1cbc7683e5b0c5fc5e94120ec398eb38cd15d0db3b37bbf7931b24816904d9fd9b4048ca96081fb2b41d150279041e61011c26952c9f221adfea51b6884267c663d4baca7157cda5d4ea9c1ac9329d49c60a42134ff41ce34ac47c86e245ab626dec0cdc52d09794517b9c96e50c61322b225c9faa741f9022357f9881791bfaf79e9d8809adec8051dff929cbb14b786621eccdc5451b3ef7ea0f2b0f3a350667f7127eabb87e756db455d9eee75f384a48b6ecef4be06c44f69eef7395747b16a9ff76982e7ea9798d8f0388ea1a72a5851b01335cbdfbb019489558f296c678e6cc9e43cafc89c96290409ff20ece52a8a5a11ec42b16d82b188b04efc54cac44b3d6413ba71d14a92e290065533e3e6e2f7b59afc94fc9dcf51227b5ac94cf332fc9bf0ec6c9d940e852d835e96bda03a454ebe9b6377ff14bb751c056ce4aa2d1158d5ebecbcddf8fc7513e65610448df77bbf0728b2a0e3079decfc8ab600c1fbe773abfac6ad1648c8e39f767d72c776f4f6a5f74509759ee3e1c3fba36153564408cd1472f739a0e7a2ddb824b16c754242bcea8ce78176f8ac0df8c558e72d3b28fccb26a840a227fdd942089d768fcbb9d7058c483bd0e5b74843ac6f6d637b804bca6fdc319af9f94b4f438edf6921b5af2bbefb6973e3083545656430d6a78a4386e36aa214ba9499724f560c2209a8780a1b6a753ad50ce989b04957cb09a1bb925d1044503e2a249c8f5bc6c389cbc95ba8213710982906937b4a7789f0be45873ed4e0500cfe191d76ca397fd40bea39088bcd5a13bb72ab955117666a03da12d9e6064dce3f2e782e79e15a39a38400657d7 (by decide +kernel) n (by omega) (by omega) (by omega)
        by_cases h339 : n < 347917
        ·
          exact odds 490 252 329611 339 0x7f69990898117f1d22e297ec2ffc37aea9e6bfc2771034cde1f59d4039e890233804e6f01cfd50948370d8303c5f394d2e75249c2f736a3578cfe37ab99ad0eed20d7875d2e971bd7204c1e14bca4e8b4324988cf6b6ccd54a1fd33a4a542a52838aecc9ca08d67da64d8d91a5218c53e499e5182f75f1bd74a19d81841a713d8d32cb3ac77e7fed3665b139f3295584457c6f129b34ab8f05a01e063d4f4229716c8d0a99b66fa320521fd9b6aa784373e7d7b5a50343ffe62b958ef54458c414feaef770490fdb78b95c5f1ee1574c1868278f98438a5187600d79c95ebccd639cbc670cddc611e925478bf196b3b65c802f59de8c89b7ae9adb7d0e2550e2876f6da232bbf5cc6fa5edc8148356ac5f566b879b7b162571f8f659a831633f7c06f65530421979c88aaf893a74e1749fb9c6158757dd64d9f2da59ecfdd40ee4901facdcfbacc0a1e23b563dbf21f8770b7cd90582013b214a1e818502bd746410710a534343693d96e980069f998bae4bd92d67aa83ad8abe7b91aeade2ea7c6c8ed75bb5198f601a3694b50cdfc568b6a557d3af999892635e37e84aca08d03cb9ca49803ca8a3adb2d4183a96f85f492ecc5bb7626fcf9a258df203c0fcc6c65d00afa51c166c054d881c48a12c493bfa3cebbd53097cd5ab6b801af51c55d71cea2694308195f6a252e9a3f3c5de0ea866890e5302377c3e9a46b633646ab010b579e078b07e8dd8d575a67c003676e4a54a8fd125b313fe15a3f329c0237ddcf80dcfd588684bdb1dadf7d306103e1ece7615ea06a6b054523f6fda0f18575a0e85bb7c4243f89bf78141ba7be3e2d6b2dc99e9593722439178037b1fafddbfac26da861a96dccc8880f131f3d6ef852e12dd6c7f85e6a46a82e6cd95615d9c3de238c3918fb1d7704114e9f48a669c8b5b3ce704a5b98914001330b0583621d8da98d017f1c6248cfd6a850648dfd2b66564cae83e854a7974534a341372ee8855f8ea14fb2afa523d24e9c2010fce26d9a8ce3ca0b35d57e0b2cb36843e2651fac7c74c1a26bdd4b7513b16aa003e905e6aff709e9f59c34c28033021cf3ce8014887f2867f6f06f323439efc9fe8ea261f10a4bbc67ff6c1d13c541e22cafe8e50efde4f742bedadf3052de3363f675e9d4735a2a0bfa271d344ae8f5260b80384e9b3d49542eeca2158be9dd463d55b40f56d8cfe58eb99631cd2679d8faf68c15940d496a0e338d9558a3a69735793e095791f6ed35e33b26745c5160da33ee13b11f4227697e2e786dd948c4d9bfd1b669ae016de431cbf4d5b08355d69057ce127f4be38fc80eed9e1f990ec723caf3 (by decide +kernel) n (by omega) (by omega) (by omega)
        exact odds 502 254 347917 339 0x8aeea4ba307c612b041a3a2fb25b857d050f57da7996a1bddf67996c4d0b278ed49934a7c7b9930fc3d0e26ae2072d6237e490734b04f61bbb67292c7945ff52b85c820d0e6632d9264ebb40d59561a49ffb1741d56dd44894e1a94852f197d15461e9fcd381df78fb526ac2c604f4b19429cf830bdeb7caef887837f202f886baa01e2662b1524e14ec6b654af5fdb4e76cb97ce622740a321ea50ad4f351a7a2ed3230c1e35b31f0734534af53503bf87b6ea4963253b8d6543d59f475100743a364259333c1f267176f50ca7eef7efac816222df250342d87b7632566450fb5f21362105fe8f887cfad243fa0aac1b0b4a0884da186902b8be8dad00a73f5122136adf2a59b2ccc261e19101876460335e5cb83e561f70f8438082ba2d1b5bf20505784fbc3a46d011cd038bc2217f545b784e6780a5c24ea7d3bae5e713de2ac630c541613c028c0940f3e219c454249445d1367f9c1178f9b443d8f2e613ad5fc2023fdca454807271646784ce2afbb65958ef8c0c4cd727456e4ca85b27c9ac15881082a3eb01ee90cc9bfa6ef1d1199b67488d952dcdfe97c48a3ba4394843c332799712ce05251d0cc2de8c2e28cfd22ef8fc8ef720016b2140af44f3b19b0181fdabe05f7dcbcd089365f17728228bc7af906e5572e9200d2b47e86dc94ee4b089204d9f3c7ade7d5efadd8095c55e1cdcbc988acc1f1b401b94dd0d00b7c17fb738b104649dc24944762171949f1ee23339c37745f82cf47d7dd79a642da77df42a7f8840d1d42fe7dc941a3d9128dbba88788086b7777e290da26307437550b546fe7091f2395ff897528ee980063fce32852756a14711beb13ee4ba753e11fe434c5183a9febb3e0101f44a20951c3887fedd084ef98719e0429bb6d1236d3656b0f7ed3180bb84fa912b872048a5060fdf92568a7e6dcc934ecb6028c1283c60359349989337afea86dfc34aef5445b22e410af6974e68e5e98806ac350909902145c3f65e5a13f71a23488d4346bca1c482541759d97b15abc9ebaf0406f17e5ebfd4dbc29b96bd47a14a801e9a76f04efdc139895a19bce67d62e4460723839efa1de61d1ed4e4349c3daf1a8449adffebc54055ef4e84353ef91eccb9be6e11cc059c983ce0156685c6af42ac9c332891250d2c759962f86d44d386e4729abc036470f8922ab9900aae23c70c3c2e8bc602f1823e90e37a6817bbd1274e1bf8e93d5e3766ca3daf83bd28afb2d9ee7cd2098b6544bea656dff5443bda1e6bf1f816957d42f0861f9bdc61366c26fd54b0f9508eef66fba044f61358ab8d6ec2fe06591d25abcafdb1efc913c46d8a18cc (by decide +kernel) n (by omega) (by omega) (by omega)
      by_cases h678 : n < 402835
      ·
        by_cases h339 : n < 384529
        ·
          exact odds 513 268 366223 339 0xd47520d74673863fa0e1eda50b0dc8a1967565476d66264cda8e02dd41e9b14d0a9a27706461fab994db3119971b2db081db3d4018b2bb944a32881d259632f257755355604b90bf201f24717119af3067c65deb03d1288f7cf6183513084316a0724797a3d0adb024e86cda0c7975c142d7a4d996b98ea9f41bd8cd319215eac56843e56c4748386b373da651ed45677bc2d8704f875ab91c6227a30731b5da7d8aeb1fa9d577ad897875008cc7aacd02b61c6430d8692792ac0e5fbb3eb6d82d005f9f76e181da6a35f9e139a23df8f2954c7f99c395e6a5baa49bd213a6dba40779ccbaa68dc4a54baadb78166e959ab9d04783859969d6873d4cc5d289b840acb0e340df2ea00141cf9422bb522753e4d04a82a1a94955e8943e947f2468e359c25a96f81a15462e6081c373a1db0c884adda43e59c20c8a5d97969bbe3aecfe74a598ffd368b21e866bf5f382bc85e08f83c9e6857a04a44459638f6c52b247f11b9e244212524c398f317fc3349bccf143de7b36a252190ecf4cd563b649c10940f973c85e2ec29180f1427b80a08b5848b5523a415bf73e063cbaa7840c4c9ad51bd977e537eee4ee4f468117b844fa294d27ec68f56dbcc4067fe80147c6a3817e6e35ca37baba1dd1b69d0ff827be100dc869bdf48066400b094583b3b06453ccf78936a41182e7d8ccaa32a52e15e756bfd928419236d9dd8991157b6268e24650d611a7790d7b4d69b8d632e45886bed2363120a325102c6d90b156b5b94f68f2cbae018892743c6f03a4b71098b20a2e3006763366b8c903624bd9e32792b3c60729a2cfe85db4f3cfda69b8f24457891b9ab498633b28750ce0b7dd0dc6dab075ba3b7ea5f4393dd7deb6aa0594725df3f7e04d40c69f2fe1bf9657ceb926a9954f4b843246d9d9ac7fba4e6207c415decb3a4d385ee37fef3183dda82aec68b57fcd24822230dec08edea7a07f0093fcdaf4133b98093f50545d695fbda2c0844105ed7d8e21f92916559b1511bfabec05ae5c5a7123ebc9b73a54ca3dde1e192068a2435ac7ddb853f6be2c2a17e204f72daff572dfa4c002738aaa4d25335e5d7f08718e833dd025cef664c0949a8eaa2eed2ea5dacdf510f602148b92281f2b98c750e93f5628b5ad6b1c5cbe8ce627d2c659a19fc703e28ad2861d29ffbb2e90abb033a102fcde9e5fa678d03d8554bd61bb3810570bd5262e6b53d9e4ab62bd855e5b6726119abd27d4e5dd14992b1078f603480b7590e48faed7be7b5b170efa97b01bc62610adf8e86e9c0f589fb1961f7795876cdd59eeb75eca7f90e9775d80654328d32bde9aefb1e18e2b217f58ceed4f (by decide +kernel) n (by omega) (by omega) (by omega)
        exact odds 526 271 384529 339 0x4cd0e6ddf04e17780f57a6c526cc7eaaafc34a9e3d7020e66fd6164af6e2ca49a3fad567700abe01c4f7572a73b5c5a6a758ea67141fedc72ba0259d6356627fb101cafede3097f2018822be899236b44d622bd5e0129ce8a62c97948e286811a3c335b05cd810af80419dd0ec650671844f6864d63aa6d1ebf5f35a730feb7a179740c707e6d63fb478f6e56d10622b8e1447c9e47840e650542bdd3e92421eb60cb69b715fecbe599b5628bc5fe246d1317485d39ef14bbe71a012ec246ec694fe9181771152da65be8dd5d4be1b2bc889ed32bf5c78834c86c8c31c8b9bb01ce7f684180dbea2a6b37e68acce8639c2c9c32e87395debcc3ab3f20ce6fff5b4721204cceba1c9a04a7d7e3f43851ad3c7f73cdcf14b87de8c3c51bf7fa30245d59692a2b0b910aac1f2f2cebb6cfebc53d9cf43dcfd7b8bd3d4b7ddfe81cf5251082d82bceeb6e64c4304275cb6e8d64987b18c36707116127bce37b106bc5342f673908e9e87c36a30a341be2932ff3127c21cb196fe669887ef9b6ebf73854f78aacfbeb6253ddbc60b120c174ef22b65bf901a425c576f2ff411a3ab6e4bc9e62157f9498b4d8789cca0a02d7e2cfc48bcb0f0e92c1c2e3a0dfe31deab5222995744352b0dbf7f3dd10bc3fcbb516a585f78838784d171951e1db33f17b8b9a01f2e1e1bcdcb4f5979eb5b2d1c588caefc26bc071e79cfdc06d44e77bf034834494710792df0ddd9dcb4e92c7aaec7192a542570a1eb29ec7aa9278316edc528d5f132bb238dd61781a502c9b61219079cbbe0b8c770865e10749428c77685124ad4d52a5c033fb9f7047fb9215cc0e263bd8a02c026cf03c8a01f195447bd58eaf78b1fe153ef9a6b3edbccae03db69365ed51873fcef0c761eb6cddbf897c9f35451da1daa76e3a7faf1bdefa92f1fb095e7bfc3df45fc86bc906a59550b3307d04f9a7c1a2931930e4ba0560bf4d36e0189dde7a56af316a6d9fd418f36ef8c829134bda19d1b5ad5b774818e8406e7ea87a8158336023b410ea5aed6a38c74cf66e14cf1d69f5c06682c1ba36b9f8d8310f1648d5eb3c9c1bc88ae72deb0cf81c9202239dbb83f0741dde4dda959d7862c29ba9e3c262287478e270271290b12194e6439c9bce12e7318bbf8e52989390fde05613c5aa56535535a1d0c3b2bbb666fbe845016bd8a04751fe3a06bd3b5e5b3737c48cd69f8784cd6f1f688b0cb1f0adb612976ffd01aacda644d1a79e53eacac407c3cc03fa0049e9f9b0330252b4552f764b212b85ce8433c7ea2b1d5e32f1cdf0510275448239da28be27abdb29d41ae78cc6fc2afe027cab86e7bec89a24506ab6c1c70453c (by decide +kernel) n (by omega) (by omega) (by omega)
      by_cases h339 : n < 421141
      ·
        exact odds 538 277 402835 339 0x8aeefa20b834e45e578cd5e1665afb2936393ac3920b559fcf9d0f4af436fc5e58ef2f52cfd277882274fd2ee796056c93732488876d559f72bed7063286961878c13ca35e754f554e5b0527ee2481c172245829617bf3d1c9937dc067d16ddc564180280adfa688bb39624f20ec819d169af653230a996b02a1a72b3c1c245e836dfba8632fcaac336f6aacf2c3be9266d122927c91e83a5171e2058e7472f41745d6f140ff81dd62ab58840734cc6311b980896a8eb6380959940716c37f40999669308f9746acda76277d832a4c36ca83a821e20b0b7adec5c0a41547e6ccfe257395e616df860255e3805bc8f88c4a54db6758a129f693216ba32665fd82157126df8c8c78cd8850f5494120fbb51fcb33fcb6b3781ff0a60215f3db01f5ef7fe17adee573c609e02a3be9cdc4ef4b60dd622d9d79762f7781e8c46c9703c02d4bf12790fed67ce8570ae84dd6becb14b24c78879bfc61b0e47a868efffd7273dc2e1ee091da61d2a10606a3158cef81020ac5c98434287640259d3b03ebe72f7d06d9c48cf698f784a25e55d939dd01d7c129295dbbea6b311f112cf9f8bffebdab988c33bb836d1750203b4471ec105b703c2f8c9c665baf113b891721de7153b9334649024b63754933691d5a8294bf7945ff43f214e8250a852b6149dff14fe7d4fb0e3228588ec2e4f74d3f28a1af3d47337b32f2dd032f7db341eda03fef61118bce5bb9d44da679c4993c275e002a02720b92fc4e48b9c99eff6fd285f5588c81c284870a4e019ed16444d63c86a0780955aa93fc0f7ebe89c9024a931665bbda8019c123f6d635dbe1daf7510add5b1e297b44ee88141237f25fdb1bf2664473859232dbaf9f78b00093b6ffd3e9bf89c213da947cced40235608d1d43f0227a99fc0525492f7d279c789a46ee669477def5dca8e97702ddabc5aba1c301050475188ee9413e7a7efa637ae46b568c93ed127eccf9cc280364868b5bcfe4e08d95f2fa23489ab892693105bf3ea70e1c1a43de7b9090982e9d0798fcc103211e9623907d6f49b00b05f359b76db5daa876fa36b1623c6650f46b8aab806d8230174234d3e28960168587d271e49e3a3c00eb1f0defeb7e691bdddcf3d06ddcb33c05ba9f3c576895d30b5659c70f0ab48c0993a108a3bfee45d0cffd9adf9e12ae219660d5265f6a0997dd432afada9dacd50b32be8cf08213532af15ad78ba227e8e820bb8d1db23551939cc775b82a0d33402d489bacd8d6ba916e2601fe70d0ac466f15b6fbc32366f9b7fb7ed37a90c0b34d52d7b2c4d080fe91c39520fd6b138d7ed7c5c42b3deb251cf5e78d723fd46529f8f7c0e0d1e12e76 (by decide +kernel) n (by omega) (by omega) (by omega)
      exact odds 550 281 421141 339 0x226d55ad04f3939d2bbd00f94bb7a562af43692ac632850d43866e8301c5d77720fbbf7892d067335132de50b0d2fab2d6860b1d6f1914ed555766c355655993bdff9941a81fe8cafa6892ab84c7ca09c12673e242bce6165fec7a5a6ce4cd47398af70dc76f1775951de40abdc417f757c51f69f85a2c850450ab72733d52cbf242ba9e8862581bebf00523823924a65890bb01f506ad67eec9813efcce0178c731ad7c10e5e3b9375ec516cba14f40f116b7f6f6fe3528659980f1cd7ff812f9d269a60258745d8976cf38d325127df1e6f8c8c5ad0cb3047083c408e070adc9f347f1696be1f5f1e92760bd46860646c17030cbaa98e7c5b3bf4ea742a7c1fc163f8e9e45da233c20cbfaa1a66528e52a503bee4a314d9a5ec31941e8b278fc15b13d87e707fdb6a9ebd30efbb91cb78d18dd22e55c752021bf0b80eac1502fb1c8ace8e16805549df4ce8b76386376a383ca807f82b3e7769b7c1889be97c91116e94f30eb1562ba8ea3b7acc430120eba43f8f563abe2fe4d5a53cada5a3d6bdd6e51c5ee2f958b8d98f5e04afac8c1a89c7e0dcf87bfa55ed95d9f6f7b57fa83a3abf86dfd1944b766e3e6a662703774af6245cc013df4325fb76312f4cbf043be34f0a77e3b0b9549e4389946439c89c35e0b0167d946b69cf3232c6d4a66deeb777cd9bf68f59debc810e6f418014d799169c521b468608b6c8b78cd878513e83e579c97da600789718693cf79cff918a15ec0de7df3fac33d884397f44db8fd7029ab40743819cc37371c89130524f306743de341a69c70f62303d1110cb42a3362cbf0b642fb9fa1225f44e9ce52958341b3c2734ec6a90b36d84b8744c64de9dfb3d7593d4aa74853f2ba1540e3ede0867d34d3b908b10650ef4578095b9a7e712f6521a53da44fae7e6b786de8855b176073c09e42ff3d1f268f073c0101ab883f4a1493f39b031d6c357cd92548705fa1b1db44ed7aa97a73bbcdb1fb83ccedb94b6846598b3ec0408764dbe52336a70662beeb282275e58a157347a62e0951ef11879bcc090e29ba403fa0ccbaed1d11c657462b63861de8bd0b06049fa6c6141182c1e2b445da066c4d4551f89d7d303011771c39259e2ead4fe0935e30031498c590f2360726d02751f9788164122d0233fb6c96e873e764ac674e3a63bd08096e7c7679dbcd7f4b20fdc142c1757bcb7c5ddb9bfa9e590bcfd3078916c2127c3e3c5571ac90233097c9d374e347fbdda74ea8cab4aaf7b3731725702bbd7b54679a3c52d8e9d4375689ba363e6bf2b2ae6c3193dbe10c1eaf37e2194cc29f88973e7cdf8cbb1ae2e0bc0dc83278c391ac607a515b63b915501a1059a (by decide +kernel) n (by omega) (by omega) (by omega)
    by_cases h1356 : n < 512671
    ·
      by_cases h678 : n < 476059
      ·
        by_cases h339 : n < 457753
        ·
          exact odds 561 288 439447 339 0x67493c0d7fd6edac105445c8f1f4da1d0d098022bc003490f27e171b11701261cbb62b9f10a8bf11a71af0bfae38e032ed70a843aa76ae6e81f910a541afb632692cee6caeefd2e1f5c3eaccc0fef6e12a4ed52e87f1a185ba4306b8865a69b34b78cd8b67e732a94724bbf3e4a7362f22ced82301b9f491563531b268ddaefc6287a008e1bde6e034e90f7b7582f4021c875fcef7df60b27a046fe7c988d6262631f8c407017c8d305b99b0fe47351d988f392ba765ac3aa310c64cb7f548a89cbd790bb841305c8601507ea16bf89ec907340c0fb3d00028c89841a1c662592720b91d459c85512290001304812ed69c5881d11f6c0ac48c43812e2e10115b65a453b323e4157713e1745246ce53e850159d490616cc7d0bcf76f8dc9403945b07eb8e52f82432c1b83e6bedbe2f339c02f8ee3e8d1444b1865c3954ccda64220623c866f6748d8362e2eee902cd0854efe605e645d9852c8246f092bbe76afed1168d922542f4eb95247d5049d4487efcbbafc0659dbe45d6d019cfbdd65887b4a4b5aec347f470f2056ce32982ef5ec94bd11f52dafa9c89d8ea21dceb9c32601632124cca3c9daf13f815c2dbebe1b6c699d4ebab4945abb0042e30699d4077a85d601da07edee75ead34d938579d0ea201e7eb08aec65d28d33daaf312ff1566d32b5d235bf92dc616c66ac086ce120adce6675163e37a0f654fcb0f7ecf4d32690e04d13ac31e3ecee51dfccca97576d71c31f3580b4f91a8998645bcf0fb5afff0ff44787956bf2a34e8d5bd1f2ccc81107477672f660f2036a6b3e57d162292c674c164b5e54d4fca12e8ad67bd75fdf00fa02a3202d88cefba4b4bd9b49da39877cf34d16a9798c5efaa406294881a786f40ec2ccd8fae4304a49e8be26ae7d0587e7f4a4bd4589b8c143328c73b4a26166f187cc366cbeee3b4957b0bfe203e228273b91563786940943afb34939c2fd82522c818178f8a803d0fda96256cb30bd34d23cd3db7817b1b38e6742af286868bbc5f7d2f932a2cab41e6bea230d231679968630044a00c7dc265b0418ca86b628336060b8198ab2bf05a2d00a445f02c86039b65923f27aebf871618eafe85c57783871f3966fd3b79a9dd4faa35ea466a0d5eea9688f2ac84cdc23880e34ee0253838c60cb9e891b1bde2c5858bb8eacc9b948c5a17051f0c4d8d7e4e9023a4b1ccf51e03edd0f7d5b7f006b3173dd6e3f4411c0ed204edf5cae0f7d5d10cb792df985aa2c55a9aefc8377b87b9ba6c3936b4272dfba62f3f808b57689e87b61e5d1a2a25a5ab7a01fa59a7d9cca6fada90649cd18dab4e3c803dc8cc3763ad5f529e1afa7d7540dffd1db094d76f96 (by decide +kernel) n (by omega) (by omega) (by omega)
        exact odds 570 295 457753 339 0x24d9d8006871313cfd51741a2c7c3d2f4345c4982017df86d827a71b3e3296b6f7ebd3d46baf44b87b473182298e3ac0e4505dc2aea69b50a668a3e7d91269c6b3ad5caed02e5a2c3c85bdfbf5cf48d31935649e54797965eb7ec0bf55939aaab10e1b06966193e51ffd06c349a5904c9f9f835ee637226632594dc478f0108381ce8a0bc7d74b85f3c91740eccb6d56e84762f5cb9b923d70d0dfc11dc765652eda5e46a4418d063b2e97d7f87a4b611216bd1d8f32f2344057f4e9e40bcb5ac7fcebbf5e5142579e146743d8c196e5543f90339c91bcb53b57c83fb910ca20ed3eb1ccde7aba86bd353619ecdbf289686c98273b3fbf9b3ecc0a029183d3592c4ca7c06445c57a6a2b9f94d4673c3aa11d5d8905bf1ef295f85f230f0cca88eaf277a285bd61594b7ecf847b5b8e5ed6be1ad7d57a2e3eebba12ef5dc45004df4126dd86b239f69a42f103fd43b008945c917a3104d1516f6f1db98eb0c23139bcf6e8d81f1be222d517a6a730cebfc503e9ff429db1ffa869453ac932670c949805c5d024138b96ca2bab41636c514627ced56dbe7b1da84049815c83f0a469691fbbf192ffbe88bea4fb3d8d541090325a02b1fa25294e4d339cf3bfe5cee05a603646626445502d037f55c29e3c96eba3fbf5cbeff29e57f9b4607913dcb786daf0483a07ad78b2712020ecc5ea87779c1f41029d2c74ac7f6d79d507a43039f77569b656106ec7e0e7d424187c1d1ee0fdfb102c24536de73c955cec0a8348baab8cd3f0ca3daaf4161c1ebbf9d9a9e67d17f9273b4fb61c7551dd82898d615fb84fdd8c4b1226740eb061ae24b93cc7424e019333f0199a5271cf77360ac81794f4cf3494f47797a3644459c76b3d43a5944bbb8f36bb50c633fb626a838c4f560463f5a0fc27dbe3edc5fae996d510ec2eee794c34f77dd4d1032265c1a730f6c6c4d395ff0fb606abd0f46253662daae8e1c5c6160edfa12ff9b75fb1964f285f995a184fb5ac5bbd918ba301c232bd4c494c6ccc6c76c452e47e03da97de94febe7696f78425f198e14120393ee8ee0c32198b652c131fdb93a2beb9b1f041d5ba7e1fba70ef18346804a74e900eb74aae763cca029b649ee21e4bdcab6becf5ba55410f0e4cb2f9b559abc08822b1fb2c82c11cc79283fa8154bd1f384156008eb8ab6045b465be95c0ee442d44dac695ad43977a4448613bd1455dfe862474115786ff9f5a1ef9425d79af648f5c764be6b8870a18a399dc49453ac51ad741b89017473fdba174aacc0ef481e55568ec3a8b97c460d29e34662e08ba208c0e2e85987b8f5171025e8d95b2611708aa7dac9ee32a65da3c3dc60e49645bd51ea49f52b2 (by decide +kernel) n (by omega) (by omega) (by omega)
      by_cases h339 : n < 494365
      ·
        exact odds 582 298 476059 339 0x2720c92d446f9ab2bd537d3b45e356208fbfc4fa2693a12d11deacee4005be8704736e7a8217e426dec8da6492b0e034d9872665a4ffbc977d545a442f06d7c5ffd95519971e3a329dc1bdfe920ecd518eb4abe6e138ef46f3c90d114e204ec52392926e6bf0eff77bb7b29e154c267360acb547df1df67a81f970bf60cc77c18ddad4cd7a9b463da2da9767d537576c7d7196b12747e0e09f68b8d4f1f9b04bda62e37b9d509ae63c4293508d699902f18f94dabaa0e69045d5cbfd11f8c5e80b51d2955c359c7276cc407ecef7961bba9c96fb6b6c26e6231230675117a84dab08f118d2218bfc539da5bf49e9b70aa9e36746450a8fde3f9efdbb70c02b6083c92752c0c5072dce3e1ee6e73ffaaf81137ab1877654e3302f47fb87c6235557eaf5f4f05a8098d176d25fc52eb1912f3b233171664c4165ae20f9eeee31117a4b5bc4edf94e3120f8bdfe2bacc45cedcbcc82ea992689a4db2a8511e41a0cbd0b6fa2700a7e35e7c43912814e04bb712f4224a06dd5a3f945c827b3748f01e8a98b084a5aa0b0ade2dbc4cde4411b2aafabdf45201a8b51835fc423b45673deba1846bdb9da3c3288a348403ef6c4bd9f9cb5c3567b70bb68eae5149a665dc0e461918539bafb78c3a3c31bad8e501c3458d11e0fd906378c903e9afe14f281fbd5db75ad6d341ac6979f1bbb5b62920e357233f038139c2bc0dc0d489992fc5467c07d1cf9a969be6043c1139324faa322ef9b5f09a0763a7c1a2c777f9e5bb6c7b48be88e64cf92a164f513a85a2a45980cd7aeb349385866a83809980e5de6d940923db788f505b000e858247a2eb091d3fa8c1a8a8f3efa49289958dffc595b9fe6a4054ea9c07165df9af4ed115f97a7a49831bd6d9bcfa767a12a515ad9e5c137f4a4c23ca6239feda3f89a3ceef3a3d58060e3ddf2c4a17a2c72b94198974a9e88089577e390e707e91d7eb59f1c875591fb27de952b278b01684bbf4ae36cab99dccfb10046492f6ff29c60e7b3e6e82f2a9c3c5084013eddba8d2ff2da93d299d4cd658aad9f2150103f1146c6a94132b92e3f1d55962516075c4c8d1a4951e1826b37071631148a68f32d38b207bb1ea986aee3a116601ca426564c8329b0f4be18ba4766a5cdc2f9b9d4052c9760bc1d03fce57d6a640f08a4b8e4dfbc7e7fadc1a60556ee4dace339d4f96bf0a24c21c09a5a314b0580b4e00450a6d95d195be40a9f67c47bfcdba1c2513b7439b92145d28d820d8c9eaf9c7fca4e579a8d6dec55f1e27f62e11dc4469aa534ebe6a4161a09a981bb640caa06f563e9284af53a2eb2008d8848995a6d5fa8d36c0485e3ad1c4a6efc02933d7dc551430055a3d2d5f899f (by decide +kernel) n (by omega) (by omega) (by omega)
      exact odds 593 303 494365 339 0x7acf1e4c9190a89269f665a1cd5f699be5c68f18d522c18df8d4e31c78a48abc0b5dd7cbb25b22bfa8d8369ddf2796567a7a1dedeadf1e407efc9b1aa5bc06081daef101195de7b426e3c5f19626667a6cc782f6105487b4852cf1a21fd251949abfb26e1d4ca68ea3f9571527e2038626a3ea80f5082c94ad5f547074e70d22cb302a3d3e007db040eef0f9fca75e360acd10eccfdf41e7bcb4664c2206e38a525da743073c250cf2db28a86d0cea0d7dd71df90f0ed58519c5f8e32f8f206a5d93b6f4931d7bb03cf235666ad61aca279fe0f34ee962b7f0302b321f842a38eb1a9fb8f322ccc5b2defeee15037b07f27e4e402aa588392a86195985c5f184f87c69e9446138259af2ce3713cb4e341fee14d7d7042564ce851bd3f6d9d107abd5554da2c595f9948e40616ce76853b4eb77e7a830b23a8b2bb79c0e038c65638784ba244369061dc277f814c3eec41fdc0e2d6122ca5e69984cc43b3d4d5a066c6ea3dd091216b719e2e9c3058f01ffaf7763be74163bee5252e22fba388aebe35a08ac6c7340619748c7fd8e7ca73fc53c507e176adbfed6235027c21c8407872ceac235d3459b3519ba853d1384700f49262517ce508a6cfae5ba5aac79d27cdfb0a267127701bc4f15dbef9d56c3f70c379aa2cbb671821391ab672ff4809dee5c2dd0d9d9a844f612bbafc186a46f3934e3219b2d70fa3a1ba60db3c3a19bcf85cf8e5f786f6052b6fba6b08666a97aa887bb168e05dbb2f1b3d0246485c833e719358807ef5e4613559fdc73725f9f30a6389429db7f6cd4cf110b5f20975d4b0aa62eeafa84da575533804a68b5a495c9d01ecfa85288d3117e084043358bf82adbbf627220eae53e4303ddbefe006558b0c898964defc82867474ead70f420088042db1d73c0ee87fe68dd823b7e04dc6497a0723b12f8ab2b86d41f06e5e2def18249507d75485d4b717b56e2da64de1badd036c3e10c92ea8e36a5b468e259099b3c9997ee87ea33173e7743fd037df1f9dd693ebd1ebedc1666e903157a12b065b1081dd1988ba80757cde602d7aa6e62756d9a43447b23ed3aa047b173094320ec40e91be7555bc9fa20a42899f7a74f41f20d18b53b395565d032890a4ca173a8474fe5b71f2616f4e01613c2a9e2b5e32198bf1f5ba315964af165cfda1e266a6c7008f81dc8546a812943ab8eca2ba8cbc344d388f0ad88fb055ca525fbce5b586e28a18e3d0ddce91e1b4439944c0b4e83e014fc38a9236bba5f31e657751aa69aa2d07c838d1f1bdb17fb7e6b097615f8bcbecd3f7222f5525683cff494ebcf594e1d481f64b8904ff07325b731aab7da35dce26b1458ad0e6b860abd50ce0c68b38a7a (by decide +kernel) n (by omega) (by omega) (by omega)
    by_cases h678 : n < 549283
    ·
      by_cases h339 : n < 530977
      ·
        exact odds 604 308 512671 339 0x1babab99ed42f8c35c9b8fec249e579b1ed46671e2c9883680aa3ceed30262b0f363455e91db9805b47d2813c08e1b1cc94a3433a5d8b3849f83b6a841f4790e98df65e10920693db688b5dcb97ba958cd986112a38477401b554daf64377c455c916c45bca396b23eee021b563206d388649587ce1a4b915fff017a6cccc51b7def1d8a1f431df672d4677b40b77dede7e001050372934cf9172130480ae47cb6d7e090c0120f18d63191d2dcbca2d9283377cfdc76070329baec7c258d0c606b03931790c63156c60fc2329628a61e964e93d7671f0d6e74704bfd1ae3891def13464fb2e0befac391979bcc08a5f5083c98ff549d7da0f29a5682f4b9dee02180dafae1100c0c9ab31076ef8f3b7f0eeeea5093999f00812d65322b5ddc13c03ffea603c08e1ca18fc9a3e41fc57f31448c43dc0b10300c4cb99636b266b8067f19c7976e0cd1ca5241628795620a9abe8d71c622b21e6ec5132f3516d4b231e70fe9b16bf0535e8420e5246ad6a7bf6c115f73b972ad8ab823952bccda425fbe9dbe3aa425dafd1751dc3b98669c293b9260eabe4eea794070af14f4e4bdac981f4019d89612e43fc97b68ab9bed5e6b2a02f9ea6400f7cd712951860a253e55958a8f8287a1f40ad3c6401a48ba81848459a43276bcdfcdd8c4dfa907a2473c4934df5168ec30c814e18defbe3d0d0b7afd553aba11ff5ec8184ab1d32883844bfe3213bffbb55cfc01fbf5ad5e7ab83a4fd66e8e0f13bba607628de03072957e8011e208275fefb9e31ddd77d345599969f922aaf6f44af13e4feae30069c0b507e496968857c3e913e7201e5362a4146b4cd5a91db602dcc7321ea52a1f3b95b3ecf473db311960c3bcfe730a2c918ddaed2100126e481928659d4388f745794e20be43610f20b270727355b3302bfff0cdfde82449d35834f4e50e4b39e2146ab34e8586ba3bf64aca02fe6ae7d70c50bdefc6b99f5bc7b28186a06d0921bc94e35f63d7969443da0e75b88a57dfc379b19c7fa84d2224900d887e127c477c27821e8c5171fe4d682dbcaad61439d05a576388fdce26083cec21540d1d3e3a9d4bd511f4750fc901c558331f68e8772a475532bb5cf3fdf71ca7e104698f2d85142fb87249871995db055777ac7930b896ec8c5b9553e4ea56f02b8a2f2cf21f4f7cfe78d17c548317a29d3fff0320131f42c91bf2bf08a96f658d49bd199b64a5d6cbb01721291f9833b35a6039c5b9d4c32bac8fd6f75b3d0ced9a804dda950910f5826bcb43dd35768211e893badbe5905389307c6329cc9433ea7f018c514d466307acad0233a34baeedc7286f69d423ae98fe8167570c4c6639e0044f3e6159aa805a7d327c6ab3d52d (by decide +kernel) n (by omega) (by omega) (by omega)
      exact odds 612 316 530977 339 0xfb4326f732bb2d0a5b78cc6a62ff2c5dc5dd0a88c9dff35b6cd746c4098e68956e78e84d445ffeb7d3cb2cb1acdeed959d3deaaea348e3f3527bcae4dc8624919cf5047ca817ac11d3400a837dc83c1251f4c3eeb2cd449d10f5229296aef694e1a63d80b6b315ab151fdfbfe284d8df6f3ccb908dda8bf9e6f14de437cb52458b68c6b313fcf3f306064749bf469741018508bb200c9df964254a12db2278326aa28846039018d8d7347c6d3e3bd536a82ebb81adb0da4022322b418c0f5f5f90c255dacb50172cf7b8d821a485b1e38cc042b7fb5fd90822202b5ab53e145ee62cce2258f9e98d7852ad487a2f9af5d8acf9a90bf91bce10fcee990af3f13d14c37e46501095bd91193e1891fef5ef9fd2f349192ce06655ef30e08a8d9544d03c51013f15d9ef16da2defe5dbe1081053ed200c33ebd49458b2698a0324ce006cb27029af8da298bb61b23267604d49cfdfb56adb018c8decf5415fdb2740583100c310a6960d4cf23503e4ec255126df17054f5c7c32db132f656a80477ef4fec27550b05aa78160f4c338151a880dead379c808b555f165fc01900fa0e5fbfa16efb3d57a94be13d1fbdbe8bc524a70840c33c27dde2934ff7e755194e42e4b074fe6f9b5530987a2137167edb14bd8833ddbfc662141f1138426ae0935b7981708a41a4382ceb625255eb7ca5ab00189b805be9700b024d5063a1f9f8a04de0f6f7b34838dbc4c0cb545786224e92ef4e62abd06531f318e67d4a4ffd0b110ed4c594b59f4405d1a2c864bc2d0a95b7f59c11177a8b69483d47bdaae461b0652abb16e3767fce8107f984fc3df04814886ecf1d65d81d11ef7491fdaf8209b1cef91485ca100bfdb71a4634d8afcf8132bd3cf3a4b0e9448b406ae51ba1bbf706d3c63969c9e8ab247a7853c777623aab718c455e58b4af2aea69fae526c1560d4557fde5f05ba362802aafbb5a7f5d90a6d2116be8e69ce7511613dd7b4ad553492713dc491efaf9d4249df006b223029bd27b87a5c1b0f6d0b7d92a58e0a3b7d45a2ab1308a6880a658264ee88c13c2174cee1320b4452237301f990e38964594fb213002e66c996216705d25e2429669acf51366c55ddf400041d5f3de448618ed75d031f3b33b0783266715c3b8937519b3c7360089642f628292024d48e104b73fd78de6b9d434152233f27f8d1a6bb5b628a3f5355bd3ea5935a95cc9fd563999c3ccb29da8b3228f3c938a92df9026bdeeea03b67b1f1aaab56b8b2a6710ce9ab0ae85a7a0f4f7676412b50f7288c8e5f3a3e3eefae83f9fc04508cc739ce94c8c24e2ea964bcc9cfd3a256ae9b3e0d70becb99ea4a5a5062eb440e1fd96c8065075d0294f90924be2aea0 (by decide +kernel) n (by omega) (by omega) (by omega)
    by_cases h339 : n < 567589
    ·
      exact odds 621 322 549283 339 0x7239b71f59677b1693db036653f6b7c784a35999d0a9450f6b113c9aacf4844974ecf96d073d22ac793006bb0b6551ca40f853c6d3a9eb5b38718b1329fc6b0f55ed40fa2d7298089be1562d81d3660c9db96295ad92fc9223da60a30c98d56d88515f79578158f7e0b3281df7fa342d4d4c5798b21cd807f8b9729a64e201673a94e3f5728c0e57c0748e6763954a9203881736fe7a27c87d698b1c6c1de503c8184ed5a768ccfd713421d0ca1cfcd27456e4b7cd3e4e8b38cd203f2d82f8acecf87c61c40b84530e65f52294fb5e5db6fe9d10c781426c02a8836c0f23e1e072caa1985fe77ff6d4ad5728bc1afe5bce1b949e7ebe5135fefc76b59343b48541e463c54700c2f1ea1f0d27868d3f66c1f0162d1695641935de8268e3e2a5a54ad6c5c4e3c0cee38c2c4e1612f8945d0e3ce5ce833b57acf2e524532cf230d318910e833b78ba4678fdba0d597dc7a874510a543aa4fefa63a1e1f97157dac317d2174028bef9411a2609013a445a6530f5437f0512b1baa79527c30a325276d45f08518bc5a49183dd401672975af3736c36bea4b89573456a9abfafc0b1ba529801794145cef2e8c7410f49a61756731916dad9d528e3834105badb84ee8f2fba1583c899c074375e7c4ba0a33eb3a9cd1668248357a6bfc8b39bf759ac114f517e24bb830c3d0757c465d3d5ce374b17b0cdd00969ebca5fb4bc722c1c055c7fb51cf0478f6f4a49c46d76d0680218d4d76ed15e2ace74723779afbfe594706a9567f93372fe1357249fae1f232a35751b10332bed0bed226fec15bfcd4f2c40dfb8c9c84da96f7d464220b48a5c0ea42c60c65d639426c9417e44b5b50148106b9d89c6d29f24b66c91ca27e3530b69f4d65e2dee2bc69218701a0855aa68788633ef229141b6d53120c0f6793155f71e869076192179a04bc5088828202579ffd6477061177a82d27fe950be9b95abfe57ea10fbaef55808630daf7623885e81c8b92570655726a4c891ff51c438a031ae55072cb2216a507be8d5947e02e84cb0c95d6d0dbbe4a403bdc72d150f1c13dea95424e61f9794a970f5862bbd3d0135da7db2729107d9c3b7a16255c2f36ba4d27f3515d450145f767ad6b90ee6a207346b8f9259a97bcbfadad183619681391919e5154ecf5be7d17a367a301ab3610c0fec5e631204ada1297ea235ba646a8ff6f447e1d26dc92231b85247a5b34c3103c24aeaac8baa3ee2c911d2465ad39392719af053b76331a06255f85579173e31a9265b583dab2315717afc49fe189cec22f2edd53e1e5cb340bc3c257b7ea1c6a04e5b1fc27218043d975ac462904d62a9c89e868a86c48c08ce61a0f4949123dc5828eb34addf347cb7a277b9bd (by decide +kernel) n (by omega) (by omega) (by omega)
    exact odds 633 326 567589 340 0x2efe294042f6467d57712976fc70ed84fa4f1298e4fbb41e1d22104ec6245151bf63a7cd6e346f42fd61122012f1f50d62165e4cd2bf6cbfa8c390e4192e56ec5c7cd87867afedc9ca568dcd4a42f2227b484071cacc15e75f0b52afe14493afda25323ec929324fba2032635ea90b74545cac2fbc22b5ad0dbcc832df8d256df9266aa55b0f54c3c01a956e665134638273f8d4b14ebcde03f77b8fe769afc193937d558cfee686dfcd134c94449aeb9c8643226e168e35dd80e36e3028ec6d1ef939746e07467f675e3090134adf534de6d45734a47749b5400d364fd809bd87a5f23ee9b5b6981963da5dcf6239db7fd25ec9633a7bdb0fb41ae53ef2b7b3b87772f6cbc874bf6b31e78c4a6470259ca14d9e761e46388d8bdff8c94ac5fb045b253c2ef1cc0f8dd11e23857c537db46d93d1e62796033ebd2cb2f8d135df9da4e27ed00ce56dd8dd56dbd93f10a53dbc468c208ae2a2616610c1d877e8df5672766b20098c3822e0998e8d415f7789abbaceb515049de3d90832afaa46ad53f58565257fb5c34e6854bc05043646798491a2398ade736dbeadf7146062fbed8357056707b06b93836e0ccc4fee8f3554c67114b99efdfa1496af464891be2586cff38b28eb0870926426d5ce2d9c51e07f7ebd30aded48e1103fe1267c6f6ac32f9e4465b5ea8e25972bfabd5c1b800844caae2ddc8abdb723e1fb74eb97b0b74a3ea8d7396790f3c81dd5fbe77e82e02455424bbc96714992e6beacfc39ba11667b8b3f636d44c054f4e2022c7e7f390b73e98e4d253adc2b6a9b1fc4bc09e8b6cfa4f8ab98debe5b07d81f8032232f36c36df5da57e575b3f406dfcd18f8d7323cb4590570a2e824a75909d50cda6b201aaf6dd37617e683ce6444ad729ca60d1c2675dbe25f18956cfe311871c8365daa4eaa5a0f8c0d782febae19450b43121056dc1753c1abe749934255e75b283d4f3d0dbceb4b977a01f834f8be07f198d2ca00134354c377c88c2096762c30872f67498cb08104a0bb98e0c64b00d01907f9eb551d6908fe4e1abaf424605b3dc80946aa2e0bf90835faca417485596ac02a9cf1cfa72706c736ec569b561db29278d5436291d4ad4c4ae168c2a4976c151a433882644d3fdcbfa2ea1ef5afdc660f654f0699b735d397f6c008249dd22575141e22c91fd2531f8ffd63c80601aa665a0ffdd3cd4c1d80e03ad3b19738dd863aa3345fc796ce341949d4a71f84319227c8836eaa53d962816008165059332101c05a5d50cf1b0111a9250436da687888477b1365730f2f88a4357f1bdcb4167bbab2351181accd02272f6dcf0fae91cc292bcb3ce79d8bcf9af3029b449842d2c7c9d567560cd8265abfa716099432871f6b88 (by decide +kernel) n (by omega) (by omega) (by omega)
  by_cases h5425 : n < 878899
  ·
    by_cases h2712 : n < 732397
    ·
      by_cases h1356 : n < 659173
      ·
        by_cases h678 : n < 622561
        ·
          by_cases h339 : n < 604255
          ·
            exact odds 643 329 585949 339 0x58e569327190c99e2fe52e04370a1bf89e0416eef31c34e15002700fa0648ee720f129f111b27796114aa011b765bf1f2ef23d8a8ed3e0ad0b4f11adedf84490025bd49f4d3bca2dbc8b875b1579ce570e140f01569729499de1ad1fce5b471c9d545ebbe263fd68ba2511ecf26bce0a013337e23f36145d23bde79efca0fbc416cacf4d0d545a16aa551a34926ac4e79f47b6e4e2a7448c2aa713fd6986b329f57802075f668f954c50608979bde1a8a1dc60e19a1997a79dd6ef8600895e0c75c4afd38603abe37c4bf5b09c1f7c9bc2b6a5e84b433fb50bd6bc811da0489f104733c1990a3222e4d9168a336b194db8cbccd13bea1463d60107a4ecf3214d3419f3fd5b1246f8b3abe081ac56e621f13669e632a38e2a8359ebd02cc2e0c50a1420426b6895eae2851f67c9cc6bb0d08aea7c91a2b933044a237c7d4f2e59b21c748fbebbbdcbc0bd6c8991e792dc83f3deb43b01e5ca2ef058fe732dfd25dbb05655a97081b88e94f473466060d6da43011f18decbdf20aed5dff29f92f7c9b9677c299f0eeb2395a4799b512089000404701894f3088ac596e73d672dd26b3182c73f8343b83a0a446b10344f9d92148665b078d5f9b2dacf515a03f150d11a2cf3d91298d67635238b7634816b357c2f02c52f1878951758814dc8bcbfb5e210c326b112510c05f3abf75469384d24d7ca669802912dcb04e822c223e23822a93f64108adfcbbc10ca13a7062b96975d77b62abf88c132848de3c4e5188ba324c4ce69ffa221f3569e3968449790471be6f75d358341dc8fa4d596ee501cf3bb3918dbec48bbc7a582bc7176daaf2b3cdc0c81fb22fa0106d35a747e81af7c4d3dc394d58fbbca51235136bf9d45cb7997f5d8569c6a1d6b1d594857486561b6ecb1ebba7c5f576edbfc4e4229cdd71b23a14fbd74eed07a9a57ad335e6905dbcaa68f9e07389ed83431bf25229aa4072b0088a4bb127e62dc41a9fc535f8cfed7a68693f6597022d26c9f0c7e4d025bd13656ea347ea830e36459f56a51447fffef89acd602813868bde2ba182b009b1e838e928a141ed9de2a4abfa146dd440c2c3aa61e8218db1f3154c215ad53a319dd6ee3aae5fade952061cdcaafd12ca6a21c118cf60e802fca98b233392bb2eac46bb3de5f0935887636d9491eda6ad01f44a73e6825beae3a651b7de1e261ab8a314528f36691c33248f5753e93012a2896f01ad7251bddc1d386c34505ec2d4abb305839ed9523892d0abdd63690961e77e8800fc8dbb763ef681d5508e5d9d576e4f3c8bee702b6cb89453c58b5e2c5002222086a1642bcba044af9d905a2bb412744c8106deda80622e7c1e29c7987af13160e2bf9ee014ff45ea5c27567ea11442 (by decide +kernel) n (by omega) (by omega) (by omega)
          exact odds 651 331 604255 339 0x972cfb1f6acf187e64f0d4a3f697ecf48fc280a302663c0d6ed529e667bca1971563135234d8309519963a5cca871231a2a063186c6823067650ed5cdcfd50b7061820fd7406589dcb0764d9a812461ef2a1d3cdc9e4b88b4600d4d3876444d4f617b3e3e1917f1cc9fd67d1e289f3cb6cfb2257f577243c3293c5fe6b6b925c7a86706859402cab82c1052d7d691eb72c1a7e0c27fc4004b06fbe4649e62bd38c7117243d2971b06faba2a3a82bc2740a7db235a5d26020ed0cccad1abcadf8b1e6e0d1f03528e42f7954c6292506d1b8b3d3239587d145c915e1c5ccaa6ce89a484cf4188e784268ec533595058e9228be614a854546307979165f7397cc78e920493615405c80987459fe5d3e7cae2b5ccc615f9a7eef60e7cbb7ffab9ec565cf86c4fc71739e7404fc00a034496a4550d18310325f298b0c8e1da1abb3000eb67cc08ad2492204764913a3df74498d7e24153f51f4722e61d725cd7b6ab87393d94ac42f651230325cd3acd612b27132cf01bbd4d077564c9b6044850fc6a469a073c0ca0d4be369e20d1456f0583a3c952a63f0202f17d854fc957774ce7ce560b3ba0de9bbfc4a88b461bc26ff3ba7b1a2876e77935cb698f2c0870af2a0e46153e4a0ae942d8dbbb96b774af7562b3483f654879bc791b7cb0ad6c69ec7fe4c8ce933b361acf86668e4fadb998e8d01efacd051f7e9bf61edb3b8f4b9f3224ea119db6444d9626e62f5206f9f8c631529989d89c2d5e1d96187e22da206b1a54558d1d23e6ac9011626ec465cf588b4166e83127e505d11e7fa69ecf3559611be05915d4f6166e7eb4a3b25b5408c9fec242479c0426b0df58d86194e8048d327067961aaef46a8141d2d17b855b7f7800ee289c0ea8b3ed8e1192a666bade4535603a1f132277b85e244c19d23ae6446236b98b873e71bc0a09d8ae419c16ea00a0d1faabee5aadb929fcb4e787c07d96b8da732511eb794bd70276141e3bad01cc6acfbbbff7d371ca6719053a950849739df539f65cd80852c4639df660843febb78a00c01259dcdbbc64601da2de71d9635ed68a116944b29eca3a56ffe07fccc00e7619a3a23eeca9de6fb3b4f9fa32c5114b4dee88f3abbc965b54e5adb88096c91ed06e5ca26a641a098449d970bc2312c361b380df69ba58ba320f038d12f9b9d80fd3efd15d1820cd206826d1facfb7f29dbc4b424d948ca180c03bde492738c37ae0e08e10ceb2f2f57648ea728627b5da63bda2dfd959b0a56a390883c0ef545281b03914d77937d371d16df7ab08e3b93854939846c4765f3a7f29c0165d2e61de230ec70ff070dd79ef542874c61fcb5a38621dc652ef621434a0f8700f79d4873c64ab12c426e8162b2d935e0481 (by decide +kernel) n (by omega) (by omega) (by omega)
        by_cases h339 : n < 640867
        ·
          exact odds 661 342 622561 339 0x384e0a52ec6d2d7356016172272c43d149744a2087d20006f20227c3280c83305331e2258a8a68e198aa9c4711f54be2afa9c6e59269c465e24a11c17a03392df18c2869f10eac5eb16240fc0348aaeaad23909a31be3e11c172b16a1d6ae4a2f17d1c039a68d5be38ddb1e1598ebadfca3b1a6159b7f77ff072a2be7bfbaf83864cbe56e355ecfe998e7c8d222ec97a740840a6a040b4a162a284a20b10b5c410c316101db4418829a8cf99ee79cc0f09330f5ad51b287b3865549d98bb664e09285d426eacfc4ead1a76bba98210f4d6d20e9e4bbc9b7e02d6aebb0b472cb4e1d67e507e16a2e50ea8044b8b524e0f8615fca1f68a0b79a4f222b351f44160436c5dbba734ce17bb51fe8bafaec1c9ab8c513b770e56a73a0dc0ebfeab57ef98940b5ba8d66dbf1fa5ac0939b7ebbde4cf1d17d47d83e5a09984700a06f4c35725b35294908963033bd69e9af329ee32f086be0e617ac1facff9415edb70c6e9703f9ac05bc17ef67bd0a6fa0e1fa248540e6ea31f0732ec2775a51e73f6ec5589534d50c7e89491392d3ac9a8628524759a95fc88f919bf948fbf15aefd46166171cb6ef1ddc2c19cee507aa8befb83ca9d786bae4ab75618c4748c707439b0136047f40243c576c8673e520bc89705cec0fc3c0fb2e318dcd4ae42cf52a012ee0571d1595ade1e0800391c00a138c3869fa32e42cc59343806b6b4971b33273167be98b7d1aa268980a011c68f4c12774078a6be6a5bcf6462c28f1f60da2d189c87aed91899f4989c89371f6f427ef71ace8bc8eb44a2900dad2e6e7ef8a5ffefba317a20258272201a1993f07b8b928b1d48ec7a04d0d0722c0de3bd034737de4b5fe49c1cbf44c3f58a9d69b897275726143f8cf77dbeaa731e78f12f9b58f556df25510f1e8ba81874ed90e0cd593fee6c1dee753e964eff0c86042fb9147ae3dcaf3fa2c7939accd51bb8efcbffc7e1e103f3b1a8bf4422d11b69e7b38f456896f69de2b0c1f1a692c34682215d68be0ab441d84db080a9d91feb72f4e8b44e176d2434a861daef02eccf067df33e66f9bd0eeb2c38fa61b92d5da74c7708813222813099d5107726745f748aa96a0e7edf5f3ab2dd348503d68b3a12fc40ed0c48f7ea2abf607b35c2599caa49bfb21b42cdf1e7ce057dd6c1805757f5c76933aab0151c6a9dec6909d9f7f10a490f820398b16706a80b680af702a14e1f2146c9d878f1975b4c4933d6c9b933f931c3830b2875ce738672a126ba49aa9000eb6e25d2c83719e9d75dd1ec31bd87d4c0872e41b8816f2077f2a9eb7d39003fa3833db633636f697d7a78b7fdd1c2d7fbb9d8f89abf354981596f423fe6b091ce18e21209b2f8260faa1b3d00137170b294f858a08da8d (by decide +kernel) n (by omega) (by omega) (by omega)
        exact odds 670 342 640867 339 0x2ebc63a2b2a0a58b13f7eccbfb2a6df573f8b10c6f0a02efebbe7b3e323e3b9a56856e3f1e2742e373ee8b9278c22df62cdde6be093104452bcb5c25d19eef4fc42642e6101d65d3effc9a11a4c5f0cb7bb7c7252bb9c29f07ba1fe3079dd31652d87565c6b6cb6203bc904787812445d7e22263b90ae00bb1bade551a41e6d0efa35ae0d49a83f4aa8cccbb94e3315916edcc1e2ece502ac8b77e64add9e3b54aaacce73ba5ec258cde1d206e851cd5f330dc5a8f64ac3ebcf572784cdb52abf95716b1c25a7140d534975f28108a3b4c39981814e8ca15a59e6aae3f1fbd6c96f04ea4d192e46ce39243ca8343a645f849f14c2d2b983c5183463455972d2fe83c8a200ad9bffa449fadb8544450840db80926342d459b49eea89fe5a3c18562d066ab9210b0a5cdbfcca916e2f98c400a13dc41329b3813a571ab9c3b919c43cd47e33cea6da36d815ae0bb5e037b1612456f7ae7227dba2c93a5d87184c587c65b5a086d4369c39223b46c2356425e2ba146734a76168d04354e5e9fab29a0cbb8f8bdbd5238d8b5d2a42527deb06f1f832d9fd8783907d1cc56fd1956a24cd9489758092152fba32da5c769f379d9494cbbe92c234d52c79245b977a4bdaa5d9947d35ab533b274898af15b7d509e66b3257abfed9126942ea0b81ded9cc66d83e2722e3e03f801b6ded5b0575b3d376b452eeda66d66e5b2b0ea554aa86e765e096c7e47a0df4f9d3c7415245c794bd08387e749fb96e388daa6bc2fb83c5050da13abe61f64045c5639337eb8c81ff19725d5ea163743b59ed35999fd82ddd027cd2e143ea1b27a7eeb57c9e96eaf47b22c114545fbeb2155e85580915c29c8716fcd532553a1ccd7ddf1c09b3708fd68d79f85550f096d1c5a9aea2d90eb0177a1c46c79235faa5e42fe0b71b0b36281a8d2d2b0081040be6773eadfbf47b8d463114a8bf5b47173fa38fdd2c48b7ebc4688875ea107edd1e11b3d320f17caef40a0de34a032ddc97524be7d1f45556cfd0900cdee72ace1dbf4203c25525d7bfa700f459a0e511d3f854d7b49b2d87fd97e45c254de483e28aa9dfc2b7d42cefd7d900c0e79962f56a743bbe925c224e166ebb8ffa7e9d41ac83fbdcc2fa6bebc7f94f8b3d3c2c47f7ba749b4a8e1af5d37178496fceb3819717688de6328c3f5f848aa0ae0df0bfdae13ba9981df3cb303832a8bb9b481196db0726f071a2802ed74da67e4e2294cbe0a3b6710d44b30ed0a23657432b3168c37474b40fe0ddd87195ead9941ae040c9e070770585a66642771b11b0f7cf7a9dbdf5ae787e3583db8ced2e887ca30cca4d681a77d380e480d63cfedadf62706f787c1d180b5c56dbf34a8c9107cbfe4725327f6e1353d7ac73e400d19a01 (by decide +kernel) n (by omega) (by omega) (by omega)
      by_cases h678 : n < 695785
      ·
        by_cases h339 : n < 677479
        ·
          exact odds 679 347 659173 339 0x143dcbe17af6f530f41224a50b52439fe4936d8ecc24d6cb32628ad8fe295ffb0f6fece97b9fdef77ee3507cfe1fec9627a23b26636bfe7f3381446a53f6fd308324ea986b9829b835a526d94dd66cba1e87d130fd332247274baf107734d1e26f7b8b3ea49dbb1a11be366fbc63e044899be3da371ea5dea71c423c101f2fedbf6b86b6dd29cc550c3400e63de1ba1d3a5de43f635218bb1e1ec97f7ed71a356d91789ddf495f8bd7b19525ff3de2917db3eccc876cc22fa85c4e3730e3a3be5e1252fb0dcd7dda9fdbdada230863b4760821d84dc7d6e86e33b6fefd9ddc6ccd5de77bc2d9b4c49215035d7f82839f4b78524f33a644ac633221e15588854d7f49cc60c1a7f09814325350e11832bd847435df6d788a2e329372bfe555f45c7a430a740b2e83ac66a88bb0ef1d118793874fe393d0ac255e7e3e7ec33e44d37a867144c53911af943b732e36494fa11abe40440062d44404273fc0f5b725515d0783d840193a7557af7b7f29f98f191ce88b4e7254c4af7afde5d75523a57e778b8a5df94223a7136f57f15684d63b1ad9e30311ed46f1fe01949cfcd0fdb3bbae5ce019d2c9d380345751c2eb7def7c44228d1dccacb8372c00e8d3815127f5163addd6292b7bf3139f72d3fc0e8da2e5106e8baa74c4b637bba1524da227b050f8ca4ac5caa73785d91ff6368b66d329edb78fee11e4fb6d3f2d412562b40d9be3bf75c612f1f49d6503fecfbf584ab6fe2313d62cf552d6a387060f9bc7a426aed8891f2e39cbefa7450537db28dd7ad86eb9bb89b2f38e76c6be4a95113a38f614ebddc9009ee5c4f57db43f489598c9a58829ba7c5dfa771c1e2e4e0280e0f1be7e10949ef92344c7e010a8ff346d21fb3db4ec0a90b512628684c0a6ae018394ced82b106c5555197bb3f25dcca65c9213743a56dc5e23f1703e4b3f61698a821b91697b56dc1c47a93e26f8e01552d049239aa5c9af83a77d6d7b96f1b9ebf04f4b4847d919c84337ae7e445709ba182c2685f1bbd25300b665e47ae3768e2ba432b9007aed1e57b76b4550d4a17b7ed95f19432d5ffb53fe22ef9ecb8db471b4acc8b370d22eb1df37b284e3392c158e1d699b8cbe2cbaa127542b1d9764322aecc2e0db1e8a284c3da1f348d19791c7a5c8ffc612acdc8060a205dc5d88ca8d377538c4ded418f00267fd0e6d0c12093c60a5ecd716c5400ba8fd07191830d3466bb98c8a453e24b2cf6407f6081bca0ff6fa741f2d0eed75edf9e5776e635b211ce42049f3789f260e590a63d622dd4f671c6b1f8de01e1d1513c8a41efa181479cdb35c7d22ee539c4da9d57ed34de2fb2589b4f310416ce0ea42c90321725c9e861c027e22720a4e0f8f479e7e0099e909bf7f991f7f1a (by decide +kernel) n (by omega) (by omega) (by omega)
        exact odds 688 353 677479 339 0xbf8de9ec7dcebe8ebaa13a1bbc10b6dc832d5d67085da543f6197e037953ead8a363716dff582b52fefe2092905f6e808a7bc558b41becc4b53a8ad701251f17a0c442a6229ff6019aeee17d9665ef66c2ce5db0771537102a91c1cba0d77617d40fb9a3a8f5e013c17f74cb5fda226a40c3d7fe86f7ef18cc71aab848f049c420341a15a4af2b3a1201312ee259786d8d052d81e7fb48f719bf6644c3afc2da907d721b9daa0467a766a3e786f13bda3f73b762de674a84d898d373deda9c07fe356d93a1d9d5ae8513732ab88e4be09962518a96d8baa7148658af14f43a8832f8b2e6d34821dd7d5244d478b807f3a3842e61f41c888f75110e983a3e72f5ce21354b5ed19a3d15245997db51e087ba1f810090b8083eb87be804c2407e417b2a49fc2e56caaa2e6031741f06c2175aec4d31746e6413324c3f82663d26547542bb158d86704c1a54b94964af27dd73a8f12767e6248d63db2b2b2b3663cbed9ddbf8b018b0fea5df7cc0190f69ba561473a5a20153d476952612569bae43d9f0193ae32cc9e71bf395ed7a873d47eab286e3472507e2b7f1133a0a30e576f8fada983de2fc939f731cba1ff10623199ba8518abd39ce9e2458c50be37499e295b8d06dfe9fbaef24d8d3f979849bf916c145d0266fa669002f54c83cb07a52ae8f1e17508010393ac9b5d1d6bbf0f083195217dbe60c60246e6db487ec9c01f70079473e835d0c901bb2e90ea446c1bdfbcac31b46656b36b91878af41f0707ae3a4f799720ce067f48a4f3f22ea91072d2b437614b67450fe1b914b4960c3ab930c8279832fbf8b3df62a9278aba9727d0e08c84ae52dda4930a9eaf644f347bfee06e6fa6b5701f7390b25f0baeaa41f62f34849604760a34edbed0295193ca290c12009a0be9bd3b032ad8b3e27d97cec59802170b1c0b289728a8256f0703252af4d69c3ca42ee7831d600a0872d043ad5d344b905a447f84c9bdb48fb6ec91e96491be4285b7be65a9e31057d27a9f4df8deccbff36e052f89a196cb4c507381b50bcb3e9a3792b4020934fb59c3047139bba0eabd5c705947b8e000dc984633cb0ffde957ea2794d250cf9fb19e7b0e97c4cdf8963b6d58d6f06c447057877765ff2afa7427de699314323884c55a4a94af8cc1305afd02ba04e5e1aec5955f67a66e0385a967528cefde33ebc6e52a02efc72daaacf9d65cbf0edb47135a68ee023d395aef64ae868955811209a0410a4198ff80b8350537e67253a1a39f7241a3a62d1c117a66fe1e8334d3decaa158b149c4fa0d0c4e37c4fcd3c16a822fead19f231423a76ea1e533b4cd6b3629fa001a5c2a99a0dccbbf8f4f950373f4bb9e1b46f0dd7ed6f423662f4bd2a1009ce62e4585f4c3987575daf (by decide +kernel) n (by omega) (by omega) (by omega)
      by_cases h339 : n < 714091
      ·
        exact odds 697 353 695785 339 0x847a2e608400c7c764a53bdc87e95f21b6c04b522c7a51f5f3155da049ce3468a65af7015fa01d6444292e8de3579f377fe2d6e091df57654bd4e63b736b6c47dfcae8069c0d93910d4a880546f14d5a645181ffda36ea38fd23edbf28feae2ffe824630ed40a362cb77950dc80201cb5e632bad79485a9ebac7def3ecd443c2b7ef5d5e3bca7d714281aa78bab01151c6597a626d7751a9412846b6c254b18ab17ff98c021e6d42f20c8ee1620386c8d8e0aed26f997bb700d16f1178b77e7927d5ae673b0d05300e416599e723cf0374b2e85dadc8a3491a93ce4676e4a39a68137dd5510eeb79c5239e4a260e40129a5779bd38ece4101c39f6b069878c7f62ba69ae97c827581eecf3167267fcb24e5a840202bbf9e1fe09914034c14837a74c7480a5f652a68f9d2243fd2f81b72e3b3ebec029afa692b188c60cb283d20fe6731d949ee09fe8f8023b0a678fcc39c7c52f0d61e80257df9758242cf9e10eb60fc26a78293430cd6927b4dd6575953c4f2252f26355139a9a020929f5e474370b236c056660d33999f593e6065bd8d49c022eaa057d6a599293ce0eadc7f99612ec292f0edf6a9040a10d04c9a4000edcea8ae158351e6515171526bafcc7eca4ea6b3112d31293c7adea20b7ef5a282723bae67622946dcd337dcc9a7dd787ea15d90df124a3efde3cdd3970b3c3b9604cb9aede7301eb87a55710d166055cb54f3ffd771bcbef2130ac71b7c34e03b457f9783dabdb20f09ad057b0f3531c7316f02511f8fdd51c6154ea044204b2124aaa64d8190757778bd445ae86d75fb0cc361371b15b4adee3b867e9276af59e374b055eb87d58595a35fd7709d0372162e5ce3a46c81b7ebe245db36859433ed6b4345a55c0e57a03502e031d37ed1be3008efc8eec78013bfca22881457ccff2bd285514e5422faa49e4ce05f70a550ae1c1ab7236b9da3889f0fb1d64832b8728be17c987f46bd2e4afad71efc8d0c7ce55370f636e236d937178b37eb196f2e5d0fc3116a4ef6872c4557d6e64788f633534796c885ea05a572934b44dbed2653f5cbccda6e9463009211b73ee3337c7639301d1c8a33e1f4d3404a22fa566916339ab1c7dd8b527e768b7e8b9ada26cacd329a591a69a96c8c07deebdf55c9d9b4a8270f027c7036b2a4473b22e0615e4f95ecd2423e88894c966b0c9ac102e641ddea521468175c923b892b0506ac519e3f30e2cf5d733e0b8860b1345b22863f13d38d6f7acd3a7a015adaebb4e934980affffd190bff6731bdeee578d561c45d9505df4f4c97dcaefd91fd2144e6c98f485fd0ead2c44f3415845021b246c20932c6cca1cc252864b28f9618062e0798e700539671e15d356574e5af2202e8cf47bf4e54d3a7bcf8050 (by decide +kernel) n (by omega) (by omega) (by omega)
      exact odds 706 362 714091 339 0x67aae4121c9d047cff867f4335db674b88b7715a6c4ce079f10a6f9e3324c29a592686dab2b3191246890bcb2376a00d536287e9b3b728190871beeffbd795cae55d18a258ff1d3fc4a3e1f0272ab7dd07ebf6202aa605fd3b7c806b8a4be10454992f6f5dabe558b2321f447f1c58b443a0f715c6c9455b81f503e5b48dbb4303fbcbc2f30733ddb9d7f804c2c77b17134953a708fc3f1715f21463ae5874af44155505af8ebdc17faabe4d9d501d7e5890af363fa169fd99a53333e9330eaa045bdefcb12f7e7a7b7a093bbcac8d3a653109776bb86d6b4f1fc210031b7996f4eb2f0b3ea21735b3b81f715cf9bcefc77bfdc3f9cd36ebd52a28c8bbf802304316da6ee242ae32f62e57d3643c410de8a53ad79eb89a96caf257c88c68dcf8aee23400ea6972985ac6eb1f8d5da64b7ad2a690250f020aff88357f5878690dd98243937b5705d5bafc0c75c416a34c7d18bb91e94558f30045be5febdb43a209d8846ae075907511e55c0f582f66640ceb906ba3f585d5116132da9bd3a4c42a0414696c2a163de0adc3e75548708052da41099657445e6c83bf7d40b70e69f9d0abbc10a24dff1b0cdb8555706e76b851c68c8b19e73330badb7c936c5b17b3ebc0cd0b9c60faf72ff63433270c8ff5b2ee81f3cede1930e3b3c40b23f4dbefd63b0ebc449282744b306a6f01d602592a01866f94d7fcfcb15c92a73a006e0f5571be865e2d2ba7d376990509b55c9ca65910322ff7259078b37461331cd1c578552f3698c21798d2f404f2658a3450930d8cd642bab459a0307e8b9abd0c258e7785b5d1853d36bbf26fd257c89108860d40b18020bcfbf9c9663b85bb12d1d98a6131b5cea75ec7c278814e475b02314de3ee408bca7ce28bc025cbf05e2de1c1ac29ac4cdfec8198fff1c6c957589fe4460ed649dba704dce58a5407c358e9b19f84736131a4e985d47f7b511f53eb0d96d5281095a9972c43f70d6a6c67e138a8991163fe09608834d36c92d3ce0cd27e646837bab325a4e098d78f24203cb3f180707e1a942a4badd4a4cf856d467ba76e86144657899eea1dd53239b454b63cb6ce9f593b18d25fded0eb0f8c4ca3816c3f89ca26a56f614469cee564c3e443a66a083bd49ebf6c4157a83379b5117e5487a76ecb96e1fe5d8d3ddd81802ed2767f801b32c94ffcbd27c80f55b1571023526d2a7c0fabd0b9006713338d406713e225738ef56700a07e817e50417c026143b08013dba4c146d590837243826ca93747c0a416185e95c1f4b483d443b18e5c5d8996ed407464bb69790421b7958f79364b909a12dd5dd329b9819ef12a5b408c1e4c10814a6a6bf785abeaa084c1322a3396b6ae3de9c4dc320c9db399532ad9409770af082d729e5bdc15ff (by decide +kernel) n (by omega) (by omega) (by omega)
    by_cases h1356 : n < 805621
    ·
      by_cases h678 : n < 769009
      ·
        by_cases h339 : n < 750703
        ·
          exact odds 715 361 732397 339 0xe800407e30a7b5a687bdb3d7360e46c973e12a13db2550b2370c242bb66c733f3d4550e6039d3892e0a09aa6d5daa0d02eccaaf061367ffaa90a0339379f82dc61983c9e4888e182a8c6c8459aa42228f74ead13a38cb9ff242ca59155ed7f2fd28a58f043cd150f36a9031c8a083f963e107bf3dcc392cf845e1dfda11d8cff96c1f1595c4305c7b3ee68ce167b6fa5c54cfa227e2e30cefb40e8c605d354d070b408f91be830b196914a7c59e9f1bc1bd5af6f7a98f0c0289d7e26b62f91415fa157d7b6b51f22146c9e94ada5dc5f2b34992e69c6026a4dde2f893b4385f935570d23adef233ed98a1c366d52d1c699d63c9fce82d08c635b8275900be56c4c53f6cc99251fc15236a174b0a720cc311bdc68d50516722053ae594035af15eca43b2efe538c34d3300b66adbb0d90f1e07716d57782c85313541141165a5b8dbcee76e05c1f408216226c3aabcb440123c123b8510600cef3f5d216df44e3eb8a9555300b3dde6313a7fca1ed403d7bbcd058b6fe4053d6d926c393877a7d1156137f79452f1503d6d017f3bb2cf2c7dc0f4f43bfb283c7997d89313a39157c56b4efb28f68922c6067897c8d52e7b13cb3ad7c1e03ef831c522b3536a56852a6c412b8424043b91f888754a0e67cf9cc2b87df7a94cd9a63e254a43f015ecae9cadbc5bfdc70417b6883292d1dd7efdc41bd96c82f05069f7869d0ceedb9649dc571231c2b442f5df960466a27cd63a230006d8ccad94a702522f32972b831fe78ed3fcd67e6b09569cfd97a31d332a082c8278ae8be253682d151ac9dfca3cadffeb2431a18fdb06e3e87d5df41b5418137abfb07f81e4e8b9fe1058750a285bc89f3a2653e9884e016f29b3bbc8982fbbf5497e2d698c5a38cce028e819bcf652d60e13f0bfb90864288dad451b2584f41ce3cfb8f42dd160fca29b26922addcfe0438fdda9145f0d684996f6a3094e042fa8dfeb9f63b602e0a1af2b31a39724f3e1f8999f2c04c58e00f6fb8acdbfc99b0d02189ab46d1644dbc99f49d9f0556a2f2275bb02bad4aeafa0a9393cf49ae0a19a1352959594b6fb0b9755d0f0463a2272b770afb799e1b16dc11034ac40ba93560275113dff72f660f80b68e80e14ceef914e77679de0dec9f2a4b6ed427392b75514dfc670c7aff8fd1f51c64251385382bf53af6e6acdf38740ec491c29c993c05833d893f521a898e57f1e6bf7cdcf9679212279f380d81e4054f631b76cbd672226bd6d82e2c97c5a70946f180d40172617742513807b42a5b354edce5d8bb75a31b1119bb7cec377c7512580f406d2192fa246225b81223f7d777e4f8ad2acf5d4bec378e759196250190a2c0d1a91abafecdf27a5f61b942144454ad1848c5b958755cf098aa3f096f75c (by decide +kernel) n (by omega) (by omega) (by omega)
        exact odds 724 369 750703 339 0x1983feb6aba4b441c58feb45ec080516d108b43802cb688f67ea3750fada90c399ddc265d02b2d27e2a366b170c23acd8fc7209eaf2eea0e157b38951575dff43ca2b344587bceedb8da0cb8a77686af2513ad840e0e1dee89a40d4430c7ba8bfc60bc792bac5941834a23526a3d4011ae04a18a7508b27281ca9d1dfcd5c9cc839fed7102afca48eb5c147b7c1feee4bf61b3ce821b3b644eeb4d8c1dce9fccae2e8528ebadacee867bd37fd9225dbcd0f51121f8545c153e3110e481662726365f3247b6aeca1bc0429090690f6ae2e047e017efd328c26196e40e5e73d252e6819d48cd12e014a7b5d7299206c02361a3f4fa083f5f8537eafbd174adfc8498a07acc3be51cecb20ddd0bc32a18c644ed51ce89eff2ad6bf28da8271c8197cd77ca3031aaea762ecafaa0edba32a85643c4c10d53d81a2a1c67b435239db1e1e89be72b1c5fe907a3b5ce580d26df8299cdaefd5f542e872101122d5a10602ef9931cf44fa3496b7f25aeb3458601fffad4152231a7b01ef44d0f6aca7a813b905038f48be11bf2fb6e26fd72fd24e03d2821a50c7d9eb1c0e954ff46a3dd6b684f76574da2ef01712811cd30980a4eb1ea27fb079b117976a9a5d336745ed9f8dd86fdf0917f42d3ff42ab71be89aa24d210c0bf7c1bd0d3d9a4d5e2345e8089441f5e7bb5b463af6349e2b082242a7f6d2669606c5df1a12d38409a2f454dc02ede94a0f964b9f9b293449fbacd4dcde91d1adca4a20ece9a4cc41891971dcc98039b39c98e246d2de81ea363eb9fe2e46796fe2cddd693844ebd315ddaa02e3af41862059f82b06f60dc829c419311d03f2e30837929451c3e3a95646dfbb48401d8e24db222864361fd15bf559e8eb2aa240689cf9e778eb0dd9541637ed60659451d305f125d621586be353e1c56740e95320932ebc0af779d6120a3003e7bac96537dec64543b6e81c4fa67f32457432230b326862c27f773506670c0db20bd06b78ef986fc7f81034a55ae969c6b2acbe249f8546e53b5fa726619338a2475b2b8371f76e1af56a3762c49ca61fd5a0ab5bfe7e5658f65215db5a8d3758f02a4ef50bd05532da200e7b0094ad2843c839247232a0db47029deabd8c8a3b15886986838ab0b3c9bae0a36719855c39c31cbf20247517567eec9a531260862c0631e1200d3755ca1939a8379de3f26e660528120e66307a343654c06a8520ca31cd13851181b7475298d7158096a60e78a33c21b0760f3cef75d673b8c6d91c31ddac1a942355ced3734c41eb4afd3a1c7ba769ed5195e39d537e304796efe82ac705384988dc35d7b3ac721981cb8e36c31604580ede19d115efb0341f063f2b7ac2f16877b2c6dd5700f5a115551920b2d4d6623ebd7b6833c74411576b1e7a5d7 (by decide +kernel) n (by omega) (by omega) (by omega)
      by_cases h339 : n < 787315
      ·
        exact odds 733 374 769009 339 0x16311cb546c13b25f52a6bce81145a167ff05bc3b95d7b0dca6d5ef818ee399c9114d9e76f2aa82c8cc2f1609ac2c6daf9fd3c573e991cf34c0bf4a848221157e8ff716d5fffb92451822a3f0e62b7b7d9bc7a901633b1ddae6e05f96fc02dbaab05c5688a3a6b63e446aa378ff3de2c23d81f8b06869e16e1d83db0f58f3233beea205f343454953ba03af97471f32760a7beac8e996d6e5ac53e80ebb46d6830b4357524d6105de883e52852a9ab41d0296fc47f4910dbbc60c3fd2e7d04bee118622c687888c1799b19d48913b853ca661e3b974af74276dab57dffc7ae674d8273e1c790a221b3c85018abcc0194001f43737f2e615be8a4d36931571059df67a16a02ce0dd8425b2863602af969e6a167d7c26224a9e3167ac3acb8ac9abd0f96e33fa079b722bc44d51b64b0f85fef6f6a75f7ef37bed0a917372b7a1a4602d64ea45d11772cd8bef0cbc909962756d88c7610313bf09fb12aee1eda48d52eff7eb811147737a8aee6644b09ded291701865db1a222e893a521d891935da14d69246dba1c288038376b1649ac057b57ac7214404f1b518e258ae0ca68aa402c8b779764e4a358b4ed251a17f550502e24910457ba54f443d0ef4ebf89de597bb36f6ceefd6c512822d1cd29efad3c6de2d255d4dfe0acad278c25a4ff6849266cf19beafb8688ece9c88123ee07baafa3c28a5dbc22470ebb673ecce46eda3d0614ae674e32ca9572068e802cbc8526a17e394bc63931e89462e30e99e971b85c7a45d6dd2aa90b34efc3f09dcd95d06c3349ea3acb543b501e2f217f8c139d95632ae5256841fce74dac15761da8d8e7b89cfdecc775bf59893b383b6467ae3fcf1d2b4c1997e95f64f43e3b502deeac9b0afb9e32a293d872ea32d7161c6b93fcdfb411052cf43207f2da72ecc20fd10e4b68ee8a2dd1d0934b21ec4ef104e636108353a18c850fc65c58347ff1a78af81c1254486884df35db176dd6c8eff7ecf63bcb65325cc8f6ab48f41efa8c4342c28c2e0b0d601bafdf151ce4aaa637c089062daa93e138c6d8b80f0b4ac1622861ded01b493d61e47d3e1598470c8ed7ee8552b87f0ea84d251a462d5fa3e0ea70049871c08ec6dab97fb93e9ff8b2b8524c9245b0f71339c570a5d936f9dc05d87305e45676200a7a538e1f05fbaf8e39b97fa3bd12bfdd34ae6271c5d4a742a8db96fd4898e8dffc6b75c13ffb3cb472e668a4005d8e90fffd8e004dc988b08ea887d6e9aa3653a996ecbba16b8f76b05fb1ba4ed0539194be6de2a441ad371ee6a9d60952ed75f48c5af602501492a1c4bec148956ab6f486cfa36c52c076e5be82c86801d62b31a9ab8c27582595b76bf3e843f4801a37c9fdbe25c1d2b7deae13ed6fa9217d8cdc35e3de526ac868b00 (by decide +kernel) n (by omega) (by omega) (by omega)
      exact odds 741 379 787315 339 0x7fe1f8693719c7179e353cd0d0ceee9df6e11838fa78bb81bb5e2d7609a799198cb89113faefd504296f624e2b6718e45e470bb9142ae7b8a33ef730f0cf7b4c9503b743aefb0604f049fe84701d4062255f887b559ea2bc649c9134c4d5844022000ce00ef5ebaa33b3aa2e2751a0466d4e5121764924ff07461bd701f188dfe79a0275b57a56919ad31494a1da823fd5c2d10b562fcd4bfcedbae7129e2be67c1205c853073adff6905fae8d1fdaefd688217cdf8b392056c5bfa64efbbb8b3d06f5bd8db93f1549fbe5f0e419973672b8825b471fe4ec8b0a5eb56e0dc0c612c1f4447169b3783d599645015c963e18de3f8d0013afe602b5516aa4f25aa27c15035c5699a66bbce98986e3a6a06a2e50fc162f31efec5729b0a193e10a8b82f94660f4bc2ce0cf44e4c68bd4201c366eeddf1698da61c916b0fdec0b644d05da84cedb6e8c0dd5a5fe11a5e321ba633d3b3393da0a5e3751bb4fe0c12aa70cc055c0008a4d5a312edb3621b6d73456c7443510ab72753c4628af991402925e094f52c87ab8ed55623841536bfe5ac956febd6a98094d51d3bd27a8c5806f41c3080f777fc5fc9d5b072c7febbbe272743dee3a4b514dd7fba18806300b39599622c4736e6946fa335c327e303981975578c059849458c2ea2e8f1b331d3a2061ecc94145b171a9834e637a3b234b8c26f851f5442cab5115c5fec28db925e95d57d7fb1b4f2ddf938485167279642d79647bb47efae2d682a131aa4c92fa77a8c91ffcfe413e1c8f78bf5b5b9bc491a942b2ea44eca9727a1ca00fe375fd791187983f023a47c180269572d7594f6df0940ddcb0b7dbd3ea6ea580bb525a7a0499fe46e81a88901fff3fcc621822dd66307e18a77da8491cf9c6c537473c59c8aceda7b392f983a153c8d34bc694cefbe6d83cfabd17277c4ac2fe7442cb673abb3a8b0e03b0b389fa16dc27930b412c7f8d57d857143d378dd97d64105fe6d38aeaa3583c3e4ef11a00044fb2109312e8ebb78bca02552a0cad28f5268f4a15e6ae4fbfa12ac91309b0def1a641e2c22914cdf4af111dfd2981d8f6481a9451f3a9590215c6ef23260624417ca6f2982d6181bac81f6db0cfd572ab93bf4a78a7d68b4700118f7c5f2329ff1b40ad41e0426d8cda39ada060f25a7b8f80e2d14d4761a3d040ada7fe5b159753fdfc3d10d088f7a4cf633b10a7605a3605dfbd02a90d18ad9f2fc8238ff0d83bcfc7cb849839da324d394e34f6ff1a97de2259db2ef6f3a1e9943502b5ccf74aee69198c81eca2ddfd7273a29c6283dcf8c61b691536fd86ac31559c0bcbbb70d1f25621c8b17ba851b662f61b7953dc588f4fae13c05118500642c0ddef924a8662be153a5db9b43122934c812596cee5641277ddd39cf81c75 (by decide +kernel) n (by omega) (by omega) (by omega)
    by_cases h678 : n < 842233
    ·
      by_cases h339 : n < 823927
      ·
        exact odds 749 384 805621 339 0xa53a05fd05906685189b1f970bb07f331f1582a55d6a95866e729956f39d2e073dcc195797e8e9e67549de691ff209140a1c854401d6dedada7b9f141c66fa0582957c455bd42762adc8a2a13e63c87c90eaa76a45cbaa009274201558f536dcd1d465be897a8e7a4bd8e0d1d6deb541dca84ba660a2fc99a60205f5baf4e29c09efc3ac420bfd69571f2e938f58ea9de522d2a3121726981d09d48b9b501e100dfd02f7d03bf0ca23d649c1ae003f0c3a4193b847565e960c82b2e7ed0e68a3bf60e320420875feda82fab10bb170f7ba8f3621eebf47e0f2dcee37b55fad0f1d73375af5ba18cd9348ae03e7195c12e19b4323e57170f8ec4811566e1eac0695c0bf012d2cfbec2aae0dddfe6d6a46dffc11e2bd4b1aa4fa8f2c2a7b05cc258f3a3dd4283a04463cde395c67d3cf7cab915cf5bc830b6202fccd26dafd252f0c7390d8bfea1cbfdca79c903d4a41a0e121fbd98668562416008fdba912f0374ce91b103d243de088681412d477a75d5bfb52076aa1b81a162a9afdc95cf7e9fce90b0765a655b415ce7085e793231b6d101127f7f97064293819a16a4dabcb030e751e690b9f81e8a4588b862a730900560531840a86eb3ab0d854cfccc8c4d95dc4c32eff1f044a91cef3a1781069706353f45fb5dcf2129a38e3e7f6abacfdc0f090687f781f26fb539ccdb2eebba77e956fe3bd694949820e1de14f81555d5a6a71c5acd0853e73c39e0020d7d6fb01a4fc3dfe4bfa40d7f0768dc95a106341747d99dc760eded4cb32b8f629cb14fb84579ebaca0fa0f76b06c608e62662b205c76cb8aff324df9c496e7a6d33cc678f0af3149becdcb4dbdeebc484bce54ca2f441dc3032bfc5fc826e2bdc6bc54186e6745a80c608e7f6467b6287d9895837d785a42e26d8229ba3ff7ac8e48fb111a5b03b65f036fc050f2a9ce6267d6cb1436c8f46f3341362b05d956007a25156b25d3e952feb5f50d99c2cb3e7013eee1c6aa2f9366a80f4aaee86297082e8f1488ee38171b2bbae8f88d2b8c9d4346b4ea7c644c0789e80d7c6735f805abdb3505457aa126a14341b0769f970fcfe19aa94aaf4f9fce6d41020c8111e1ad17e6295a4d8270c38b2acb583654f4053cf8d445405aecafbd24850ca2ea219e6addbd5fd25650561a3d2553de447b030cb3f8b6fde39edceb63e65de0c7f683f11d128f393ba52ce1c6446d76b238eb626d6cbc327dafacb87f2a9c749b9de6f699144fd66748cc7f84356c4ebb9882584255db103fc63e88d0fd5f0b1781ab6fa378961356873a684e43ebb0e91a8be00be6ff3c0a10532fc127f9b537415c42d88bcbd5c89fb01783e92b612764e6e30c179911d97cfad7e5c064fbc9bce1f3167a89037184a195836ae4b8bf0265eac649e9a6e1048d2 (by decide +kernel) n (by omega) (by omega) (by omega)
      exact odds 757 392 823927 339 0x2fd0f777e43ba8660c5113df0336c89a4897bc8e02b360cf3aeea4efc5307fc2edacd1bce57f180c29a61731bd15ea53f9bc22b5b2ab76e4cd80eab05fb0f402e806869e84e19bda2c52a6aff402603a142854a9716a75529184e9754c305504da157efd4287c1a7f3c7178f3d480d3eb45e79a49a89e3a363e027532eb948ef56bada390367792d23d6bb4874541259395e6bedba1cedad7961524b831246bfad5d8f37a9da5fc9b64dc6a4e44eed518d770d1319134869e1d9059fd1c623e058a23851c44bc0d27f5ecb30767fc08fd9be58f6f30ee4f404572a796341090a5f91fdfe0dbdb9443e3c62c8e65d19584de4ba270dc40d2b3275871ac90c83773559dc0fd77e511230dd8a24c5613ba1e2234842e0c8e6f6fd2d8b410b6e6c5a9843a02f9f090398c158b94c3b1b239034a48f07bc320a1514c6b534fe3bfa848b9a22351774fd99f35bb7ed0c318574c4f40d3237aa9ea04b450be0b5936648f557a42ea52809f7230abbc42508adc49c405d55845a28dd86f07beab1de6a8954f4339c5dbce577fc171d04dfe7d6447eaf8242f19f8417b7329c43feb38d64cce21703db7220f90c7ceea3a7266cb54f9a5acfdd5cc6d12e14f2bca80fac42786eda5e17c746450ab29557d6e83bd6af38f0d9edc4886e587dac2c38578708cc544794ed0bb6e61b81a9cfa86091d619a808ae0537eb5810e5fcf6a3b7d6d6e0c6fe91b965f2213603e1a6bb1c1acee68cdca2a4c45485e1bf7094855c0d061dba94ba50fde1703a56bdd21e4916195d6184603f6da3fbc751931a1bda488b96b9c20c639dc8668671fd5d74139721b8e85e3ff702334fd2f3d020235e4022bfdf2b654ebb51820bdc74631f1d7fc94aa8065bc7aa8c73e4cc3d69fd66e8d0a3343636b139e943e238a88130fee63d931a1ffe6445287ab3af42b414327a48cad350b3dc8c6f15ac8898fddb76a08f696f00ead14a4c748e6a200e54ddd52fa92500889bd50a807c865febd0f901018ac2cf7f3f58d0a978975c23894bf8db077e0b6aa59f6392057fad6d08798a2e36cdabe7b59dfb5d89d161b6d7fb192352556385aee95580f46e40d32e0f6254562fae7d2f8e5ade6713c68973dbff8b971b0a5c746decdc0a88b393fd39d1d2786ccfe608fa54eefb6ead04d64dff0ed75e4851c27ff1f87033afcf010557807bf933f0b73149d014eac37e0f79be8bf1a3bae134a998b50033f6487dcb027501a20cf6f83ece939ef124a391a40d3867bb0be104eed6b386acd4556c5bb36186b4cdc86c204fa0bd407bf313d7fbd9915682038331b0d392545ac944100d764c9ba764650183d6e002089707ed02899f1afd1dffeaef3e75e13cfc2c70fe51ac497abc5a6e6619c0a035a6baf79b1f504655a5ac47b529072b03728 (by decide +kernel) n (by omega) (by omega) (by omega)
    by_cases h339 : n < 860539
    ·
      exact odds 766 389 842233 339 0x9636684ee2f4b4cade849525ab8c780d67f4cca8890eb4b23162586891195d29079c5f5d16442867550c415dfcaf59ad170af747107795fc0ec013370b4258c7cbf8fc965544e3a05e4ab8f6d313d8030a46d14dd8788ade1dae18c9b018cae45fcc3f6d1de8d6594cb3e04df199a929b58deef1da176846d7d20a3b729f119f3b2942eb536e26a849fa3bfad61ccb071c212882d8eaa6023633673233b95725a964df99f03c769eef6ae69a516d4f2756ba19652b5e4aaa12ed1f41663c1eca7d93b877aa6bacb4e776424db78305c98ae39f0a89098a7a4b270142fb3d3da1b2118043780b83cba63f650eac6c8b8e5c9b3a1df88ccab6814632ba53ce2792f293b53cd068e5f6387884d282e29714dbaf500f283146fe0b023bda36e259a9826d930a656cc3c000be8b1e324b7d4b32d5789ee28622b265867174c71711789e878739925da9f86f92b4e67860babda3ce1078a63154641e9d4cb7e7498f3319d5893b2e3564ab82c4f1deabf0767823805394fdbc0eeded3e6f6365dccc8306da997d5a842f83a93d84ccc12f4d1a7eed8c14d52d8b31af97d6ff4b3fb0a9bd3aa8d7a66750e3ce2d9a7f0ac8f8567350f72bd6fc3ed1689646e27f8fd2a186bca75f687a626d7850834eb9198b7a21af56c4f25aeb03d6c4ea4f483e658a72c1e39bb073ae023c61c31fdd16ae4248e415a5cdc1755bb50fca35bd1a8eb960fb2f19dcfd36f423ce43c9e6704c17129d374ffacc40127dc660c4f1d1425b8efddfb5f0bd77c7d686ed3793f507c04d495d8f4553ad99b6ce67573d5828abf3b82ee202c72779c4e81c7d5e8e0aa17b1c8b63fd0b8f78f35d7e4f9cc1051aa12eb3f7baf0bbc52438701bade9177f42a1b30dfba9c56dce7fdaf5163f69fd7015f68fe650aa51e50a2e9629a30db10c9c5592b09e7f901fa18121b3fd39fa08de021c618ce65cb7a285aedee22a4484fb7dda6b2190ad6968d09c058ee0032494aa72d863cc322570619e445d43f6eb75e2539f136e7f58df5ac4cdf8d45ad463ad90a0ca16439014e0f18b95820582a9ae8eb46feb9745cdc079037e8de49259160da716bb7a69db778bc55017c3a9e416928b19cbafcba68ffb533a4ff1555b65120cd6a2cf5920e06a9efa292c169ebe7d54e08ff82db7c6640642a1d224abec5ac32086002b94dffba5d29e69a900d55070803cf9bea23e765e6bdad8beb6e2301ca8d05d7dd06a6134665a80dbb84cdffb8d577d5515a79bacee7c04ea379a63a4dc64570d0cd543b4c36f575f9f0fe3ee657ea4ad33bf0edfaa1886229650abe939646af18b3be0394a50f9bce6afd65edacf5f59c3a34de1d3c47413c1ea01546f8bd1350890745206d302b12a1776583699229e54634bbee3f941abd07036138c9a26690eea63 (by decide +kernel) n (by omega) (by omega) (by omega)
    exact odds 774 396 860539 340 0xf21a9e2917241880f2321cfd58facf775e22ab1d44c38a1ec487b6e471da6980ffcdd5a64014e36dcd5bbb36d429a0e166bcac216319aa520e6bb3481089f2d2713e630730053677028919aa2cc475987e95b0a6dcce75dc963e7dd388bea2c8c8a83fabfd6cc886f79170c42ae15eb42e4f85492ec3f77f83ab264258001ac381a50f5c17d30d8ec3859704e38cb6889edda79f421135092790cf273ff33251475f77f8554c2eb7495541e16ab5fe15bb054cd7a639450528bd3d94e889f587c1fd361cfbb91944305a3c0afb739329891fa0530e554ffba95d93f382e0661688f96165731882e013e73c49c928d2b9d66c98db2ec595eef60ed839f04aced3b6f4bd5e032ccb076c229cef559b4f7c66bfc73d5348ae2746c852e7a5ad2271fb8b3075b41a192131bf4560198ac01e09ba0b572755c56e3791d7469027cbb6eb415abc3b2d87c2998fec5cd0f1089c33d17f40c8f4abc140a7882035e9e409c38e94f3cbab7ecb61143c363de223662df332bfa5eb00b19c97c29fc07668d88feceda40876e427480628d5149aa0f4ad8666e0de7435f2f59359e8c44b000f4bd2a0b16b3b73b1d98fa110c76490ece1ad5fa283a4dacee7d660a660ce42aede02f08dd9959b7ec42b6bf7d21e2d81c411e5a1d84a409fc281d45b12a305d4089296dfc492ff16451dc29bbb74267d4babbb39913a652d60efea183da9d81046a0c720afcafc249225fef794ed377eaa81293fa4fd691c05471f24f168344a77a2f571fe28e1b7c751ff1d3a7a3afe2935370417502f6122a5ded87383c5c471f9c5a23cbd235ba8d4b5eaf39599422d29ee0d689f18db655b7e2dcf59e10d13216d47690cff9a7c3e3d9febbc6ea5d596509825771f2266cf49c8dc447c10661056961212ae4620a1ca2a7ea7690793df5ecef4245bda24807aa271aa4a71a4a5c9e95ac3e84e99291c028f1312cd04b9a21af3c44f1b13e62d6f0b01c29b2ca57ec1e88d4ab4fdeecdbb11df1ed87ebf2d03c10af5c5d18c08e5e519ff641f6c1e464e3af97b54326378df694629089e55bdae8772d70f9950fd8cc82f5580f574b71eaa3939159b6e594f0081a4c6e4b1c513b4696b6af76b27a7a99941f2c69644ffe71e7c52565f5c4bcabc64f311f3537c2a83d919ac2eb596420853b2f92b98b6a1bad9b05ca9a0882b183c4ee666d6b6af105668bf9fc80889c7138105d01dd4e7c0ee2dc8e3ac51baa439848da1b6cefa71910b1eddb9f84bc2b7b0864a07502f1c58078871ec365f837db674c3b7913134362fadf11647057e166d6d4e3102175f2355374aa4f6d9f4a3ba3dbbad8edace722ff9ee65f4963d02aeaeece1306eb281ed8731ee81755220653fc71d6a3fd43e6fcfc989066fa96810b7760ba9d51e5ffeb92ec71b7db7e2d0 (by decide +kernel) n (by omega) (by omega) (by omega)
  by_cases h2713 : n < 1025401
  ·
    by_cases h1356 : n < 952123
    ·
      by_cases h678 : n < 915511
      ·
        by_cases h339 : n < 897205
        ·
          exact odds 782 400 878899 339 0x32bd655341c7ae2e3e8efd12457e45f92c39b110bbaca9a1babbf078813bbe6531dee9dcbda84b13cdf9ad8e2f2c045e13bd7913067f659eaf2b73ad31f1ca5745a55b941d1d7236d7c4751182b1e3a4fa47bee2c616b03c8427020a26d21556713452a6aaeb6d39e3b5ce21fa18e98715a59757386c3f7b7150afdeef3df5b4e33c016bc5a8145b1eb8ae35c2c5348f206b3c494246d792269063e38cb70ce9798ad5b4b49885834caa5187f5b2d326fae008ca31213d6b8c166de332c9815606fcaae13bb9520bb73f422a2c754aa7ed73db438a4a85f8fd8b19fa2822c68a5188b3cd8b3637da0f9775be1281d5b7d2b212ad1c16e4cde86852420d9e072c9c52a844c77bba7de1db6b4606ad69e86c937dcca3f568b0fde601bf9e3902533e02f16eed3a05b0fc57aea60dc1c7818e45283b11c9e78ff3ca2b029eb5d139632eb6c9025f89eb969a4903c9f3535b2b43f702dc09bf567aa167bf8e067975aee20ca361095279ea4c1a001e4bc166591b82955da8e292517aace1d708ca6630d10a6f8c6681cd1085d3c55d0f65146df360c4de99418b0b65181152d91cd72df3ad0e8856c11d27fa1e7f4c921345f1438d0f407a9561da73db52eb0cbdee60601a3f1fe7d6189d2a69203b2d8dfb783217991b32b7b52140fe0f5c0261a2a7faff687d84baf2460ace4130ced2f828f69b99695abbc04122fae3bc6730a5e39bb3a433597d99991ba9220f526ace695519e7b6c87df0888cd764e74820df5002f38dfd417494fbd5da2ff5e8ddb63079d5ea33b3d21439767736b717a5c7cfcb1a93fea0919cff3b71004bfea509c8240add1a704c2bc5a2d5a94e2ab5ab5332a480e05f04d6a1e4df2ff6ef3daffb5ccf67f51522331b36208eeaa97fa687622c3bcee7672394b27ce9db67469b4d32a714bf13eadd6077ca9772463653443b25485f31a0d949ee82a365a50ff7c10413022795125ab903a8b3bc35bcddc4069205f29c4a3f8e08acfdf7cdbf93e46cbdcd8fe09cde2d978a9da5a57cc4c9dc4502ae1fcdf721d758498f5dac2be9ffd46651a8416fa1f987d91e7a85a876f9838beb52f6eeb7d2373848207b5e95314f73d0f2b26c4d2a6baf97934b5f8fded91fa2a396ab2f28c6b05fe368789ff39fd624c54302ab650a4c85ef166cc68e82bf1c2427c6d8f4566d652bea4bcf305996a3dd8df69305e6293847abb6afc7079b0a2bee1c8a8a253d245a21a4b90936130969c2484c96d97230b658a47046078c96b861730c79a6067b80f2f9a252ced7848a76a2f1d548ea99e60988cdb9f61017e3ab856b8a70788ea1eef0e717272530ae740de887867332260a03399235a92170064f46f33ed9e3771afe6bbe87d96b9e11f786be631a131a1443f7f11d300b83a06938bfc4ac79f6427 (by decide +kernel) n (by omega) (by omega) (by omega)
        exact odds 789 406 897205 339 0x6e50471d5121cab7a3f60d669b6e0c7d5914c7f9f19d75fba3f859e2d128ed68195d6ee91c2f693eecb118c99c17ff8e3e7622dece7cc9ff2d4125e6577ba19d5ebe2f9f128242a12610332b04992a17ec6b0939e1a085e313d919cfa86b91a96aced554fca3410284c2d4d6b1af7aefbc05e1e33a9256217d95e3d6414fa736fb2f6ffc2286b911440feff0a7e5b76029c46c2cb3e8d5753395dbf499d5e9e147403d77fc8dcae09563b5ac5470171404b7411b32425ef6c4194be48a7ee8cd01469edf4e450c0fc5d6890d0e4e8093791417c903d3c4b30701ccdb5c42717cc8ee4fa53a8361181e848635a37d332319fb53283cb7faf71008746d16ff9ee65234ea991c2c2bc7477a5b1e23a0f174e86163e9fc3705ab6594e0c8d67f251232bda35d152a8cc8144b4f01f3933c35e6917efde64ce07778ba7919e4112f8ef7b29ffd9649ed8387f55306c7bb43d0f2a55233019ceca2641a96559a18c72b71bdb349c3eca9ebd98bde7efdf9476da80580651114eb44cc3859dc5800854f0ebcb57bc7602066aa0ad30b659a885e185d89e253f6196f47ad975296eed898f6036e2062ac777fefaeb2ba6b9d0596a78a7e034849b50c54ff22822fa632d17eadd9fcf321d7d590688ce76c6b01477939a013b7821c47d49ad2f6ecd620d20317107c7f7392350a1d38e06eeb016fc1d42c100a8fab5236a08d4e951f44498805f357b21212cc177137dc57d1630ae1f31e4c4e1b443a31ba3546a17b4b16ddc0369ec92ba507dc50d357865add8a8c852aced3fc485b6a2d06a834341cc53f30b525637b5e06b9656b160a578aaec2c2a260c4fdc55d06a825fe24f7fbc8450afcecd81fa9917a6256ce43bb4bf73decaa3facda75095336b58888a3c64eac4e857969511118c8b242bc8fe64ce555fa167273a79d31e65a76c3b05a4c53701220186cc6710ed9685c91296774426103ec87c12edb91bf8fcb037c83bdac241624c3697dbf05cbf52e84449e85342ace3f2b66cda853c9c2432d4864a3eb6ef5886b3baf637b6c0ec8b469dc6b3fd9591586d51062b1869e012369f51dc3f48c7f827852c8fd14106be6fc8f7d296d534e33f87aff60f41a5e35d7fd029328d45b6d6b9405c375a496fe0f59c1e9fd285ecfa091b7be21fff1ec673be0bd079935106f7362e66c9099991de0361d08c4d677cef23f102812a9318eb90b434db305c41e7515bd80e63377c5e0ff7c0f5c98e29e758193ec628cf4575dc9eb2483487420b8db68f7c6f37337d241feae235023fd3e222e5b7d0776cd5f51bf300a7bb0c72c96b00100c81dd7773ccc6d33cec5e966ade6cdaef55ce7bb192e03c44ceb36afbf791f58b28ef8f7e847d0f4e91c91099c98d95ce600f6b6b4df6262abac0b65a515135b0ebec1daf2b10f (by decide +kernel) n (by omega) (by omega) (by omega)
      by_cases h339 : n < 933817
      ·
        exact odds 796 405 915511 339 0x34ceeb7bd3d414c3e8ed3d53a0f97c7187a062d1c21372c25cdbf9d12c7f129ba56bdd0fd4c2168f16f3844ad6a83c2643d2330df52176e486c57bdb6222301627bca821ef3ced8314bf4d4939704d7dc3434dad43e9de5181fbcd7d30e2e64d962dd04816489cb85dfcd7afc2e310edf51062149debdaa5ba75c0fc343174daeb248eac26bf6aa20defdaeb89707a858ebdb332c6a178f323f52ea849f491ad0f7fb162b9d700a8ac23be2acd9746c3f4765dddf1616020f87fae37ef6d49ef1bdf86ab61bc57e3ff197177627a34dc88e2270c9447eb4c19615b637af823b0540c21c967ad940a69f3ed4fb8d8412aa8ab571e3aa6ce7a0cba3ae5fb22380a32a6987a79c79e8c73ef3f1456443215790eb2b63061fe09de576815605bedd3b38bc870d947f2fc0354ecbd72c6c5a680076c66bcd72a3c7c4f80bf90444fc2e67614e10ee8263d6a6acfa75adb61c75d0edd8b4f27f57937ffb65dfe3d8281f0db70dea9e8cd087cd2e7cc90913094e49bde36b37302f603adb91dbb683e56972957f93a47aad07bc409e0fe750fbdf68d1440cf69bcfcd12c5b221e75f5164e0d11f5cd76859101491b17664d0baad6901287a965b25d65482962bea4c9aa6bc1916071294e6890119752abc3995b2fd172d9c755ffcc4608f7a70d6c95eac85fc87d2c0e5113b6212a00fa3dcb68a8b5092d18dfc89ca499792d9b58f5a4f18b0876d6e0dc8620d89a2c35e1a4d4fad3b00ff69fccd8b80243835b8f2baca4f687c963fd52de15ed8d314a1a6805fea580b1aec5ed5e2c0a1b49e0c71e54b6f57984ff1a07e2703611d9fd6839abc4bbb962c9fe0e93f04f4ccbb9eab2a57205ce63a4adbd31be97d37a5beab78d735f11ec79b3ab35d50d77a4e40479e11f8e0f0246e7745f1cbadbddef1b6a2cd8a39b3a5112ae23a8ecd1e80000e3e503f18a32b9bcf65fce1233d4fb154783c281b70dc0ef4378ffa8c447238732bdefacfc7bedbd63445c73b77736f015ce30ca0775ac9858005c8e929ad62dab24e3522434c953362744e76ddd77e1f318216441f645fac623fa1266a500e5dec871fae96deb8cac77371f322b7ea8d61ae16dffc5ae7a6bb5ac6fe450c1e13d2baa0afb76b75dc4220c6353a5643cdaa4ff9f726fbbb1348951892663d27971e4bd99cf3db17043d202a207cfb740e6024fd1341387cbffc20efdaad23ec6946cab375e1aac2d73327b8f82c80cdc72fb5e6310e9c3c75ef2feaf6c122fcd0c1baf1c49fc1b6be4396399d53ff51b7a75d83ca05fb9eb71f293d57ac6d0df5cb2487fa07d6a6afc0f0945fbe78774b50116a4348b095c4d50a1918d815f9c65f299f9c023acf28ca7a304697557f7761f25bb4eafe76cc92eecfcf99f9b7ce0d8c5624365ccb73c67d03a734758f5c23c5e (by decide +kernel) n (by omega) (by omega) (by omega)
      exact odds 805 413 933817 339 0x4be1f6b3ed9b0ca432b0d75719bc2cecd552671430590ea15d65319c7b623cf9a042b8bec4b35d84e89e9e587e9b4627406cd1e280d60e512ee35661298e8f5d3575f24f8990fea06479d54bb222009e6d3cee2de0db2e0a3bfaea7736d03f381cb07f1858ba654cc7633c6f09c405b031203efe68c82c59bcfe2105bcb29d50247df5665eb604171f6816d33c8b48150ce1d6545373d59cfc7e8acf8c7a42ed16e7ec364b7e4181a789d8a4f556168886041ff38203ef2da91d5d7089818ca94c2e357c67dee786a850abe2fa59004ac569c1a3e4a6bea073c3f829d6beac26fa4c4af441cc0d61462808b24da5efa767cd79a979bb5371684ca664947124378c7367206eefa16e68a7fd6f059613c16fc0645398de7e258c4d4f752cae95f297a5063e79eb9b380c99a6ab1e68e27cc8b95ea28081be5ecce11135ddac29e237e334017e36901a07fc94b1ac4eda9f7f88429ac77c416e837d23c88e4449efdef25a16103d8f27b1b42cc14acbf5805153bb711fc42a05427797c51c76a75d76ad7a3b446fb9d196ce428303bfd28945bb63bb7d8c4773d034d819c2af39dbbfa06d419501225fa7967cb234a227a45bb50278d9ce584175784d247f351a300c00553d50c6405e8d1e936cefbc879c767e5190f0189531b14465cc7f15c43f583201380a68df82630614d050e3963bf3d378041606eb4df5bcfb3eded4589b10c6020fb33e563932104d5d40fc4aed4015109ce4d585ca0cc494b50af891a5ed4647bedc0ed0be31904179345b5f78078720573ad88494bb75f23820230443d80839577592244dc5a05b072a5d58a1789542c03e7de612de8e9ef568a5d9b6602dc607c42c78dbf1397e079bd82cc38759fed8be3690679c32b77140973233ef07a8a605c8d8094b88e1a7f975c1413b619c10f3c149120a49c17ba01b5d9e560f3d35ca0c2564471e1e5a45074b5e48ad7e98bc4bce94bb4baa365f897822a661fab6a458340d918edf7546779c3096053ef84bbc6987917f2f5c4c75dff22a9bf8ecfbdabb29ab32a3859739f32048bf864fb36d05e76a505c535e68cdf3b9fc8ef4b0cc6671df1972ed24c0cbe44a8ac6d58a4901933a2a45d04e2851bfca17221496e88fbec602e3f4bc4c1a2d896510f739657984af858d3a1e8be5336db5aa3c8a82f352138a4e2a66ddd297f2ca46888a8fd3a0a13f3a963a3c057dfc58640294fac11c7df7cb1006a8adc58b7effb9717a73b16611952ec7272fd191cf8ac9fce9fa81255f33bc496adf1ae71ca2cb941ed53dc27495df724f9ad3f68ca00a5108a8aac73c30bafd6ac585e1e4e134379813d21a51a362c842932fa10febab4a3aa85cc6f04f55129ca1f2b6b19b1783464273957a60694469c90f47da9317c16a1e0aca5d94252f053567811e89 (by decide +kernel) n (by omega) (by omega) (by omega)
    by_cases h678 : n < 988735
    ·
      by_cases h339 : n < 970429
      ·
        exact odds 811 412 952123 339 0x3f3546ab1755411318d78a0089f9ab28cd780baeca5fb2e4bac503ab4b40add580203f34a67f66be08cd0eb7b9533e4f2696fbda6930f8a8314019cf9f948465f41cf0cc5da6f5123375e3888ecebafc693fa5dd90790a60087af4bcf2c0515c3d166e49eaf41fed129d1c5ef164df7009f618faddd6a5c351df2ee7ac387e689e6a38eb32a83e02b21ba7ae08b63958a0d72d4b384cc6e2120ef2c5c6f0fb04eb90c400a8f2317157de6d58ece0bb7e161a5586b8db8a1d83bc2eb426e921e97f818e0f987faa2d2897b69c7fe46b8ffd0172ad447b8b38a079916c0db1a8e1b15007d28c417e3efa48f11cdffb8647754d5f734f89f7b20a2e7d4b222cc27e15519d20269b8a56508e9c1c7d2a1177521ed86044be4ab9445bf91c51ad8581bcf85a5c016f49bb52860ba642eb7a5f131076287c124b0fc2127578b6f509439c8a3fefd9ecd657e3100da49b49d928664dc0b01b83ce7349fcb8fbf157938f9ef6c5e656c46ba02a5070d9b688f7738e5ece2cf3a6b2eb595a5c28b56a07fbd165a96f4af2e40b0f76b057dc83ead5c5113664e1e7a904d588574d2a7f9e1f3bcbb446b431de3f578c166eca821ca477719aadbb884f06bcd9373264569aa0bd6c08c3767a27c022dcc26875a866feaa08163be19b51ba336850a97d65ebcb06786982e71de2d5c414611d95f6417a25be62e146d958905d6f27ab79470cd12a092dcda581f94a97b2d35e2ce2fde9d98ac891b27d7d449d25e1628f5256d8c11395b1358a8859335130f21ad254c7e93045619fe6a748b497f6247202991c417f4d72639f6188fef2f965dd62b970c51ee660aaae63a3f3473516b7e5a5e95f07ad9caab948fec51dc905dbfe65cd17315c1aa3cd67e9506b5447b2f8dceb371837f02b784add362d5cacf9387cfb6fdc2ad69a926536594e91cda3d90e753ef046b594c496c95c4327eda642ebd8b08dcbd598bb21c3d4b43357c294846f8f10b5ca9ca34c0f0dc73e52389a03f4547ed6a924d6371245b9cdc1bfebc6ba501b407f78b270ad08dc3775f2771322e7cac23bb923e89f59223bb95186584b5e8b4ddf6c2a9a06d5f445b446677bae38892504b96706a07d754ece12bdf856f17e1101115ed13d8c61282ddeed154333361642bd367389642d8ff510e39c662894d66cd1ad7783d6b8eda8d8b18e12eec0913bdc36194a12ffc6bd2dfd5597b7335ae429faf4c9a690a0be4d9907a4335b31e0a1cfe3089ca288cb2fead6c495b2fa3bd2db9b289eb2bf1c178962e472f301c40bd01b91ed787eae6e0cc69142f4178e956d31230ae28d8c52e66d0273e2048648ba232247482916b9bcbdf14b4ae50847963fde925c99442ce444a932aee6eb0f288353f7dae3455be1a34b9964ae9c4f3539803c1ca5ce6708efaf271ee72 (by decide +kernel) n (by omega) (by omega) (by omega)
      exact odds 820 415 970429 339 0x6123dce55fbf72684184bf028afd632df1209185b2306801230a8b702e7f549aba49593723b7ab87096998d731ec57f23e514f2de87f1a143fd37478848c7f866d14d1457409b8f3e9ea07a30ecf5d58e8a2c3305a73214958c8ddf239db042f062f5b29b48ece39ade3c427efa450a7b925d33e6fcb40136c139298e371cac92cb27aace8dc454e646c54d6111b762c64ca3a81335ba917818a8e059218667853d8bc1fa53e8ec857e022c5b3e1b85b876a39dbfa4fb258a7c29d80ea20b04f1f54f6690c6d1191881aa0d5ffe09b410e85dce02633aecb1234955fbd9ab4239425500c8b768b1c3582602bd5679dcbe745c78d6640cb39ec4a6a31f71cb1d960817d8235f84b8994f4dae3537b0fe89c3b588b8948e0c2bfa800da8d3854530e89cadde49875b5a36f14b1a759ce44d1ed69dc14ce091a7cf7c94d0d6e40feaab7f1f932a22ff8de88e9acfd43639de3ab937000b7fc2f8fa965bb848c4d7a0736c39aa6c032e447998681c4e59e82870f9e33b1f10078e63c1d2461fbb064d37514d8d598338d62505be9340d13f303c06dc63748b574dceb610df439de3d3fc5ec5da7b10f3ea0d46a8639de9663af15fe6850b7966096abeab22ca526abf3caa04e7725b9d44cc6afe2ab75fb7c7516331cb922d73e8e5465080ce51c66ccd6e763e749f575942ebb5f6a126d4d95c39e8e8816466efde34d598e5560a9d1fc0f71988aba4b8ce5baf2325641b0a6dfa58b56bea383abc74ed80b2e63111786fb275a4ab290ff7e62ca09305426cc8f83678eb112ddd7d55070e40dbdb2163a6492dcd7865ef8c101d189b20fe705f71d1f392a67d681cf90371d4138afe7318d125562dcf377b413c7a844b947abb57d1d9ba6dd9e976d46671005bebb99778a753866d10e996a11633405e8562821ad19af1c47d4e497eadf612c7851d86d4bf654a564afa604ee7df0b2243602f66b8da15f6bbf639d8b807eaee7b2e667d59b96a2216a300837be8fdb55982eace862c0e944a6bd35807a5fc7003fa58c65d832f48208bb2ef1e52ece11ae3190be386e1941d34836d2dbc43bff9273a4bedc013cf4476b3dbc05138a296e1317df78850a0c1618c0dcf10ab972b9f3f99ad987da44de2fb7f5caa96f3fbc4e3210afc66edca9e790f2cca79828830e547baefd37d6d8a86175b639f19b7d145b0b50e66a5073532b679f98b449685c79aea9d026ee05350dcea2a7c861351f31d8fdc41d085a6cf054a4337d14eb8ac76a585d7b4b513481b0408aa7ecf240217ec10303ddc23175d4185612ce9b53be5c5fd1c889ac5f02448f9236b43babd852d957f55ec2d4a5388784c5c5a37ae9500ae6662a10f109abef748f949f863e3036049bdf45a16d725244a522b161398b983a3152b549ab2d13120e2bd2ef9abb647 (by decide +kernel) n (by omega) (by omega) (by omega)
    by_cases h339 : n < 1007041
    ·
      exact odds 828 423 988735 339 0x1fcfa4c7c5d06aaa2a62bcef6e263c58d963049883ab899052755e73445252d6d082a8e5c9846607720d3bda5e1e4a1c014d61770f7f609d89525050c51b774506627c5db08511b064a54d9d6e597191b8bccde52b986a3b34b13e9c0fec394d76b2cdbb3de9a1f217332d19c7733c4cbd3f32053cd80246fa53fb782a9de63a50a31e26579db0c1fb0c4a6f8e59623c1eb8795bcec3af582f9e0bbf150ffd9f5efb0dd41be2a0c1fc4340d4ace3de0995b179734588a4826b395d54e5e239623f60567527ef6273d6f6d523b4e0c1bec6e98ad9020ecc74686c46fcedf4010f57bbc4e8b89117282fc9bb587cabd3e15427ad162cfff0be6deea50813aa5ac789ccf8d9d27f918227edd25e4184a39b7260d3cffb8964998b8ce15a181be76ebe2cc56e99252d5895da4c590cc0c32b85b6b05dfbf265dfd3e2fd538393b4b8093d278429725dc15dbc346d49e38fc4e3ed1b48defbeb09e254cb27055af8d1319ae468b39cfc36486166500f7200502e15e7a54de1376cc90bba935ce31cab10f892b11418e1886d14ea3bd90e1a76f35906999739af3ce4279519d688cebc7b635dfdf3ece0e12ed37442db5059110235fa4078b7f98fc14e44ce74b13483bceec5a8570a0c364f13312a7b8c843ec81ab100da43475278513f8507fcf077da5a7588901024cdbe0f24fecc7a3cee2f018c49dec5db3989d284341066e7da6e7783276cff61ad6828201438891f8d446eb76eeca2b9eb2c6b315acc9954d5a5dc622518d7cf829bff41e9922eab9973a7d065a89e5c5806401a460bc3bb54b4f22049864842a3dd45b2bbd8321fce8cb6b90ddb5e32a31a020e2b45254931d15b3ae2df447e8ecbf5131c70dda54e32316f696b190a63a8f4575f2eed057738de34dd67a5339df14d87bc170c1ee1cb1b95d815c4a8006f28452f181b253a933c65c40dd740f309978d92c5b3a6636cc9f99be39a193e629c9c49fe3e19fe5d121ef321781108729e6a1f1c0e966f1179960078a2b476299e0f504f293952cb495a7cee55ec89f50b7a1332869e1289df978229dc3dcffd407a6476d11790588a5523cb5920f331c59ac9601109b31eb7f7305e2706f1cbfe58e08d32c05ff375535702cf054f4f8b1aba523f11b6b910cc91564c59899c681af75c91c5bde11ae58558e191a96c3f1fd6957ec5a651031bbfac9eb8a290360a5a77e35c26f97f8d652c3ab902f5097a4fd41d6eea9f089d1293c7556241abf8a95e2e15ea0a048cd1f43f0cb39485c0feefbc1d7a202a7db98fb5f7944481c40284be6551a4af902c7fadf4ceb7c933d2c82696fe38384c1fa11dcb03ef75e1690b184483a7cd1e450f505561d4fe61e7f4db126eba0dc325ac8c36c55e5f8a335a03447b1987a5eae6a6dee48cc2196416f55fba4bbec87b44c5a (by decide +kernel) n (by omega) (by omega) (by omega)
    exact odds 836 421 1007041 340 0x5f844efa8ab98cd5416a308abe3bdb3d7af314aee31b844294b8db32dbc1ec17fc27f0079e04ded270ae934a9d31c35c4ca8fc7af53b4d5b6bf1de1a65e1c9fd5faac92c5dff41b69d40087955082aeefa712464341a16d7aab68343f445c1162fef5b23b8544f6e9044a36bc3e2f30fe22d4ad596f6480cf37c0c67a67073304d7512a2e84b9f605af5bf3af9d60d4f00f0e358a664291856475d86c3b2006af059741486e36901597639e7c31f58b95d8aa821dd02935b59419214c44acb930dbfe5b0d397f9b200c32c78818a66a47ea681bc419d8f4b0d67da143f7c421ee300285af399dde1e7da8a978724405d743361279a606b96b955a84c43a967a087d0cae3615ec1a0dfa4d45c21b6be9f3e03558bc342e93b2e3703104c3aa1e587d0df226475bf2c6b30f8df5b6fb39c9a3e0b6e34c51f1c681d2329be547ad7cdf872c84ecf7626f64750cfa94061f40ec79e0417a147d462a3dd89da657c0ac7c37949714bfb5dc8689df7efe5c874f66a4db32f8fcf01837fafcebeccba38ccf81d4b2040d55b36078bdba29b28d77faa514b7bf75bff47c9101ca0f1013f053759f63375a2734c3a9291d098971ed049eac2baad8260c6898c95449ab7e6af90468cb253fc434cff425e953046c307307dedffecc14cee924a5e84aa25913cd709c8f1bf18b0c888d74e5ff5b0a036e2334ae5ade1dc1bc838ef9c22ba069e55c688a22a5f4d7b707d19b44e9f57fb85eb9ef50b053d2093a0a60e603280e1aa7f27882ecda64760abdbb0899f6e5902047ad015861b10bdb0f12bc76c4cd256092d943bfbcd98d791dba187f06ac89d9307a42c679970556206d89e59ddb0816e79adee1e790a666a7abd26ca73284728f6e313b2d5dc4a25bf57656b75ec535519c8049cc3b4e88f77c5756fbbd9cb0d1bd1f42c4838338b7ddacb56b1634e04a5990e5e95c63cab2681f7715d945eea33060d5c5b653badc6cb97761578593443f471b8595fe37ba72bc0a330f545ebb26be387b53ddb6b057f3c91956e5b00f2858d311574ab7eed7b9f048253180a856602fb8eee4c16ef7060ddd3787224114a9cd573f1ee7f234305a66fcf3b94d2135031843043a0f65696080a6c485291108950cea2bed240767b0751ed1f136d70ae0b5bbbd377d260f8cb7ba66c15967b48ca1dccda735645de52946b21bc11414d84e3e3d4d0d2b04306ca802359965c9e5395ddbabde208bd8b3b05d36e8edd4235117515ced82736c1d30c6b47a8dd880dbae9a064d440a07009effd88d3192b5a2336b46f1cd3796701951eb4e8f6f3bcced8ea0c440702d63956a3564a136a1e77ecec59cefc6a9193abf0e0acf5ae8d132663a60bae34c763a66a4101ef01eb91245bf5cd2937df390dc44eadeaa4f6907558d0859e0ab71ecd6d73ddf0c55d7fef6 (by decide +kernel) n (by omega) (by omega) (by omega)
  by_cases h1356 : n < 1098625
  ·
    by_cases h678 : n < 1062013
    ·
      by_cases h339 : n < 1043707
      ·
        exact odds 841 427 1025401 339 0x1534e923761d578fe4369bdfa72413d401283008fdb9dce23700986227e226fba82204ff6c225f58fee5820f609c5efaf94c85e5df21e1a7c8ab0a7b642dd389c53c4963200a08aa6994819fd75c69b21f2e682667349e627e830c4c98b475035a57ec302be317934056380aafd6d1b1104b757472c6827c14df5856b8b25cce26ee8a89d51c44ab6965ad0aa56c9eb62aabc5042311f90fcac96592f781f1b97b0c84ca5106b2cd0b67da933e6ac2ba905537bba652b4141f009a260718e2f73d34c86912b10fd029a755f56f4bbebcd765a9fb126b758d2760a5d1376a795007a5229af9783ef983f03c3ac3304b8b6ea0a898d63e94325de702ef7c9e8f7cca8b39bc871b20f59ccd3bd8f2c59bc4ce1d79a41f9421f60161fd09b1acc3a2b4600714dc2dc52af15f1739950f00a5d346445ad8d0905cd5c45509f40f12b36c62cce7bad3b54d95ebdface4c2c22a1cde2a7bda5735bfc0240a1588ea2abd4921e6b81bdaf8650f6966b35f4584b32f0bca0d0c1b0282e637791f252555a81c591451d8b641196751a6980cdcfd1fd49f408dc3660d312b64d70230e8b3fe84035ecbb34253190737069a449995894b232e81a760f11046ba2082d0f69504134bd804b202b9c00d41ac663ab6042f61de44e6cd0686b10f153b51e0186949f0887b393bf1c08d5d9ea0176e76ec2c924e93678ca0a63b9769933392656c18cb1ab176ca68ac5893dcad162eb8fb28439443d61980e43dc821a0df3dcb7875668b633a5fab4b10168477e0e0f40d47a60203408f7b5f71a617ffbaced18a6d19da971f8a5599850f8938ac9138faa00df37dfec6e8dc6df29e86282b45516e849a289686825bd871a1369f29b9ea151808a3dc4e4f19592cde4935106e32d32359c1a5262b9496c177062b501b8ff8a65dfe86d3b7265b64f8f990e3745065e3c05b5fc74bcb4ddbec411bf8f448f1bc94d440653f56d9ef32dd00116708d8ee6cf18b48664f42da30d4f00c090801ffe9f6a9194b50a1f7096debea980a194af38aa03faa14f80795c31f85e3f6ce318dda4206285b633eed24236ef204eb0815416fc557b39ac66f713f7485ef88bfd35f45cb673c5e1bca125199ba0df7d4c9ec85f255feb15755cd2e510d40c5647780284f45b5e9be7a53e50185e11cb323197084968c6f1808e75a552f909d207bc3da8cf5507d85ceb1a641c6cf5a3806dd9ffbedaccd1dfd2cb864747e2a9c767220509e5c00f487b9a7fad1a1a9967ee27908226d52d4065ec7017b590a890306f7c7c404455798e44bff4b4604173261e6bafd066ad3174e28df1786e9eef8f0f8eb63d121b20780c4f0835892d75001e3c395e8d6d637efbb77805fdcdc440317de84c87497107bec071d9c0f219da2053467e686ed13c85579397c65239dee52d9d149cc (by decide +kernel) n (by omega) (by omega) (by omega)
      exact odds 850 434 1043707 339 0x5b4a87ef78741078349484076742938c86a584d8124cc836f229875bb22c855de489030a72944a36f0234685c6d610b1a78f8c870eb5817039f3a5fd77cfdd2d063e3513837e3412fd78a17295191f0a97809a1fd7bc63cb1199cd4edc5d9a4d55d8ab421c7c344b041f59f647174c340ef4a85aad54e97c66d64f4580bc5458c242cc2ce6a7b405dae3e8d4ae7743b88b3d01e8c0c575d75941db19fc20736a7a80494eec046f6134a0c71a17311d5e654326fea56ca8f5aeb583b0a112b8eb2328e97bbe3e9a2726d56af66f085f0a679819b88c25fa2e69870f2aed720294716eb78b7b687c2d4e6b32531e964d4f9949f28f22c34b14635b45fca84451278db378b494cdefd8aa78e4c1a0df338bcf86ba420f6668393391c0a0480871ea114e78d63797acc026a9859b2fdfd1e35cf314d0b0b5c24f01e393cb3600100d1db1dd8b933f66fa60b685804cad36aa6617d0a07d7bae7c9141b2a02825458dc4a1242f4c83451403dd0702ce7b7940f15a97e6471587151e1a8d74145e6e64429cb315289bd4736c1a6a66fe665cdf698e2658b509d7a68f13bde84404ac69b79bc02e1020766a8ccd1ed482e33b915192b6f455a8b6fd29a7240bc68b610f4ad776a389023f51e8d3ffc0d3a2c973e9302f1cea9ff96acf38c85578297898e9e37a6bd296d24c37340fbc7f16c24fabf2f41693bd586a96bfcea5589b22bc9036943b0227adbbf6a4fa5c7f1fe7a07440f137f2ea756b1085ca333d4fb68c7c0f848fc4be5fb1449a168be32b2f4e8a9c74f970d6f6fc29351be914710cabb426423910fee1fb0e97f1bd0cee76519aa5bed9d7c18c70d17807a891464a275b7310fc66081c3a6adaa32ea765c9c0c273ef8eda25a70010b36c127b18a7872a0b4e3f36f5d002eb48b0952bd66d06a50b5653b2a77c68554a1aca09d2aa2a59c6fb47eb517f039de420aae80ccd30c8f9b0d1c7a9a5c30e08fc4928bb913b6cdd8a60a0ac96dbed79197b2405af8ab14d93652848d190b395c52e6f558de1693da7a529a6fab5d8544328548118cad294b06df7f21a4647c2abc27c412bb4444e56955c141542c53302999fa89cbc82c5b5e029b362cb273207dbe6bf6d38206b2317327028c8f83a7d4a2d4e65031621676bbbc60b0193aff81a4393eb3e1b242e62a8ba2de7240e1d0d8f93aacef109a7f40deab47408069b6a2ccba2cc0f1a0b23a43e06daf32abe0befde3a240f5ac068128bf8ba268efddc36b7d0c7ea2f1afd67e23a2693b34b2375c917fc9d877e2c384be2f9eda806914ae0ed3b69f7b190052dd73f989c1b3c857a7eb3e4222445eacf2281274ad1aa8473aa5a7a2a66fea857929b21456fb974599019ac3609bfb361da6bea3b12738e5cf625920ef0770f625cff794b61411839100dc7926a10f54db2dcb73 (by decide +kernel) n (by omega) (by omega) (by omega)
    by_cases h339 : n < 1080319
    ·
      exact odds 856 432 1062013 339 0x9ac682a9d06d642df06046e8751eac5d2c86e78afe90640916aa586f5126817e74e1a5ee690c1d9d2dbf365ef4763495c17bbe5e2d43549b173976eb8995d0fdcd0603e5b2f8f3d79a51dcf177a64e02e4dad2342442d9baa2738f94c6118e30d3e1059e8c67f48d737452e41044f16dd6993d9f3ebad23c41f08645c42df4e871159110637e14a29daa56f52366f80ea7be89fe63fbb4bca39fd5de761ba8d10b9bea404ebea982929392a3f66e66f35c783691700cde022184dbae53fb88e27f18579794f6d9a248f736ce971b21b8d733ce170cee35c4b5d7a3abc80b354a5d335dc671f7f21d1eac5b4f49bfbdda5c60e10b78830112fffc5f4c90c45ffa3b8f88a0e07c17f8c4ebec01549247c8680b808c4a60d848eacbe6fb389f6898d8ada3c10895ff63d7638651b2c178f8ed9d2ba957b12566888f9953d90b0aaeca36283884c19b2a24933628228c2a1691b4800dfa12bb47167688d6b2f23abf4783cc36d1f24e8b167a9d6b57a314f8a39d11dfc49f9bae9ca9dcce04de1b1ebb9c1aa56da8c4e0c5be28c9cf250ba6376fb0d98928b62316413a8221d093b56502d49a3467fc4e3d01e7a3248029421b8ae9b2d232dc9df2d7f2a6f590402341ed5ed2b47a521fb07e3f72c42b5a802f0fb64f1b771328479d8927a1c092dc463e9aaa576f5a2b1195dfa64e4d3552d3eee1d4d7c2880745e78a7ed73a9f94d4d5b40ac0d3783326c8cfc7ee0937addb01109d3e2d48aa4567b173d67ff49483b7ee34e0bf726589b597baf3bd55919df554dfcc02ff10ff421bd4a894c07d276ffe8991a4d82a85db59c0819543017615c65545758bd1a890fe35225e6f7f0d55a0aabf2c24e32ae2d90aa97699c94bb72c6fc135ed94d6fac3c13c6e3781d0182f8952c47a2fc51af17d549d8393d4367735e2c3d86b8eab894fab6dcbf37444633ab826dba5a1a07293b128ac81a6190810388044ef279f57e74bab7307719adeee20d234fdf185b4591488719c984231e704519898cfddf08342cc5ce4c4838f74ef72ee4de968d6d7564420e77a9c7c318de945d9b13ceb1d40e85d4482d1de73d169583f3d55508511c84d6d77ba287a3a674bb3333e14523e1d60498bb8dc105616c06a4e8b8bb0d633d05b032c218da997200517f4272fc0c51f65621124107d22a9ff50a35a9ea031e4d56328dff93a45a14df5438e5e0e76aaca9112d17df5615afbce257ce6199651e0e9b0a53c9341e9bde8fda011468d2ec550239618ecfe39e236eedd6e541048429575ad77cd54b37262cefb73ba58c703d0c824e9d960619b59cfa66d096ecdf99874161219ff0e512f5ca8484bc7aefab16b4132900e805c4c08308c6dbb27ecd9ac2694066ded0fd853de181c1d8babbe4083a66097bbb1a9eb85fea9f5c917788b4677ea3c9c18e08 (by decide +kernel) n (by omega) (by omega) (by omega)
    exact odds 864 434 1080319 339 0xf509be035a5fd3c47ef8cafb16749f299c86f31505d42ae31c5ba033cf3188d125e926566839e014fef649b7eaf9b7dbdbeb37941733f66895cbffddaf13e84993d5f093243c52ac310088cc4b10609d2a3c0bf5729471344543a6326d740fb87be8a885eeb6b6bc49f7c58872bfdfee05adc5b3f168c5eef4afb9bed06643b558b0ddad8162ba7c273b8fafbb326d7d3f43f6b9908f72c3e539f1dcc2622c74913bf78a3fb6ccea254eba885ef2433508040a0455f0b9ee3c80f3c9392d58b75e94456ea006ab9aef08d4c1b1f2e2e4a1cb77823d3d78da8398aacb9e147f48682bf0df6f20c9faa75469db153f954774ecb2c75cbf7613bd63ea18417c60d8469cd0ac9de44efe85d438968eac0d03ebee045999c5459603f9ea74775ca795862e10e50939295a21d43009d7b3043459bd4fa15b162135a97994f6f5b7089e49958026a7687227e60ff167e9258ff7badec94abee31ec3d4bf147ac782fc266e4e9c106fb234905e0542b6f109d0a62069449e18ce79f60d2a2591101612a26d68665a77dad67c959b689aab862db154cb2479deb241d63caca028e332e2f86605b1032e21c566024176bbac0ee48530f82ecfc40afb49bbcbb3398921ae12fd4c1178e01b4b83d0e2c3874abf3965cf7ae685921764bbd5b789ba441d0e71ae70b0bf5221de01b66a6650c87f59a63346d7f0075f7c6c431f27a1de88768e012bcd27c543fee18318e9f8fe13d7fc0a3e230c162cb1d4d9d207d3eb209eb505a55d501b588f8fa6c3e45f67fcc90fbfd18a90a60ee78ed7d09b8d2657c0aff2652b82d0ca266a25476e9941032b2df85147bc9c1b61ce4ee5532c62e82cb85b57123536ddb21ad8ce566e68aa18559fe9282c41d4bb0f8d9998c51fa500dd83c3975e0cd266e70bcf35af68e093b3a7d58371a7080080c22c1902e24ad275b5a9ca4583907fcbceb532b35cd42071a9d86e6ddbc0610f239e468fde1e14187fc200d39f8034524d9da72b7146246ca27b3975a46abf6fbe6233680462ccbbe0628d091b68156737e7a5894eba827f594c2864bb4e1e93065063cd5b20e3f3d81e5576e62aa81cf452bea03ac8147f4c4a07f0ac60f6f8f3099ba1d77c70168b8cb8f08e0cc68b7be6fe264b0b72e3b275a6917dcbbd52c89fe5ea8787042f62805bca1c047094bb32c5f87f276be1fda44446f64583e954f0f912be4f0aba913e90099260e2304fe3521d1cf927f2c23dbd9d5c676de3dff5a2b014df7b1fcaa9a26aced730bdb3626169a7d964911a6862e8da93729570ccae602041f45899c1592c80fee8390605229ea7e64b1f1831e453bc0b8edcd969efd0e9d5145d6534122f1fc97000a6241c9d871edc45e9ec0b3cb18fa5fc58f7c8b3a219c1c8e5cfabfdb54e23e130158e9bc54689ae189b1677138b73863956 (by decide +kernel) n (by omega) (by omega) (by omega)
  by_cases h678 : n < 1135237
  ·
    by_cases h339 : n < 1116931
    ·
      exact odds 872 443 1098625 339 0x1163bf6fa896b44069d595556a8fbe9b86b2e0db7a24870d57a7e193837cc33212d78c0051141a0d25e029c09af9d06f7d9bab5fdbe8f33b203e3d511ffee0222821c5d11060981789126f487e8e231e1057ec0e1a23ad10ffaed675f17ceb862260b98af735b2020610ca75a7f82a5eb874c2e0ff6480a031bb0d91fa3cd543dad03d0d5966593c6f9c56155c8641ba96b4e5dd32511d1fb021176ba91815cd84f877fbeaf1ca61eaf21fa017c561a8c8027fb446574e7ef33b9d2f77fda9b20072f4a6b229555b0eb5d33297a6cbf963df94649bf1a0d0d18033a5d2ffb4ca3e273cd71241b3dd4094ad4c97a097efa9b8285ffcb62452503c26908561b71fa4111a4cb82ca5a413842d59560ed6c7ee93d3475efdf5fe91d72cc802b7c6089093589b68fd4f2d81b324275681335e55b54491cd5733850e055d26979579bd682f50daed70321c43d86a63f6faad197eb3ee660c07e039281bf9cbc5496692c5f7937764192c2947d442c4f46b9fde28a8483c237c0a4525a11c4fe616a57a548f19aba78340118248e257820ee25fcd55fb1899201fda0922bb4668c3f9678c59098bbaa44f1078aeb7f5261545a91c8a5df7e56c04811c332615134b55ffb4fe0f5722143638883257a8bb33535f5f399c856b3fca6053453bafd035ede31a6aa1700885687a7e30d9ebac620be94213364a5fa1b82c64ef06ecfd388fd8e2f5cd5942c8c0415bd47480960e11fd7bb4afdbbaf090d1c631ab7f4496bce11f294596f668547d864998cd3c1fe471d9a4be4316d7dce332a2ac79ccac83e3e68c587ec9797226e687f29b1255fb050ff748c99516c91b429995425efb51f9cfce8b02ed41eddc186110abfe10d9799206ce6fd178e762cf77fc6b0484596c536ac584bb15fcc461479c3899b1a71a032c19ec826457dc77f06841e4bf63005d95d6f4a637f9f725aea23c5f77feaedc415a432151051ae2b12f31e9797fb9871c4c5f423b689ea360849d860217d63cfc18b6cd3769301e01f2bb3ce0a1f9c7cbe42b6382788400cad4cd0d21c3a01780da5eabd4a76117cc4e942b90307cd8a1fe01db3ce724ea39723e8cd442332f476fef3490c2a71593eb6e9199170a2508cd6dd0dd95a947e6b6e900105f167656912f819a26a3436bc53645274057317f19299ccc5fd3bf5cdc6c76dbcf0e35ddf8d384995d7751cb0a2b95e6b8823568bd705c1986c2780b8bfd217f096f993e8e1131520aa014c70ac2f0f2514aa06190a07cf9fd55e562a961034697ecd14f1f38dafa4689234b0dc973574a25240ab460bb90591dd256631c1ccc8105280331993c8ab4e028d29b75b23479f53b5b5bc8b8e7e1c78e42ae2cf482603c1bd301aebaacf59d7b0069451f22fe04197ac5eadf79c062a734f8906aeb160ba19825b400e4f31a784afe7b6 (by decide +kernel) n (by omega) (by omega) (by omega)
    exact odds 877 451 1116931 339 0x13642bed4a4b1febc0043638bef6bb92f3b3dbcf42fc113ac169e18caf38e4263749ebe122a24b2e0d72c887d5dae37c0e1fef4fe7db9d1c75b9a146d3b7ef3c7846e95abe09f82ca587db69363c8aaf023ff931f500ea5c8f075c6a05929e103ab86391a927fe5d9c1b848b67655a68589fcc924ef37321c42968933a260bebc166f9ebcba1457e89c6fd8422ede883e12090641b8d43e525eae68005c6223a1c7dd40d9dc0defad8f3e6aeb41a1ea95416f1143868a0e0d711419213c014773bf7fd3964f548f59040cf0cc66dfabb6d41fd448cb48b8c66b2dfe75ec9dfe12a7b360455f5f34de76af05d1ccde3e70244bb093760fca4586a04d8b42cfa45f68cc4477afe80971a5363ed421617f21ddfe1c17c1beac98279e05f4677b3625cf3de0ea7621d8c9e8cface9015196c59643b59040e18224912f8ee1f7da6de216fcc74bef635cedab2761e7b05a877b58f4ba6bcb28f4a52c1bc668d8f321ac90867da992f7216bd23eb9501a7b5d8dfa08653cb374faa4294747e70baa700c03a4e10425ac23e474b7c361577363136506d2c5746492652f643e415439a28e0bd1578e10222913086e6657210cebe3e3b8e39c25c89fa50ca67f4d7cf52ca47db30bdb5bf4ce73fa53bb42f797a28f913dea74c8ef547566cb7fbb2450d1839b44d817c0449b70575daaa90dd398c342c80bebfab45411370d58351fb6bfdd7ab8e0586658a94b28d5833c3e1a31b5315ff7cdddf66d36685407783e5d44bf8dbe4250e1c0019fef4b46af089f79faeb43743c03619484b85de47c726b99cae611d917a3f6a8ff28fc39478a8e5e98a461a7066373ccbee746058e3cbb87405149ad573c2eb2b49b4a81ead0ea1a76f3f4a3b0a794064729a81627b1116054f3c8bb6703dac58768e6ee2b68cbcdec1a61914eac0e2cd518d8bd523e513f3af6da4d35c56a3585bd07458ca7b122e1617b314949f103ede6d8488313cb37892fc56295063977a2e6df7352cc6f6f50e38ea51f0213746ae1bed6540ab3f138d9c228ae3748de41fd674d4a6c642f5ce4ead2292056974639b5b31e2e64d1161561a968d720117fff303cc41276fcaee2bcb2ad6e955d044eb3e732c22520a2c6adf2b6413da8fe4fa2be37146b3cb168f1734eeec06ae9410c05dc0c147cac13285a3a8c6f53bd959f6c4c57b93710e5e4f03da3f2b9afdd5d4cc382d93bdca2f132b254fcc864b54f1e2dd37d273732f5e1ef9dc1ae4b191ffee41c2ae9182b5a74b2def4032b5480e709f92e883f171c37a7164d5a72094b59ec0c44efa1d8ee86766f1139bf8e3eeb8cf9d239ede965e6b20a98a58e08d6e47110ee51f3a05844350c9a6521ecf0d53d0ac3971b9ea44734e8b8af2be85bdc513c554f0e0d7557f18c5f69a126be1db296571d7c099adaff9228d4ab967c4f4f9c8 (by decide +kernel) n (by omega) (by omega) (by omega)
  by_cases h339 : n < 1153543
  ·
    exact odds 885 450 1135237 339 0x9dc8e8eb89bbdbbb477cfa51ce85e2f563f0794b2f423d3ee19a0ceb8e5be04cde8dfa6a8a6facdbc66a10820cc4372ec91f1910bd2cd0b6613dbda55e618d9ecdba612324ae8ca5915bc3fa54b854801f19b5e103626c733b41b38c01a737f313ee282051775e8fccd9fbe79f98f768bcce1650317add289d2bfac8679fa776074c7ac8ba0296f76f02f6215ec4d3eb969aa1e5f9e97c6a77546eab7968ca13b2c5ec6a601c6125f9567518ab6fda0b1c8ec9ff1ded31db6e425bf04f909ab8d7931893cc95597ccecf14bee7f362f111f75332bcd468014d101854852c9279ebb83a15185eba35fec25082f536c103945e1dac602c3484c6e48749eef18b7323c698436eecc742109bee5f12f75211f0cbb76d5838edfc6fc9c14a0313f8e2e5459d93af0eb48601868cf947870f3313ffe57982026c9d1a447de6d841655c9ff700b9e86eb88cd7e1f6b12089c39b97a530d4de54cef408e7ef21af079037e1f184aa424fe9aeeac38bbc83bf65d2e21d4a951130e168109b2c08542a3c3c5493ef7e7413590ac98656ab81ede136bc39933134a1ab5b40286e23ed36061e7966f23fd8c8c575b3c48848fea2d463917bb09166ee849e1dd71bf925e4f0049947d8bd44ca01838ae35cfa28e3530e17a1b9ddd2cd3d15874d164003a446720199600f65d00011f41ec0a8d83e65738e14b599642b141ee970d826f5822f68950c41facc9968906cc26f70a7cd79e80d047e001439e37170c57ebd83cb070599ea983a8e35fb7134970c461ddfecb692468529ac643f30cd696a38e8d5c8fc9ad9dfe1386ec147b5017d5b8b956ca7b6549c62f6c174dbf3edfc7a6a18f29111243fc4ce3536c577f457efa86d304a0fb610fe4c51de8a1ecfad61ec638ad4e8b6046e8098373fe369e764b67726838fcf36bc20bdda3a0baf91f1404bdd9706e957d1183734fd247104bbfa5c2efc6a3e27ce6a16745a0390fe76b2d8673cd0e983a13f183297bce2e07b247a95cfdd162bb3f5cbc6302e35f899023e3d61f1b99ae0b875b3f8d36cdaef808b8395677a1c8827588f84d749492e54bf7d70bd145da9bc1448eee6c58804b959a9887babe5413d655e6d454fdfcba9080333d648e7c3277f0accf807841840c2b516dbe483e4bb4e3c054635a01bc4dc211bc89ee027fd5a1777006b520e6a0c34342030103c4a22509061b3bc330229e0ace37a16f866b0068371bdc6aaa72d62612f41244ff325c8f07e2a4899ef95c06c602e06fc17ab6c1267ba3feaa5c8fd9f1385a3a65819f75c9c0c68f81fd04d3379be4032da42cb39fc49b4e0cd092b7e93868d81b1647b92e119319fdc278edeb73b55e39023c31d382ffe12396307a52becdb2ceb5effbc6934ecd207341e501e3d8720a6a9753b22c713a2b03d7c9b1d442e83c593dba1230ed4341e8 (by decide +kernel) n (by omega) (by omega) (by omega)
  exact odds 892 454 1153543 340 0x129a0892101e2c0ac3091db10e30c5bce78541b292a13c2b65b6961a9ce210dab9ef7d1a0b83581c53967f765898e8bee7dac67731c7afed0c1cb3b10c7479f4803df49a5f54ebb0f138b2b3c5ec07689d60dcb833cbed89e47bd230246335be3acb3a6d1ce4b648caa0819435e7cffdb436457922ffd8da34eef160ea4c9496a00ab6ae404f9d52d2533c2f460ebb419412669b420c2d543b837e85d54760c32bdd447d0258ea95354b24ed75ebc15ffa699d1487cb10e03a3cc0d678f83bb1f62cc19eb079d6d2fdab62e950033f59bee8b5bb86118c6714cdbdaa6461aa0226082371cac1ac39dd7f33a270639f8475cb2d8f89fbc9dde467974b242954bb9ea3a93f32257e6e6a061b299a183b83ecc8f70441251f62892a1d64d7eec43505ef52fed13fbbf948c0ab789126291e7bc1267468cb0836a42c121c27eeba55058092823548957142f861b4c3ca5fa3d579fdfa19cb04ad939e60be7d0353ab49df497c67afbb3687041b34c94742e6656da52c753ae78dbd8f99db3eb5797402c06f5ca7b298c2801a1f9c5d46a96816b3e88fcbc3a8c08bd91c2541d99f5ef8c1c6a49f8217fc66cf2a589c0f89252da043c3bc4c482e1f18157c7bc2da10b6f42a0de04b908e12e30b31ed95a6c15cbf1f255aa740920819d2645e35b6dd38d1468bcfaf481e8b12be40bfc2c10be6f773717a85c09986dd47363f9d5e9f30761b2fc7bca41f081d7a0f9882af3d77bea3a22ff715d7d95f6a82e65caf82355385cfa99bd0bc22e76d5e4d8f7d3b67c83c4643747d8e9d566d638c05f641d5cd234f459cd49c41bc0b6e1aa2837d9ac882c1a987fe0945a44f73e54fb3791a351ce33d7e0ed3e75e989f0181e22a44a052ea402631352145b5140e7c20aac0cafbe211e1dae84df3161079cf49e13226a1f6c116125f26744159d07539c89399f1073d62c75c2687a4342407f88cee8c6a759b24404cdd739335f7f8916d61b4525c46fa0ae48e3fa5df810a10b1b0e803b6e276b823aee50d9d39fcbb6a4f457989f8405d948573bb50a5f3712ed6488415eb0f5501f08ded0d6ebd1ee9a0a943f72cefb21b0cd780d3c5c08b210aa24e407e2f92f1a8d8c0f251947e2ffdaf7a475ffe77471f9fa6dbac3a2e2a9017cb208a3506d0738a262ffdde8c40849aaa9d77a3652f6f93d53cf848de5181bc1201879753ec5ff015ff3c8bbcc64e49d7716b678e5aa7deec98c5a32a3ebc1f9bdf0f4cef7cb7ce2608fa2b6e476f247e5d8b86fd6f3d145e008fc1e3dfbb10025c561cb18c49cf269ad12f8eab7a746ff9fa34d9f87df01fc2fad9a4537592477cbf4d64d537bcf1447a0ea0c52116c1ea039a02ed4a7d7625a9f7700559006510a7feb5a22354c583f017ba50d2c39917b7ede51deb07686f398aa1f4988e3f444225b8c245f36b82ffade1e59349a (by decide +kernel) n (by omega) (by omega) (by omega)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
theorem ev2 (n : ℕ) (hl : 2 ≤ n) (hu : n < 4096) (hd : 2 ∣ n-2) : Sol n := by
  by_cases h1023 : n < 2048
  ·
    by_cases h511 : n < 1024
    ·
      by_cases h255 : n < 512
      ·
        exact evens 2 2 255 0x404011620b01134090514404001640300164070315405041540e0a0a407021540701154060315406061440a0413405031540403154080414406011520905114050215408021440402154050115405001540a061240401154030115404001540604144030015409091140504144040414406031420b03114060613406021440503144070513404031420c0410405021420903114050114404021440302144050513404011440400144030114209090d4030014402001440504134090511404041340606124070512405031340a020d40a020c40403134030313406051240808104040213209050f40302134060412407061140301134020113406021240200134070511406061140404124050312407031140502124080410404031220b010f4030312404021240401124050511403021240202124030112409030b4020112402001240100124050311404041100c040c4060510209010f4040311406041040402114030311405051020a020e403021140301114020211406000e4020111401011140100114040410406040f20d050940403104040210407020c405050f4030310406060e4030210405030f404000f40202104020110407030b40101104000010404030f207030d403000f404000e405040e403030f403020f406020a402000f4070509402020f404040e401000f401010f400000f404000c403010e205010d403030e402000e404020d209030b402010e402020e401000e403010d401010e400000e403020d403030d404030c404040c402010d207030b402020d402000c403020c401010d400000d204000c402010c4030109401000c402020c4020009403030b401010c400000c401000b205010b402020b2060608401000a401010b400000b402020a20604092070309401010a400000a2070209401010940000094000008204010a20503092040309204000a203000a0070307205020920404082040209205010920500092060208204010920301092040009004000820300092070305205010820402082030208205030720401082040008203010820303072030008202000820402070050305203020700404042040306203010720201072040206202000720503032030206202020620301062030305202010620200062010006203010520202050000004202010520101052010005202020420201040030103201010420000042010003201010320000032000002001000200101010000001 (by decide +kernel) n (by omega) (by omega) (by omega)
      exact evens 2 512 256 0x604031f603011f604041f606041e602001f60d0b13603021f606061e607041d603031f602011f608021a601001f607051d602021f4100c18605041e601011f600001f604021e607011a609071b604001d608081c604031e609091b605021d604041e606051d6070119603021e40c041c604011d605031d603031e608041a601001e409011d605041d602021e604021d605051d601011e600001e605021c603011d604031d408041c602001d607051b604041d606061c603021d40d0d17603001c606021a602011d603031d601001d604021c606041b40b051b602021d4100818603011c601011d600001d602001c6070419605031b606061b604041c603021c6050119607071a606041a602011c6070519603031c408001c604011a605051b606051a602021c604031b6090713601011c600001c60604196070719604041b604021a605041a407031b602011b4140c0c601001b603031b605051a602001a604031a409011b602021b60400146040219601011b600001b604041a60605186030119602011a40c0818601001a6050519603031a6060618604011660503176050418602021a603021940b0519601011a600001a60201194130b0d6010019408081860504176030319409011a60402166030218605031360202196040418602011860101196000019602001660402136030115603031840c041860403166030113604041760202186010017409031960101186000018409061860303176020116604041660100164070319602021740c0c1460201156010117600001740a0418602011440d091560100146020216601001360303156010116600001640601194050119602021540804184060019601011560000156020214409021840b03176010114600001440806176010113600001360000124060318409051740801184080018407021820d01154080517406021840502184070517407001840a0616406011840903174050118406001840902174090117405001840400184060417209011540908154080616408021740703174080117406061640603174050317407021740c061440805164070117406021740c04144050217213090b4060117408041640600174050117404011720c0014405001740f090d404001740604164050416409051540703164080814407061520b0313406031640a0614405031640903154090215406021640a05144070515405021640402164060515405051540501160000010 (by decide +kernel) n (by omega) (by omega) (by omega)
    by_cases h256 : n < 1536
    ·
      exact evens 2 1024 256 0x6080526603012760201276080426602002760d0b2360a072560606266070526611051d609082560c0624607042660f0d21606052640c002460b092460907256050526606042660c0b2360d0723606032660602266050426609052560807256040426605032660f0921605022641c0c146040326607072560303266040226604012641303216030226602022660301266130b176020126602002660100266070525606062541404206070425607032560e0a2160e0e206060525611071b60a0a23608082460604256050525606032560c0a2260e0d206130d1560504254100820609002360503256040425608062460a08236110717604032560804246040225603032560a062360e0a2060302256030125602022540c0820602012560101256010025606062460b0822609072360b072260a0a226060524609052360808236060424606032440f032160505244140c1c608072360b0b21605042460a0822605032440d091f6080523604042460b0a2160707236040324604022460b022060b0921603032441004206030224607052360704236020224602012460d0b1f6010124600002460a0120609012160605236080822606042340d012160b0b2041000206080722605052360a07216080622605042360503236040023412061e60b0920609092160404236060022604032360b011d603002340c042060705226030323603022360a0a20602002360d031760202236060622601002360101236000023606042260a07206070121605012240c0c1c608062160b091f60505226040022605042240d051f609092060a021e60401226070721609082060404226040322607052160a0a1f40c0020603012260d0519603032260200226070120609031f602012260202226010022605012160101226000022607022060b051d60502214080020608021f6050521605042160a021c6040121609071f607072060a0a1e6040221607011f6040421606022060b0a1d6030121608041f410081c6030221603032160501206060620602012160d07176020221604002060502206010121600002160a041c6050320409011f60505200140c14605001f607071f60300206040220608021d40f031d604032060404206030120605011f60b041760200206030220607011d603032040c081c6020120609091d60100206020220607041e605031f60101206000020605041f605051f603001f6080016604021f60b0515606031e0101010 (by decide +kernel) n (by omega) (by omega) (by omega)
    exact evens 2 1536 256 0x607052c60d052b609042c60a022c60a012c60d032b60f062a608042c609032c60b072b607042c606042c609022c6131125608032c410042860a072b6130927607032c608022c606032c609072b608012c608002c607022c607072b60a062b606022c605022c60f0929607002c4140c24606012c60b032b605012c606002c608062b4150127605002c604002c60a042b609052b609092a6100a2860a032b60f0529608052b4100c24609042b607052b606052b60a082a60e0829609032b608042b6100828609022b609012b607042b608082a606042b6130d2560a072a4100028608022b607032b608012b6140220606032b605032b607022b60a062a608072a607012b606022b60e0a28605022b60b0929606012b40c0028606002b605012b604012b608062a605002b6191317604002b606062a60b08296090929610082760e0828608052a617091960b0b2801c0c1c607052a60b0729606052a608042a60e05284130f21609082960e0e26607042a60f09276080829606042a605042a60b0529607032a414082460b04296090729606032a60a0a28605032a60d0b276080729606022a60a05296070729605022a604022a60a042940f0b23605012a4101020604012a609052960b0828604002a603002a4170523606062960c042860805296090329609022960a082860c0a276070529608042941008246060529605052960803296100e24607042960d072760b0428608082860604296070329605042960a0628607022960701296060329414042460a05286050329604032960a042860601294110325605022960e062660402296050129605002960806286040129603012960400294140024603002960909276080528606062860a08276110b2360b06276080428607052860b0527608032860802286060528613051d6050528418082060e092560d0b256070328606042860702286090727605042860404286060328613051b60d0a256060228605032861305196040328410042460502286070727605012860402286030228609032760401286040028603012860b0b256030028602002860b052660f0121606062740c04246080327607052760a072660e082460908264110523606052760a06266100b22605052760702276080826606042760b092560a0a254100024605042760d0d236040427610021e60807266050327609052660e0e226040327603032760707266080626604022760b052560302270100020 (by decide +kernel) n (by omega) (by omega) (by omega)
  by_cases h512 : n < 3072
  ·
    by_cases h256 : n < 2560
    ·
      exact evens 2 2048 256 0x804032f60b0331806032d806022c805032e805052f803022f6120a2e80a082b807052d802012f804022e801002f80b0b2b804042f804002c803012e611052f809082c802002e805042e803032f808082d806062e807062d809072b802022f80a082a804032e801012f800002f414042c807052c60b092f805052e8060024806052d807072d802012e806022a801002e803012d803002c804042e802002d8070329805042d808082c807062c60f052f803032e804002a805032c809092b804032d802022e808072b60f032f801012e800002e803022d805052d807072c4181820802012d60b072f801002d802002c80704298070327804042d60a0a2e807052a805032b809092a806062c808072a803032d804032c8040028804022b60f0b2d802022d806042a803022c801012d800002d8060226802012c8070529801002c808082a805042b80909298080729804042c8030029609052f806062b804022a804032b8050125803032c8060222803012a60b032f803022b802022c8070629805052b801012c800002c801002b60b012f8060326806042880402298070527804042b806062a804032a8030129803002760c062e8020029803032b803022a80808288060427609012f802022b8040228801002a801012b800002b60a062e806052880503278060629804042a803002560b092d807072841810248030229609092d803032a60c022e802012980505298010029802022a80200278070521801012a800002a60b082d8070727804042941c0c24803022860d0d2b8060526802002680201288030329805052860a022e804032780301258020229804022480504268010129800002980404288030124609072d8020127802002480100278050527803032880606268020023803012180302268020228802002160b052d8010128800002880100266130b298050526606002e80302258030327804032460c082c8020125609052d8020227804042680302248010127800002741c0824802012460b0b2b803032660a082c60d0a2b6150b27804042580202268010023609032d80101268000026801002280303258010021804042460a072c607032d80202256141026608022d8010125800002560c042c607022d6110b29606022d802022460b052c803032380101248000024606012d605012d8020223608062c606002d80101238000023802022260b022c609092b8010122800002260d062b801012180000218000020 (by decide +kernel) n (by omega) (by omega) (by omega)
    exact evens 2 2560 256 0x803013660f03358050536802003680403368050135808083560c083480a0934807053580302368040436809063480f092f80201368080434801003660d0335803033680c08328060435807073580a06338020236804013580f05298010136800003680605358050335809093441c0c2c80a073360d013580606358080634804023580905338050435610043480a08338030135808073480c0c3280200358050535804033580808348070534609013580a0a338080232803023580d0d31804043580a06328020135809073380100358060434805003380303358070734808003080908336110d318020235806003280605348010135800003560c0434808063380d03278070433806063480d0b308050133805043480c0830803013460d0d318040033802003480603338070533805053480a0a3280a032f80b093180c093080a002a803023480b052f80706338040434802013460f0533801003480c0a30809083280707338030334806023280d04278050333806053380202348070432613093180101348000034804023360d05338060633804003280504338030133806033280e0e2e8020033809032f80a0a3180808328040333805053380502324100030808053160d0b3180302338060432804013280d092d80404336160e2e801003380b052d807073280a08308050332803033380605328080430809063060b03338020233804023280a093080101338000033806063280504328070531807033080200328090730809052f808083180c0424804033260b013380505328060230807063180b0b2f803023280a062e8030031609013380201328040432801003280707318090930804003080605316110531803033280e08248040231807032f80807308020232807053080301318010132800003280200318090127806022f8080830806002d60f0d2f804033180604308070630805053180300306120e2e803023180b092d804002f80c0a2c8020131809092f80404318080024806053060b073180b082c8040230808072f803033180c0b2c80a0a2e803013060f03318020231806063080a082d8010131800003180c0c2c806042f60d05318040330808062e80a072c807032d805053080e0a228030230805032f809092e60800328020130807072f80100308040430804022f6090531805022e80a082c809062c803012f803033080a062a805042f8070129806062f8020230803002e80d092380101308000030 (by decide +kernel) n (by omega) (by omega) (by omega)
  by_cases h256 : n < 3584
  ·
    exact evens 2 3072 256 0x806043b6170537806063b808023a805023b80f0335809053a614043880d0638805033b804013b80a0038805043b805053b803003b80c0438804023b60d033980f0e37808043a804033b803013b804043b8120632802003b80b0939803023b808083a808073a803033b802013b4140434801003b6110937802023b80c0638807043a801013b800003b806023a807053a80f0535807073a80a023880a09398110f35806033a80c0c388080239613073780c0b38806043a80b05388090539806053a806063a80a03388070139809063980c0236805033a809093980908398080038805043a6151133805053a804023a807023980d0d3780b0b3860c0438804033a80d0b3780d0536804043a80806398070339803023a8100834809033860f0737803033a80a0638801003a81109338060239802023a80a07388070539801013a800003a8070639807073980603394240c2c80c0b37611053780400398100a34806043980f0f35805023980e0232806053980f0d35806063980600388040139805033980909388080438803003960f0537805043980c063680402398050539808053880a0236806013880301398040339808063880200398150b298040439808083880302396110137807043880602388020139803033980100396120636807053880d0333802023980c0c3680706388010139800003980400388080337613133180902368060438805023880d093580b0736812062a806053880907378040138806063880503388090937803003880c043480b093661109358050438804023880700368070337805053880a0636803013880b053580403388020038808073780f0b3380808378040438803023860b013780d083480a083680201388070537803033880a0a36806033781309298070637802023880d06338070737801013880000388060437611073580702368080436809073680903358060537614083480908368050337806063780a0032808053680b0b35807033680c0834805043760f07358090435808063680d0833805053780a073580602368040337807013580a0233808083680a08358090535804043780c0c3480705366130b338020137804003680100378030337807063680e0a32807023580d0b338020237806043680d0c33801013780000378100c3080401366110135806053680a06348050336809093580500358060636809023380f0d3180c09338040236805043680f0f3180602358101030 (by decide +kernel) n (by omega) (by omega) (by omega)
  exact evens 2 3584 256 0x80c093e611013d80b0b3e80c083e808073f811113b807003f614043c808063f8130539808053f81610388120c3b807073f80a013e8100c3c80b093e60d013d807063f8100a3c806003f807053f807043f80a0a3e809003e8110f3b806063f812023880c023d80d0b3d806053f41c0c34806043f617033b809013e80a083e8151238805053f80a073e80a063e805043f805033f804003f808003e80f0a3c80f033b804043f80c003c804033f615053b803003f818062c809073e803033f803023f8120e3a802003f8131139802023f808083e801003f801013f800003f8100038808073e61311378100c3b808063e808053e80f0f3b80d0d3c61c04388130e3980b093d807073e806003e80b083d80b073d807063e8141038807053e615013b806013e8140e3880d0b3c809013d80c033c806063e805003e80f0139806053e806043e80a083d80f0b3b805013e80c0c3c813123860f053b805053e804003e805043e809093d80c0b3c80e023a804013e80d033b809083d804043e804033e809073d809063d80c083c803013e613013b803033e802003e80e0b3b8150935802013e802023e801003e807013d801013e800003e808063d80d0d3b81003388180828807023d60f033b80b083c80e043a80a033c807073d809013c612063a807063d807053d80d003980a0a3c80d0a3b80d093b806023d808003c80a093c6170d37806063d80a083c806053d805013d80c0c3b80e0e3a809033c80f0539805023d814123680c0b3b805053d805043d81c1424804013d60d013b809083c808023c804023d8151135804043d80e0a3a809003b803013d808033c8100638803023d803033d80d0239808083c802013d6130739802023d808063c807023c801013d800003d812023280d0c3a80f0d39807033c80c043a806013c80f0b39807073c8101038807063c6110739805003c806023c80c053a80f033780a093b6160e36806033c809033b805013c806063c806053c81111378100d38804003c805023c6190537807003b80c0a3a805033c809093b805053c80a023a809083b809073b803003c804023c808033b807013b804033c804043c803013c6110539808043b802003c803023c80d0d39803033c8120e36802013c8131135801003c802023c8131035807033b801013c800003c80c053960d0539807043b80c0238805003b807073b807063b80a0a3a809033a8190f2780a093a80a083a806033b805013b80c0c398100030 (by decide +kernel) n (by omega) (by omega) (by omega)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
theorem ev4100 (n : ℕ) (hl : 4100 ≤ n) (hu : n < 65536) (hd : 8 ∣ n-4100) : Sol n := by
  by_cases h3840 : n < 34820
  ·
    by_cases h1920 : n < 19460
    ·
      by_cases h960 : n < 11780
      ·
        by_cases h480 : n < 7940
        ·
          by_cases h240 : n < 6020
          ·
            exact evens 8 4100 240 0xa030147a0d0b43a0d0941a0f0d41a0707478151547a0b0b45a07014161d0b45811054ba050547a070545a0d0d43a09033fa030347a0b053da01014780f054ba07013fa030145a090541a090743a09033d80d054ba0707458110d49a070341a0b0941a070543a0d0b3fa050545a0b0535a09053fa050343a030345807034ba010145a090337a07033fa070139a0b0b418191145a070743a070541a0d093580b0b4980f09498130f47a050543a09073fa090941a030141a0303438150947a0101438090949a07053f80d0749a07074180f0f47a09073da05033fa0703398090749a050541a0d0b33a0b0b3da07053da030341a09073ba01014181f113fa07073f80903498131145a03013da09093d80f0b47a05053f80501496150145a05033ba03033fa070539a01013fa090733a09093b80f0747a05033980d0947a05053da030139a070533a050337a03033d8090947a01013da05033380d0347a030135a05053b8210935a0707398070747a03033b80b0347a01013b8090547a050539807054780903478090147a0303398070347a010139807014761303438050147a03033780d0b45a01013780f0745a03033580b0b45a01013580d0945a0101338130b4361b034180d074580b094580d0545619054180909458190f3f80b074561307418150f4180b05458090745615113d8070745811074380905456150541809034580705458050545611054180703458070145805034561503418050145803014581b153b61303418130b41813094180b0b4361d0b3d815113f80d074380d0543613093f80b09438150f3f80f0f41617073f80909438150b3f80b054361f0d3b813113f8090743815153d613073f8070743809034380f0b4161d033d807054380f094180505436170b3d8130b3f80503438030343611053f80301438110f3f80d094161f053b80b0b41815033b8110d3f619073d819153980b094180f0f3f613013f80b074180b05418090941611013f80f0d3f819032f8090741619013d80905418130d3d80707416150d3b80d0d3f80705418070341611073d805054180d0b3f80503416170b3b803034180301418010141615033d80b0b3f8150337819052d615013d80b093f81f152980b073f61f0d378130f3b80f0d3d809093f60f033d80f0b3d809073f809053f (by decide +kernel) n (by omega) (by omega) (shiftDvd hd 4100 (by decide) (by omega) (by decide))
          exact evens 8 6020 240 0xa0f0b55a090757a070357a0f0d55a090957a190b4ba050157a0f0151a07055780d0157a150f51a130951a070757a050357a151151a0b0555a030157a0d0353a050557a1f113da130b51a110f53a030357a1f1139a0101578190d53a0f0953a0b0955a0d0553a190f4ba0b0b55a13054da0f0b53a19073fa110951a131151a090755a0d0753a0f0f53a170949a0909558190953a090153a070555a0d0953a15134fa0b05538191151a070755a0d0b53a19154ba030155a0d0d53a090353a050555a0f0951a0d055180d0155a030355a13094da010155a11034ba090553a1b0d3da0b0b53a150b4ba0d0751a0f0d51a070353a090753a0f0f5180f0953a0501538130753a090953a0b0551a070553a190b3fa17174ba130d4da0d0b51a050353a070753a0f054da030153a150f4ba130f4da070151a05055380f0553a0f0b4fa0b0951a030353a0d074fa010153a130545a0b0b51a15134ba070351a0b014da090751a150b47a050151a170939a0f054b80b0153a090951a070551a110f4da0d0b4fa130f4b811114fa050351a0d034ba070751a030151a0f0b4da110b4ba0d074d80d0951a0505518170d4fa0f0347a0f0d4da030351a150f47a010151a0b054da0f0f4da09074fa05014fa130945a130f49a110f4ba09034da0f0141a09094f80d0551a0b074da07014da0f0b4ba05034fa0d0d4da1b1535a07074fa1d1b33a09054da0b094da0f0d4ba0d0347a05054fa0f0949a07034d80f0b4fa03034fa0f0545a01014fa09034ba0f0341a130d45a131147a0d0b4ba0b074ba07054da09094da191337a1313478130f4da05034d8170b4da09054ba03014da07074d80f0f4da0d094980b074fa07034ba110f47a05054da131145a0b0b4ba09074ba03034da070149a01014d815094da131345a0f0945a07054ba110b43a09094b815054da0d0d49a05034ba0d0947a0b0949a03014ba090347a07074b80d0b4da0f0f47811094da050149a0f0539a05054ba0d0b47a150f35a0b0545a03034ba0d033ba01014ba070549a090547a110f43a090949a0f0941a05034980d074da070347a030149a0f0f4580f034da070749a130d35a0d0b45a090747a0b0b47809054da050549a090343a09054580b034da030349809034da010149a0b0945a090947a050347a0f0f4380f0b4b (by decide +kernel) n (by omega) (by omega) (shiftDvd hd 6020 (by decide) (by omega) (by decide))
        by_cases h240 : n < 9860
        ·
          exact evens 8 7940 240 0xa050563a050363a15115fa0f0d61a030363a150f5fa010163a0f0961a19115d81b015fa13135fa1f1559a0d0d61a211b57a1f0b57a231d55a0d0b61a211757a0d0961a0b0161a130f5fa11035fa130d5f81b0b5da0b0b6181d095da15055da0b0961a0b0761a210b53a0901618191759a1f1d57a110f5fa090961a1b0959a090761a110b5fa0f035fa070161a15135d819095da070761a070561a0f0f5fa19135ba050161a13055da050561a15035ba0f0b5fa030161a030361a0d035fa010161a1f0141a1b1759817075da0d0d5fa13115da0b015fa0d0b5fa0d095fa130d5da17135ba2d233ba0b035fa0f015da190557a15075ba0b0b5fa1f0951a0b095f817035da1b0b57a1f1955a110f5da09035fa110d5da2b1d3da09095fa09075fa07015fa0f055da0d015da150f5ba07035fa170959a07075f8210b59a05015fa0f0d5da0f0b5da05035fa05055f8151159a03015fa1d0b53a03035fa0b015da01015fa190b57a0d0d5da171159a0d0b5d813095ba0b035da1b0551a191957a11075ba150959a0b055da09015da191757a0b0b5da0b095da151559a110f5ba09035da1f1151a0f055b8190d59a09055da07015da09095da210b47a0f075ba1b1555a07035da0d035ba0f0f5ba07055da07075da150757a130357a0f0159a05035d81b1157a05055da03015da130f59a0d075ba03035da1b054da01015da0d0b5ba0f0359a170955a191755a150b57a0b055ba271939a1b1b5381d0d57a0b075ba0f0559a0b0b5ba09035ba1511578110959a1d1b51a150353a09055ba170d55a0d0359a09075ba09095ba0f0959a07035b8130759a0f0f59a0f0d59a07055ba190f53a07075ba130555a131157a05035ba0d0759a1b1151a05055ba191753a0d09598150159a03035b8130359a01015ba0b0559a0f0557a110b57a151555a1b0545a0b0759a110f57a090359a0b0959a0b0b59a0d0357a110555a070159a0905598151155a0f0957a1b0541a090759a190b4fa090959a130d55a0f0f57a150b53a050159a070559a191751a0d0757a0707598151553a0503598170357a0d0957a030159a050559a0d0b57a0d0d5780f0757a030359a151353a010159a130551a0b0757a090357a19094ba171151a0b095780f0557a0b0b57a0f0955a090557a110753a0d0555a1b154d (by decide +kernel) n (by omega) (by omega) (shiftDvd hd 7940 (by decide) (by omega) (by decide))
        exact evens 8 9860 240 0xa131369c0d0d5fc09075fc0d0b5da0b0b6bc07035da0f076bc070761a0d096bc07055fc070159c110f59a0b096bc050561c05035fc0d0959a0d056bc030361c090357c010161a130f69a09076bc0d0b5bc09095fa0b036bc0b0759c0f0d59c05015ba07056bc0f0f5bc07055dc07075fa07036bc0b095bc070155c0b0b5da05016bc05055fc03015dc0d0b59a191965c03035fc09075bc01015fa2b0953c09095dc0b054dc0f0f59a0d0d69c07055bc0b0959c0b0755a170d67c07075dc05035bc0b0b5ba0d0b69c03015bc07014dc05055da0b0b69c0d0d59a0d0969c03035da131167c01015dc070559c0d0b55a0d0569c050155a090969c050359a0b0769c07075bc030159c070353a090769c0d0d57c0b0955c05055ba090569c070557a090369c03035ba050569c01015bc050357c090755a050369c0b0b57c0f0d49c070759a211d5fc05014fc070555c07034ba0f0d67c050559c090753c090957a170b65c030359c030155c010159a151165c070553a0f0967c070757a0f0767a0d0b67c050353a231d5da1b1b61c050557c070551c0b0b53a150b65c030357a0d0567c010157a0b0967c070755c030151c090749a090967c090953c05034fc050555a250351c03014fc070549c030355a070767c010155c03014dc090951a070567c03014bc030149c050553a0f0f65a050367a030367c030353a030167c010153a1b035fa0f0d65a191761c050551a1d195fc07074fa0f0b65c030351a0d0d65c010151a0f0765c05054fa1b1b5fa230555a0d0b65c03034fa171761c01014fa0d0965a1d135fa0b0b65c03034da190f61c01014da130f63c03034ba230957c01014ba0b0765c010149a090965a1d035ba171361a1f155da090765a110f63a090565a171161a0707658250f5da110d63a070565a070365a110b63a050565a1b055da050365a19175fa030365a030165a010165a251b57a151161a270949a0f0b638150561a0f0963a2b1145a0d0d63a19135fa19035d8170361a17175fa0d0b63a15015fa131161a0d0963a0d0763a110161a1f0959a0b0b638170b5fa1b175da130d61a0b0963a15035fa0b0763a1b155da211759a1d1b5ba090963a1b115da110f61a090763a090563a0f0161a110d61815095fa070763a1f1d59a070563a15135fa0f0f61a2b1545 (by decide +kernel) n (by omega) (by omega) (shiftDvd hd 9860 (by decide) (by omega) (by decide))
      by_cases h480 : n < 15620
      ·
        by_cases h240 : n < 13700
        ·
          exact evens 8 11780 240 0xa0f0b73c11116dc09076fc0d056ba131371c0b0b6fc0f0d6dc171167a190f71c07056fc07016dc0f096ba0d0973c110d6bc05036fc09096fa190d71c03016fc0b0169c0d0b6da1f0f6fc171367c0d076bc07076fa0f0573c130b67c110f6bc0f0b6ba0d0573c05056fc0b096dc0d0d6da130f71c03036fc171165c01016fa0b0373c11116bc09036bc09076da0b0173c0f0d6bc131169c0b0b6da150b71c110d69c07056dc090169a110d71c0b076bc11035fc05036da0d0d71c09096dc03016dc110159a150571c09056bc110b67c110f69a19196dc07076dc0b0569c07036ba0d0b71c0b096bc191763c05056da130371c090369c130d65c03036da110771c01016dc09076bc110d67a110571c0f0765c150f63c0b0b6ba13116fc07056bc0d0767c151365a0b0771c131367c05036bc0f0f69a0d0571c09096bc110f67c0b0567a090571c0b0163c130555c070369a0b0371c07076bc0b0969c050169a0f0f6fc0d0d69c131165c05056ba1f156bc0f0d67c11075fc03036ba110d6fc01016bc151363c0b0767a0f0d6fc0b0b69c070569c131365a13096fc0f0b65c0d0b67c050369a13076fc17135fc030169c090969a11096fc070367c0d035fc171761a211769c0b0967c070165c070769a11056fc0d0d67c0f0d65c151361a0b096fc050569c090767c0b0765a0f056fc030369c170d4dc010169a0b076fc0b0b67c110f63c0d0b65a17076dc0f0f65c050367c17175fa09056fc030167c131161c090967a0b016fc050165c0b0965c130f5fa09016fc111163c0f0559c070767a15156bc0b0763c0b0561c090765a17136bc050567c130951c110f61a1d1569c030367c070565c010167a1b1769c0f0f63c070161c050365a0f0b6dc19134dc030165c050163a0d0b6dc090965c0f0d61c111161a15116bc0b0761c110b5bc0d0d63a0d096dc070765c090763c15155da09096dc090561c13115dc050565a191569c070563c17114dc030365a09076dc010165c050363c050161a1b0f69c030163c0b0961c11115fa15096bc090963c0d075bc13135da07036dc0d0d61c07015dc090761a05016dc070763c0d0b5fc0b055ba13096bc07035fc070561c050563a0f0d6bc0b0b61c0f0d5dc030363a0d0d6bc010163c030161c13135ba0f0b6bc090155c0b0559c090961 (by decide +kernel) n (by omega) (by omega) (shiftDvd hd 11780 (by decide) (by omega) (by decide))
        exact evens 8 13700 240 0xa190f79c23176bc171175c03037ba15017bc01017bc0d0377c0d0b79a0f057bc0b0779c070179c0f0777a13017bc0d0d79c171575c1f176fa0f037bc090579c0b0979c110d77a191577c0d0577c191373c070379a0d017bc0b0b79c110f77c090779a110d79c0b0377c110373c111177a1f0f77c0f0b77c070579c090979a150b79c191973c130d75c050379a130b79c0f0d77c030179c070779a1b1177c0d0977c17056dc0f0f77a191975c050579c090377c171373a191177c030379c0d0b77c010179a1b0f77c171573c170d71c131375a130779c0d0d77c150f73c090577a110779c0b0977c0f0975c130b73a191775c070377c1f1d6dc110f75a110579c0b0b77c090777c191771a0d0579c111175c151373c130d73a130f77c070577c171171c090977a0d0379c110571c050377c19116fa210975c030177c130971c070777a190977c0f0f75c110b73c0f0371a110d77c050577c070175c0d0b75a190577c030377c190b6bc010177a1f0b75c110d73c190767c0d0d75a170777c170b6dc0b0975c0b0373a170577c070375c110f73c1d0d65a130977c050175c0d0773c0b0b75a110977c111173c1f1969c0d0371a130777c151571c070575c0b0573a151175c090975c0b0171c050375a0f0777c110b71c030175c1b0d67a110577c070775c131171c070173a0f0577c0b0773c0d0b73c050575a110177c131371c0f0971c030375a110f75c010175c1d1367c0d0d73a190975c0b0973c17116dc070373a0b0177c0d0771c15136fc050173a151573c0f036dc090773c0b0b73a150b75c15156fc0b0571c130f6fa170775c070573c0f0d71c0d0971a150975c090973c050373c130b6da0f0b75c030173c070171c0f0f71a131373c070773c0f056dc0d0b71a110975c13136fc19176bc050573a0d0975c090571c130d6dc030373a110775c010173c0b0971c070371a0f0775c0f0b6fc0b016dc050171a2d1d69c0f076dc11076bc090771a110175c0b0b71c150f6bc130b6ba0f0375c0f0d6fc070571c0d056da0d0375c0f056bc13116dc090971a0d0175c17176bc030171c0f0f6fa090175c11096bc0d0b6fc070771a151571c09016dc191367c09056fa0f0d73c050571c15136bc110f6da130b73c030371c170961c010171a1b0f71c05016fc0b056dc15156b (by decide +kernel) n (by omega) (by omega) (shiftDvd hd 13700 (by decide) (by omega) (by decide))
      by_cases h240 : n < 17540
      ·
        exact evens 8 15620 240 0xa1d0581c252577c090783c070383a1b0781c090983c1b117dc050183a21177dc070583c1f0d79c111181a190781c070783c050383c1b177da1b0381c030183c0f0981c050583a190581c0d0581c13017dc030383a130781c010183c0f0d81c0f0f81a1b0f7fc0d0781c15137fc11057fa150581c19117dc1f1179c0d0981a110581c130b7fc0b0581c0d0b81a150381c0d0d81c11077fc130d7fa130381c0b0781c170d7dc130f7fa190d7fc13137fc0b0981c11097fa170d7fc0b0b81c13057dc1f1f79a21117dc17077bc110b7fc090781a1d137dc17177dc0d037fc090981a1b097fc11037dc070581c11117fa210f7dc0b017fc1d0b77c070781a19097fc0d057fc030181c1d1379a1d117dc050581c13097dc11057da1f0f7dc030381c0d077fc010181a13097fc1d1d79c19137bc09017fa17077fc0d097fc19177bc0b057fa15117dc170d7bc0d0b7fc150379a13077fc0d0d7fc09037fc0b077fa1f0b7dc11097dc13117dc07017fa190f7dc0b097fc130179c09057fa11057fc0b0b7fc150b7bc0d037da1d0b7dc07037fc09077fc110d7da1f037dc05017fc0b017dc09097fa13017fc07057fc0f097dc0d057da11017fc13097bc05037fc07077fa252375c03017fc1d1777c0b037da1d037dc05057fc0f0d7dc15157ba170b7dc03037fc11077bc01017fa150b7dc0d097dc0b057dc130d7ba17137bc130177c1f1975c0d0b7da19077dc09037dc1f1d75c0d0d7da15097dc13117bc07017dc13137ba11097dc130779c0b097dc09057da19017dc0f077bc171579c0b0b7da15117bc07037dc231d71c09077da11077dc05017dc110f7bc0f097ba191779c09097dc07057dc110177a15037dc1d1975c191377c05037da15017dc07077dc03017dc151379a1d097bc0f0d7bc191777c05057da0f037dc0f0f7bc130d79c03037da11017dc01017dc0f0579c110979a0d017dc130f79c0d0b7bc171177a270f77c0b077bc131179c0d0d7ba170b7bc131379c1b1975c0f0779a1b037bc0b097bc0b0179c171777a130b7bc110d79c1d1773c0b0b7ba151379c0d0579c09077bc05017ba15097bc0f0377c170d75c111179a13097bc09097bc110777c0f0b79a17057bc0d0779c05037bc090179a17037bc07077bc0f0d79c130d77a15057bc0f0577c0b0579c05057b (by decide +kernel) n (by omega) (by omega) (shiftDvd hd 15620 (by decide) (by omega) (by decide))
      exact evens 8 17540 240 0xe01016dc07078bc0f0189c05018be05056bc190385e070769c05058be03036bc03018be01016bc03038be050569c01018bc1b0985c1d1585e030369c171587e010169c0d0189a190987c171387e030367c0f0f89e010167c1f1f83e030365c0f0b89e010165c130387e010163c190785a251583c0d0589c0b0189c1b1785a170787c0d0d89c151387c0d0b89a2b0b83c0b0389c150f87c1f1983a190587c150185c0b0589c090189a170587c0b0b89c0b0989c212181a1b0187c090389c190383c191785a1f1583c090589c070189c090989a190187c191385c1d1b83c070389a1f0b85c1b0983c070589c070789a2d217dc0f0387c130185c050389a130187c050589c030189c110d87a1f1383c030389c171585c010189a270b83c171385c171185c0f0787a170b85c2b1377c0d0387c0f0f87a250d83c0f0d87c1f1d81c231d7fa270583c0d0587c130585c151585a190985c170583c0d0787c151385a150985c0d0d87c0d0b87c130785a1b1183c110385c250777c0b0587a190785c191983c130985c0b0787a170785c0b0b87c090387c131385a1b1781c191583c131185c090587a230983c130183c090787c090987a1f0d83c070387c371d5dc170b83a21217dc070587c1f0179c070787a170385c111185c050387c110f85a150385c050587c1f097dc171383a191581c030387c1d0b7fc010187a150185c110183c0f0985c130583a110185c0f0f85c0f0d85c0d0585a1b0b83c190b81c291777c151583a1d0983c0d0785c151383c0b0385a170b83c0d0985c1d0f7fc0d0d85a1b0983c090185c0b0585c0f0183a1b197fc110583c170981c0b0785a1d0583c090385c0b0985c0b0b85a150983c131183c070185c090585a1d0183c2b1773c2b2575c090785a210d81c090985c170d81c0d0183a1b0383c050185c070585c171781a1b0183c070785c110f83c050385a170583c0f0783c030185c050585a150583c1b197fc190b7fc030385a170383c010185c15037fc0f0b83a210781c0f0f83c1b0179c190d7fa130383c151581c0d0783c0b0383a150183c13017fc130981c0d0983a130183c090183c0d0b83c0d0d83a1b0b81c130b81c19177fc19157fa21117fc0b0783c090383c110781a29117dc0b0983c131181c0b0b83a150b81c090583c17057dc110981 (by decide +kernel) n (by omega) (by omega) (shiftDvd hd 17540 (by decide) (by omega) (by decide))
    by_cases h960 : n < 27140
    ·
      by_cases h480 : n < 23300
      ·
        by_cases h240 : n < 21380
        ·
          exact evens 8 19460 240 0xe0b0b81c0d0d91e09057de0f0d7de0f0f7fc15158fe171779c0d0b91e07037de09077fe090981c0d0991e05017de110f7be1b1765e070179e07057fc1d118de070781e131179a19098de05037fe0b0577c090991e050581e1d1b63e09057be0b097de030381e090377e010181c070791e0f0f7dc13118fe070177c070391e09077de150f67e0f0b77e0b0575e09097fe0d0b7be11117be07057de0d0569e0d0773e0d0d7de0f0971e07077fc1f178be151577e03017de0b097bc17178de05057fe130d65e0f0b75e110f77e03037fe131175e01017fe09077bc17158dc1d198be0d0b79c0f0d8fe111179e0b0571e09097de0d076fe131377c0f098fe0d0d7be05037be070377e0b0979e07077de191763e050177e070171e151165c0d098fe05057de0f0965e0b0b7be0d0b77e03037de0b056de01017dc0b098fe131375e070579e070375e110f73e09097bc09098fe0d0d79c19198be0d0971e030179e171563e09036be07077be0b0565e0f0f77e090777e07016bc130f8de05057be090367e0d096fe070169e03037bc03038fe01017be0b0975e090571e050377e090979c110f8de030177e0d0b73e070371e0f0d71e0f0f75c110b8de070779c1d1989e09056fc0f0f8de0b0b77e070575e050579c1d1789e07036fc17138be030379c0f0b8de010179e030175e090977e090773e0f0f73c0d0d8de07036dc13018be09056be0b0971e070777e0d0b6fe0b0b75c29077de07036be050373e050577c0b0b8de0d0d73e110f63e030377c0b078de010177c09018de050169e070571e070365c09098de050167c09078de070775e09076fc07018de030171e0d0d71c07078de050575c130d8be07056fc05018de030375c05058de010175e05036fc03018dc03038de0b0b71e0d0b63e070773e07056da1b1187e09076bc110b8bc0f038be050573c2b237fe090971e03016de030373c0f0f8be010173c0d018ba1f0f87e05036be070771e070569e03016be090763c0d038bc190587e050571c151589e0b0b6de030169e030371e050367e010171c0d098be07076fe050363c190787e030165e09096dc150f89e05056fc0b0b8ba150389c0b098be03036fc191987e01016fc131389e09096bc252381a210987c09098be05056dc07018ba2d1183c130f89e03036dc07038b (by decide +kernel) n (by omega) (by omega) (shiftDvd hd 19460 (by decide) (by omega) (by decide))
        exact evens 8 21380 240 0xe13138bc130b97e03038fe1b1985e01018fc130997e0d0d8de13057de130983e1d1b83e0b078be07058de0f0d8be191383e151187e170979e05038dc0f0b97e0b0b8de03018de151589e110b87e0b0387c0f0997e07038be0d0b8be0f0b89e0f017de09098dc0d0997e1f1f81e070189e130f87c0b0997e0f0f8be130981e07078de151387e0d0989e130d85e131389e0d0383e05058de130579e1b1781e09078be03038dc090597e01018dc070597e13036fe0f0d89e07058be150f83e0b0587c070197e090589e05038be111189e0f0581e0b0b8be090387e070389e171181e0d0b89c150995e050189e0f0985e191581e1d1b7fe09098be1b157de171785e110f87e0f0f89e0b0989e0d0583c0f0f95e07078be170969e151183c1b0f93e110d85e13097de05058be110b83e19117be0b0585e03038be150b7be01018be070589e090587e0d037fe151585c29178de050389c2b2b89e070387e030189e0b0b89e0d0b87e050187e13056de0d0581e151383e171783e0f057de110f85e0d0783e090989e0f0171e0f0f87c090995e131385e171581e0d037de19137be070789c090795e0f077fe090787e19157de0f0d85e050589e090383e0d0d87e0f0981e030389c070395e010189e1b1169e111185e050387e150f7dc150993e030187e0d037be0b0b87c191791e0d0983e110f83e150969c130d93e110d81c1d1d8fe1b1b7de0b0985e090987e190f6be0b0783e130d7de190f69e110777e090381e131181e070787e150f7be090583e070181e151581c0f0d93e050587e070585e070383e15137fe030387c0d0d93e010187e0d0b83e0d0981e030185e110f81e19177be0b0b85c311f85e0d057bc2b1b89e150f79e0f097de0b0983e09037fe0f0f83c0d0593e090985e150b6be0f0b7fe0f0d81e090581e090783e15157fc0b0593e070785c131391e070381e130d79e0d0d83e150f77e050585e0b057de0d0b81e050383e030385e0f0571e010185e211f63e09037dc030393e0b0b83c030193e13137fe0b0981e0f0b7de0d077be0f0f81e1b1565e0f0d7fe15137be090983e171579e090781e0d036fe07037fe0f0979e0d097dc110d91e070783e070581e0d0d81e0d0b7fe151177e130d75e050583e0d036be0b077de030181e030383e191367e010183c0f0b91 (by decide +kernel) n (by omega) (by omega) (shiftDvd hd 21380 (by decide) (by omega) (by decide))
      by_cases h240 : n < 25220
      ·
        exact evens 8 23300 240 0xe0b0997c17179be15098fe1b1991e171593e210b77e0d0d97e0b0595e0f0b95e090797e131395e1b118de110f95e211b8be090395e171191e070597c0f0b9de0b0b97e070195e0d0995e050397e1f178be13058de030197e151393e130f93e0f0d95e090997e150b8fe0b0795c11059de1b178fc0f079de0f0993e1f1d8de070797e19138fe090595c0b079de0d0b95e211787e050597e0b0191e0f0f95e0d0793e030397e1f0971e010197c0d019de211b89e0b0995e230f6fe252387e0b0593e1b158de0f0b93e11078fe0d0d95e2b1d69e090795e110f93e1b1b8fe170989e0d0591c1b1799e070193e070595e0d0993e1d178be0b0b95e1b0575e050395e19178fe1b178de030195e0f0d93e150f8fe111193e0f0991e090995c33238fe19057de13098de11098fe211b87e090593e231d85e070795e0d0b93e0d0791e131191e070393e1d1387e050595e1f1181e050193c13079be030395e0b0591e010195e211783e0f0b91c0b0b9be190f89e1d1b8be090391e0f058de0d0d93e090793e130b8de070191e17178fc0b099be0d0991e1f1d89e070593e15138fe150f8dc0f039be0b0b93e050393e0f098fe0f0d91e030193e210f6be111191e271969e1f1583c09059be090993e1b1589e090591e0d078fe15158fe130d8de0d0b91e190f87e070793e17158de15118de1d1787e0f0f91c111199e050593c1f0d97e0f0b8fe0b0991e030393e09038fe010193e130585e1b1789e110f8fe13138fe130989e0d0d91e19178be0d098fc0f0f99e15138dc150799e11098be070591e191187e150783e1b1587c191597e0b0b91e15037be211d83e030191e11118fe150b87e110d8de171189e09058fc171597e090991e13118de17158be0d0b8fe07038fe0b058de0d058bc0b0b99e070791e1f1d85e0f0f8fe110b8be09038dc0d0999e050591c1d1995e150f89e07018de030391e190f83e010191e1b1585e0d098de09078fe0d0d8fe1b1181e1f1f85e1d1783e212183e1f1981e07058fc090599e0b078de0f0d8de191587e05038fe0b0b8fc070399e03018fe150373e09058de171589e15158be0d0387e0b058be0f0181e09098fc150d97e110b89c130f97e05018de09038be1b1583c191795e07078fe191787e07018be0b098de130f89e110f8be05058fe0f0989 (by decide +kernel) n (by omega) (by omega) (shiftDvd hd 23300 (by decide) (by omega) (by decide))
      exact evens 8 25220 240 0xe0b079fc1705a3e19159be271d91e0f0f9fe0d0b9fe130f9de231d95e09059fe211f97e15159de130599e150d9be19179be07039fe1f0181e0b099fc1d0fa1e0d0d9fe13119de27178de11079be110d9dc1303a3e09019de09079fe191199e170d99e130b9be150f9be0b0b9fe0f0199e07059fc1101a3e232395e1f1595e110f9de05039fe211b95e0b059de09099fe0d039be11099be1b1999e15119be1d1797e09039de372969e07079fc190da1e211d95e0f0d9de1b1b99e211793e05059fe3b3565e191599e15139be03039fe130999e01019fe110b9be130f9be171199e0f0f9dc150da1e09059de1f1995e15159be1d1b97e1b1597e1b058de07039de150393e0f099be0b099de05019de251b8fe0d0d9de1f1191e130b99c130ba1e150f99e0f0599e09079de0d079be27238fc0f0ba1e13139be250b7be0b0b9de07059de0f0b9be110f9be0b059be1f0989e05039dc1307a1e151199e03019de09099de09039be171799e130595e0d099be1d1393e11119be1f0581e07079de211f93e210983e271989e151399c1103a1e05059de27218de130f99e29238be03039de1b1595e01019de0d0b9be0f0f9be170d95e151599e250b6fe190d93e0f0999e07039bc13119fe090199e131199e0b099be150f97e1b1795e33256de0d0d9be21178fe0d0799e27258de150b95e09079be191395c130f9fe131399c1f139de0f0b99e0b0599e0b0b9be190f93e151197c19179de0f0395e05039be090399e130995e03019be110393e09099be070199e0d0195c0f0d9fe111199e0f0d99e1f158fe151397e07079bc19159de0b0799e1d1b93e191193e1b1191e05059be211b8fe0b0397c250d9be03039bc1d0f9de01019be0f0595e090197e190b8fe070399e231d8de131197e150b93e050199e0b0999e0d0395e0d0797e170f93e272189e0d0d99c19119de13038fe171595e090799e250f77e131397e130d95e151195e110f97e1d1991e070599e0b0b99e090397e191593e0f0191e050399c0b039fe0d0997e030199e21218fe110793e090999c09019fe111197e25238be130f95e272589e0b0797e191793e070799e1f1189e130b93c1b179be170b8fe0f0995e050599e0d0b97e151595e231585e030399e0d0393e010199e131195e1b0b89e11038fe050197c150b9d (by decide +kernel) n (by omega) (by omega) (shiftDvd hd 25220 (by decide) (by omega) (by decide))
    by_cases h480 : n < 30980
    ·
      by_cases h240 : n < 29060
      ·
        exact evens 8 27140 240 0xe0b09a7c1105a9e0703a7e0b01a5e0f07a5e312793e0501a7c1711a7e1505a1e0907a7e0b0ba7e1311a5e25219de1917a3e0d05a5e1709a1e0705a7c1919a5e1313a5e0f09a5e0909a7e0503a7e0b03a5e33157de0301a7e211f9fe27219be2f2d95e0707a7e210f9be0d07a5e271999e0f0ba5c1b0ba7e0505a7e1b15a1e1111a5e150fa3e0303a7e0b05a5e0101a7e251b9be1717a3e0f0da5e0d09a5e1d139fe0903a5e1f0999e1511a3c170ba7e1509a1e0701a5e0f0fa5e190b9fe0b07a5e2b1d95e0d0ba5e1513a3e1913a1e271d99e1f1f9fe251f9be0905a5e0f01a1e1515a3c1509a7e0d0da5e0b09a5e0703a5e110ba3e17099fc1109a7e0501a5e25239be13039fe1f159de0907a5e21038fe0b0ba5e1711a1e210995c1505a7e110da3e0705a5e1313a3e1d1b9fe0f03a1e1b0d9de0909a5e190f9fe0901a3e0301a5e1b099be110fa3e0d01a1e270989e0707a5c1301a7e150fa1e1715a1e130ba1e21179be0505a5e2b2595e1b179fe292797e0303a5e0f05a1e0101a5e0903a3e1511a1e170199e1b199fc170fa5e0701a3e130da1e0d03a1e19139fe0f0fa3e2b158de1513a1e0d0ba3e252199e0b01a1e170f9fe150b9fe0905a3e2f1171e1515a1c190ba5e110ba1e1f0995e0d0da3e291b93e211d9bc110da5e0501a3e19179fe17119fe1311a1e13099fe0907a3e150d9fe0f09a1e0b0ba3c1d1da1e21219be231d99e0705a3e210b93e0901a1e1b159de211799e0503a3e0909a3e271d95e0301a3e150f9fe0f0ba1c1b13a3e17159fc1109a5e0707a3e0b05a1e0f059fe251f97e1111a1e1b0595e0505a3e29178fe0d09a1e0f0da1e0303a3e0d039fe0101a3e0701a1e1b119bc2d1f9de1b1b9de1f1599e0b07a1e15139fe0f0fa1e231595e0d0ba1e31176fe19159de1b0d99e0905a1e110b9fe15159fc0d03a5e1d199bc1311a3e0703a1e0b09a1e0d0da1e190f9be0501a1c1d05a3e13119fe1d1b9be0f099fe1f058de0907a1e292793e1b159be1f1999e0b0ba1c130fa3e13139fe0705a1e15099be0d079fe150f9de2b1d8de0503a1e110f9fe0909a1e0301a1e1d1599e190393e0b059fe170999e130399c110da3e0707a1e1f1d99e11119fe09039fe0d099fe130d9de0505a1e150b9be07019fe0b019de0303a1e29178be0101a1e271189 (by decide +kernel) n (by omega) (by omega) (shiftDvd hd 27140 (by decide) (by omega) (by decide))
      exact evens 8 29060 240 0xe0901adc1f07ade251da5e0f0dade1715abe211ba7e1717abe0b05ade0f0fade211fa7e1f13a7e2b21a1e1b13a9e150fabe0903ade1709a9e0d0badc1915abe0b07ade0701ade1511abe1107abe0d0dade1b05a5e0d01abe1513abe0905ade0b09ade1515abe2d239fe130dabe3f2179e0703adc2915a9e0b0bade2715a1e0907ade2517a3e130fabe231da5e1f1fa7e0d03abe1913a9e0705ade0909ade110babe0f07abe3f2171e0503adc1901ade2717a1e0301ade0707ade1503a7e110dabc1105ade0d05abe251ba3e0505ade1f11a5e150ba9e110fabe0303ade1711a9e0101adc1103ade1111abe1b09a5e0f0babe0d07abe0901abe331d95e150da9e2523a3e1505a7e1715a9e0f0dabe250f9fe0b05abe270999e0d09abc251da7e0f0fabe1f15a5e1907a5e0903abe1b15a7e330d7de130ba9e0d0babe0b07abe2311a1e1b17a7e1507a7e170ba7e2721a1e0d0dabc37379be0905abe130da9e0b09abe21039be1109a9e1b0da5e0703abe1d0ba3e1305a7e1f1da5e0b0babe0907abe1509a7e2f1191e1503a5c1909abe110ba9e1311a9e0705abe1103a7e0909abc1709abe1313a9e0503abe190ba5e1301a5e0301abe150ba7e0707abe0f09a9e2d219bc1707abe1711a7e1b11a5e0505abe211ba3e1505a5e2b259de0303abe2d239be0101abe1709a5e1309a7e211fa3e1b13a5c1505abe1715a7c311da3e0f03a7e0f0da9e1717a7e150fa7e0d09a9e1b15a5e190fa5e1107a7e0f0fa9e332995e170ba5e29179be1511a7e0701a9e0d0ba9c1301abe1f19a3e1b19a5e0f05a7e1513a7e130da7e1305a5e0d0da9e1d13a3e1515a7e0b09a9e1509a5e0d03a7e0703a9e1f11a1e130fa7c2511a7e0501a9e1b09a1e0b0ba9e110ba7e1915a5c1d09a9e1311a7e453b6be1307a5e0705a9e1917a5e1d17a3e0909a9e271199e0503a9c190ba9e0f09a7e0301a9e1d19a3e25239fe0707a9e230595e211da1e110fa7e150da5e1309a5e0505a9e0d07a7e0f0ba7e371979e0303a9c1b03a9e0101a9e1715a5e1f0f9fe190fa3e0b05a7e2b1595e0f0da7e25139be0d09a7e1b0da1e21159fe0903a7e1b17a3e1f19a1e0f0fa7c1507a9e0701a7e0f05a5e0b07a7e0d0ba7e1f1ba1e130da5e1513a5e21179fe1707a1e1f1da1e0905a7e1913a3e0d0da7c1503a9 (by decide +kernel) n (by omega) (by omega) (shiftDvd hd 29060 (by decide) (by omega) (by decide))
    by_cases h240 : n < 32900
    ·
      exact evens 8 30980 240 0xe0b01b3c1705b3e0f09b3e170db1e0d05b3e2d1ba7e1101b1e231dade0f0bb3e1907afe170fb1e1305b1e0f0db3e0d07b3e0f0fb3e1711b1e1901adc1d0fb1e0901b3e1715b1e0d09b3e1d1bafe0b05b3e1b05ade1307b1e0d0bb3e2115ade2309a9e0d0db3e0903b3e0b07b3e0f01b1e2121adc1d0db1e0701b3e1309b1e0b09b3e190bafe0905b3c1f0bb1e0b0bb3e2523abe1b13afe1f11ade0703b3e0907b3e0f03b1e370981e0501b3c2f13ade0909b3e130db1e0705b3e2103a7e0d01b1e33159de130fb1e0503b3e0707b3e1311b1e0301b3e210fabe2d0fa1e2719a9e0505b3c2f0fade110bb1e1f1dade0303b3e1913afe0101b3e2b15a5e110db1e1917afe1b0bade0b01b1e110fb1e39279be1111b1e0f09b1e0d05b1c1b13afe1509afe332da1e170fafe2113abe0f0bb1e1b0dade0b03b1e31179fe0d07b1e0f0db1e1909ade150bafe0f0fb1c2915ade1717afc1d11afe0d09b1e0b05b1e2929a7e2117abe150dafc1911afe0d0bb1e1d0babe0903b1e1b11ade0d0db1e150fafe211dabe0701b1e2523a9c1303b1e1511afe0b09b1e0905b1e1513afe1515afe1b15ade0b0bb1e1107afe0703b1e1b19ade0907b1e311b9fe0501b1c2305afe190fadc1d0dafe0909b1e0705b1e130fafe1d0fabe1303ade2b25a5e0503b1e2d0b9be0707b1e0301b1e1f1dabe110bafe1913ade2709a1e0505b1c290bade1915ade170dade0303b1e210ba7e0101b1e1305ade1509ade110fafe0f09afe331195e1111afe2517a7e1909abe2f21a1e1d15abc1b09afe0f0bafe1711ade150bade0d07afe1307adc1909afe0f0dafe1d1babe1f09a7e1715ade0f0fafe190babe0d09afe1f11a9e1b11abc1d01afe1105ade1309ade1301abe0d0bafe150fade230da5e0b07afe210fa7e0d0dafe1b09a9e1511ade1d07a7e130bade372999e0b09afc1705afe1515ade1f15a9e0d01ade190fabe0b0bafe130dade1303abe0907afe0501afe0f05ade1109ade1507abe130fade1f19a9e0909afc1303afe1101abe1311ade0d03ade0503afe1313ade331595e0707afe290f9fe1915abe0b01ade1509abe1917abe0505afe1f01a1e2115a7c1f0bade0303afe0f09ade0101afe1103abe2b159fc2105ade1111ade150babe0b03ade2b1da1e0f0bade2927a3e0d07ade2711a1 (by decide +kernel) n (by omega) (by omega) (shiftDvd hd 30980 (by decide) (by omega) (by decide))
    exact evens 8 32900 240 0xe1301b7c2b19b3e0f0fb9e0f0db9e0d05b9e210bb3e170bb7e2b0dade3329abe1d03b3e0d07b9e2705ade0b03b9e1507b7e0d09b9e1f01b1e0d0db9c270fb5e0901b9e0b05b9e2105b1e2507afe1509b7c1b07b7e0b07b9e451b8be0903b9e0b09b9e0b0bb9e150bb7e1d17b5e0701b9e0905b9c2909b5e1515b7e271db1e0907b9e1513b7e0909b9e1b0db5e1f0bb3e310fa7e0501b9e0705b9e1309b7e211fb3e0707b9e370999e0503b9c2f0db3e130bb7e0301b9e0505b9e211bb3e1313b7e1b15b5e0303b9e1107b7e0101b9e1f05b1e1d09b3e250bafe1f0fb3e2f11a9e1109b7c1501b7e0d01b7e332da9e0f05b7e110bb7e1f1fb3e2b15ade1111b7e110fb7e210bb1e1709b5e0f07b7e0d03b7e1915b5e4f3171e1f1bb3c2b0fb3e0f09b7e3735a5e0b01b7e352fa7e0f0bb7c2307b5e0f0fb7e2503abe1507b5e170db5e1b09b3e0d07b7e0b03b7e1f09b1e1717b5c190bb5e0d09b7e1715b5e0901b7e0d0bb7e0d0db7e1305b5e1b0bb3e1d1bb3e2721afe2b21ade0b07b7e0903b7e2111b1c2511b3e0b09b7c1909b5e0b0bb7e3b35a1e0905b7e2513afe1515b5e2b05a5e1513b5e0907b7e0703b7e1309b5e0909b7e3d339fe0501b7e2f19a9e0705b7c1707b5e130bb5e1b05b1e0707b7e0503b7e1b17b3e130db5e0301b7e1503b3e0505b7e1311b5e270babe251fafe0303b7e1f11b1e0101b7c2f23ade1903b1e0f05b5e1301b3e190fb3e110bb5c230db3e1505b3e2907a7e110db5e1f1db1e1111b5e1917b3e1915b3e1f19b1e170bb3c1b0fb3e2323afe0f09b5e1303b3e1507b3e0d05b5e331da5e0f0bb5e210fafe2b27abe0f0db5e0f0fb5e310b9fe0d07b5e2709a9e1509b3c2d19afe1717b3e2721ade0d09b5e1d07afe37098fe0b05b5e0d0bb5e150bb3e0d0db5e1b0db1e2109ade1103b3e0b07b5e3721a1e150db3c2301b3e1909b1e0b09b5e1b0fb1e150fb3e0b0bb5e332da5e1515b3e1513b3e1105b3e1b11b1e0907b5e211bafe190bb1c2511b1e0909b5c1b09b3e1707b1e0705b5e0f03b3e1107b3e130db3c1709b3e0707b5e352ba3e130fb3e0301b5e1313b3e250fabe0505b5e1709b1e0f05b3c2f0dafe0303b5e1f09ade0101b5e110bb3e1911b1e2315ade1f1dafe0d03b3e110db3e2b29a9e1917b1e110fb3e1111b3e370989 (by decide +kernel) n (by omega) (by omega) (shiftDvd hd 32900 (by decide) (by omega) (by decide))
  by_cases h1920 : n < 50180
  ·
    by_cases h960 : n < 42500
    ·
      by_cases h480 : n < 38660
      ·
        by_cases h240 : n < 36740
        ·
          exact evens 8 34820 240 0xe0b09bfc1f0dbbe1505bde1711bde170fbde0903bfe1b05bbc230bbbe0909bfe0907bfe0701bfe3715ade231fb9e291bb7e0703bfe3f31a9e0707bfc2705bbe0501bfe231db9e1511bde0503bfe0505bfe1305bde0301bfe1d13bbe0303bfe2319b9e0101bfe250bb7e1313bde573979e392fadc2307bbe1103bde1311bde1b19bbe2103b7e130fbde130dbde271fb7e390fa7e1105bde0f01bde211db9e1907bbe1b15bbe1f09b9e1111bdc1f07bbe211bb9e1b01b9e110fbde2523b7e110dbde2b1db5e2117b9e2d2bb3e1f1fb9e0f05bde0d01bde1917bbe2521b7e2f11b1e0f0fbdc2519b7e1915bbe0f0dbde0f0bbde1913bbe1911bbc1b05bbe3331afe1503bbe0d05bde0b01bde2d0db1e251bb7e0d0dbde1f19b9e0d0bbdc2b03b9e0b03bde1f15b9e1715bbe290bb3e3123b1e0b05bde0901bde2d23b3e0b0bbde0b09bde1f05b7e1507bbe0903bdc2317b7e1303bbc1901bbe0905bde0701bde0909bde210bb7e1d19b9e3b15a5e0703bde1513bbe1305bbe0705bde0707bde150fbbe2b27b3e1701b9e0503bdc2515b7e0505bde0301bde1b1bb9e1103bbe0303bde3315ade0101bde211fb7e1f09b7e1b19b9e1311bbe310babe130fbbe2f21b1e1b17b9c1b0bb9e2929b3e1b15b9e1b13b9e1107bbe1909b9c2503b9e0f03bbe2117b7e1111bbe1705b9e2b0fb1e110fbbe110dbbe3709a1e0f05bbc3113b5e2d29b1e3331ade1917b9e390b9fe0f07bbe230db5e1915b9e0d03bbe0f0fbbe2b11b1e0f0dbbe2923b3e1f1bb7e1709b9e0d05bbc1b07b9e1f19b7e1301b9e1505b9e0d07bbe1717b9e332dade0d0dbbe0d0bbbe2727b3e1715b9e1b07b7e1903b7e0b05bbe1711b9e1303b9c1905b9e0b07bbe2b29b1e0b0bbbe0903bbe1509b9e231db5e1b09b7e3d0b93e0905bbe1305b9e1515b9e0907bbe0909bbe3f21a1e0703bbc2517b5e1511b9e1f09b5e0705bbe250fb3e0707bbc1901b9e271db3e0503bbe1b1bb7e1309b9e0505bbe3527abe312dade0f01b9e0303bbc1f0db7e0101bbe1311b9e130fb9e2107b3e1b15b7e43158de1107b9e2523b3e0f03b9e1f0db5e2927b1e190bb7e1109b9e3729a9e2521b3c1f0bb7e1111b9e0f05b9e110fb9e1503b7e2109b3e1b05b5e251db3e1917b7e0f07b9e1f1db5e0d03b9e1913b7e1709b7e0f09b9 (by decide +kernel) n (by omega) (by omega) (shiftDvd hd 34820 (by decide) (by omega) (by decide))
        exact evens 8 36740 240 0xe1d15c1c2f1dbbe130fc3e1b19c1e1d13c1e310bb7e1111c3e4335ade130bc3e211fbfe291bbde3f15ade1b17c1e110fc3e1f03bfe4739a9e2317bfc2d01bfe110dc3e1b15c1e211dbfe110bc3e0f0fc3e432dade1b13c1e2d1bbbe3121b9e1b11c1e0f0dc3e211bbfe1d01bfe1701c1e0f0bc3c2b03bfe0f09c3e271dbde0d0dc3e3d3bafe2d05b7e2305bde1f1dbfe0d0bc3e1717c1e2719bde0d09c3e0d07c3e1911c1c2707bfe0b0bc3c3b17b9e1f1bbfe1715c1e0b09c3e392fb3e0b07c3c2901bfe312db7e2503bbe0909c3e2b09b9e1b01bfe0907c3e0905c3e1711c1e1515c1c1d09bfe0707c3e170dc1e0705c3e1d1bbfe1f13bfe4315a5e0505c3e0503c3e1b03bfe1301c1e0303c3e3927b3e0101c3c1f07bfe3129b7c2511bde150fc1e3f39ade1313c1e1d17bfe1b1bbfe231dbde1901bfe3127b7e1d15bfe1311c1e1f03bde1d13bfe1101c1e3711b1e130fc1c1d05bfe2d21b9e130dc1e130bc1e1903bfe1111c1e2315bde1b17bfe311fb7e2721bbe1f05bde110fc1e2903b7e1b15bfe0f01c1e110dc1c1b03bfe110bc1e2b25b9e1b11bfe3d2bafe0f0fc1c250dbde1f1fbde1917bfe3727b3e0f0dc1e2119bde390babe0f0bc1e0f09c1e1915bfc2915bbe2115bde1f1dbde0d0dc1e1913bfe3303ade3325b5e0d0bc1e190fbfe0d09c1e0b01c1e1f1bbde251fbbe2f21b7e2709b9e0b0bc1c2929b5e2d29b7e0b09c1e0b07c1e1503bfe0901c1e2b05b5e1f17bde251bbbe0909c1e1f15bde0907c1e2517bbe1515bfe0701c1e1301bfc2507bde0707c1e0705c1e2d05b3e1513bfe0501c1e1b05bde0505c1e3523b3e1511bfe0301c1e0303c1e150fbfe0101c1e3f0181e2b29b7c2f07bbe1313bfe372db1e1101bfe2d1fb7e1903bdc2f03bbe1311bfe3d3babe2317bbe1b19bde130fbfe1103bfe130dbfe2721b9e332bb3c2311bbe1b17bde1701bde1111bfe2503b7e0f01bfe1b15bde3329b3e110fbfe1b13bde1b11bde110dbfe110bbfe0f03bfe2719b9e1703bdc1f03bde1f1fbbe2f25b5e0f0fbfe2117bbe0d01bfe5b4575e0f0dbfe2927b7e0f0bbfe1705bde1501bde0d03bfe1913bde1f01b9e1911bdc1d01bde0d0dbfe3309ade0b01bfe0d0bbfe0d09bfe2b0db5e1503bde2d0bb3e0b03bfe1715bde251bb9e2923b7e0b0bbfe3f11a1 (by decide +kernel) n (by omega) (by omega) (shiftDvd hd 36740 (by decide) (by omega) (by decide))
      by_cases h240 : n < 40580
      ·
        exact evens 8 38660 240 0xe0b07c9c4717bbe2d2dbfe0b05c9e0907c9e452fb3e0707c9e332dbde0905c9e190fc7e0903c9e0705c9e0505c9e190bc7e0703c9e0701c9e0503c9c2103c5e0501c9e0301c9e2111c5e1513c7e2719c3e4b35ade170fc7e311fbfe2717c3e2b21c1e170dc7e311bbfe1313c7e4f1191e251dc3c350dc1e2727c1e1f15c5e1d19c5e150fc7e1b1bc5c230dc3e1311c7e251bc3e150dc7e1f11c5e1f0fc5e150bc7e1509c7e572189e1111c7c2b29bbe3d09b1e1b19c5e2b17c1e2517c3e130dc7e3325bde2515c3e110fc7e130bc7e3305b9e1309c7e211fc3e1b17c5c1f0bc3e0f0fc7c330bc1e1d0fc5e2f2dbde3129bde110bc7e331fbde1b15c5e0f0dc7e1107c7e211dc3e2b01bde1917c5e2d23bfe0d0dc7e2721c1e2b27bfc2109c3e0f09c7e1b11c5e0f07c7e0d0bc7e1915c5e1b0dc5e1717c5e3d03abe0b0bc7e2301c1e1f1dc3e0d07c7e0d05c7e3f11b1e0b09c7c2b19bfe2d1dbfe1715c5e0909c7e2117c3e0b05c7c2511c1e190fc5e0907c7e190dc5e372db9e0707c7e0903c7e1515c5e2719c1e0705c7c2105c3e0505c7e1711c5e2b21bfe0503c7e0303c7e2b05bde0301c7e1d1bc3e1f17c3e170dc5e170bc5e493babe2101c1e3729b9e1511c5c2301c3e1313c5e432db1e1d19c3e2923bfe150fc5e3b35b5e1b1bc3e392fb7e150dc5e1311c5e150bc5e1d17c3e2121c1e3721b9e2515c1c250dc1e130fc5e231dc1e1111c5e2503bfe331fbbe130dc5e3d09ade1d13c3e130bc5e1309c5e110fc5e1d0fc3e1b17c3e1f01c1e291dbfc2715bfe110dc5e2319c1e0f0fc5e291bbfe110bc5c2315bfe1109c5e2917bfe2721bfe0f0dc5e1b13c3e1917c3e1f1fc1e3f39b1e0f0bc5c2d11bfe0d0dc5e0f09c5e0f07c5e2523bfe1915c3e2b25bde0d0bc5e3d33b3e1717c3e1f1dc1e0d09c5e1913c3e0b0bc5e572989e2117c1c2507c1e1911c3e0b09c5e1715c3e190fc3e0b07c5e0b05c5e0909c5e2d2bbbe2323bfe2b21bde0907c5e251fbfe0905c5e1f19c1e0707c5c2d0dbfe1711c3e0705c5e0703c5e2903bbe0505c5e2b1dbde0503c5e1513c3e0303c5e0301c5e0101c5e251bbfe1f13c1e1f11c1e1511c3c2303c1e1d19c1e3321b9e1313c3e150fc3e2515bfc2b17bde150dc3e150bc3e1d17c1e2725bde1311c3e352bb7e231dbfe3f29b1 (by decide +kernel) n (by omega) (by omega) (shiftDvd hd 38660 (by decide) (by omega) (by decide))
      exact evens 8 40580 240 0xe1d15cbc2511c7e1b17cbe0f0dcde1f0dcbe3933bfe0d0dcde1305cde3329c3e1d13cbe2b1dc7e4339b9e0f0bcde1917cbe1b15cbe4f31b1e0d0bcdc2105c9e0b0bcde0f09cde211dc9e1d0fcbe1717cbc2503c9e0d09cde1d0bcbe1915cbe0b09cde0909cde453bb7e0d07cde3729c1e1b11cbc2103c9e0b07cde1f1dc9e0907cde1913cbe1b0fcbe0b05cde2929c5e392fbfe0905cde0705cde1515cbe291bc7e0903cdc2101c9e0703cdc250dc7e1f1bc9e0701cde0501cde190fcbe2323c7e2b25c5e2117c9e1513cbe1711cbe3705bde271dc7e190bcbe1909cbe1f19c9e1313cbc270bc7e170fcbe332dc1e1511cbe251fc7e2113c9e4b15ade170dcbe2d2bc3e1f17c9e3b31bde1311cbe150fcbe1709cbe2f01c1e2727c5c3703c5e1111cbe1f15c9e150dcbe4533b7e130fcbc310fc5e2121c7e150bcbe1d17c9e1b19c9e1509cbe110fcbe130dcbe1f11c9e2b2bc3c3507c5e0f0fcbe1f0dc9e130bcbe311bc3e110dcbe2b1dc5e1309cbe211fc7e1307cbe3735bde0f0dcbe110bcbe2b1bc5e4709a9e0d0dcbc2705c7e1109cbe1b15c9e0f0bcbe1107cbe1105cbe2b15c5e1d0dc9e0d0bcbe0f09cbe2f2dc1e0b0bcbe3103bfe0f07cbe3701b9e0d09cbc3109c5e291dc5e1b11c9e0b09cbe0d07cbe0909cbe3b25bde0d05cbe0d03cbe0b07cbe1715c9e1b0bc9e0907cbe0707cbc230fc5e0b03cbc2501c7e0905cbe331dc1e0705cbe0903cbe0901cbc290dc5e0703cbe0503cbe0701cbe271dc5e0501cbe2927c3e190bc9e1711c9e1513c9c2d09c5e1f19c7e4711ade271bc5e1d1bc7e170fc9e3305bde1313c9e210fc7e1511c9e170dc9e1f17c7e2d17c3e170bc9e1709c9e2717c5c270bc5e150fc9e1311c9e1f15c7e3523bfe3923bde3b05b5e150dc9e453bb3e1111c9e2f25c1e130fc9e1d17c7e1509c9e3f29b9e1b19c7c3517c1e2b1dc3e130dc9e110fc9e3d3bb7e1d15c7e231dc5e130bc9e412fb7e0f0fc9e1309c9e110dc9e1d13c7e2515c5e2f21c1e2513c5c2109c5e110bc9e0f0dc9e2723c3e1d0fc7e1109c9c390fc1e0d0dc9e1917c7e0f0bc9e2319c5e1f1fc5e2d03bfe1b13c7e0f09c9e0d0bc9c2f0dc3e0f07c9e0f05c9e0b0bc9e291bc3e0d09c9e2315c5e1b0fc7e2523c3e0d07c9e0b09c9e0d05c9e1913c7e0909c9e3709b9 (by decide +kernel) n (by omega) (by omega) (shiftDvd hd 40580 (by decide) (by omega) (by decide))
    by_cases h480 : n < 46340
    ·
      by_cases h240 : n < 44420
      ·
        exact evens 8 42500 240 0xe2311cfc2507cde150fd1e170dd1e1907d1e4533bfe1d19cfc2905cde130fd1e391fc7e170bd1e67358de110fd1e2113cfe0f0fd1e1709d1e1b19cfc3515c9e1707d1e130dd1e150bd1e1d17cfe231fcde4b05ade110dd1e210fcfe1509d1e0f0dd1e0d0dd1e210bcfe1507d1c3505cbe1505d1c2901cde110bd1e1309d1e211fcde2923cbe0f0bd1e231dcde0d0bd1e1917cfe1109d1e1305d1e1303d1e1d13cfe1b15cfe0f09d1e1107d1c2501cde0d09d1e0b09d1e1105d1e2d17cbe0f07d1e3b1dc5e1915cfe2d13cbe0d07d1e0f05d1e0b07d1e1d0fcfe0f03d1e0f01d1e0d05d1c3301cbe1d0dcfe0b05d1e0905d1e1913cfe0d01d1c2d09cbe0b03d1e2523cbe0903d1e0b01d1e1b0fcfe3d27c3e0901d1e0701d1e1911cfc2b09cbe1b0dcfe4339bde1f1bcde1513cfe1b0bcfe2315cde1b09cfe190fcfe1313cfe3729c5e2521cbe291bcbe2313cde673989e190dcfc2b07cbe1511cfe1f19cde170fcfe190bcfe230fcde230dcde1311cfe1907cfe1b1bcde4b2db9e1111cfe150fcfe3d39bfe2f19c9e1d19cdc2707cbe170bcfe2f15c9e130fcfe2913cbe150dcfe332dc5e1707cfe110fcfe2121cbe1b19cde0f0fcfe150bcfe130dcfe3f21c1e2d1dc9c2705cbe1509cfe2b21c9e110dcfe1507cfe130bcfc2505cbe0f0dcfe251bcbe0d0dcfe1f11cde1309cfe110bcfe231dcbe4f09a1e1307cfc2901cbe0f0bcfe1f0dcde1109cfe0d0bcfe0b0bcfe1b15cde372dc3e1107cfe0f09cfe2b1dc9e1105cfe1103cfe0d09cfe4739b9e0b09cfc3919c5e1915cde3735c1e0f05cfe0d07cfe0f03cfe432dbde0b07cfe0907cfe0d05cfe1715cde1f1dcbe0d03cfe0b05cfe2721c9e0905cfc2b0bc9e0b03cfe2b15c9e0b01cfe0903cfe0703cfe1b0dcde0901cfe5d2393e0701cfe1b09cde1f1bcbe2d23c7e271fc9e4f41b1e1513cdc370bc7e2521c9e1711cde2311cbe2117cbe1313cdc3111c7e3127c5e1d1bcbe190bcde271dc9e1511cde3d2fbfe2115cbe3731c1e2915c9c2b07c9e251fc9e1311cde1b1bcbe2113cbe150fcde331dc5e1111cde4d3bb3e2111cbe1709cde1707cde210fcbe130fcde2719c9e1f15cbc3509c7e2121c9e4b05a1e110fcde1d17cbe2717c9e130dcde0f0fcde492fb7e1507cde2715c9e251bc9e2923c7e110dcde2711c9 (by decide +kernel) n (by omega) (by omega) (shiftDvd hd 42500 (by decide) (by omega) (by decide))
      exact evens 8 44420 240 0xe1d0bd5c2507d1e2d17d1e1711d5e1d09d5e492fc3e1d07d5e1b0dd5e1511d5e1d1bd3e2d25cfe1311d5e1111d5e352fcbe1b0bd5c511dc5e170fd5c3d0fcde190dd5e1b09d5e311dcfe2117d3e150fd5e1b05d5e250dd3e250bd3e130fd5e170dd5e110fd5e2d23cfe291bd1e3f21c9e1909d5c2f0dcfe150dd5e271dd1e170bd5e412bc7e1905d5e130dd5e2b13d1e3117cfe110dd5e0f0dd5e150bd5e1d17d3e230dd3e6f4181e1707d5c2f1dcbe130bd5e1705d5e1509d5e3923cbe110bd5c2501d1e0f0bd5e352bcbe1507d5e1309d5e1d15d3e1917d3e1505d5e2719d1e1109d5c3919cbe1307d5e0f09d5e0d09d5e210bd3e1b15d3e1305d5e1107d5e1d13d3e1303d5e1301d5e0f07d5e391bcbe0d07d5e570999e211dd1c2d09cfe1103d5e0f05d5e1101d5e2d1bcfe0d05d5e0b05d5e0f03d5e5147b7e1f09d3e0f01d5e0d03d5e1913d3e0b03d5e2711d1e0d01d5c3111cde211bd1e0b01d5e0901d5e2523cfe3317cde3315cde2515d1e1513d3e1911d3e372dc9e1313d3e1d07d3e1f1bd1e3f01c1e2317d1c2d05cfe1711d3e3331c9e371bcbe190fd3e2511d1c2707cfe1511d3e3523cbe250fd1e2315d1e1311d3e453fbfe1111d3e1f19d1e1b1bd1c2f0fcde3129cbe5711a5e2313d1e150fd3e2b15cfe2b25cde170dd3e3d3bc3e130fd3e2311d1e2115d1e110fd3e0f0fd3e3729c9e150dd3c2f17cbe3923c9e1b19d1e230bd1e3127cbe130dd3e3b35c5e3323cbe150bd3e110dd3e1f15d1e0f0dd3e3517cbe2111d1e4729c1e130bd3c2303cfe2d1fcde2f19cde1b17d1e110bd3e1f13d1e4b35bde0f0bd3e0d0bd3e210bd1e2725cde1917d1e251bcfe1109d3e1f11d1e2717cfc2301cfe0f09d3e1b15d1e0d09d3e1107d3e1f0fd1c2b15cbe2715cfe4927bfe0f07d3e1f0dd1e1915d1e0d07d3e0b07d3e1f09d1e0f05d3c290bcde2711cfe1715d1e0d05d3e2517cfe0b05d3e2b1dcde1515d1e0d03d3e1913d1e1b11d1e0b03d3e0903d3e2515cfe3719c9e0b01d3c3103cde0901d3e2721cde1b0fd1e2513cfe1911d1e5b1595e1513d1e3927c7e1f1bcfe1b0dd1e1313d1e250fcfe250dcfe1711d1e190fd1c2f03cde2315cfe1b09d1e1b07d1e1d1bcfe1511d1e2b15cde190dd1e2117cfe170fd1e1311d1e3733c5e2927cbe1111d1e4f11b1 (by decide +kernel) n (by omega) (by omega) (shiftDvd hd 44420 (by decide) (by omega) (by decide))
    by_cases h240 : n < 48260
    ·
      exact evens 8 46340 240 0xe0d01dbc3517d1e2d1dd5e1b11d9e2911d7e211bd7e1d0fd9e431dcde2715d7e290fd7e1911d9e4339c9e2319d7e2517d7e1f1bd7e1711d9e1b0fd9c2b0fd3e1511d9e1311d9e372fcfe1d1bd7e432fcbe2b1dd5e190fd9e3513d3e1b1bd7e1b0dd9e2317d7e3d23cfe170fd9e4f41c1e270fd7c2703d5e150fd9e3329d1e130fd9e2513d7e270bd7c2d0dd3e271fd5e2117d7e1d19d7e170dd9e2d2dd1e2927d3e190bd9e3721d1e150dd9c3705d3e3d1dcfe130dd9e110dd9e250fd7e170bd9e5345bde2115d7e2d23d3e250dd7e271dd5e150bd9e1d17d7e2509d7e1709d9e130bd9c3109d3e110bd9e371dd1e1b17d7e2113d7e1509d9e2b15d5e230fd7e1917d7e251dd5e1309d9e1717d7e5103b3e1109d9e0f09d9e2111d7c3521cde1f13d7e2b11d5e1307d9e3117d3e1b15d7e231dd5e1107d9e210fd7e0f07d9e1305d9e1915d7e1d13d7e1f11d7c2709d3e1105d9c3105d3e1515d7e0f05d9e0d05d9e210bd7e1103d9c3d01d1e1f0fd7e2107d7e0f03d9e1f1dd5e0d03d9e1913d7e3d39c9e0f01d9e1f0dd7c330fd1e0d01d9e0b01d9e1b11d7e1513d7e1313d7e4b2dc5e2f15d3e2523d3e1f09d7e2319d5e1911d7e513bbfe1d0dd7e5709a9e1b0fd7c3b13cfe1711d7e2711d5e2323d3e1d0bd7e1511d7e4b25c5e1311d7e190fd7e1b0dd7e270dd5e270bd5e1d07d7e1d05d7e5741b9e170fd7c310dd1e1b0bd7e1f19d5e190dd7e150fd7e271fd3e2315d5e130fd7e110fd7e2d2dcfe3315d1e170dd7e190bd7e1b05d7e2f21d1e311dd1c2d0dd1e150dd7e1b19d5e1909d7e251fd3e130dd7c3115cfe110dd7e1907d7e2727d1e2311d5e1905d7e150bd7e1709d7e3f31c9e3717cfc2301d3e130bd7e1f15d5e1707d7e110bd7e0f0bd7e230dd5e1705d7e3127cfe1703d7e2309d5e1309d7e1507d7e1d15d5e5739b9e1109d7c290bd1e0f09d7e2725d1e1307d7e1503d7e1501d7e1b15d5e4945bfe1107d7e1305d7e1f11d5e0f07d7e0d07d7e1303d7e2f19d1e1105d7c3303d1e211dd3e1715d5e0f05d7e1103d7e0d05d7e631d95e1101d7e3d23cbe0f03d7e1f0dd5e1f1dd3e0d03d7e0b03d7e2f11d1e1f0bd5c3103d1e0d01d7e1b11d5e0b01d7e211bd3e331dcfc330fcfe1513d5e3d1bcbe1313d5e2b1dd1e1911d5e392bcbe1b0fd5e2721d1 (by decide +kernel) n (by omega) (by omega) (shiftDvd hd 46340 (by decide) (by omega) (by decide))
    exact evens 8 48260 240 0xe1301dfc2905d9e2d29d7e2309dde1101dfe3d3bcfe0f01dfe2305dde1f0fdde3533d3e2915dbe1b11dde2519dbe211bdbe210bdde3f31d1e1911ddc2b03d9e1d0fdde1711dde1511dde2913dbe3719d7c2703d9e2107dde1d1bdbe1b0fdde4735cde1f0bdde2517dbe1d0ddde2721d9e190fddc330bd7e2119dbe1f09dde170fdde290fdbe150fdde1b0ddde1d0bdde610fa7e1f19dbe1f05dde1f03dde290bdbe190ddde5709b9e1d09ddc2f0bd7e1b0bdde170ddde1b19dbe2117dbe150ddde130ddde3121d7e2513dbe190bdde1b09dde1d03dde3517d7e1f17dbe2f11d9e170bddc3113d5e1b07dde2f0dd9e150bdde1d17dbe130bdde1b05dde2313dbe311fd7e1b03dde1709dde1907dde1917dbe1717dbc3701d7e1509ddc2b09d7e1905dde1309dde1109dde2113dbe1903ddc3305d7e1901dde250bdbe1507dde1705dde2509dbe2507dbe1307dde3f29d1e1107ddc3501d7e1505dde1701dde1715dbe311bd7e230ddbe1305dde1503dde1d13dbe1105dde0f05dde1501dde210fdbe1303dde2719d9e1b13dbc3301d7e1103dde1301dde0f03dde1913dbe210ddbe4b45c5e1101dde1513dbe1f0fdbe0f01dde0d01dde210bdbe2519d9e3731d1e1b11dbc2705d7e2109dbe2b29d5e1f0ddbe1d0fdbe1911dbe532dc5e2b1fd7e310fd7e1711dbe2319d9e1511dbe3923d3e1b0fdbe3f21d1e1d0ddbc4301d3e1f09dbe2f25d5e1b1bd9e190fdbe1f07dbc4117d1e1f05dbe1d0bdbe170fdbe3f1dd1e2317d9e150fdbe130fdbe1f19d9e1d09dbc3509d5e190ddbe3b29d1e1b0bdbe1d07dbe1d19d9e331dd5e170ddbe1d03dbe2b1bd7e1b19d9e150ddbe190bdbe130ddbe2709d9e2121d7c3507d5e1b07dbe372dd1e170bdbe251fd7e1909dbe2b25d5e1b03dbe150bdbe1d17d9e2f21d5e130bdbe110bdbe1709dbe5751b9e1b17d9c4113d1e1905dbe1f15d9e1509dbe1903dbe1707dbe3315d5e1309dbe211fd7e1109dbe3311d5e1705dbe1507dbe271bd7e6f3191e1703dbc2909d5e1307dbe1b15d9e1505dbe1107dbe0f07dbc3f13d1e1915d9e1503dbe1305dbe1715d9e1501dbe251bd7e1105dbe1f11d9e0f05dbc3b09d3e2b0dd7e2b21d5e1301dbe1103dbe3115d5e3b35cde0f03dbe0d03dbe1101dbe3b1dd1e2717d7e2913d7e0f01dbc2d05d5 (by decide +kernel) n (by omega) (by omega) (shiftDvd hd 48260 (by decide) (by omega) (by decide))
  by_cases h960 : n < 57860
  ·
    by_cases h480 : n < 54020
    ·
      by_cases h240 : n < 52100
      ·
        exact evens 8 50180 240 0xe1501e3c3101dde2509e1e230de1e1301e3e3127dbe1101e3c4119d7e2505e1e2917dfe3325dbe1b11e1e230be1e211bdfe1911e1e1711e1e210de1c2d01dde1f1bdfe2309e1e2b29dbe1d1bdfe1d0fe1e3315dde2307e1e3d3bd3e210be1e1f0de1e1b0fe1e3917dbe3313dde3729d9e190fe1c371bd7e170fe1e2721dde1d0de1e2517dfe1f0be1e330ddde2107e1e392fd7e1f19dfe1b0de1e2105e1e351fdbe2103e1e1f09e1e190de1c3113d9e3115dde170de1e150de1e3123dbe1f07e1e2b1ddde1b0be1e2117dfe1d09e1e1f05e1e271fdde2927dbe190be1e1f01e1e1f17dfc2b09dbe170be1e1b09e1e150be1e1d17dfe251fddc3505dbe1d05e1e1917dfe1909e1e2f15dde1b07e1e3d27d7e1d01e1e1709e1e4939cfc2f07dbe1509e1e1309e1e1907e1e352fd7e2d17dde4325d5e1b03e1e2d23dbe1707e1e1b01e1e1905e1e2113dfe1507e1e5729c9e1307e1c3b0bd9e1903e1e1705e1e2f0bdde5d4bbfe1901e1e231ddde1505e1e3513dbe1703e1e1305e1e1105e1e1d13dfe211ddde1701e1e1503e1c2905dbe1b13dfe1f1ddde1303e1e1913dfe1103e1e2b15dde3127d9e210fdfe2d0fdde1301e1e2917dde311bdbe1101e1e0f01e1e2d0bddc3b07d9e2b13dde3f29d5e1b11dfe2d1fdbe211bddc2703dbe1911dfe2523dbe1711dfe2b11dde1f1bdde1d0fdfe2921dbe3f39d1e1f0ddfc431fd3e1b1bdde2319dde1b0fdfe3117dbe2913dde2b0ddde2d1ddbe190fdfe1d0ddfe2715dde170fdfe150fdfe3115dbe3719d9e2911ddc3905d9e1b0ddfe1f19dde2521dbe1d0bdfe2317dde732d8de190ddfe2d1bdbe2515dde1b19dde170ddfe310fdbe150ddfe3711d9e2117ddc3507d9e290bdde2711dde2909dde190bdfe2d2dd7e2315dde1b09dfe492fcfe170bdfe3331d5e270fdde150bdfe130bdfc2d09d9e1909dfc3505d9e1b17dde270ddde1917dde2d17dbe1709dfc3107d9e270bdde1907dfe1509dfe1f15dde1309dfe211fdbe250fdde2f21d9e1707dfc3119d5e1d15dde2311dde251ddbe1507dfe250ddde1b15dde1307dfe1107dfe1915dde1715dde1f13dde391bd7e1505dfc3d1dd3e2111ddc3717d5e1305dfe432dd1e1105dfe1503dfe211ddbe230ddde2d0ddbe251bdbe1303dfe1f11dde210fdde1103dfe0f03dfe4f39c9 (by decide +kernel) n (by omega) (by omega) (shiftDvd hd 50180 (by decide) (by omega) (by decide))
      exact evens 8 52100 240 0xe1301e7c3d05dfe2723e1e1b11e5e1911e5e211be3e2719e3e230de5e1f1be3e1d1be3e3d25dde2b21e1e1f0fe5e2917e3e2b15e3e4729d9e2519e3c3f0fdde1d0fe5e3319e1e2d11e3e3523dfe1b0fe5e332ddde190fe5e3533dbe2717e3e1f0de5e2b13e3e2d0fe3e210be5e2721e1e3317e1c3b03dfe1d0de5e3f1ddde1d19e3e2517e3e2521e1e1b0de5e1f0be5e2d0be3e190de5e170de5e2715e3e2913e3e2317e3e7f4181e1d0be5c3705dfe2b0fe3e1f09e5e3313e1e2117e3e1b0be5c3d0ddde2515e3e2927dfe190be5e2b1de1e170be5e1d17e3e1b17e3e2f19e1e2b0be3c3703dfe2315e3e1b09e5e2b09e3e290fe3e1d07e5e6335c5e1909e5e2513e3e2115e3e1709e5e1509e5e514bcbe1b07e5e4719d9e1f15e3c3717dbe2d19e1e271de1e1907e5e290be3e1b15e3e1b05e5e1707e5e4927d7e1507e5e2f15e1e251de1e2113e3e1905e5e4f39d1e270de3c4101dde2d17e1e1705e5e1f13e3e250fe3e1505e5e1305e5e270be3e1d13e3e271be1e1f1de1e1703e5e1913e3e2111e3e2f11e1e1503e5c2b03dfe1303e5e1701e5e2705e3e2923dfe1f11e3c2d0ddde1501e5e250be3e452dd7e1301e5e1101e5e210fe3e230de3e2719e1e1b11e3c2d01dfe1911e3e2b15e1e2917e1e2507e3e1f0fe3e3325dde230be3e2503e3e210de3e2b29dde3f1ddbe1d0fe3e2d0fe1e670999e2309e3c2f0bdde1b0fe3e2319e1e1f0de3e190fe3e170fe3e4b25d5e2d0be1e352bdbe2305e3e2b11e1e1d0de3e3927dbe2109e3e1f19e1e1f0be3c3911dbe1b0de3e1b19e1e2b0fe1e2107e3e190de3e4335d5e170de3e1d0be3e1f09e3e2b0de1e2121dfe2103e3e2101e3e4f31d1e1b0be3c4115d9e1f07e3e2b09e1e1d09e3e190be3e1f17e1c3519d9e170be3e150be3e1d17e1e2315e1e1b09e3e1d07e3e1f01e3e2711e1e2513e1c2f07dde1909e3e3331d9e1d05e3e3923dbe1709e3e2b25dde1509e3e1d03e3e270fe1e1f15e1e1d01e3e1907e3e1b05e3c3105dde1d15e1c390ddbe1707e3e1b15e1e1b03e3e1507e3e1307e3e331ddde1b01e3e2d2bdbe250fe1e2311e1e1705e3e1903e3e1f13e1e2709e1e1505e3c3103dde1305e3e2705e1e1703e3e391fdbe2111e1e5335cde1b13e1e1503e3e1701e3e4f25d1e1303e3e1103e3e2923dde1f11e1 (by decide +kernel) n (by omega) (by omega) (shiftDvd hd 52100 (by decide) (by omega) (by decide))
    by_cases h240 : n < 55940
    ·
      exact evens 8 54020 240 0xe310de7c3d19dfe1f0fe9e230de9e250be9e310be7e1d0fe9e4b45d5e1b0fe9e2917e7e311de5e2705e9e210de9e2d13e7e2509e9e2701e9e230be9c3d0fe1e1f19e7e1f0de9e2717e7e391fe3e2507e9e4b1ddde1d0de9e3523e3e210be9e1b0de9e190de9e2517e7e2b13e7e3f21e1e2503e9c3705e3e1f0be9e5b39d1e2307e9e2d0fe7e2109e9c390fe1e1d0be9e2117e7e2d1de5e2305e9e1b0be9e1d17e7e190be9e1f09e9e2107e9c4313dfe2515e7e2301e9e2d2de1e2d0be7e1d09e9e2b1de5e2105e9e392fdfe1f07e9e1b09e9e2911e7e2d07e7e1909e9e1709e9e2115e7c390de1e1d07e9e1f05e9e1f15e7e2513e7e1d15e7e432ddde1b07e9e290fe7e1f03e9e271de5e1907e9e3917e3e1707e9e1f01e9e2b09e7c350de1e251de5e1b05e9e1d03e9e2113e7e2511e7e231de5e1905e9e2d23e3e1d01e9e1705e9e1505e9e1d13e7e1b13e7e3f11e1e2311e7c3101e3e1903e9e1b01e9e270de7e250fe7e1703e9c2f01e3e1503e9e2907e7e1901e9e5b2dd1e2905e7e2903e7e1f11e7e1701e9e230fe7c330be1e1501e9e1301e9e1b11e7e392bdfe2709e7e634dc5e1f1be5e210fe7e2d29e1e2719e5e2707e7e250be7e230de7e876979e1f0fe7c3313dfe2703e7e2b29e1e2519e5e1d0fe7e2509e7e2b15e5e1b0fe7e190fe7e230be7e2319e5e4521dde2507e7e2f27e1e3721e1e1f0de7c4d01dde2505e7e1f19e5e2309e7e210be7e1d0de7e4325dde2521e3e3513e3e1b0de7e4f45d1e190de7e352bdfe1f0be7e6f1191e2109e7c3307e1e2305e7e2715e5e2d1de3e1d0be7e2303e7c3107e1e2301e7e2107e7e1b0be7e2f25e1e1f17e5e190be7e170be7e3f39d9e2105e7c4511dde1d09e7e371de1e1f07e7e2103e7e3123e1e2315e5e1b09e7e2d1be3e231fe3e3321e1e1909e7e1d07e7e1709e7c3503e1e2513e5c4301dfe1f03e7e1f15e5e1b07e7e5d3fcbe1d05e7e1b15e5e271de3e1907e7e2313e5e4341d5e1707e7e1507e7e1b05e7e3719e1e2511e5c3103e1e1d01e7e2725e1e1905e7e291be3e1b03e7e4315dde1705e7e5523d3e1505e7e2311e5e1b01e7e1903e7e1b13e5e2f21e1e271be3c2f0ddfe1703e7e331de1e1901e7e1503e7e1303e7c3115dde3327dfe251be3e1701e7e1f11e5e2d15e3e3d13dfe1501e7e3711e1 (by decide +kernel) n (by omega) (by omega) (shiftDvd hd 54020 (by decide) (by omega) (by decide))
    exact evens 8 55940 240 0xe2901edc3d25dfe2521e9e1f0dede2707ede3d1be7e1d0dede1b0dede2509ede2d13ebe3325e7e2705ede390de9e2517ebe210bedc5909dfe2703edc3505e7e2507ede2309ede1f0bede2117ebe1f17ebc3305e7e1d0bede2927e7e1b0bede3319e9e2109ede3d17e7e2307ede3711e9e2503edc4109e5e251fe9e1f09ede2501ede2913ebe370fe9e2305ede1d09ede4523e3e2315ebe1b09ede1909ede3d13e7e2303ede3709e9e1f07edc3b23dfe2105ede2301ede291de9e3123e7e1d07ede3b25e5e2d1be9e2513ebe1b07ede1f05ede1907ede391be7e5135dbe2f19e9e2101edc3301e7e1d05ede231de9e1f03ede2113ebe3b15e7e1b05ede1f13ebe1d13ebe1905ede1705ede1d03ede2d23e7e291be9e3f31e1e3115e9c4103e5e1b03ede3311e9e1d01ede352fe3e1903edc3f11e3e1703ede3917e7e2111ebe1b01ede251be9e250febe1f11ebe6f09a1e1901edc5311dfe211be9e1701ede1501ede2523e7e230febe5345d5e330be9e311fe7e3111e9e3309e9e250debe210febe331de7e2719e9e2b17e9c3109e5e1f0febe2b29e5e2d15e9e1d0febe1b0febe5b35d5e2f1fe7e250bebe3733e1e2319e9e2917e9e390be7e210debe1f19e9e311de7c3507e5e310be9e2b15e9e1f0debe2d1fe7e2717e9e3325e5e1d0debe513fd7e1b0debe3f2de1e3f23e3e210bebe2517e9e6f11b1e2309ebc4f13dfe2d11e9e2f0de9e1f0bebe311be7e2b27e5c3505e5e2117e9e1d0bebe2109ebe2715e9e1b0bebe190bebe2d0fe9e2f09e9e271fe7c3703e5e1f09ebe2b11e9e2515e9e2107ebe2f1be7e4b2ddde1d09ebe211fe7e2b1de7e2315e9e1b09ebe3927e3e1909ebc3b1ddfe2115e9c4113e1e2911e9e1f15e9e1d15e9e1d07ebe2d09e9e2b25e5e1f05ebe3117e7e1b07ebe2b0de9e2d05e9e1907ebe1707ebe2711e9e1d05ebc310de3e251de7e2725e5e2b0be9e5123dbe1b05ebe3b0de5e211de7e1d03ebe1905ebe2b09e9e1705ebe291be7e270fe9e5f31d1e1b03ebc3b09e3e331fe5e2311e9e2b03e9e1903ebe290be9c4f09dfe1703ebe1503ebe2111e9e270de9e2f15e7e251be7e1901ebe1f11e9e3111e7c4715dfe1701ebe1b11e9e1501ebe211be7e270be9e331de5e250de9e310fe7e2903e9e3f25e1e210fe9e413bdbe2719e7e2709e9 (by decide +kernel) n (by omega) (by omega) (shiftDvd hd 55940 (by decide) (by omega) (by decide))
  by_cases h480 : n < 61700
  ·
    by_cases h240 : n < 59780
    ·
      exact evens 8 57860 240 0xe1d0bf1c4919e5e3305efe2309f1e310defe3d2fe7e2507f1c5505e5e2715efe3523ebe2109f1e3715ede2f0fefe310befe2515efe1f09f1e2307f1c3715e7e1d09f1e1b09f1e2115efe2913efe390dede2b1dede2107f1e3107efe390bede2305f1e2b11efe2d0fefe1f07f1e3729e9e431be9c3301ebe1d07f1e271dede1b07f1e2513efe251dede231dede2911efe392fe7e2313efe1f05f1e2b0fefe2113efe2103f1e3f21e9e1d05f1c4105e9e2711efe1b05f1e1905f1e2d0befe1f03f1e3315ede3117ede290fefe2511efe3709ede1d03f1e351febe2d09efe1f01f1e1b03f1c4103e9e1903f1e4311e9e2111efe2d07efe1d01f1c3509e9e290defe2523ebe2d05efe1b01f1e3b23e9e250fefe1901f1e1701f1e2b09efc3d05e9e4335e3e3311ede230fefe290befe2d17ede432de5e2b07efe210fefe3113ede2719ede1f0fefe1d0fefe250defe6759c9e2909efc3507e9e270befe2319ede2b01efe5d3fd7e230defe330dede3111ede2907efe2d15ede4f2de1e210defe250befe2709efe3f19e9e1f0defc3b03e9e1d0defe3309ede2717ede2903efe230befe2b15ede2707efe4d23e3e2509efe2f11ede2d13ede210befe2317ede8f7171e2705efc3105e9e1f0befe3f15e9e2309efe1d0befe1b0befc3703e9e2f0fede553bdbe2701efe2715ede2109efe251febe2505efe3721e9e2307efc3d29dfe1f09efe2f0dede3b27e7e2503efe1d09efe2315ede1b09efe2107efe2305efe1f15ede2f0bede4d17e3e3729e7c3f09e7e1f07efc3b0be7e2303efe2f09ede2105efe1d07efe2d0dede5b45d5e1b07efe1907efe2b0fede2f05ede1f05efe2103efe2313ede3f39e1e2d0bedc370be7e1d05efe2711ede2101efe3117ebe1b05efe2b0dede1905efe3d33e3e351fe9e371de9e2511ede1d03efe1f01efe4f21e1e2d19ebc3713e5e1b03efe2311ede270fede1903efe1703efc4907e5e2111ede251bebe2923e9e1f11ede1b01efe211bebe250fede2f21e9e1901efc3509e7e1701efe270dede3917e9e2d17ebe230fede2b05ede2f15ebe410fe7e2b03ede2b01ede210fede3923e7e250dede3719e9e1f0fedc4707e5e1d0fede2b21e9e2907ede491fe3e3d1de7e230dede2319ebe3127e7e2905ede2709ede250bede2917ebe210dede2721e9 (by decide +kernel) n (by omega) (by omega) (shiftDvd hd 57860 (by decide) (by omega) (by decide))
    exact evens 8 59780 240 0xe2107f5c4311ebe3305f3e2701f5e1f07f5e310bf3e1d07f5e2305f5e2503f5e2513f3e3b1defe3729ede2313f3e2113f3e2105f5e6739d9e2501f5c3f07ede2303f5e1f05f5e3f15efe3107f3e1d05f5e1b05f5e2f0bf3e5127e7e2103f5e2301f5e2d0df3e3103f3e3101f3e2f19f1e1f03f5c4b07ebe2f09f3e3329ede1d03f5e290ff3e1b03f5e3b25ede3117f1e2d0bf3e2b0df3e1f01f5e3121efe351fefe270ff3e4f41e1e1d01f5c5b1fe3e3d15efe1b01f5e1901f5e250ff3e290df3c430debe2b0bf3e3d2bebe230ff3e2b29ede3115f1e210ff3e1f0ff3e2719f1e270df3c4515e9e2519f1e2319f1e2b09f3e290bf3e351defe4315ede250df3e2d03f3e2721efe2f15f1e2d01f3e3d0fefe230df3e4729e9e270bf3c3f0debe210df3e3f1dede1f0df3e3d0befe2b05f3e430dede2d15f1e250bf3e2717f1e3b21ede2b03f3e2907f3e2709f3e6751d1e230bf3c4705ebe2b27ede2b15f1e2b1fefe210bf3e2905f3e3325ede1f0bf3e1d0bf3e2707f3e4b1de9e2915f1e2903f3e331befe2f11f1e2309f3c3103ede2901f3e2715f1e2705f3e2507f3e2109f3c4505ebe2515f1e352bebe1f09f3e2315f1e1d09f3e311befe2307f3e3731e9e2505f3c3501ede2701f3e3721ede3319efe2107f3e3323ede2b25ede291defe2503f3e1f07f3e2b11f1e271defe1d07f3e1b07f3c330bebe2501f3c3b13e9e2105f3e3331e9e2303f3e2d1befe2113f1e635dcde1f05f3e3907efe3711efe3f11ede1d05f3e2103f3e1b05f3e2711f1e3f0fedc3909ebe2f19efe3321ede1f03f3e291befe2101f3e7305a5e290ff1e1d03f3e271befe2311f1e1b03f3e1903f3e1f01f3e1f11f1e2723edc3b07ebe270ff1e371dede1d01f3e4d1be7e3709efc3911e9e1b01f3e4927e7e1901f3e2f21ede3115efe350fefe331fede3f29e9e230ff1c3707ebe3d0fede270df1e210ff1e2d17efe1f0ff1e3b15ede3311efe412fe7e2519efe2b21ede250df1e3113efe432de7e4719e9e2b17efc3905ebe270bf1e230df1e330fefe3507efe3505efe331dede210df1e2917efe2d15efe1f0df1e1d0df1e4923e7e2f13efe2709f1e2717efc471be5e2d1fede332de9e230bf1e2517efe2b15efe3b0dede2317efe2117efe210bf1e3b09ede3309efe2d13efe1f0bf1e7f21a1 (by decide +kernel) n (by omega) (by omega) (shiftDvd hd 59780 (by decide) (by omega) (by decide))
  by_cases h240 : n < 63620
  ·
    exact evens 8 61700 240 0xe2311f7c4d05efe1f03f9e2301f9e1d03f9e4527efe2d0df7e3b05f5e390ff5e290ff7e2101f9e3735ede2d19f5e410ff3e3121f3e1f01f9e270ff7c3f17ede1d01f9e1b01f9e332fefe250ff7e2f21f3e3315f5e230ff7e210ff7e390bf5e2719f5e290df7e3d17f3e3527f1e3f21f1e370ff5c5909ebe2b0bf7e4f1dede270df7e391bf3e2d17f5c4d19ebe3511f5e493fe7e250df7e370df5e3d15f3e290bf7e230df7e5721e9e210df7c3d0defe3f29efe2f15f5e2917f5e4523efe270bf7e4b25ede2717f5e3d13f3e2517f5e3311f5e2909f7e250bf7e2d15f5e4739e9e3707f5c3303f1e230bf7e3705f5e3703f5e210bf7e1f0bf7e2b15f5e2f13f5e2907f7e330ff5e3325f1e3111f5e3917f3e2509f7e4f31e9e3f27efc4113ede3723f1e2715f5e2309f7e4913efe2515f5e2315f5e2109f7e3d0bf3e1f09f7e2f11f5e310ff5e2507f7e2b13f5e6f51d1e2705f7c532fe3e330bf5e2b25f1e2307f7e311bf3e2913f5c4701efe2d11f5e2107f7e2505f7e3309f5e1f07f7e1d07f7e451defe3721f1e2513f5c3b09efe2305f7e2b11f5e3715f3e2503f7e310bf5e3305f5e2105f7e2d1bf3e2d0ff5e2f0df5e1f05f7e451befe1d05f7c4105efe3109f5c4303efe3529efe2711f5e3713f3e2103f7e2b0ff5e5b25e5e2301f7e251bf3e1f03f7e2311f5e2111f5e1d03f7e1b03f7e3f39e9e2101f7c4301efe3103f5e2f09f5e3101f5e3117f3e1f01f7e2b0df5e270ff5e3513f3e1d01f7e4b11ede1b01f7e3907f3e250ff5e2f21f1e2b29efc3f03efe230ff5e2f05f5e210ff5e3527efe2b0bf5c3b0fede2f03f5e553be3e3115f3e270df5e3313f3e2d17f3e2d07f5e2721f1e370bf3c3705efe250df5e2b09f5e311ff1e350ff3e2d05f5e230df5e2f15f3e3127efe210df5e1f0df5e270bf5e2917f3e2b07f5e872999e2909f5c3d01efe2717f3e331df1e250bf5e2517f3e2317f3e2b05f5e2b27efe350bf3e230bf5e2709f5e2907f5e3d1fefe210bf5e3719f1e1f0bf5c3303efe271ff1e2b01f5e2509f5e3507f3e2905f5e5b45dde2707f5e2d13f3e3f1befe2309f5e2715f3e310ff3e2903f5e5f21e1e2109f5c4b17e9e2507f5e1f09f5e1d09f5e3523efe3d27edc3f13ebe3309f3e693fd7e2307f5e2b1df1e2703f5e2913f3e2505f5e4f21e9 (by decide +kernel) n (by omega) (by omega) (shiftDvd hd 61700 (by decide) (by omega) (by decide))
  exact evens 8 63620 240 0xe270dfbc4d19efe2d17f9e3b05f9e250dfbe3103fbe230dfbe431df5e2d09fbe311ff7e3101fbe3f21f5e2917f9e290bfbe2717f9e3f31f1e2f05fbc4b19efe3511f9e2f15f9e270bfbe2d07fbe3909f9c3f0bf3e2f03fbe250bfbe431bf5e370df9e230bfbe210bfbe2909fbe4f41e9e2d05fbc4113f1e2b07fbe2b15f9e3919f7e392bf3e2709fbe3325f5e2915f9e2d03fbe2f13f9e2715f9e2509fbe2907fbe2b05fbe3709f9e2309fbc5311efe2109fbe2f25f5e2d13f9e491bf3e2707fbe2b25f5e2b03fbe3917f7e2905fbe3705f9e2b13f9e2507fbe3703f9e2f11f9e2b01fbc3b09f3e2307fbe330df9e2705fbe2107fbe1f07fbe4315f5e2513f9e2d2bf3e2d11f9e3331f1e2505fbe3d27f3e2901fbe4f11f1e2703fbc5705efe2305fbe2b11f9e310df9e2d1bf7e2105fbc411fede1f05fbe2503fbe2701fbe3309f9e2d23f5e291bf7e2d0ff9e2711f9e2303fbc490bf1e2511f9e2311f9e2501fbe2103fbe4115f5e3b1df5e1f03fbe1d03fbe2f19f7e3305f9e2301fbe3927f3e3109f9c3d05f3e290ff9c4301f3e2101fbe3301f9e3121f5e4d27efe1f01fbe634ddde1d01fbe3117f7e250ff9e2b0df9e230ff9e3d33efe2719f7e2f09f9e2d0bf9c3705f3e3315f7e2b21f5e290df9e3513f7e3103f9e5325ede4519f3e3d23f3e2f07f9e270df9e2b0bf9e2d17f7e2d09f9e7f11b1e250df9c3d0df1e391bf5e230df9e210df9e3127f3e290bf9c5305efe431bf3e2917f7e2d07f9e2b09f9e2717f7e2517f7e270bf9e2f01f9e4515f3c5303efe2d1ff5e332df1e250bf9e3113f7e2909f9e331df5e230bf9e4513f3e210bf9e3f0df5e2d03f9e3923f3e2b15f7e2709f9e3f0bf5c4507f1e2d01f9e2b05f9e2907f9e411bf3e2509f9e3b15f5e2715f7e450bf3e2515f7e2309f9e2b03f9e2d13f7e2109f9e1f09f9e2905f9c4307f1e2d1df5e2b01f9e2d25f3e6d4bd7e2507f9e2b1df5e492fede310ff7e2903f9e2705f9e2307f9e2913f7e311bf5e5f41e1e2107f9c4d09efe1f07f9e3b11f5e2505f9e2513f7e2703f9c3909f1e2f0ff7e3d3bebe3721f3e2305f9e2b11f7e3123f3e3913f5e2701f9e2105f9c3d11efe3517f5e1f05f9e1d05f9e2d0ff7e2b1bf5e3b0df5e2303f9e2d23f3e2501f9e6b29dde271bf5e2923f3e2103f9e5729e9 (by decide +kernel) n (by omega) (by omega) (shiftDvd hd 63620 (by decide) (by omega) (by decide))

end SqRows

namespace SqRows
set_option maxHeartbeats 3000000 in
theorem odd_done (n : ℕ) (h : n%2=1) : Sol n := by
  by_cases h0 : n%6=3
  · apply solveLarge 1 1 (by decide) (Or.inl (by decide)) (Or.inl rfl)
    · norm_num; omega
    · unfold Clear; norm_num; omega
    · exact ⟨(4*(n:ℤ)-3)/3,by norm_num;omega⟩
  by_cases h1 : n%6=5
  · by_cases hu : n<243
    · exact odd5 n (by omega) hu (by omega)
    apply solveLarge 3 1 (by decide) (Or.inl (by decide)) (Or.inl rfl)
    · norm_num;omega
    · unfold Clear;norm_num;omega
    · exact ⟨(4*(n:ℤ)-83)/3,by norm_num;omega⟩
  have H : n%54=1 ∨ n%54=7 ∨ n%54=13 ∨ n%54=19 ∨ n%54=25 ∨ n%54=31 ∨ n%54=37 ∨
      n%54=43 ∨ n%54=49 := by omega
  rcases H with g|g|g|g|g|g|g|g|g
  ·
    by_cases hu : n<839523
    · exact odd1 n (by omega) hu (by omega)
    apply solveLarge 23 3 (by decide) (Or.inl (by decide)) (Or.inr rfl)
    · norm_num;omega
    · unfold Clear;norm_num;omega
    · exact ⟨8*((n:ℤ)/54)+(-10365),by norm_num;omega⟩
  ·
    by_cases hu : n<250563
    · exact odd7 n (by omega) hu (by omega)
    apply solveLarge 17 3 (by decide) (Or.inl (by decide)) (Or.inr rfl)
    · norm_num;omega
    · unfold Clear;norm_num;omega
    · exact ⟨8*((n:ℤ)/54)+(-3093),by norm_num;omega⟩
  ·
    by_cases hu : n<43923
    · exact odd13 n (by omega) hu (by omega)
    apply solveLarge 11 3 (by decide) (Or.inl (by decide)) (Or.inr rfl)
    · norm_num;omega
    · unfold Clear;norm_num;omega
    · exact ⟨8*((n:ℤ)/54)+(-541),by norm_num;omega⟩
  ·
    by_cases hu : n<1875
    · exact odd19 n (by omega) hu (by omega)
    apply solveLarge 5 3 (by decide) (Or.inl (by decide)) (Or.inr rfl)
    · norm_num;omega
    · unfold Clear;norm_num;omega
    · exact ⟨8*((n:ℤ)/54)+(-21),by norm_num;omega⟩
  ·
    apply solveLarge 1 3 (by decide) (Or.inl (by decide)) (Or.inr rfl)
    · norm_num;omega
    · unfold Clear;norm_num;omega
    · exact ⟨8*((n:ℤ)/54)+(3),by norm_num;omega⟩
  ·
    by_cases hu : n<7203
    · exact odd31 n (by omega) hu (by omega)
    apply solveLarge 7 3 (by decide) (Or.inl (by decide)) (Or.inr rfl)
    · norm_num;omega
    · unfold Clear;norm_num;omega
    · exact ⟨8*((n:ℤ)/54)+(-85),by norm_num;omega⟩
  ·
    by_cases hu : n<85683
    · exact odd37 n (by omega) hu (by omega)
    apply solveLarge 13 3 (by decide) (Or.inl (by decide)) (Or.inr rfl)
    · norm_num;omega
    · unfold Clear;norm_num;omega
    · exact ⟨8*((n:ℤ)/54)+(-1053),by norm_num;omega⟩
  ·
    by_cases hu : n<390963
    · exact odd43 n (by omega) hu (by omega)
    apply solveLarge 19 3 (by decide) (Or.inl (by decide)) (Or.inr rfl)
    · norm_num;omega
    · unfold Clear;norm_num;omega
    · exact ⟨8*((n:ℤ)/54)+(-4821),by norm_num;omega⟩
  ·
    by_cases hu : n<1171875
    · exact odd49 n (by omega) hu (by omega)
    apply solveLarge 25 3 (by decide) (Or.inl (by decide)) (Or.inr rfl)
    · norm_num;omega
    · unfold Clear;norm_num;omega
    · exact ⟨8*((n:ℤ)/54)+(-14461),by norm_num;omega⟩

theorem even_done (n : ℕ) (hn : 0 < n) (h : n%2=0) (h16 : ¬16 ∣ n) : Sol n := by
  by_cases hs : n < 4096
  · exact ev2 n (by omega) hs (by omega)
  by_cases hx : n%8=4 ∧ n < 65536
  · exact ev4100 n (by omega) hx.2 (by omega)
  by_cases h0 : n%3=0
  · by_cases h4 : n%8=4 ∧ n%32≠28
    · apply solveLarge 4 1 (by decide) (Or.inr h) (Or.inl rfl)
      · norm_num;omega
      · unfold Clear;norm_num;omega
      · exact ⟨(4*(n:ℤ)-258)/3,by norm_num;omega⟩
    apply solveLarge 2 1 (by decide) (Or.inr h) (Or.inl rfl)
    · norm_num;omega
    · unfold Clear;norm_num;omega
    · exact ⟨(4*(n:ℤ)-18)/3,by norm_num;omega⟩
  by_cases h2 : n%3=2
  · by_cases h4 : n%8=4 ∧ n%32≠28
    · apply solveLarge 12 1 (by decide) (Or.inr h) (Or.inl rfl)
      · norm_num;omega
      · unfold Clear;norm_num;omega
      · exact ⟨(4*(n:ℤ)-20738)/3,by norm_num;omega⟩
    apply solveLarge 6 1 (by decide) (Or.inr h) (Or.inl rfl)
    · norm_num;omega
    · unfold Clear;norm_num;omega
    · exact ⟨(4*(n:ℤ)-1298)/3,by norm_num;omega⟩
  have h3 : n%3=1 := by omega
  by_cases hl : n < 65536
  · by_cases hu : n<10000
    · apply evenWindow n h h16 h3 8 (by decide) (by decide) (by decide) (by omega) <;> norm_num <;> omega
    apply evenWindow n h h16 h3 10 (by decide) (by decide) (by decide) (by omega) <;> norm_num <;> omega
  obtain ⟨k,hp,hr,ht,hk,hu⟩ := chooseWindow n (if n%32=28 then 2 else 0)
    (by omega) (by split <;> simp)
  split at hr <;> apply evenWindow n h h16 h3 k hp (by omega) ht (by omega) hk hu

theorem solve_all (n : ℕ) (hn : 0<n) : Sol n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    by_cases hd : 16 ∣ n
    · obtain ⟨l,rfl⟩ := hd
      obtain ⟨w,x,y,z,k,E,b,c,d,e,f,g,j⟩ := ih l (by omega) (by omega)
      refine ⟨4*w,4*x,4*y,4*z,2*k,?_,by omega,by omega,by omega,by omega,by omega,?_,?_⟩
      · push_cast; linear_combination 16*E
      · linear_combination 4*g
      · nlinarith
    by_cases p : n%2=1
    · exact odd_done n p
    exact even_done n hn (by omega) hd
end SqRows

open OMA.S_oeis_a272620
theorem OMA.solution : type_of% @OMA.S_oeis_a272620.main := by
  intro n hn
  unfold a
  have fin : {t : ℤ × ℕ × ℕ × ℕ | P n t.1 t.2.1 t.2.2.1 t.2.2.2}.Finite := by
    apply ((Set.finite_Icc (-(n:ℤ)) n).prod ((Set.finite_Iic n).prod
      ((Set.finite_Iic n).prod (Set.finite_Iic n)))).subset
    rintro ⟨w,x,y,z⟩ h
    change P n w x y z at h
    obtain ⟨hw,_,_,_,_,e⟩ := h
    have hx : (x:ℤ)≤n := by nlinarith [sq_nonneg w,sq_nonneg (y:ℤ),sq_nonneg (z:ℤ)]
    have hy : (y:ℤ)≤n := by nlinarith [sq_nonneg w,sq_nonneg (x:ℤ),sq_nonneg (z:ℤ)]
    have hz : (z:ℤ)≤n := by nlinarith [sq_nonneg w,sq_nonneg (x:ℤ),sq_nonneg (y:ℤ)]
    have := abs_le.mp hw
    exact ⟨⟨by change -(n:ℤ) ≤ w; omega,by change w ≤ (n:ℤ);omega⟩,
      by change x≤n;omega,by change y≤n;omega,by change z≤n;omega⟩
  apply (Set.ncard_pos fin).mpr
  obtain ⟨w,x,y,z,k,q,wx,xw,hy,yx,yz,lin,lt⟩ := SqRows.solve_all n hn
  refine ⟨(w,x.toNat,y.toNat,z.toNat),?_⟩
  change P n w x.toNat y.toNat z.toNat
  unfold P
  rw [show (x.toNat:ℤ)=x by omega,show (y.toNat:ℤ)=y by omega,show (z.toNat:ℤ)=z by omega]
  exact ⟨abs_le.mpr ⟨wx,xw⟩,by omega,by omega,by omega,⟨k,by rw [lin,pow_two]⟩,q⟩

