import OMAReductions.R_oeis_a003679_R2

namespace TernaryPentagonal

/- Use four coordinates modulo simultaneous translation. The six weights are
   attached to the edges 01, 02, 03, 12, 13, 23. Setting the last coordinate
   to zero recovers an ordinary ternary form. -/

abbrev V := Fin 4 → ℤ

structure Weights where
  a : ℤ
  b : ℤ
  c : ℤ
  d : ℤ
  e : ℤ
  f : ℤ

def Weights.form (w : Weights) (x y : V) : ℤ :=
  w.a * (x 0 - x 1) * (y 0 - y 1) + w.b * (x 0 - x 2) * (y 0 - y 2) +
    w.c * (x 0 - x 3) * (y 0 - y 3) + w.d * (x 1 - x 2) * (y 1 - y 2) +
    w.e * (x 1 - x 3) * (y 1 - y 3) + w.f * (x 2 - x 3) * (y 2 - y 3)

/-- The determinant on the first three coordinates, expanded over spanning trees. -/
def tree {R : Type*} [CommSemiring R] (a b c d e f : R) : R :=
  a * b * c + a * b * e + a * b * f + a * c * d +
    a * c * f + a * d * e + a * d * f + a * e * f +
    b * c * d + b * c * e + b * d * e + b * d * f +
    b * e * f + c * d * e + c * d * f + c * e * f

def Weights.det (w : Weights) := tree w.a w.b w.c w.d w.e w.f

def Weights.total (w : Weights) := w.a + w.b + w.c + w.d + w.e + w.f

def Weights.Nonnegative (w : Weights) := ∀ x, 0 ≤ w.form x x

def Weights.Diagonal (w : Weights) := ∃ l m n : V → ℤ, ∀ x y,
  w.form x y = l x * l y + m x * m y + n x * n y

def Weights.Bad (w : Weights) := w.det = 1 ∧ w.Nonnegative ∧ ¬ w.Diagonal

lemma total_nonneg (w : Weights) (h : w.Nonnegative) : 0 ≤ w.total := by
  have h₀ := h ![1, 0, 0, 0]
  have h₁ := h ![0, 1, 0, 0]
  have h₂ := h ![0, 0, 1, 0]
  have h₃ := h ![0, 0, 0, 1]
  simp [Weights.form] at h₀ h₁ h₂ h₃
  unfold Weights.total
  linarith

lemma change_form {w t : Weights} (h : w.Bad) (hd : t.det = w.det)
    (g : V → V) (hi : Function.Involutive g)
    (hf : ∀ x y, t.form x y = w.form (g x) (g y)) : t.Bad := by
  refine ⟨hd.trans h.1, fun x => (hf x x) ▸ h.2.1 (g x), ?_⟩
  rintro ⟨l, m, n, eq⟩
  apply h.2.2
  refine ⟨l ∘ g, m ∘ g, n ∘ g, fun x y => ?_⟩
  simpa only [hf, hi x, hi y, Function.comp_apply] using eq (g x) (g y)

def Weights.Least (w : Weights) := w.Bad ∧ ∀ t : Weights, t.Bad → w.total ≤ t.total

/-- Selling's change of coordinates adds the first edge weight to the total.
A negative weight would therefore contradict minimality. -/
lemma first_nonneg (w : Weights) (hw : w.Least) : 0 ≤ w.a := by
  let t : Weights := ⟨-w.a, w.a + w.c, w.a + w.b, w.d + w.a, w.e + w.a, w.f - w.a⟩
  let g (x : V) : V := ![-x 0 + x 2 + x 3, x 1, x 2, x 3]
  have ht : t.Bad := by
    apply change_form hw.1 (by dsimp [Weights.det, tree, t]; ring) g
    · intro x
      funext i
      fin_cases i <;> simp [g]
      ring
    · intro x y
      simp [g, t, Weights.form]
      ring
  have := hw.2 t ht
  dsimp [t, Weights.total] at this
  omega

lemma perm_least {w t : Weights} (hw : w.Least) (hd : t.det = w.det)
    (hs : t.total = w.total) (g : V → V) (hi : Function.Involutive g)
    (hf : ∀ x y, t.form x y = w.form (g x) (g y)) : t.Least :=
  ⟨change_form hw.1 hd g hi hf, hs ▸ hw.2⟩

def Weights.mid (w : Weights) : Weights := ⟨w.b, w.a, w.c, w.d, w.f, w.e⟩

lemma mid_least (w : Weights) (hw : w.Least) : w.mid.Least := by
  let g (x : V) : V := ![x 0, x 2, x 1, x 3]
  apply perm_least hw (by dsimp [Weights.mid, Weights.det, tree]; ring)
    (by dsimp [Weights.mid, Weights.total]; ring) g
  · intro x
    funext i
    fin_cases i <;> rfl
  · intro x y
    simp [Weights.mid, Weights.form, g]
    ring

def Weights.lastTwo (w : Weights) : Weights := ⟨w.a, w.c, w.b, w.e, w.d, w.f⟩

lemma lastTwo_least (w : Weights) (hw : w.Least) : w.lastTwo.Least := by
  let g (x : V) : V := ![x 0, x 1, x 3, x 2]
  apply perm_least hw (by dsimp [Weights.lastTwo, Weights.det, tree]; ring)
    (by dsimp [Weights.lastTwo, Weights.total]; ring) g
  · intro x
    funext i
    fin_cases i <;> rfl
  · intro x y
    simp [Weights.lastTwo, Weights.form, g]
    ring

def Weights.rev (w : Weights) : Weights := ⟨w.f, w.e, w.c, w.d, w.b, w.a⟩

lemma rev_least (w : Weights) (hw : w.Least) : w.rev.Least := by
  let g (x : V) : V := ![x 3, x 2, x 1, x 0]
  apply perm_least hw (by dsimp [Weights.rev, Weights.det, tree]; ring)
    (by dsimp [Weights.rev, Weights.total]; ring) g
  · intro x
    funext i
    fin_cases i <;> rfl
  · intro x y
    simp [Weights.rev, Weights.form, g]
    ring

/-- With nonnegative weights, determinant one forces the positive edges to form
a single tree, each of whose three edges has weight one. -/
lemma reduced_diagonal (a b c d e f : ℕ) (h : tree a b c d e f = 1) :
    (Weights.mk a b c d e f).Diagonal := by
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;>
    simp only [tree] at h <;> ring_nf at h
  all_goals first | omega | skip
  all_goals
    rename_i u v w
    obtain ⟨rfl, rfl, rfl⟩ : u = 0 ∧ v = 0 ∧ w = 0 := by omega
    simp [Weights.Diagonal, Weights.form]
    exact ⟨_, _, _, fun x y => rfl⟩

lemma diagonalize (w : Weights) (hd : w.det = 1) (hp : w.Nonnegative) : w.Diagonal := by
  classical
  by_contra hn
  have bad : w.Bad := ⟨hd, hp, hn⟩
  let P (k : ℕ) := ∃ v : Weights, v.Bad ∧ v.total.toNat = k
  have hex : ∃ k, P k := ⟨_, w, bad, rfl⟩
  obtain ⟨v, hv, hk⟩ := Nat.find_spec hex
  have least : v.Least := by
    refine ⟨hv, fun t ht => ?_⟩
    have h := Nat.find_min' hex (show P t.total.toNat from ⟨_, ht, rfl⟩)
    rw [← hk] at h
    have := total_nonneg t ht.2.1
    omega
  have ha := first_nonneg v least
  have hb := first_nonneg _ (mid_least _ least)
  have hc := first_nonneg _ (mid_least _ (lastTwo_least _ least))
  have hf := first_nonneg _ (rev_least _ least)
  have he := first_nonneg _ (mid_least _ (rev_least _ least))
  have hd' := first_nonneg _ (mid_least _ (rev_least _ (lastTwo_least _ least)))
  obtain ⟨a, b, c, d, e, f⟩ := v
  dsimp [Weights.mid, Weights.rev, Weights.lastTwo] at ha hb hc hd' he hf
  have det := hv.1
  change tree a b c d e f = 1 at det
  apply hv.2.2
  lift a to ℕ using ha
  lift b to ℕ using hb
  lift c to ℕ using hc
  lift d to ℕ using hd'
  lift e to ℕ using he
  lift f to ℕ using hf
  apply reduced_diagonal
  unfold tree at det ⊢
  exact_mod_cast det

/-- Construct an integral Gram matrix with rows (n,1,0), (1,s,t), (0,t,u).
Choose u = 2p so that nk = 2p + 1. Quadratic reciprocity supplies a square
root of -n modulo p, hence a root of -k. Adjust its parity to get 2p ∣ t²+k. -/
lemma gram_coefficients (m : ℕ) :
    ∃ s t u : ℤ, 0 < u ∧ (24 * (m : ℤ) + 3) * (s * u - t ^ 2) - u = 1 := by
  let n := 24 * m + 3
  let r : ℤ := 12 * (m : ℤ) + 1
  have hn : (n : ℤ) = 24 * (m : ℤ) + 3 := by simp [n]
  have hc₄ : IsCoprime r 4 := ⟨1, -3 * (m : ℤ), by dsimp [r]; ring⟩
  have hcn : IsCoprime r (n : ℤ) := ⟨-2, 1, by rw [hn]; dsimp [r]; ring⟩
  have hcop : IsCoprime r ((4 * n : ℕ) : ℤ) := by
    push_cast
    exact hc₄.mul_right hcn
  obtain ⟨p, hp₂, hp, hr⟩ := Nat.forall_exists_prime_gt_and_zmodEq 2
    (by dsimp [n]; omega : 4 * n ≠ 0) hcop
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨j, hj⟩ := Int.modEq_iff_dvd.mp hr.symm
  push_cast at hj
  have hp₄ : p % 4 = 1 := by
    have h : (p : ℤ) = 4 * (3 * (m : ℤ) + (n : ℤ) * j) + 1 := by
      dsimp [r] at hj
      linear_combination hj
    omega
  let k := 1 + 8 * j
  have hnk : (n : ℤ) * k = 2 * (p : ℤ) + 1 := by
    dsimp [k]
    dsimp [r] at hj
    linear_combination -2 * hj + hn
  have hmod : 4 * (p : ℤ) ≡ -2 [ZMOD n] :=
    Int.modEq_iff_dvd.mpr ⟨-2 * k, by linear_combination 2 * hnk⟩
  have nodd : Odd n := Nat.odd_iff.mpr (by dsimp [n]; omega)
  have podd : Odd p := Nat.odd_iff.mpr (by omega)
  have hn₈ : n % 8 = 3 := by dsimp [n]; omega
  have hneg : jacobiSym (-2) n = 1 := by
    rw [jacobiSym.at_neg_two nodd, ZMod.χ₈'_nat_eq_if_mod_eight]
    simp [hn₈, show n % 2 = 1 by omega]
  have hsym : jacobiSym (p : ℤ) n = 1 := by
    have h := jacobiSym.mod_left' hmod
    rwa [jacobiSym.mul_left, jacobiSym.at_four nodd, one_mul, hneg] at h
  have hroot : jacobiSym (-(n : ℤ)) p = 1 := by
    rw [jacobiSym.neg _ podd, jacobiSym.quadratic_reciprocity_one_mod_four' nodd hp₄,
      hsym, ZMod.χ₄_nat_eq_if_mod_four]
    simp [hp₄, show p % 2 = 1 by omega]
  obtain ⟨b, hb⟩ := ZMod.isSquare_of_jacobiSym_eq_one hroot
  obtain ⟨v, rfl⟩ := ZMod.intCast_surjective b
  push_cast at hb
  let z := k * v
  let t := z + (p : ℤ) * (k - z)
  have hkmod : (n : ZMod p) * (k : ZMod p) = 1 := by
    have h := congrArg (fun x : ℤ => (x : ZMod p)) hnk
    simpa using h
  have hdp : (p : ℤ) ∣ t ^ 2 + k := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    simp [t, z]
    linear_combination -(k : ZMod p) ^ 2 * hb - (k : ZMod p) * hkmod
  have hd₂ : (2 : ℤ) ∣ t ^ 2 + k := by
    have hpodd : (p : ℤ) % 2 = 1 := by omega
    have ht : t % 2 = k % 2 := by
      dsimp [t]
      rw [Int.add_emod, Int.mul_emod (p : ℤ), hpodd, one_mul]
      omega
    rw [Int.dvd_iff_emod_eq_zero, Int.add_emod, sq, Int.mul_emod, ht]
    have h : k % 2 = 0 ∨ k % 2 = 1 := by omega
    rcases h with h | h <;> simp [h]
  have hcop₂ : IsCoprime (2 : ℤ) (p : ℤ) := ⟨-((p : ℤ) / 2), 1, by omega⟩
  obtain ⟨s, hs⟩ := hcop₂.mul_dvd hd₂ hdp
  refine ⟨s, t, 2 * (p : ℤ), by positivity, ?_⟩
  rw [← hn]
  linear_combination -(n : ℤ) * hs + hnk

/-- The first two basis vectors pair to one. After diagonalization the first
vector therefore has primitive coordinates and squared length 24m + 3. -/
lemma primitive_rep (m : ℕ) : ∃ x y z a b c : ℤ,
    x ^ 2 + y ^ 2 + z ^ 2 = 24 * (m : ℤ) + 3 ∧ x * a + y * b + z * c = 1 := by
  obtain ⟨s, t, u, hu, hd⟩ := gram_coefficients m
  let n : ℤ := 24 * (m : ℤ) + 3
  change n * (s * u - t ^ 2) - u = 1 at hd
  let w : Weights := ⟨-1, 0, n + 1, -t, s + 1 + t, u + t⟩
  have det : w.det = 1 := by
    dsimp [w, Weights.det, tree]
    linear_combination hd
  have pos : w.Nonnegative := by
    intro x
    let X := x 0 - x 3
    let Y := x 1 - x 3
    let Z := x 2 - x 3
    have eq : n * u * w.form x x = u * (n * X + Y) ^ 2 + n * (t * Y + u * Z) ^ 2 + Y ^ 2 := by
      dsimp [w, Weights.form, X, Y, Z]
      linear_combination (x 1 - x 3) ^ 2 * hd
    have hn : 0 < n := by dsimp [n]; positivity
    have hpos : 0 ≤ n * u * w.form x x := eq ▸ (by positivity)
    exact nonneg_of_mul_nonneg_right hpos (mul_pos hn hu)
  obtain ⟨l₁, l₂, l₃, h⟩ := diagonalize w det pos
  let v : V := ![1, 0, 0, 0]
  let v' : V := ![0, 1, 0, 0]
  refine ⟨l₁ v, l₂ v, l₃ v, l₁ v', l₂ v', l₃ v', ?_, ?_⟩
  · simpa [sq, w, Weights.form, n, v] using (h v v).symm
  · simpa [w, Weights.form, v, v'] using (h v v').symm

lemma shifted_coord {m : ℕ} {x y z a b c : ℤ}
    (he : x ^ 2 + y ^ 2 + z ^ 2 = 24 * (m : ℤ) + 3) (hd : x * a + y * b + z * c = 1) :
    ∃ i : ℤ, (6 * i - 1) ^ 2 = x ^ 2 := by
  have h₂ : ¬ (2 : ℤ) ∣ x := by
    rintro ⟨k, rfl⟩
    have mod8 := congrArg (fun v : ℤ => (v : ZMod 8)) he
    have impossible : ∀ r s t : ZMod 8, (2 * r) ^ 2 + s ^ 2 + t ^ 2 ≠ 3 := by decide +kernel
    apply impossible k y z
    simpa [show (24 : ZMod 8) = 0 by decide] using mod8
  have h₃ : ¬ (3 : ℤ) ∣ x := by
    intro hx
    have hzero := (ZMod.intCast_zmod_eq_zero_iff_dvd x 3).mpr hx
    have mod3 := congrArg (fun v : ℤ => (v : ZMod 3)) he
    have sum : (y : ZMod 3) ^ 2 + (z : ZMod 3) ^ 2 = 0 := by
      simpa [hzero, show (24 : ZMod 3) = 0 by decide, show (3 : ZMod 3) = 0 by decide] using mod3
    have both : ∀ r s : ZMod 3, r ^ 2 + s ^ 2 = 0 → r = 0 ∧ s = 0 := by decide +kernel
    obtain ⟨hy, hz⟩ := both _ _ sum
    have hdot := congrArg (fun v : ℤ => (v : ZMod 3)) hd
    simp [hzero, hy, hz] at hdot
  have residues : x % 6 = 1 ∨ x % 6 = 5 := by
    rw [Int.dvd_iff_emod_eq_zero, ← Int.emod_emod_of_dvd x (by decide : (2 : ℤ) ∣ 6)] at h₂
    rw [Int.dvd_iff_emod_eq_zero, ← Int.emod_emod_of_dvd x (by decide : (3 : ℤ) ∣ 6)] at h₃
    have hlo : 0 ≤ x % 6 := by omega
    have hhi : x % 6 < 6 := by omega
    generalize x % 6 = r at h₂ h₃ hlo hhi ⊢
    interval_cases r <;> first | exact (h₂ (by decide)).elim | exact (h₃ (by decide)).elim | decide
  rcases residues with h | h
  · refine ⟨(1 - x) / 6, ?_⟩
    rw [show 6 * ((1 - x) / 6) - 1 = -x by omega]
    ring
  · exact ⟨(x + 1) / 6, by rw [show 6 * ((x + 1) / 6) - 1 = x by omega]⟩

end TernaryPentagonal

theorem OMA.solution : OMA.R_oeis_a003679_R2.H1 := by
  intro m
  obtain ⟨x, y, z, a, b, c, he, hd⟩ := TernaryPentagonal.primitive_rep m
  obtain ⟨i, hi⟩ := TernaryPentagonal.shifted_coord he hd
  have hy : y ^ 2 + z ^ 2 + x ^ 2 = 24 * (m : ℤ) + 3 := by linear_combination he
  have hz : z ^ 2 + x ^ 2 + y ^ 2 = 24 * (m : ℤ) + 3 := by linear_combination he
  obtain ⟨j, hj⟩ := TernaryPentagonal.shifted_coord hy (show y * b + z * c + x * a = 1 by linarith)
  obtain ⟨k, hk⟩ := TernaryPentagonal.shifted_coord hz (show z * c + x * a + y * b = 1 by linarith)
  exact ⟨i, j, k, by rwa [hi, hj, hk]⟩
