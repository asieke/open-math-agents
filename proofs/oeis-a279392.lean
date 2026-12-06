import OMAStatements.S_oeis_a279392

open Finset

namespace OMA.S_oeis_a279392

lemma card_klein {α : Type*} [DecidableEq α] (X : Finset α) (a b : α → α) (v : α → ℕ)
    (hv : Function.Injective v)
    (ha : ∀ x ∈ X, a x ∈ X) (hb : ∀ x ∈ X, b x ∈ X)
    (haa : ∀ x, a (a x) = x) (hbb : ∀ x, b (b x) = x) (hab : ∀ x, a (b x) = b (a x))
    (fa : ∀ x ∈ X, a x ≠ x) (fb : ∀ x ∈ X, b x ≠ x) (fab : ∀ x ∈ X, a (b x) ≠ x) :
    4 ∣ X.card := by
  set Y := X.filter (fun x => v x < v (a x)) with hY
  set Z := X.filter (fun x => ¬ v x < v (a x)) with hZ
  have hXYZ : X.card = Y.card + Z.card := by
    rw [hY, hZ]; exact (Finset.card_filter_add_card_filter_not _).symm
  have hYZ : Y.card = Z.card := by
    refine Finset.card_nbij' a a ?_ ?_ ?_ ?_
    · intro x hx
      simp only [hY, hZ, Finset.coe_filter, Set.mem_setOf_eq] at hx ⊢
      refine ⟨ha x hx.1, ?_⟩
      rw [haa]; omega
    · intro x hx
      simp only [hY, hZ, Finset.coe_filter, Set.mem_setOf_eq] at hx ⊢
      refine ⟨ha x hx.1, ?_⟩
      have : v x ≠ v (a x) := fun h0 => fa x hx.1 (hv h0).symm
      rw [haa] at *
      omega
    · intro x _; exact haa x
    · intro x _; exact haa x
  -- involution on Y
  let c : α → α := fun x => if v (b x) < v (a (b x)) then b x else a (b x)
  have hne : ∀ x ∈ X, v x ≠ v (a x) := fun x hx h0 => fa x hx (hv h0).symm
  have hcY : ∀ x ∈ Y, c x ∈ Y := by
    intro x hx
    have hxX : x ∈ X := (Finset.mem_filter.mp hx).1
    have hbX := hb x hxX
    have habX := ha _ hbX
    simp only [hY, Finset.mem_filter]
    simp only [c]
    split_ifs with h1
    · exact ⟨hbX, h1⟩
    · refine ⟨habX, ?_⟩
      have := hne _ hbX
      rw [haa]; omega
  have hcc : ∀ x ∈ Y, c (c x) = x := by
    intro x hx
    have hx' := (Finset.mem_filter.mp hx)
    have hxX : x ∈ X := hx'.1
    have hxv : v x < v (a x) := hx'.2
    have hbX := hb x hxX
    simp only [c]
    by_cases h1 : v (b x) < v (a (b x))
    · rw [if_pos h1]
      rw [hbb, if_pos hxv]
    · rw [if_neg h1]
      have e1 : b (a (b x)) = a x := by rw [← hab, hbb]
      rw [e1, haa]
      rw [if_neg (by omega)]
  have hcne : ∀ x ∈ Y, c x ≠ x := by
    intro x hx
    have hxX : x ∈ X := (Finset.mem_filter.mp hx).1
    simp only [c]
    split_ifs
    · exact fb x hxX
    · exact fab x hxX
  have hYeven : 2 ∣ Y.card := by
    have : ∑ x ∈ Y, (1 : ZMod 2) = 0 := by
      refine Finset.sum_involution (fun x _ => c x) ?_ ?_ ?_ ?_
      · intro x _; decide
      · intro x hx _; exact hcne x hx
      · intro x hx; exact hcY x hx
      · intro x hx; exact hcc x hx
    simpa [ZMod.natCast_eq_zero_iff] using this
  omega

lemma two_sq_unique (p : ℕ) (hp : p.Prime) (s t A B : ℤ) (h1 : s ^ 2 + t ^ 2 = p)
    (h2 : A ^ 2 + B ^ 2 = p) (hA : A % 2 = 1) (ht : t % 2 = 0) : s ^ 2 = A ^ 2 := by
  have hdvd : (p : ℤ) ∣ (s * B - t * A) * (s * B + t * A) := by
    refine ⟨s ^ 2 - A ^ 2, ?_⟩
    have : (s * B - t * A) * (s * B + t * A) = s ^ 2 * B ^ 2 - t ^ 2 * A ^ 2 := by ring
    rw [this]
    have hB2 : B ^ 2 = p - A ^ 2 := by linarith
    have ht2 : t ^ 2 = p - s ^ 2 := by linarith
    rw [hB2, ht2]; ring
  have hpp : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hp0 : (0 : ℤ) < p := by exact_mod_cast hp.pos
  have step : ∀ ε : ℤ, ε ^ 2 = 1 → (p : ℤ) ∣ (s * B + ε * (t * A)) → s ^ 2 = A ^ 2 := by
    intro ε hε hd
    obtain ⟨k, hk⟩ := hd
    have hid : (s * B + ε * (t * A)) ^ 2 + (s * A - ε * (t * B)) ^ 2 = (p : ℤ) ^ 2 := by
      have : (s * B + ε * (t * A)) ^ 2 + (s * A - ε * (t * B)) ^ 2
          = (s ^ 2 + t ^ 2) * (A ^ 2 + B ^ 2) * ε ^ 2 + (s * B) ^ 2 * (1 - ε ^ 2)
            + (s * A) ^ 2 * (1 - ε ^ 2) := by ring
      rw [this, hε, h1, h2]; ring
    have hk2 : k ^ 2 ≤ 1 := by
      have : (p : ℤ) ^ 2 * k ^ 2 ≤ (p : ℤ) ^ 2 * 1 := by
        rw [hk] at hid
        nlinarith [sq_nonneg (s * A - ε * (t * B))]
      exact le_of_mul_le_mul_left this (by positivity)
    have hk3 : k = 0 ∨ k = 1 ∨ k = -1 := by
      have : -1 ≤ k ∧ k ≤ 1 := by constructor <;> nlinarith
      omega
    have hB2 : B ^ 2 = p - A ^ 2 := by linarith
    have ht2 : t ^ 2 = p - s ^ 2 := by linarith
    rcases hk3 with hk0 | hk0 | hk0
    · have h0 : s * B + ε * (t * A) = 0 := by rw [hk, hk0]; ring
      have h7 : (s * B) ^ 2 = (t * A) ^ 2 := by
        have : s * B = -(ε * (t * A)) := by linarith
        rw [this]; nlinarith [hε]
      have : (p : ℤ) * s ^ 2 = p * A ^ 2 := by
        have e : s ^ 2 * B ^ 2 = t ^ 2 * A ^ 2 := by linarith [h7]
        rw [hB2, ht2] at e; linarith
      exact mul_left_cancel₀ (ne_of_gt hp0) this
    all_goals
      have h0 : (s * A - ε * (t * B)) ^ 2 = 0 := by
        rw [hk, hk0] at hid; nlinarith
      have h0' : s * A - ε * (t * B) = 0 := (pow_eq_zero_iff (by norm_num)).mp h0
      have e : (s * A) ^ 2 = (t * B) ^ 2 := by
        have : s * A = ε * (t * B) := by linarith
        rw [this]; nlinarith [hε]
      have e2 : s ^ 2 * A ^ 2 = t ^ 2 * B ^ 2 := by linarith [e]
      rw [hB2, ht2] at e2
      have e3 : (p : ℤ) * (p - A ^ 2 - s ^ 2) = 0 := by linarith
      have e4 : (p : ℤ) - A ^ 2 - s ^ 2 = 0 := by
        rcases mul_eq_zero.mp e3 with h5 | h5
        · exact absurd h5 (ne_of_gt hp0)
        · exact h5
      have h8 : t ^ 2 = A ^ 2 := by linarith
      exfalso
      have : t % 2 = A % 2 ∨ t % 2 = (-A) % 2 := by
        rcases sq_eq_sq_iff_eq_or_eq_neg.mp h8 with h6 | h6
        · left; rw [h6]
        · right; rw [h6]
      omega
  rcases hpp.dvd_or_dvd hdvd with h | h
  · exact step (-1) (by norm_num) (by simpa [sub_eq_add_neg] using h)
  · exact step 1 (by norm_num) (by simpa using h)

section

variable {p : ℕ} [hp : Fact p.Prime]


lemma ring_ne2 (h : p % 4 = 1) : ringChar (ZMod p) ≠ 2 := by
  rw [ZMod.ringChar_zmod_n]
  intro h2; subst h2; omega

lemma chi_neg_one (h : p % 4 = 1) : quadraticChar (ZMod p) (-1) = 1 := by
  rw [quadraticChar_neg_one (ring_ne2 h), ZMod.card]
  exact ZMod.χ₄_nat_one_mod_four h

lemma sum_chi_quad (h : p % 4 = 1) (e : ZMod p) (he : e ≠ 0) :
    ∑ a : ZMod p, quadraticChar (ZMod p) (a * (a + e)) = -1 := by
  have h1 : ∑ a : ZMod p, quadraticChar (ZMod p) (1 + e * a⁻¹) = 0 := by
    have e1 := Equiv.sum_comp (inv_involutive (G := ZMod p)).toPerm (fun a => quadraticChar (ZMod p) (1 + e * a))
    have e2 := Equiv.sum_comp ((Equiv.mulLeft₀ e he).trans (Equiv.addLeft 1)) (fun b => quadraticChar (ZMod p) b)
    simp only [Function.Involutive.coe_toPerm] at e1
    simp only [Equiv.trans_apply, Equiv.mulLeft₀_apply, Equiv.coe_addLeft] at e2
    rw [e1, e2]
    exact quadraticChar_sum_zero (ring_ne2 h)
  have h2 : ∀ a : ZMod p, quadraticChar (ZMod p) (a * (a + e)) = quadraticChar (ZMod p) (1 + e * a⁻¹) - if a = 0 then 1 else 0 := by
    intro a
    by_cases ha : a = 0
    · simp [ha]
    · have : a * (a + e) = a ^ 2 * (1 + e * a⁻¹) := by field_simp
      rw [this, map_mul, quadraticChar_sq_one' ha]; simp [ha]
  simp only [h2, Finset.sum_sub_distrib, h1]
  simp


lemma inner_sum (h : p % 4 = 1) (x y : ZMod p) :
    ∑ a : ZMod p, quadraticChar (ZMod p) ((x ^ 2 + a) * (y ^ 2 + a)) = if x ^ 2 = y ^ 2 then (p : ℤ) - 1 else -1 := by
  by_cases hxy : x ^ 2 = y ^ 2
  · rw [if_pos hxy, ← hxy]
    have : ∀ a : ZMod p, quadraticChar (ZMod p) ((x ^ 2 + a) * (x ^ 2 + a)) = 1 - if a = -x ^ 2 then 1 else 0 := by
      intro a
      by_cases ha : a = -x ^ 2
      · simp [ha]
      · have : x ^ 2 + a ≠ 0 := fun h0 => ha (by linear_combination h0)
        rw [← sq, quadraticChar_sq_one' this]; simp [ha]
    simp only [this, Finset.sum_sub_distrib]
    simp
  · rw [if_neg hxy]
    have he : y ^ 2 - x ^ 2 ≠ 0 := fun h0 => hxy (by linear_combination -h0)
    have := sum_chi_quad h (y ^ 2 - x ^ 2) he
    rw [← Equiv.sum_comp (Equiv.addLeft (x ^ 2))] at this
    rw [← this]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp only [Equiv.coe_addLeft]
    congr 1; ring

def phi (a : ZMod p) : ℤ := ∑ x : ZMod p, quadraticChar (ZMod p) (x ^ 3 + a * x)

lemma phi_zero (h : p % 4 = 1) : phi (0 : ZMod p) = 0 := by
  unfold phi
  have : ∀ x : ZMod p, quadraticChar (ZMod p) (x ^ 3 + 0 * x) = quadraticChar (ZMod p) x := by
    intro x
    by_cases hx : x = 0
    · simp [hx]
    · have : x ^ 3 + 0 * x = x ^ 2 * x := by ring
      rw [this, map_mul, quadraticChar_sq_one' hx, one_mul]
  simp only [this]
  exact quadraticChar_sum_zero (ring_ne2 h)

lemma phi_scale (h : p % 4 = 1) (a l : ZMod p) :
    phi (a * l ^ 2) = quadraticChar (ZMod p) l * phi a := by
  by_cases hl : l = 0
  · simp [hl, phi_zero h]
  · unfold phi
    rw [Finset.mul_sum]
    rw [← Equiv.sum_comp (Equiv.mulLeft₀ l hl)]
    refine Finset.sum_congr rfl fun y _ => ?_
    simp only [Equiv.mulLeft₀_apply]
    have : (l * y) ^ 3 + a * l ^ 2 * (l * y) = l ^ 2 * l * (y ^ 3 + a * y) := by ring
    rw [this, map_mul, map_mul, quadraticChar_sq_one' hl, one_mul]


lemma row_sum (h : p % 4 = 1) (x : ZMod p) :
    ∑ y : ZMod p, quadraticChar (ZMod p) x * quadraticChar (ZMod p) y * (if x ^ 2 = y ^ 2 then (1 : ℤ) else 0) = if x = 0 then 0 else 2 := by
  by_cases hx : x = 0
  · simp [hx]
  · rw [if_neg hx]
    have hne : x ≠ -x := fun h0 => hx (by
      have h2 : (2 : ZMod p) * x = 0 := by linear_combination h0
      rcases mul_eq_zero.mp h2 with h3 | h3
      · exfalso
        have : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h3
        rw [ZMod.natCast_eq_zero_iff] at this
        have := Nat.le_of_dvd (by norm_num) this
        have := hp.out.two_le
        have hp2 : p = 2 := by omega
        omega
      · exact h3)
    have : ∀ y : ZMod p, quadraticChar (ZMod p) x * quadraticChar (ZMod p) y * (if x ^ 2 = y ^ 2 then (1 : ℤ) else 0)
        = (if y = x then quadraticChar (ZMod p) x * quadraticChar (ZMod p) x else 0) + (if y = -x then quadraticChar (ZMod p) x * quadraticChar (ZMod p) (-x) else 0) := by
      intro y
      by_cases h1 : y = x
      · subst h1
        have : y ≠ -y := hne
        simp [this]
      · by_cases h2 : y = -x
        · subst h2; simp [h1, hne.symm, ← sq]
        · have : x ^ 2 ≠ y ^ 2 := fun h0 => by
            rcases sq_eq_sq_iff_eq_or_eq_neg.mp h0 with h3 | h3
            · exact h1 h3.symm
            · exact h2 (by rw [h3]; ring)
          simp [h1, h2, this]
    simp only [this, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    have hn : quadraticChar (ZMod p) (-x) = quadraticChar (ZMod p) x := by rw [← neg_one_mul, map_mul, chi_neg_one h, one_mul]
    rw [hn]
    have := quadraticChar_sq_one hx
    nlinarith

lemma phi_sq_sum (h : p % 4 = 1) : ∑ a : ZMod p, (phi a) ^ 2 = 2 * p * (p - 1) := by
  have h1 : ∀ a : ZMod p, (phi a) ^ 2 = ∑ x : ZMod p, ∑ y : ZMod p,
      quadraticChar (ZMod p) x * quadraticChar (ZMod p) y * quadraticChar (ZMod p) ((x ^ 2 + a) * (y ^ 2 + a)) := by
    intro a
    rw [sq]
    unfold phi
    rw [Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    have e1 : x ^ 3 + a * x = x * (x ^ 2 + a) := by ring
    have e2 : y ^ 3 + a * y = y * (y ^ 2 + a) := by ring
    rw [e1, e2, map_mul, map_mul, map_mul]
    ring
  simp only [h1]
  rw [Finset.sum_comm]
  have h2 : ∀ x : ZMod p, ∑ a : ZMod p, ∑ y : ZMod p, quadraticChar (ZMod p) x * quadraticChar (ZMod p) y * quadraticChar (ZMod p) ((x ^ 2 + a) * (y ^ 2 + a))
      = ∑ y : ZMod p, quadraticChar (ZMod p) x * quadraticChar (ZMod p) y * (if x ^ 2 = y ^ 2 then (p : ℤ) - 1 else -1) := by
    intro x
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [← Finset.mul_sum, inner_sum h]
  simp only [h2]
  have h3 : ∀ x y : ZMod p, quadraticChar (ZMod p) x * quadraticChar (ZMod p) y * (if x ^ 2 = y ^ 2 then (p : ℤ) - 1 else -1)
      = p * (quadraticChar (ZMod p) x * quadraticChar (ZMod p) y * (if x ^ 2 = y ^ 2 then (1 : ℤ) else 0)) - quadraticChar (ZMod p) x * quadraticChar (ZMod p) y := by
    intro x y
    split_ifs <;> ring
  simp only [h3, Finset.sum_sub_distrib, ← Finset.mul_sum, row_sum h]
  rw [quadraticChar_sum_zero (ring_ne2 h)]
  have h5 : ∑ x : ZMod p, (if x = 0 then (0 : ℤ) else 2) = 2 * ((p : ℤ) - 1) := by
    have : ∀ x : ZMod p, (if x = 0 then (0 : ℤ) else 2) = 2 - (if x = 0 then 2 else 0) := by
      intro x; split_ifs <;> simp
    simp only [this, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, ZMod.card,
      Finset.sum_ite_eq', Finset.mem_univ, if_true, nsmul_eq_mul]
    ring
  rw [h5]; simp; ring

lemma sum_sq_reindex (h : p % 4 = 1) (F : ZMod p → ℤ) (g : ZMod p) (hg0 : g ≠ 0) :
    ∑ l : ZMod p, F (g * l ^ 2) = ∑ a : ZMod p, (1 + quadraticChar (ZMod p) (a / g)) * F a := by
  have key : ∀ a : ZMod p, ∑ l : ZMod p, (if g * l ^ 2 = a then F (g * l ^ 2) else 0)
      = (1 + quadraticChar (ZMod p) (a / g)) * F a := by
    intro a
    have : ∀ l : ZMod p, (if g * l ^ 2 = a then F (g * l ^ 2) else 0)
        = if l ^ 2 = a / g then F a else 0 := by
      intro l
      have : g * l ^ 2 = a ↔ l ^ 2 = a / g := by
        rw [eq_div_iff hg0, mul_comm]
      by_cases hl : g * l ^ 2 = a
      · rw [if_pos hl, if_pos (this.mp hl), hl]
      · rw [if_neg hl, if_neg (fun h2 => hl (this.mpr h2))]
    simp only [this]
    rw [← Finset.sum_filter, Finset.sum_const]
    have := quadraticChar_card_sqrts (ring_ne2 h) (a / g)
    simp only [nsmul_eq_mul]
    rw [Set.toFinset_setOf] at this
    rw [this]; push_cast; ring
  have : ∑ l : ZMod p, F (g * l ^ 2) = ∑ a : ZMod p, ∑ l : ZMod p, (if g * l ^ 2 = a then F (g * l ^ 2) else 0) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ => ?_
    simp
  rw [this]
  exact Finset.sum_congr rfl fun a _ => key a

lemma jacobsthal (h : p % 4 = 1) (g : ZMod p) (hg : quadraticChar (ZMod p) g = -1) :
    (phi (1 : ZMod p)) ^ 2 + (phi g) ^ 2 = 4 * p := by
  have hg0 : g ≠ 0 := by
    intro h0; rw [h0] at hg; simp at hg
  have e1 := sum_sq_reindex h (fun a => (phi a) ^ 2) 1 one_ne_zero
  have e2 := sum_sq_reindex h (fun a => (phi a) ^ 2) g hg0
  have c1 : ∀ l : ZMod p, (phi ((1 : ZMod p) * l ^ 2)) ^ 2 = if l = 0 then 0 else (phi (1 : ZMod p)) ^ 2 := by
    intro l
    rw [phi_scale h]
    by_cases hl : l = 0
    · simp [hl]
    · rw [if_neg hl, mul_pow, quadraticChar_sq_one hl, one_mul]
  have c2 : ∀ l : ZMod p, (phi (g * l ^ 2)) ^ 2 = if l = 0 then 0 else (phi g) ^ 2 := by
    intro l
    rw [phi_scale h]
    by_cases hl : l = 0
    · simp [hl]
    · rw [if_neg hl, mul_pow, quadraticChar_sq_one hl, one_mul]
  have c3 : ∀ (c : ℤ), ∑ l : ZMod p, (if l = 0 then 0 else c) = ((p : ℤ) - 1) * c := by
    intro c
    have : ∀ l : ZMod p, (if l = 0 then 0 else c) = c - (if l = 0 then c else 0) := by
      intro l; split_ifs <;> simp
    simp only [this, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, ZMod.card,
      Finset.sum_ite_eq', Finset.mem_univ, if_true, nsmul_eq_mul]
    ring
  simp only [c1, c3] at e1
  simp only [c2, c3] at e2
  have hinv : quadraticChar (ZMod p) g⁻¹ = -1 := by
    have : quadraticChar (ZMod p) g * quadraticChar (ZMod p) g⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel₀ hg0]; simp
    rw [hg] at this; linarith
  have hsum := phi_sq_sum h
  have e3 : ∑ a : ZMod p, ((1 + quadraticChar (ZMod p) (a / 1)) * (phi a) ^ 2 + (1 + quadraticChar (ZMod p) (a / g)) * (phi a) ^ 2)
      = 2 * (2 * (p : ℤ) * ((p : ℤ) - 1)) := by
    rw [← hsum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp only [div_eq_mul_inv, map_mul, hinv, inv_one, map_one]
    ring
  rw [Finset.sum_add_distrib, ← e1, ← e2] at e3
  have hp1 : (p : ℤ) - 1 ≠ 0 := by
    have := hp.out.two_le
    omega
  have : ((p : ℤ) - 1) * ((phi (1 : ZMod p)) ^ 2 + (phi g) ^ 2) = ((p : ℤ) - 1) * (4 * p) := by
    linear_combination e3
  exact mul_left_cancel₀ hp1 this


lemma two_ne (h : p % 4 = 1) : (2 : ZMod p) ≠ 0 := by
  intro h3
  have : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h3
  rw [ZMod.natCast_eq_zero_iff] at this
  have := Nat.le_of_dvd (by norm_num) this
  have := hp.out.two_le
  have hp2 : p = 2 := by omega
  omega

lemma four_ne (h : p % 4 = 1) : (4 : ZMod p) ≠ 0 := by
  have : (4 : ZMod p) = 2 * 2 := by norm_num
  rw [this]; exact mul_ne_zero (two_ne h) (two_ne h)

lemma chi_neg (h : p % 4 = 1) (t : ZMod p) : quadraticChar (ZMod p) (-t) = quadraticChar (ZMod p) t := by
  rw [← neg_one_mul, map_mul, chi_neg_one h, one_mul]

def XX (p : ℕ) [Fact p.Prime] : Finset (ZMod p) :=
  Finset.univ.filter (fun x : ZMod p => quadraticChar (ZMod p) (x ^ 3 + 4 * x) = 1)

lemma XX_card (h : p % 4 = 1) : (XX p).card % 4 = 2 := by
  have h2 := two_ne h
  have h4 := four_ne h
  have mem : ∀ x, x ∈ XX p ↔ quadraticChar (ZMod p) (x ^ 3 + 4 * x) = 1 := by
    intro x; simp [XX]
  have hx0 : ∀ x, x ∈ XX p → x ≠ 0 := by
    intro x hx h0
    rw [mem, h0] at hx
    simp at hx
  have hneg : ∀ x, x ∈ XX p → -x ∈ XX p := by
    intro x hx
    rw [mem] at *
    have : (-x) ^ 3 + 4 * -x = -(x ^ 3 + 4 * x) := by ring
    rw [this, chi_neg h]; exact hx
  have hkap : ∀ x, x ∈ XX p → 4 / x ∈ XX p := by
    intro x hx
    have hx' := hx0 x hx
    rw [mem] at *
    have : (4 / x) ^ 3 + 4 * (4 / x) = (4 / x ^ 2) ^ 2 * (x ^ 3 + 4 * x) := by
      field_simp; ring
    rw [this, map_mul, quadraticChar_sq_one' (div_ne_zero h4 (pow_ne_zero 2 hx')), one_mul]
    exact hx
  have m2 : (2 : ZMod p) ∈ XX p := by
    rw [mem]
    have : (2 : ZMod p) ^ 3 + 4 * 2 = 4 ^ 2 := by norm_num
    rw [this, quadraticChar_sq_one' h4]
  have mm2 : (-2 : ZMod p) ∈ XX p := by
    simpa using hneg 2 m2
  have hne22 : (2 : ZMod p) ≠ -2 := by
    intro h0
    apply h4
    linear_combination h0
  set X' := ((XX p).erase 2).erase (-2) with hX'
  have hcard : (XX p).card = X'.card + 2 := by
    have e1 := Finset.card_erase_add_one m2
    have e2 := Finset.card_erase_add_one (Finset.mem_erase.mpr ⟨hne22.symm, mm2⟩)
    rw [hX']
    omega
  have memX' : ∀ x, x ∈ X' ↔ x ∈ XX p ∧ x ≠ 2 ∧ x ≠ -2 := by
    intro x; simp [hX']; tauto
  have sq4 : ∀ x : ZMod p, x ^ 2 = 4 → x = 2 ∨ x = -2 := by
    intro x hx
    have : x ^ 2 = 2 ^ 2 := by rw [hx]; norm_num
    exact sq_eq_sq_iff_eq_or_eq_neg.mp this
  have hdiv : 4 ∣ X'.card := by
    refine card_klein X' (fun x => -x) (fun x => 4 / x) ZMod.val (ZMod.val_injective p)
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · intro x hx
      rw [memX'] at *
      obtain ⟨h1, h2', h3⟩ := hx
      refine ⟨hneg x h1, ?_, ?_⟩
      · intro h0; apply h3; linear_combination -h0
      · intro h0; apply h2'; linear_combination -h0
    · intro x hx
      rw [memX'] at *
      obtain ⟨h1, h2', h3⟩ := hx
      have hx0 := hx0 x h1
      refine ⟨hkap x h1, ?_, ?_⟩
      · intro h0
        apply h2'
        field_simp at h0
        have : 2 * (x - 2) = 0 := by linear_combination -h0
        rcases mul_eq_zero.mp this with h5 | h5
        · exact absurd h5 h2
        · linear_combination h5
      · intro h0
        apply h3
        field_simp at h0
        have : 2 * (x + 2) = 0 := by linear_combination h0
        rcases mul_eq_zero.mp this with h5 | h5
        · exact absurd h5 h2
        · linear_combination h5
    · intro x; simp
    · intro x
      by_cases hx : x = 0
      · simp [hx]
      · field_simp
    · intro x; simp [div_neg]
    · intro x hx
      rw [memX'] at hx
      have hx0 := hx0 x hx.1
      intro h0
      apply hx0
      have : (2 : ZMod p) * x = 0 := by linear_combination -h0
      rcases mul_eq_zero.mp this with h5 | h5
      · exact absurd h5 h2
      · exact h5
    · intro x hx
      rw [memX'] at hx
      have hx0 := hx0 x hx.1
      intro h0
      field_simp at h0
      rcases sq4 x (by linear_combination -h0) with h5 | h5
      · exact hx.2.1 h5
      · exact hx.2.2 h5
    · intro x hx
      rw [memX'] at hx
      have hx0 := hx0 x hx.1
      intro h0
      have hfx := (mem x).mp hx.1
      have : x ^ 3 + 4 * x = 0 := by
        have h6 : -(4 / x) = x := h0
        field_simp at h6
        linear_combination (-x) * h6
      rw [this] at hfx
      simp at hfx
  omega


lemma numSol_eq (h : p % 4 = 1) :
    (numSol p : ℤ) = ∑ x : ZMod p, (quadraticChar (ZMod p) (x ^ 3 + 4 * x) + 1) := by
  have hA : numSol p = (Finset.univ.filter (fun xy : ZMod p × ZMod p =>
      xy.2 ^ 2 = xy.1 ^ 3 + 4 * xy.1)).card := by
    unfold numSol
    refine Finset.card_nbij' (fun xy => ((xy.1 : ZMod p), (xy.2 : ZMod p)))
      (fun uw => (uw.1.val, uw.2.val)) ?_ ?_ ?_ ?_
    · intro xy hxy
      simp only [Finset.coe_filter, Finset.mem_product, Finset.mem_range, Set.mem_ofPred_eq] at hxy ⊢
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq]
      have := (ZMod.natCast_eq_natCast_iff' (xy.2 ^ 2) (xy.1 ^ 3 + 4 * xy.1) p).mpr hxy.2
      push_cast at this
      exact this
    · intro uw huw
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at huw
      simp only [Finset.coe_filter, Finset.mem_product, Finset.mem_range, Set.mem_ofPred_eq]
      refine ⟨⟨ZMod.val_lt _, ZMod.val_lt _⟩, ?_⟩
      have := (ZMod.natCast_eq_natCast_iff' (uw.2.val ^ 2) (uw.1.val ^ 3 + 4 * uw.1.val) p).mp
      apply this
      push_cast
      simpa using huw
    · intro xy hxy
      simp only [Finset.coe_filter, Finset.mem_product, Finset.mem_range, Set.mem_ofPred_eq] at hxy
      simp [ZMod.val_natCast, Nat.mod_eq_of_lt hxy.1.1, Nat.mod_eq_of_lt hxy.1.2]
    · intro uw _
      simp
  have hB : ∀ x : ZMod p, ((Finset.univ.filter (fun y : ZMod p => y ^ 2 = x ^ 3 + 4 * x)).card : ℤ)
      = quadraticChar (ZMod p) (x ^ 3 + 4 * x) + 1 := by
    intro x
    have := quadraticChar_card_sqrts (ring_ne2 h) (x ^ 3 + 4 * x)
    rw [Set.toFinset_setOf] at this
    exact_mod_cast this
  rw [hA, Finset.card_filter, Fintype.sum_prod_type]
  push_cast
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← hB x, Finset.card_filter]
  push_cast
  rfl

lemma zero_count (h : p % 4 = 1) :
    (Finset.univ.filter (fun x : ZMod p => x ^ 3 + 4 * x = 0)).card = 3 := by
  have h2 := two_ne h
  have hsq : IsSquare (-1 : ZMod p) := ZMod.exists_sq_eq_neg_one_iff.mpr (by omega)
  obtain ⟨i, hi⟩ := hsq
  have hi0 : i ≠ 0 := by
    intro h0; rw [h0] at hi; simp at hi
  have h2i : (2 : ZMod p) * i ≠ 0 := mul_ne_zero h2 hi0
  rw [Finset.card_eq_three]
  refine ⟨0, 2 * i, -(2 * i), ?_, ?_, ?_, ?_⟩
  · exact h2i.symm
  · intro h0; exact h2i (by linear_combination h0)
  · intro h0
    apply h2i
    have : (2 : ZMod p) * (2 * i) = 0 := by linear_combination h0
    rcases mul_eq_zero.mp this with h5 | h5
    · exact absurd h5 h2
    · exact h5
  · ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · intro hx
      have : x * ((x - 2 * i) * (x + 2 * i)) = 0 := by
        have : x * ((x - 2 * i) * (x + 2 * i)) = x ^ 3 + 4 * x - 4 * x * (i * i + 1) := by ring
        rw [this, ← hi]; simpa using hx
      rcases mul_eq_zero.mp this with h5 | h5
      · left; exact h5
      · rcases mul_eq_zero.mp h5 with h6 | h6
        · right; left; linear_combination h6
        · right; right; linear_combination h6
    · rintro (h5 | h5 | h5)
      · rw [h5]; ring
      · rw [h5]; linear_combination (4 * (2 * i)) * (-hi)
      · rw [h5]; linear_combination (-(4 * (2 * i))) * (-hi)

lemma numSol_eq2 (h : p % 4 = 1) : (numSol p : ℤ) = 2 * (XX p).card + 3 := by
  rw [numSol_eq h]
  have hpt : ∀ x : ZMod p, quadraticChar (ZMod p) (x ^ 3 + 4 * x) + 1
      = 2 * (if x ∈ XX p then 1 else 0) + (if x ^ 3 + 4 * x = 0 then 1 else 0) := by
    intro x
    have hmem : x ∈ XX p ↔ quadraticChar (ZMod p) (x ^ 3 + 4 * x) = 1 := by simp [XX]
    have hq := quadraticChar_isQuadratic (ZMod p) (x ^ 3 + 4 * x)
    have hz := quadraticChar_eq_zero_iff (F := ZMod p) (a := x ^ 3 + 4 * x)
    rcases hq with h0 | h1 | h2
    · have : x ^ 3 + 4 * x = 0 := hz.mp h0
      have hn : x ∉ XX p := by rw [hmem, h0]; norm_num
      rw [if_neg hn, if_pos this, h0]; norm_num
    · have hn : x ∈ XX p := hmem.mpr h1
      have : ¬ (x ^ 3 + 4 * x = 0) := fun h5 => by rw [hz.mpr h5] at h1; simp at h1
      rw [if_pos hn, if_neg this, h1]; norm_num
    · have hn : x ∉ XX p := by rw [hmem, h2]; norm_num
      have : ¬ (x ^ 3 + 4 * x = 0) := fun h5 => by rw [hz.mpr h5] at h2; simp at h2
      rw [if_neg hn, if_neg this, h2]; norm_num
  simp only [hpt, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_boole]
  rw [zero_count h]
  simp

lemma sq_mod4 (x : ℤ) : (x % 2 = 0 → x ^ 2 % 4 = 0) ∧ (x % 2 = 1 → x ^ 2 % 4 = 1) := by
  have : x % 4 = 0 ∨ x % 4 = 1 ∨ x % 4 = 2 ∨ x % 4 = 3 := by omega
  rcases this with h | h | h | h <;>
    simp [pow_two, Int.mul_emod, h] <;> omega

lemma arith8 (A B : ℤ) (hA : A % 2 = 1) (hB : B % 2 = 0) (hAB : (A + B) % 4 = 1) :
    (2 * A + (A ^ 2 + B ^ 2)) % 8 ≠ 7 := by
  have h1 : A % 8 = 1 ∨ A % 8 = 3 ∨ A % 8 = 5 ∨ A % 8 = 7 := by omega
  have h2 : B % 8 = 0 ∨ B % 8 = 2 ∨ B % 8 = 4 ∨ B % 8 = 6 := by omega
  rcases h1 with h1 | h1 | h1 | h1 <;> rcases h2 with h2 | h2 | h2 | h2 <;>
    simp [pow_two, Int.add_emod, Int.mul_emod, h1, h2] <;> omega

lemma sign_main (h : p % 4 = 1) (A B : ℕ) (hpAB : p = A ^ 2 + B ^ 2) (hA : A % 2 = 1)
    (hB : B % 2 = 0) (hAB : (A + B) % 4 = 1) : 0 < (p : ℤ) - (numSol p : ℤ) := by
  have h2 := two_ne h
  have hS : (numSol p : ℤ) - p = phi (4 : ZMod p) := by
    rw [numSol_eq h, Finset.sum_add_distrib]
    simp [phi, ZMod.card]
  have h4 : phi (4 : ZMod p) = quadraticChar (ZMod p) 2 * phi (1 : ZMod p) := by
    have := phi_scale h (1 : ZMod p) 2
    rw [← this]; norm_num
  obtain ⟨g, hg⟩ := quadraticChar_exists_neg_one (ring_ne2 h) (F := ZMod p)
  have hjac := jacobsthal h g hg
  have hsq : (phi (4 : ZMod p)) ^ 2 = (phi (1 : ZMod p)) ^ 2 := by
    rw [h4, mul_pow, quadraticChar_sq_one h2, one_mul]
  have hN : (numSol p : ℤ) % 8 = 7 := by
    have := numSol_eq2 h
    have := XX_card h
    omega
  set S : ℤ := (numSol p : ℤ) - p with hSdef
  set T : ℤ := phi g with hT
  have hST : S ^ 2 + T ^ 2 = 4 * p := by rw [hS, hsq]; exact hjac
  have hp4 : (p : ℤ) % 4 = 1 := by omega
  have hSeven : S % 2 = 0 := by
    by_contra hc
    have h1 : S % 2 = 1 := by omega
    have := (sq_mod4 S).2 h1
    rcases Int.emod_two_eq_zero_or_one T with ht | ht
    · have := (sq_mod4 T).1 ht; omega
    · have := (sq_mod4 T).2 ht; omega
  have hTeven : T % 2 = 0 := by
    by_contra hc
    have h1 : T % 2 = 1 := by omega
    have := (sq_mod4 T).2 h1
    have := (sq_mod4 S).1 hSeven
    omega
  obtain ⟨s, hs⟩ : ∃ s, S = 2 * s := ⟨S / 2, by omega⟩
  obtain ⟨t, ht⟩ : ∃ t, T = 2 * t := ⟨T / 2, by omega⟩
  have hst : s ^ 2 + t ^ 2 = p := by
    have : (2 * s) ^ 2 + (2 * t) ^ 2 = 4 * p := by rw [← hs, ← ht]; exact hST
    nlinarith
  have hpAB' : (A : ℤ) ^ 2 + (B : ℤ) ^ 2 = p := by exact_mod_cast hpAB.symm
  have hA' : (A : ℤ) % 2 = 1 := by omega
  have hB' : (B : ℤ) % 2 = 0 := by omega
  have hAB' : ((A : ℤ) + B) % 4 = 1 := by omega
  have hSp : (2 * s + p) % 8 = 7 := by
    have : S + p = (numSol p : ℤ) := by rw [hSdef]; ring
    omega
  have hsodd : s % 2 = 1 := by omega
  have hteven : t % 2 = 0 := by
    by_contra hc
    have h1 : t % 2 = 1 := by omega
    have := (sq_mod4 t).2 h1
    have := (sq_mod4 s).2 hsodd
    omega
  have hu := two_sq_unique p hp.out s t A B hst hpAB' hA' hteven
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hu with h5 | h5
  · exfalso
    have := arith8 A B hA' hB' hAB'
    apply this
    rw [hpAB', ← h5]
    exact hSp
  · have hApos : (0 : ℤ) < A := by omega
    omega

end


end OMA.S_oeis_a279392

theorem OMA.solution : type_of% @OMA.S_oeis_a279392.main := by
  intro p hp h4 A B hpAB hA hB hAB _
  haveI : Fact p.Prime := ⟨hp⟩
  exact OMA.S_oeis_a279392.sign_main h4 A B hpAB hA hB hAB
