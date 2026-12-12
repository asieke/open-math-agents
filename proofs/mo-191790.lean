import OMAStatements.S_mo_191790

/-!
# One sweep for the first Hilbert coefficient

Source https://mathoverflow.net/questions/191790

Background includes the blowup genus formula, as in Do Van Kien and
Pham Hung Quy, arXiv:2601.21819, and the L-shaped diagrams and Euclidean
algorithms for the three-generator Frobenius problem of Rødseth and
Ramírez Alfonsín–Rødseth. Here we keep one congruence lattice for both
weights. Each division stops early if it reaches a required supporting
slope, and we bound the joint pivot count. We derive the length identity
directly from normal forms, without assuming a genus formula.
-/

open OMA.S_mo_191790 Finset
namespace Chern
noncomputable section

variable {a b c q r : ℕ} {s : Tile}

structure Valid (a b c : ℕ) (s : Tile) : Prop where
  hp : 0 < s.p
  hd : 0 < s.d
  area : s.p * s.H + s.w * s.d = a
  corner : (b : ZMod a) * s.p + c * s.d = 0
  side : (b : ZMod a) * s.w = c * s.H

theorem Valid.cross (h : Valid a b c s) :
    (b : ZMod a) * s.U = c * s.v := by
  have hs := h.side
  unfold Tile.H at hs
  unfold Tile.U
  push_cast at hs ⊢
  linear_combination h.corner + hs

theorem Valid.width (h : Valid a b c s) : s.w < a := by
  have hp := h.hp
  have hd := h.hd
  rw [← h.area]
  unfold Tile.H
  nlinarith

theorem gcd_cast (x y a : ℕ) :
    ((Nat.gcd x y : ℕ) : ZMod a) = x * (Nat.gcdA x y : ZMod a) +
      y * (Nat.gcdB x y : ZMod a) := by
  have he := congrArg (fun t : ℤ => (t : ZMod a)) (Nat.gcd_eq_gcd_ab x y)
  push_cast at he
  exact he

theorem residues [NeZero a] (hc : Nat.gcd (Nat.gcd b a) c = 1) (z : ZMod a) :
    ∃ x y : ℕ, (b : ZMod a) * x + c * y = z := by
  have h := gcd_cast (Nat.gcd b a) c a
  rw [hc, Nat.cast_one, gcd_cast b a a, ZMod.natCast_self, zero_mul, add_zero] at h
  refine ⟨((Nat.gcdA b a : ZMod a) * (Nat.gcdA (Nat.gcd b a) c : ZMod a) * z).val,
    ((Nat.gcdB (Nat.gcd b a) c : ZMod a) * z).val, ?_⟩
  rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
  linear_combination -z * h

theorem initial (ha : 0 < a) (b c : ℕ) : Valid a b c (start a b c) := by
  let d := Nat.gcd b a
  let u := a / d
  let m := (c : ℤ) * Nat.gcdA b a
  let w := (m % (u : ℤ)).toNat
  have hd : 0 < d := Nat.pos_of_dvd_of_pos (Nat.gcd_dvd_right b a) ha
  have hu : 0 < u := Nat.div_pos (Nat.le_of_dvd ha (Nat.gcd_dvd_right b a)) hd
  have hua : u * d = a := Nat.div_mul_cancel (Nat.gcd_dvd_right b a)
  have hne : (u : ℤ) ≠ 0 := by exact_mod_cast hu.ne'
  have hn := Int.emod_nonneg m hne
  have hw : w < u := by
    have ht := Int.emod_lt m hne
    simp only [Int.natAbs_natCast] at ht
    unfold w
    omega
  have hb : (b : ZMod a) * u = 0 := by
    have he : b * u = b / d * a := by
      calc
        _ = b / d * d * u := by rw [Nat.div_mul_cancel (Nat.gcd_dvd_left b a)]
        _ = _ := by rw [mul_assoc, mul_comm d, hua]
    rw [← Nat.cast_mul, he, Nat.cast_mul, ZMod.natCast_self, mul_zero]
  have hs : (b : ZMod a) * w = c * d := by
    have he : (w : ℤ) + (u : ℤ) * (m / u) = m := by
      rw [show (w : ℤ) = m % u from Int.toNat_of_nonneg hn]
      exact Int.emod_add_mul_ediv _ _
    have hg := congrArg (fun t : ℤ => (t : ZMod a)) he
    unfold m at hg
    push_cast at hg
    have hx := gcd_cast b a a
    rw [ZMod.natCast_self,zero_mul,add_zero] at hx
    change (d : ZMod a) = _ at hx
    linear_combination (b : ZMod a) * hg - (c : ZMod a) * hx -
      ((m / u : ℤ) : ZMod a) * hb
  change Valid a b c ⟨u-w,d,w,0⟩
  refine ⟨Nat.sub_pos_of_lt hw,hd,?_,?_,?_⟩
  · change (u-w) * (d+0) + w*d = a
    rw [add_zero, ← add_mul, Nat.sub_add_cancel hw.le, hua]
  · change (b : ZMod a) * ((u-w : ℕ) : ZMod a) + c * d = 0
    rw [Nat.cast_sub hw.le]
    linear_combination hb - hs
  · simpa only [Tile.H, add_zero] using hs

end

/-! ## Change of lattice basis -/

noncomputable section
variable {a b c q r k j : ℕ} {s z : Tile}

structure Move (s z : Tile) (k j : ℕ) : Prop where
  hp : 0 < z.p
  hj : 0 < j
  p : s.p = z.p + k * s.w
  d : z.d = s.d + k * s.H
  w : s.w = z.w + j * z.p
  v : z.v = s.H + (j-1) * z.d

theorem Move.height (h : Move s z k j) : z.H = s.H + j * z.d := by
  have hj := h.hj
  change z.d + z.v = _
  rw [h.v]
  have he : (j - 1) * z.d + z.d = j * z.d := by
    rw [← Nat.succ_mul, show (j-1).succ = j by omega]
  omega

theorem Move.valid (m : Move s z k j) (h : Valid a b c s) : Valid a b c z := by
  have hc : (b : ZMod a) * z.p + c * z.d = 0 := by
    have he := h.corner
    rw [m.p] at he
    rw [m.d]
    push_cast at he ⊢
    linear_combination he - (k : ZMod a) * h.side
  have hd := h.hd
  refine ⟨m.hp,by rw [m.d]; omega,?_,hc,?_⟩
  · calc
      _ = z.p * s.H + s.w * z.d := by rw [m.height,m.w]; ring
      _ = s.p * s.H + s.w * s.d := by rw [m.p,m.d]; ring
      _ = a := h.area
  · have he := h.side
    rw [m.w] at he
    rw [m.height]
    push_cast at he ⊢
    linear_combination he - (j : ZMod a) * hc

theorem Move.left (m : Move s z k j)
    (h : (j-1) * (q * z.p + r * z.d) + r * s.H < q * s.w) :
    r * z.v < q * z.U := by
  have hj := m.hj
  have he : s.w = z.U + (j-1) * z.p := by
    rw [m.w]
    unfold Tile.U
    have e : (j - 1) * z.p + z.p = j * z.p := by
      rw [← Nat.succ_mul, show (j-1).succ = j by omega]
    omega
  rw [he] at h
  rw [m.v]
  nlinarith only [h]

theorem Move.right (m : Move s z k j)
    (h : q * s.w ≤ j * (q * z.p + r * z.d) + r * s.H) :
    q * z.w ≤ r * z.H := by
  rw [m.w] at h
  rw [m.height]
  nlinarith only [h]

end

/-! ## Choosing the two Euclidean quotients -/

noncomputable section
variable {a b c q r : ℕ} {s : Tile}

/-- A pivot preserves area and both congruences, keeps the left
reduction strict, and either reaches the target or halves the width. -/
theorem advance (h : Valid a b c s) (hq : 0 < q)
    (ha : r * s.H < q * s.w) :
    let z := pivot q r s
    Valid a b c z ∧ r * z.v < q * z.U ∧ z.w < s.w ∧
      (q * z.w ≤ r * z.H ∨ 2 * z.w < s.w) := by
  let k := (s.p - 1) / s.w
  let u := s.p - k * s.w
  let t := s.d + k * s.H
  let K := q*u + r*t
  let E := q*s.w - r*s.H - 1
  let j := min (s.w/u) (E/K+1)
  let z := pivot q r s
  have hw : 0 < s.w := Nat.pos_of_ne_zero fun he => by simp [he] at ha
  have hp := h.hp
  have hk : k * s.w ≤ s.p - 1 := Nat.div_mul_le_self _ _
  have hk' : s.p - 1 < k * s.w + s.w := Nat.lt_div_mul_add hw
  have hu : 0 < u := by unfold u; omega
  have hu' : u ≤ s.w := by unfold u; omega
  have hK : 0 < K := by unfold K; positivity
  have hj : 0 < j := lt_min (Nat.div_pos hu' hu) (Nat.succ_pos _)
  have hwj : j * u ≤ s.w := (Nat.le_div_iff_mul_le hu).mp (min_le_left _ _)
  have m : Move s z k j := by
    refine ⟨hu,hj,?_,rfl,?_,rfl⟩
    · change s.p = u + k * s.w
      unfold u
      omega
    · change s.w = s.w-j*u + j*u
      omega
  change Valid a b c z ∧ r * z.v < q * z.U ∧ z.w < s.w ∧ _
  refine ⟨m.valid h,m.left ?_,?_,?_⟩
  · have hle : j ≤ E/K+1 := min_le_right _ _
    have e : (j-1) * K ≤ E := (Nat.le_div_iff_mul_le hK).mp (by omega)
    change (j-1) * K + r*s.H < q*s.w
    unfold E at e
    omega
  · change s.w-j*u < s.w
    have := Nat.mul_pos hj hu
    omega
  · by_cases he : j = E/K+1
    · left
      apply m.right
      have e : E < j*K := (Nat.div_lt_iff_lt_mul hK).mp (by omega)
      change q*s.w ≤ j*K + r*s.H
      unfold E at e
      omega
    · right
      have hj' : j = s.w/u := by unfold j at *; omega
      have hlt : s.w < j*u + u := by rw [hj']; exact Nat.lt_div_mul_add hu
      have hle : u ≤ j*u := Nat.le_mul_of_pos_left _ hj
      change 2 * (s.w-j*u) < s.w
      omega

end

/-! ## Joint pivot bound -/

noncomputable section
variable {a b c q r : ℕ} {s z : Tile}

structure Complete (a b c q r : ℕ) (s : Tile) : Prop extends Valid a b c s where
  left : r * s.v < q * s.U
  right : q * s.w ≤ r * s.H

theorem idle (h : q * s.w ≤ r * s.H) (fuel : ℕ) :
    sweep q r fuel s = (0,s) := by
  cases fuel with
  | zero => rfl
  | succ n => rw [sweep,if_pos h]

theorem reaches (hq : 0 < q) (fuel : ℕ) (h : Valid a b c s) (hl : r * s.v < q * s.U)
    (hf : s.w < 2^fuel ∨ q * s.w ≤ r * s.H) :
    Complete a b c q r (sweep q r fuel s).2 := by
  induction fuel generalizing s with
  | zero =>
    have hr : q * s.w ≤ r * s.H := by
      rcases hf with hn|hn
      · simp [show s.w = 0 by simpa using hn]
      · exact hn
    exact ⟨h,hl,hr⟩
  | succ n ih =>
    by_cases hr : q * s.w ≤ r * s.H
    · rw [idle hr]
      exact ⟨h,hl,hr⟩
    rw [sweep,if_neg hr]
    obtain ⟨hv,hl',_,he⟩ := advance h hq (lt_of_not_ge hr)
    apply ih hv hl'
    rcases he with he|he
    · exact .inr he
    rw [pow_succ] at hf
    left
    omega

theorem cost (hq : 0 < q) (fuel : ℕ) (h : Valid a b c s) :
    let y := sweep q r fuel s
    2 ^ y.1 * max 1 y.2.w ≤ 2 * max 1 s.w := by
  induction fuel generalizing s with
  | zero => simp [sweep]
  | succ n ih =>
    by_cases hr : q * s.w ≤ r * s.H
    · rw [idle hr]
      simp
    obtain ⟨hv,_,hlt,hs⟩ := advance h hq (lt_of_not_ge hr)
    let z := pivot q r s
    rw [sweep,if_neg hr]
    change 2 ^ ((sweep q r n z).1 + 1) * max 1 (sweep q r n z).2.w ≤ _
    by_cases he : q * z.w ≤ r * z.H
    · rw [idle he]
      change 2^(0+1) * max 1 z.w ≤ _
      change z.w < s.w at hlt
      norm_num
      omega
    · have hw : 0 < z.w := Nat.pos_of_ne_zero fun h0 => by simp [h0] at he
      have hhalf : 2 * z.w < s.w := hs.resolve_left he
      have e : 2^(sweep q r n z).1 * max 1 (sweep q r n z).2.w ≤ 2 * max 1 z.w := ih hv
      rw [pow_succ,mul_right_comm]
      omega

theorem fuel_ok (h : Valid a b c s) : s.w < 2 ^ (Nat.log 2 a + 1) :=
  h.width.trans (Nat.lt_pow_succ_log_self (by decide : 1 < 2) a)

theorem cost_pair (ha : 0 < a) (hab : a < b) (s : Tile) (h : Valid a b c s) (fuel : ℕ) :
    let z := sweep (b-a) (c-a) fuel s
    let y := sweep b c fuel z.2
    Valid a b c z.2 → z.1 + y.1 ≤ Nat.log 2 a + 2 := by
  intro z y hz
  have hz' : 2^z.1 * max 1 z.2.w ≤ 2 * max 1 s.w := cost (Nat.sub_pos_of_lt hab) fuel h
  have hy' : 2^y.1 * max 1 y.2.w ≤ 2 * max 1 z.2.w := cost (ha.trans hab) fuel hz
  have hw := h.width
  have hp : 2^(z.1+y.1) ≤ 4*a := by
    calc
      _ = 2^z.1 * 2^y.1 := pow_add _ _ _
      _ ≤ 2^z.1 * (2^y.1 * max 1 y.2.w) := Nat.mul_le_mul_left _
        (Nat.le_mul_of_pos_right _ (by omega))
      _ ≤ 2^z.1 * (2 * max 1 z.2.w) := Nat.mul_le_mul_left _ hy'
      _ = 2 * (2^z.1 * max 1 z.2.w) := by ring
      _ ≤ _ := by omega
  have hp' : 2^(z.1+y.1) < 2^(Nat.log 2 a + 2 + 1) := by
    have hn := Nat.lt_pow_succ_log_self (by decide : 1 < 2) a
    rw [show Nat.log 2 a + 2 + 1 = (Nat.log 2 a).succ + 2 by omega,
      pow_add 2 (Nat.log 2 a).succ 2]
    norm_num
    omega
  exact Nat.le_of_lt_succ ((pow_lt_pow_iff_right₀ (by decide : (1:ℕ) < 2)).mp hp')

end

/-! ## Normal forms -/

noncomputable section
variable {a b c q r x y : ℕ} {s : Tile}

def cells (s : Tile) : Finset (ℕ × ℕ) :=
  range s.p ×ˢ range s.H ∪ Ico s.p s.U ×ˢ range s.d

theorem parts_disjoint (s : Tile) :
    Disjoint (range s.p ×ˢ range s.H) (Ico s.p s.U ×ˢ range s.d) := by
  apply disjoint_left.mpr
  rintro ⟨x,y⟩ hx hy
  simp only [mem_product,mem_range,mem_Ico] at hx hy
  omega

theorem mem_cells : (x,y) ∈ cells s ↔
    x < s.U ∧ y < s.H ∧ (x < s.p ∨ y < s.d) := by
  simp only [cells,mem_union,mem_product,mem_range,mem_Ico,Tile.U,Tile.H]
  omega

theorem cell_count (h : Valid a b c s) : (cells s).card = a := by
  unfold cells
  rw [card_union_of_disjoint (parts_disjoint s)]
  simpa [card_product,Tile.U] using h.area

theorem corner_bound {i j m n : ℕ} (hi : i < m) (hj : j < n) :
    i + j < m*n := by
  have e := Nat.mul_le_mul hi hj
  nlinarith

theorem cell_length (h : Valid a b c s) (hx : (x,y) ∈ cells s) : x+y < a := by
  obtain ⟨hu,hh,he⟩ := mem_cells.mp hx
  rw [← h.area]
  rcases he with hp | hd
  · exact (corner_bound hp hh).trans_le (Nat.le_add_right _ _)
  · apply (corner_bound hu hd).trans_le
    unfold Tile.U Tile.H
    nlinarith

def key (a b c x y : ℕ) : ZMod a := b * (x : ZMod a) + c * (y : ZMod a)

theorem lower (h : Complete a b c q r s) (hq : 0 < q)
    (x y : ℕ) (he : (x,y) ∉ cells s) :
    ∃ u v, key a b c u v = key a b c x y ∧
      q*u + r*v ≤ q*x + r*y ∧
      (s.v+1)*(q*u + r*v) + v < (s.v+1)*(q*x + r*y) + y := by
  by_cases hu : s.U ≤ x
  · have hw : q*(x-s.U) + r*(y+s.v) < q*x + r*y := by
      have hl := h.left
      have hx := Nat.sub_add_cancel hu
      nlinarith only [hl,congrArg (fun n => q*n) hx]
    refine ⟨x-s.U,y+s.v,?_,hw.le,?_⟩
    · unfold key
      rw [Nat.cast_sub hu,Nat.cast_add]
      linear_combination -h.toValid.cross
    · have e := Nat.mul_le_mul_left (s.v+1) hw
      nlinarith only [e]
  by_cases hh : s.H ≤ y
  · have hw : q*(x+s.w) + r*(y-s.H) ≤ q*x + r*y := by
      have hr := h.right
      have hy := Nat.sub_add_cancel hh
      nlinarith only [hr,congrArg (fun n => r*n) hy]
    refine ⟨x+s.w,y-s.H,?_,hw,?_⟩
    · unfold key
      rw [Nat.cast_add,Nat.cast_sub hh]
      linear_combination h.side
    · have e := Nat.mul_le_mul_left (s.v+1) hw
      have hd := h.hd
      have hp : 0 < s.H := by unfold Tile.H; omega
      omega
  rw [mem_cells] at he
  have hp : s.p ≤ x := by omega
  have hd : s.d ≤ y := by omega
  have hw : q*(x-s.p) + r*(y-s.d) < q*x + r*y := by
    have hl := mul_pos hq h.hp
    have hx := Nat.sub_add_cancel hp
    have hy := Nat.sub_add_cancel hd
    nlinarith only [hl,congrArg (fun n => q*n) hx,congrArg (fun n => r*n) hy,
      Nat.zero_le (r*s.d)]
  refine ⟨x-s.p,y-s.d,?_,hw.le,?_⟩
  · unfold key
    rw [Nat.cast_sub hp,Nat.cast_sub hd]
    linear_combination -h.corner
  · have e := Nat.mul_lt_mul_of_pos_left hw (Nat.succ_pos s.v)
    exact Nat.add_lt_add_of_lt_of_le e (Nat.sub_le _ _)

theorem representative (h : Complete a b c q r s) (hq : 0 < q) (x y : ℕ) :
    ∃ u v, (u,v) ∈ cells s ∧ key a b c u v = key a b c x y ∧ q*u+r*v ≤ q*x+r*y := by
  induction hn : (s.v+1)*(q*x+r*y)+y using Nat.strong_induction_on generalizing x y with
  | h n ih =>
    by_cases he : (x,y) ∈ cells s
    · exact ⟨x,y,he,rfl,le_rfl⟩
    obtain ⟨u,v,hk,hl,hd⟩ := lower h hq x y he
    rw [hn] at hd
    obtain ⟨i,j,hm,ht,hw⟩ := ih _ hd u v rfl
    exact ⟨i,j,hm,ht.trans hk,hw.trans hl⟩

end

/-! ## Rectangular moments -/

noncomputable section
variable {a b c q r : ℕ} {s : Tile}

theorem rectangle (q r o m n : ℕ) :
    2 * (∑ i ∈ range m, ∑ j ∈ range n, (q * (o+i) + r*j)) = block q r o m n := by
  simp only [mul_add, sum_add_distrib, sum_const, card_range, smul_eq_mul, ← mul_sum]
  rw [← Finset.mul_sum _ (fun x => x) r, ← Finset.mul_sum _ (fun x => x) q]
  unfold block
  calc
    _ = 2*m*n*q*o + n*q*((∑ i ∈ range m, i) * 2) + m*r*((∑ j ∈ range n, j) * 2) := by ring
    _ = _ := by rw [sum_range_id_mul_two,sum_range_id_mul_two]; ring

theorem cells_sum (q r : ℕ) (s : Tile) :
    2 * (∑ e ∈ cells s, (q * e.1 + r * e.2)) = moment q r s := by
  unfold cells moment
  rw [sum_union (parts_disjoint s), mul_add, sum_product, sum_product,
    sum_Ico_eq_sum_range _ s.p s.U]
  have h : s.U - s.p = s.w := by simp [Tile.U]
  rw [h]
  congr 1
  · simpa using rectangle q r 0 s.p s.H
  · exact rectangle q r s.p s.w s.d

def value (q r : ℕ) (e : ℕ × ℕ) := q * e.1 + r * e.2

/-- One representative shorter than a, and a lower bound against
all nonnegative representatives of its residue. -/
def Minimal (a b c q r : ℕ) (M : ZMod a → ℕ) : Prop :=
  (∀ z, ∃ x y : ℕ, x+y < a ∧ key a b c x y = z ∧ q*x+r*y = M z) ∧
  (∀ x y : ℕ, M (key a b c x y) ≤ q*x+r*y)

theorem profile [NeZero a] (hc : Nat.gcd (Nat.gcd b a) c = 1)
    (h : Complete a b c q r s) (hq : 0 < q) :
    ∃ M : ZMod a → ℕ, Minimal a b c q r M ∧ 2 * ∑ z, M z = moment q r s := by
  let f : cells s → ZMod a := fun e => key a b c e.1.1 e.1.2
  have hb : Function.Bijective f := by
    apply (Fintype.bijective_iff_surjective_and_card _).mpr
    refine ⟨?_,by rw [Fintype.card_coe, ZMod.card, cell_count h.toValid]⟩
    intro z
    obtain ⟨x,y,he⟩ := residues hc z
    obtain ⟨u,v,hm,hk,_⟩ := representative h hq x y
    exact ⟨⟨(u,v),hm⟩,hk.trans he⟩
  let e := Equiv.ofBijective f hb
  let M (z : ZMod a) := value q r (e.symm z).1
  refine ⟨M,⟨?_,?_⟩,?_⟩
  · intro z
    refine ⟨(e.symm z).1.1,(e.symm z).1.2,?_,e.apply_symm_apply z,rfl⟩
    exact cell_length h.toValid (e.symm z).2
  · intro x y
    obtain ⟨u,v,hm,hk,hl⟩ := representative h hq x y
    change e ⟨(u,v),hm⟩ = key a b c x y at hk
    unfold M
    rw [← hk, e.symm_apply_apply]
    exact hl
  · have he : (∑ i : cells s, value q r i.1) = ∑ z, M z := by
      apply Fintype.sum_equiv e
      intro i
      unfold M
      rw [e.symm_apply_apply]
    rw [← he]
    change 2 * (∑ i ∈ (cells s).attach, value q r i.1) = _
    rw [sum_attach]
    exact cells_sum q r s

end

/-! ## Thresholds along the residue classes -/

noncomputable section
variable {a b c N : ℕ} {M L : ZMod a → ℕ}

structure Row (a b c N : ℕ) (F : ZMod a → ℕ) : Prop where
  res : ∀ z, (F z : ZMod a) = z
  reaches : ∀ z, F z ∈ exponents a b c N
  least : ∀ m ∈ exponents a b c N, F (m : ZMod a) ≤ m

theorem progress {m n : ℕ} (h : (m : ZMod a) = (n : ZMod a)) (hl : m ≤ n) :
    ∃ i : ℕ, n = m + a*i := by
  have hd := (Nat.modEq_iff_dvd' hl).mp ((ZMod.natCast_eq_natCast_iff m n a).mp h)
  obtain ⟨i,hi⟩ := hd
  exact ⟨i,by omega⟩

theorem Row.mem (h : Row a b c N M) (m : ℕ) :
    m ∈ exponents a b c N ↔ M (m : ZMod a) ≤ m := by
  refine ⟨h.least m, fun he => ?_⟩
  obtain ⟨t,ht⟩ := progress (h.res (m : ZMod a)) he
  obtain ⟨i,x,y,hN,hx⟩ := h.reaches (m : ZMod a)
  refine ⟨i+t,x,y,by omega,?_⟩
  rw [hx] at ht
  nlinarith only [ht]

theorem key_cast (a b c i x y : ℕ) :
    ((a*i+b*x+c*y : ℕ) : ZMod a) = key a b c x y := by
  simp [key]

theorem initial_row (h : Minimal a b c b c M) : Row a b c 0 M := by
  constructor
  · intro z
    obtain ⟨x,y,_,hk,hv⟩ := h.1 z
    rw [← hv]
    simpa using (key_cast a b c 0 x y).trans hk
  · intro z
    obtain ⟨x,y,_,_,hv⟩ := h.1 z
    exact ⟨0,x,y,Nat.zero_le _,by simpa using hv.symm⟩
  · rintro _ ⟨i,x,y,_,rfl⟩
    rw [key_cast]
    have := h.2 x y
    omega

theorem identity_shift (hab : a < b) (hbc : b < c) (i x y : ℕ) :
    a*i+b*x+c*y = (b-a)*x + (c-a)*y + a*(i+x+y) := by
  have he := congrArg (fun m => m*x) (Nat.sub_add_cancel hab.le)
  have he' := congrArg (fun m => m*y) (Nat.sub_add_cancel (hab.trans hbc).le)
  nlinarith only [he,he']

theorem shifted_row (hab : a < b) (hbc : b < c) (hN : a ≤ N+1)
    (h : Minimal a b c (b-a) (c-a) L) :
    Row a b c N (fun z => L z + a*N) := by
  have hit (z : ZMod a) : ∃ i x y, i+x+y=N ∧ key a b c x y = z ∧
      L z + a*N = a*i+b*x+c*y := by
    obtain ⟨x,y,ht,hk,hv⟩ := h.1 z
    have ht' : N-(x+y)+x+y = N := by omega
    refine ⟨N-(x+y),x,y,ht',hk,?_⟩
    rw [identity_shift hab hbc, ht', hv]
  constructor
  · intro z
    obtain ⟨i,x,y,_,hk,he⟩ := hit z
    rw [he, key_cast, hk]
  · intro z
    obtain ⟨i,x,y,hi,_,he⟩ := hit z
    exact ⟨i,x,y,hi.ge,he⟩
  · rintro _ ⟨i,x,y,hi,rfl⟩
    rw [key_cast, identity_shift hab hbc]
    exact Nat.add_le_add (h.2 x y) (Nat.mul_le_mul_left _ hi)

theorem cheaper (h : Minimal a b c b c M) (h' : Minimal a b c (b-a) (c-a) L) (z : ZMod a) :
    L z ≤ M z := by
  obtain ⟨x,y,_,hk,hv⟩ := h.1 z
  have he := h'.2 x y
  rw [hk] at he
  rw [← hv]
  exact he.trans (Nat.add_le_add (Nat.mul_le_mul_right _ (Nat.sub_le ..))
    (Nat.mul_le_mul_right _ (Nat.sub_le ..)))

end

/-! ## Counting monomials -/

noncomputable section
variable {a b c n : ℕ} {M T L : ZMod a → ℕ}

theorem lengths (h : Row a b c 0 M) (g : Row a b c (n+1) T) :
    ∃ l : ZMod a → ℕ, ∀ z, T z = M z + a*l z := by
  have he (z : ZMod a) : M z ≤ T z := by
    have hm : T z ∈ exponents a b c 0 := by
      obtain ⟨i,x,y,_,hk⟩ := g.reaches z
      exact ⟨i,x,y,Nat.zero_le _,hk⟩
    simpa only [g.res] using h.least _ hm
  exact Classical.skolem.mp (fun z => progress ((h.res z).trans (g.res z).symm) (he z))

theorem count_lengths [NeZero a] (ha : 0 < a)
    (h : Row a b c 0 M) (g : Row a b c (n+1) T)
    (l : ZMod a → ℕ) (e : ∀ z, T z = M z + a*l z) :
    hilbert a b c n = ∑ z, l z := by
  let A := exponents a b c 0 \ exponents a b c (n+1)
  have res (z : ZMod a) (i : ℕ) : ((M z + a*i : ℕ) : ZMod a) = z := by simp [h.res]
  have mem (z : ZMod a) (i : Fin (l z)) : M z + a*i.val ∈ A := by
    change _ ∈ exponents a b c 0 ∧ _ ∉ exponents a b c (n+1)
    rw [h.mem, g.mem, res, e, not_le]
    exact ⟨Nat.le_add_right _ _,Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_left i.isLt ha) _⟩
  let f : (Σ z, Fin (l z)) → A := fun ⟨z,i⟩ => ⟨_,mem z i⟩
  have hf : Function.Bijective f := by
    constructor
    · rintro ⟨u,i⟩ ⟨v,j⟩ he
      have he : M u + a*i.val = M v + a*j.val := congrArg Subtype.val he
      have ez : u = v := by rw [← res u i.val, he, res]
      subst v
      have eq : i = j := Fin.ext (Nat.mul_left_cancel ha (Nat.add_left_cancel he))
      rw [eq]
    · rintro ⟨m,hm,hn⟩
      rw [h.mem] at hm
      rw [g.mem, e, not_le] at hn
      obtain ⟨i,hi⟩ := progress (h.res (m : ZMod a)) hm
      have hlt : i < l (m : ZMod a) := by
        have he : M (m : ZMod a) + a*i < M (m : ZMod a) + a*l (m : ZMod a) := hi.symm.trans_lt hn
        exact Nat.lt_of_mul_lt_mul_left (Nat.lt_of_add_lt_add_left he)
      exact ⟨⟨m,⟨i,hlt⟩⟩,Subtype.ext hi.symm⟩
  change A.ncard = _
  rw [← Nat.card_coe_set_eq, ← Nat.card_congr (Equiv.ofBijective f hf), Nat.card_sigma]
  simp

theorem total [NeZero a] (ha : 0 < a)
    (h : Row a b c 0 M) (g : Row a b c (n+1) (fun z => L z + a*(n+1))) :
    (∑ z, L z) + a * (a*(n+1)) = (∑ z, M z) + a * hilbert a b c n := by
  obtain ⟨l,he⟩ := lengths h g
  rw [count_lengths ha h g l he]
  have hs := Finset.sum_congr (rfl : (univ : Finset (ZMod a)) = univ)
    (fun z _ => he z)
  simpa only [sum_add_distrib, sum_const, card_univ, ZMod.card, smul_eq_mul,
    ← Finset.mul_sum] using hs

end

/-! ## Extracting the coefficient -/

noncomputable section
variable {a b c n : ℕ} {s z : Tile}

theorem extract (ha : 0 < a) {m t l k : ℕ} (he : t + a*k = m + a*l) (ht : t ≤ m) :
    l + (2*m - 2*t) / (2*a) = k := by
  have hle : l ≤ k := by
    by_contra! hh
    have := Nat.mul_lt_mul_of_pos_left hh ha
    omega
  have hc : m = t + a*(k-l) := by
    rw [Nat.mul_sub]
    have := Nat.mul_le_mul_left a hle
    omega
  have hd : 2*m - 2*t = 2*a*(k-l) := by
    rw [hc,mul_add,Nat.add_sub_cancel_left,mul_assoc]
  rw [hd,Nat.mul_div_cancel_left _ (by positivity)]
  omega

theorem answer [NeZero a] (ha : 0 < a) (hab : a < b) (hbc : b < c)
    (hc : Nat.gcd (Nat.gcd b a) c = 1)
    (hs : Complete a b c (b-a) (c-a) s) (hz : Complete a b c b c z) (hn : a ≤ n+2) :
    hilbert a b c n + (moment b c z - moment (b-a) (c-a) s) / (2*a) = a*(n+1) := by
  obtain ⟨M,hM,hz'⟩ := profile hc hz (ha.trans hab)
  obtain ⟨L,hL,hs'⟩ := profile hc hs (Nat.sub_pos_of_lt hab)
  have g := shifted_row (N := n+1) hab hbc hn hL
  rw [← hz',← hs']
  exact extract ha (total ha (initial_row hM) g) (sum_le_sum (fun z _ => cheaper hM hL z))

theorem carry (hab : a < b) (hbc : b < c) (hs : Complete a b c (b-a) (c-a) s) :
    c*s.v < b*s.U := by
  have h := hs.left
  have hu : s.v < s.U := by
    by_contra! he
    exact h.not_ge (Nat.mul_le_mul (by omega) he)
  have e1 := congrArg (fun x => x*s.v) (Nat.sub_add_cancel (hab.trans hbc).le)
  have e2 := congrArg (fun x => x*s.U) (Nat.sub_add_cancel hab.le)
  nlinarith only [h,e1,e2,Nat.mul_le_mul_left a hu.le]

end
end Chern

open Chern

theorem OMA.solution : type_of% @OMA.S_mo_191790.main := by
  intro a b c ha hab hbc hc
  let _ : NeZero a := ⟨ha.ne'⟩
  let s := start a b c
  let N := Nat.log 2 a + 1
  let z := sweep (b-a) (c-a) N s
  let y := sweep b c N z.2
  have hs : Valid a b c s := initial ha b c
  have hl : (c-a)*s.v < (b-a)*s.U := by
    have hp := hs.hp
    have hu : 0 < s.U := by unfold Tile.U; omega
    rw [show s.v = 0 by rfl,mul_zero]
    exact Nat.mul_pos (Nat.sub_pos_of_lt hab) hu
  have hz : Complete a b c (b-a) (c-a) z.2 :=
    reaches (Nat.sub_pos_of_lt hab) N hs hl (.inl (fuel_ok hs))
  have hy : Complete a b c b c y.2 :=
    reaches (ha.trans hab) N hz.toValid (carry hab hbc hz) (.inl (fuel_ok hz.toValid))
  exact ⟨cost_pair ha hab s hs N hz.toValid, fun n hn => answer ha hab hbc hc hz hy hn⟩
