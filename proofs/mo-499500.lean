import OMAStatements.S_mo_499500

namespace MO499500

structure E (l : ℕ) : Type where
  a : ZMod (l ^ 2)
  x : ZMod l
  y : ZMod l
  z : ZMod l

variable {l : ℕ}

def cst (l : ℕ) : ZMod (l ^ 2) →+* ZMod l := ZMod.castHom (dvd_pow_self l two_ne_zero) (ZMod l)

instance : Add (E l) := ⟨fun p q => ⟨p.a + q.a, p.x + q.x, p.y + q.y, p.z + q.z⟩⟩
instance : Neg (E l) := ⟨fun p => ⟨-p.a, -p.x, -p.y, -p.z⟩⟩
instance : Zero (E l) := ⟨⟨0, 0, 0, 0⟩⟩
instance : One (E l) := ⟨⟨1, 0, 0, 0⟩⟩
instance : Mul (E l) := ⟨fun p q => ⟨p.a * q.a, cst l p.a * q.x + cst l q.a * p.x,
  cst l p.a * q.y + cst l q.a * p.y, cst l p.a * q.z + cst l q.a * p.z + p.x * q.y - p.y * q.x⟩⟩

theorem E.ext' {p q : E l} (h1 : p.a = q.a) (h2 : p.x = q.x) (h3 : p.y = q.y) (h4 : p.z = q.z) :
    p = q := by
  cases p; cases q; simp_all

@[simp] theorem add_a (p q : E l) : (p + q).a = p.a + q.a := rfl
@[simp] theorem add_x (p q : E l) : (p + q).x = p.x + q.x := rfl
@[simp] theorem add_y (p q : E l) : (p + q).y = p.y + q.y := rfl
@[simp] theorem add_z (p q : E l) : (p + q).z = p.z + q.z := rfl
@[simp] theorem neg_a (p : E l) : (-p).a = -p.a := rfl
@[simp] theorem neg_x (p : E l) : (-p).x = -p.x := rfl
@[simp] theorem neg_y (p : E l) : (-p).y = -p.y := rfl
@[simp] theorem neg_z (p : E l) : (-p).z = -p.z := rfl
@[simp] theorem zero_a : (0 : E l).a = 0 := rfl
@[simp] theorem zero_x : (0 : E l).x = 0 := rfl
@[simp] theorem zero_y : (0 : E l).y = 0 := rfl
@[simp] theorem zero_z : (0 : E l).z = 0 := rfl
@[simp] theorem one_a : (1 : E l).a = 1 := rfl
@[simp] theorem one_x : (1 : E l).x = 0 := rfl
@[simp] theorem one_y : (1 : E l).y = 0 := rfl
@[simp] theorem one_z : (1 : E l).z = 0 := rfl
@[simp] theorem mul_a (p q : E l) : (p * q).a = p.a * q.a := rfl
@[simp] theorem mul_x (p q : E l) : (p * q).x = cst l p.a * q.x + cst l q.a * p.x := rfl
@[simp] theorem mul_y (p q : E l) : (p * q).y = cst l p.a * q.y + cst l q.a * p.y := rfl
@[simp] theorem mul_z (p q : E l) : (p * q).z =
    cst l p.a * q.z + cst l q.a * p.z + p.x * q.y - p.y * q.x := rfl

instance instRingE : Ring (E l) := Ring.ofMinimalAxioms
  (fun p q r => E.ext' (by simp [add_assoc]) (by simp [add_assoc]) (by simp [add_assoc]) (by simp [add_assoc]))
  (fun p => E.ext' (by simp) (by simp) (by simp) (by simp))
  (fun p => E.ext' (by simp) (by simp) (by simp) (by simp))
  (fun p q r => E.ext' (by simp; ring) (by simp; ring) (by simp; ring) (by simp; ring))
  (fun p => E.ext' (by simp) (by simp) (by simp) (by simp))
  (fun p => E.ext' (by simp) (by simp) (by simp) (by simp))
  (fun p q r => E.ext' (by simp; ring) (by simp; ring) (by simp; ring) (by simp; ring))
  (fun p q r => E.ext' (by simp; ring) (by simp; ring) (by simp; ring) (by simp; ring))

def iota (l : ℕ) : ZMod (l ^ 2) →+* E l where
  toFun a := ⟨a, 0, 0, 0⟩
  map_one' := rfl
  map_mul' p q := E.ext' rfl (by simp) (by simp) (by simp)
  map_zero' := rfl
  map_add' p q := E.ext' rfl (by simp) (by simp) (by simp)

theorem noncomm (hl : 2 < l) :
    (⟨0, 1, 0, 0⟩ : E l) * ⟨0, 0, 1, 0⟩ ≠ ⟨0, 0, 1, 0⟩ * ⟨0, 1, 0, 0⟩ := by
  intro h
  have := congrArg E.z h
  simp at this
  have h2 : ((2 : ℕ) : ZMod l) = 0 := by
    push_cast; linear_combination this
  rw [ZMod.natCast_eq_zero_iff] at h2
  have := Nat.le_of_dvd (by norm_num) h2
  omega


open OMA.S_mo_499500 Polynomial

theorem intCast_E (m : ℤ) : ((m : ℤ) : E l) = ⟨(m : ZMod (l ^ 2)), 0, 0, 0⟩ :=
  (map_intCast (iota l) m).symm

theorem taylor {A : Type} [Ring A] (p : Polynomial ℤ) (n : ℤ) (j : A) (hj : j * j = 0) :
    p.eval₂ (Int.castRingHom A) ((n : A) + j) =
      ((p.eval n : ℤ) : A) + ((p.derivative.eval n : ℤ) : A) * j := by
  have hjn : j * (n : A) = (n : A) * j := ((Int.cast_commute n j).symm).eq
  have key : ∀ q : Polynomial ℤ, q.eval₂ (Int.castRingHom A) ((n : A) + j) =
      ((q.eval n : ℤ) : A) + ((q.derivative.eval n : ℤ) : A) * j →
      (q * X).eval₂ (Int.castRingHom A) ((n : A) + j) =
      (((q * X).eval n : ℤ) : A) + (((q * X).derivative.eval n : ℤ) : A) * j := by
    intro q hq
    rw [eval₂_mul_X, hq, derivative_mul, derivative_X]
    simp only [eval_mul, eval_X, eval_add, eval_one, mul_one, Int.cast_mul, Int.cast_add]
    have e1 : ((q.eval n : ℤ) : A) * (n : A) = (n : A) * ((q.eval n : ℤ) : A) :=
      (Int.cast_commute _ _).eq
    calc (((q.eval n : ℤ) : A) + ((q.derivative.eval n : ℤ) : A) * j) * ((n : A) + j)
        = ((q.eval n : ℤ) : A) * (n : A) + ((q.eval n : ℤ) : A) * j
          + ((q.derivative.eval n : ℤ) : A) * (j * (n : A))
          + ((q.derivative.eval n : ℤ) : A) * (j * j) := by noncomm_ring
      _ = _ := by rw [hjn, hj]; noncomm_ring
  induction p using Polynomial.induction_on with
  | C a => rw [eval₂_C, derivative_C, eval_C, eval_zero]; simp
  | add p q hp hq =>
    rw [eval₂_add, hp, hq, derivative_add]
    simp only [eval_add, Int.cast_add, add_mul]
    abel
  | monomial k a h =>
    have := key _ h
    rwa [pow_succ, ← mul_assoc]

def polys : Formula → List (Polynomial ℤ)
  | .falsum => []
  | .vanishes p => [p]
  | .implies a b => polys a ++ polys b
  | .forallX b => polys b

theorem transfer {A B : Type} [Ring A] [Ring B] (S : Set (Polynomial ℤ))
    (hf : ∀ x : A, ∃ y : B, ∀ p ∈ S,
      (p.eval₂ (Int.castRingHom A) x = 0 ↔ p.eval₂ (Int.castRingHom B) y = 0))
    (hg : ∀ y : B, ∃ x : A, ∀ p ∈ S,
      (p.eval₂ (Int.castRingHom A) x = 0 ↔ p.eval₂ (Int.castRingHom B) y = 0)) :
    ∀ φ : Formula, (∀ p ∈ polys φ, p ∈ S) → ∀ (x : A) (y : B), (∀ p ∈ S,
      (p.eval₂ (Int.castRingHom A) x = 0 ↔ p.eval₂ (Int.castRingHom B) y = 0)) →
      (φ.Holds x ↔ φ.Holds y) := by
  intro φ
  induction φ with
  | falsum => intro _ x y _; simp [Formula.Holds]
  | vanishes p => intro hS x y h; simpa [Formula.Holds] using h p (hS p (by simp [polys]))
  | implies a b iha ihb =>
    intro hS x y h
    simp only [Formula.Holds]
    rw [iha (fun p hp => hS p (by simp [polys, hp])) x y h,
      ihb (fun p hp => hS p (by simp [polys, hp])) x y h]
  | forallX b ih =>
    intro hS _ _ _
    have hS' : ∀ p ∈ polys b, p ∈ S := fun p hp => hS p (by simpa [polys] using hp)
    simp only [Formula.Holds]
    constructor
    · intro H w
      obtain ⟨z, hz⟩ := hg w
      exact (ih hS' z w hz).1 (H z)
    · intro H z
      obtain ⟨w, hw⟩ := hf z
      exact (ih hS' z w hw).2 (H w)

def orF (a b : Formula) : Formula := .implies (.implies a .falsum) b

theorem exists_D (k : ℕ) : ∃ φ : Formula, ∀ (R : Type) [Ring R] (x : R),
    φ.Holds x ↔ ∃ m < k, x = (m : R) := by
  induction k with
  | zero => exact ⟨.falsum, fun R _ x => by simp [Formula.Holds]⟩
  | succ k ih =>
    obtain ⟨φ, hφ⟩ := ih
    refine ⟨orF (.vanishes (X - C (k : ℤ))) φ, fun R _ x => ?_⟩
    simp only [orF, Formula.Holds, hφ]
    have hk : (X - C (k : ℤ)).eval₂ (Int.castRingHom R) x = x - (k : R) := by
      simp
    rw [hk, sub_eq_zero]
    constructor
    · intro h
      by_cases hx : x = (k : R)
      · exact ⟨k, by omega, hx⟩
      · obtain ⟨m, hm, e⟩ := h hx
        exact ⟨m, by omega, e⟩
    · rintro ⟨m, hm, e⟩ hx
      refine ⟨m, ?_, e⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 hm with h | h
      · exact h
      · exact absurd (h ▸ e) hx

theorem exists_q (l : ℕ) [NeZero l] : ∃ q : Sentence, ForcesCommutativity q ∧
    q.val.Holds (0 : ZMod (l ^ 2)) := by
  obtain ⟨φ, hφ⟩ := exists_D (l ^ 2)
  refine ⟨⟨.forallX φ, trivial⟩, ?_, ?_⟩
  · intro R _ h x y
    simp only [Formula.Holds, hφ] at h
    obtain ⟨m, -, rfl⟩ := h x
    exact (Nat.cast_commute m y)
  · simp only [Formula.Holds, hφ]
    intro x
    exact ⟨x.val, ZMod.val_lt x, (ZMod.natCast_zmod_val x).symm⟩

theorem pick {α : Type} (l : ℕ) (hl : l.Prime) (S : Finset α) (hS : S.card < l) (U V : α → ℤ) :
    ∃ t : ℤ, ∀ s ∈ S, ((l : ℤ) ^ 2 ∣ U s ∧ (l : ℤ) ∣ V s) ↔ (l : ℤ) ^ 2 ∣ U s + V s * l * t := by
  have hl' : Prime (l : ℤ) := Nat.prime_iff_prime_int.mp hl
  have hl0 : (l : ℤ) ≠ 0 := by exact_mod_cast hl.ne_zero
  let bad : α → ℕ → Prop := fun s t => ¬ (l : ℤ) ∣ V s ∧ (l : ℤ) ^ 2 ∣ U s + V s * l * t
  classical
  have hcard : ((Finset.range l).filter (fun t => ∃ s ∈ S, bad s t)).card <
      (Finset.range l).card := by
    rw [Finset.card_range]
    refine lt_of_le_of_lt ?_ hS
    have hsub : (Finset.range l).filter (fun t => ∃ s ∈ S, bad s t) ⊆
        S.biUnion (fun s => (Finset.range l).filter (fun t => bad s t)) := by
      intro t ht
      simp only [Finset.mem_filter] at ht
      obtain ⟨htr, s, hs, hb⟩ := ht
      exact Finset.mem_biUnion.2 ⟨s, hs, Finset.mem_filter.2 ⟨htr, hb⟩⟩
    refine (Finset.card_le_card hsub).trans (Finset.card_biUnion_le.trans ?_)
    calc ∑ s ∈ S, ((Finset.range l).filter (fun t => bad s t)).card ≤ ∑ s ∈ S, 1 := by
          apply Finset.sum_le_sum
          intro s _
          apply Finset.card_le_one.2
          intro a ha b hb
          simp only [Finset.mem_filter, Finset.mem_range, bad] at ha hb
          have h1 : (l : ℤ) * l ∣ (l : ℤ) * (V s * ((a : ℤ) - b)) := by
            have e : (l : ℤ) * (V s * ((a : ℤ) - b)) =
                (U s + V s * l * a) - (U s + V s * l * b) := by ring
            rw [e, ← sq]
            exact dvd_sub ha.2.2 hb.2.2
          have h2 := Int.dvd_of_mul_dvd_mul_left hl0 h1
          rcases hl'.dvd_or_dvd h2 with h3 | h3
          · exact absurd h3 ha.2.1
          · have := Int.eq_zero_of_abs_lt_dvd h3 (by
              rw [abs_lt]; constructor <;> omega)
            omega
      _ = S.card := by simp
  obtain ⟨t, ht, htn⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
  refine ⟨t, fun s hs => ?_⟩
  constructor
  · rintro ⟨h1, h2⟩
    refine dvd_add h1 ?_
    obtain ⟨k, hk⟩ := h2
    exact ⟨k * t, by rw [hk]; ring⟩
  · intro h
    by_cases hv : (l : ℤ) ∣ V s
    · refine ⟨?_, hv⟩
      have : (l : ℤ) ^ 2 ∣ V s * l * t := by
        obtain ⟨k, hk⟩ := hv
        exact ⟨k * t, by rw [hk]; ring⟩
      have := dvd_sub h this
      simpa using this
    · exact absurd (Finset.mem_filter.2 ⟨ht, s, hs, hv, h⟩) htn

end MO499500

namespace MO499500

open OMA.S_mo_499500 Polynomial

theorem iota_match (l : ℕ) (x : ZMod (l ^ 2)) (p : Polynomial ℤ) :
    p.eval₂ (Int.castRingHom (ZMod (l ^ 2))) x = 0 ↔
      p.eval₂ (Int.castRingHom (E l)) (iota l x) = 0 := by
  rw [← (show (iota l).comp (Int.castRingHom _) = Int.castRingHom (E l) from
    RingHom.ext_int _ _), ← Polynomial.hom_eval₂]
  constructor
  · intro h; rw [h, map_zero]
  · intro h; exact congrArg E.a h

theorem matchE (l : ℕ) [hl : Fact l.Prime] (S : Finset (Polynomial ℤ)) (hS : S.card < l)
    (y : E l) : ∃ b : ZMod (l ^ 2), ∀ p ∈ S,
      (p.eval₂ (Int.castRingHom (ZMod (l ^ 2))) b = 0 ↔
        p.eval₂ (Int.castRingHom (E l)) y = 0) := by
  set n : ℤ := (y.a.cast : ℤ) with hn
  set j : E l := ⟨0, y.x, y.y, y.z⟩ with hj
  have hy : y = (n : E l) + j := by
    rw [intCast_E]
    exact E.ext' (by simp [j, n, ZMod.intCast_zmod_cast]) (by simp [j]) (by simp [j]) (by simp [j])
  have hjj : j * j = 0 := E.ext' (by simp [j]) (by simp [j]) (by simp [j]) (by simp [j]; ring)
  have hcomp : ∀ p : Polynomial ℤ, p.eval₂ (Int.castRingHom (E l)) y = 0 ↔
      ((p.eval n : ℤ) : ZMod (l ^ 2)) = 0 ∧ ((p.derivative.eval n : ℤ) : ZMod l) * y.x = 0 ∧
        ((p.derivative.eval n : ℤ) : ZMod l) * y.y = 0 ∧
        ((p.derivative.eval n : ℤ) : ZMod l) * y.z = 0 := by
    intro p
    conv_lhs => rw [hy, taylor p n j hjj, intCast_E, intCast_E]
    simp only [mul_eq_zero]
    constructor
    · intro h
      have h1 := congrArg E.a h
      have h2 := congrArg E.x h
      have h3 := congrArg E.y h
      have h4 := congrArg E.z h
      simp [j, cst] at h1 h2 h3 h4
      exact ⟨h1, h2, h3, h4⟩
    · rintro ⟨h1, h2, h3, h4⟩
      exact E.ext' (by simp [j, h1]) (by simpa [j, cst] using h2) (by simpa [j, cst] using h3)
        (by simpa [j, cst] using h4)
  by_cases hj0 : y.x = 0 ∧ y.y = 0 ∧ y.z = 0
  · refine ⟨(n : ZMod (l ^ 2)), fun p _ => ?_⟩
    rw [hcomp p, hj0.1, hj0.2.1, hj0.2.2]
    have := taylor p n (0 : ZMod (l ^ 2)) (by simp)
    simp only [add_zero, mul_zero] at this
    rw [this]
    simp
  · obtain ⟨t, ht⟩ := pick l hl.out S hS (fun p => p.eval n) (fun p => p.derivative.eval n)
    have hjj' : ((l * t : ℤ) : ZMod (l ^ 2)) * ((l * t : ℤ) : ZMod (l ^ 2)) = 0 := by
      rw [← Int.cast_mul, ZMod.intCast_zmod_eq_zero_iff_dvd]
      exact ⟨t * t, by push_cast; ring⟩
    refine ⟨(n : ZMod (l ^ 2)) + ((l * t : ℤ) : ZMod (l ^ 2)), fun p hp => ?_⟩
    rw [taylor p n _ hjj', hcomp p]
    have hv : (((p.derivative.eval n : ℤ) : ZMod l) * y.x = 0 ∧
        ((p.derivative.eval n : ℤ) : ZMod l) * y.y = 0 ∧
        ((p.derivative.eval n : ℤ) : ZMod l) * y.z = 0) ↔
        ((p.derivative.eval n : ℤ) : ZMod l) = 0 := by
      constructor
      · rintro ⟨h2, h3, h4⟩
        by_contra hne
        apply hj0
        exact ⟨(mul_eq_zero.1 h2).resolve_left hne, (mul_eq_zero.1 h3).resolve_left hne,
          (mul_eq_zero.1 h4).resolve_left hne⟩
      · intro h; simp [h]
    rw [hv, ← Int.cast_mul, ← Int.cast_add, ZMod.intCast_zmod_eq_zero_iff_dvd,
      ZMod.intCast_zmod_eq_zero_iff_dvd, ZMod.intCast_zmod_eq_zero_iff_dvd]
    have := ht p hp
    push_cast
    rw [this]
    constructor <;> intro h <;> convert h using 1 <;> ring

end MO499500

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_499500.main) := by
  rintro ⟨p, hp, hmax⟩
  classical
  obtain ⟨l, hl1, hl2⟩ := Nat.exists_infinite_primes ((MO499500.polys p.val).toFinset.card + 3)
  have := Fact.mk hl2
  have : NeZero l := ⟨hl2.ne_zero⟩
  obtain ⟨q, hq1, hq2⟩ := MO499500.exists_q l
  have h1 := hmax q hq1 (ZMod (l ^ 2)) hq2
  have h2 : p.val.Holds (0 : MO499500.E l) := by
    refine (MO499500.transfer ((MO499500.polys p.val).toFinset : Set (Polynomial ℤ)) (fun x => ⟨MO499500.iota l x,
      fun p _ => MO499500.iota_match l x p⟩) (fun y => MO499500.matchE l _ (by omega) y) p.val
      (fun r hr => by simpa using hr) 0 0 ?_).1 h1
    intro r _
    have := MO499500.iota_match l 0 r
    rwa [map_zero] at this
  exact MO499500.noncomm (by omega) (hp (MO499500.E l) h2 _ _)
