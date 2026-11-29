import OMAReductions.R_OeisA189409_conjecture_2_R1
import Mathlib.NumberTheory.LucasPrimality

/-! A Lucas certificate for the primorial-square term at index 248. -/

namespace OMA.A189409Certificate

-- Trial division through the square root gives an executable primality test.
def isPrime (n : ℕ) : Bool :=
  decide (2 ≤ n) && (List.range (n.sqrt + 1)).all (fun d => decide (2 ≤ d → ¬ d ∣ n))

theorem isPrime_iff (n : ℕ) : isPrime n = true ↔ n.Prime := by
  simp only [isPrime, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.mem_range, Nat.lt_succ_iff, Nat.prime_def_le_sqrt]
  exact and_congr_right fun _ => forall_congr' fun _ =>
    ⟨fun h h₂ hs => h hs h₂, fun h hs h₂ => h h₂ hs⟩

-- Count and multiply primes strictly below the bound in a single pass.
def scan : ℕ → ℕ × ℕ
  | 0 => (0, 1)
  | n + 1 =>
    let a := scan n
    if isPrime n then (a.1 + 1, a.2 * n) else a

theorem identify (n : ℕ) :
    scan n = (Nat.count Nat.Prime n, Nat.kthPrimorial (Nat.count Nat.Prime n)) := by
  induction n with
  | zero => simp [scan]
  | succ n ih =>
    rw [scan, ih, Nat.count_succ]
    by_cases hp : n.Prime
    · simp only [isPrime_iff, hp, if_true, Nat.kthPrimorial_succ, Nat.nth_count hp]
    · simp [isPrime_iff, hp]

-- Binary exponentiation with a specified number of bits.
def residue (m b : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1
  | k + 1, e =>
    let s := (residue m b k (e / 2)) ^ 2 % m
    if e % 2 = 0 then s else (s * b) % m

theorem residue_spec (m b k e : ℕ) (h : e < 2 ^ k) :
    (residue m b k e : ZMod m) = (b : ZMod m) ^ e := by
  induction k generalizing e with
  | zero =>
    have : e = 0 := by simpa using h
    simp [this, residue]
  | succ k ih =>
    have hk : e / 2 < 2 ^ k := by
      rw [Nat.div_lt_iff_lt_mul (by decide : 0 < 2), ← pow_succ]
      exact h
    simp only [residue]
    split_ifs with he
    · rw [ZMod.natCast_mod, Nat.cast_pow, ih _ hk, ← pow_mul]
      congr 1
      omega
    · rw [ZMod.natCast_mod, Nat.cast_mul, ZMod.natCast_mod, Nat.cast_pow, ih _ hk,
        ← pow_mul, ← pow_succ]
      congr 1
      omega

inductive Factors where
  | leaf (p : ℕ)
  | fork (l r : Factors)

def Factors.product : Factors → ℕ
  | .leaf p => p
  | .fork l r => l.product * r.product

def power (m b e : ℕ) := residue m b (e.log2 + 1) e

theorem power_spec (m b e : ℕ) : (power m b e : ZMod m) = (b : ZMod m) ^ e :=
  residue_spec _ _ _ _ Nat.lt_log2_self

-- At each fork, raise the residue to the product in the opposite branch.
-- At a leaf, the accumulated exponent omits exactly that leaf factor.
def Factors.check (m b : ℕ) : Factors → Bool
  | .leaf p => isPrime p && decide (b % m ≠ 1 % m)
  | .fork l r => l.check m (power m b r.product) && r.check m (power m b l.product)

theorem Factors.sound (t : Factors) (m b q : ℕ) (hq : q.Prime) (hd : q ∣ t.product)
    (hc : t.check m b = true) : (b : ZMod m) ^ (t.product / q) ≠ 1 := by
  induction t generalizing b with
  | leaf p =>
    simp only [Factors.check, Bool.and_eq_true, decide_eq_true_eq, isPrime_iff] at hc
    have he := (Nat.prime_dvd_prime_iff_eq hq hc.1).mp hd
    subst q
    rw [Factors.product, Nat.div_self hc.1.pos, pow_one]
    intro h
    apply hc.2
    apply (ZMod.natCast_eq_natCast_iff ..).mp
    simpa using h
  | fork l r il ir =>
    simp only [Factors.check, Bool.and_eq_true] at hc
    change q ∣ l.product * r.product at hd
    change (b : ZMod m) ^ ((l.product * r.product) / q) ≠ 1
    rcases hq.dvd_mul.mp hd with hl | hr
    · have h := il _ hl hc.1
      rw [mul_comm l.product, Nat.mul_div_assoc _ hl, pow_mul, ← power_spec]
      exact h
    · have h := ir _ hr hc.2
      rwa [power_spec, ← pow_mul, ← Nat.mul_div_assoc _ hr] at h

theorem prime_of_checks (t : Factors) (m b r : ℕ) (hm : m - 1 = t.product * t.product)
    (hr : power m b t.product = r) (hall : power m r t.product = 1)
    (hc : t.check m r = true) : m.Prime := by
  have hb : (b : ZMod m) ^ t.product = (r : ZMod m) := by
    rw [← hr, power_spec]
  apply lucas_primality m (b : ZMod m)
  · rw [hm, pow_mul, hb, ← power_spec, hall, Nat.cast_one]
  · intro q hq hd
    rw [hm] at hd ⊢
    have hqp : q ∣ t.product := (hq.dvd_mul.mp hd).elim id id
    rw [Nat.mul_div_assoc _ hqp, pow_mul, hb]
    exact t.sound m r q hq hqp hc

-- Eight rounds of pairing suffice for the 248 leaves. The product is
-- independently checked against the primorial in primorial_value.
def pairFactors : List Factors → List Factors
  | l :: r :: ts => .fork l r :: pairFactors ts
  | ts => ts

def factors : Factors :=
  let leaves := ((List.range 1572).filter isPrime).map Factors.leaf
  ((pairFactors^[8]) leaves).headD (.leaf 1)

def primorial := factors.product

def modulus := primorial ^ 2 + 1

def rootResidue := power modulus 14 primorial

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem primorial_value : Nat.kthPrimorial 248 = primorial := by
  have h : scan 1572 = (248, primorial) := by decide +kernel
  rw [identify] at h
  rw [← (Prod.mk.inj h).1]
  exact (Prod.mk.inj h).2

set_option maxRecDepth 30000 in
set_option maxHeartbeats 8000000 in
theorem full_value : power modulus rootResidue primorial = 1 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 8000000 in
theorem check_factors : factors.check modulus rootResidue = true := by decide +kernel

theorem prime_modulus : modulus.Prime :=
  prime_of_checks factors modulus 14 rootResidue
    (by simp [modulus, primorial, pow_two]) rfl full_value check_factors

end OMA.A189409Certificate

theorem OMA.solution : OMA.R_OeisA189409_conjecture_2_R1.H1 := by
  intro M hM
  refine ⟨248, by omega, le_rfl, ?_⟩
  rw [OeisA189409.a, OMA.A189409Certificate.primorial_value]
  exact OMA.A189409Certificate.prime_modulus
