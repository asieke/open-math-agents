import OMAStatements.S_oeis_a063108

namespace SyncCross

open OMA.S_oeis_a063108

def R : ℕ → ℕ
  | 0 => 0
  | n+1 => 10 * R n + 1

lemma R_succ (k : ℕ) : R (k+1) = 10^k + R k := by
  induction k with
  | zero => decide
  | succ k ih =>
    calc R (k+2) = 10 * R (k+1) + 1 := rfl
         _ = 10^(k+1) + R (k+1) := by
           nth_rw 1 [ih]
           rw [pow_succ, R]
           ring

lemma R_lt (k : ℕ) : R k < 10^k := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [R, pow_succ]
    omega

lemma le_R (k : ℕ) : k ≤ R k := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [R]
    omega

lemma prod_digit {x d : ℕ} (hd : d < 10) :
    prodNonzeroDigits (10*x+d) = prodNonzeroDigits x * max 1 d := by
  by_cases hz : d = 0 ∧ x = 0
  · rcases hz with ⟨rfl,rfl⟩
    decide
  · have hn : d ≠ 0 ∨ x ≠ 0 := by omega
    unfold prodNonzeroDigits
    rw [Nat.add_comm, Nat.digits_add 10 (by decide) d x hd hn]
    by_cases h : d = 0
    · simp [h]
    · simp [h, max_eq_right (by omega : 1 ≤ d), Nat.mul_comm]

lemma prod_zero : prodNonzeroDigits 0 = 1 := by decide
lemma prod_one : prodNonzeroDigits 1 = 1 := by decide

lemma prod_join {k u : ℕ} (q : ℕ) (hu : u < 10^k) :
    prodNonzeroDigits (q*10^k+u) = prodNonzeroDigits q * prodNonzeroDigits u := by
  induction k generalizing u with
  | zero =>
    have : u = 0 := by simpa using hu
    simp [this, prod_zero]
  | succ k ih =>
    have h : u / 10 < 10^k := by
      rw [Nat.div_lt_iff_lt_mul (by decide)]
      simpa only [pow_succ] using hu
    have hz : u % 10 < 10 := Nat.mod_lt _ (by decide)
    have hu' : 10*(u / 10)+u%10 = u := by omega
    have hbig : q*10^(k+1)+u = 10*(q*10^k + u/10)+u%10 := by
      rw [pow_succ]
      nlinarith only [hu']
    rw [hbig, prod_digit hz, ih h, mul_assoc, ← prod_digit hz, hu']

lemma prod_bound {k u : ℕ} (hu : u < 10^k) : prodNonzeroDigits u ≤ 9^k := by
  induction k generalizing u with
  | zero =>
    have : u = 0 := by simpa using hu
    simp [this, prod_zero]
  | succ k ih =>
    have h : u / 10 < 10^k := by
      rw [Nat.div_lt_iff_lt_mul (by decide)]
      simpa only [pow_succ] using hu
    have hz := Nat.mod_lt u (by decide : 0 < 10)
    have hu' : 10*(u / 10)+u%10 = u := by omega
    calc prodNonzeroDigits u = prodNonzeroDigits (u/10) * max 1 (u%10) := by
           conv_lhs => rw [← hu']
           exact prod_digit hz
         _ ≤ 9^k * 9 := Nat.mul_le_mul (ih h) (by omega)
         _ = 9^(k+1) := (pow_succ _ _).symm

lemma prod_pos (x : ℕ) : 0 < prodNonzeroDigits x := by
  unfold prodNonzeroDigits
  apply List.prod_pos
  intro a ha
  have := (List.mem_filter.mp ha).2
  simp_all only [decide_eq_true_eq, ne_eq]
  omega

lemma cutoff {t : ℕ} (ht : 21 ≤ t) : 9^t ≤ R t := by
  induction t, ht using Nat.le_induction with
  | base => decide +kernel
  | succ n hn ih =>
    rw [pow_succ, R]
    omega

lemma crossing_suffix {m x : ℕ} (hx : x < R m) (hc : R m ≤ step x) :
    ∃ t u, t ≤ 20 ∧ u < 10^t ∧ R (t+1) ≤ step u ∧
      step x = R m + (step u - R (t+1)) := by
  induction m generalizing x with
  | zero => simp [R] at hx
  | succ m ih =>
    by_cases ht : x < 10^m
    · refine ⟨m, x, ?_, ht, hc, by omega⟩
      by_contra! hn
      have h₁ := cutoff hn
      have h₂ := prod_bound ht
      rw [R_succ, step] at hc
      omega
    · let u := x - 10^m
      have hx' : x = 10^m + u := by dsimp [u]; omega
      have hur : u < R m := by rw [R_succ, hx'] at hx; omega
      have hu : u < 10^m := hur.trans (R_lt m)
      have hp := prod_join 1 hu
      rw [one_mul, prod_one, one_mul, ← hx'] at hp
      have hstep : step x = 10^m + step u := by
        unfold step
        omega
      have hc' : R m ≤ step u := by rw [R_succ, hstep] at hc; omega
      obtain ⟨t, v, h₁, h₂, h₃, h₄⟩ := ih hur hc'
      exact ⟨t, v, h₁, h₂, h₃, by rw [hstep, h₄, R_succ m, Nat.add_assoc]⟩

lemma iter_ge (i s : ℕ) : i + s ≤ step^[i] s := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [Function.iterate_succ_apply']
    change i+1+s ≤ step^[i] s + prodNonzeroDigits (step^[i] s)
    have := prod_pos (step^[i] s)
    omega

lemma first_cross {s m : ℕ} (hs : s < R m) :
    ∃ i t u, t ≤ 20 ∧ u < 10^t ∧ R (t+1) ≤ step u ∧
      step^[i] s = R m + (step u - R (t+1)) := by
  have h : ∃ i : ℕ, R m ≤ step^[i] s := ⟨R m, by have := iter_ge (R m) s; omega⟩
  have h₁ := Nat.find_spec h
  cases he : Nat.find h with
  | zero => rw [he] at h₁; simp at h₁; omega
  | succ i =>
    have h₂ := Nat.find_min h (m := i) (by omega)
    rw [he, Function.iterate_succ_apply'] at h₁
    obtain ⟨t,u,hsuf⟩ := crossing_suffix (Nat.lt_of_not_ge h₂) h₁
    exact ⟨i+1,t,u,by simpa only [Function.iterate_succ_apply'] using hsuf⟩

lemma R_join (j k : ℕ) : R (j+k) = R j * 10^k + R k := by
  induction k with
  | zero => simp [R]
  | succ k ih =>
    change 10 * R (j + k) + 1 = R j * 10^(k+1) + (10 * R k + 1)
    rw [ih, pow_succ]
    ring

lemma R_prod (j : ℕ) : prodNonzeroDigits (R j) = 1 := by
  induction j with
  | zero => exact prod_zero
  | succ j ih =>
    rw [R, prod_digit (by decide), ih]
    decide

lemma lift_step {j k v : ℕ} (hv : R k + v < 10^k) :
    step (R (j+k)+v) = R j * 10^k + step (R k+v) := by
  rw [R_join, Nat.add_assoc]
  unfold step
  rw [prod_join _ hv, R_prod, one_mul, Nat.add_assoc]

lemma lift_iter {j k x i : ℕ} (hb : step^[i] x < 10^k) :
    step^[i] (R j * 10^k + x) = R j * 10^k + step^[i] x := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [Function.iterate_succ_apply'] at hb ⊢
    have hx : step^[i] x ≤ step (step^[i] x) := Nat.le_add_right _ _
    rw [ih (hx.trans_lt hb), step, prod_join _ (hx.trans_lt hb), R_prod, one_mul,
        Function.iterate_succ_apply']
    change _ = _ + (step^[i] x + prodNonzeroDigits (step^[i] x))
    omega

lemma solution_of_finite {e : ℕ} (he : R 19 + e < 10^19)
    (cert : ∀ t u, t ≤ 20 → u < 10^t → R (t+1) ≤ step u →
       ∃ i, step^[i] (R 19 + (step u - R (t+1))) = R 19 + e) :
    type_of% @OMA.S_oeis_a063108.main := by
  intro s _
  let j := s+1
  have go (x : ℕ) (hx : x < R (j+19)) :
      ∃ z, step^[z] x = R (j+19) + e := by
    obtain ⟨i, t, u, ht, hu, hc, hi⟩ := first_cross hx
    obtain ⟨ii, heq⟩ := cert t u ht hu hc
    use ii+i
    rw [Function.iterate_add_apply, hi, R_join, Nat.add_assoc, lift_iter,
        heq, Nat.add_assoc]
    exact heq ▸ he
  have hbound := le_R (j+19)
  obtain ⟨i, hi⟩ := go s (by have hj : j = s+1 := rfl; omega)
  obtain ⟨n, hn⟩ := go 1 (by have hj : j = s+1 := rfl; omega)
  exact ⟨i,n+1,by omega,by simpa only [a,Nat.add_sub_cancel] using hi.trans hn.symm⟩

end SyncCross


namespace SyncEnum

open OMA.S_oeis_a063108 SyncCross

def firstDigit (g A B x p : ℕ) : ℕ :=
  let a := (10*x+1)*A
  if g < a+p*B then 0 else (g-a)/(A+p*B)+1

def entries (g : ℕ) : ℕ → ℕ → ℕ → List ℕ
  | 0, x, p => if g ≤ x+p then [x+p-g] else []
  | k+1, x, p =>
    let lo := firstDigit g (10^k) (9^k) x p
    (List.range (10-lo)).flatMap fun j =>
      let d := lo+j
      entries g k (10*x+d) (p*max 1 d)

lemma firstDigit_le {g A B x p d : ℕ} (hA : 0 < A)
    (hg : g < (10*x+d+1)*A + p*max 1 d*B) : firstDigit g A B x p ≤ d := by
  simp only [firstDigit]
  split
  next => omega
  next hn =>
    have hd : 1≤d := by
      by_contra! h
      have hz : d=0 := by omega
      simp [hz] at hg
      omega
    rw [max_eq_right hd] at hg
    have eqn : (10*x+d+1)*A + p*d*B = (10*x+1)*A + d*(A+p*B) := by ring
    rw [eqn] at hg
    apply Nat.succ_le_of_lt
    apply (Nat.div_lt_iff_lt_mul (by positivity)).2
    omega

lemma entries_mem {g x u t : ℕ} (hu : u < 10^t)
    (hg : g ≤ step (x*10^t+u)) :
    step (x*10^t+u) - g ∈ entries g t x (prodNonzeroDigits x) := by
  induction t generalizing x u with
  | zero =>
    have uz : u = 0 := by simpa using hu
    subst u
    simpa [entries, step] using hg
  | succ t ih =>
    let A := 10^t
    let d := u / A
    let v := u % A
    have hpos : 0 < A := by dsimp [A]; positivity
    have hd : d < 10 := (Nat.div_lt_iff_lt_mul hpos).mpr (by simpa [A,pow_succ, Nat.mul_comm] using hu)
    have hv : v < 10^t := Nat.mod_lt _ hpos
    have hs : x*10^(t+1)+u = (10*x+d)*10^t+v := by
      have h := Nat.div_add_mod' u (10^t)
      dsimp [d,v,A]
      rw [pow_succ, Nat.add_mul]
      nlinarith only [h]
    let p := prodNonzeroDigits x
    let lo := firstDigit g A (9^t) x p
    have hlo : lo ≤ d := by
      apply firstDigit_le hpos
      have hh := SyncCross.prod_join (10*x+d) hv
      have h₁ := SyncCross.prod_bound hv
      have h₂ := Nat.mul_le_mul_left (p*max 1 d) h₁
      rw [hs,step,hh,prod_digit hd] at hg
      change g ≤ (10*x+d)*A+v + p*max 1 d*prodNonzeroDigits v at hg
      change g < (10*x+d+1)*A + p*max 1 d*9^t
      rw [Nat.add_mul,one_mul]
      omega
    apply List.mem_flatMap.mpr
    refine ⟨d-lo,List.mem_range.mpr (by change d-lo < 10-lo; omega),?_⟩
    change _ ∈ entries g t (10*x+(lo+(d-lo))) (p*max 1 (lo+(d-lo)))
    rw [show lo+(d-lo)=d by omega, hs]
    change _ ∈ entries g t (10*x+d) (prodNonzeroDigits x * max 1 d)
    rw [← SyncCross.prod_digit hd]
    exact ih hv (hs ▸ hg)

end SyncEnum

namespace SyncLane

def pack (w : ℕ) : ℕ → (ℕ → ℕ) → ℕ
  | 0, _ => 0
  | n+1, f => f 0 + 2^w * pack w n (fun i => f (i+1))

def cell (w i x : ℕ) : ℕ := x / 2^(w*i) % 2^w

lemma pack_add (w n : ℕ) (f g : ℕ → ℕ) :
    pack w n f + pack w n g = pack w n (fun i => f i + g i) := by
  induction n generalizing f g with
  | zero => simp [pack]
  | succ n ih => simp only [pack]; rw [← ih]; ring

lemma pack_mul (w n k : ℕ) (f : ℕ → ℕ) :
    pack w n f * k = pack w n (fun i => f i * k) := by
  induction n generalizing f with
  | zero => simp [pack]
  | succ n ih => simp only [pack]; rw [← ih]; ring

lemma pack_congr {w n : ℕ} {f g : ℕ → ℕ} (h : ∀ i < n, f i = g i) :
    pack w n f = pack w n g := by
  induction n generalizing f g with
  | zero => rfl
  | succ n ih =>
    simp only [pack, h 0 (Nat.zero_lt_succ _)]
    rw [ih (f := fun i => f (i+1)) (g := fun i => g (i+1)) (fun i hi => h _ (by omega))]

lemma pack_sub {w n : ℕ} {f g : ℕ → ℕ} (le : ∀ i < n, g i ≤ f i) :
    pack w n f - pack w n g = pack w n (fun i => f i - g i) := by
  have e : pack w n (fun i => f i-g i) + pack w n g = pack w n f := by
    rw [pack_add]
    exact pack_congr (fun i hi => Nat.sub_add_cancel (le i hi))
  omega

lemma cell_succ (w i x : ℕ) : cell w (i+1) x = cell w i (x / 2^w) := by
  simp only [cell, Nat.mul_succ, pow_add, Nat.div_div_eq_div_mul, Nat.mul_comm]

lemma cell_zero (w x : ℕ) : cell w 0 x = x % 2^w := by simp [cell]

lemma cell_pack {w n : ℕ} {f : ℕ → ℕ} (hf : ∀i < n, f i < 2^w) (i : ℕ) :
    cell w i (pack w n f) = if i < n then f i else 0 := by
  induction n generalizing i f with
  | zero => simp [cell, pack]
  | succ n ih =>
    cases i with
    | zero =>
      rw [cell_zero, pack, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (hf _ (by omega))]
      simp
    | succ i =>
      rw [cell_succ, pack, Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt (hf _ (by omega))]
      simpa using ih (f := fun i => f (i+1)) (fun j hj => hf _ (by omega)) i

lemma bit_cell {w i t x : ℕ} (ht : t < w) :
    (cell w i x).testBit t = x.testBit (w*i+t) := by
  simp [cell, Nat.testBit_div_two_pow, ht, Nat.add_comm]

lemma eq_of_cell {w x y : ℕ} (hw : 0 < w) (h : ∀ i, cell w i x = cell w i y) : x = y := by
  apply Nat.eq_of_testBit_eq
  intro j
  have t := Nat.mod_lt j hw
  have s := congrArg (fun a : ℕ => a.testBit (j%w)) (h (j/w))
  simpa only [bit_cell t, Nat.div_add_mod] using s

lemma cell_and (w i a b : ℕ) :
    cell w i (a &&& b) = cell w i a &&& cell w i b := by
  simp [cell, Nat.and_div_two_pow, Nat.and_mod_two_pow]

lemma pack_and {w n : ℕ} (hw : 0 < w) {f g : ℕ → ℕ}
    (hf : ∀i < n, f i < 2^w) (hg : ∀i < n, g i < 2^w) :
    pack w n f &&& pack w n g = pack w n (fun i => f i &&& g i) := by
  apply eq_of_cell hw
  intro i
  have hfg : ∀ i < n, f i &&& g i < 2 ^ w := fun i hi => lt_of_le_of_lt Nat.and_le_left (hf i hi)
  rw [cell_and, cell_pack hf, cell_pack hg, cell_pack hfg]
  split <;> simp

lemma pack_xor {w n : ℕ} (hw : 0 < w) {f g : ℕ → ℕ}
    (hf : ∀i < n, f i < 2^w) (hg : ∀i < n, g i < 2^w) :
    pack w n f ^^^ pack w n g = pack w n (fun i => f i ^^^ g i) := by
  apply eq_of_cell hw
  intro i
  have hfg : ∀ i < n, f i ^^^ g i < 2 ^ w := fun i hi => Nat.xor_lt_two_pow (hf i hi) (hg i hi)
  have hx : cell w i (pack w n f ^^^ pack w n g) =
      cell w i (pack w n f) ^^^ cell w i (pack w n g) := by
    simp [cell, Nat.xor_div_two_pow, Nat.xor_mod_two_pow]
  rw [hx, cell_pack hf, cell_pack hg, cell_pack hfg]
  split <;> simp

lemma pack_shift_mask {w n s : ℕ} (hw : 0 < w) (hs : s ≤ w) {f g : ℕ → ℕ}
    (hf : ∀i < n, f i < 2^w) (hg : ∀i < n, g i < 2^(w-s)) :
    (pack w n f >>> s) &&& pack w n g = pack w n (fun i => (f i >>> s) &&& g i) := by
  apply eq_of_cell hw
  intro i
  have hm : ∀i < n, g i < 2^w := fun i hi => (hg i hi).trans_le (Nat.pow_le_pow_right (by decide) (by omega))
  have hout : ∀i < n, (f i >>> s) &&& g i < 2^w := fun i hi => lt_of_le_of_lt Nat.and_le_right (hm i hi)
  rw [cell_and, cell_pack hm, cell_pack hout]
  split
  next hi =>
    apply Nat.eq_of_testBit_eq
    intro j
    simp only [Nat.testBit_and, Nat.testBit_shiftRight]
    by_cases h : j < w-s
    · have h1 : j<w := by omega
      have h2 : s+j<w := by omega
      rw [bit_cell h1, Nat.testBit_shiftRight]
      rw [show s+(w*i+j)=w*i+(s+j) by omega, ←bit_cell (x:=pack w n f) h2,
        cell_pack hf, if_pos hi]
    · have v : (g i).testBit j = false := by
        apply Nat.testBit_lt_two_pow
        exact (hg i hi).trans_le (Nat.pow_le_pow_right (by decide) (by omega))
      simp [v]
  next hi => simp

end SyncLane


namespace SyncSimd
open SyncLane OMA.S_oeis_a063108

def unitMask (lanes : ℕ) : ℕ := (2^(128*lanes)-1)/340282366920938463463374607431768211455

lemma unitMask_eq (n : ℕ) : unitMask n = pack 128 n (fun _ => 1) := by
  have h : pack 128 n (fun _ => 1) * 340282366920938463463374607431768211455 + 1 = 2^(128*n) := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [show 128*(n+1)=128*n+128 by omega, pow_add, ← ih, pack]
      norm_num
      ring
  unfold unitMask
  rw [← h, Nat.add_sub_cancel, Nat.mul_div_cancel _ (by decide)]

def cMask (m v k : ℕ) : ℕ := (((v >>> k) &&& m) * 18446744073709551615)
def mulSmall (m v p : ℕ) : ℕ :=
   (p &&& cMask m v 0) + ((p &&& cMask m v 1) <<< 1) +
   ((p &&& cMask m v 2) <<< 2) + ((p &&& cMask m v 3) <<< 3)
def simDigits (m wide : ℕ) : ℕ → ℕ → ℕ → ℕ
 | 0, _, p => p
 | k+1, x, p =>
   let q := ((x*14757395258967641293) >>> 67) &&& wide
   let d := x - 10*q
   let v := d + (m - (((d + 15*m) >>> 4) &&& m))
   simDigits m wide k q (mulSmall m v p)

def digitVal (v k x : ℕ) : ℕ := if (v >>> k) % 2 = 1 then x else 0

lemma cmask_eq {n k : ℕ} {f : ℕ → ℕ} (h : ∀ i < n, f i < 16) (hk : k < 4) :
    cMask (unitMask n) (pack 128 n f) k =
    pack 128 n (fun i => ((f i >>> k) % 2) * 18446744073709551615) := by
  rw [cMask, unitMask_eq, pack_shift_mask (by decide) (by omega), pack_mul]
  · simp only [Nat.and_one_is_mod]
  · intro i hi
    exact (h i hi).trans_le (by decide)
  · intro i hi
    have : 1 ≤ 128-k := by omega
    exact lt_of_lt_of_le (by decide : 1 < 2^1) (Nat.pow_le_pow_right (by decide) this)

lemma sel_eq {n k : ℕ} {f p : ℕ → ℕ} (hf : ∀ i < n, f i < 16)
    (hp : ∀ i < n, p i < 2^64) (hk : k < 4) :
    pack 128 n p &&& cMask (unitMask n) (pack 128 n f) k =
    pack 128 n (fun i => digitVal (f i) k (p i)) := by
  rw [cmask_eq hf hk, pack_and (by decide)]
  · apply pack_congr
    intro i hi
    have hb := Nat.mod_lt (f i >>> k) (by decide : 0 < 2)
    unfold digitVal
    split
    next h =>
      rw [h, one_mul, show 18446744073709551615 = 2^64-1 by decide,
        Nat.and_two_pow_sub_one_of_lt_two_pow (hp i hi)]
    next h =>
      have hz : (f i >>> k)%2=0 := by omega
      simp [hz]
  · exact fun i hi => (hp i hi).trans_le (by decide)
  · intro i hi
    have := Nat.mod_lt (f i >>> k) (by decide : 0 < 2)
    omega

lemma mulSmall_eq {n : ℕ} {f p : ℕ → ℕ} (hf : ∀ i < n, f i < 10)
    (hp : ∀ i < n, p i < 2^64) :
    mulSmall (unitMask n) (pack 128 n f) (pack 128 n p) =
    pack 128 n (fun i => p i * f i) := by
  have hf' (i) (hi : i<n) : f i<16 := (hf i hi).trans (by decide)
  simp only [mulSmall, sel_eq hf' hp (by decide : 0 < 4), sel_eq hf' hp (by decide : 1 < 4),
    sel_eq hf' hp (by decide : 2 < 4), sel_eq hf' hp (by decide : 3 < 4),
    Nat.shiftLeft_eq, pack_mul, pack_add]
  apply pack_congr
  intro i hi
  generalize hv : f i = d
  have hd : d < 10 := hv ▸ hf i hi
  interval_cases d <;> norm_num [digitVal, Nat.shiftRight_eq_div_pow] <;> omega

lemma recip_eq {x : ℕ} (h : x < 2^62) :
    ((x*14757395258967641293) >>> 67) = x/10 := by
  rw [Nat.shiftRight_eq_div_pow]
  have hm := Nat.mod_lt x (by decide : 0 < 10)
  have he := Nat.div_add_mod x 10
  omega

lemma quo_eq {n : ℕ} {f : ℕ → ℕ} (h : ∀ i < n, f i < 2^62) :
    ((pack 128 n f * 14757395258967641293) >>> 67) &&&
      (unitMask n * 2305843009213693951) = pack 128 n (fun i => f i/10) := by
  rw [unitMask_eq, pack_mul, pack_mul, pack_shift_mask (by decide) (by decide)]
  · apply pack_congr
    intro i hi
    rw [recip_eq (h i hi), one_mul, show 2305843009213693951=2^61-1 by decide,
      Nat.and_two_pow_sub_one_of_lt_two_pow]
    have := h i hi
    omega
  · intro i hi
    have := h i hi
    omega
  · intro i hi; decide

lemma small_eq {n : ℕ} {d : ℕ → ℕ} (hd : ∀ i < n, d i < 10) :
    pack 128 n d + (unitMask n - (((pack 128 n d + 15*unitMask n) >>> 4) &&& unitMask n)) =
    pack 128 n (fun i => max 1 (d i)) := by
  rw [unitMask_eq, Nat.mul_comm 15, pack_mul, pack_add, pack_shift_mask (by decide) (by decide), pack_sub, pack_add]
  · apply pack_congr
    intro i hi
    generalize he : d i = v
    have hv : v<10 := he ▸ hd i hi
    interval_cases v <;> decide
  · intro i hi
    exact Nat.and_le_right
  · intro i hi
    have := hd i hi
    omega
  · intro i hi; decide

def raw : ℕ → ℕ → ℕ
  | 0, _ => 1
  | k+1, x => max 1 (x%10) * raw k (x/10)

lemma simDigits_eq {n k : ℕ} {f p : ℕ → ℕ} (hf : ∀ i < n, f i < 2^62)
    (hp : ∀ i < n, p i * 9^k < 2^64) :
    simDigits (unitMask n) (unitMask n * 2305843009213693951) k
      (pack 128 n f) (pack 128 n p) =
      pack 128 n (fun i => p i * raw k (f i)) := by
  induction k generalizing f p with
  | zero => simp [simDigits, raw]
  | succ k ih =>
    have hP (i) (hi : i<n) : p i < 2^64 := (Nat.le_mul_of_pos_right _ (by positivity)).trans_lt (hp i hi)
    have hd (i) (_ : i<n) : f i % 10 < 10 := Nat.mod_lt _ (by decide)
    have hV (i) (hi : i<n) : max 1 (f i%10)<10 := max_lt (by decide) (hd i hi)
    have qs (i) (_ : i<n) : (f i / 10)*10 ≤ f i := Nat.div_mul_le_self _ _
    have qs' : (fun i => f i - f i/10*10) = (fun i => f i%10) := by
      funext i; exact (Nat.mod_eq_sub_div_mul).symm
    rw [simDigits, quo_eq hf, Nat.mul_comm 10, pack_mul, pack_sub qs, qs', small_eq hd, mulSmall_eq hV hP, ih]
    · apply pack_congr
      intro i hi
      simp [raw, Nat.mul_assoc]
    · exact fun i hi => (Nat.div_le_self ..).trans_lt (hf i hi)
    · intro i hi
      have h := hp i hi
      rw [pow_succ] at h
      have hv := Nat.mul_le_mul_left (p i * 9^k) (show max 1 (f i%10) ≤ 9 by have := hV i hi; omega)
      nlinarith only [h, hv]

lemma raw_eq {n k : ℕ} (h : n < 10^k) : raw k n = prodNonzeroDigits n := by
  induction k generalizing n with
  | zero =>
    have : n=0 := by simpa using h
    subst n; rfl
  | succ k ih =>
    have hq : n/10 < 10^k := (Nat.div_lt_iff_lt_mul (by decide)).mpr (by simpa [pow_succ] using h)
    have hm := Nat.mod_lt n (by decide : 0 < 10)
    have hd := SyncCross.prod_digit (x:=n/10) hm
    rw [Nat.div_add_mod] at hd
    rw [raw, ih hq, hd, Nat.mul_comm]

def gate (g x : ℕ) : ℕ := if x < g then step x else x

lemma gate_bound {g x : ℕ} (hg : g < 2^61) (hx : x < 2^62) : gate g x < 2^62 := by
  unfold gate
  split
  next h =>
    have hb := SyncCross.prod_bound (show x < 10^19 by omega)
    unfold step
    omega
  next _ => exact hx

def delta (m stop x : ℕ) : ℕ :=
  let reached := ((m*9223372036854775808 + x - stop) >>> 63) &&& m
  let mask := (m-reached)*18446744073709551615
  (simDigits m (m*2305843009213693951) 19 x m) &&& mask

def simStep (m stop x : ℕ) : ℕ := x + delta m stop x

lemma maskStop {n : ℕ} {g f : ℕ → ℕ} (hf : ∀i<n, f i<2^62) (hg : ∀i<n, g i<2^61) :
    (unitMask n - (((unitMask n * 9223372036854775808 + pack 128 n f - pack 128 n g) >>> 63) &&& unitMask n)) *
      18446744073709551615 =
    pack 128 n (fun i => if f i < g i then 18446744073709551615 else 0) := by
  rw [unitMask_eq, pack_mul, pack_add, pack_sub, pack_shift_mask (by decide) (by decide), pack_sub, pack_mul]
  · apply pack_congr
    intro i hi
    have hx := hf i hi
    have hs := hg i hi
    rw [Nat.and_one_is_mod, Nat.shiftRight_eq_div_pow]
    split <;> omega
  · intro i hi; exact Nat.and_le_right
  · intro i hi; have := hf i hi; omega
  · intro i hi; decide
  · intro i hi; have := hg i hi; omega

lemma simStep_eq {n : ℕ} {g f : ℕ → ℕ} (hf : ∀i<n, f i<2^62) (hg : ∀i<n, g i<2^61) :
    simStep (unitMask n) (pack 128 n g) (pack 128 n f) = pack 128 n (fun i => gate (g i) (f i)) := by
  have hd : simDigits (unitMask n) (unitMask n * 2305843009213693951) 19 (pack 128 n f) (unitMask n) =
    pack 128 n (fun i => prodNonzeroDigits (f i)) := by
    conv_lhs => arg 5; rw [unitMask_eq]
    rw [simDigits_eq hf (fun i hi => by decide)]
    exact pack_congr (fun i hi => by rw [one_mul, raw_eq (show f i<10^19 by have := hf i hi; omega)])
  have hp (i) (hi : i<n) : prodNonzeroDigits (f i) < 2^64 :=
    (SyncCross.prod_bound (show f i<10^19 by have := hf i hi; omega)).trans_lt (by decide)
  rw [simStep, delta, hd, maskStop hf hg, pack_and (by decide), pack_add]
  · apply pack_congr
    intro i hi
    unfold gate
    split
    next h =>
      simp only [show 18446744073709551615=2^64-1 by decide, Nat.and_two_pow_sub_one_of_lt_two_pow (hp i hi), step]
    next h => simp
  · exact fun i hi => (hp i hi).trans (by decide)
  · intro i hi; split <;> decide

lemma gate_iter_bound {g x : ℕ} (hg : g<2^61) (hx : x<2^62) (t : ℕ) : (gate g)^[t] x<2^62 := by
  induction t with
  | zero => exact hx
  | succ t ih => rw [Function.iterate_succ_apply']; exact gate_bound hg ih

lemma gate_reach (g x t : ℕ) : ∃ i, step^[i] x = (gate g)^[t] x := by
  induction t with
  | zero => exact ⟨0, rfl⟩
  | succ t ih =>
    obtain ⟨i, hi⟩ := ih
    rw [Function.iterate_succ_apply']
    unfold gate
    split
    next _ => exact ⟨i+1, by rw [Function.iterate_succ_apply', hi]; rfl⟩
    next _ => exact ⟨i, hi⟩

lemma cell_lt (w i a : ℕ) : cell w i a < 2^w := Nat.mod_lt _ (by positivity)

lemma repack {n w a : ℕ} (hw : 0<w) (h : a < 2^(w*n)) :
    pack w n (fun i => cell w i a) = a := by
  apply eq_of_cell hw
  intro i
  rw [cell_pack (fun j _ => cell_lt w j a)]
  split
  next _ => rfl
  next hi =>
    have he : w*n ≤ w*i := Nat.mul_le_mul_left _ (by omega)
    have hd : a < 2^(w*i) := h.trans_le (Nat.pow_le_pow_right (by decide) he)
    simp [cell, Nat.div_eq_of_lt hd]

def laneBounds (n k a : ℕ) : Bool :=
  decide (a < 2^(128*n)) && ((a &&& (unitMask n * (2^k-1))) == a)

lemma bounds_of_laneBounds {n k a : ℕ} (w : laneBounds n k a = true) (hk : k≤128) :
    a < 2^(128*n) ∧ ∀ i < n, cell 128 i a < 2^k := by
  simp only [laneBounds, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at w
  refine ⟨w.1, ?_⟩
  intro i hi
  have h := congrArg (cell 128 i) w.2
  have hb (j : ℕ) (_ : j<n) : 1*(2^k-1) < 2^128 := by
    have hz : 0 < 2^k := by positivity
    have hcmp := Nat.pow_le_pow_right (n:=2) (by decide) hk
    omega
  rw [cell_and, unitMask_eq, pack_mul, cell_pack hb, if_pos hi, one_mul, Nat.and_two_pow_sub_one_eq_mod] at h
  rw [← h]
  exact Nat.mod_lt _ (by positivity)

def spin (advance : ℕ → ℕ) : ℕ → ℕ → ℕ
  | 0, x => advance x
  | t+1, x =>
    let y := spin advance t x
    if y = x then x else spin advance t y

lemma spin_eq (advance : ℕ → ℕ) (t x : ℕ) : spin advance t x = advance^[2^t] x := by
  induction t generalizing x with
  | zero => simp [spin]
  | succ t ih =>
    simp only [spin, ih, pow_succ, Nat.mul_two, Function.iterate_add_apply]
    split
    next h => rw [h, h]
    next h => rfl

def marchUntil (n b depth a : ℕ) : ℕ := spin (simStep (unitMask n) b) depth a

lemma marchUntil_eq {n t : ℕ} {g f : ℕ → ℕ} (hf : ∀i<n, f i<2^62) (hg : ∀i<n, g i<2^61) :
    marchUntil n (pack 128 n g) t (pack 128 n f) =
    pack 128 n (fun i => (gate (g i))^[2^t] (f i)) := by
  rw [marchUntil, spin_eq]
  generalize 2^t=j
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply', ih, simStep_eq (fun i hi => gate_iter_bound (hg i hi) (hf i hi) _ ) hg]
    simp only [Function.iterate_succ_apply']

end SyncSimd


namespace SyncFast
open SyncLane SyncSimd OMA.S_oeis_a063108

def two (f g : ℕ → ℕ) (i : ℕ) : ℕ := if i%2=0 then f (i/2) else g (i/2)

lemma pack_two (w n : ℕ) (f g : ℕ → ℕ) :
    pack (w+w) n (fun i => f i + 2^w*g i) = pack w (2*n) (two f g) := by
  induction n generalizing f g with
  | zero => simp [pack]
  | succ n ih =>
    rw [Nat.mul_succ, pack, pack, pack]
    change f 0 + 2^w*g 0 + 2^(w+w)*pack (w+w) n (fun i => f (i+1) + 2^w*g (i+1)) = f 0+2^w*(g 0+2^w*pack w (2*n) (fun i => two f g (i+1+1)))
    have eqn := ih (fun i => f (i+1)) (fun i => g (i+1))
    rw [eqn]
    have ht : (fun i => two (fun k => f (k+1)) (fun k => g (k+1)) i) =
      (fun i => two f g (i+1+1)) := by
      funext i
      simp only [two]
      have d : (i+1+1)/2=i/2+1 := by omega
      have m : (i+1+1)%2=i%2 := by omega
      rw [d,m]
    rw [← ht, pow_add]
    ring

def strip (m w d c s qMask x : ℕ) : ℕ :=
  let q := ((x*c) >>> s) &&& (m*qMask)
  x - q*d + (q <<< w)

lemma strip_pack {w n d c s qMask : ℕ} {f : ℕ → ℕ} (hw : 0<w) (hs : s ≤ w+w)
    (hmask : qMask < 2^(w+w-s))
    (hb : ∀i<n, f i*c < 2^(w+w))
    (hq : ∀i<n, (((f i*c) >>> s) &&& qMask) = f i / d) :
    strip (pack (w+w) n (fun _ => 1)) w d c s qMask (pack (w+w) n f) =
    pack w (2*n) (two (fun i => f i%d) (fun i => f i/d)) := by
  have h : (((pack (w+w) n f*c) >>> s) &&& (pack (w+w) n (fun _ => 1)*qMask)) =
      pack (w+w) n (fun i => f i / d) := by
    rw [pack_mul, pack_mul, pack_shift_mask (by omega) hs hb (by simpa using fun _ _ => hmask)]
    apply pack_congr
    simpa using hq
  rw [strip, h, pack_mul, pack_sub (fun i _ => Nat.div_mul_le_self ..), Nat.shiftLeft_eq, pack_mul, pack_add,
      ←pack_two w n]
  apply pack_congr
  intro i hi
  simp [Nat.mod_eq_sub_div_mul, Nat.mul_comm]

def n128 := 134217727
def n64 := 16383
def toHalves (m x : ℕ) : ℕ := strip m 64 100000000 12089258196146292 80 n128 x

lemma toHalves_spec {n : ℕ} {f : ℕ → ℕ} (hf : ∀i<n, f i<10^16) :
   toHalves (unitMask n) (pack 128 n f) = pack 64 (2*n)
      (two (fun i => f i%100000000) (fun i => f i/100000000)) := by
  rw [toHalves, unitMask_eq]
  apply strip_pack (w:=64) (n:=n) (f:=f) (d:=100000000) (c:=12089258196146292) (s:=80) (qMask:=n128) (by decide) (by decide) (by decide)
  · intro i hi; have := hf i hi; omega
  · intro i hi
    have hn := hf i hi
    have hmod := Nat.mod_lt (f i) (by decide : 0<100000000)
    have hdiv := Nat.div_add_mod (f i) 100000000
    have hq : (f i * 12089258196146292) / 2^80 = f i/100000000 := by omega
    rw [Nat.shiftRight_eq_div_pow, n128, show 134217727=2^27-1 by decide, Nat.and_two_pow_sub_one_eq_mod, hq, Nat.mod_eq_of_lt (by omega)]

def toQuads (m x : ℕ) : ℕ := strip m 32 10000 109951163 40 n64 x

lemma toQuads_spec {n : ℕ} {f : ℕ → ℕ} (hf : ∀i<n, f i<10^8) :
   toQuads (pack 64 n (fun _ =>1)) (pack 64 n f) = pack 32 (2*n)
      (two (fun i => f i%10000) (fun i => f i/10000)) := by
  rw [toQuads]
  apply strip_pack (w:=32) (n:=n) (f:=f) (d:=10000) (c:=109951163) (s:=40) (qMask:=n64) (by decide) (by decide) (by decide)
  · intro i hi; have := hf i hi; omega
  · intro i hi
    have hn := hf i hi
    have hmod := Nat.mod_lt (f i) (by decide : 0<10000)
    have hdiv := Nat.div_add_mod (f i) 10000
    have hq : (f i * 109951163) / 2^40 = f i/10000 := by omega
    rw [Nat.shiftRight_eq_div_pow, n64, show 16383=2^14-1 by decide, Nat.and_two_pow_sub_one_eq_mod, hq, Nat.mod_eq_of_lt (by omega)]

lemma split_units (w n : ℕ) :
    pack (w+w) n (fun _ => 1)*(1+2^w) = pack w (2*n) (fun _ =>1) := by
  rw [pack_mul]
  have h := pack_two w n (fun _ =>1) (fun _ =>1)
  rw [show two (fun _ => 1) (fun _ =>1) = (fun _ =>1) by funext i; simp [two]] at h
  simpa using h

lemma merge_sum {w n : ℕ} (hw : 0<w) {f : ℕ → ℕ} (hf : ∀i < 2*n, f i < 2^w) :
    (pack w (2*n) f &&& (pack (w+w) n (fun _ => 2^w-1))) +
    ((pack w (2*n) f >>> w) &&& (pack (w+w) n (fun _ => 2^w-1))) =
    pack (w+w) n (fun i => f (2*i) + f (2*i+1)) := by
  have r : f = two (fun i => f (2*i)) (fun i => f (2*i+1)) := by
    funext j
    unfold two
    split
    next h => congr 1; omega
    next h => congr 1; omega
  have de := pack_two w n (fun i => f (2*i)) (fun i => f (2*i+1))
  rw [←r] at de
  have powpos : 0<2^w := by positivity
  have hbound : ∀i<n, f (2*i)+2^w*f (2*i+1)<2^(w+w) := by
    intro i hi
    have a := hf (2*i) (by omega)
    have b := hf (2*i+1) (by omega)
    rw [pow_add]
    nlinarith only [a, b, Nat.mul_le_mul_left (2^w) (show f (2*i+1)+1≤2^w by omega)]
  have gm (i : ℕ) (_ : i<n) : 2^w-1 < 2^((w+w)-w) := by simp [powpos]
  rw [←de, pack_and (by omega) hbound (fun i hi => (show 2^w-1 < 2^w by omega).trans_le (Nat.pow_le_pow_right (by decide) (by omega))),
    pack_shift_mask (by omega) (by omega) hbound gm, pack_add]
  apply pack_congr
  intro i hi
  have a := hf (2*i) (by omega)
  have b := hf (2*i+1) (by omega)
  simp only [Nat.and_two_pow_sub_one_eq_mod, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt a,
    Nat.shiftRight_eq_div_pow, Nat.add_mul_div_left _ _ powpos, Nat.div_eq_of_lt a,
    Nat.zero_add, Nat.mod_eq_of_lt b]

end SyncFast
namespace SyncFast
open SyncLane SyncSimd OMA.S_oeis_a063108
def src (_ x : ℕ) : ℕ := x
def hiMul (m x : ℕ) : ℕ := src m x*10486
def qhi (m x : ℕ) : ℕ := (hiMul m x >>> 20) &&& (m*127)
def hsub (m x : ℕ) : ℕ := qhi m x*100
def hrem (m x : ℕ) : ℕ := src m x-hsub m x
def hshift (m x : ℕ) : ℕ := qhi m x*65536
def shalf (m x : ℕ) : ℕ := hrem m x+hshift m x
def loMul (m x : ℕ) : ℕ := shalf m x*103
def qlo (m x : ℕ) : ℕ := (loMul m x >>> 10) &&& (m*983055)
def lsub (m x : ℕ) : ℕ := qlo m x*10
def lrem (m x : ℕ) : ℕ := shalf m x-lsub m x
def lshift (m x : ℕ) : ℕ := qlo m x*256
def sbytes (m x : ℕ) : ℕ := lrem m x+lshift m x
def k33686018 (m _ : ℕ) : ℕ := m*33686018
def xd2 (m x : ℕ) : ℕ := sbytes m x ^^^ k33686018 m x
def k269488144 (m _ : ℕ) : ℕ := m*269488144
def vd2 (m x : ℕ) : ℕ := k269488144 m x-xd2 m x
def eqd2 (m x : ℕ) : ℕ := (vd2 m x >>> 4) &&& (m*16843009)
def k50529027 (m _ : ℕ) : ℕ := m*50529027
def xd3 (m x : ℕ) : ℕ := sbytes m x ^^^ k50529027 m x
def vd3 (m x : ℕ) : ℕ := k269488144 m x-xd3 m x
def eqd3 (m x : ℕ) : ℕ := (vd3 m x >>> 4) &&& (m*16843009)
def k67372036 (m _ : ℕ) : ℕ := m*67372036
def xd4 (m x : ℕ) : ℕ := sbytes m x ^^^ k67372036 m x
def vd4 (m x : ℕ) : ℕ := k269488144 m x-xd4 m x
def eqd4 (m x : ℕ) : ℕ := (vd4 m x >>> 4) &&& (m*16843009)
def k84215045 (m _ : ℕ) : ℕ := m*84215045
def xd5 (m x : ℕ) : ℕ := sbytes m x ^^^ k84215045 m x
def vd5 (m x : ℕ) : ℕ := k269488144 m x-xd5 m x
def eqd5 (m x : ℕ) : ℕ := (vd5 m x >>> 4) &&& (m*16843009)
def k101058054 (m _ : ℕ) : ℕ := m*101058054
def xd6 (m x : ℕ) : ℕ := sbytes m x ^^^ k101058054 m x
def vd6 (m x : ℕ) : ℕ := k269488144 m x-xd6 m x
def eqd6 (m x : ℕ) : ℕ := (vd6 m x >>> 4) &&& (m*16843009)
def k117901063 (m _ : ℕ) : ℕ := m*117901063
def xd7 (m x : ℕ) : ℕ := sbytes m x ^^^ k117901063 m x
def vd7 (m x : ℕ) : ℕ := k269488144 m x-xd7 m x
def eqd7 (m x : ℕ) : ℕ := (vd7 m x >>> 4) &&& (m*16843009)
def k134744072 (m _ : ℕ) : ℕ := m*134744072
def xd8 (m x : ℕ) : ℕ := sbytes m x ^^^ k134744072 m x
def vd8 (m x : ℕ) : ℕ := k269488144 m x-xd8 m x
def eqd8 (m x : ℕ) : ℕ := (vd8 m x >>> 4) &&& (m*16843009)
def k151587081 (m _ : ℕ) : ℕ := m*151587081
def xd9 (m x : ℕ) : ℕ := sbytes m x ^^^ k151587081 m x
def vd9 (m x : ℕ) : ℕ := k269488144 m x-xd9 m x
def eqd9 (m x : ℕ) : ℕ := (vd9 m x >>> 4) &&& (m*16843009)
def va0 (m x : ℕ) : ℕ := eqd2 m x+eqd6 m x
def va3 (m x : ℕ) : ℕ := eqd4 m x+eqd8 m x
def va2 (m x : ℕ) : ℕ := va3 m x*2
def va1 (m x : ℕ) : ℕ := va2 m x+eqd8 m x
def va (m x : ℕ) : ℕ := va0 m x+va1 m x
def vb0 (m x : ℕ) : ℕ := eqd3 m x+eqd6 m x
def vb1 (m x : ℕ) : ℕ := eqd9 m x*2
def vb (m x : ℕ) : ℕ := vb0 m x+vb1 m x
def k65535 (m _ : ℕ) : ℕ := m*65535
def flo0 (m x : ℕ) : ℕ := va m x &&& k65535 m x
def fhi0 (m x : ℕ) : ℕ := (va m x >>> 16) &&& (m*65535)
def fold0 (m x : ℕ) : ℕ := flo0 m x+fhi0 m x
def fmu0 (m x : ℕ) : ℕ := fold0 m x*257
def a0 (m x : ℕ) : ℕ := (fmu0 m x >>> 8) &&& (m*15)
def flo1 (m x : ℕ) : ℕ := vb m x &&& k65535 m x
def fhi1 (m x : ℕ) : ℕ := (vb m x >>> 16) &&& (m*65535)
def fold1 (m x : ℕ) : ℕ := flo1 m x+fhi1 m x
def fmu1 (m x : ℕ) : ℕ := fold1 m x*257
def a1 (m x : ℕ) : ℕ := (fmu1 m x >>> 8) &&& (m*15)
def flo2 (m x : ℕ) : ℕ := eqd5 m x &&& k65535 m x
def fhi2 (m x : ℕ) : ℕ := (eqd5 m x >>> 16) &&& (m*65535)
def fold2 (m x : ℕ) : ℕ := flo2 m x+fhi2 m x
def fmu2 (m x : ℕ) : ℕ := fold2 m x*257
def a2 (m x : ℕ) : ℕ := (fmu2 m x >>> 8) &&& (m*15)
def flo3 (m x : ℕ) : ℕ := eqd7 m x &&& k65535 m x
def fhi3 (m x : ℕ) : ℕ := (eqd7 m x >>> 16) &&& (m*65535)
def fold3 (m x : ℕ) : ℕ := flo3 m x+fhi3 m x
def fmu3 (m x : ℕ) : ℕ := fold3 m x*257
def a3 (m x : ℕ) : ℕ := (fmu3 m x >>> 8) &&& (m*15)
def sc1 (m x : ℕ) : ℕ := a1 m x*64
def sc0 (m x : ℕ) : ℕ := a0 m x+sc1 m x
def sc3 (m x : ℕ) : ℕ := a2 m x*4096
def sc4 (m x : ℕ) : ℕ := a3 m x*262144
def sc2 (m x : ℕ) : ℕ := sc3 m x+sc4 m x
def quad (m x : ℕ) : ℕ := sc0 m x+sc2 m x
abbrev quadFacts (v : ℕ) : Prop :=
  hiMul 1 v < 2^32 ∧
  hsub 1 v ≤ src 1 v ∧
  loMul 1 v < 2^32 ∧
  lsub 1 v ≤ shalf 1 v ∧
  sbytes 1 v < 2^32 ∧
  k33686018 1 v < 2^32 ∧
  xd2 1 v ≤ k269488144 1 v ∧
  vd2 1 v < 2^32 ∧
  k50529027 1 v < 2^32 ∧
  xd3 1 v ≤ k269488144 1 v ∧
  vd3 1 v < 2^32 ∧
  k67372036 1 v < 2^32 ∧
  xd4 1 v ≤ k269488144 1 v ∧
  vd4 1 v < 2^32 ∧
  k84215045 1 v < 2^32 ∧
  xd5 1 v ≤ k269488144 1 v ∧
  vd5 1 v < 2^32 ∧
  k101058054 1 v < 2^32 ∧
  xd6 1 v ≤ k269488144 1 v ∧
  vd6 1 v < 2^32 ∧
  k117901063 1 v < 2^32 ∧
  xd7 1 v ≤ k269488144 1 v ∧
  vd7 1 v < 2^32 ∧
  k134744072 1 v < 2^32 ∧
  xd8 1 v ≤ k269488144 1 v ∧
  vd8 1 v < 2^32 ∧
  k151587081 1 v < 2^32 ∧
  xd9 1 v ≤ k269488144 1 v ∧
  vd9 1 v < 2^32 ∧
  va 1 v < 2^32 ∧
  k65535 1 v < 2^32 ∧
  fmu0 1 v < 2^32 ∧
  vb 1 v < 2^32 ∧
  fmu1 1 v < 2^32 ∧
  eqd5 1 v < 2^32 ∧
  fmu2 1 v < 2^32 ∧
  eqd7 1 v < 2^32 ∧
  fmu3 1 v < 2^32 ∧
  a0 1 v ≤ 12 ∧
  a1 1 v ≤ 8 ∧
  a2 1 v ≤ 4 ∧
  a3 1 v ≤ 4 ∧
  2^(a0 1 v)*3^(a1 1 v)*5^(a2 1 v)*7^(a3 1 v)=raw 4 v
def quadScan (lo : ℕ) : ℕ → Bool
  | 0 => true
  | n+1 => decide (quadFacts (lo+n)) && quadScan lo n
lemma scanFact {lo n v : ℕ} (h : quadScan lo n = true) (hl : lo≤v) (hv : v<lo+n) : quadFacts v := by
  induction n with
  | zero => omega
  | succ n ih =>
    simp only [quadScan,Bool.and_eq_true,decide_eq_true_eq] at h
    rcases Nat.lt_or_eq_of_le (show v≤lo+n by omega) with h'|rfl
    · exact ih h.2 h'
    · exact h.1
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma quadPass0 : quadScan 0 1250 = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma quadPass1 : quadScan 1250 1250 = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma quadPass2 : quadScan 2500 1250 = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma quadPass3 : quadScan 3750 1250 = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma quadPass4 : quadScan 5000 1250 = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma quadPass5 : quadScan 6250 1250 = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma quadPass6 : quadScan 7500 1250 = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma quadPass7 : quadScan 8750 1250 = true := by decide +kernel
lemma allQuadFacts (v : Fin 10000) : quadFacts v.val := by
  have hv := v.isLt
  by_cases h0 : v.val < 1250
  · exact scanFact quadPass0 (by omega) (by omega)
  by_cases h1 : v.val < 2500
  · exact scanFact quadPass1 (by omega) (by omega)
  by_cases h2 : v.val < 3750
  · exact scanFact quadPass2 (by omega) (by omega)
  by_cases h3 : v.val < 5000
  · exact scanFact quadPass3 (by omega) (by omega)
  by_cases h4 : v.val < 6250
  · exact scanFact quadPass4 (by omega) (by omega)
  by_cases h5 : v.val < 7500
  · exact scanFact quadPass5 (by omega) (by omega)
  by_cases h6 : v.val < 8750
  · exact scanFact quadPass6 (by omega) (by omega)
  exact scanFact quadPass7 (by omega) (by omega)
abbrev Lift {n : ℕ} {f : ℕ → ℕ} (_ : ∀i<n, f i<10000) (e : ℕ → ℕ → ℕ) : Prop :=
  e (pack 32 n (fun _ => 1)) (pack 32 n f) = pack 32 n (fun i => e 1 (f i))
section
variable {n : ℕ} {f : ℕ → ℕ} (hf : ∀i<n, f i<10000)
lemma scalarFact (h : ∀i<n, f i<10000) (i) (hi : i<n) : quadFacts (f i) := allQuadFacts ⟨f i, h i hi⟩

lemma lf_src : Lift hf src := by
  rfl
lemma lf_hiMul : Lift hf hiMul := by
  unfold Lift hiMul
  rw [lf_src hf, pack_mul]
lemma lf_qhi : Lift hf qhi := by
  unfold Lift qhi
  have h0 (i) (hi : i<n) : hiMul 1 (f i) < 2^32 := (scalarFact hf i hi).1
  rw [lf_hiMul hf, pack_mul, pack_shift_mask (by decide) (by decide) h0 (fun i hi => by decide)]
lemma lf_hsub : Lift hf hsub := by
  unfold Lift hsub
  rw [lf_qhi hf, pack_mul]
lemma lf_hrem : Lift hf hrem := by
  unfold Lift hrem
  have h1 (i) (hi : i<n) : hsub 1 (f i) ≤ src 1 (f i) := (scalarFact hf i hi).2.1
  rw [lf_src hf, lf_hsub hf, pack_sub h1]
lemma lf_hshift : Lift hf hshift := by
  unfold Lift hshift
  rw [lf_qhi hf, pack_mul]
lemma lf_shalf : Lift hf shalf := by
  unfold Lift shalf
  rw [lf_hrem hf, lf_hshift hf, pack_add]
lemma lf_loMul : Lift hf loMul := by
  unfold Lift loMul
  rw [lf_shalf hf, pack_mul]
lemma lf_qlo : Lift hf qlo := by
  unfold Lift qlo
  have h2 (i) (hi : i<n) : loMul 1 (f i) < 2^32 := (scalarFact hf i hi).2.2.1
  rw [lf_loMul hf, pack_mul, pack_shift_mask (by decide) (by decide) h2 (fun i hi => by decide)]
lemma lf_lsub : Lift hf lsub := by
  unfold Lift lsub
  rw [lf_qlo hf, pack_mul]
lemma lf_lrem : Lift hf lrem := by
  unfold Lift lrem
  have h3 (i) (hi : i<n) : lsub 1 (f i) ≤ shalf 1 (f i) := (scalarFact hf i hi).2.2.2.1
  rw [lf_shalf hf, lf_lsub hf, pack_sub h3]
lemma lf_lshift : Lift hf lshift := by
  unfold Lift lshift
  rw [lf_qlo hf, pack_mul]
lemma lf_sbytes : Lift hf sbytes := by
  unfold Lift sbytes
  rw [lf_lrem hf, lf_lshift hf, pack_add]
lemma lf_k33686018 : Lift hf k33686018 := by
  unfold Lift k33686018
  rw [pack_mul]
lemma lf_xd2 : Lift hf xd2 := by
  unfold Lift xd2
  have h4 (i) (hi : i<n) : sbytes 1 (f i) < 2^32 := (scalarFact hf i hi).2.2.2.2.1
  have h5 (i) (hi : i<n) : k33686018 1 (f i) < 2^32 := (scalarFact hf i hi).2.2.2.2.2.1
  rw [lf_sbytes hf, lf_k33686018 hf, pack_xor (by decide) h4 h5]
lemma lf_k269488144 : Lift hf k269488144 := by
  unfold Lift k269488144
  rw [pack_mul]
lemma lf_vd2 : Lift hf vd2 := by
  unfold Lift vd2
  have h6 (i) (hi : i<n) : xd2 1 (f i) ≤ k269488144 1 (f i) := (scalarFact hf i hi).2.2.2.2.2.2.1
  rw [lf_k269488144 hf, lf_xd2 hf, pack_sub h6]
lemma lf_eqd2 : Lift hf eqd2 := by
  unfold Lift eqd2
  have h7 (i) (hi : i<n) : vd2 1 (f i) < 2^32 := (scalarFact hf i hi).2.2.2.2.2.2.2.1
  rw [lf_vd2 hf, pack_mul, pack_shift_mask (by decide) (by decide) h7 (fun i hi => by decide)]
lemma lf_k50529027 : Lift hf k50529027 := by
  unfold Lift k50529027
  rw [pack_mul]
lemma lf_xd3 : Lift hf xd3 := by
  unfold Lift xd3
  have h4 (i) (hi : i<n) : sbytes 1 (f i) < 2^32 := (scalarFact hf i hi).2.2.2.2.1
  have h8 (i) (hi : i<n) : k50529027 1 (f i) < 2^32 := (scalarFact hf i hi).2.2.2.2.2.2.2.2.1
  rw [lf_sbytes hf, lf_k50529027 hf, pack_xor (by decide) h4 h8]
lemma lf_vd3 : Lift hf vd3 := by
  unfold Lift vd3
  have h9 (i) (hi : i<n) : xd3 1 (f i) ≤ k269488144 1 (f i) := (scalarFact hf i hi).2.2.2.2.2.2.2.2.2.1
  rw [lf_k269488144 hf, lf_xd3 hf, pack_sub h9]
lemma lf_eqd3 : Lift hf eqd3 := by
  unfold Lift eqd3
  have h10 (i) (hi : i<n) : vd3 1 (f i) < 2^32 := (scalarFact hf i hi).2.2.2.2.2.2.2.2.2.2.1
  rw [lf_vd3 hf, pack_mul, pack_shift_mask (by decide) (by decide) h10 (fun i hi => by decide)]
lemma lf_k67372036 : Lift hf k67372036 := by
  unfold Lift k67372036
  rw [pack_mul]
lemma lf_xd4 : Lift hf xd4 := by
  unfold Lift xd4
  have h4 (i) (hi : i<n) : sbytes 1 (f i) < 2^32 := (scalarFact hf i hi).2.2.2.2.1
  have h11 (i) (hi : i<n) : k67372036 1 (f i) < 2^32 := (scalarFact hf i hi).2.2.2.2.2.2.2.2.2.2.2.1
  rw [lf_sbytes hf, lf_k67372036 hf, pack_xor (by decide) h4 h11]
lemma lf_vd4 : Lift hf vd4 := by
  unfold Lift vd4
  have h12 (i) (hi : i<n) : xd4 1 (f i) ≤ k269488144 1 (f i) := (scalarFact hf i hi).2.2.2.2.2.2.2.2.2.2.2.2.1
  rw [lf_k269488144 hf, lf_xd4 hf, pack_sub h12]
lemma lf_eqd4 : Lift hf eqd4 := by
  unfold Lift eqd4
  have h13 (i) (hi : i<n) : vd4 1 (f i) < 2^32 := (scalarFact hf i hi).2.2.2.2.2.2.2.2.2.2.2.2.2.1
  rw [lf_vd4 hf, pack_mul, pack_shift_mask (by decide) (by decide) h13 (fun i hi => by decide)]
lemma lf_k84215045 : Lift hf k84215045 := by
  unfold Lift k84215045
  rw [pack_mul]
lemma lf_xd5 : Lift hf xd5 := by
  unfold Lift xd5
  have h4 (i) (hi : i<n) : sbytes 1 (f i) < 2^32 := (scalarFact hf i hi).2.2.2.2.1
  have h14 (i) (hi : i<n) : k84215045 1 (f i) < 2^32 := (scalarFact hf i hi).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  rw [lf_sbytes hf, lf_k84215045 hf, pack_xor (by decide) h4 h14]
lemma lf_vd5 : Lift hf vd5 := by
  unfold Lift vd5
  have h15 (i) (hi : i<n) : xd5 1 (f i) ≤ k269488144 1 (f i) := (scalarFact hf i hi).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  rw [lf_k269488144 hf, lf_xd5 hf, pack_sub h15]
lemma lf_eqd5 : Lift hf eqd5 := by
  unfold Lift eqd5
  have h16 (i) (hi : i<n) : vd5 1 (f i) < 2^32 := (scalarFact hf i hi).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  rw [lf_vd5 hf, pack_mul, pack_shift_mask (by decide) (by decide) h16 (fun i hi => by decide)]
lemma lf_k101058054 : Lift hf k101058054 := by
  unfold Lift k101058054
  rw [pack_mul]
lemma lf_xd6 : Lift hf xd6 := by
  unfold Lift xd6
  have h4 (i) (hi : i<n) : sbytes 1 (f i) < 2^32 := (scalarFact hf i hi).2.2.2.2.1
  have h17 (i) (hi : i<n) : k101058054 1 (f i) < 2^32 := (scalarFact hf i hi).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  rw [lf_sbytes hf, lf_k101058054 hf, pack_xor (by decide) h4 h17]
lemma lf_vd6 : Lift hf vd6 := by
  unfold Lift vd6
  have h18 (i) (hi : i<n) : xd6 1 (f i) ≤ k269488144 1 (f i) := (scalarFact hf i hi).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  rw [lf_k269488144 hf, lf_xd6 hf, pack_sub h18]
lemma lf_eqd6 : Lift hf eqd6 := by
  unfold Lift eqd6
  have h19 (i) (hi : i<n) : vd6 1 (f i) < 2^32 := (scalarFact hf i hi).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  rw [lf_vd6 hf, pack_mul, pack_shift_mask (by decide) (by decide) h19 (fun i hi => by decide)]
lemma lf_k117901063 : Lift hf k117901063 := by
  unfold Lift k117901063
  rw [pack_mul]
lemma lf_xd7 : Lift hf xd7 := by
  unfold Lift xd7
  have h4 (i) (hi : i<n) : sbytes 1 (f i) < 2^32 := (scalarFact hf i hi).2.2.2.2.1
  have h20 (i) (hi : i<n) : k117901063 1 (f i) < 2^32 := (scalarFact hf i hi).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  rw [lf_sbytes hf, lf_k117901063 hf, pack_xor (by decide) h4 h20]
lemma lf_vd7 : Lift hf vd7 := by
  unfold Lift vd7
  have h21 (i) (hi : i<n) : xd7 1 (f i) ≤ k269488144 1 (f i) := (scalarFact hf i hi).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  rw [lf_k269488144 hf, lf_xd7 hf, pack_sub h21]
lemma lf_eqd7 : Lift hf eqd7 := by
  unfold Lift eqd7
  have h22 (i) (hi : i<n) : vd7 1 (f i) < 2^32 := (scalarFact hf i hi).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  rw [lf_vd7 hf, pack_mul, pack_shift_mask (by decide) (by decide) h22 (fun i hi => by decide)]
lemma lf_k134744072 : Lift hf k134744072 := by
  unfold Lift k134744072
  rw [pack_mul]
lemma lf_xd8 : Lift hf xd8 := by
  unfold Lift xd8
  have h4 (i) (hi : i<n) : sbytes 1 (f i) < 2^32 := (scalarFact hf i hi).2.2.2.2.1
  have h23 (i) (hi : i<n) : k134744072 1 (f i) < 2^32 := (scalarFact hf i hi).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  rw [lf_sbytes hf, lf_k134744072 hf, pack_xor (by decide) h4 h23]
lemma lf_vd8 : Lift hf vd8 := by
  unfold Lift vd8
  have h24 (i) (hi : i<n) : xd8 1 (f i) ≤ k269488144 1 (f i) := (scalarFact hf i hi).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  rw [lf_k269488144 hf, lf_xd8 hf, pack_sub h24]
lemma lf_eqd8 : Lift hf eqd8 := by
  unfold Lift eqd8
  have h25 (i) (hi : i<n) : vd8 1 (f i) < 2^32 := (scalarFact hf i hi).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  rw [lf_vd8 hf, pack_mul, pack_shift_mask (by decide) (by decide) h25 (fun i hi => by decide)]
lemma lf_k151587081 : Lift hf k151587081 := by
  unfold Lift k151587081
  rw [pack_mul]
lemma lf_xd9 : Lift hf xd9 := by
  unfold Lift xd9
  have h4 (i) (hi : i<n) : sbytes 1 (f i) < 2^32 := (scalarFact hf i hi).2.2.2.2.1
  have h26 (i) (hi : i<n) : k151587081 1 (f i) < 2^32 := (scalarFact hf i hi).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  rw [lf_sbytes hf, lf_k151587081 hf, pack_xor (by decide) h4 h26]
lemma lf_vd9 : Lift hf vd9 := by
  unfold Lift vd9
  have h27 (i) (hi : i<n) : xd9 1 (f i) ≤ k269488144 1 (f i) := (scalarFact hf i hi).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  rw [lf_k269488144 hf, lf_xd9 hf, pack_sub h27]
lemma lf_eqd9 : Lift hf eqd9 := by
  unfold Lift eqd9
  have h28 (i) (hi : i<n) : vd9 1 (f i) < 2^32 := (scalarFact hf i hi).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  rw [lf_vd9 hf, pack_mul, pack_shift_mask (by decide) (by decide) h28 (fun i hi => by decide)]
lemma lf_va0 : Lift hf va0 := by
  unfold Lift va0
  rw [lf_eqd2 hf, lf_eqd6 hf, pack_add]
lemma lf_va3 : Lift hf va3 := by
  unfold Lift va3
  rw [lf_eqd4 hf, lf_eqd8 hf, pack_add]
lemma lf_va2 : Lift hf va2 := by
  unfold Lift va2
  rw [lf_va3 hf, pack_mul]
lemma lf_va1 : Lift hf va1 := by
  unfold Lift va1
  rw [lf_va2 hf, lf_eqd8 hf, pack_add]
lemma lf_va : Lift hf va := by
  unfold Lift va
  rw [lf_va0 hf, lf_va1 hf, pack_add]
lemma lf_vb0 : Lift hf vb0 := by
  unfold Lift vb0
  rw [lf_eqd3 hf, lf_eqd6 hf, pack_add]
lemma lf_vb1 : Lift hf vb1 := by
  unfold Lift vb1
  rw [lf_eqd9 hf, pack_mul]
lemma lf_vb : Lift hf vb := by
  unfold Lift vb
  rw [lf_vb0 hf, lf_vb1 hf, pack_add]
lemma lf_k65535 : Lift hf k65535 := by
  unfold Lift k65535
  rw [pack_mul]
lemma lf_flo0 : Lift hf flo0 := by
  unfold Lift flo0
  have h29 (i) (hi : i<n) : va 1 (f i) < 2^32 := (scalarFact hf i hi).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have h30 (i) (hi : i<n) : k65535 1 (f i) < 2^32 := (scalarFact hf i hi).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  rw [lf_va hf, lf_k65535 hf, pack_and (by decide) h29 h30]
lemma lf_fhi0 : Lift hf fhi0 := by
  unfold Lift fhi0
  have h29 (i) (hi : i<n) : va 1 (f i) < 2^32 := (scalarFact hf i hi).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  rw [lf_va hf, pack_mul, pack_shift_mask (by decide) (by decide) h29 (fun i hi => by decide)]
lemma lf_fold0 : Lift hf fold0 := by
  unfold Lift fold0
  rw [lf_flo0 hf, lf_fhi0 hf, pack_add]
lemma lf_fmu0 : Lift hf fmu0 := by
  unfold Lift fmu0
  rw [lf_fold0 hf, pack_mul]
lemma lf_a0 : Lift hf a0 := by
  unfold Lift a0
  have h31 (i) (hi : i<n) : fmu0 1 (f i) < 2^32 := (scalarFact hf i hi).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  rw [lf_fmu0 hf, pack_mul, pack_shift_mask (by decide) (by decide) h31 (fun i hi => by decide)]
lemma lf_flo1 : Lift hf flo1 := by
  unfold Lift flo1
  have h32 (i) (hi : i<n) : vb 1 (f i) < 2^32 := (scalarFact hf i hi).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have h30 (i) (hi : i<n) : k65535 1 (f i) < 2^32 := (scalarFact hf i hi).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  rw [lf_vb hf, lf_k65535 hf, pack_and (by decide) h32 h30]
lemma lf_fhi1 : Lift hf fhi1 := by
  unfold Lift fhi1
  have h32 (i) (hi : i<n) : vb 1 (f i) < 2^32 := (scalarFact hf i hi).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  rw [lf_vb hf, pack_mul, pack_shift_mask (by decide) (by decide) h32 (fun i hi => by decide)]
lemma lf_fold1 : Lift hf fold1 := by
  unfold Lift fold1
  rw [lf_flo1 hf, lf_fhi1 hf, pack_add]
lemma lf_fmu1 : Lift hf fmu1 := by
  unfold Lift fmu1
  rw [lf_fold1 hf, pack_mul]
lemma lf_a1 : Lift hf a1 := by
  unfold Lift a1
  have h33 (i) (hi : i<n) : fmu1 1 (f i) < 2^32 := (scalarFact hf i hi).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  rw [lf_fmu1 hf, pack_mul, pack_shift_mask (by decide) (by decide) h33 (fun i hi => by decide)]
lemma lf_flo2 : Lift hf flo2 := by
  unfold Lift flo2
  have h34 (i) (hi : i<n) : eqd5 1 (f i) < 2^32 := (scalarFact hf i hi).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have h30 (i) (hi : i<n) : k65535 1 (f i) < 2^32 := (scalarFact hf i hi).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  rw [lf_eqd5 hf, lf_k65535 hf, pack_and (by decide) h34 h30]
lemma lf_fhi2 : Lift hf fhi2 := by
  unfold Lift fhi2
  have h34 (i) (hi : i<n) : eqd5 1 (f i) < 2^32 := (scalarFact hf i hi).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  rw [lf_eqd5 hf, pack_mul, pack_shift_mask (by decide) (by decide) h34 (fun i hi => by decide)]
lemma lf_fold2 : Lift hf fold2 := by
  unfold Lift fold2
  rw [lf_flo2 hf, lf_fhi2 hf, pack_add]
lemma lf_fmu2 : Lift hf fmu2 := by
  unfold Lift fmu2
  rw [lf_fold2 hf, pack_mul]
lemma lf_a2 : Lift hf a2 := by
  unfold Lift a2
  have h35 (i) (hi : i<n) : fmu2 1 (f i) < 2^32 := (scalarFact hf i hi).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  rw [lf_fmu2 hf, pack_mul, pack_shift_mask (by decide) (by decide) h35 (fun i hi => by decide)]
lemma lf_flo3 : Lift hf flo3 := by
  unfold Lift flo3
  have h36 (i) (hi : i<n) : eqd7 1 (f i) < 2^32 := (scalarFact hf i hi).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have h30 (i) (hi : i<n) : k65535 1 (f i) < 2^32 := (scalarFact hf i hi).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  rw [lf_eqd7 hf, lf_k65535 hf, pack_and (by decide) h36 h30]
lemma lf_fhi3 : Lift hf fhi3 := by
  unfold Lift fhi3
  have h36 (i) (hi : i<n) : eqd7 1 (f i) < 2^32 := (scalarFact hf i hi).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  rw [lf_eqd7 hf, pack_mul, pack_shift_mask (by decide) (by decide) h36 (fun i hi => by decide)]
lemma lf_fold3 : Lift hf fold3 := by
  unfold Lift fold3
  rw [lf_flo3 hf, lf_fhi3 hf, pack_add]
lemma lf_fmu3 : Lift hf fmu3 := by
  unfold Lift fmu3
  rw [lf_fold3 hf, pack_mul]
lemma lf_a3 : Lift hf a3 := by
  unfold Lift a3
  have h37 (i) (hi : i<n) : fmu3 1 (f i) < 2^32 := (scalarFact hf i hi).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  rw [lf_fmu3 hf, pack_mul, pack_shift_mask (by decide) (by decide) h37 (fun i hi => by decide)]
lemma lf_sc1 : Lift hf sc1 := by
  unfold Lift sc1
  rw [lf_a1 hf, pack_mul]
lemma lf_sc0 : Lift hf sc0 := by
  unfold Lift sc0
  rw [lf_a0 hf, lf_sc1 hf, pack_add]
lemma lf_sc3 : Lift hf sc3 := by
  unfold Lift sc3
  rw [lf_a2 hf, pack_mul]
lemma lf_sc4 : Lift hf sc4 := by
  unfold Lift sc4
  rw [lf_a3 hf, pack_mul]
lemma lf_sc2 : Lift hf sc2 := by
  unfold Lift sc2
  rw [lf_sc3 hf, lf_sc4 hf, pack_add]
lemma lf_quad : Lift hf quad := by
  unfold Lift quad
  rw [lf_sc0 hf, lf_sc2 hf, pack_add]
end
lemma quad_form (x : ℕ) : quad 1 x = a0 1 x + 64*a1 1 x + 4096*a2 1 x + 262144*a3 1 x := by
  simp only [quad, sc0, sc1, sc2, sc3, sc4]; ring
lemma quad_fact {x : ℕ} (h : x < 10000) : a0 1 x ≤ 12 ∧ a1 1 x ≤ 8 ∧ a2 1 x ≤ 4 ∧ a3 1 x ≤ 4 ∧ 2^(a0 1 x)*3^(a1 1 x)*5^(a2 1 x)*7^(a3 1 x)=raw 4 x := by
  exact (allQuadFacts ⟨x,h⟩).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
end SyncFast

namespace SyncFast
open SyncLane SyncSimd OMA.S_oeis_a063108

structure Count where
  e : ℕ
  f : ℕ
  g : ℕ
  h : ℕ

def Count.code (a : Count) := a.e + 64*a.f + 4096*a.g + 262144*a.h
def Count.value (a : Count) := 2^a.e * 3^a.f * 5^a.g * 7^a.h
def Count.add (a b : Count) : Count := ⟨a.e+b.e,a.f+b.f,a.g+b.g,a.h+b.h⟩

lemma countAdd_code (a b : Count) : (a.add b).code = a.code+b.code := by simp [Count.add, Count.code]; ring
lemma countAdd_value (a b : Count) : (a.add b).value = a.value*b.value := by simp only [Count.add, Count.value, pow_add]; ring

def C4 (x : ℕ) : Count := ⟨a0 1 x,a1 1 x,a2 1 x,a3 1 x⟩
def C8 (x : ℕ) : Count := (C4 (x%10000)).add (C4 (x/10000))
def C16 (x : ℕ) : Count := (C8 (x%100000000)).add (C8 (x/100000000))

lemma C4_code (x : ℕ) : (C4 x).code = quad 1 x := (quad_form x).symm

def Count.safe (k : ℕ) (a : Count) : Prop := a.e ≤ 3*k ∧ a.f ≤ 2*k ∧ a.g ≤ k ∧ a.h ≤ k

lemma countSafe_add {k : ℕ} {a b : Count} (ha : Count.safe k a) (hb : Count.safe k b) :
    Count.safe (k+k) (a.add b) := by
  obtain ⟨ae,af,ag,ah⟩ := ha
  obtain ⟨be,bf,bg,bh⟩ := hb
  simp only [Count.safe, Count.add]
  omega

lemma C4_safe {x : ℕ} (h : x<10000) : Count.safe 4 (C4 x) := by
  obtain ⟨a,b,c,d,_⟩ := quad_fact h
  exact ⟨a,b,c,d⟩

lemma C8_safe {x : ℕ} (h : x<100000000) : Count.safe 8 (C8 x) :=
  countSafe_add (C4_safe (Nat.mod_lt _ (by decide))) (C4_safe (by omega))

lemma C16_safe {x : ℕ} (h : x<10000000000000000) : Count.safe 16 (C16 x) :=
  countSafe_add (C8_safe (Nat.mod_lt _ (by decide))) (C8_safe (by omega))

lemma C4_value {x : ℕ} (h : x<10000) : (C4 x).value = prodNonzeroDigits x := by
  have e := (quad_fact h).2.2.2.2
  rw [raw_eq (show x<10^4 by omega)] at e
  exact e

lemma decimal_split (n k : ℕ) : prodNonzeroDigits n =
    prodNonzeroDigits (n%(10^k)) * prodNonzeroDigits (n/(10^k)) := by
  have h := SyncCross.prod_join (n/(10^k)) (Nat.mod_lt n (show 0 < 10^k by positivity))
  rw [Nat.mul_comm (n/10^k), Nat.div_add_mod] at h
  rw [h, Nat.mul_comm]

lemma C8_value {x : ℕ} (h : x<100000000) : (C8 x).value = prodNonzeroDigits x := by
  rw [C8, countAdd_value, C4_value (Nat.mod_lt _ (by decide)), C4_value (by omega)]
  exact (decimal_split x 4).symm

lemma C16_value {x : ℕ} (h : x<10000000000000000) : (C16 x).value = prodNonzeroDigits x := by
  rw [C16, countAdd_value, C8_value (Nat.mod_lt _ (by decide)), C8_value (by omega)]
  exact (decimal_split x 8).symm

lemma two_even (f g : ℕ → ℕ) (i : ℕ) : two f g (2*i) = f i := by simp [two]
lemma two_odd (f g : ℕ → ℕ) (i : ℕ) : two f g (2*i+1) = g i := by
  unfold two
  rw [show (2*i+1)%2=1 by omega, show (2*i+1)/2=i by omega]
  simp

def cutFns (d : ℕ) (f : ℕ → ℕ) : ℕ → ℕ := two (fun i => f i%d) (fun i => f i/d)

lemma cutBound {n d : ℕ} {f : ℕ → ℕ} (hd : 0<d) (hf : ∀i<n, f i<d*d) :
    ∀j<2*n, cutFns d f j < d := by
  intro j hj
  have hb : j/2<n := by omega
  unfold cutFns two
  split
  · exact Nat.mod_lt _ hd
  · exact (Nat.div_lt_iff_lt_mul hd).mpr (hf _ hb)

def addHalves (m maskBits x : ℕ) : ℕ :=
  let mask := m*(2^maskBits-1)
  (x &&& mask) + ((x >>> maskBits) &&& mask)

lemma addHalves_eq {w n : ℕ} (hw : 0<w) {f : ℕ → ℕ} (hf : ∀i<2*n, f i<2^w) :
    addHalves (pack (w+w) n (fun _ =>1)) w (pack w (2*n) f) =
    pack (w+w) n (fun i => f (2*i) + f (2*i+1)) := by
  simpa [addHalves, pack_mul] using merge_sum hw hf

def fastScore (m x : ℕ) : ℕ :=
  let m64 := m * 18446744073709551617
  let m32 := m64 * 4294967297
  let z := toQuads m64 (toHalves m x)
  let v := quad m32 z
  addHalves m 64 (addHalves m64 32 v)

lemma fastScore_eq {n : ℕ} {f : ℕ → ℕ} (hf : ∀i<n, f i<10^16) :
    fastScore (unitMask n) (pack 128 n f) = pack 128 n (fun i => (C16 (f i)).code) := by
  let A := cutFns 100000000 f
  let B := cutFns 10000 A
  have ha : ∀i<2*n, A i<100000000 := cutBound (by decide) hf
  have hb : ∀i<2*(2*n), B i<10000 := cutBound (by decide) ha
  have h64 : unitMask n*18446744073709551617 = pack 64 (2*n) (fun _ => 1) := by
    rw [unitMask_eq]
    exact split_units 64 n
  have h32 : pack 64 (2*n) (fun _ =>1)*4294967297 = pack 32 (2*(2*n)) (fun _ => 1) := split_units 32 (2*n)
  have q128 : toHalves (unitMask n) (pack 128 n f) = pack 64 (2*n) A := toHalves_spec hf
  have q64 : toQuads (pack 64 (2*n) (fun _ =>1)) (pack 64 (2*n) A) = pack 32 (2*(2*n)) B := toQuads_spec ha
  have q4 (i) (hi : i<2*(2*n)) : quad 1 (B i)<2^32 := by
    obtain ⟨a,b,c,d,_⟩ := quad_fact (hb i hi)
    rw [quad_form]
    omega
  have cm (i) : quad 1 (B (2*i)) + quad 1 (B (2*i+1)) = (C8 (A i)).code := by
    simp only [B, cutFns, two_even, two_odd, C8, countAdd_code, C4_code]
  have q8 (i) (hi : i<2*n) : quad 1 (B (2*i)) + quad 1 (B (2*i+1)) < 2^64 := by
    have a := q4 (2*i) (by omega)
    have b := q4 (2*i+1) (by omega)
    omega
  simp only [fastScore]
  rw [h64,h32,q128,q64,lf_quad hb,addHalves_eq (by decide) q4,unitMask_eq,addHalves_eq (by decide) q8]
  apply pack_congr
  intro i hi
  simp only [cm, A, cutFns, two_even, two_odd, C16, countAdd_code]

end SyncFast

namespace SyncFast
open SyncLane SyncSimd OMA.S_oeis_a063108

def bitMask (m score j : ℕ) : ℕ := (((score >>> j) &&& m)*18446744073709551615)

lemma bitMask_spec {n j : ℕ} (hj : j<128) {z r : ℕ→ℕ}
    (hz : ∀i<n, z i<2^128) (hr : ∀i<n, r i<2^64) :
    pack 128 n r &&& bitMask (unitMask n) (pack 128 n z) j =
    pack 128 n (fun i => if (z i >>> j)%2=1 then r i else 0) := by
  rw [bitMask, unitMask_eq, pack_shift_mask (by decide) (by omega) hz, pack_mul,
       pack_and (by decide) (fun i hi => (hr i hi).trans (by decide))]
  · apply pack_congr
    intro i hi
    rw [Nat.and_one_is_mod]
    split
    next he => rw [he, one_mul, show 18446744073709551615=2^64-1 by decide, Nat.and_two_pow_sub_one_of_lt_two_pow (hr i hi)]
    next he =>
      have h2 := Nat.mod_lt (z i >>> j) (by decide : 0<2)
      rw [show (z i >>> j)%2=0 by omega]
      simp
  · intro i hi
    have hb : (z i >>> j) &&& 1 ≤ 1 := Nat.and_le_right
    omega
  · intro i hi
    exact (show 1<2^1 by decide).trans_le (Nat.pow_le_pow_right (by decide) (by omega))

def powers (m score off prime : ℕ) : ℕ → ℕ → ℕ
  | 0, r => r
  | j+1, r =>
    let u := powers m score off prime j r
    u + (u &&& bitMask m score (off+j))*(prime^(2^j)-1)

def expBits (z off k : ℕ) := (z >>> off) % (2^k)

lemma expBits_next (z off k : ℕ) :
    expBits z off (k+1) = expBits z off k + 2^k*((z >>> (off+k))%2) := by
  unfold expBits
  rw [Nat.mod_pow_succ, Nat.shiftRight_add, Nat.shiftRight_eq_div_pow (z >>> off)]

lemma powers_eq {n off prime k : ℕ} {z r : ℕ→ℕ} (hp : 0<prime) (hj : off+k≤128)
    (hz : ∀i<n, z i<2^128)
    (hb : ∀i<n, r i * prime^(expBits (z i) off k) < 2^64) :
    powers (unitMask n) (pack 128 n z) off prime k (pack 128 n r) =
    pack 128 n (fun i => r i*prime^(expBits (z i) off k)) := by
  induction k with
  | zero => simp only [powers, expBits, pow_zero, Nat.mod_one, Nat.mul_one]
  | succ k ih =>
    have hr (i) (hi : i<n) : r i * prime^(expBits (z i) off k)<2^64 := by
      have he : expBits (z i) off k ≤ expBits (z i) off (k+1) := by rw [expBits_next]; omega
      exact (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hp he)).trans_lt (hb i hi)
    rw [powers, ih (by omega) hr, bitMask_spec (by omega) hz hr, pack_mul, pack_add]
    apply pack_congr
    intro i hi
    rw [expBits_next, pow_add]
    split
    next hs =>
      rw [hs, Nat.mul_one]
      have pos : 0<prime^(2^k) := by positivity
      have h1 : prime^(2^k)-1+1 = prime^(2^k) := by omega
      rw [Nat.add_comm, ← Nat.mul_succ, Nat.succ_eq_add_one, h1, Nat.mul_assoc]
    next hs =>
      have hm := Nat.mod_lt (z i >>> (off+k)) (by decide : 0<2)
      rw [show (z i >>> (off+k))%2=0 by omega]
      simp

def rebuild (m z u : ℕ) : ℕ :=
  let a := powers m z 0 2 6 u
  let b := powers m z 6 3 6 a
  let c := powers m z 12 5 5 b
  powers m z 18 7 5 c

lemma count_read {a : Count} (h : Count.safe 16 a) :
    expBits a.code 0 6=a.e ∧ expBits a.code 6 6=a.f ∧
    expBits a.code 12 5=a.g ∧ expBits a.code 18 5=a.h ∧ a.code<2^128 := by
  obtain ⟨e,f,g,h⟩ := h
  simp only [expBits, Count.code, Nat.shiftRight_eq_div_pow]
  omega

lemma rebuild_eq {n : ℕ} {a : ℕ → Count} {r : ℕ→ℕ} (hs : ∀i<n, Count.safe 16 (a i))
    (hb : ∀i<n, r i*(a i).value < 2^64) :
    rebuild (unitMask n) (pack 128 n (fun i => (a i).code)) (pack 128 n r) =
    pack 128 n (fun i => r i*(a i).value) := by
  have z (i) (hi : i<n) := count_read (hs i hi)
  have hz (i) (hi : i<n) := (z i hi).2.2.2.2
  let va (i : ℕ) := r i * 2^(a i).e
  let vb (i : ℕ) := va i * 3^(a i).f
  let vc (i : ℕ) := vb i * 5^(a i).g
  have hD (i) (hi : i<n) : vc i * 7^(a i).h < 2^64 := by
    simpa only [vc,vb,va,Nat.mul_assoc, Count.value] using hb i hi
  have hC (i) (hi : i<n) : vc i < 2^64 := (Nat.le_mul_of_pos_right _ (by positivity)).trans_lt (hD i hi)
  have hB (i) (hi : i<n) : vb i < 2^64 := (Nat.le_mul_of_pos_right _ (by positivity)).trans_lt (hC i hi)
  have hA (i) (hi : i<n) : va i < 2^64 := (Nat.le_mul_of_pos_right _ (by positivity)).trans_lt (hB i hi)
  have A : powers (unitMask n) (pack 128 n (fun i => (a i).code)) 0 2 6 (pack 128 n r) = pack 128 n va := by
    rw [powers_eq (off:=0) (prime:=2) (k:=6) (r:=r) (by decide) (by decide) hz (fun i hi => by rw [(z i hi).1]; exact hA i hi)]
    exact pack_congr (fun i hi => by rw [(z i hi).1])
  have B : powers (unitMask n) (pack 128 n (fun i => (a i).code)) 6 3 6 (pack 128 n va) = pack 128 n vb := by
    rw [powers_eq (off:=6) (prime:=3) (k:=6) (r:=va) (by decide) (by decide) hz (fun i hi => by rw [(z i hi).2.1]; exact hB i hi)]
    exact pack_congr (fun i hi => by rw [(z i hi).2.1])
  have C : powers (unitMask n) (pack 128 n (fun i => (a i).code)) 12 5 5 (pack 128 n vb) = pack 128 n vc := by
    rw [powers_eq (off:=12) (prime:=5) (k:=5) (r:=vb) (by decide) (by decide) hz (fun i hi => by rw [(z i hi).2.2.1]; exact hC i hi)]
    exact pack_congr (fun i hi => by rw [(z i hi).2.2.1])
  rw [rebuild, A,B,C,powers_eq (off:=18) (prime:=7) (k:=5) (r:=vc) (by decide) (by decide) hz (fun i hi => by rw [(z i hi).2.2.2.1]; exact hD i hi)]
  apply pack_congr
  intro i hi
  rw [(z i hi).2.2.2.1]
  simp only [vc,vb,va,Count.value,Nat.mul_assoc]

end SyncFast

namespace SyncFast
open SyncLane SyncSimd OMA.S_oeis_a063108

def liveMask (m b x : ℕ) : ℕ :=
  (m - (((m*9223372036854775808 + x - b) >>> 63) &&& m)) * 18446744073709551615

lemma mask_live {n : ℕ} {r f g : ℕ→ℕ} (hr : ∀i<n, r i<2^64)
    (hf : ∀i<n, f i<2^62) (hg : ∀i<n, g i<2^61) :
    pack 128 n r &&& liveMask (unitMask n) (pack 128 n g) (pack 128 n f) =
    pack 128 n (fun i => if f i < g i then r i else 0) := by
  rw [liveMask, maskStop hf hg, pack_and (by decide) (fun i hi => (hr i hi).trans (by decide))]
  · apply pack_congr
    intro i hi
    split
    next h => rw [show 18446744073709551615=2^64-1 by decide, Nat.and_two_pow_sub_one_of_lt_two_pow (hr i hi)]
    next h => simp
  · intro i hi; split <;> decide

def suffixStep (m hp b x : ℕ) : ℕ :=
  let mask := liveMask m b x
  let score := fastScore m (x &&& mask)
  x + ((rebuild m score hp) &&& mask)

def localGate (p b x : ℕ) := if x < b then x+p*prodNonzeroDigits x else x

lemma localBound {p b x : ℕ} (hp : p ≤ 729) (hb : b<10^16) (hx : x<2^62) :
    localGate p b x < 2^62 := by
  unfold localGate
  split
  next h =>
    have H := SyncCross.prod_bound (h.trans hb)
    have hh := Nat.mul_le_mul hp H
    omega
  next h => exact hx

lemma suffixStep_eq {n : ℕ} {p b f : ℕ→ℕ} (hp : ∀i<n, p i ≤ 729)
    (hb : ∀i<n, b i<10^16) (hf : ∀i<n, f i<2^62) :
    suffixStep (unitMask n) (pack 128 n p) (pack 128 n b) (pack 128 n f) =
    pack 128 n (fun i => localGate (p i) (b i) (f i)) := by
  let live (i : ℕ) := if f i < b i then f i else 0
  have hb' (i) (hi : i<n) := (hb i hi).trans (by decide : 10^16<2^61)
  have hf' (i) (hi : i<n) := (hf i hi).trans (by decide : 2^62<2^64)
  have hL (i) (hi : i<n) : live i < 10^16 := by
    unfold live
    split
    next h => exact h.trans (hb i hi)
    next _ => decide
  have hm : pack 128 n f &&& liveMask (unitMask n) (pack 128 n b) (pack 128 n f) = pack 128 n live :=
    mask_live hf' hf hb'
  have hprod (i) (hi : i<n) : p i*(C16 (live i)).value < 2^64 := by
    rw [C16_value (hL i hi)]
    have H := Nat.mul_le_mul (hp i hi) (SyncCross.prod_bound (hL i hi))
    omega
  simp only [suffixStep]
  rw [hm, fastScore_eq hL, rebuild_eq (fun i hi => C16_safe (hL i hi)) hprod, mask_live hprod hf hb', pack_add]
  apply pack_congr
  intro i hi
  rw [C16_value (hL i hi)]
  by_cases h : f i<b i <;> simp [localGate,live,h]

def heads (m x : ℕ) := ((x*8307674973655724206) >>> 116) &&& (m*511)

lemma heads_eq {n : ℕ} {f : ℕ→ℕ} (hf : ∀i<n, f i<2^62) :
    heads (unitMask n) (pack 128 n f) = pack 128 n (fun i => f i/10000000000000000) := by
  rw [heads, unitMask_eq, pack_mul, pack_mul, pack_shift_mask (by decide) (by decide)]
  · apply pack_congr
    intro i hi
    have hx := hf i hi
    have hd := Nat.div_add_mod (f i) 10000000000000000
    have hm := Nat.mod_lt (f i) (show 0<10000000000000000 by decide)
    have q : (f i*8307674973655724206) / 2^116 = f i/10000000000000000 := by omega
    rw [Nat.shiftRight_eq_div_pow,q,one_mul,show 511=2^9-1 by decide,Nat.and_two_pow_sub_one_of_lt_two_pow (by omega)]
  · intro i hi; have := hf i hi; omega
  · intro i hi; decide

def fastUntil (n b t x : ℕ) : ℕ :=
  let m := unitMask n
  let h := heads m x
  if h = heads m b then
    let base := h*10000000000000000
    let p := simDigits m (m*2305843009213693951) 3 h m
    base + spin (suffixStep m p (b-base)) t (x-base)
  else marchUntil n b t x

lemma local_lift {q b : ℕ} (hb : b<10^16) (x : ℕ) :
    q*10000000000000000 + localGate (prodNonzeroDigits q) b x =
    gate (q*10000000000000000+b) (q*10000000000000000+x) := by
  by_cases h : x<b
  · simp only [localGate, if_pos h, gate, Nat.add_lt_add_iff_left, step]
    rw [show 10000000000000000=10^16 by decide, SyncCross.prod_join q (h.trans hb)]
    omega
  · simp [localGate,gate,h]

lemma local_iter {q b : ℕ} (hb : b<10^16) (x k : ℕ) :
    q*10000000000000000 + (localGate (prodNonzeroDigits q) b)^[k] x =
    (gate (q*10000000000000000+b))^[k] (q*10000000000000000+x) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply',←ih]
    exact local_lift hb _

lemma local_iter_lt {p b x : ℕ} (hp : p≤729) (hb : b<10^16) (hx : x<2^62) (k : ℕ) :
    (localGate p b)^[k] x < 2^62 := by
  induction k with
  | zero => exact hx
  | succ k ih => rw [Function.iterate_succ_apply']; exact localBound hp hb ih

lemma suffix_iter {n : ℕ} {p b f : ℕ→ℕ} (hp : ∀i<n, p i ≤ 729)
    (hb : ∀i<n, b i<10^16) (hf : ∀i<n, f i<2^62) (k : ℕ) :
    (suffixStep (unitMask n) (pack 128 n p) (pack 128 n b))^[k] (pack 128 n f) =
    pack 128 n (fun i => (localGate (p i) (b i))^[k] (f i)) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply',ih,suffixStep_eq hp hb (fun i hi => local_iter_lt (hp i hi) (hb i hi) (hf i hi) k)]
    simp only [Function.iterate_succ_apply']

lemma fastUntil_eq {n t : ℕ} {f g : ℕ→ℕ} (hf : ∀i<n, f i<2^62) (hg : ∀i<n, g i<2^61) :
    fastUntil n (pack 128 n g) t (pack 128 n f) =
    pack 128 n (fun i => (gate (g i))^[2^t] (f i)) := by
  let q (i : ℕ) := f i/10000000000000000
  let base (i : ℕ) := q i*10000000000000000
  let u (i : ℕ) := f i-base i
  let v (i : ℕ) := g i-base i
  let p (i : ℕ) := prodNonzeroDigits (q i)
  have hg' (i) (hi : i<n) := (hg i hi).trans (by decide : 2^61<2^62)
  have qf := heads_eq hf
  have qg := heads_eq hg'
  have hq (i) (hi : i<n) : q i<1000 := by unfold q; have := hf i hi; omega
  have hfu (i : ℕ) : base i≤f i := Nat.div_mul_le_self .. 
  have hu (i : ℕ) : u i < 10^16 := by
    have h := Nat.mod_lt (f i) (by decide : 0<10000000000000000)
    rw [Nat.mod_eq_sub_div_mul] at h
    simpa only [u,base,q,Nat.mul_comm,show 10^16=10000000000000000 by decide] using h
  simp only [fastUntil, qf,qg]
  split
  next he =>
    have hsame (i) (hi : i<n) : q i = g i / 10000000000000000 := by
      have h := congrArg (cell 128 i) he
      have hq' (j) (hj : j<n) : f j/10000000000000000 < 2^128 := (hq j hj).trans (by decide)
      have hg' (j) (hj : j<n) : g j/10000000000000000 < 2^128 := (Nat.div_le_self ..).trans_lt ((hg j hj).trans (by decide))
      simpa only [cell_pack hq', cell_pack hg', if_pos hi] using h
    have hgv (i) (hi : i<n) : base i ≤ g i := by
      unfold base; rw [hsame i hi]; exact Nat.div_mul_le_self .. 
    have hv (i) (hi : i<n) : v i < 10^16 := by
      have h := Nat.mod_lt (g i) (by decide : 0<10000000000000000)
      rw [Nat.mod_eq_sub_div_mul] at h
      simpa only [v,base,hsame i hi,Nat.mul_comm,show 10^16=10000000000000000 by decide] using h
    have hp (i) (hi : i<n) : p i≤729 := SyncCross.prod_bound (show q i < 10^3 from hq i hi)
    have hbase : pack 128 n q * 10000000000000000 = pack 128 n base := pack_mul .. 
    have hsim : simDigits (unitMask n) (unitMask n * 2305843009213693951) 3 (pack 128 n q) (unitMask n) = pack 128 n p := by
      conv_lhs => arg 5; rw [unitMask_eq]
      rw [simDigits_eq (fun i hi => (hq i hi).trans (by decide)) (fun i hi => by decide)]
      apply pack_congr
      intro i hi
      rw [one_mul,raw_eq (show q i<10^3 from hq i hi)]
    change pack 128 n q * 10000000000000000 + spin (suffixStep (unitMask n) _ _) t _ = _
    rw [hbase,hsim,pack_sub hgv,pack_sub (fun i _ => hfu i),spin_eq]
    rw [suffix_iter hp hv (fun i _ => (hu i).trans (by decide)),pack_add]
    apply pack_congr
    intro i hi
    have H := local_iter (q:=q i) (hv i hi) (u i) (2^t)
    have bg : base i+v i=g i := Nat.add_sub_of_le (hgv i hi)
    have bx : base i+u i=f i := Nat.add_sub_of_le (hfu i)
    change base i + (localGate (p i) (v i))^[2^t] (u i) = (gate (base i+v i))^[2^t] (base i+u i) at H
    rwa [bg,bx] at H
  next hn => exact marchUntil_eq hf hg

lemma fastReach {n t a b : ℕ} (hf : laneBounds n 62 a = true) (hg : laneBounds n 61 b = true)
    {i : ℕ} (hi : i<n) :
    ∃ k, step^[k] (cell 128 i a) = cell 128 i (fastUntil n b t a) := by
  obtain ⟨ha, hfa⟩ := bounds_of_laneBounds hf (by decide)
  obtain ⟨hb, hgb⟩ := bounds_of_laneBounds hg (by decide)
  have eqn := fastUntil_eq (t:=t) hfa hgb
  rw [repack (by decide) ha, repack (by decide) hb] at eqn
  have h := congrArg (cell 128 i) eqn
  have hh (j) (hj : j<n) := (gate_iter_bound (hgb j hj) (hfa j hj) (2^t)).trans (by decide : 2^62 < 2^128)
  simp only [cell_pack hh, if_pos hi] at h
  rw [h]
  exact gate_reach (cell 128 i b) (cell 128 i a) (2^t)

def fastExact (n t a b : ℕ) : Bool :=
  laneBounds n 62 a && laneBounds n 61 b && (fastUntil n b t a == b)

lemma exactReach {n t a b : ℕ} (h : fastExact n t a b = true) {i : ℕ} (hi : i<n) :
    ∃ k, step^[k] (cell 128 i a) = cell 128 i b := by
  simp only [fastExact,Bool.and_eq_true,beq_iff_eq] at h
  simpa only [h.2] using fastReach (t:=t) h.1.1 h.1.2 hi

end SyncFast


namespace SyncStack
open SyncSimd SyncFast SyncLane OMA.S_oeis_a063108

abbrev Row := ℕ × ℕ × ℕ

def link (n a b : ℕ) : ℕ := a % 2^(128*n) + 2^(128*n)*b

lemma low_cell {n i : ℕ} (hi : i<n) (x : ℕ) :
    cell 128 i (x % 2^(128*n)) = cell 128 i x := by
  obtain ⟨k,e⟩ := Nat.exists_eq_add_of_le (show i+1 ≤ n by omega)
  subst n
  unfold cell
  rw [show 128*(i+1+k) = 128*i + 128*(k+1) by omega,pow_add, Nat.mod_mul_right_div_self,
    Nat.mul_succ,pow_add, Nat.mod_mul_left_mod]

lemma link_low {n i : ℕ} (hi : i<n) (a b : ℕ) :
    cell 128 i (link n a b) = cell 128 i a := by
  have h := low_cell hi (link n a b)
  rw [show link n a b % 2^(128*n) = a % 2^(128*n) by simp [link],low_cell hi] at h
  exact h.symm

lemma link_high (n i a b : ℕ) : cell 128 (n+i) (link n a b) = cell 128 i b := by
  have pos : 0<2^(128*n) := by positivity
  have h : link n a b / 2^(128*n) = b := by
    simp [link, Nat.add_mul_div_left _ _ pos, Nat.div_eq_of_lt (Nat.mod_lt a pos)]
  simp only [cell,Nat.mul_add,pow_add, ←Nat.div_div_eq_div_mul,h]

def stack : List Row → Row
  | [] => (0,0,0)
  | r::rs =>
    let (n,a,b) := stack rs
    (r.1+n,link r.1 r.2.1 a,link r.1 r.2.2 b)

lemma fields_link {rs : List Row} {r : Row} (hr : r∈rs) {i : ℕ} (hi : i<r.1) :
    ∃ j < (stack rs).1, cell 128 j (stack rs).2.1 = cell 128 i r.2.1 ∧
      cell 128 j (stack rs).2.2 = cell 128 i r.2.2 := by
  induction rs with
  | nil => simp at hr
  | cons a ts ih =>
    rcases h : stack ts with ⟨n,x,y⟩
    simp only [stack,h]
    rcases List.mem_cons.mp hr with rfl | ht
    · exact ⟨i,by omega,link_low hi _ _,link_low hi _ _⟩
    · obtain ⟨j,hj,hx,hy⟩ := ih ht
      rw [h] at hj hx hy
      exact ⟨a.1+j,by simpa only [Nat.add_lt_add_iff_left] using hj,
        (link_high ..).trans hx, (link_high ..).trans hy⟩

def certify (d : ℕ) (rs : List Row) : Bool :=
  let (n,a,b) := stack rs
  fastExact n d a b

lemma covered {d : ℕ} {rs : List Row} (ok : certify d rs = true) {r : Row} (hr : r∈rs) {i : ℕ} (hi : i<r.1) :
    ∃ k, step^[k] (cell 128 i r.2.1) = cell 128 i r.2.2 := by
  obtain ⟨j,hj,hx,hy⟩ := fields_link hr hi
  change fastExact (stack rs).1 d (stack rs).2.1 (stack rs).2.2 = true at ok
  simpa only [hx,hy] using exactReach ok hj

end SyncStack


namespace SyncStage
def chunks {α : Type} (size : ℕ) : ℕ → List α → List (List α)
  | 0, _ => []
  | k+1, xs => if xs.isEmpty then [] else xs.take size :: chunks size k (xs.drop size)

end SyncStage


namespace SyncHints
def cut : Nat := 10000000000
def bands : List Nat := [1, 2, 4, 8, 16, 32, 64, 128, 256, 512, 1024, 2048, 4096, 8192, 16384, 32768, 65536, 131072, 262144, 524288, 1048576, 2097152, 4194304, 8388608, 16777216, 33554432, 67108864, 134217728, 268435456, 536870912, 1073741824, 2147483648, 4294967296, 8589934592, 10000000000]
def landmarkWords : List Nat := [
0x6e91909aac27ed6aaac3555e4a77f93f315ad391faaa7e228c7b95ffbb6db6d42,
0x1ca2fdba2db7275a28091489a1750dbcb08cc08d56413d764e5a3ddb74746bd4680431dbc242,
0x709209411b9376ca4f5217f647a8bfd90358530fc19c6646c8c5b5963b0c2e3b1a2246ebeb42eb3fc2,
0x1bd16e554a36d5151832006560e645cf20e597311b8b9f362b51dcf2c672d34ee88908f1b59e5413728922f488c2,
0x6a09b2d0e99a7810c5a3cae39361af4547c9f98dcaa8a74865d56e496c2332526a36a2956364202,
0x716f56d6e3615b555c6ea6edea6b601ae80d60ae0d98431c016019f3da394022a65e1e5aaa063a90711298b0a452c97402,
0x1ddd3fab32619ca67979c20a4b10bbca75e56eb7389a51fae5290bdacca53159cc439299e46e43,
0x747c0841013961b21a66e24c79504f0a67e1b264915915791bdf123d3f2a6463508d0c0977a6422526eb39c3624472ab5ac3,
0x1adf773ebc37482b6aeb7aabe7ed55674acac99bddfec24d7d201d1940e44b0f99303541e976011fe1a54408936716969c8c21c3,
0x48b95595215f2b4c93e95cacb20fd476f2c9de659ca89f646f134bd2cb49a9021a456bcbbf5e737b6e43,
0x1719c390ea18c3d29651c8b9589441ed9d44c69939cdc6da4aec8c9d47486a117aebe0d98c5643d79c8799e14c64c68e49d336759326ad5d7c4,
0x732c21cf46115168a986c8b9d30fbd2116e592c7e2b65a82ad14e6b2ded6bde37b1cb001728032c8ea000426b00df03e730c2,
0x1e0d9346657a1551c3915d689f750596e9569d60cecd0ba3c4475d0d29243eb2e65ac6953235388a5125fdfcd71d7d4883,
0x1909a2784ad96a3ad4eb09b180fb91e0742d63f8f2570a8c21b724d7f262b0d53635faf12a9faca1a1228afd421cd9ac559820e19e7c44e1e1762cc8c4,
0x1d24a5b5eaecde9af4b5e4ad1ccb49223aaca42af6b747bbae76504bb61ac007a4a6ec19a800219e11c11812853091e3c81045003,
0x6b04d1c14412473494bada04293db7894b9ac557a434e416c53249935c12db294312d773a52dfd1a4134f34c3,
0x147973fee51230b8e7b99ee906346e8b4507afa9d2ef23bd37a0f43d7d2f11614f5c929c6d3225755304eff1c46c3,
0x1d2fcf72f72e8d21e60c99a6637d5af559c9457e69febbd62ee61d4d333925d0d29baa1449eb69611af5fa479e2257844,
0x1a540f3775072294b4aa452761557ebccce9c70a3943c0508a9262d3791111249e7ef786892fcb996e5d5bd80c7bed77b57c7a2d177ad438b9445,
0x5436544aa584ac6392b044d7e827329924c713a55337a94dbda9f9dcbd492d46d061cd533a4814930d562354f4a7cf6a1fb928adb14880da5ad14cd7e3f24fdbddfc5,
0x55bfc693455437670ccaabdd66714ab3d0411a55325cd0efd52ed461b451ebda49532000ce1002b3001280f44701c819e1cc80911c09e043,
0x759c62ec7d3ce68f1c21f440e00816d011e74225f256e9268355f5cc17a95ac1057d6d9f10f3aa2553956f42,
0x646c429163c5b9220cbcb95254031951076ed90f6236543857694066eb52a9d72ca9d69a38c84aa98cbf4f7d62fa9a6a889ca4ca2a5614444,
0x4c119e4f6675728d20dbdd1b36d28d8fa13211bb2f76aabd1a6b3e9d142a46b2976b76d136b22d2b23a9ae2953248ad0c841d0044b3efefb15b1b12a220fff368105246,
0x1c6b876ea3a6ab2e934865ca7a75af45ab29b1267950b8dab240036f002c317040501731c1df026438611c285d1199c8a0b443466120c8328454884317185293ee423cc7cef405,
0x49846bb0e689161263d2a1420c73cd9568bda4cb7fbad495f47fd26273f95526f5beb7f1ce514f389ea3b8a1bcb1ad4c4,
0x70addcf773f7b12b3b60cde582465deb28a476666938a5d8a395f442d4f08d520c455d49972366a22c266533388b39f519ece1344,
0x1101b889a7e40ca4a8d35790d47132b0aa1d6644c3220f2beee6ee7fa8ea1a149065f068b9f29929fb8f4c3a53d363a499f9407eff3d13c82bfa845,
0x1ad0b2e2323316ed56094070ed32ccecc83c885873b97104c6c634d272143c8dacb9d3366ba29c84f65fbd35fed35761c9a2755321a9ac484db502769c7985,
0x1d83534c5e8bcf555925537bcb257faa0bc4b4f6d0e85fa8c395883a7bb42d1c132c8108f056089045cc948146c6857d856e4140a8c13842abd7d2d0d73d591a7e6aff05,
0x1e6630e2214a892d90a645ce400e40f51453b6144d196b867d894f1989c3189b90873970e4876d7abd217c8b6a1d7ee39b27889c62d733d94d76b3e2fe7625d61ae6693522bde8ada227296249a89c14887,
0x49ac1bd73256bcbbc969b52968710c52fec26509be4d2ac61eeccbd1ec945620502a000490954071a20035d0091f206fb002e700119400db9003598021a80162c01c983,
0x1b5fb7fd957516356b2c8f04b59d20d11a64a116643bcb9fbfb34e5ebf5ba1747022428f7ae9333b8e7d7659e92358904,
0x71421e05f627e527113667037e6358f7761fa95a16346a449584949f2ba742ad3c75ab54ec73926e9c2cd4b39e5b152dccaf8b44,
0x48f4bcc9f7102c9a68cac2dda32988a41950a72c90d071924442f34df6086105e226d9fba5a1ceb547852ca2606799db8b76fda7acd44,
0x1b31a93d71ed9d6c98d09d43862d2bd448d9efbbda129ba9c8e579a1f0c4c5ff1797c3d42d4a5749bc4a3787661d6e0f22169464ebb751eccf943ac5,
0x1ed2aba2746821a9d2cd27f63189112364ee63b44e30ad121ba10c94471715316448dd1c4fd6a261f8c0daf9315f3b446ab4881a0884991284fb21c9531886a1c5,
0x7464f95d1081b27074a44d145b5224102eec5dd8a50542774839ac5bc03079d87affdda0b5c6744302a08d5fd4dd3a7dc59ed1c8c6729f7522aff8c0a39084a9c5,
0x141584e8359934355bc152c88834b6d16761cda280b3fbbabc8a97181e1a567b352473193933433897d9df5d201a2492b36882f0641627ca8f3e5316564b23189be45de2637a3331d5e45e247,
0x1da58d49d0250bae0625730866ca3b6a0e54e208c9bdb1ea4c88d12cb3c989c71f1c88dd972e38cd90926790721881487683d5ca1f9693ebddbe08dab476d6aa64ca3ea45b336207d9d6385c8b39aef3b643815c9415dc8,
0x1849443ba2b2162b7a1f3fc3a61a56660aa2922636823a260f1222cace2642a2956e40022a6803cb80292076887458719b1855587a2c1db8874759224b285f5e76a05c45dc8b03e4858da215e59e3d1fb065199937ad587,
0x1c543cc7888d78f9270d50245d364402ac742441463c2408de190583a545278f118203787a2058f63195d1aa8aa54f65655516fd6f386cff8b34d0b29e1590a196c8985,
0x19e03e4e061b0f4d81a4101c0e07456043c507d49064df24d6630d17970ca682389336cf4024f479f3c5dbf227a3893bcf9561941a8f3175aefc27d709bf562ffb8f03ab48ad125727b7a0bb5cb57c698b246f4948d8eb9a7dc88,
0x1578639912720c75ad0ab990d14f39d0bb2953de6aa7f9204bfbca78b5ef293b9348a79c526cc56a99d7c0006c32400314597c007d81d1e003ce00d5b00a476003e6045040151e200084,
0x1a5e7a56a2c560a047aca02761309bb6886cba231d7f25e21d7e9359db951a9d9b4b810eb29484a6aa54a5c13916f1a2cd6d6623d77644,
0x680a2306668b062946ec2a385b1d1ea81b79557c7e5ef59a7b3fa504c86a110269e52a8c8ad939e13253de39d5069b956cd0cf626f232240ac4,
0x7690fde9171a0a3846769aa07f2af427d97bbb509a6da6d7154f1016b7cdc56e5c481081084721b4a4107b0414beaa420d26ead1604cf7693e5a683d61cec31fc659fa86,
0x548ed32fd0c175212e5ce12fab04a918af782d9b6ef8672e69a27b643629a10238a29ccc6f056aed15f497a16067d16e4510f6cb2b86e7b1444a4c68ad8d106d2254298e6d0ed268ff7a2f3e65a4a958eec8548,
0x110fae8aa8903de7084c78085a9e060458436bd81f0902fc3027443834cfe7224f61b7645bbeba5248408c028e837ae100bd921619c8db3185db530ec8b49b2933bad9b0665bef2549211f78801223508baccb739c6b5e5864cc0d919e114a88b69492c720e2cf0d834e0f9a64ce554a,
0x776d32639217363a432206a50856eace9201094e7cb96698158b055eb4b6e1075957cc2976e348ba9154dfb9326b5919d1b2df7e7b80004c7dc00244,
0x1eb5a4198a135865a032a77639a8bec97546118c5dd152e4b5c9e2a8846135522e6056d0f0a93880c2a58e543009c84905eb2cee98b838f5ee48915705,
0x674ac3d4bf488b5e27a623297304d7be4b3cba2342163725a409d9790a514cfc39dfb9b509153a4d23b21a8acacc787311f8c2169346496774efa698ba531a933005,
0x15198d7916cfe24140cdd8e49dc627e28c0d83ff86c38c1ea34e4297120eda9429455c26ab284160e72922a229a929a9702cb4a24d08d97214911ae45d485be4307e31d564a946,
0x1efa6b05a8d70e9bd0b7d605c722729212c8c15c7bb488738cd3562e99d17105a26d5a5f149892099bc5707a5089dad860de3cfee0b0f0baf4226df70c4b58e6293b61343fe2278949e5884d3e87,
0x189bbc5afb68084e507420554966b51dfc0811c34ce5425c1d315af1c0d911b37c294044a9424f9b580d9b24461d600f01fb75d61ae7c8bc576af7c1ddf3414c5ff47b48dd47df891053629bf1d68f6f33f57d5584aa07,
0x6e2243b7d40ba249cf45f2374803603595fb433bef6d00705e3069cc4902917b0306f5024cbce8e6dd11296261c83f4fe5b4efd6388399d64f573e4cf1b2149ae3f86d820451ac3346d04b59d55f95bf5fc1986ff4c3b4c8237be20ad4b249,
0x6f4e192956e4a5609d702a8025892f964dc33ab04258c5afe7331977c8b2967421355aa719ae21935d3dca372f7b2f386d3e27e5899f7731568f62092d83419a31f98983fc58b4c8a59ca8f6a7a31b2469973f7e634c88098c6dcb2713c965c6b4380964cb7b41ba462228b,
0x7e2b6171ed6e3bb6bc65911c5db4dd2259a12b20b432f5f267226461e9e175a73f22a6a6aaaa222d23648b8000dac20108880b8e80d8f803d1c05a87806f3e00f3b40079590001650041580c6b819dac0101a061119d080a6b01fb1bfc74960104c8055de98bc7,
0x682d4d6d259697052c83e8692013846a2a7117c48f5784ac60b5f599ece954e849307fbb8c6c4eb2f08761d5a9ad9b66fab9cef2d307c927b4d1cd592333774d3a9a46,
0x1b683c16c352a39f995856095676714998f2c759f662770f11e3cddab34492c85eb6c8ec1611db315dfedcc92c64cf5b5bd17915ae4faeae117cd51308ed24072aa46,
0x1a849b89805314d2defa212c4327e2d31d5ae36b2a4e56b7a5ce2f9f3c2c0315ada60986ffa6f539e0959fd464652c2e418c02c272d108bf3fa13e556cf3f72b40e2fecead06,
0x141a2f378da01524b3d4788be9a4c8d28e8a4e61ec2523ef02b3ce5a97b8ae20d5844aa6a3c8d1713cca6b071ebd434a86c7f20fb674c45b6514f30d224b9bb805a73fb71681a586,
0x6b7a8307983298a84c84497988504d47929868db6b0d82055f9fde108de1b7523928d285df9076524cf986cd97a899b52d5dea2893ca082ad78a9337a8d19dd075b934822d4006,
0x12364cf410b8cc8dab24515c9a5d18856a40495b668a8e41bd88325b0244ab551c3b14cd3a166abee2422639b67db2a22e68748b02d0447163eaa76ad6ddab1f2d7c135d709adcd9223407,
0x111efc1474868882d024090c894fb9899883100de6db67175250120cc4b4056d8f3894e224db205376668c513e7415c322c99bd8b02674ef60c7a938a958c612cf534d77bd3754a9928928c985e87,
0x12609da4f420bf5948e262d865a4f0882d12290523b92553c6dfb6bafc7e7f1f89c9d27e766c19408a113e9ca11cfde7f17fb6a48b5f979d5cc899365c51dfb5d62356711997579dce8f3364313c7,
0x6c7cd7c964ec14b48186025c684237544f29654be7d0a223065a65389d629bbde0ddc14fb9374246576aacd2758676a248c4a8f10a43f7d4866cdf3691fa3819fe2d221abed1f1840462711f939b55947,
0x745121082e99fd3ca46359530cbd50c99328cc3552b946fcf854d14d00cb6f76e6a749d06c570b6deaaf8d244bccfb6589338097d3cb974e05db8212c65313942d3a192ced3cc6ebb2852849f59132de39eaa88,
0x162029ad322055bfd97e3e371b9e77280a6295a8ceb74666ce3a27c13a7304844b6484708f8e8a271dfac75230a579e50c994cafc278fa84bd38e3318613fe90eb5bacad13be9a221625b0b1342698de10817f6289788,
0x73221fc17b858108dbccb095e2e4e0d1b6d537ed7f3227caf130824e40306f488a693c5d63095346fb44a5e4f4b070dc853c23e498bbaf55905f142d65432349be3cfcb4e0359c063d51160ded1898f8494891a448b88,
0x52f10d3a3a7b7ca35a32efddbf89718a2c86ef54f681298ab2d10d37de4e5ed2cacbb0fe7d08fae42a203f25b66246832a54bdabc4556b1899c535231c97ca7a55383e02a5d521861842d04d0bca5fd5d95b72c242104708,
0x1a2bafd6178409f2ebdc931e6d15d7ad107af4c0b5c157c2b98541851bd38dfb5a92e95ac5a8090d161a0e46f13c23a2b0f43a858a22650e18606231a37b5115602716a8e316542922f0b085fe01621f34ef2f09a8d1692d5508,
0x49ecd2a87b77b5d98d47b1318fbaba850605b32d7a88df246f275b98db15d9d810a6d96968464f6eac05e8b48a498e9f74bd47f70122510d2652539522db23aa9c54afb734a8bfe20cf90d2c601d5e67cf833cb7f8494beb484fc3bf2c5c109,
0x1a0a1b0eb17b1292fa2d0c313ec402f4e042d9283f9e0731f64aa123966491769eeb6633904ae27b4861e918a532cff0e52a144a4bf8f09ecc81fa308c395b2d6402cc5e651374a3daa2b224a93b9869640b43ce0e57c79eb599294240f65cd4d0b81d628e7a49c0c0a,
0x1f0ef5a00e799b2c9a03024eb96198ffca59b52f157d632d3458a8b4b6601308420c68abfccc3356e1b16b7fda8aedaa740c709356eb31eb4eeadad202400ce8a5153d0d9d6b602c87fae92e83c219a0c4fb3848c1e969a32c33eb6d85d204249a74aea262dfa63f351b6cb4e6c4430fcc62f109d6a60c,
0x721d7d21dc6796bde4938344a34ed10e5a19bf1cb932270d072e150f4a310cada5324a55705c2f2f37d22cbd7df84172e7a0a7099b2541c6c573547e011c0000545c01a3fcc0074ac0796401208a002e00c00521c012a10168f803cf801956019c7,
0x1d08ad2705dfc65b21b1edaa3d2349ee527c953fa93e5212ab7da55ff68f851ef9a7621d788b890f4b2322da43a86232d8749266820fad23e5caa9a63d233c37a17ba9b2093d422b47,
0x705b7cd68c9fd5f672645aaa39da8a884b2f22099f9090c47a2a8ab0ac1dac82b61cff195962134c3480098d1326dca72c41f626ea149edb9a1242c4545efa8416e14d22895efc14d555597fb7c7,
0x123951ad501c466f645d3689a49482b0b13cd0962810827edbfb51e4b6f6b25982e7eab594ca4d4937256e0dd9297b8611c111924878bd6fad4b65c8ac6f495be36dde19b2c74aeea27c328028a247,
0x1e340c9df76a536e2624e75a39fb5020947b30d35f543a530c84f47dd1d26de588b4543e892d66c29146f12da35e88320777a0c4decf53c5e6b7a418339193f8d17ac7c9729d16f5069d3499cd7c87,
0x1f3a72b27630d6f9663510c3f2fa777d23f122e2515693ef5a3903acab0ecdb3748d6b483a8e99aea42ed5d673178424aad964a570442b3fa0537e1125f18994a9f01ce6888bdb24b32f016bf0c66dd9b08,
0x715e6b9225cd635eb57445fcf5263e649d2193e915c144ee86d6223444318f7b6111b1e57b4d3bc6a58c0567e54f46d858be73967ad8153257ef1fd848fd71c355e65bea5793bd53fbb16a412390dd887,
0x78a34166232e73d9de59279120676f88649a843120e9132ed0ec97715efe6f43f3b5873dcdf6b4574c85e054175a8098c38b474a2877e75673b54d0817bf8a73aba31c409f4679a136ca3ad2366cf5e34687,
0x1907039a30b4414e7c1a5c9cb2bab521aed3d74bc84d09145573abdc7ecb23441b97e3ce0611d5f4010df12278bdd11d36d76bd3e770e82b1fa0a86e535e397d62bc4d8108396da9e53eaca57c915e50599fd54f31332389,
0x71d9e68101c0d9ad575d860c386bff43907ef681c4573017c092817663da5bc81c96f55c1e626b783a02d3cabc60e538ab5082b5018efc7710111d600d2f8f9169fd5a04e4871196be60e3fe6fe49430c044089260a92c1939107,
0x71ac89aa23dd4338ffac638b58ac8e317b3f332da20c47ea2eb19e5ac3954543168d03f3fa0fd7b3da651610691376a8eb54ce65af2f3022af7251dd4053de3e3aafb27f6ed43ec64c78a257c7359368caf7046dfcd4f94049,
0x190a3fcd68d744c8bc20a62341764fb10f45099ec6a8f3f2de29fa831df02b7cb0cf614eb24300928adacba93bc32bf3b53c1e258a76492715b9388f8b7b3634547e205d34fb4cdb1a2498c90da3918f24e42b02549112e48f09,
0x1230d466c871cf7c62c49611a31c21933488391ac0c650920116288b4a6449dc5c4df9f9b268e2f46ca833762d54f7375f95e0b15048864ca6d9b0e5e825b3c5a4fcd547d0d10522b33584da786f67ffb2996163d86b27f16c09e544bba49,
0x739e294442d6e1848eb6a127dcc4808bfe1e702bf6c044085af4f8c1ad2efa21261b5b94d745bd5e2f941c05309101f91c58855746c47a0d93138b0ee53555b332b98b2bb8125d8ceca0d044dc84ac535dbb919270b3c92c15222d993a570e16609,
0x7a3cbcf94200fc4db876133add9792276dea60c338f879deb58ad9b7fe40462262ea306603f2e261d8a239f3367d78d673cab8c364726b93086552691247e85c803650be4b10f9ab6e3109855b1bf9e0e48fa654892fbb5d0916e0f227a09f53e8b16440435ca,
0x1fbcb070b057edaa1b25c9bf99aa6d70d639065e3dca0db9c86e4daf0b7546298530220e9304a2e4f13e41d49fceb08ef69c51c9bc6e0f7309c7e644c12684681928576b39bd341dcc230895083698f621157678e258024b970997532b6e037968990cba308eb8b280a,
0x1f039fe7913e42f4e5a8b39508af17b39ae9cf52da3d0b725e0b73501fc0e22afca9b9e8c00608733a0de9f413310a07d11c0e5a4978e0f97ffc86a87daabf088b5810de299526b8e8d187e7c18838848205db279532b648b78ad2ef2a5cc74d7b27260ce63d451cf0dbbcd838a,
0x1c24610ee6e2283f5f23deef29923b45a149e8e38aa6b43b5bb68fa679af9f8acba939f0f999279ba04d0d1e710f1a912ac6d6c1570e56f1052336080d5e794d17d846d6abdd5d1552509e43f2e08c3c7182fc64e37408844b0e1bb80aa96f9015602399ee0765f58985636f7c0cfa6f9f9440b,
0x1a5209f0293853759bf41936f389e7684b3ad838d68caef40e7f599923c97ea5c124f8e737a365c836ecd9e5b3800093f420007839005a0e601602834d08128ac02a53d2411f982eaf40113b00f1469260d8040160d00d604020c80f9008d03f0781c98ff9ed2406c64124681342032540c9d205c16609,
0x720cbbbd0709cc48c7e2d343e136d24bb41dfda33d3079488be3a8bee21c4d0743e6f0d0ccf89a541cef8b7b9e0f6ac420be149a39a1a365ed7c419ad0ccc8431427da84b86523f7d2bc7ae07,
0x6cf0bd14751ad3b7ecc5dc98f4852bd22a2f10d0b71b409c7dd331efb5ff9b201c0bcb48bfe460b959026c4719bef1db5c3faad42948fe6ef79a2cb3856aa1f61bb0322725f5d6e108b120d6a73ee817488,
0x709ede5195eed82b6f675256bf5bda430a92251c47b9e21822ca9ac4187125693419d1464996dd26c00837e381d1e51d3998c06b56bd5ee024acb4a53ae20230f90947e6be3eb583472b544e1e6eab5023ed248,
0x18630e116c9d6faa563dc18967689c675b620e47083e669274f10965bdcca693d6b6768f736f4bd4c84dd4743122e6af6a6bb3c8c13b924f9a50d90088915c9ba72575433c829faa4c87d3e1f516bbe62afbaab508,
0x507b02991810e7e4db19b50fbd61c2794d86a5c223e252bda122f0a520cbbd4fd84c3e3edb495482d9a3e26fcab939c90f20a21776b17508dd52a8a3c1162694e59d7e0404a67318aa82f975a46ba2f3088a4a333c61cbe08,
0x77d989adc6274715c871462bf709af595d092875b59c14b914a1f51681f2d5185efce16634bd26c655c447d0510b56e33e42becc888ad752c504d26364de6bc67295a292203299b253431a56d906bceae7b6239bc9619d62ac59189,
0x532f295b9b4b5964a77e72ac9f4425224599b664cb141532b828c8c43bd3339f325b721b1d3231f626ab5f9880723ec452541539386252feba0e173248678b908ef91b316c3923c9b64755adcb38c5f14b7aa369e6f2b0f5783e0151d5f49,
0x1e7b5c422387848e3497e0900bc00ab5e646b4a69adff9f72fbdb8754ee9ff2da5ecc6027260f22497179ba4d9b2ee5db6dacabe5a52b444c599d233ffdafba8c8631d6369b4a0be69391c882e2c794a9f33d5caaca12543f6a93f2d34553fc9bb66e98b8a,
0x1407d9925243a36f76bb7ce2d132b901913d126941135774d4d7c4e15cac97c734bd4f5b47e23fb1d8feb4bceae7b50d062769b6cdb266ced1fd0ef286fc26538a2473e846be42807e62d9d17f39b5f13b3d68311da3ca21618d2b6d5d36918a02934b2467d30264c24bf413c45fc4c,
0x77c831ed8647f241ddb6ba063448383d5c026519de2cc54869438a758db6ed765feb5ffd8b210e9ff474814eb67a2dd1595052f90c8ef0a6ade7364c2b24f6cc72eaa2d1fd3a23d5df5ce3c058147e038e1320599123e78a223849d4f94da59306c4dc4a5321935a3eeebee81bf7334c5bb6954f88adae8d,
0x152da937d60e47830acc101e536d88574aed2bcbe3b8e47f2f81dea252587512039ba14790aaba5b39e98502fe83727906a1a470e7c86bb19b9e05440003ce63002ed1b80049b3b001455b80211ec00511400f8ac047c9402d51a00786f00ada100475816a20bc858011d706d3c2fc8,
0x66fccab6a2b5eb71a2ecfa42103ed3c341a0fb1a266e295045b3183e4ac65cc85c9d787372799a5ea559fdfd166d72965db9aed4777a46debcea46fba35db2a09b60b08bc16ffff1be0507a7c9473c8,
0x55b47d10e25d90865138258b075cd46136e45fc841926fdda483de6bf6a32d5bd34daa6dadd5cda1fc6ada90e7b2fd2c15eb97828b7bf8a50949ba69cc3309137674205cff239e4d29d444a10e47,
0x1a4921d6599be7ba8f64a2aadeb714a1d8ed89a30b23446157e38bf85917d9918c351dd848c58d187b7a91675aec5c2a082e8a2937d78a0b285911880c5b67974de44cbd97dda10c7f8ae5c876799cc6,
0x147b53a36de7e5cdc1229c2d24c94ce39b7aaf59a7bdcd571c248397068ac9901531a6ccd46ff577c0d41ed74f1589f7979483187df290b4d1ec37e5d4453c749157c25adbd945770a4e32aa14823197d46cd88,
0x1afd34842898454d0c51f5dba6382cbee159f23c2c42beaafc87707549abb55378e45b57ce62d625627c2c6a729db8d5dc26c716d59a092253695d1490057e7aa610a523e3c7aca664c917e7c529ed38143d107e8308,
0x121bc6e1aa5d26def91a8ba23630339628cbc76d54d5225e66aee4d07ccd480c4149be467e258c42d92804503f0e4a95390d130a02a0ea0a8c7553060c9e68e57f4d2c4c4acb2acbf392a2cd0bb6cc970cf278407a067688,
0x18790ae87b4a4f655d68bae45cd16bceca4ccb05185fc8f68c5ec5998c638584a169d92e38f82827966ddde58f7fec07d1dc3f1789bdebf76c014550efc1a06e30eb3043fab81338c3897e929493bb7579c8a255f86d0b64f9289,
0x1a2981fc59952d1787b8018a25ae279077cbda04d7c94c6bcdabd82c840ee1336fa95376a737d205be5dcd53745cd50c95d13c772d8801bcf16552142741d04d5a318d6924fa01f5a69d6e586401bf490048fc4cc38200f1d56daaf227c9,
0x1db13c107f8d5830888ad0c1f18dc91844ed02f698e51e423479fd42b61a6d4c464a5b065f072037867bbbf52d2786086359e38c852796ed0a145d798eb198220dc33d5c7c0e13da632f199d8358ed384cf5c081f98da44ece2f08,
0x75619eed07a74046cc8e94d6c1bc496a3da13fc253bd836262639826d75703381502ec87e52a57c965d02bb20ce395a046c14348d3c7e4c9d8c5f1258f3d880f416ba3684c946b24c693f1609bc1904b22ea8d969e05494630320d04d83de649,
0x52d303b24a0b750c3e54fa0b7c2ce3a3daadb249a8f9d590bf22690e52778bb13e6cfe06442d0d9dd3331a5e715cf87f78612d30bc6b37afe419b20a211b3b57577854e280744e2bf7235e108cf602f40cf72185d7632283b25780695ed1c0bd54a,
0x1e9bf7219c6649dc82552503ffb7d706c46eb3890e1220aae5a6a90ab5c835553692aa4dc93c6f702471bbf3590a9177e112a0a9b424336d9d38c72650907d4cd40c56c42bc1bc6be2b5f6cc46a48b8e6561d92c5e40897cf14028457535e303f7b2cd0a,
0x1e02563b8f55d7b956b597191545034e425ef45acd48708351d39f6951cebe67d234b6a772a647c77381e219bb3ee39d3a420878e33d84ac2d65c8915cc482f173cad2365b69ae55950f1a4db69cd94754a185303daf97c9856b0f9bd50efc967f00a8725709,
0x4913a63b0e1125c1a29a63e97c88acacc4509080d18e4628e614852550d2afce826dad76a96a19c9d4571305dd2c46da7e5bb6d7ed8c48ec4b694c926934a7a8dfe72acb3e5105eced5d996d586c5a221b116bc3990ee23cc4351756b4d421e324eaad1f39f74d8ba70b,
0x1ced79e2050ed8db4940e11c7502e8534c9402f283bc1e3109cd4712e17ddd280626f954d926b5f08b1adc94bde699bb4e1f8db12e3c8f4b0a4925451a6a8706c8352157f6b9955c9aa4f8110222834c12cfb07c96290a67cb4deb631e74ef3b19a8c512a68aa0a,
0x1f54b02911621296d58ff4974af51c45503799e04e4a4e19097212c20b723c622f7cf2b3965b574805d0f16449c7c468eea7a19a24c892f3f64a9ed82f9f0fb6166d98a385fe4bfb9acd14eaa5068ca6090ee40f1c3b1fb8378e46ea66d62358c1397824ef6ed9d1c65be168b,
0x7bfb9879aa284bb922d6308086208a37d4ca79cf145bcd556a7a9bcde98746e8a9b0a90bc47d3c4b65ee31d2a2c95decb2883c74db4cd85db2891fec62d220749b039abc839a97dcac873a25b7b12ec8c640f26a7e2884c5825108e4c1bb3358e9aa711e66b7a256b38348dee168b,
0x1d03818fed4c31137f00389d74ea324db3f99c9bba11b300c0fd174b2031057947b3a32f1129c529c124a751a04980d1fc803274cc03655d838299a23190cdacfe11264aa265d857ada6148bfaad061ae209cf5acd03ed446b7503079b7f86a320d21bd229bfffa69d6382c98f19e58c08f3a168b,
0x6095dbbf4f2b2e75318a4d792997144c00da293135ae1025414ca2ec02326cfd7c9197843a8686a0d2e6044ab8d3342ebfc26be82492deb7fd2244f99796455ccaa9eccda217c99360f822e2240e55975cc336d4936903d329e4e89d53f523524bc7be2ca1b6a67d85b4c2901b9b920c1737d263492a7e24528c4d,
0x4c1af6cd6714227c9b33be05b52c92333fd5d8b7eaecca9913a7e57f090bb863ec34d54ed1b93c4d67b0be0d3e2180bb39d41e968b3090846439ce66417ba726a00e89d58ae0471af9ee5c1e6e80d5e221a396b029f964accd292d245d6e7d7edc4e22452ce34f96262eb25544280a59d75da49643cc5f0e2cfe120f904f3219f5997559131a4e,
0x6041820a028862e03681d200a809e038802a0b5833620688d2054809201b811a10e84720758472012a6380010911c011bf4589f576be0df8b1ba59200dcd91449c06ad4e06fc1a81bc1303e6984b88d07cf89146dcb0478b69f0182f941adc914f6749bc26c8e0511c920806d447460cd9b0e41300d94b2c71840ddc370451f1fb51c047fd08c871ffb916d657edaa60d,
0x73446511a4b94c69ee79c78fdffdcb8586a7a8c06db358abf604659a63c181adc6d3ca6517fa3aae257893135664d09ba068e2a7886a2891e389398be3c9cb08426bacf6a30489d2b48e193be07,
0x56def918e784952bc5bb915b133f67dca8196f26a77182d7a09a2bd698e6d7e84815bc452f8d88cf210d149dd4d8958494a8617cc6343964b78a7e19b251a0cd914da50491b8973ed1a76010d58eb524b95a223d648,
0x1e2e81274386e190229b26fbc5b4a814ca1209924927bbb9672d5235444b44409ca638efe186f7054ee215025d4c4b5f3593c9f3360ab46a88a872ce3f2d87b0e57d823908132691d36b2cff91764e4004b050b5468b33222049,
0x754315898ac3a1ecb2355f9660447421343a41ca8277b4bffe0d70a78b528235b12678493274544c91cc455dee6afdc1a84b0a31d1e818e30414bc445dad1834c4bcb060535899e8d5a434c9ca60a4bcd0094098d57724558f54c0615d6dc9,
0x63bf1aed48a23d13249586301c39b65d42d99e44980945d875c0bc11e82acd0ab9e75401fa57e95f59fef1e57458cc88b3c0fbc21440111b854a82a1fc3b68c069922e335d986598c5e516372130ffe229b1982960e99b82696d048295b49,
0x1a349046324bce4bcc8984f9dcdde9a8888470112347269b72e676fea00c45918f018ffc255145923b704321740ca33b8d55295185a3ae582636af1b95253f76d4e51ed18e4f1322213b126c0315bece4f4e2213a9c51c3d309d5159a662b2e6126a116fe888a,
0x1a29d057360941504926fc406b101c0164d5024b844253ad680904740c73592a55c270110555c4f02b51ff53d0bbe8d2d5da8d7171652b859433c3fe5935d5cb52f89d54ffc97e1ff9e9fd751df478e72795f9ef513044fcf1ecc9e57f601702ea8dcd7dab9278f053c0b,
0x1c592020f009f71f4a8e3f74cb105c5ef98c9d28ddf570f333bdc2b7a9641714be34171c7531d83c04a88a53b842b36a544255fb449a96094498dad135a8084966accdef13b7fd53168de0895d174929c8ae25110fbef6748dd4155acd1143a33f99fd4b9f15602e9627589c5466db2b0b,
0x1c34ec272b0d48e99582eb20fe28610c19f0f921d157d29b13492a359c2cbad983dbcbf381bf69fdf737ba2e46c483bdabbd2906fe6327876f1bf478d47f4d735384d8b39c6c390eee09e5169dd740af4f3eaaa73fcee6c9d4e4bc701d39c49ea8db4c75a01f7144b24ed296da6414702ab055354aecc,
0x520179ba4a18c0c583f208fe71a86ac12c113d328004395d90ff6141d2159954aa2f0898e22233844a76163d0d69e05655128a28470fc769d9bbde3438c8e114121d979adf6724daf25095073fffcfdde3b43f2a69220d2d7ccfddb7d578c96f7adb920d1e384c64b0cc2399e53cf5967c4951b015a3d2e373242d109510f6750d,
0x7b662266271bade218225a0aa37b29373e28a9b625b87a5a5345aa394ba7fcbcb46b5ca9481b4cea6aac8ace2a971fbddea77833c0007424415265a002ae5c0689c7010829c00ff0501b5af81183c406f9785f8cc1f001401a8a6972500645303c661005abf03ac4c0e4ca800af8e04a071050047bc002370678581e406008114105f4e52419299eeae0620b,
0x70bf6a9b8c17604094adb55ea413bd982eda22a4cda6f8b7d38cbff2307490fd21d94d968e5b0e6f30929191d8a98b54a3d199ad250fed841df75abb8a16d3673b401037d9c9a0cf840e098bcfb22d30dd2cb0b59cf5c78f256521c7e4f62389,
0x1c60cd69d48395cc448cae8f382d42ecc2da95ae24e16db72827831daa7db1ed824470e200d5c91dbadc4cd7dfbe7bc20245183cd9b08d31a34c978a0459f986eb450486353eaa79fb24de20f62dcec91af098a9a1918ce638b44df696ac76b09,
0x15b2f13d0f230ec9680ae368a185b7a24ff6dbdd74feaf7d509538dec506f42f4c3fc7beb5a0a6c0109d546f560b11c548271387b2a64bc726408a65f866e5545b6f4e4b30085eba0b6fd501c4aaef099e128866278d0ad9272a35604ab6eeb2cd2d3221a88a,
0x1245b0916772df0f3a44477e614dae60d35e9c82420809c662b6f34b90090177e54cea57a223a84670ccc0888f54830e0879e124b5c5a693713d1a8093cc5a920b86575136957b1294ab586c48808a5b1649e8a3badbc3359826908ae42a61010b597b52db9ca,
0x708c97985a4127f7aa4e5a60822df4b57ea9fd60f34a499c86569437ff0912d49424f3fb8ceb7345851f5e116afbd8aaea414eee1845e3bd35e32d624219a4533443d4cccd16584c5662284291713ce8d62f02bd7eb1bca8bd5501c9c56f403d892d86132078a,
0x1df2f6de0f7f28d2a97edaf4e21f08932fe2e04c416f9fd622711728ed560f260adc8f5eded2a266bd2ea209013f38883cd28b1c3811d8fad89ac25a1ca374ba6027531459dbf28b5f377a08b708ad23ccb7b49af43687e698964b0fa85951a8daa383541b0f5c740b,
0x12650b2df31628a80f99cd98bea56afd9d4f630ac2652dc9b5425f15c86b3d0715c8729b6792ef57b5096b09e72b572404401586b369f99e58911089527925e56f7fef180bb80170480b9fe446797939162969baa5b1aff8614f4b4c9557e5813680085ba22b6d7cf8f568b,
0x1f2aa05fad0e2d751561179f18a6131400c363534219de62408b806d1851afb041cf208ecd4bde1d455170edfc4d0a0de75d9205006e1454b5a7dd866783127d16a779052946c869b914f6b682be71d78bb1f0684d8755cce1d19d88588ac2925a6de538380a444888048d66754a,
0x525fc4ad6b266ed91ef4ceae80a36952b99c29ad90d43f843d1228ce0e9251584e4bf30a6e9395b5a1977dd43614c9e6cf692a14afd9d231170fd0af4493591992c38e2651a2a6d56c151541ee399807d545b52526f42bc8566c3fedc1ad0b1139e79b5c08cd89db482475c05450b,
0x5992b35ec6077b597ae3b121c32bf687173ada77b5f1b1e206142c501f81f5496ecf446200f78692a56e7cd9cb8367c0fc5b5ca84c78acceafb4b3ef5e4ed8c2492699219deea15d0faf78e73a0222051ceea19d0a6c8f12ecb5b245aa8271a9439e2195b7d813876ecd0f086b91486dd88c,
0x5252eed4b8a3294747a212f1986599e57c8fb89155d1670f5aef4833d44615729a89163f6c173f5e97f6ed351b6cec9db1246d6dfad9e24f2dcb5e2c630968532bdb6ac47629e8c3ee87512e505eb73b8b14adc78fbd080f2c8dc6bc915d1cdcfce3f3212b40e0589c75f0a25feac86de2fbd28c,
0x1cd9e58e1353c44e1c8d2519764e6bf5384d88162a4766487fc09a66245f9c5df586b40a040d133d4dcb49add7c2cf59cc26babe78ab02e4b2a7238a93086ee9404f115dd298916c2f7a97c0dd15465faf7910ebb0e701881288ad3321305895e7061aee031217fd536604302ca0a80adcfba68c,
0x189f52869b435efcb1b221f02c67cd17150dbf1a1e8a19141262977d24784008492b49e891e7541e84b1ac1228b45090ff7355a0820c9d132f63eb4e6f88fa4208bc787eaead25fac0d945f4ca97287054ed69dcda3907d4fd0cfb0ec733ec48ef5c4bea1e65a49ec78325e72f69af4cec141127c438c,
0x5752328c3fb14c0546eede3042aad09af41f4f07a9111e7ba568b8a9e12772f9a9a36bf1abb023b726b2a046a8c980c6a34cec74ce36d39c74b8d0bad016587635e31dd7bd74088b31563b6c5c1e933300d4f1383eb196e8554acd793eb179277493582a481b12bb6048c194818f18754e552c41144a0cadecbc5e4d,
0x49381588a59cca9cab69304186009b418923826ab27afd1a6e43f42c757e6a78148fbf2cfeef98c2705126c31c39910c498f21edad5c8bad1b5c413cae2123852c2acaaef254f3e5fd3d98f74e253bb88ede36ac2fa58426bb58f91c2c9021de570ee228ed43ec852abb141b1232a7a8863332494bc51ee702eff40b5dcd,
0x48f41404d578cd6648de3242530a448a6e315bfd701438ac4eec4aca0df32d5f49e0b478f327b3b20dd5e33125b77dcd4fd955b5f6cd7c3a5450b806f142518d1625c8072e5f056ea3067b8871090359b264633055c0cd41d340b3a1b450942a8321bcf08a41d29ed78717b46a7bea1237229c2db49a32d2a8649512cd190f3a940d,
0x4605d56fbd5600a5b36d89476389a1473db2d5d8759c0e6913f4280fdda190449b18796b963577a55961f1e1bb30fa81cbac9ebb58c737548211cc93fd425933ab8c1a7d78e513f1aa392e466f8aa5f92cd4183aa430ea36e44057260aadd9d614f9ee29630a48c64d6b0ea11f748889254c6b5c0de7653282c4fdc24d18fe7f6a18365c4da09a2921ce,
0x4c7d6e60a66c0098855f9ea3171e6d6a214abb5649f41c6a7a40aeace883f48306677220bc950763a7ed58028623da4ab521871b32b5d766da6a2b0321b21072da4778e92a313255eaf3a1bc4657059f879f2ca616b4e1be352e27a9f703988d3ad95f22763145a4ebfd7ea9ee61c7136731d7d922c82ed11c83cbf8e85757e300b72bf2318b5804938cd89a33e14df8458843464250,
0x74296a68824eae17b85e56ab32e8806ee397bf60907451ea133ea80decdf8b5804894c3c124ecb1e1812ee831ca52f01c5a93547e221712cdefd65e55315c951438a35ac0002ea3aa800e764a500033a25004f3173001391170092667570580b1671007ec305bd7700e7e0c0bd2c603fb454023f0a1658aa39b404dcac30ac61b5d780f796c00dcf180d5d1412e4483570c,
0x593ca609731473bf24c6bd2cfa3ca4e80d0dff584b485e0c77c2c9526c30e5b13022dfa316c8f703f3b0c7b928f70234d0c184dea796641cc4c119757e618421c29749b6c8048e86f3d522f26cf2c7f63f8c2116db86d52fef514266aa883557e4989,
0x11103e7e73d95cbc9e3d37d5b9c45c038b59f096ceddb22fd86392a8b7ef0c436d6f6766615611428893f59e895edfb946b23920354a5c02369209f196948d1c15a8aa12214291cf74da6e42d8aff937181326a68484c2ce7240103f59ee6a91ef7cef70fca,
0x69ea5225eb98ef98c44a5a43938c4e425c8f7d0eefa9a44dbd078cba55fa01323b0a7aa8c6f35a0747bfb65ada055f205e0f63d4dda32f9486b555cf1748f96ae65312ccd9b969cc9e2b0d5bfc8a44b1d42a45897ebbbb8df728dc49ad702bc741bc34ff534ca,
0x166a9b695f4a766b4707bbeb5cd9056d297a402e95f3242d39ac6260cb2f968630dc811534e22bf76af212718a77ab28ee2c92f602cc765cec21a4753a0676667bdbc7b4a1c5a200eb0ac5ab086a41a1b863fbcefa622833838329cd31512dc8afa7276a8b0ae24228a,
0x4831fffb5e24dbf0142fcaf53ee2346ceed91d4e451a60d49e4e4069db776207772f3d44697c66429b4835f2bcddb95c4644b3e463f7a506da6a517777d27fdf2f06a9298c79af23769ddbe1e3949af1a3cf28d5e0cf8346364b148551e23ca75f74bcb75898194a48b,
0x15e1c82a6725958efe70a6aafb694c3a99d34548cc4e3f461a15b5bc302537b4705085b60e825bfe49899b989b188a54f09fed20a604aaa94d349f8eec1f3de13097b97abd1fa64ccbdebcf9ec102f532c0897ad226f3d46485191f9b0f5ba10c1d3cca4f6cd0a72416879cc18b,
0x1a7fbde5f9ea53fe25b98b5d1b5911628023ecfb69f8c7dd71bab8618b2797dc67db73c32286b8b525120c900ae9c30ac336833e5e8ed2230c2f3e41bb0eabf88d1f464ef0205731ce674a9cf852c114b17059e89b93dca7c4024924f7fc43166d77f2961304f64547f4ca8dacb,
0x6c0d88dacb911b713535123a71689d3c2d0b8ab65962cbd3cf2dd6f2910e6c8a5882579a1e55c5565df8445b60c842ac5dbdc63d48b720f908cb2511244b5409f3559e09dd68665a2872c3c834ac705254c85acb0182a763947ad4e3b9a1e2ba37ab360cf338c8b95e2a2105917ef2690b,
0x67d098711155cc0c23cbed23b545b88bd14c664c6c2374b4210bc8009c6bab883937a95fccc06e21209f26778611eea5b21c86d78d66eb505e517f300769a5f009d9d633ab49b6ec771000e3eedb5101bb2f18d0444d034dbe15158b8a3c1c48e6c30ec8f881bd6831feb73a5dbef7b713a34b,
0x4c7be08317ef96328a32eb98bbf230a804e97f2e2aadfd4b4a7466cd0785b2fa90ac61b88e0fdaf708ce754f189e2a72269e47614fc0331c5b88dec6ea282197b104f2824fedb1161452e926dd5ea3871ca9f5989ac22aa6997157b21df723238893e182bb25e89315492479d4cbec00cfa348c4024c,
0x1f2626add766c90eb966b684610533a85de40a8a159a99ec93e9a051b8641bc50cce3ca54466c1f59d146d369bffb91d5117da52166656af8595e9eef8e9ab173bc6c29c4843c759e02bd4cb6e96c4cdcebbc982d51b59803460fd0462aaaa4cc9911109878c2f3d28e20dc3394b95bec9deb98745a4ca51a918c,
0x5445cedda11376a334472d5352f98a9ac85402a7ce86a373b91688c1fbd819091a7bb99b768093a08c0887116f4fa77ef48ea2d04284aa3dcc810787487a2bd8e22918e2ca1061a9b4444cbb9fe7dd4df11e64653fcac35918dd9fb1a641ed8f95428c900ff4b9eb54fff1e6c4c68a8f4e678414dd9347b354f3c24c,
0x1cd5980668be59e8b147c06e90a79d763e4a6d8902540f61a0b8e125095b3e4e246e7b4c1495b20d284e887d59c93b00435f8b108576cd588f53c0dba60a8e550a533562029e46a203a7de980e9a6ef3206f860b487e5300cec9ac5c93f55a4f4d362ae2fcfe664ca6d4743facbce38d026055d434d17fccfad88c,
0x1f9d48681c7c347b8e8f32f4f491e87d3e2d0966fb3c83671515cf6fa8ee4283100eb5a359ba7b674625821c9977e10b31de60fc20f3d51d141c9635998b2cfe5905142b38c8146ac2249f8a385f2e62a0ef67d9e4c86d1ab0890c43af8bf6905cdad5a7160eeb02d95a7cedad97b9e496db4bff5326b7fad5cdbcecbd0e84d,
0x18e1152f2e92b4ae41d56762dfa2ec4fd29319d40611145241f506d0481235c7fefa5a5f1b811243c20f5b4cc176ea64efcb64a651b5f1c2ed25a91ab173b4451348ae0641d686746ace21e5be83848bca46ac8d6a8296836673488bb0ac606cfbc11c3d2d4f1f3376de31c47bd46ac31bdae2dd4d9955e60099bff56b4d,
0x1ce15502160c3cc0e1f356098c3a38cec1a591ab0957570529ae6a891131e32da52b89e9791ab19a4d84c915eb886d65e191ab17bbb7dfcd5826813ae6a11773562ba366403212276246acfd294651e7628c87410bdeff4a8a44c3babf6ee3390941623122d239b0ffe950363c3539bfef4a9dee405af8b530eb40cd58a4a610ca0d,
0x744dd4f0b409084847a7924a7df1c8286578934cd5adafddde9b7bf9cc7b55dc41fbc9ae0aa97fcc74da4884e62914ded37c693be47b474989d5046b8bc4822329449624f0273d5c3f5a1abc29384ea7aca64a365559d337cc006d004ed3b3997cd5d2c86c7edd5b691c15b4c622018c5730ece6f26abbfea475911b4782c3638d5d48816848f726a63ac79b66529a8283b147d290,
0x654f8189266a69a87262eaa96783e0ddffa843e9cfe3f52cbccec27f95765c1a63874eeb70b5c00879b3a506f400f2b682355ee78198330696a492c2dce8a1c88f66b600012bea2c00e2d3ac0011e4a00077409729500210037006f736403e4044b5f3cf114047496808b33055b540d4d020723e701643b80d2fc588282344a8094c786335b03548981bc7a81d35d4044c442ea4c,
0x1a935037d9241216600b8c8d1fe26546354eb12e7e2d114e188ad09b64b565371086792ca89b3745a22480fb1e6120ad63fa456fb50fe5c7338d6949fa84130cf1198bfe088f9f36443dee0121025e8230b7aa9aaf11be296650c0d1fc43be86fcb905776082ebe0dc451d88a0557124743c66e4b,
0x447537ca5f2c19c001164424aa4c1a2a9e39c74d7d48c1c9596b9436ef1b64a3409c0823e0945444c6bded8210f28ffe5e52c021e31fd5f88cdc45f930e026f02009bc514d549a3f998c87ac2705d5c33235dc8292ac61c8689f806e201de2d877bd92e449abb62a2511b93903d1ac041c02dd49a3b68c656efc0bcceb6899f910d6cd,
0x18bf487d08913801ba45490cf87f08b3c87e38e5391fbf6c20002e93ca002a01b004669d044a2713a70c5fd647b86203e5442146640e662c0419a49a3912e348237fc78c8e381b7fa90997a89794c5d1441e51c06a395f47131f1055bc881c3be6700e97d7a40d1e99bc31c817d8306b984e63c8e83eb38649c17b86e7db0f607794429bda754e18f5703c43d7314dae5996ec060e734d5b4f,
0x53ffd7b9151a104422e412a3067583e1241104ae485044dbf600e6ad160dd4b347e9fc9246bb83ff8ab260df75094862194b33dad5bb8faf74181ba32162c8d802f85223a5a8eacce32eeb2480952552ccb5aaeb506f550cc0a3c058b6cad9c8d615429f0f274a43a6bb13e06e280b,
0x7784c8588fea94c892728224711fb9926f9225e5773f57830bcdf2619f26457f2b7f2147b784feffd02439f91126b1c63c293256f160b3bd2eb42ab74ae5993bcc176faf3dee096580a3a48e93629094652f9343a3ddd94eaf478d908af588053dfc48508d4c9894a093f7bc23e9f73794c,
0x53e990b9b73df06cc912164da2f65fe515eb37c58d7dc5d6915b301bcab34670d8feb1e480e38c7e6fd21f6dd7ac84c517042c47c0259b3f820e139a1ca95ae3e630451f37816b29d687ca0250ccb1d8e4893bd83d98020e104c82934fef49c0e371c10da9840b5b6a15f69e227697af90446f77c720c5b59f0c,
0x15d18c7ff80251c42ae688059438a62b4e81412f46e6689444e0887d6e528930270eca2610e61843b9a6f5a2d0a6983835abc33c867974a29ed54425b4892110df8d142f1ba4457c28d2c93d03efbbd7f29243b2d8b069ae453453053654459725489c4a2425d67d9a01b6064d885d816a76cc3869db9caa94af4c4d201bf5d4d,
0x1c01f4870c08d5b5880b4493e57c31c60909161710dc40e8aa5e04519589a5dabc44af6a7b9199880c68edcc6245325a6cfb4a77766c746f1821e1a691351b290b7b2b8c28c0ead2984fbdd9bea691517ea11bcd02451d50a846370dbb995368c79f52663c683746e410e213e6ba8f5db65662821d82f9f139a0289f1786b6c75a89c33e3b006ce,
0x1d06fc9d43dfd48aea88c4f5335f559af5afbd43319bb834b29c284467688009d212e913e672631b4f62b1d87a2d0a294134ccfe595584120d520fee12a87c89302ba050357a72e39d143844dff75175dcd48566944df5b26e43064ba56677c171b018ec30b3376f3cae810ecd476ed73cb62813d0b92475ad2f6545b148865333dd097685e6abad43c078ded97484f,
0x191448c2e8e318009907a8f85800984a78f828d5c819e851886b8830a8ae880648065f18500009f2deb00216ae203286ae072913f013637702798513083e0e039e1b81043b9c0604f1f31265d9029ccf0769e9e60e9129604a461c48b1a1fe49e0515629f348155f60ea2f07a8848caa0965881a39e03641c580ee0bfea4aed222acb4cf6566861d77a62eceef5260f211cc2715825a42f40481295e35a8c7e8cc4f,
0x6e672cadf6b2af76653be7a392382bf53d5e821f0d0d153b95f3275206f97f68c259779722269162e895802b6a5c63c9f353b62023fe525f260cbd1d90e81b88621b052f312e5ff1aa9f367ec56b4c650c415a97d42162503f1b5e3e327a78d899b632318e666e46228c3d4206cb,
0x15633a51e5bf27e0804da9399017dccfb38e393b86b4040b440268bd3d3112250095767009da39294b9a5b957298eb301064fc6ed9079908137a330b7634ee3fc9635cccddd4794411ca03c43a0369df49f47009e955882879b009fcbc0272af009462338ac25d1decbac0259869ca7de90e964c,
0x1f9448386c33140c699c48a4064c1d465354f54329006b033b0af51b9c2b329a9a1e129216433aa213e6956806ff85624d20094a8ada59480b44529b0a7068f69bad786e01ba24c32f790a92d7c542fcc35c302d2d7526e29ac2506254fcd45c6f3806f33e2009a7fcc2689308b46f910f73994160148f2020802739ccd,
0x1112282bcf842521bea0a73989969e0095faae131f7312c4c25af6f384bcde00de38f92e0d71c04651cc6c52938ca8d0d8890421e44f918a95350e26a369a97a9df892acb134e870ebca487d500250549006e9f1794846526a9b3b7112a30ab43f76d641380bb9255869e515745c4842d0024843bcf6f413ec009d1d670d09f6f5b6d0bbf979ce,
0x1e0c38a38cb62e9a62030614fb414ec40b1d890e00df0212a04d662435ca94f56a8037bbe3e549bc9409a086261f7c7401bc5ddb085ec125410e20059ca4b0c78e4e0a2d8013a402c139e4590c13a0cb62a94274ac9cc02a027480137527108e3fb49a7df3af88f67dfc682bafb0a909b278ab9697eeab9c2004f258d408f697a35e4aa2ebfb40b1adc84dc24458e,
0x547107f25723042fbbadd66d8c38951c522edcbb68926b29cbcffb96ce5bda4555fca460f1244c2240625a6af4e8e7533a0f6ef51b001b9a91737c3d9333d3e6e9f4de22e98c3884619bd53ef47fc83164822ed597e2846a519d1773940a304564cc9844006ed1ecbd216021d001bff18e099764b7a0e78004b381958f8cb8fe5967262f97b4f51d425e833d51e4e00368f6e10,
0x1f065a9c840f85712e0ae3213d54260f137c737bc9181539c32aa7016e9feaa58580027f17fcd9a6d8b5c5ed16619ef2812294be0946a760aa86959aa555d9d5f4e7076733eba07afb6e821e3b4324158557eecd3f5f25cd9a429df8043a001bd5f0a300942a5b65c1923a9ab5d366e0ad8a175cc2a80025587bd73c3200099dc77698308017e5c2d0c62360009b4ed759fba1b493cb12fe49973bb91,
0x48e0fa3851b27a0c8ca4849361c212b6ab7ea20be64c331408048773a05aff9f2a38a2fd0036a98eb1c9408989c23fa20094e33735584eaa16ecfbc97c4dac530d111521eb7acef477a65a2fcb934d9eaa151590138fc721b71e5fe4843637829b35e4dd02a107615040b2eef28c8a0e188c9c63d60ae2b4dc936781a1204f3be1ab2e9449f1959efbd4e99c7f3cc2d9464cee76b24e4e7efafcfc908473fbcb09ad4691b7dbff75292,
0x1c3cae27de12974f50fe70fced483809492875e77560ecaa615b3e02857b5be21ec2c454936d49416a628decd327b4db64ae53977605c5c5fe79dcbf8ef9afd34dd9262a7ee17b0c3c2ebb156f889492ce1ba9f338b14f2ab9242d93cd63b02f132b174dfd72c71d1e5b2300000f3c09f800338619a001187bdc800145e1e80044c38a00250cc,
0x4c65ff2b9574267e1ed010ddf59978e98d8a7d9c1cb5d213bf1efc0954574273111cbb2f4548e58cb656da2402b6eba8d778d6bb8a7b9888d8ee2c9c6644b026aa518e6b599a951ad3546936b23811013887248350368bf5a36c81523cacfdf38bf3bfd98f57cb40da20a12aa09a434bda7be2466cac096a911c323ab810d,
0x6ee3b09efc07d2c0093c6e4fcbea24ecd8e347834a90712f5fbe47807114964919490281186aa76bd8df0e5a2301bec7d476787c281d84e04a9dee004c05a41b6e8ebb3e436fba672e9a8c2e7d86dccc851e44e42e758966ca427559213564bde5726b32071cbe540006f6c25f819a6b394f8ca351957b6849074d13cda3f713b64dd1a4e,
0x70cc6039d358cd892bc770488ec55458849ad041f612b1acaf504b24d039c1f03191bdaa578fd5521730c9e526cd43b6d341d204d574668644c54a8da8879a83e05dbdaebb50faf1bf701c4021905b6ac10a1d449b3239493b6e5a4c96fd8ab3c2b4d808c115274928d3dc72d9e804dd7ad08e5580890b2e347188aac29a878e591878e,
0x1213d4a321fa344478a40d79626504c4007f46aa99555e764de1097b64699c7d4b20c365df1a8232d6c41059300513ff4da4c6dc92ddb25576765b30fa481ac461a96eb20229107b21233f039a9965723037337f225eb8faef826573cc4da93dc83e136c9a7e4919be365391c41d669ed91f34d4fe985f9a1a2d3e2e98c8df24f14128f0c4b7a0a68e,
0x148272f4f9394db99b5b58c4015760a4382f5e836bf04157c8dc5ed96a54853786e41b2365aecde1672612a3903768c20f17e82654f0e23ea9df4c68f914492ac79642748dcfc96b3425e748a6ecd8d335f15028c401ba3ab390d9963dedb2edb5f47d471bb400888314ad8c734ac6de29a2e81b77ee9fd2271d1a67c20de79714838da70e69ab25180e,
0x5c4fada2d65e33964095553a4c29ab3ef565820b57b0f5a797d9644cffbe0225815ddafdb239e10782257fce1b027d84da2dadcff0a49424a703b6b289d59c3ad5e866aefa9b79ec2abf3756e81c6031a8816f34f730a5c997005abc31ac527073963e1192e630e2e9014f682f719fe1e2c8955033a22a09a2e836305512c7d46a1f168a8992d60f20e,
0x691ce2042b0aeeb86b48711b10cadba53388d1ba80f449d26a2a565ae08d915c20a4a20cc63de1afa40e1d3041dec5a3f7d60210f125ceeeecd6a77271a916195d38a8ebe978bb0cd7726c2321cab86f1527734e6d22367758ce9849b63bbaa2d75312cc7e56a5248ca53e92d0e32739ca0ab69913e6923bd1aa8706aa4ca912ccb34758d488f318c352e8d04e,
0x6bb6facc3e89152cd18b5dd04e95198c15fd2c95e5c4f83d426cf352550b10728bbf4a94aa292a0954c8b7e1aaf94730c01a6d51934ec4ce64faacd26a4d3d7b7b4d02cd0f3c607895439797452eb04e7464ccca55bb3d45238b50250881771c58b2ea531126b9dad4ceca3390f752337c2375eabbfd5fda581faba32288d696533165cf02346571ed90905cedf84317f110,
0x50fbc96e2e18aae9d9cbd9083470da1b771b04ec4c41c91a484b90f4c269f68703424cc69db5d8632048d59c4426dd4a04e6b817355650c5a0f4ea2b60835ee563489a74810db5b1868a01cc20c581ffdb156b0e31829f75fa61c910460552bb256178bc346ac1747e4f5f7385638a287bf90de3c6aa5d2e7508139b8878a84facdb3332271ee02251fb090b0f226623f08f14f,
0x19e5052760816e3439bbdec28a9aa8d2b27e648d162985492a05681cc2288d285a5599edb25763b7720445dbe5c82371797a168a6ac22e9d60279ab9cf662f749e7b3236f52f082033c0de452d516149eb4e5e4560665cd9912d1906369541aafd6a658ac705a42b750827e9029ce88054f1d63b7143c36f408c9714c1998f1ada0f535e52d7980f2dc6f9bd20e4a29b49562652390,
0x1580aec9715407b788d0ee34ae8716055cc9f477551798aea06eaff72529b65251cca1fa7b9ab1ec335d8c5cba5b0d55412401708014266f8cf34e415344676572894e43452650d20b2dab73055693fbcb879226b097031bba5c15a2223fee448b48e6f793a5da10252566635d5645ab79f83c665bc281d1757f1913b2a6d679d36969ff212b6afc0a6d45fddda7f941c9356bddc6e71cb511,
0x1986bd8d57db4ffaa455acadb1cb52d200a3dd38b073a685add8ea05f9096958264d42eb07ce3c0f14a1325b2e721006c4199f512e3fbcffbf5c5ccfe43b44a9aee728a40ef8f318103e6a0597d21ce4ad410d1091a43e8ec31a12787b011adfc2d12463fb3227fa4fade6232235800304371d5d036c857d268d32f4054664a8c26b94dba20302769e65450a82b4d6ba6c5ebe4f43162494d7e050,
0x70ed72eaf2a1b75ead4cc953fad30db1fb3bb8bf4ea2aa69f56fca8a5e349515aabf295ecd1c8383552d24b73e6208d776e9f61024b6b5ab4bb7ad63810c644538698b8132ebead08bd2398a7552e17203e30356eff0fcc1c3f931eba1e7b16550197539f15f70d56e4298ad1aeeb7e37dca426373bbbd7cc556ee39c166acb7214d07a917e4addd593b93a4f32e3a375e2c14e325e9e22f852b8df922b52,
0x1c00e1a5afc42a8af275ad029d71fbec8ba0f65314e6927100fede90a336778ecb39ef24fc679f1c76382f0d1571660d59f662e30f4d136033b5312f2a558e0684947ea6fcd86e4434194e1d341fefc75d864c20ec2d8f7b44d6155416ad550c98e66cf135e99924c2fc97068c5fedceb3d7e32a13a7a6248085c1645d1b41dcca337f310b36029a59b16c515f9d71bd4424a7498a0654824bc5cc8b8374d1,
0x1db4642186ecc93e6a6d492e81041a64c31e4b7c8ac7687b301f288a05c3ae4387a9769649b70391cc4145c014e56797b79c7899ed3482de31fb122683b89e84e4bc33d6dfb183c373394bbbcfe66ee948c1a1d1d4caaf973657a42778a9bd9d4760c8050c1ee2c54caab6360c1f43da6a2e950c2d8aa852f0873ce012984922bb625c9f65badc5a3df4db0155c2bec4ab60d7d15267e901016034dfd227a97e7134b4bc11,
0x187273d07834d42577c141040a1e0e82fdc042b0311e753636712b0c32c4c35cf98cb041cd22f394d652ebeb1727f5a45b946f0c5519d4e2ab61e33b45690de0403f3860819de321958c14f86a2ab96e632ff2c380df9f220dc22c5f4aa89bca1fcf1a50845dc171cc1940cd03a118811ee9c41f7a9ba510fc7b431dc516e45f152b6e80cf3e09022258b5226a0fbba58700ec90bc7d273ff4d7ce49bdd7fe89ec10036bad2af92fbc8a047b7ed8a6e65b54ffd93c91fd4b12dd4,
0x4f81e121a40b7458824280480ef7518282389142a429f8e455011ac4405a92eb480da1e84a00141875c1aba7c60ef20cc2a330a5a826b2f6b084f9b3d1a915120ab49b5b0dfa134619709d27e26bf4084e2b4ccadf84a40c6abfc2b2988d1c4c8f694a7e50845e781db5801a88212884180800e08276481c1380bb9806988010f8036180087802f5801ec80068800648016a8002250600588dca701226a24c07e2c43846d94e41d823b5077b927c17b0db4208d27c04fde9a0ba9da9430e8a0a99d13,
0x1b0b72c4f2830f857522b661775a4571b4921ef6d56a2438811922e46883922498fa954d1662e897ee50c0dbe745c042922cc83986c0786705c480be42df3cd743b758e5d2872e98c621bab41174c5cab9f285a543f18c5afc7a5b3574576c4f89671256794fa305440046158f0667c77f59b7ac3d49a947221160ee2c6032e2c275f68287e308163203510643319c5cc3b3c63032ed975834429d905be18ce19b2fed00d942821b10d00c697ad04b526ca8ef19ca2c4e551a746ef06dd2e0aebecab97983352ebb625391aa317393b56,
0x60484b8578fa8ac788154121b41f87a70612109c9683fec52a2f6ec88c428a18eb584431a01f5e8167c6aa22088ccd60322380b12204b1380e22615ece80132a02a22bb15b8c11acb0201470f633892b32a1b64b8b0e6700c65ba8048faed0e656f2db4d48616320a344627204a8e004b65d1b8078e050c0da009180e71b2ae0385dfb1946e60164c20406c6c10a811f20008681078a403aad3390514640d8eaf50364313803d58b998035b781e011d05c947473f84916a0c48d1786c03714449201530b15a08d6c20a5488ceccd32f795,
0x15815c281201d648c816a72bc1fdc225406e6a825419e49636480e4282bcfe26210847140ca401f1311606a4bb3668a4b0a55d6b53356547b4266e803bff670ab52088f453706fc0be411ebd644075db8673a668078c0b0d3fd55f509554b7e2d4eaf50ae12c0329ddb302213163288e6de04849c8c19c81c14de90e1bdd8e481c27e1c5b0d654732619d7f1ae4b46317f056f630ef2000fe2fc7605b420e3927ac537dcff306f24e13e076e6042b642bda1856206a72009f6006413,
0x53d5524a17adb47868c6c0438a9e53a004f3aa6069ca361c247c2399722000091816e079900a4eaa01770860cde104a3470c1496ccfe01b160f360404caf848a23f07df00b4030a6f71722d7abbdd57f9b01ef58be273dbc56c07ec4ab4f581ba00b986570bc55410448810c0163c710ef8c9f7e68a9a0949265f2efbc6b9541182fb5c1819b900deb7c430072f6bccf79f5c5fa902b4192b598d81e18d737d4f50f8f0cd702a68de75ed1cc9a1c06b6314c8459820d13c8322b2b098780cb2e32caaaff45616b47231455f297c9b6f1c95,
0x181953700defa04687c294d098bb711d2c20951ba053ea03e4dcc3847a18994c13f37c30191bfb5e99853679cdba2efafa132636a969f805dfb2908ee1a80d4108b18310475e0131572c2427c8480b52846f0504fb4d0f1a04d60b9c1271d8342080d00a32c0e9ffda604eec29f023ca0fe47733d61f0785c429ce0d80a57f33e1df80824028f05587c4172b0a7f0828a5df778de34e8310c5070e86ae7ac0edcbf7f281e31b45e0e0636f41fe4f3f85a9e000048893ccef0f7fd92116ea152df85f122661c95f9843ec639934530815c66e50a26869c96,
0x12804dc28faacce00d177433e38cc070e90180120e7155aa304121641065ed82e3d72977517393ceaac36f56981569721e87270e33ff84202555d6f1b6716d5c319e14a30549db064276dc74ae0085e22241d525dece274343b08df2953846441efa4b67b4ffd14d46387902154a3354b4cd0d539e3ec1e1a8f6590abc0c187029dd0893a19a4c17457629e3910f5740d5fb0e0abe2400eb4a0ad8bcc7afa1103a90,
0x554116a7e3d1b77b5dc44384e4039e4e3f80051e975924f1597b63688518acf7ab82ac6194bee8251f74f9974da8c1eb2b328e22a80511056a6a75601b2581ac3a0002d8c5696073b686144a185c161949282c04b95d5180b802ed67ea530e329b3017d2e519174add6620e720981dfaab950cc4b729307cd700b936177410a7da8ca20631cf0248367203af72d19ca11152b871eaa54a1dcd456540a837340cbaa8a43bc02da2f5a7675f84117d315dbb1d82ad2b9349daa9da1fa79b8fe0250d151d5,
0x737c16ea3944c6d892fe3aba8344e62e26382b003d47c693681acc3667069a92c6bd2c6fbc8377f8937d90a80027f3a3e0589dcfe00c047a14006729bcc223e109a7cf220258725a085be1f08d0d9a9d86b819d84ca1c4338d6b4f6c407dfbcc41b25034c06c5d3345004cf3ed74c341e0512cb579e25ca073d5979811349c65c3f80e05b7578f8e42cdd3e4c096080917ef5d8600c28362018dd666791a2312c0d9997da711e8e32d3a22d9cc217ea09255420686e82c03a179d54c023da0f0b60863387226248ca4806ba619b0daae5e73d04555,
0x51a01a0464184cb9b4e812949ff8600922f201f665863991a60001bc66a24b80862b9218448bb900bfc07ca079c559f815ffcbca50ae105ce2d1f20150476f825a63f5a0ae91cecaee9f56fc51fed6b52b527d2890cfbeeff64895ac2be7b5dcfa07c00f17e161282041a186a0141aa16325b085635bebaf990611dc880006e3853ed9ec605782ca8b2d109ca4a1198017e8bf00ead5969d6c24199b28ac1f06175f3069663b8504507e451778a60012931d3785715afd167f401b747aa59896638000256b7c62b0c1b867856318f8800f955,
0x62d94117ec780ce2c0598202e8103f608821648b0c351f6f8638b569e2824b0b44f4889bcafc090239ad989baf15cdf3750b5d60c01e1aadf8e3985681088d780d4ee7591097c2647e273232254265c0d7805f87f468f8247851143f014802fe5e253160a4558dee0357acdbdcc270ccc8351dec3bec9bbe52b1878a5a60c779ef5088996bc3482e02d13f26b98a62c3f00d4a129b005c0170de0041fcc5aa00595b952b0036c21bd18206a02449e2003c830b39662844cce6b43c4e30e505600ad7fc831ea7c42988114,
0x773abb94fefe2114648156624b86a8b833084a87fbeabc0b06474b2fac945efd3ba2b133587df9dcb019c3502501c66c7547a4ca5d7858e9715bb0628b0791f508d4a1bcdfcb5b58bb63115e340e25781901ece02133001f17f885b7728662bf7bc002096c8d01fbbe4188004e1a648140ceb5a0732ff8443403f102ad5922538160ae105bef757801bcab960241ee69079eb40240492050c4442a3e13fd54d2fa6215eb9addb1d446da31832043d3eeb604948b0edb23ea5f8287f7204dc224fd8e3f3925b874b7614216ffb9bb8665e2188262915,
0x196d3b6f81df631305c177de0c56ecd410d2b708399975c75f249c10c221fc8b7c9ec27eeef7134286024aad1c6f80e467bd15806b28a35b6deb32ace114a5e408581632326c3e6ef836f0b07a94e376c9c1e19a85b7b9010c460d61040107280437b01837a0b141c981fc83bccd8b33a080d175e022df7a15321826800c476f04803bad4ed500d89f29a0740c7d8c016f19058695c436a00035eb6811e7cd9f4c78b229df0e92a2a0ede4c55036df7dcb87f072291f22a0151fe1beb9d549e939ece4b227e8604384f96eae6b49dd14edc764735394d6,
0x58dd102ac1e6a54dd01945ea3a01e0109fe01d4a9ec604fb8750818000821802b49a0c703b0330668e8361eba62f08d463f835840c2045b3c559c1f548ce664dfc70c2392e99a0653d071db28abe4d277eee1d3978ec14eec252311a707a66d418a0854d7370316036ea08de8375ca42e5f94cef6ca260b2021738d12aaf0ba245e48071263b187a90c2a1a8568ada2d68749e79dc842203199f8ea10fcf9a158b61935b74013473874c43de772b1db2a599bbc7141bdb41b98709722847a72af355756443b86a2276b0895,
0x69896f5c00398b4848c9010f43596dfd1b32cdf22f47e28e1312ff05448fdbdb08d1b6b930d78199dc090072e11b61655124827e67ac5ad6588447939a2f244983c6e0b484f68309c0295cf8593f3ff2aaf810c262d7a48db5b6fce349bc7698562ff09b4d718a3725cbe43f020dd0e9810cb582c0e183f39fe5662c95ed209c68c13486f99a2bf97cf1422b2cb402328d04f82c2d729fc218002e460ec055536440c17fd2c3df6f6e195e8ea0feaf0118cc493176567d7edc541cd1d4d627a66e3a087ec87a0d3e25700458ecee0698bc56,
0x18232d5fef73990b3397b9a321b92fae049e3775ec558d8ed85419c5abbcc5ed8c84ca17b0940739f5398015b8056d802a0801a88217896613fa80dc8a9ca68bc284c4c71606983767e1cc4687ebd8f5061e031da012e632c051c13fd1e1be40c0ed20e0c31d20cf9f064964fcf2240a23a1c10427bba6b78ecdaa6a7459980046fbabd9000054221c8008afaaa601a120585800db59a8f00068f1166005d94424400396d0d00b447586f5cd21014a246e1c445f45006dd3338375f9a023fca8a30e14c0c710184c813,
0x110ed19387092395ef136d0e218892535e15c1881818960f4b1866040a955c0b0dc1604498161529fbc46d28a4a8212101442e6600288f6e39894a2f8c001b9023accc1381599c0e0551b0d8064ed3867f47280e5936876f409cbed5dbb70425092c161829159091a7cb88660e863d57636259ee420840f660e554179d9ec3c16006d3aa847d36ff5143c1ca4ad207a38ec66726b3b6743949756bac5002925b442727de02246065924890e008c3d86562dc9ec17a2903e6270ee019513,
0x521d0074e4051558dd7ba3e41ff4e128021f29417819214100354dd804805a252d401d800c84c7eafb3503120868e916ca099f58c31c2551f2867aa95e2d4930af18e61542664f8c819f3d6f376056997825bd109290c9e0a17718088b9cf34865af6d201b51977c8ad2590c9342501a1e0f28b0f104854d5c02246047190b0d8833a1d154fe697cd3849b8a874c635de27d5b8779137f1c6b4065a38cb7f09d4d1dafac142db0b81c0b0762b830cb009c337d17a56fb81764392d173dc257b854,
0x1cd2dd030b634df2a3d2f9bf555879dc69234b7499035b90b547c3a89c68a9915a2de4167069a9cf5ed58c0f6c1d22fdeae666a305e02b904d51784502a1a49f8018c47053971662bb5fa2efff888ae444206236abe3688d30ee12ed157e74c00cf9e05582b7b02288d5a2e417526f4708f059cf7c6264efe89006b312d6cb981cc384ba60c1871c212b36f24035dca8f0c34db5bc031e266e85e08849c257cfc197531d7ff6e645dae99c412b6f6b22379e45b8d64c2eeacda1464665fbb8c000c8518948bc60c82aeedc1a63be5d4d88e81889cd39c614c953f1bcb834a3ad58,
0x1d85388b6ee01d70a85c075520da69a33b4542c9ab35660959b0259896c0da35462517f53c05ca63d7279d5e56308618cf6038f73c06e8a3e5807ef727c1080fe986a16234ddeed4be70940987c0f4061e1ad622263ca825f886e7ee2bac0f2ff62fddcdbc91a217493b166ba837a2c6fd555e5663885a92a343839339644626bc3ba8201f6ad0c0803ddd71507ed1eabe01690ed5c1ec105a4089920a19032a601843426515a4b915ead643defd8521705c818da80568ac34800a95fce17d3785112bde22d40c341c98461775bd90ce000018b1d655,
0x190fa8b23a9ae8c812fbb13b4eec3ee9f72aa832887c02c150bae0a69e300ccf38058931248112c560111c8fea0f5cac0c19c242dde754370141bc740000260352b6952c1cab07392d4d60fe4452d043aa8b4a7d2ba5d8bf8120e487e99147e7e84ea1aa585bb63ddea44e3db29a84dd2be2618310edc15870163dc95afa2d64cf013450cb8583b2dcd47b26d4a51448a88824a938cc1785bbe8ab94611d65dcbcdd94c3d916f14b96b1393f3dce3650c40a3b27ac865367c7a0cc998eaa0111dd14e8036600005aa2644e1b1e75fee9502ed9c094229dc8002c3236c0711e800649e98,
0x1c6563d9b008ec8e1810d6d490f6dc849b1155420721cc2eeb3ab4ea05b7d45635450d7a5c0001b28473aeccc96093cd0050b8d9dc020a5f0f06f98bf603c8c502801ea0415e030e153b8171bdbc403c44d88818ce2b4405e45f7f0075b00f87677d38a5aab925bb9d8844c76d71f7d70a658828a031d6366e62c0c93a04b6cf696a26c6a8580db86d31d437b7af7974cb70f79ed4e5009602191c3ea97e54f23a5ce32fb71b2ba074c9d49823b1ae6f39e432eb11ab43257f465b039c9709b28f9e7dfef890790dc23a33f783692aba284b84836f9ee40a93296,
0x59c03a82156d07f8b82e20ed4087d9afee8c28b58717162d313642e334273f3ea0f05db35592dc6a100422bca04067b7e89a3d646e1a2be5a8018fb5557f10585fcc6c1b807bcd937863c53edf11760a69339777ebe42364828b840a574297446a027003b8bb4e4181a673800016b2f3772da0ee56b72273f22d335f84bd879f6cfe47572be5480841255813470ffacabe58a23574dd1be14656ea9a829522298f8923a3dce2750774f4a2e1ad6a9e00780000065bcb16800002600005a86a12ae7f64e885ecaae9cd4f2c1d01ebacac6e210e43e80523825d719c8be00120802c6308db8b025373d219,
0x4dc02cec93b807da46d868767a46a994f399e1c02309b480a91f12b3dd2895bece08c05750170a16c062cad680976f9a9b4fba94ed30b61124463b10169dd0c39fc76063c35058841416b08d390140e4211a1a3cf45837de0aee747492892d1818d0386d9627e46f5d2039cf00d419718b6467ea1ebf10b29782aa4c38c1a05ccd025548b015c00fa2045db12fdae35fb6adc665c8c00b0c6393357445bf42023a5c41ac953d1415ad1680b7bf5736908191368c40010059ce30000210204038730b77005b097c1015aba14,
0x7eb146441b10cc9a57609d0460ae18323e1e91d865a2970c17068b86087cd7dc6cd854212a483c40905f5abef9a182f2c27d8be2a9f85de54f9e564737e1571cda0f5b1dc2805ad24616561ea061e5bc6df628922f5d229f6012474f68020f2605822084c9ce98eee26cb95248f861a098ea1a34fb111e0a7a0c958390a7d93b1bca1724cca78531c9d0da6c04ec0a1cf1e3d1880df812115f3a2c2e88a778c98ecdf3211,
0x609e4926f89453405b7c4f109297d9a11846baf9bea217faec1da1c817eb908eb2236eefc23a7b86031506881a01b8440031c97ec98ad4a2abdf8fd0512886157a35321f942a50022023e3a00ba31cc681e7330ccc03290e19409f11090807cd4afd04319c863f0f6471e958a18e5626fc8dba2e2587a59149c625388037b996c4f0482a4496aad509a2c335009c82620ff6b01cedf3cc3d81c6032e8915de9da309e312729c766a22c0d399e7133ad974ccad131cdf247c67a102d2bd9a8d5060f7c4264854c61fb84d3e3ede1dc79545ff179a556,
0x72d3fc689779f20b121099e4c38fcaf69e02db12a1280e48f30041b7b1845897feaf8f8005b53f720a381e1db01cc49bb61fbb78463ce82bf07a72365b46d672db71d423493c8ca937be1f04f8ffbfca9b58a4a59ca901131facac0ec77ec0833534a13b197eba053105cc446eca068011231cfc93cc9f8bc40418b81574024442c3335fd829db56221b3e11f930284d016890f9816b7109c86ae61971806eaa6dfdcfd3b1ad9ee1e6a81d5445384404253849074eac158ce382667c700bf5a6008b304018318819473700770c63d78c040e6617803142b0341de2011265513496ec764dbf58d79d208a236c0140c481ed60721fa3f5a,
0x655c8942978743a7584313e7803773d4e7ea77472ae054a8a36199b6f0c3538cf4840665d4e6df37d345bc21e94dda837d6e947b5a00ec282e780b942491f669d1a8fb6883a072b0f5bc177f986682cdafc94e345d955d446e68614357693d28b4323ac7d78a0f50630eb0f3a3ce0bd1db633a4d0be76c564285e02316ef5e0c10b449c058361f100173602527416e1a98426d778ccd3b63f500c3be45214c517f585afc2708fc073748014ee56c28004a384f4051f2f3cd00b502677c01411cc54c00740714681551a554337f07790065a0bc8d719356,
0x1a88de6808d124b00bfff58bee18e12f240a0f34a389606357696061d1c2011e8f969d2df66e20f70ee097e11b39d0a07b43707f06c9635872316121873421b88018d3780a58bb5088d8b48bb51017ca73bdf5eb0cd1c0a136ca5dc602beb2306d4d20300d3385a3c6183fbcfebb7c4c3036558c541a69e918c25020baf8082e08382b5c1401ace34687b73f7a5f8e116ec826e6e010556a0688a7187ec08005a917f5a04b30ca0a2cb9cc6be801bf278552,
0x181f2cd9686555c1dff3a66055af7ac5d8811c38284e9d825f574c9ba9daa25fcdb0ff7987399673ded8000b60af009150b6167a3808e1600ba6ac9ca97e18cef040b871ac3882f2d60a3adb06884970d50009dc92e80142ebdc64018374ea6067c1ab34b0b23de54f7751274c005b1169b00e0bc509800f6554f402cbebc41599672103a3eac76cb7f8ba2840b3c6f169ee28204e31724b1cb420320581ffc5a1f155d4bd2a7ba4a44e1e6dff23e3bdb3c064764f3e4a6d29af0ac5cb8ac1210ab8197d51812090ea14c8209ff20be9c3015,
0x14a6007b67900128000ac997e53c46ce1f92d2087c414c9e03a21f50f38007f6b6a8fa002dbe3b418a12e334beda0e8ce0305000b3b235fc00d5a28203eb139dc8c4ec078935d206ddbccf00ab04320b59099c33ac4dd2990426804b3fa683785653599599446239b2a3becde0274142a07a44fdbe80ab5585bca233e50c47f0f934f970d9fb610d2341598880dd412e2f5510864bd4b9ce41e01a7e11c22117191885a40223e076c9448823ec122966a1c07042b6b69ff4e78197cdae0362ee119248847f1aef35fb9e1a10addd05353005955a7f03414e6e328cdac216,
0x19384e14ccd4e0a7502c22b1111e6006981dfce8d3650580c0957005092097645ba45e0255a115b2bee806c73d7ca568e654db961092b6421d55da07ba49b8c59732203c4e2304f2cfc207ae15114ba0008730b384f27e6faba2eae24e133c000099f912d0daaf66039ac477d480aed984554e884f1d01ffe041058b6a33fa7f5b619f522168cbc4e040ff15811aad0510e25fbdec1f0cc1500ec2cb515f449581aa7784a69eb52022906935b52787ed75a8978a6356fe65d7c9c6c1ff0e14912ea7502323b182267a0623f3500cc00051c742c0aeaa816,
0x54b58ea9c8eabeb61111121d60ca244f0c2c5a35abcce89183bad91b6cb2063a84046e0800e01007c820cfc5c0028995abb10be692c6454008c2c02628468da97640a1132836025e7c71e580004ef8b435000e7310930c007fd3c46a3000d8445e104f84f98cb6a9dca0022d5bb0004390cd47efa0154554841c0c9c667ca12ac015af64508194694e73989bc9ebcb92031e9561402e73319663bfff1d221755532ebd8d4128b85d670203c4f48700d22cf8cd0ee9910098dd9820619be700002642d2e62ac7178516d2e8d1dede0d40bd23dfc2a64cbf9b0196696,
0x5537a7f42b1366b18bc0ad2d81ac31016c32287e449ece8802d30b5992dc58f36d035eaea75d4b40b2db80fe3b3ba681d80e26b6ad641fce0dfdb2306c684c3ec2e2fdc0d058092670eeab4b708c57831f20f4e7c80390fcdd304c8794c09de84230e3e07724590ce029c004105b0680fe75865f16e220488ea71039a7c88a07534e62e005df50d5014228ede0b2f06dd01a2f834a88e2800ee7493689299a1440ab75aae04e032b85c1b0f0e162afdf1f6bd00ac464882fac78bcf088d7b283005bcc880dfd2a466003c4dec2d3ac43426f3ee1490f25d6,
0x1ba568c41d2433218d3b7c9f60d2ca1a644c4cd5b7c7d9511c62409530b6b5505c47a861ac0409d6f299df0f0df999c10002a797fa01a76baab0367665a56158f42be6224fb2918d04f2dcd33b1e9ca186433c006c094462e007e217c18c02ca5b0f6815d035a75c00469cd5df804a3f225c21b240c102ca0ec537809017a01bec0188c6a9c34f0a38fc0c254eb98396aa8d339a4c5030dc2ce8f38cfb91489e7b16fee89e54c0400864e20ed6b6283e8664e5806e8d902209588c9c80b6f8e0361efd86553fd4f58869f79f70c65ddcf5e037a7d7feb26060880733c56969a63bcc350adfc083d2ac43beeb58,
0x7143fa14e62516030bd3024135d161065ba23c4f0e73eff6aaedface11d4658488e27bcc1fa590d3afede03e5949d60ff036e5206e07160e016e20ad68bc28488fbcc93d81689005c8aa721a08b45707cfe43b415fb1cea826a6cc861d8a4f31fc444b51482ded34d37d22a365212bf0fe2e9554f16b0dac2c496534a443bbcd0d7abef82b1eeaa9080085e42c690005c31b9d400dcbc99a3e0c2334022e168358e80ec0b22cb5d0014293530f67b6ce8227fbde6cca32911d7b3386e3cceeb8924829c21f8d31840a238f6dc6e187f1a0e6c8500c1a784700fc1191e205ca11558a29808218b3d254798,
0x180445f63b9eff96ef66600015bd4c8c351fd001da15c87c15bb56dd9703eb67019258c6720460a1f420cb47b0d6d16069a12548d6a0c10b8c4cef4f364c21cfe26dfc92c9980fcf56562fb817b0878f85a8b889c01ae1f8b580226a59a7f508f670fbed874ae588d8003290179901988adbea0686bdc8290058ea1400806a4b0a238053a3b4441ec0139207bcf4d1901420cbaf148141ade2c274d151f2085118f2e12921fd0c1f507df46a95a42821e0762c25778fa7a5ba6286cfd3a37d399a694ee723ab3148944f4fbe92513a983402ec2b95eb9b9aee0a718e8852eb209782483d7fc2027415808123a0ca00154e36a08d64bb19,
0x11069a0c6dabf6f12c8bba7b1185940005e79d8402404815c1b60b5f30297d68737aa03e00fb9778c142922f83077c2217a44d38400b701e7e0417703a3edca5af0ed4ca50385e46e64175a4144b37b7e2ae67c0185efe4638c6d988c7ccea0f88310b188c6b12798ed0b7e96024a8c4641b956d6322d3e9410a41eac28adfcb87c1c16a498153570015b60607e40d37098421184c49cd6072831b0ba0ce6ff0462445a1201a5e25c00be7bbcc198b03291f1b867432709e6a1a6ed80c2244fbd95ffa0de916d7c5a8b38ed209189c049fd8240990342ed6,
0x12006d75f8160693ccb6728cc51cb2092be4c102f6cf6ed8d451001e341555201bf3052e3005b3f06f809cba8134013d0f84880706d5c8000027a0ee296fcfe46ea00001b28408fa9acabe5870d012c28511a590f3b37a1333419945346301880f33494d150c0d738ddc0a41d7b4020bb2a8ba2e8cc50ae0130d3d00f8072d17a69faf2e22800cb980a9a741df915d84221ae1211a79106bf7c03b1de42e184fe80df5eaf482b6cbe053971839b6534161802dcb3fb81df3d7c76c35b2425cb73f2afce980b7ff2036a47839cb1600a4cc8007b4222f668829de0e4c33308012ae60efea380070a60da110e6b7b619,
0x1a11007b537925a00bf196e8ea8853a2012c02b7af715b998a133067e3180e84320b81586ca221d089d100f5c8a5d8bf83e086b5fee41aa5c539108add1d511a1af1809a2811db917d549130713fd01d02504541374002e5efc033003f939d3f00ef7c3ac3b973b48e4aceadb80455ad141e800c2bcaf1b5000108189c821c878f904d650040ab05621f5e1b82c57d8daa00e5720198181ba5777eb2740ace909be18f4e504ebe0cccb1d214cf2c2475a839405a926015e31325a9cb31a8e31ead3129d00c9738ec48d5269c14e5c6003de1008abb80c5d6d67505636171d08267d84621b8439f76f2c78880ecc1b6958,
0x1b2e6d74c72c9be0e26f314c77af491d07d04cec4abac25d4244373d219943557e6b22754ba2fc802308c05c0c7d7f722ec6e87a089d30176edc3c741715e20e511e0740b8fb017716047104e178c9404728a231e2a9e236b651d74b17a3a1295e500878c810f4a11154f4ac36f5538039fa5b120e85adc0087e75c11e000de218521002a273f0502fdf9dc433fa4ef62164b082599f84da00aff836a201fb6cfe45f4f5d4e5e9fa9edf7bb104ac464984982ea9163a173063fb5aa7f3db4f452ca3176a0f4ab10d5655b7e77446d494eb76ca282f75c08cbb67f8ffa7080013b69c7d9a1050e442425fbc18,
0x62059a5027b2b8f41ec217edfa800004c00016978cb3b7521d8ab767916c3bd08d72f8d75c6720bfe09207c608883b34158d5200003700a0f071fc974da07e27fa42ec57c48f827438de2e0130d182d5be5bb6521607535d62bc60032e6aa3581be1ea386b365a9bdad2e51400cf1e65e40e84e1989006731da0c184bd0e48343570961061b52181fe2c8ba17f266bea01dac154b0128a8871e77dae706f34b60b018bd2fa10025d81587102445418f0518e3e61b0313da9378383cd507abe69c498be572e7f1721d1262f6c10ba327e03c5002580857450dc67aae5d6f07bab830f23276a8a4e9ad8,
0x18915cb83043f852951c832ded2d4079e089423a06cff6bba99122991733b0e985dd6389b6a02198202dbea01967e0da62238f9750b1575d9934004727107aa04f25689f802b54515700ea8c62c57f660918898e390430718e87d0878a0d93aa9147132141355e8202b34824840b6ca621a7e4ea65dab19c6e8fd6b5e286bd44f4a743772067283c75f93c0920e988e37b1d4abe73784b455dad37dce75fabe616d49aca8b6ae18896db47c57c77a0dc6d4e8ff056820cb202793d7f462c0a043dca2d58025ec67639983a389afe04f56a0f3ca20729bba515c57,
0x1780095a365c0052d5202d00744eec7e010d5c2ba02315bd91699fdbaea4ce6c15a04e78a16b54e479e1c8406a90b9b8002a108e19479fa17000de5487e802cd37221a445022020697a5e87d81327d99f28380006c520148e93506a4d8000277516f600129e2aca8e00b9a80006d700a19786007d07ec0044acf7ac1ac0e4b03980931a858b3508e3f0c8c7392000637133aeed57b84df2b5c8a37ce00009a9798e5ff04d4c27e0012980dc66cb6cc9a242eb5f388000263a1a7b69b889b3db285e5226190c5331e7d378a8bbd963c6b20dc28115a6f15,
0x612016091c62591e8e87d48556f2178b6098273cf535ffdb00ac05e0ba0958174b241bd79da15cb47d7a087b45ba0065c35f1e478c680067e3f70480553d4ae8d27245c83a772038798696af4010cb9cdd53a5ded853bbd8115b9d089c036ae3ef4b164d0d81b0ae46505e60b34e7ce384849429ca72a3c682ef7349eca719260112b32afd04d2401a95c3fb6113d9b023022f882645820279c0840edba794550cdcf33af097cdb09139fed8a29225a11521abae055a420022a9fca3f612763495e061635885044d0f7a1659900c1e7eed85a00d4358e0f8fc5a1ce71b1d45b0849b4c2a968c0796002867667220120d466ee02f4c5dd9,
0x639243136d9851f5bc73da160316f1a2f23e8c078af51011b90fc680bdf8c05036c6170fe00f26ac45e04d1804fe1c87f71216926a4980d4e665b701820f14182601d64741019d7e26131e16f5f0151e8cc240412c898071b2dce65e52823cc6d17acb7bf2c28b58739c60432069a07a24b7c4203120f6b4969ee4d9533a3cea09c8e579c5c89712344905ce57884887fa6ee1e54ea663fc9c0753dba34758066c019f6700bb575b0d061c1505e03fd2c247612113362a8faa04f44da340a2accf043eac032f15a946c275627d201d1a7a25ecc26d676c3d00add81c39bd041053c733b5a55704d57e9a27393d7a15e28cb630e446038a0421d41a6203d038db,
0x1685a174b0201ba63a1819957ec525e2ee54acaa93eb36e083070bb253b3eb7cb0d6b6d4401cca31e0a03966636d18c0cbcee78b32cf18869696a716fdcc616dc8e70a0b89d9a91f030ef217d124a68d3a547fbe7f1da8688770bc2c98a6fca1294c52647b314ed01722fb88c04014c3d98040bf5c8195f105990a611b941135e80526901838e0187941139397d19a822c43c6034f895680f2d4a4806dcfccb9787220568341d4828486d0b773ab2a10b5d3163b8961800198b3d9101e9b7e96a0062f8ffb600954bce301e279e9c25f182d9e566bd8073dc616,
0x13c0be67bd92892d6338f747ac8ef782ab8fb831f76e0d535d7b1bbdc23942b371409d6c120e29595128757ff135c9bcf19a441b23097884f24afc6a0c1002da95f1a21d07e02b87e525cda8d06ee888c1fab6112fa87545bb60cbd40f0223d71854077935e1600d808322b2038e487861a0098e87910aa35a283e09a06334848db2063346017ee2640c686295302380aa9f81610fc112802ae2e7386860dd6c260044aaa59203780bda00538c905700039fff8a00e8ecaaa8003eb1f61f0a3ef0cb2a2a13cf0f0605956fe7295,
0x1800f04207b23081d1d5201c71492fdf3214b0b4a82ad9b509e3f2c0218a99e18407269e53f0522e122e16aba0c8a50f32031f3b4850013b40ecb41dfe8a5d3676b88602da200bf5c8328e6e01b111835d11e8cc4c7c3089ddcb16a9d2147859e63e9adc358704b3574fee52402a153b4409ca58028141dd02d4fa87831cb2d8cb0050f22cbbba22f147a1354ad36210bcae9e0bab6266f4cd18e08e8c223860dc95083493a7c454061d44ed1c33516b4308b003c9c516db003fbf8c8a50032cadc77b0f540420035548ef18c3d6c080ed8492b922cccc4a577a75b11758038fb61b41006581ca03fd44a69f41cabdee230ea4ad6619,
0x715683608d11db2bbd2f110ca7742299b13f8c091b7e471f30b20308822ba11b0cf15256cc4287038b0c481bb3870e06b44f0afdca5b856093de2c7d37a1980768e5158500a80876c7c035a4eb23100995e56d45bb226fe076ccbdf3cb6c92964b0cb806210a4b60e36ee6f42fccb90e1bb8d798051460c5a74de2329baee51c3d19ac514545ad54a21ed82cfc8e4c8067a6b220e1b208529e4835f83464bc7ee86b776a206cf739301c720e64c19af55bf0669010f1c93b3c266073c842311f9ab300c3a5da6560096a070da40114a683660062c741f056d016e46aa8aa9bad9c0df075b7f25a2fc8c93e5a0704a1462054b50404650d8aefe510c2fa61a,
0x18ff441b5a6a02961aa2f7e80fb02f2ceb136ff33348fd341b51a03ba16ca1d979a6220032cd89faf2613a90d80552f601ca3ea5c56b725eed1d9a9da524cae7a3d7d0282122c203ed5b80c09bbc4890c2941e8e5389b4005013642e180024dab0752000bc72754ac003d6170a67c00530592665e8a2e8154e54284070e49c7b04dbfe352f80149f1637d400a2804e14c018852e7f1c25b6d2828c489552f28a17638a3313ab9533ce3b72177d62a2a29a03879a761fcc0798c23211d5a0c8f777fa15931ccf9884f1477afd8c38010b9054c9003e3cd04c12d2c78d00941c31cf7e7cb157cee6b2c004ff1502234b6899402ff24e119f804a9809c9269e7a977999,
0x1d30938424dda58c00d83781e0cde04cb400f2dd6f818063ccbc51666538cbc2b29ad922e92dd0ef7119b0608453c7d0f9aa36dddc1b5aa86ea50943ef884a5dc50cd4694929e5ec451ded98105350f42e817601f62130c33e1fd0958fe024442350817d970aeff6310b119fe2f304674212860b2188b08465b802261734616c44dac1170880d6770ef69612e54ce4719455744c29810817cdd5e2d760519d55828e9a510b23a97ca11bc10671c2480c600790e051823a2109c01aedc2c2f3cd9ab01a4ec35680ac8b5a5c06e49cd583fb176dc85b618455a016,
0x1930bc843ab4ea0cd5a159e093008002e82c4609afa5a590044d7d19429e56100c21c21238b2d712596631b36852b9587a89382560ef43105209b940f4b45ae0fe1e25d577485c800105405644d6b622f719e8b6f7c740a83f7e2e2dd6103cc489c4674407db0e029e7f104e21e841a1ed4882a360d27c27658ea8998feea1950f2e81b05ad3d16e9621253d92a7c0be401045e40bf400b0dd8a981ba2e066c04ce240e9be98f1006682350e00d5d5f6f03d79c0f69106d47c37b571fdf89eb81ac36663571a41c803d038eb190051f0bb2280b5d7b6d6060ffe5108bcc6f30582c52ef4581581dee315401674fcd8,
0x68acceebf38f7f04200f1576e200d0c3b61361f6d25804918a6c158001356c5e6061b88277ceb73acc4f66c9004d9ea18a1d0d5c2319880df5f01cb3204256786f34819260edbdd102547ad5ae7e0afee44c7728e93f690d57ba9a35b2cbe8f9b8168c8f201c146283cf7fb7c02b8c0823dd1328ef54c360dbeb6e86d2e0214463cdf3ae828d84848043dc96b0edce6195eb2bb2c015895a1f78026db0c0081634c30e877fd359e1b8429bb2c01cb75d053f89c00d801c60aeb71fddefc57de2a34688538c179cdc297f838a4ce94285b990a7548ee0e26da80218ce080b3283c4baa78a3798235461385536d1c71deae178287e808a78d9,
0x68722be557cebbb861d69123c588e07e4f2a36525ae5a79ec431c248d0d27496a5600137448ed07004dfa304174016b80b3c22f2e48c1b001f2d12ecdbf983e107b0768042045768c123db56c1846e1d76e721b25947e7d42e51643543480fde2a21c98d34420781af1d82baccba0f8ade4f8a349f01427cdf41c14f9501b700191a75ce15e820a48423cd0a5c07f2120e8405b41546cc0c51af48101d0aeb3d0320620b7471d74853f876204f542b788095394f95f7318bef0563c55a0d846cbd80898eae10330206346a00cb06616e25a5855b6b77e1eabf3c02c8f79229465040e386028e5b40ec7b1898520ddc214ef14883198a784e01a,
0x60170baf05c9532515968e0042598965a5815423995a82b06cdae5d97ca17b8b68c7c8248042d9582c4c99d8f0cc68367f71802cb7b899d349800d72bb8d9598a605975f313184639e0c3284660117ae6000002b948912ad4525c74b1261ff2236c4d5577c80e5586408ff2021f53d61fce768ac6fe20d5eeef239a68637a22de21c9ad60071fce8674496d41c7c4201f0014b45539f30075bb4f52d003858928ab001b03938d5ec8e0e51c34db3401c86cde7f045339de310de08af38e89afe830f468616887bf67da16d57b82617bd89e6e75d728e96c70bfd74973ca80f0cc36c27517e08702d4e474286706d5c110b6ecc98f33f911b,
0x6adb800110c26867e4000c5be6ac460013b9c35ee8009c7d6c2863e17a517b1ed76200721cebc8052cada7157ad4bb17f09c1fbbecd4ac4f094f91629a85a380000dcb5b4c2152d417b4706673658b658f1a2f01ed64852c00cfc103216d762b00001bf84fe724b0193c8e987d24a82ab7e1944c8936c00006d54f11b59736ba6640f90d0b8924f497ba2892ac878d14e18117333c2e7581d7a421d2c000afcaa51b000c96593e0ed15e8b08dd942201e06c4b891a19a00201bb9c4087c84ee4055d1a8a83aec34020c8e6b51d98f5800094a7ceb8592e3f9c1e9562c24d8d0b5602800004c985e1e23d0b9014b00c59da342354618,
0x60e801a3f83de100947e441857efceec1c0736210d7886700ee63fc6a05dbd1df6ec5fc23be3edf1c93f34716d7361f8737de52398086724766e503b8f6d0f2008804870f92f55ce406068a2cf1bd04d0717087a4f7a5d6e89b4d920157e9084000bcb4f7ed7865480d83497240edba98a76d9a609cdc88305f8e84f3474e5f8559426d76f6c3838516f3283b68968160143f6259c28390045dec4dd2801d3cd97e41d02aa60d80162ae1c1e0089c593a7e064e2219ee3eedc3daf2b2f40d5429585277e923c519f8a306b328676c265239808eeaa932f89d8e61c380aa105722d968d885c09ca489e20fe2501a53ba9ea04a1e2719,
0x16e800708b4f10de9ea120fc968324045eb60296116bba13028e80c7a8d1c1d0832ea81efb03a3bedcca4cd44efa0f64c49e11cf90e927782ee68265f9fa7bf42079b0f8904a850850404a80bc88ea001753fc225e009aa92b1df003c0ad1cfc1e284f17b2fc4c848170af2d8c70023781bb3408118dd361cb876f249da5c20bab07e457cc470976cae257457205563621a61f9e08be15f384b6ee19054fa89c3e9c2bffdeeb214dc5cd05d8cbcd8800a6a7324a7e655dd51c1486f004f1182ae85169a2f81184a60e07f891bfe6d6ad73d4b4d8a8028ce780ccf5889e2b59d4b67dee5a741d97d20055f7f752ea004d1d29fd3003e0b715b5002995d0a804006900835b30021fe63a584016ca3a149200757c0e5b,
0x56b905f35b807a21b87484f2fdd88e10af51ed8a6fb3a30cfd1fdbc5d6cbddd66d5fe1e1328a9784b4780ce068273139d0dd9f605476f491ac50ce19a3f938006f98e00a83f995c9222141e040c6b1fa369724009b98ce955bfa2bf47ff2a9d05004c9ff16d41aa6518a893b4e573ab651d70442b8251e802eaede6b5063050d85d403a43259647fb584eb93f7566fffcbd200e0ecd05a58c0d9748bc5c1aca93b0d411a8bcbc49e3b2b3513aeeec99f12b63a652fbcbded443cfcc3c2e725d90bba092fcaa520f16ab9811e83ae094fe1c8b1d162e0338f1f895a72860107593daa8e28b90a729e8e2389ed41b3d840a9286c6e150187bafbc5af2aa1a9e2368264dd6600dbeb8803d173dd,
0x1eafd1f2017895a8715ae05e889804cc82076f709439ed2e06fb29be2042dbf6635e163cca4a91b81d2f74118515e2e164dafbd5d8e46b8aff8fa17f9c3c87a35028aa763d4cac5d884e0233328b0503d8d33f83f5f757d11ba3113f18b820c8e021c01802f97200d370830a841d4f00008ddc05273000767987fb5007183e8ca1388ecd2c11073714c10017424ca0c0ec4efce84f64a149c0714eb7c080b28ab5f8222753fbc6a7da87bbfcbb28b1cf9f63dea022038876e00a88b58df1f08864fc4e6180ee978633c0ba508a0496a3abe8b53450ef74072d4006882a35b4e9dea5fd034b81fb0eef2aec76ccac163a742d719,
0x4f2e000335118bed000b2227b7698005ac3c853640070c71ea156001599182c3c016c104101900159ed1f0c051d2130a805a11f36e16126aca5bd0b77982a6f315dafe956596848e08e68ee44879cfee0177b9886fb43d779ae6ce0002a09568970670064e75e4c2002ed1ae3f806c2d9a44601727be85a01830e279c51a401e5a4912e00987d8c6a023d1ff69faf2eb8562833f7405c5686be10a318090b808e06d6f0de56245586b2c8c334591789c054916da9daaee56a03c0615ee184fe802003188e053971839b65371e54a21aa4d380f3ca2018939885d0cf7696be3fd949e83817a0a60000608000c920c6167808f03683d9788189c6e0011dd4f4eb7484c9dfd9,
0x184127cc8686432318ecb509671e56fe063e9d7d16b001115e8b8a2014423d4ae05aa0bc4b799bef3f69abd192a46c85408175d2bbe685e89c82bc78761bb35b00677238061040d25e25ebf83465d8066f4de329027d3e9ff7700de740c47d16a956f735e860618ae2f0d7c13197f0ee43783b86b304ce6e904fc387c584a14f2be4dff46608c79f040773aab81890c65bc996eba188702948c51f5e802a301460c8602463402a629adab600f64b821da09927786af029a4377c10e7207ca45f6de79f716d69664057cf73f0439e9ba81ee316d5200736ca45e239fbeb49d201000f3ca2000b524c000af1881311f710035f0b220f6165eb5c749a16f740863b2a1a02c8bfd0e8300aa5a7fadadb564513447c81b9002901c91bd1e,
0x1d81156403e525a9920c18b5d2d4a59cea20c2f8b219795402d24f4f20e055537f6b6759261d5935c65ebc02c7268b26f4d8ed89e12e9688a18ae2a8344296cb3beafeb814bd87f8014523085f12390809bbaf477001e87bbd8d007b30cc4ec18999d920f02844e0726204c6b90162334ccaa7476e39b45938c95a4210256470981d25403bc06f4da00a25698d06242318825cca4e9070807247de3f22ea18c5858f81fa69506f98bf6464b2d589380000129bde33748fcfebfd1ca937fe5bbaf4f76e20e2a26200e52bb217d7840030494a238825fed5a50f1bd075eb8aa3f2a614dd1539852614e880962ceb8003bca8bbc0e190800f6434bac5066821fc4f969c446e0cb5f01ffdfef31ec0450c1931cc01e9e1f8011c3ec1f,
0x1db558987a1931bd559200108b11ac41669b2a0d633c8984e440813efb6c4af090acc061592e0940241a9b1a18860fca81d2e1427c047cb04ae603cd754d3c61f48a353d8328fce6ca9d80502005dc011031c80eaa03371249be8ca46f3000b76c189370067a08d85b40084dc3fe4300176a9e12a070e01ea74c00dcf6b7bffaec08b80d869a8b7c65e8c27807ec30482e03c13d42a72be434a501f43420b9cb6c6f0c7019a866860583781c002d48534a6a8bad5e42db8b1b69dad59362a0344de87ed952d83cd1867effd5482f4345985f5d5e358c7e81ec468831b24480945e88079086858c136844abd88035796b58412c80a29ea21a07c6adfdd61cc7be029af8e0649b,
0x18a49d9d16462cdd142a26a3028504cc4f5057a050983319a2af85f2a93e2aed9a8032aba0b9237bb8d732a960e5ec0dc48e6a40a561d78d4f1070ba605552664839c541347b18277f9de97e4d3f928e57ec2aacfabc9cad3512601cfa347e32ded9a98935269d84a01863d8b471320128fe8aabf014ff15a04280334fd7c0e06b608bf91915341be43adb6df50c08099fa3fa11ce01465ae64f6f352710c01d462543e807f8a62ce097ba50196dd856099bfcbb14e77d66120c03660d71e2ef835980405f29b06577ae267b16b818395f52a9236efa224ef4896bea45fba5872d28802a69d22097b38825f8052001df4c805261da0093c2d8003775e56b2e2081e9643956bdf278c424c85b1d,
0x19805bc7fed95fb1a456e3fd4e9e9e9056b63f2008486b0c16eb139b863a7dd2130c188333d5689c5a078536ea111e64b2b7a18e6e05bf73de0856b8104f2600d13c80406420e0ac48009c12030f87a05b2a2073ad1833b12b02dc136b95981a69614a0d5eae080fcbb54c587652d756000d76ad9108400033f39484880031ad88cafc00701637e5804097007b807143e57481b62ddba89fb7a060888dcf343823c00f5f15f1d200238cfe74c07c365da22008aaaf04f8011d910820ed706a63f34a5bf0698de41f81104973d923ec8a1cbe675b41d228bcf1309fc9507b1abacd0977b12723382b20510c15bfde72e6823f1db162a5e325e69d47993fd10d9,
0x4a81cfdbe50d0050581bb2fd73640af60d139e2e54b91d4eb5eb21bf82b8aac12b963d1a160f5858106c92c3e0326df3e01de77a130452c17a59c098ec88364bdacf10bd1838c507ca076dc0096d3e91001568ad81cbee2f80774446c018d80f01c0b87b00f9aade0e0fecd9789ac5988fe3230b57d7aa85d04f8268313912a621a0d552868b4bb8fc71ab3cda4ed3c59201602d3e24bd2f4de922cf8ea88824de45c99095fc902fcb30196580daff870252c39f308541d22ae85e0001bb1d2,
0x1ca88d1e9b6e3fa20890283bff2e01a8c3a5bd1e9689cf37f406c428ec8a0030402058371c64ccd00196873efc01643b12a18edf3d26f9fd3ee1a4d190a190e3b35ffd7e999ea49a7b97f62d81d45a00c8cdd8c4a0b88b11147f7a28907f33eb8a25afcb7a28790c320195d6c0486a78cc5c1fc498a69165bd876749912aabf2b07c3decd5999842d00ae80486a02174293c630f5b2c18c453f18177024885a1adb6e224c105084454821b6b7c83d212e0ad08e81675ce8f983cd67010c8852bb353704d8620e9ce39e5d0161e6f509e83b23318a5ef7c03d055a2889ae6583d17d6ecdc89ade8639b816fdcf0b6e4719,
0x166042ab896d00ee64623a800ad82a6f033e11fcedb3484116ca4ba2c0018bfb19dc80042cdb037a0011315040806e98eb7405acf373379a313f8d1e16de4ce3f30d958c5320ed0e4d62f780a051063a4615b6d4a8fc55ecc428c3fb61fc96b7eaa806a704a2171187342213cfc0b782cfe284806a9d0a2ee6090bab41c030818600787c85ce011abac11c009ae886d001c3c22a0354230d0f5add12e054d641aea999f1c2fd6983cf392f48ce01965c2687e9c1aa6bc0e7083142b370d3a0aaccb135cc9b095fdcb2698439e0d1130e3221d4410502e70aa741ae3c1a884f9f018145b94888410f96,
0x45f007bde75b579805bc30ab07c114d30ee830524ef1f910cae958c3adc783e6c9fec7db05075d4665f19bf6a7e833f2181503c1d055f47b1cc30005adfe386c00a569506c40932a838e496bde95d6010de07385b80c14f26207e016ab3f2f5b406628ec872816059f40d86fe86fa4b1ed159f7301e049cb61906224dc1f8606ad298ae7a046109d9e8680d8a6839b038481c6e58485f6efea20fd07040cd06d761a376629d98145c1fba3db04f881e73990211f27988728077e267382225a8283510d2965f6f528c244dee24e061891faf6f0db614ea6fc2005d1eb200389ace003c956217a617ced45ec0aa01ecc5e11d8a46aadd658186a132a4a4202205320640588d20845601f5a73ce7c032dd9022902327f1247c0484b2746d2235d5606977ff28dc4d741f,
0x1877a18a1e073a0615381b5aa800fc98f0321e959f0981ea18517f5a4113c69b29202438fb8fd25628474bbac9da5803da389854dced7cbd41ea84410573f590affe80f7f03111efd57c0d8db80efea053b8e6cc6f65138022dd820706b4598f806b3b861a4e81539289868e85285ae3d50380a33a8727f3a2a09bdb2fbb3b9157a24bbb5efaa5a8ad04a6dd806f32c94a03d2d229849744ec7a4d398a000f73a238193fc3a20cf50aed1663d102ca3714a343677e60001d4491f8809d8e25de100073bf1b439b8000013a28823c000dbe2bb7018e4cc29b4000ba8dd0954001c1f657dac001ce9ec5154e0001a33c2d7,
0x633175380f81ee02d4aa4c84baefac7d42a1d14a83cf26201bf3096b68dbc4dbe25636c84da7c34d87578c7c887db6d382163aa06bbcb9e0e7e2034a2f8324e78df80197f872e604d38b805006aeafb7037c45037cebbb51a094844ceda9d8ecc0961ba21f5269dee355788a82aa49c6adc00961c7573008072861b2c0ae0d70a20089ed5ba5667a88dc04182c95481cf7e00b40d62f085c3385383bc89514c2feee65c80b85b8767f392ca0693e41e010173efc5082eca58351b4d31d81759ad0df51574f1604648e165788f2ceb136a5320882ab4aa4f54028fd341956d867a384708ecb61222ad2168f71b719,
0x1c21001c443d00e200196efcbfc02e868324257efa194aebe5a1c0c6c9d006dde26f07cf1d975c00793a96398076b79e4bce05146c39e677a000e59350d4026b2a6c33003f939d120277023681f30c3615f166c096994202cca17336d037934a2c6134cc5d4e1bda1bbf0f763322b80b0d8fbaa11f5db44d6aa1e08351f3a88949790410e1172e2530841a0940468eebf38c701c6b09702c00ec029e179bd34f4450dfd0fac60535211f60cc6f5adf8fdd79729456dda6f7d05f78a88860670c24efb834a64115a012ca0d30712453e79596c2440cb4ead6ce61069f3b940f4b44e7116047ef90087f4858701d27965d8,
0x58666addd214d71862e00393cca421b5c5527d468239f0563009ac2e86cd039d54b90518e1c678064023264c90d17319c1afe1deede4df9014cdc28e029ef7ce4a19bc6f64b82aaa94a6705357d7e5541d9d5469c8c03432ae757c1dbfd37601c03dbb58848095ee656162e7fa5a57817b8979e919e804e0c9cbb4ce79425b5a467abddd596b64aedb9de281f7892614ed0d041bc35b79a702634521f0ae03f856813e803a85607f8e805495ca802ebdd1801075a58015558480458c2680331753855bf16d9d533bcb984d2e26cbf56edd527c791958394e22d811115dbadf5c1ed8db4bf668096fca8b900b995fd88c67cd7b96b9d6344881ba6ee225d8cfda2b8b1560e824cb70b83a929f56808098fe658260b16d065668f4f25c073785659f,
0x1978b1e8a6102342c98ee080f0df12af2db64d741900ebd0d3f8f0a143ffdc160075dfa4c67899fd0c8506f2fc4ec49aab345470eb280810d0bb70c72c8b53886005b491cd2101233268e62bb9e268c978ed1e62a00ae9118af705d525a47a882139f4dc2fad1d5d4be10cec691e9423f01494565cfe80065e7861a1f9e80680ca469512480146d3186541ceaeffc0b72c04262fa327e0497e29850e0cef036fabdee98b99f6e412c070677fa14e27e44b7b8d63f2e0eb74a10099e8cd18265c9703e47aa09914b542f20bc2ba807a95d852c9457454a2a0a858569840be87c63d2a06a6fe51b9c2defbb22b73eb26fb638661b808e65c1b6402b356d20bc6c6d191c28a761608a6675817f4080379b4416adb980014d1f52883805b3f62df2140409ddacaf14d435ab6a0,
0x7a0ed6b730809a1751988a41acd4bf494f9d74100010e8d7419e9465c223d083031589851e63c139d42d49b8f1c51e5594e2f9be7ff5e00001398f09480786faa0bbb5fd1e60070baa05e1002c29f5241245c81660073cbc0236000129064c1b63d533cf2ea41a7a4a58df921683d3081a4c2f579c9d3994148dd342c06850652b807914b3c2064cab191abff61a812659fe288c438843c0237bc8700000988f41c400006e23ca878abfa6615c38fc60a4bd299d43c211d3c543233407c7154a6324d3700646b87b8f9408dcc31729c945da1e3800004e5c03d69f70180be37f3ceb9613930bc3eba35158,
0x68900768f611c8bd83fd72a05674e69a9020e3ddef43c84deee40131bb1f218803f68e4d8840016f4c5123000c664468f83c325a701900d9fed3461fb4b962e069503c686072d92a89555b4e6223b4beab8b548a009f6c54a49f04189e21f2cd2c05b7af4050102c0d798138235c1b85ef9d4467c58aa6d400001298479da630047a0e22f9ae79e9bf852597abff4f000000269f4491acab03895a4ed7f802b87e8dfd7c2bcb194070601f4e618c273dc2e041d2384e638eb33fd8000003781ed860141aa56eb2e82898d629e838b91aed5aa2ed0b91387384c000010e40a7705defac7c708ac13f6b0236121200632c7c00000098032c1ab007a7bcfdb16517c0000009806ab387000fc4820458f58720b6c971800000377aa30cd1e,
0x180fd6a6b1387112e0443fc270494769969d2622216e2423aa1717111a831a87a36dc8c1386007c9a4c2dd81edb5af2270137e35e979c006160c9838d3ce9f4108089a05c8557b49fdf6219a1ff15dd2ef8b3e762c403d9f7c9afc92367c305ee0176618c00a9a7482d9fb8f043b38c3d01ce3e412a8edc30092193ed16d94745c14b0ae51916c75f15a9f98997437f10a2e019dc566b8ea1d79b2b999699d59efa0131e4472c060403d437a986f015e314498902e9cb265340cf578e07e01bae2d21a13a5409b986589fb8101be863311b94505d800ed57e5a0b461391d3000d6546e06407ead93e14220b62f1c87713bc3db01baaa7a3128be88b252e40b932f050cf7db90408de60f5e04733355a2c803ef1e40d7e006a91ec45dc00d9c650f1e,
0x6524a6a41de95f80182e2ba742f80013b6966d3e2096d4382005ac70a08a7831002858a1f6d51cbe623638c797620cf0887dc044960b209ab0a4b009cb8a36675876c3fcb22080960c9f30bfbbe4840aa8aa9239d51b7543d71b290da0306fc7041413618ae8a4d581130c188274ca54540e65abf9f1456f48ea84a92e56ba1436034de5fc7e0075e72c25f4ca427ad60fda958e18069e7aa94200f51ef3cf60003ae61dab002e8b673a1c6c1014643bb082ac4c6c12e2977e16977669e03d217f60400c10a8de0360dc2a6fd4de6c0726827e1ee940b4822f045b29457c5081927a61e4658556a688755547192618,
0x1da7fc3ae27b64a206b8906f1fb2f0740087bd04cf01d04ba23b021e5feb8602b79fd1be017f032b1839af29410d77550796516b6f57f2df6240b00215418d20f3d1b37d74293946de982f3400076b4547a0507596fec0d5e0e07c16f16d1c3b559b5ac01e72d356850012b618750806c20e280580151d6a8f84a592a82c12150dacd051eb5f8f17c71f2a07545bd18079b3d80f51292605ac5fc01606a2a2c34a05aae2b14a0756003bc101a8c5544081fd0f5fe23bd6a37f1feb8ddd5980c419eb920c82feef929d5515513be9eba849f133daaa13b261256d3c62025ee048708b3cee4a603a9f121e49bee04c30620283e8200afed603212d217387d603c82a2043aaaa05bc072119d5d5b,
0x76d6f8483b941b320951635ef0f585340d71281cb5b9455a09f7d1d8bb103c8b04ccf082ab505089ac0c00eefb00c1ad6a6424a802cdec94870072f998fe0000002d71674e481665737844ab94861d3b2bdae3bb4b373b03db8809551eedd01670b854596d5dd0a050c9db01ec263ad30098e0102c933c921ad9c3faca6735ea860525c3248ab8211d6c1074505a158480f244af196a9482a5c499f94a0bda6321716ea294caa8f59a55d3740e5801425e15efd512122e3a7612c6261a2e141907248afab17b23e5c46eebf2795e9bd7a117a9e69b97877b1ab5958b9adc0983950619e1c566bb4dd186f6645267877af8e5b174361f820879f2fc2d41b68c317c23d23f3b8212424e3002694f5e000ced84c0103780d86a5e69ff00e35bfe20131fbfbd5ac29c2988d90afcf17e4227a62,
0x165b13c04de64ab9e0b804f5cbd5018301a20211637f8236aa7d74bb9a9846805109b872037a411cba6000b34cff13c4017adde7bdc40baf1fbe4130151af2ed6340b9987e4649e6ca171c757cc4085a0464f4b230e0db4952d350a7826a6e902df5db14940919c35042c0de5f857621aacf498420e6b1d9e8458fc4a99d930b52e50972b378be0e24ac278434b1048c98ddd6b575d1e8da2c0996f155076446962336e9ad2f81303e55c0bfd710a0bfe10ae877a3393a82d55065e16ad7e283a4c4c30c1315cce732ad08bf8411ec1b22360257eca16241183033eb52d2fc8cbc2811bbe50cd306316a014dca5b06049c867853669124390116d352290585c9da1100421de94a7f1f7530b0b3abde8b4cdad19d3b2b4685c9ade998c41577b4ca015b07c3a24fb1b460,
0x17e05655c7e20184eb8bc0229c7d3f23ced99bac88dfa4d4ad70c6812d5498c20ff3b3e0a18bf1a56a8c76dd908715c3a746caf26fbec2772254601c5210130a915f47b845ff38c2d08c0375226d45df387be82529df38ca1db420e6c944e45949f9ee238a6313b52c57bf0ab2952989fb2303d2a6924912f20da87b1042a9205e81c49848d83e9e239930ac424b3e189009042f1028d2510aaec19b5627e81615257b1b44cd45b39602077c926953566dde70671047ca051758d8f659b4a914fdec4e522ab1c719a6144aa08c0aebea20a1ca40986699d5adfae809000e9dc8e8c09751b60611a6edb3e19d68a49191c087a80550995fa540f41ae4e5e4265670cce2cf13567c4796e0165ddaea016500300c2d35ae65d91534e0e6aae0c6ee983444b2d554a1fd7c1059c895e893d67e1a70643dcc7b0fa3,
0x6ec0710cd85748f17415a5385fba4ed430615d29f788067c5c3a4940f428a710a53c6918b12a44d505b0c0ae15e9c283a26f2329bdc8a441575199e0139466f35a7d1928194127fad7f4f22e83838419ca9878b9a175180fea82fcb1e2e1971e319be1c084df322ce902f0f8514cf72fa109cdff0b5b798b21a0d4e6b6a4f8247204a95e1af09f98776533625782486ecba7e959d1a2001b7cf905e239fbb834f7b42a2264ef589263baa595dbd8ef28125119ac989182bdf84816f938415076c252dd22b2219070dc8a16a3ca82acfd2b6ffe7e9277bc4ae9000e6d948000710e412d89c3e025dfff1000177b99ad1b8a3a921962717024474b80c726b34c36334e8600dbdc924c20f66e3b700021961804952e840bfb94d166ad142cbe4023f8d52760,
0x68aeb7ea8b0c9b50e18308171bd85ba203e0bb63a42bcd5cb7aea4c88f1d2412377b4b4f7004f06db9cb1b4b069e23a3b187347696ebc4fcf053400105a8d152b4bbbb8b236bb6667954ae7cb7ca31e225fda4e3293de29206d3052c17a454d4879bb60b70d34265cd89e23c2d872fa427ba6f39c44d4030861cf8f26e416b48965aa53721e8ba7e1e3401986f510bc852b4fed30d28ca422825702b012bd73da04af3e971ba6390dcb3f486e6fb5083b51778a637927f2ffadf86687e2fa7a02f397c3ec1149e688929e05d9c2076cc5d8f61af758f5e1a8313db4754af4b50ea41b263624bb095f7f0d57ee86f9c8d0522a74ebac34c18121b8e25c9f939ac9b8560e1cbb73dc307f5f168f755c8ed816643909ebd9e079789b022b4ad225821a1108957cfd88e46c49419504a05e38a094f4e8c6a01dda707fa6af038d51e3c303889a12f7965,
0x61c4e52c10a0ab185bd35f789cca9b6eca02248b41001a63d98003f18fc024247b202e2ba2d03c93eda83086e7f401dc886a6a55c7a1000f31a8241714917588d3c728ec3212a2f737a95349ca539540104c472d8804d0a19cd6a63574148006d0ce1d0f0801df9930fdf04a4a0dec4e80047883fa8c1804763f14202be3f71bb2754d94f748090e599a64dc0041842ef2c40a5b3c1af7e01c544f39150099159963aa01ca94cfa4b9003de177801a03af7c9f76e128f54fad22be05c85cfe8a78853e240732a84a47916b17a70a61e353020d8629514408684b820d1ac2c199e43a604dcf49d711b2306ac8852341744db948396099c99e81ab565a80d603679f1bf2a01f16dfd0a2d31daa49a058085969786189121b4cf0004cad479f4c024b9c237dec01c5e595ed2c0324bd0a1d2f001c9e32d9a0,
0x6e600436f1f51c04a3fa9be4a3415ac1c9096ff4216a4e9ef74a5a808701a81747ac800c3bc81f3a6a86af63ec4fa64b91f0431a7bce047de33479812902a80a96c286c286c8214a27d991d319c14166cc3a2a685c428a4f3ddf6760fe4669f059c38387df6435d6020018efb92e6b07f6f4720009e93c77101a9fd616197a2894d006487f40e4176b18d0c198f1e880a85af0e02686c6910c18516629a2ccd3f003f9c96d8fa81db3ee004c5aad5150036e24e0781dd31780424fac7b8f072108789db187b903010cfb9ed038023193c22a7e1b7ca13ad3a4b91cc7900285ca7c86079016aee80d8a6b9b03849b5c9b880f3d13df5464524ab0b3d210d0d6b241628d12a99aa0931b,
0x438077868dc8c30d4fccf8b814ae7d2bb7576099f11440751d01863bd2bf08df2423aa9c9564088b39011c51f2705863f9fc8c060ea1027cb40f527cfaccc0e30f7186d5729b221b75e0ac6837969bb91bf45f3321d8ed9c6d1e79e9c75c1d58cc7b4dbb10e3da2b3f2a3ce35601c566c4092ba70801b4c2d16eafdbb1589b80cca0faee8aa782082236d03e96c806dd18766a18c47c281875bb4c5c8805c79d9e50b36c71218e062d2792477d86221d63ff5d8f241c3fb859b4b60a114e040908eb98acaa47461859c6418069e13dc2af37461007f2808590897021cc60f7aafb6e601f540ad7c8017b4d033b03d3a87438bdc461d10b6e4720e372c26fb80852a4c1eafb1b8e29ace8ac79935002d8c35e,
0x6c559329ebd548d45ed6da16445d7e3b7d63f992a26499f1e0a4a57a906bd20d7002e51e1a525a0f0de615542115f9690e0cae0a66aedcf267021340ce952186059d132e94e1d5cf927acd01c5b960532420af037bb1d644f0a2dc64c4f3135b45860b686201bf819792afcb521bc29afd4e3117c5eb6c3786064fa219640215c171ee801ba95df442274fc07f2073bc8e858887c78c22c26c364ac4aba03b98a89ad179cbf32413a071a575e25661f83d08418f60044c33f0857c0bfc8298698eb17fdd1390db1603edf025c80ee3a35a202fc68aa6dc4d73da9a00552a758d1a4dd8be71d423e9735a8573adbf9f900584b647c66c5b67469628afa7080869210c87e0626f1dc88125eed3a44226370a0e2c7074a067aafd69ffb12d79753720864bead206408bf913bcf58624fe82212d221bea723b3c4bab4f115a4e88964757ee25,
0x71fbb90b95240944e66781280c980fb6ea209cab4c0da904caae4b3990fc3bd99c7d034795fbc2fce1ec26e76ccd68adddbc3657655d69faaa6aca2a12f697567b0faf0beec10013c1d595b05d98e5d8f758866dcef580163213b83d16a95683c33608056f923036a9c22881cb228adf4e685a9866e609ff8d22b96a02c63199756e1c7d2a953eb05a9eec814835bd464df59dd0511cb30f184988c9453b13e30ca48d6168a56283c43a59718d6da4d8318188005e9159c1e85319a3c40306a3852d301321dc5d908b1e20c094f777740d576fcb5f3a0075e0dce30ee34efc66405bfe853411c0e46929b39e1a86a83dcae1e9df61bc5e0c9e1d8c702a010ca42b62483edb9d1e02600cac281b73a0e130c808934024d49d8d20c01215501829c2673ea7ac09fa2f7097c186bf81ad201cd226939014890be9f23012108c910be0f20a705ce3,
0x1b7246925b444d0809523e0649bddf9cc13832c626410bd8a5266140d1c0bedeb79ccd98ce00a427be9103c9d354414c1bb80ec488980630168c5f7c5895d85e0e05b822bf9029c11312d53d08c6176a82a9a633d24f2f6ba2f08125e759121d9b2ac5c679e3cf321f7e3d80d38d413801cccca11d1ef1d3e640e5617451ba4c74b23b804d35f313c99d40ddca90550927cde6c7dcb43f813b40827f3c106f40a16af80d9753080d00cc947fe6f463dee37ffa0fa485362e3d634903dcc0f75f1d79c9354c0f47b584cba75074d5f1956c2ba9876fdd8b026c4e3146219a9e716acf40634706c58d290a5cd7d7c8cf6ea9ba07eff3ad583aebc9f7f09ee3d326c30cf37fe27bb03be3c88416a228aca88b982a0ba30c34ab5b44ee43a9db4493e380eddeb2fa0a9ba24b8256786ce8676b2dfc519a0315eac428047810a0224e20da1480bfde8d565,
0x409001a3ef1f8318001b8af2827a0067edc08d9093acf79f6181a5717f11003690f2c004c001920394e2801a1d37513809cbc453ea04f1be793fe01cd5e6d9a3214e7a8620037544a5e02afc807a001927706a09a382a294d0c4d908f3b532007e44b45f94bbd4e066e758f3e2c5536b900dc50c00000098ba66189180b3bb200a63c4430b026ba37262b89b99822b98d497a6e9c060bc227dd813acf9f0f529f42ce7006ed37864206ec047a9e804616cf57f0025a3b544c102936d83813f62d452bedd1f861178c66389c2fbea4c0c3302e2541d7fce1eb4df115b82f9d4ef0000043b84265fe4be541e310eb2a924f8bf983882f9d5250267ac86022a910c07e956b89a2c5dbcfbaa31a154d093270362698da0d2a00005251387d62d6f1732d8e76233009d0ebefde,
0x1d74975e6aa019b97ad2769537bf21cedc929111934b7104e5d1d66f20b4d26f920162c08a20be7b90e27d26a428a0fcb2b54200c2a1a6b4b2cd58e4967496480f0a9249d07a98e11ec2c24555214ba99b73255060177e7aee01594567b2d6b0d8d861005bb3be7a9607efd3086921cad9bde4bc67a3be69338008857035a7427e10c4a43090524784d6a564c964bcbec2f0a47cb29ce0e16244d7c46ffc086ed1c2ea187424021d7c2e24d565c7a29174664403c61831495da657cf2d8ece853ecd23166c076b0872f0c57f471704db30b3f79486747308dfc5b0bb9b54bd48cf9f3a2811b2136c97f19f4df7be69695ec722444ffd35956c12616a4b793e2083634d08e0026d8e612bb8992b1fefdb7ca7a31d08982a62f8403a83de6e764a17a1e83cca2595aba4ac23f9efad50cc8600880f3e3b4e323,
0x60d6d8857a833fb57faf47162b155800f9c4d0207f681a808800be9f5202f8f0b5c80813fe232003e3c394805c651b4a0183290f6804929b4d21fb2bb384805d63093a242d59866ae8ab6c232231bd0590941d297250200808f7280b997058a5994f43a012e0f2e2cfe7f5318f363fa024bca612aaf7f2bb947373fc18425d96a8a021b8e3649eb657f5b7232fc374034e7c3474d10a6150f819f995bff61827d1b62dd19a285ee12e505706e6e9cd4ee02d66864fb0e2c36b91e7c666c4686997c8c9620b1cd9d74e34902b00310eb13b3ac93f846c485512271363eaf4a94b9fa40797bdc8d2607a49e1c3049b45c7fba782310d6d11f81c14cf5838b3aa7156a090125d7181dd6194c6ccc0b3ac2a9e3f3cb7a9a4d3d9832d3aa2304ba248a0b8122c0bfd23030a684494285d0a509e73d788e71c0cd620ebc619b0db76797f0a200fc05fce25,
0x510050b62326c8071a50efc3e002968daa04325ffcc9154614403667eeee6a2f7c5ee13f8095bc182d42281e71e4bffc0267103d333e02716e546f168f46ce5c090b66061b04eafdcca0e80e022d100641790293f48e013d62c6e8b0286e33447335240f23455fe5086190f19a880ea5af9e54f233bd25a035470337fefe4ef4430d91feed49d10c40a0316ff7b8460e5769c1058419fe92a4a0c6fe17e8639a66cbe18cbcd206063ce0467c64228f300ff9197e0413564132415a2f10ae382405e767933832292dd2d427796e6d9d4248278a731a7d424d67d6dc137abc95e6d2a1f5523a83c3a91dc2dccc8048160044e921ad24d4ad3090747fbac7a0083df45d3c2858a2f3a7667528105d4cd3c9ceb78954dc3349ea00eedae4ba2bd0d19b00c92435d343d451c0220,
0x66b235c7bc8705a3d13658dcf58550ef0cb521bd02a302c4802e11fc6550983c05ea5336c1a0fbddde0a28a33bd8a737cada096f02c8221896224317d8acba841c190fc94c195fd94f4582446499fc91971a99c512ac707f8568bd012c640063c3081258dc83d0183ced00e4710159b674296ab863388133e398c2582a7d4bc458f2c70b7798ce51181f26f0431b0dc0b2d505e8b05a061e2778769a79f300042612212195a54417a6a3e4c03979491158b6f13188305a78c7246760742870d7597e92641ae1d2209d41f84e4bab46a08a0fb21ca0f1d1e6b916013880ca400612ea8b4aca2031199f510922387160bb2a1058105c9ae648990029f721202b6017840689cc24800ca8048cfd957f9ca60301f7a94c40ea45408da2715cfc30640e1903135220798ba35e120d00171bc22,
0x180eb58bb023674e3d671103e9cd1a14a5e4b43fe8779fe20d89023081d9d1f7e291d34f2f30e7add2cc1ffb8aa0289e17dc6ef12a8c2e25f70f266921288671e69141e83126a3d54fc166ac05a4f40f69638292c128d23a55c8ce0268688cdaf78d5e2430b80f237dd91d533eb23089eab5cc581f80c6cfea49f246f750313249f6bd0c84eb98100d0302fff191cd5223efb06652744def62b40cf308936e50f160a8b11cea820df9c0c77cff0e0c0ddf2d7380f0522081962a31e600cc274e74322ae92867152d49216c70820180dab2100493220a9056c823da0960265eba18d5dc0fc844b634a754da0dd10318580bcc22485c30e4ac4769400fb8b70fa3d146a01bf167402ce60852155db2d8b7aa5c071c975f6988a0032855adad15ea68bee0896dad59a805b7cc72045f5905312b417b6dfb7a3227e2b3f2e0923d6e1364,
0x190b8d7d0e6e676106ad08173d02b349c001396bdbc6e5665614a4c546e4e8e4ca7ff189ef2c981d3988738473e59536b6d2631bb4d6129f3cbd1c111c776260b01c7699c30c3751506bf6409b1228adcab8876e11687409f8381a858c6a1a3cc19d82c578c7c2eb03a20609089f454d55416a255a2f4824c0ec188d2f36f081bd3d064415245042e4a5dc18bb00104230e80063b6c1c8d187e24e04a0b5c3d036a119b0ef847288e51cf3d71d24b258f231277cd17ca44b73954ac8abe97f2259aa5cb3bd34ae0b24988a123038b0c3bf63cfe74e57cb2658c03f473ed98fe074f28cc3c1202a6f127f8f0ce6c61953340de2d915235c0736321ca616021d2f9ded31df22b448c8e04a29a6c0c1c844595cea822c50e1835094d83ea4160d3d70b5c4283e60ebbacc8dc49e16939b5af653206d29f5369ec2b94e84b7b54446a4,
0x1b86c9410a08bdb68029c129bb6f88204ba72ab8e81ebee329120170d34a4380c5d0ef2dc1a8a46411403675d6bb31a4b098a3c0c20cc6f250dc7c06b5ad4461810f27997d1e63a2164289a1d8cebc1a473dccdaa3f5894c5ed8a9d13aec37a52dc69c27a2a00bd940c03405804003ff17d8128b1d40c2f4c0b0b6930ae29e7dc28f7726e6bf1f9c7031053a8a61b9baad9086c5a6fb76ec75c6de56cc517b4fc80c540e301662d874297f4208d239805d54d1165ab18baeb30d5882677e1838c01792ecd69a016110437ac049a33163380a0819a3044dbef3200c0ef5f6eeb21a7bbb03d3ac7df4c4134cfea6240ab1e77df144f4bc444b796d2e0e39217ac7a8ac58cba9945047f9a422e2d825c32cadbf84d36631bed7f8f9e,
0x6f0465e2b237d5b56bf0c8e659dc9932a4b689a4289671efd64c94ab71b05b0f3dd77ff6f58e9650741e5324f9a9f511051570780f74cb2f8b669bce18924129007afd0a8000b0ebc15df998306385186502f708a201c8a8d922784198020987d8193bd79f61984bfa23b582e001f3a87383880408492344780a050386816047cf13dfcc139463426858cd98701365ab75fa019da40e02438c1b343816348ecf7106860282030063ed180b788e988e71cb59beb9a3fb9c6f440037d940d88365d6a6060dbbd0bc8a2c85f4e9da9d01e44061b17bba3ec3dd8d529d565b5aefa03c903a8798a81c4c4346300a1bdb0fdd01ca15e001e06d43c2c5630b358d1e5cfa4702cb73908ecb5a81bc3f5789fb18caa38a06e3870cba995a65ab2375840ff4028b3d8141f592260,
0x4c8090548a6522737e35384023d9f28420d1f270950e07ea2cc0ae90250b50399884d5b990708751b91861af07fc9c8cfc6e83cc5815ecd0299b5f1cc3a744b0db83eef5b1be61fed70c7418101b9e3abb059939c7533316ffc519127de249008cf3f89d5e952c68a81528886705af37623a8c8684fca161342621a3054d90ded27c1ab8526e0c00468b17b62cfb8012ea6143fdacd5e05fa3e930315f00080c586da4030eaaba00012185008bb06b8213ae4aca97eaacd72033274d03c74f72000738610001d04491442f702d021445e59cebc77cc02c866f708547d63d36901fd6341dbd9c331eb4c67a8809a1a41a66d0d12f5247c043025e78a2d38fe6b39e723d329b35e0052b2513529e97ec00e699a8b8028783ee620896bf190b734ae60e0,
0x1420db7a40c677fbedc9e8b07cf5c32e25112a3173dcdce39e454bbbae6e8430b2b2704b2d6250b049250d0cb9986604f948592f5674da7e5b529b4ccb09eecabf00641d4aee90d61d57dd28c61487abad403bef50e6400a821e6643725078ba6ca2e746d1b754e36fc99b655100eced288e15f245ef859749fc3ab5d1bb0dd95b23aa6472b0b76a544616bf3d5a8c9d33ecdcc13a2522b9ee824ae54127bc6ec606a1ba0f6019a74f601780202aee20d4068e0b0fba4bf13638f12621e096c4cd9e060580298bb848afe8dee8c033b9faec8403b7f80c1181f3b74e68501cc920154e05c30bf4ef0ba42e4ea49d4a11d0a1321e359e854c6148d8deef8aabe0a5a409b7334c61a4c6cc4f04a8e7412e50b65d932b814b41c9b78f9810471ebbfca76e4b2e1910ad5d143022,
0x420fc49f6755f05bb74f7c726f6ffd164184c2c8eff00411cc7173e18804f3e942fb143bf370130dd83857e617d682b34c652cbdd39113fa87ba76cf372c1ed05c604b39c82ff8ead56a87e6d0bfa11f1fd97167994382c63f960226b1c88d5cd2c4286056d6a6d0a06a50e64aae8d77634f1c103da82771a1079b344336160589630e911f466c9c8203d09cb37e3fe498610b51c8058516ad6d659909fedcf843269ba4d2d39a840e6d6059f5113aaeb4d4dc1b10abc4e1c9ffe0ada3504fda588909775f06dffe80d16299afc070c8421d6c4ccee1a5c8395d832c0eec8287ca41150a41fa1d12b72565b8c2450ebc728250043ff0404a1e337cd79b7130c39dd28ee39540857b7644bd6875b1453160464eabc87c4e90fe1f6f9c646bdac9d30a9309c60d57a9e8e04965e3da789a99abb81d7e56063,
0x151cd28c2c60f0a9b4a92e81e064c6f652b736821beddb5970b8b48486a90ee5685c4978d46e885139958e5ac858ff54ed1157dc70738434a09a1da9da19e9f7b9170324871f0af50d867affd3181fb2561a6ca0b791560715de5c987cc82d505e338d88746d8e18ca8947d3a3c2395262dc90b2679ab0e455ca70b5c2ea6805ae8c17bfcb461727d4c19e244441a878d81a8b640db34456f01f54a1b91f3377c02c160c02c537580c57492d771da374851663f10fad6590c373f24dba2c6dcb8b9d8216d0c71ec44868f1ee12033c98d766b94dae9690bf20bb62431226aff8268f9a650752b5b4fa3917e7c85e0da8c20373e1a277d61f42d98f48cea4087a3ac522fb58c2786778afd002240b6d804a2a685402e83bf3c40dbf7175010e0817ba23053d92bc7eea87ae8823ddc2800860f3d257ad92157b793850b80f5f85af4e4,
0x18ce080b5c09485d2e7268d8f38651c439e044c67b4c6326e2313824ed44146c06ea3b360a199f380ca90d6716884281dfdc3f2230a767e7d2a1696a39c02657e23ef54f3a89ba5de3d75434153d7b8efd168e8f99d9e967c584383037bc73268354b81a5d8905fa43ecd1b0489f17acb611002447af495d35bdec826ee6f7d4544761615058980679a319073b7446a08ea939f945c785e918409d0a212c705b30d4ae55d169d691fe57655b6a6f3a7677c38017c9d5c1be807ee0278468539b96ec2a8e7ce1c747862f3ac40f77a17ce20a7288e89ede9c23c8b9f0a8f003fd1eaff1e401bfba0aff96010adca0e34a00e3a4771b181c842db8ad4028eb13df85e00207309a29c80cb0c5203d80e0153f87702abf346383803386759d1b0065fec147f822c23b2d8d03edb1086e0,
0x62077c926ba4930de2b65a33a840005bc664fe00ee0e4a80e046e0263598068e60c113802288ee2c1900916faf69c1e1a53269b80046f66d3645cd37b57c0583e2c4c20482a2fd661675ef9c1591982408cfc4b414c178ec9cbc2c017eea53e76007fc7785f0f3d4947e4ead94774442b8255c1c83d562ff8f1c8fcc4843bb82482816fdeb7c1d12206bf417d59e54614a3d24c415b3f40e3b6ba98c303dcd580a3189ead146bab816d34c38dc55b01048799bd245b742eb67572fc6dd71a09cf82a600062e5e0d32abba002599ba00a8a33207313783490e3286cb13816ee43403f4d65b0f6c838d2919a027567985f2e840307dbad6228c57ff6d14227804e486772aaa10ec4ef5eb89df8382341aefd0b277bc0c24a6a1ca521039efb2b305a3a9f,
0x1284d13d8f0daf1f7836c80274ffad0bf1f01845062de64da2e3d13d251ce917faccdc4dc40060d9a4430080e35715dbba9871b8ab385e2072e1eca26f9c360040a0804aa47ed4b5020e194d89747836d0d017450c9d436e901d24523b139774e617f838917b4e32ac675305c4b71067781a5f33d2c5edea50a1c4d18958a892321ccb360977704b95620183515955f67e2f6ea889da2b7421954afe492910871ee608a6d1c0b4f922ac060859a6692008636cdcad181ab187e30b29100004f0ce03937e94c0097cf2c83808f36130a7180c237f8f2c44bea0c2c884ac3af7f8e2f248d72e3e99854b104f269ac670b03f9087955f1a00074600da0034c62ab69021b9ecb987a00cba554f0c5bde6d7a6870d6b49e394edf5caf74ede2c6ea715967a0f9173a42c62,
0x725967e7f7d1784cb0cb4813c612f22830aeaca3a3068468d2ead914599891013a3056db8494a5181ae30fb5ff587e298ce2aba0f7a5becb9e55f4d50e7443d27922a9e2095381058a247a36e8892f5b63ca2588cfdaf6e7038889cca34409c093980b390a9527712563d59a8990515efd74a5773bcd0731c747ef2aa14bfee0866c0e437f6e68d03a8c46b2ae16e7cde383846f50f314c40caa75b76721e56fcd8a1343ae6985a14e54db039e147e0de0a4ca8acc0b97c35a3d567863ca3bc58ad65fe9bf59525a97651d8a825d432bdac0dd903a00607dd3a8a02c8f6e2257ebd24426423440dbb2707ee13110b250cb7ab666548b5884734b73337426c757236cdfeb3b211e7b119f9398077311ea3f69d8b8fd188ef0e446200a0aff99c00007a77753fc798305dd134c39e84bbeb8e241e29fc54461e3ce282ae39be5a7e2f48cc74443a0d17c99b8925,
0x7a1555fbd858b001623c5ea504a83e4493482638ccca3e0c0dab41414c815f511e1a5cad2867be7c180390809deb8e8a4880e3a4bd8b3703dd538b7ab86631d33c890c0edd9caa87d6a4ce12426d4cb09843debe6452435f427426a39c88b5cae3a2fb1b22c17a33902a0354b1012af18693c25cf277ec2b1ae5750f266087230a695a22bd8475f60ea815215d329a69d91228768c5b50d292c3fe46056420a5a988db01b2e4757e6d9d6a520069ad996cf172b1c63e0a1c4f87b9738b218f3b4d96d04269ff9347204c820c854f873c6c8c27a87a0be6817987ba188b85cabf104b5c81a3618d2f3d6d177405031f05aabf84685e501b1a01788b6e3428d3c64d256fa9142afd042e821b0e9353a000598ab205d690c3a038f7f822115f8776684d89eabb4c08017ef8388440ac8383e1721f10ba46825e9a590f669e3,
0x6d269cf9169673af4237ac3763e41e03ee262b8f4c007ff288d6e10a8b2edc0901f2f256d1c609a0a9e1a7c4b1c884678c26cc6062c36fa4f8408e1775892a93780983ecdc7eb787da292a4cca6e1a883a3ea860843283dc08ed05a67a3aa39d592ee112710a35a272fac54bd0e9d3e96eae3e0d6e240167735944621572e7163013de3fe4c8a1a51e0a569996664c4f0b46b2d94f09f422288d875c5c35078c555d817d4f9eba0127e7ed858e1d07482f45cef4d3ed6f2a727714656120ee6b23a2014161802003820c8e071b933474967be52484051d21319a000b0b0bf192c02c7fb15400200ce305fa237c01e0b223421814068bd0dd44e8facd4c4917dca3e21978b1464783b09c55c9b187a80e5c439a0795850206990c2edd5837b4205403b0b7212a7a01a6c10bfe40ae20c5cee195fed92a367c93b2852500b09ada1523,
0x1ae9071e5bf4c7e082cdb2bb2e0c1e6dab2aeddcaa23bf1a8dd03fd9f1fee1ed8e56731240418b87395360e76f0debeed4851aecb2c6fc426bc002cd41c1d8781467af0fb3ebb18f18389f3b19163fd559c162801edeec19bcd6d720f2bf0868e58213478ae5847cc7506465d478000dc5372032e4ad51ba81ad857d93de5cc764b8eec1a596bc9ffc8dfd1774e85b41802256a70ba2e020a488fd44881f2c0caeb53a06897cd0d1646d2d2ddb3e581109a6c1bfa85e4c4abe34a1103eda537e812560eca47614635ab3604768150a1fd40f012fcd58d35a0eb64f41871f75176e8a7baa0365aa6ccc7d73be3c4f49d0be0cb7007619a044b41da3d5788f43d4390b312ef38d015fb65fe717624aa46eea7cfeb3a11fa5c18d7cfff3820d45b9f7d308857fb10c2720abef2179665a6278d70119d158580795e374f80031238574bdfa5348c76cdf25ce5,
0x1ce99524b86a9e2b9f88b9521496801ba66b0dbee687ca19dc69e3f6e4280b73a78d653d2c93239df4fe9fa738857b8bd71e79b1584b4b664961380d9d92ac138f62d6ac102cb3dc38433301d940eb69f969aa39b847d4d59d573e8e6765cef2aa5511d3830c412c54653435e4a4e3c61689dfc30e5a50043508dc28dc50df48df0146c9cd3821beb0265806d89f7eb800e23430e81d76a24cadbefb266509660002230dd24b6fba8802e7e0f808224c94e4e800034598f935296c71ff0c3c27f8531688cacfbd5900b03b9730d5c15cca43888521c0f7d098255bb9c2ff8443a88584510beb3a36cdc60809b47a756b80f4c358dc79837b0069a5b0c55c68b514316b36e6946e30b3d7d456fd4bafc3485b947dcb54d857b91f39130854ef5549a6ac169e22768755c690d0ce14fa1778de27355c89957ea88c80351ed6f577483c29dcd0c2ca5a95b95a0ef454d4c6743ba1567,
0x70c700069e6cd732c64bfa5f8ef38265970fe1daeb28c9d70da60a6b67c4218a4dc39a9ee184a1e6dfdce04c0a6d4d6800008fac6e003b9f8d88ae821a38596174662358c240f0cdc72f8367b9f861c64712c52d75ec3c1fa10c21b6b44ff6a7287d6002a1e3a0b28c2f3308597c824021f6e1974528c1586c1ee7027bc57f240d47b933b09bf80b98c6a54476cb724fa09091a16d7bb5044bf497cf9f072b516d7c85092a07a9fa062dc00cfe64180010902d20bf8428664fe1b592ed96d21094de14f512e6df59fcb2ee8486ea0c6868d17a9c9dcc16956c5b1d6937fe0ba5d327e011c777b7c1e408d42bbef56399e149363aae18ab80752c87cc2e6d2ff5a45504719d34c2d905f181e3e93d00e4202468509597ac7d2d240bb3e5b9ae0262b6173b637625badb36c465574e4b882732577e3755cb4eba942ef90cfe2b4b8f59cab07b73f7240a052d1d61006b6170da6181db20d53775a0c3d0eeeae5ce433eff8d1f169,
0x1c838a16b246bd4cd7a73b265c776e8a361d2d3222ab636755e260719ca79b33c573c4ee2cb1b02c0bbf0002965e2fd072ec89aa74dacab30c0ceb1f86b461e99200055df7081af6f0db77591bb8a84fdc40bb0b4ab13ebdc1e1ed9234193ec5b8f50a1b7651488d6eb68fc5a00680d8a68015bcbe9e000360c54885cebd15f0c26522de0600f4931cde09402c45a08d239a2f19aebcf607813fa58f9a029e243b010e00301d6409650700160a59c202c8be76a031bb54e3410240254831d1811b70e504d148557033687140285f74b130ed52cd5cc92283986ad041a81d340ece44a680a7784293d39e83493f0db544d61e2496023b96750128fe4dbb6eec78515a1f115223e488986339bbe740f889fe02cbfabbb97270d493f5ff809668e2d0a2f203f65b562ab84093822d9700321fd78d045e2601df92230f0153b6fbb2e4e329509b0c3fb431bb465,
0x1ca7c0a1a6400560847200ca7b1414b0300360852cc9bdba497885ad16f6800fd987c70929a56e2686cfa2f24f694b8148084dc5c30012fb2e086ea1138fc0472e37d600bad519900084772881a933002c78bb25b5e02e9588c900680b6f880dd1269a400658842203cc73f69b08f83e0ca91b30aea81804080322e723005509d16a3b9ce9f0f51158b9ecca2d024a9dbb09e6c011811a6d06b01075f0170870525d226779d8034455d9cf5200e77be6e7c8962322bdb9c0f3fc79955883f41e73d0fc160369ae1e606d50bea62b18c9cda071572b8aefe41b2a46fccba019d58b8f75c0640b3a5e9cfcb604e84111a3bd66f1e19d79cf2b3957ba04bbc339cab604641fc9599b1022d7c80ea5f68ab1e48e2c0bac76703b21e5a62eb5e1b6aa060ea97c28f6d104ee552483aaf7ea6a0c2e18a48eed411c87272344e8d849a3f1a47128582f69fe4,
0x56802eee89721b801de213254b0723ab7c5f8998d27ecec1338513703581c471bd5e2e14aad555a2103941d82180e00af1e91d0df5874f14a19c871823459786212b40a45d21a73d077177f273c82a13e14bbfae7806003852b77ac321a06a33cc878eec424a38785e0eaad70cad6fb2bc5fead917aa9a9235e2b3319b0ba202fb8af027891c01c2e063d9f87672e4a20da785089b9489fb2a9564a506a0334d3e9ba4b2201801adf20cfb7c692902796c5f8c1401a6c669c2471c3fd944f1cd3ab36c18326a772910d2821674f1295357061012f1dd18d6c79fc5e51e9d4ad3cb1047fd304fc6505788f64f802a2cb338d150bdc9ff2111013f039f7aaeba928d14d9f9d2225ea0eae0ed1f44260e4c774f2004f696520022eb04e004754c5a0163c620e0bb0c950200c4138f200f3db293a12cde162e06a53852ed65f81d23,
0x78b2cfb0441cd64b3a75b584a346c049efc9ef54eba59ca329d962b4236539b65eebce64ec4d82912c013f162e18e0445be2ab0921f0fd3f889a293f887a09203b00bc494dd1f6e8eb84253d27a21761de4a30ccfe996503fc065a38c9ed1d15399dde3e1c0fa620b5e475b31863eceebcdc29cfb67ff4cd0c515f5ae69a0a341ca818268f2107b41d213ae103638d497d19702ee3a828c412d0ae9cef457c495de6e4988a40d73dccd0a7c26367a8b1c62569b0a0cdc7cb2295f3054eaa2f2c1731781e89aab3df2fa9541f84bd5732d4581c7a8b83fcc885d94b200f4418aae8ffbc57031171b50208b639e050edd277b810c3a67dca0fe1047d78b30c80159022fc2883f6b22c4d7e68ab677413a27e4b430c2d3aba2dd113dff2875883d2b92539428a9288d5edfe7c48c0748a73a17b766b62faf731b87d6b70c196cf6ef2c709b83a933e109567e75f6a8cb814b96dd2ffa426b250a294913502f29,
0x1112d878ac686899eefcb74b2bfc3678cd89671f2ae331a951d8415f593b140db627400d71b8812f59e41c9855e3fd26fd13227f720df76da86148805aa79c1c0efb052ca8be93ae983ca6124278c537f0bcfae8b5da2c52bd32a8cdd6d822d69e577a0c319efeb0315c3ce80770608bee3bf12672aa28d8cc729d2d315bd81d9743085f46c5d2ff3e4c68994a9cac31a7a5e1da9b482524ff3c150bfd23daf590e56ba750de93e29b260101751e1283c1852145e24f7423f4d829da84c82227519879b7b2ebecefdad6799346ec00dabddec604a9b7199b14dbfcc995af682b7d315403550b5ba16d6131afcd823aafd8c5d1e17dab151535a28e41b77dae6187cfd7604912bd2edc7a37f8756c1b4276b6cca16c280b194eeee8f452786eb4ee267c2a36033c635ccdff4b9ac07624fcb83532a9f134aa0fb64abe63561a80b629db9c1dae9d1813e3d6b9651a37c16a80c0bd31bf6d88672e28,
0x484f16988433d4ee3f5a02e1905fdd436c58c3d35f5bd00948d871b16bc0f6ac05962fdd0091b0b24f23dc79b44366241fd9cfa3c9db8ca7662e8cec83f5e46522c5e776d800d0b2a4137688257ffd83d1c0f98f90c975b3ff85921af34dc84bad238101e01cda6a80cb85dca72181f48006788a3cae8ff9bf62288c040e1b3a0c95151df45f5878e5bf028d29ff46d1fb1bf9fbff1c908bb393fd34d9e00dd70502d7e594ae2b21aa1c4878001841fcdb9f5d1f925d48629011dc763f260fa03dcbd1b43c4d94093c9d27e2949c4a21c00a950b03b3901a26ab7fc292ddd2fb8b08e2a7e13d704e70731e8e8966164c59afb7c625263f339228cb9199aedfbba41df51f9d5967ced442d85bfd652e9f2ca090456438d15886836a8f1c219d68d5cb08f6053a87172acae6578dad8d79a7459561e35c605ca24079a503a763ba3eea2dcc0f63f0837381585675cb0e24f4fa633dffde3c368,
0x786f583195884f06712c39322587fb576e100beef0b3f563906c40e371318ddae4629d6cbc1d848fc45e0025d0222d0150106172ef78f63022c8ef45bc3271b5399502b91dc6467c342eade57e9fe49618df2f587b5856e0bf57243b68b4536a29e8d608010207926ca256c4afe5380a38b6279b1f70c1ba9e247c0f16adde6327d3da541cf968eaa538b9e4719a245d30a60cfe0002f9d95d0006c81224801ac95cc45d92a8426665804b88a05050b2d6be98a7f444a3d0980911da8153d287a7b278ec9181accf5028b70709d4800cd0408aaff0397374034f43831aef0eb108b26af983116923555c899fb84061b6c0733e17e440100053d8ed5410b98022858940592e8ca28ef899ef7846a9963ad9ce60b85ad7abc5f053fc360575c3701fc1b6603ea14024028d412ef94e23b3f7be5dda00ea772231fa2f99713852841f910df14cf86762e20c2a887309216c65a40069f718deca02b3a191f2e6370a15dfe1a8,
0x1a1662ac35644e040b03101fbc829b01bdeaca80234619cfe314af52a763e509614363ac6a405712ab488bcadd9e3706be62609de45ee14b86343c7e299f1906a0c292caafa50f07f8bf98895d4091cf06afa39436c9e44feba20c632fa94142abea5ff3115775f463414eee944933e4fda51563fde3453d02d8666f37b482a393fbd9e452941a3094bc7a1ef9cf634de27537115c6f382cfef400c6f12ca3f8bb0f8cadf4b6abfcbaab14ca12680af477b7cf992c8789d794d6d1a86a9e12e08886915979f19aea47d50a0d288aa66c55f4f6d57395190abf90e94840058c66306c179a5d0abe9a0805e23a6142a2c2ba9fbda3e2db552bcf915ee83a4b9eade4618fddbbbc76ab758c131fca8ff8dac4535adff4a6f4701edccfd569d6f302cc255784ec3d3a6b89153bddff70ff9f1c8ee5d2fdb6ba31077b0f67f105817892a9870361715b7b4703a2d89e483d196ef7ed831c0ca5de46e6140f6ba2a668,
0x1f0b5b9383dd083ba76666b5436266b0ee5d5607781c5e8d2c9562352429104cf27d485b605ab872ac1372f93584a8ee6f6797d463f938c4ff05430543408a6333a0540fcf71cf0e952b4083c7acf3140f5d247badff9e0642ea32154efe4872ae70448ce230e0447c141649b78c5b58df43b479464881c445b7c8ce0b6d16848a59f4fbc380bd8516f641ae27dfa6e0eb77a309d50545aeaab78381b6b5b0bce2e2acf11ed7e9c75b23cf984471bf2d9b31051d8fb5b5b7140859bb496fc1680a30422f0f3704b825252eed8519de9a98cb6ba1f77f028972f180c83e4f86046147edacf70f3ae79b44e315c0eef6c8b0226f3dd9dfb074d2047fcdacc88508bc40f1c5cb8692fa7c9bde5d3dd93c8f68955f6177bcb8d4791cf36e68d15a88af5b5a8b4f0fc04413af5d9bf847b6b879141e002922564d6b8a11c7ed12492007b2616189a846d2716da8e818e6276d05942afa6de02c89013e99a0602fb96ae8b0fe8,
0x1081cb2f00071a1c7888b424b257ea6362875b7e8568714ebc4db856ac3d0ec8cfb5e35c2c585f1a8438a0db67d05e49bc906f58b45300f83223c53cd638e639d52228f573332b104d340bff2ecd86203228932030b126af38f7e02b9e58c2f1385ce070da831e8816cac8b2231812446d405c8c30a039ac0c5aa680d93007f2db1e8eb58007193a320c05e885b86d054995640abcd1d4809553964b2f87f901e8780d461aee065a8f4cc1c5e4487653d0b4b8ba7c031f81641ed12653935d3f44205d1479fb6126f8523e54438d32289bec627720310f9a788101fd4f7f22c26bce18bb2e7915a13a138bc22500e6a27199cd8c00ddee6d386b84019f9753d5b5a04c5f5f2bec5f007bdb9bcf365402dc02fdd7deb0019759dcaa0870017aa6eaa87d0344de0a9cd245d7c1f2cf400516064f3509003578fb8cfe1bac9c7f8614e5a1cf9690638106cfa22e00b79bd499f6202b427d7c065,
0x1717c2f0d18193a3747ad13d7ebf1fc8fd805d6337f7ec321c2ab23463fe7df6ba0b7b2b52c398ff7bf20304bf8657d36085a68aa7142022d61322527a94464384d4f80aa0990e09975f40e09938b6b65179b88a35962aefbdf633ff31d1bc081f889ee8a13cd4b57f3c8238c0e869088019928139dd574f79194343dc63299709cabffa5533538a95acccbc7234c9b0f9a1bdd3b4125011099108e51b80df38e3187029578e0218a9e7782281cc20b5cd503b4e0544c15d664cbe510b66ee2419643f641231434b7e1c29e4a7f158f85f4d3ef30ce7637d6c27e988e440f6ae0571c5abc68911ee3ae5b33c843b3cc2e8280242ba16820c0365fb06ceb1e8c9f25c92547a7a046c4c08d6f855549a1b3073a09138fcbc0c3072b101c96dc6ece909b28c302ed558a534c57e960d13ab16bc12a4f8eb49ed45f5c3a4874893ea1b4bfabb055446e92d1ce86ca7a735d26,
0x10c1f14df2667924109ac0821ecc4539ea01f9b15921e712e838ff78320946bc1d20e803e7248e3f460f22238f7f5b6966a0a434803c063f8ffd9a84b476e9c60e64c75709077674d7c7fc84d39c7b0b0468c8fb3a8d8a0463217772bb7046893974fb0777c934aaba4c81624329cd21dea8c1a7a60cd9e9c442cb7bb421814479966aa860ac91dd398f70bf08620d72e09e26debae757ec2b3c862eff7b2186498ee779cb8fe56c00072b5fefa176fb26876eb4fa161296269632dc8696a22427a9da058932e9b93675f02693a271b0d2e16b986c74a552015c3f36818580211245882769ab4c0ccc384a1b86f75feb732debb8d6644ed84946fac92e4be5bd3a24ab9614bacd15c41d42b20a0e2929689035d9580a88cca8053a98d5c8a09d240cb78b6149dc9a8278425f1676ac6c5016cccba8d6e6f94142889b818dde6fdc6d9d1d0e9a1183f2cbf911a836546ee4ce1ad9a76e7ba21f4a7bb6b300852f69aa9,
0x4477291f372c435526adc6a706dc748c2c8c402e6d3e2f940dabd1d39ddaef5fc38efe05f60a28161f249d409cff03ad4311f60281684a08180f7a3b20c518cf9f93e32fd9fc4a9808e5b4e3b325d3488c12f1719e3b45d4788b0a0d56a56f1304c503bac929b2d024249dbb0125804c00c7958475c67bd5a29f1887b6db5d4e3139e5c1c62ae2c6dc017041602ea9c1ac002fa83aede7c38689db00a9ba2347396a3fd3e72584fce0d42755f5551a19e199de11fc168f376266728e5543c3c8052095f72d799e46e871a25bc22c22198a8178e8617fa920ceb02d8080a61af18e060e02489c965ab5dc225f1481ae86c2929af29ccee2ded6009cc9363b9a5095a7f98371465f1194185ac960403b1aef3dd0da00308189c0d2607f5f7a354cc1de3b006b11032cbd540c05d004052e7ca8b68147e05e954e506981ad323d0040e01dcf3682c98bdaf2a0187957daf65,
0x5201b0f6aa543723eb7b318e0ead7e2033da03dfd4b59b096b47d29da8afeba1aae58c4a3683050481ef59d30779e1eeb4d9cab3d7dfa2848626526a7033772dd7fc502731043b6b0235005f4430669bae3251d76cc5a6aea43d3ba5547c40d66287af5e69f9d22c770500f112766a3861055110bf553dbfee39bb36eaefabd8e46bf238e222ecabb13866d955ac2fbaf1950f869a2bb283db69c0e4669bc527dba2cd0c09ccf1838eeea83d49ce429f9c5cc90fa3f625a1a3cf3f06ff74b88f8a622212904009390bc9b9cdaf7854e814bd6eae5b5c387c3c46e8df506900f97304369bddee716eab22aae829181d00f32c01fa8b150df1fe4038fd187821c591e8b5504d8aadff682083ba0a1e95f0e5dd922e81ecc93a61460706c099411646f5bc8688c4324b48a1b051bb56db42864c0fd9b24723a9aacbfaf07ec69068b2dbf4efa1f141002eb458c07862a5460d31c16282e8,
0x183fd8ee8b621e730d5cfa8138884ec4a000b7cad5a80e8e1f56b1a0ba03aba5bef13228c7f5f7d711d241146f5a46334f4f9311da97e589d7483b960d06979a55486c418da8b9cc96e8a8d786c46222957a12f9a151ccc51d9cd562c07d0c9b0b1054becc56089e701acd6f00a25da5f8050eba7525822c81934dab7cf5bbc4f586ed660a7a14800617c91b2204778c92bfd11bf2c872006118cb5fd752d4967ba99c8ebd3bd67c318dd86944814c8cc0d7e028aff9f293488196bd8233524407d181fa6759ed4156f9e6744c651bb6927068daaf311d6f377560041e8ad7820b624c15e11468ce5f10b3c61ad77d306bb70007b225bf1c85bfd34dd1897399ff677674f6e09a5d1a1c06687596bd140435f9812c19f1eda126ced4570e4a84b7d283437f20f5647c60dbd52840e53dbc72c1b4d46440ccf03324d619e6c8e7f393f26765b7f90be9d05cb61274bf6ecc2fa75e27b52add19d1b4186c9ebaa1444eaa90703f42fa9,
0x18d694837607179fb8daee0273263f6d7839574f8f1e26d08f45804b410f39c22583f04145d2295f1f6e83efc6603787c80bb8a45c78c2a199962403c4f6ce116db816ac2ae71c81783b74dc06c0dbd350680aa73ed1dac11d58ff5c1a04ab418cf1942a99dadd0a4ca7da97203c69528f260a1a9e49e4207072dcd9c901b873f8e890472855771a0efdd9d5b680450c015146b7d653fc7be236e88c50ac79d534c1b29e12eb59a505905bf3f4e8886e715dd0a944c16e5af80dca1b1e344ad7b68d39b95f97434ab27bd738ea7e66eaea2e476063670ee4f484437274bce6f65c1ccafdeaf0101401f52215c4c88e41c9a0bd28d01efd938c3179e8cc480ed4ff5ae800d0c8aa81cad635ff01acdeb9a422b3467c4d919bdb1d310f679555875d8626e9fc9b93642710020fa781204cd00cb521,
0x532f6f94c5977a1ac050e8fb97e270800a6cb31c483ff481a2272acc7eb71f69a3aa8d0b52c4113e366090df01540f5c7481ac4583f7960191d9f3d390328774b12b05a28048d8103f8391de9c38f7ea588d8072f20c84860aabd3926ca0e96f926e480d0b281338f093c0b7ba06f6ee2635918dc0a432c059a627184a74c33564dc2302ace025336ba498b35600f1b0db7b1309c9306064f29cd7d8ae9f7884fb83c13c7721c523f7b6bca32a95216d07b2ea6990b02c244dcb44bef52c452598cc6ff23e0986ccc8f3978cb0c5c221502571434163a1b65b76c2add87c7684e6012ced09438d475a2bc2745740f0bf6d88096947404ae1d83f180492e3e660b28aad6c1ff0308a7368a7dbe96ecf7371946e465cfe7e30393eee4335af5b3d45848b72efebf71f5a2485471608d310e5104e2,
0x602d1e97f1e03b4396c30fcf34cd68ed7e6e86e03de962b5870b1473a3b067b82eec4357d4758fe27f61cd3ac3931eb2b766487dee6c2d5547d72795b3ee11eac0b870311948a9bbc2207ad2243732f045f7027188a049a6aae2ee49e9da8fb492a759fa171c1edefd85fe313bde870a6f06b68333d710eb35eaa37b80fd5c2db2061609cb835d086cbca2b96695e5c2e19f114a23f5775d4ac4c55ef9ae76bb3cde5702c17de00c9958848049470c6f7278a769af027d57e670d80f4098673121322c06041e7d6776a8f1c6e636d52bb2c1daf8a61ecbf3021629fc25ce4071f440dba034fa2affee40c0505a69a63174c4ca6635bc1ac609cf667544250bd6b60610c0ff5957164187d1ae3a3e92383021c257eaba5108ec21a1a1bebffedf80fa55dd0b5fcead63087a27f9592eed19cd98973994ba020f6a014c38051faf81200ef5fc18972c7053365,
0x62e08ea47a000975e0229d6745d60224a744e0fb89a2db4e9d946b89147d6151bc859c9bac3c8e934e7e4281a2dac372826ebd8d33c31be362916fd4e0681892111ca48509a98d3d2f48c0e047b2cb76b0389c59e57784317b3c4524a4d982946324c35ba8f83bb35229c8c1313b577ad431df2fa40c4c4ded1018541c70c6be4be89e7b9181b076a4f4cd347d87df3e479c17274def3b4a1e231e74c9e3a5d9b464f3d66c74c42f1e0e12971f8d2fbe93c1f6d4e70cad3de972f71efb6a1661943ecaa20008bfb61784ca208eb9d984600d95624958fb03942164c66e2f2d4c40b9677feb348c98998e63648d5d059cb8a67018b466166b90da636433e2ca00281e59a010d36f015b34041bcc901b9fe3929aa02f9ae374e65289ec259c2a59683757fc87d910a6d6685e997d711eacfc84a3,
0x6e092203ed21cd55e0fb1062b7d6142d986d52b418e2202ed62c2db3c1f2c04340c10ac2bc37e3874b788b027c278f962a54f800ca3530f8c4a7ddbe14940baa0cad00d040be45098ac25ea38d515682b1e252b88a224ba6663bb000d7fdc3580f24d17223a9eb8c2de665114f9452377917ed1927fe382a78e28614432b7172b5d47a614ce628636a1547ce649b11823c43a0dd686ae6eb0f19d4e7aae617a6a11becce5b8601fbb4709507ece8edcc4dabe6232753f2c98ab1fb0867aa7ab944952151ea4278bc5f3a1ae042b5e86a577769271530c856ef75d3c4226e079082473f30d7848f988faf4058665090227b4d00f0f2b206b6b40fc33a79a1419922abc456aaaffb732e28f769d73b35d63eb20be6a6cbcf2fb3302aa827a11b1532d3b13a2171b290361bf7422e94e2213acb8b7883270d4570318bcd8a1cc221fdd8f6c82b1ad768a5,
0x1562ae5d29aa867eec7a9a89b230c083896be1d9725c241a29edd209a40eb5ee4d8229d34203854b2287440184644013f502c17dd09f89b264dbc32ce2c14a0b0e856c91e7b34fea68891050e68b76ccda11cc7289a0dc58f11ae96f1ee144c201523484af45f075416454754bd462aa990654426062cd1af3e1854342b5b56e80dc76babeccdcd946026e9a378e6dc813fd6d1f3d791eed80850224a0b0ce7527f4e478497652c302299cdde0a226e4412ca108b73cdd3e2cc71ccfa5d3c84600a8cb475e762826c4ae0a609498a03cf165cea8de363354ab5c65d531f3d8ec269cd35408f2a2daf44391047bc36be666aae0296f10df97cd21e9361de86351cb291ec9b73d0163120e84a32ac10cc0d425c7a12f245487a02178fdae8453daa200969d42fea84eb25869d72c7e9b04015654fec9178195894c0b55a105a0a1e764384b22da677ec16bd91ba3e599118381727,
0x69c2aef96f0a604a2cc59b3eaafa5c4d6bc7509c9a9a4229e91febc047c80451d393048ec35d7c9617c0c8b5e7a83e19ef0248514901d92dd7478e96f54848bb7589c460b094d84fac7b30589b5829d6202c4505c101869104d12ad3401cfa078481ba9e8c313fa2ffa41a729ae6dfd48e5ed4f9b3c33f53116998de37a5286df7b1437fec381ce90fde8b42ce9f3fcfc7f892260930e6cc5b62487a62475473d8a81159ef2239bc161210d8586895f41a35562259787081825d6c72d58aa323b2748646ac7c207de38b9f2b9c46c4a2eb56c3a053fdf49a598ea5a7f8b9d52fa083e93ae01cffa508b6b34d59c114eb2d54ffeae408332f792b27872dfc494b0a55d311dfd28882f4a0dfc1c9c909003d29f0e410bd8e3582f3a5af05b3f08a086c9623b5189cd37516cb6fa8db9cf020c016c3a62a941e2bcf6c9bb8d4d38b8f4fa42ff315dac65ad1ba35724f3255592b6575cce91cf812c64b01e11ecfa8,
0x1a7439c5282d7f2b77695d8eba815492a71288f61798cabaccc35a718d284015290d5f3f8299414ab770e0592b652f61b8979ffb21179e822bb42509bc04f43035fc98a383cedf338714497b4e515f758b4cf173f65cf1dc72d9bb746e17513603f60819d808c5cd4c74b8bcabd5806b5bee413f54744401898d1a46138cca4972b74b8ddeb5080f38aa51221727dd7c80ee2bc42f4beb766b580ee96bc8e035a4e900800017a226129f0a54882e32af83131dd243cf2236fdb57b8120822da7488c2ade8252396bd36222afeea1b8a3ab90202210589a2d9862eb7622c95bf74f081045c9522a03b49ff89731eda93c390079895c61112007e6a46a9481b41e3c86c68072f790110b400bef57de9c82287e8af85a201b85ee89a516016f378f3c7191593ab8727352d7e2c82dd795113b7014f8b8576989806b358ecf2b48105fa7df5f3827a19a64be5,
0x4c5d93cb4450905a31dcd2a143d471d5d91c04b7cd95a884005c7866a5ee8b3dfc316fa64afc22b303af50d49bb1b22b15bbdb401c96ea484f074328c80884680949ce05d9506554478952d89235c79a2bfce8e6958833e26eb65c1c984f36f2601a58b68a1c5c5ca948bf2f7f1e41de62b28a92f350d278104e3ffd7ef9d3797a3e5ff0c186d464405185688b26f004654bd09e7b1f73feab5e3154c947f75e8b848a3bfc293d57d90ce95b216c29332f21bcdd5382afe7160b43ae286606bbbf2c99f2761b3fd1ed08d5256a653ae1bafc6b15f8e5a673112b957e74c4275e2293daa9003a69e2ede70a216b58723dd42ae08f626c9a9c7380d4521e6328743d7a587aa5aaea49623f0ddcfc44c7f089bb93aaebf86b68a5f8188017d1dadeb984e5b3081064e58068d90840c482c79bc92e0f53c2ff182ac6d5fd297afe2ccc8d3fec0ccd25,
0x11a00ac052113f6e57e02424581370ea45c051b5d520241ac17e17689b19350852b703381659f48adb15ab37e20f6078cbf6ed4b30403e4b93d0e01bb1213841089acc2416070ccf37e7ba1af12a8dd08c8a71bfc37397d841595ab567405345d6c892f909427458aab144c156511b4cbcbe8774d0fe01c0df8905af4f0af727b8fdb7cf949bb25f6b80b8c199d8311af8308f493d356ab67bfca5400488000fd61c842532d052636613a6f91974cb470ee7fc5e0dfafa9cc8807f98fcf3d43ab8b156429d4f6c9057108983bbe58d4fa8f554f234d19e71691375968d2f758d7b2db523b684752eba8b50f66c2abe7c6dfa448dab2a3683b73ea9d0daea04432a968d5d9f09843278c6153d1ac1003c40964f812261616406613515711bbde84db94d8ff4e8519e8445c1c6d3dd7fce8107aad5df8ac4aef89e5892714438a97e0f7684a65480f5fbb4e483018b67204126,
0x186713b3605be123ea596c0870ae958986911c1d3b511c957e03e149eee24c637389a1a5de0360bc138b9386f992db0acebc09ecc17588098a69d255c43d67a67ecb7c634a5e2b8e348ef43a10ac9ddcc2ca359585db2292c180c66f72ea9e819bf670cc67025947edc5c022f2ad5465fe3727d2efe716951f93e6323aa5824a0307195ccd3c6832dc824900d9b8cd0594e5e76920a0d80e90c820c005d55f0e748d2bc1b7a68b85580b762c954b87cab791a14e07a0d3828fc64a1a5dfc0024431b665e0c38d76549d27640256420c45060e63b726eb0b7f332ddd64e63d40d4800ea5f23ed63f0d6c1d06ccdf4dd77f5d288fb6f8d484242ab741c1318e90f328c9625bbef61da30b0ca67a0d365711398d48253cc219e08b0d7a7b75f231a143ea252e908991dae19d251cde1b45493c973e0df1179595b2b16d396ee101ed4316dc8a0d76ab28b0ca68b2e2d043a318d88695b10b8d7f9263ac534560a4b48958bb428a2790b69,
0x188430a5d04990356091fc184f30ed3c03e735d969572ef9789be2855d3ec66e5902342c44779d2b65c676fdb60bec2c577d07cf3e9590d907939836b70fb18cb0754683381091f5493aed008bd75a1371866aca2625da4c0a1939ede541df488212411aa697b97d00578945a3ea674fc5f38b72a00aecf487802401a8ec33f3f42a2c40b7b44c01fc26e3440885c908a850e01890a6933a9e52bb0a556c0b58959cae4858285c82e540683843c6c41e867e14df100aaa265b276bdadd6df442382ac016207ac2852fe7ba6207b069324ff0e3d1a9bc76f997821ccf14686b4a5a97c3f1cff1477298822084faf9b93709d64c8c8c3f64e9a9a1e0fbd8051b98fd798829ad3a89a625ea9f2adbf987f25ae788c7a370fd39c635c8104cbb3a44f6c6bb77cb330c60f82c3860eaa0947964829131e23baacc710ade70a8e3a6a5a27a31680d1c0df10244b65e0f4a5,
0x4c18e88e96a856c4a9cb42f4508529cb268601fc7cac1cc380bf83805f11325ba98209794dad860eea20dafb1b31ff9e079879f2c718a5535fc8b7dd17a29934c78b3d9a52b42c13237d5f5cc5f764903cfdeaf0cc18bc3fc3807b4a8f257e5da505d37a884f8ae37167ff998a2f6d109dde6beb41d33b23a5387eda75e2cd4b7aa400b67c019ffeb2284ff9002d605ac1e95a229101c1b7a5155b59048522aaf11a27eec9abd44ab5cfa73a5d18c9b1facf069aba6c629c88862f7fcc31051b61c32b54c621861284954eee2e3e037faa4c1c5edb77cc98f82c5bcc4fa43d644880f92a764742b77ac0b247186cb4275818b92483aa68158c38ce25843f9786fbd12568c8a642048fe3abf2a27b2ec761cdd7b9d85dc88cdb03d815e0e2965d6929ac2f3d8cbe44a8ca3f6c2efd1ac9e1c7fd0fdbea21bbca14b080396f203cd49e1c3cc4b4b6663815781b160c87bdd981067feecfc54d1af9dc28,
0x56062a26557c97580756691ee68b98d81f1bd1038b8e7ebff35b0b4d5032b0ba1f405950818586a98cb4cce840202ca1d8fe75f1350d3048b35fd02d41959191d40df1367984fbcfe6f4b1ea4aa7b4f358e6d8dc0ece661779182dd015504bbd0117077c0a84f90c1f8b335e9a1cc51396a0279076f3c43e589473a0495417206e951d2530e3045e57e248ba192ead2e799fb54ec207225a495365fe3e7e7109683b2d81bf074136ed3dae20c0d806e3b6b66f230373673d5164b0218dcf41b80b42a87863516b9841344938fa466443018ce17ade0c98da7241db938059561f661ee8d23906494417fa698cf54e331599da2ca1cdb7eb0b1ddf1cf7ffc4b98200f1adf956fcdbfa32eb67a6caa5cbf561d32f00588ce5db05c42460c220f71e4380851035713bf8b08caf77855d1768db532fcecd4514025221147d8d32de14187cc105bdd08de88f01fa5433afb719e6fa6024864735372df749fde5fba29b98097a65d969,
0x1100d897e1bda3432b64451c3d5806849c54739c887563b7e3e5bfc36041dba644999f6c155031836ae573d2bf9fa69f1d30d8fa60c34c2c33d406ce472f8d0c2c7ff42f791e48d87232c3bb1dc1a4c035eeead99b1e6b1d0894c0739ff7382b522caa794ee8d707c93d6359c9b680ff13d36789116f0848202c0c905e5da7fd968983a37d8ce876b0a305d36224b955832fd9ba65c217674f8c028e2e10f66d509d7cbb94018062231475edfee83396838775c028ab743f97e38f0b6055311829f8ac2105388bc7b2f591b10ddea3bcd832d669b9fc0726074cc353e55e813e0b5601120e17d651cf400665d0548e82720c58c8e0a1f9914cd920e36acb8a75d8c3cef488ba25abb5ca40729011a5062153eaa18734e41b6cba0b6997858dafc4c9b8aadd510c74d3e2d4b63d073fac7298de6a6cd4b19204b6a4f2187dd5c044567359b4556bdd2d792294b7c7f9fd6eb24abdf85e3f64c7712192cdae58884de9116346cd070f00387055a6a7820a302b,
0x1af1d1f0d3c78a9024e20cbe415f9f56e16a4a0f82a4cbdfb1e16a965f2b7e2c2a49143b3a82565074a1b344253095509de208d0db297943dac1084b00d0295ab3960611023c8e4833dd3ce21e40a06f77b4e8e8640d88b66c2994502779ec58033bbfb63ebb4c6272400acbc4f8c375013603782c92a6692efc39e91d04a59f27f496ff2c0534b400a8f8120640d927b56c35127c3d8c185fb494595025708d9798314564aff69594ad6532cc320e8b7b920cce3d20cd5bd502e7b534ab555b21809305a04a57e9cff69226276e4956af01f4d15cde3e633f53b1f3d6143f84ea5dd3c28a4ab139d64820e49b97fd485dcd9a93b7c3b275f8ca7b8a97090adc6756704d10f6319b294d4bdb82ee1a655746bf8a63788a6ea37501828cd35dcac2befa4dabaa9228852e31b26f983f0ef672462cfd24de93fc82d0228047d3f07fb69068487ef3761395032453c1f75ff172cab07ce91d975911866223a1e12b3afe0d6ba697ec5099573d06177576909ea,
0x1a13a11ecfc7436c339665de13d867d2c8389e885ed662d13c2bf61aba6851dd98a1a6b1f146717293a0fe5e083cb3b5d6dd6da4974827fc7de08bb3e58ecb0d1c6049ac88012a939135c3f446d92afe3977acb2f814350e120c9182269cfcc4143a027946acdc49e312b2c4ffc2ff3c92e88473442a5b55f5a2a79177fda8a582d8647f04c0778a16e64f2069339f318c7b764f7f82d449bee14a2e2e39d540ed42f960d19e8537222a1eca5c1f55fd71de532fc3265663dac931da0d507cad431dd994a4ef1f2018ec8714c2478ee7c4f743583695d87919f95ae8784b471f090f16af9bb02eda86df21fe38136ba5162295704ccf4d11c681833a6bfe2848e94da4b128533e438ff526e6fc7f62bf1bf90467826335e1f3f6464d622fcc243a18e1ab2f620829a6022bca854fde5b2ea982a4a0bfb3118aa129302656c31cd4316c8dadf6139ff735580ebfb6f6fb8e47de8b1e394d096517de2e781f1da7fee55e815bb29535ae2f48683615fe6fc0369fbf75c58ef2ac,
0x191008c4459eb060a1bd66010a3880e85302083789a0e7df8a1104919ccf68968f444e6c54224a2b0634b1e03124d52f2a451ab38d7003fa77194ff62b91cc0c882189e1a84913bf41929ee3e7c43b20a4b812104b2af674c5c6de0aa68f4bd19711c27d8e90f9572e68a7f737f2cc85a2e6e464ae31f688507198f8f38163786f36dab5338d3013932b0231a4ab5050b2282dd57136644ea6792201ff4bf31bc016759593a045332cf79737f2af413ffe1023a17f77d5ba347d7ddd2db9c7c68d4cce6d0e4a72cae0dea2c7390961214c33db36342dd258c3f6c70e02e1d9a5b14143da141f32c1e3db175a631dbfdee84b36aaf80106a9c0d85595904ccba06b524dfcc297a2d8aff159bc9930490d9a5310ff30a7ffc32ee8c937330ebded384c02962e66d28aec15b80935874fb018f2e8b9e50ed211eaeb2ab59a27f0353922b6d050a8059a6b9676432ca1b20b95b0b9423dbfb64c2739757aa9f57a637a37723561a2f96ff27af701c7c8846b,
0x1f9672819be1b07321623f689292125840aa0c0572a84aa8458b567681721737b488e1d6a6373980985054f68884240b77c5dffcd0c6d3eaa613095894852c21f2a38a4cb3fb3f4e32378343a5671fdd2bad294f8676d86ac708e9f3ed301908592874181c662e6a5552555b91982e5ef15aa6760c9a814274d0b69fd422dc98cc6547702a7036274e2c0ae1397a1847bec075c3445100d48bc7f898477f0f2274643ad7402bff040158b20ae729798d4b02b5c80ad044efec73ed55fd5d48856034e4957f5cb881b45fab913a6d9cea1e18d5c9a37d6d417452785728079c2a79b1c21c5acb6e77683c2a53f1fd0087b9a858e084b6f402f6143606ba71a8433a3f786669f5b1498edab91bdb869b8dd021eb2caab6ca380db517710c28f1e70603e0994ae1829547be260aa36fe28ae3af576c372c4aa126e2dffb847f39a88157ff6219add34bc9f46086e18efd4c310d7659103989e695259d02e3080c9012aa2f82e23ec458643ce6698a8b03665db59532b,
0x1c6b500505607202973df44a666f9191da8501b0559a973030627c230134452efa2de0cafec419eccb097de94e81c745f0d7e70e01fbfaf6279d37a2306f127336cc95946870390478959062e2a1e0f82802ee92bd139e7ad5a00bbce8a5c8e36c667a819f52fac2a75539f19b8f0f44d638fd4292619d794591e235b7002182981d99ef39456e9cd172914dcf5966dba0f0ff8ab5723178e5ef8da29d5699ff03e6588c5a62d700c2a6294ab0b2f4aa813562d60eb2b5970cbaaace51342e367094b079b6c9590d827b0d8cbaeddc12e37a9e634ab01cd1ff1193d8e7cbba07da53c02dd40f3b252b30a1ae7af9689484cd170557ea555eca1ec1f62539595795c0c8aae2110fcbc6fb417fee782588ee165638012243a902dc26960ceb996c010ba680cc8000cb25ac888aeacfef99da0d5738523011f8a73e6645afcbbcfa45d990e821e8c5fa70fea91b000cda0e98995991013666622bef16b8c7ec432e2acd2e8403e4106a,
0x1439100e45dc2c2b09a8c2226041b33afe7cae6a00e3b90187d17b17f490d00f0a530fae473239a2b5fd1968bd1d128aee821cbd75fb7d1330fe6637afad1a8db3622fac7c4237022b970b1283acfe0e1ce64ef9a229fb592dd1c1c4823e92f8bd01a212b508b68d418e96cf2bfe01dfd0028eef1f326dbdea54fe2a0170b2cf8ad34f8e546ab33da8a21360c0ec9b95f18a817d78ed504337df969da7116c24a434511ad59b65dd882445f41768c10b0412952416bd2bfe7758451338ffc6f95813010eee90095a80a78b6a0350c7a1dc910e08afae62062ff0e82b24070e73ff0804a260b8e097e660b5a37ec38991900104e12b6499939c5d2ca87bd7920200f5fa10477c16a0083d3791fd886346ab0a99a47d34464e8135066834cc46481ae3ebb16219e4088ca1053e2b6cc98b2d74dd757b8d900d565e43acca2b7635ba6339db0e81a4e31a34516b38d89daa50b9e97cef6046c9c37682183aa6de5549c704574965d8c1ad0ad8e969828fe65ea,
0x6ef9da33291404fd596de49bb39195d9d25ebc9398de253e48fd47c16d1eefdd682acde8ae772f16d051c2e05796389e13302959fa52cfc0605d629d111a75070b4e9eb366c3d6c1d34e572e96655bfd0e90878f2e26045c9f1537dea3d50a094eb0ef5a6e88f02fbe6db9da70d96a670492f0c779ea5a0315acd00b2f89a7fa176dbcb2f9aa4e34c4862dff422a34bd9554727f14e047398d6351221926184f550382f8c6ac8f14cf5ddc9e7bb17040717a2c44d9681505bb7c283efac8f6f6d3bb9facbc098b582e3f048673609636f6dbd5defb4393a7d20128d5304a63898b3cd0ee842c0b09a842e67afd48ba93680c9c838096ab7d1966407f6040c3a2840997c2da4a80a0f50c0e07843750fbec0fca4099947a6730071c815eb07314dff144dac17829957205a247da567aa0510bc49c62aee71fd29bb1602cea8a31028f372c1ba8ed7d1fcd1caf481f4313a294cd6730c5c504ee941e362a61f26538b363542845994b746244fe666927660ee362a,
0x1c2288c2dc52039e4df01410837cb5047286e44b9745d16963ada0fcd08d517aa80b1c5e996cd45458d16389ac8a85cdf2c0966ac0aecfc0ad8d37c63295dadd75044b08e006f72bc03ee06e3b2c17cd9cda55c53ec88764d40e58efe52cdcab2c71215147d969f2b189ef4af11c7e19e5a0f132c6654307bdc82922c11764d3b009af20e1a7e766a5982102b76ea940093b57e8a40d0ab774111f53014f402021a981217c0ea9028426ffc285450da6860088678b91f8539c05e3209bb41845576374558b87ab0756c85af8eeb5428386776e8321949f8f009d0a02029889106319177140deeab66f8dadd94e5954c47b631ad43f7bf0021691403734beccf8f4938fc1dd9f1e27d6e7856231ba9ad9fd120599513b5428e3824f6a9b924931b6645967eaf593ef54de532bc9254fa08ccd5fd6d6631d2d001020e9d7bd7f3181240b945a345dcd46ac6ab689d566,
0x6080aaf38d5c1abd6d7fe2084c31ffecc1cc7d18a86185288bc32cb0d4cf56322c9f3c092841ad68fe7cd2793b57980d23a9988d657ae8db7c1783ec4a5f1c4390e8690dc6651086846312711bd9a4c0e1ac8c5e1d8d08f9745826f65c91f8671fea2efceb8fb1d2a69b0ee0b04c2ea94dd80dca93256da08aa549196989bfaa495a5136247d974a1c20932ca67c5c922e8be96e37d3ec3d2e9374e5b64d43717df88363254f2d2284df028f86d6c31ecf03185f2cd65c44c75ae7fd78de1ac82b9970e45d9f5f1236c99611b147c92e9e4dc57feb70958b961e1a1b5e96fdf9c794d73f3786fe934a4c1741ed02533bd155f3957a72b18673248ef35a648c18b308e3d9eb7f8e07d548467350220c917ab99b3952ac32f7fbbe932f84908da12129d97879922abbdc31111d5bcc4f3b152bba4527cee604a54ea6a5de3bde13db5b8bdea6d12c1895c04f44c02424e228bf70896aae248587676519ea27a71f12c32c006592b46a,
0x58bc1f5792dd55953c1ea797ecf02f72181876a3c38f97375344e15863422fafab068f50997d2e811ff2b7fcb1045341e867e6aed1aa618702165bb41f8c499d72f36e137f017c9c6057720d965b5e617971d7c2082c576f3135674b01e8919393243911237bcbfbef764f6fd39cb861f3465650edfa78ee0c04f8efad0d4eefef6abfb8c418eb110795183fc3c77d6bd79773dbf6650ac862d024a2272cb20dfbfbf3139504f91db43e546accf4cba6bf6fbbee48dabd76d69f6e827cda0117e10a5fb7aa5a860be3d04b67470578c808d7d5801924fd058ac8cb1de0a4df7efac1a7208ebeae8a549b0d7eb5289423ecccb55260ddde19891055bf8fcc5b0219715586900aad56ffe2a4dd5bf2582c616574e94b24b54addd63548405824618c9ebc130070edb45d9c2ecb960e671d36d4c3c5679ea36cc3f2e8316a17864c1bff48e9921fd56178ab16f6b193e7c09d24a7e7662b67,
0x1b0fdd6c11b234901c3de6fb26c26db8641db7715adee8fa58d4726a6dee96e447184d9873d418334a3ae6356f1efd6bd9a75acdb7ec5f46fb7edfb13c801700f887b0090858da1fd46e124307e1066a5a93b2bac2c26b4006dbaa43ec1a79234065f613d96bf38f5569a6532ed9b79206a2fcfc3a1cae5c2ef6e99e3da7a5afc9e992df24cea94f7e509d502e59b0e1b142eca53a051e1186c6804ee39450aec31bcc829e90d7e3f7ad1cd76e0cbe6aaf7da40f35009e867e21f3c3c059d611589c17342918c16f5b7ec676575633854c34ee654283263737df8476aa547b40d202c5379fb27c01333360357d9f146cf22ee5795e423c7f6a0a79c35d39a359733eede23906ae617e391ddf5c3b22743c18eaba22936116f660457d96acd168cacc66ac21ca0d6f9a209857bd6781d01d67d4c45c36dbc0ec53d4760f1b168d483a2a5cfd95af33aff83899563d8fafcd2f8ae6ea5448591e875f58e46b258c2b27bfe9f973677343bf10a85dc586ab,
0x1d3ee8ad5a770c14aaebb509b643a7ad623988d2a593fbace1a45f58b7ca664860f740525476de3fca94791833052ea17e9834706af71ad9129d33805db34128c625245e417db1fd9c8f0690c97def5cea96ddd25b3796876c053260bc4246b06703176a4b7405515ff45d060a0b49c0555c1a6dee60f7588f30c17b6212fc1a7d8230c9d64f745de5e05f56a95d1db85f23e93c3e0d233b34a719ef8f038cf70d20e12b415c60686c4f296563297849915aee362748d0aabd7e3b1778206014ecbe814e25df2a420db908eb4ad189c351ade16a480f586e9e6dcef1a88159cda7b0a4f822e31e42545f837da532d8a6056b93e5cae4b6afaaab02ddfbc0a45a17ad64dbfaa816d45a3e5574380ec9dc16e3f1c9d654eadc7a7e7ba8035516611ee6531dc3dd340b2b98cbed04a15aaf9b9c3238270f94fa2346db1e126a49032693a4e38e6014a6a10dd865232fa60bd350dd0877a541b841895d576c7a21f950dda9ac74beb2499788e9e09b5992fcc1148aaf2e287b4c514ebe1101543b53bac,
0x48ddfbc00384827fe0e59fe022b2aa938d4529a701768053894260bb5724e2f220bdb435467d05a5c48097c303974a78e05a03f9730c103db97d8c128e1d3611324cd7e999c81a352093a25ebcf292343472b6b2fcd48e38c616e117f76f843b5d877afc2ae6a05e324924d12d846c3afb543b87e3fdfe3c7c1eb6fd5d402872468af5a0788d0194aa4d00307b75dc2dd00cd5695715541d3ac1bcb3efad70f058d2602767d64ee11a081bb842e5b4e5acbbf035464198de70f1c1484d0b3199a3f66476d1e184b645567df040cd29370c292051302d756e8f63f3c2665c4becb7ee42db2a3627a5d89dbfef1ebc856d5f08106830d83b0a3621b3315485bf32796451699eddbb63e93cf6a3bea8b8a5f6fc002fa38c4aabeecdcb94cdcab16ba34b66ebf7a0b386aad8c5d0bc177f2051f66e98fb90af8e260204d65c37d5c5b9051b3b04ccdadbbb4f8ce0418d6249f951158d03a484a863861544154f49bfee640657527f904a9,
0x717a39d3cdeb61788fde63c0474b1e31a1ffa089d0c492de79a976b0e4aff1e9f17966245d178723e12e982e47d3d0501521f3d317c84132ca94e0661d52f18e895ba0c5e2b0ad3f4e809e11e39fb4686a199dc0f1c41b8c4af21d9217debc01b45c09d0743f51e3f29bd3849bd5333043d06f0e4647ad9908a85a3876b72b00c98e4336da32464c4f58c593636043a4bf7e298402989fd477287e075af13729a40cf0479bd6456252d393681b3fb7a74483b4aa5014306431e27208859727a20477701afbb22bc96a0022022e529ac106c8a5b9aac18cce0815fdcf0720a0bc581e6ed752941a616bcc3b9d3818478bba9d78a413177213c682fd2cb129279c45eea88e1edc44a69de6294c9c7dd71935f8c627febb19aca1aac8299a3265ab8d73366de2081c2236bda047050bd60aec898a0eb30b8b34a1cb6f64c64e486ffc4b082b0b2987f3f5719770d09101b41ce886641b0a1aac2db35246690244afdb9d59c458e0bcfe482faac4fa2317156801a62a,
0x140095a24697541fd2bfb3f075db2b8cfac730e565993b97d64e265730d58c99e99bd462770801a80ed0a25d2ad86ddff32bbe838b8dc3d34c3bde6ab79270d2777f7a1e636f61a8422090c7f5a50bf3490d4c4a7d10f861b4aca8e19caebbb0408d7df1aed554a787cbfd06d80a76f3085f846e3a3753a9bf14302f2ac5c535c7fa882ed06808739e39b2bd0f58eb090f3e2c8c3f471098880eaae7e3936203b396e2b5d95d435768392e806939a9fbaaa699b7d19c8a17a6afeef07045340c81b4bc8c8c0848f1d70d839752cf1cfb982fb47a994c82edab4ff2bc70239c3f148607245174c76165ea3f56077e700f691f3ac74581bfdba4923a0706d7a259d468bc0022d5ef721c906e96df02b19886185dc63f6371f6bc94c28d4106948bcdc2507c14416d005a64208e20cde4ffce8080993b5a600c7d12c2482931c1717cc741c39546b1e69e6790d97a2c7aee35046b98056ff02c13381133700492de32b2323f0cf61778703d2fa237c49948862b9772b60181a66a6d379ceb,
0x6c091f2129e119cd08987e880036003dfbe5b056308885d6f946fd933586fefab3fd5099292e38a0e76e58ea99f9bc17e7fcc19b7676906900c0cfff176184d516baebc69531c224fcb2bc2c50bcf113f24e706e156ec186188216158df8c01db5323d30a58ee875350800c5c301432993de42687d1dbe4eafae511751d2b76a5d7bd662834d5b61c94571b8da62e3cdc37b9c447455e1c8d5b63c0f23147f7ff067341239ac064c51164e924a105d4c6778b6b320a6c002fce04f46a1ab375eb70cbbd1aaea20d5936a33d3c4c704e062b1cdd19639b28f990534bc2615e1a25ce7b8c701220deba6e9ce5fb640bccc6056a12480ea939afbcd112b7c79e2c0b6b7dc1656a05567cf9285b018c6bd5c0240f558b9fdd988005bc02968814cc40dc1b9e96bf3b5898b425a2261c80febef504fd40aa514b87a5aea95f1ce70c64049f329292b632b1a9ff875cf80fc33da099ab75c896b7eae1379c44307103c288c36418e0f07a68b47233b6588a2b,
0x1c54169df5d2795ff5fd0f73e6e492cc7ae230241ad70b481d31a0aba6e881474cda9982101e1a1cf2014b840f8d6a088386b0bba084d44d1b4a80a7ddc11f371a2548a3147bbf8894eecfa49755ed6c8041fb75725f04879e7f11f8da8cebdaf01a680e59c6df53e7d27bd41ebd91494914c059c62636069bab0e40c13dcccbd7561e2542600098280c43b7b0863e8ecbdc9fa9c1a53ddb16cdd31605e4a9337997db61233aabdb11603bebfa030e4fe01963a18296026499c029dfc1d7568b67d1e8bb3181b31dae858d29a6099891682477d68111a67a482ebe2b6f94fd18511516001f22871aa97ecca3514a2bffd9d8d9274b9fd835c1490964c63ba70cffb0a9e3c1c0c0bf852da98cd67a807dc900aad1078d74bc138e5f6af6c72a054d98229c7c510d219a6852a152c50cd4082ce3b968a130d3a6ee4ecf4a1bcd9823ea9b757f2c438a65031983ca7badd5ba3d809c36c17c0ac72d32050d48df0adaad248d0191b0eed5082dd7e5125ad57e2a95764b7c34fc43799395d9358991b6d,
0x5a17565f102e37aae0ccb12385471cd1f8db0c500356983336e8e723148f5acd5c2d20c4b0c9d9e99c2a0428a21cd09570b387f99df64be552c6ee6eed944cb967fc85b0c36bb8efd5f0fd5740a0344ccfd3959c0b09c409bdd12a51acd2bdc19e3741c2ca25c4fe91fe407ecc5ce5738d72b428b81ac99678601cba875c9d119a44998835f0be64e39e5b0492bc92b67d763a863436369b5ea735dc955ef83d6a72c19b5c7a22592deccc4892b8e2a86da5b4550fded91d44d58bbbfa3990042d40c2259699829a03ed5f9365982bf90669c580651def8a4c0f58d64153b5d48d478fe746ffcfa48d4919117cff17b5d24789ebce61a556e8e06f83d32de60448735f279ac940253112edaa1d6c09867036748317c10587551b4b53472ca039c33d60c526912a772f205c361f1ad99005274cbd20a85422b9129dd9d31a1795feac347d3147ddc537ad4d9cf1b8d04acf7287ddffff27a3f5d91eb35d29a489200f6daf52ca1cbfd32e861e5d26983649675541282c,
0x58083b7c030f2acb431fd249dc6009ad652a49c054a10fc86bf73811a605c2a1fadc96e32031ab27c09a4f44ed3dd8f3d9bbc5e813c1390afb13f25ce7ebe57f071efd8c43be3ce99ddca519ce3c2c308a66a27075d39a1c00b16e9912ef4305336fc0e63f35f957889e6e52d8c1b7df11669f6a1e1ba52e28116fc83fc019c8ba1a2fb8036673ac15894d30bfa71cc381584e7f2e2e73554cc490df0811057fb54b86cce01dbccb2ae6b4e81ca58a30de544f33874733c015633f44266f11601fdc10e23fbd9640a01026dab43cc4f89aaaa6643cf4e91361b58c94d07bdd3d972612da0e137b70145be91b931ae7a16405d1126e0880d0cc5527872322558c97a5b968056892a95fb7c798921c4117ada9edc4cfea203c2be905e8c981de1b43d403b876996b313db679890f333937139a9868a2dd07920a5538aae213a2bb54f220690a074745d2d7955a23ab694f764e273a4382a1bf5c71b7f8606c72f4922b307d9acc46888d0247e16224e92789317f5f7ee8742d0f7219ae34a001ac,
0x74932d34f264e8a7173a88c2432b686247fb229b6bfbae0053d77eb96862a8685f080face11e379603b5be40113dfffd1e8fcacd388f418786c16efcf6890315acb6c3636de5c7ee2cf7fc433ed522f529a01790c466f04c87a1128a7f0b54f33027d32005c923db1d19f12314652dcaf0894e3a728ae64657744149587039aa7986fb752be3c1f8a84e362ee5078907255d534b2f7de0c68ea554c38017c48a566b5aeaf25004b0fdd0e82b46e4eeff63b0420068109048732ec08b9d82e2e1d6dcec78b5f8a75a4258b89f63f423ad81c53201b5a0a69ca28074396367afe674543c7860288a80429d5ed0273f83a25b43841e9aabc1f68112abe38e8c8f358c441248dbcf8f50f1eba44620472794105e468f42e7628f50acf697e90251a484b288608df5d27caf140bd601221881bcba3f70ef7f20b1f0fa80fd1f33c51ebc3ffc4816a8260a04c30e0397fb01e973a64b8f9595e10be7fb15ff7f4095c7dc4a0143f792ec27da406a9126b961fc643f1df9ffce9150c5f9dd0cf10b149ed,
0x13083924a7087498776f45d72483b44c56aea36b39f661dcd7901089649fcbd01d889897f1ff7f880d02522004dd20263675fda844aaad6428b6f6c5796f1e456f5a3a4a10c43c578fb5e5058b5a15d0a712cab86eab5ea9e1322d856c5306da2f34b2588203d3d354c4d78ee8fcb7d1e57ff0bd316496c7060cb1988ebe566800488e9d1c5436190d5e0511a1b1577431ad96fda67b617cc0c1c34b23aee16e7fdfb791048bb4a4382744502c0aba0fb688fce8425c8e85c5d9dc745ad71ea7d18eead927ead880f163e8b8346fbc10defc23b25e2457da36c8c711aaf6003c7bf965143d03302f91184421000d4269c6ca11900300fd8926b1212e33071710e68021c40c3f929e813f619f891ad40e13572a0075f01ddb6ccde10d900b148544f00748076df9b0de6a3009af5a5250dde0156df748230e90002d79d0ffa0200298718a1e1c03e35a0c5c2e81f564ac07f3d6010dc1fbe2fc507989e9c11c21400737294c041a81ea98c77bf1a3513f64846e8,
0x534ca3f5aab7bd638672ca0ffac4e35ac833585b429235db4260b926e5f9db5d8254e65b4e476ce919f043048ac38fa7390fd08216ade1022acc43d4610d7bcbe2746f05fdffc5e204321e6c5c9c501737cdbd19d52d58043621e0c49fe9428c0fb07c8171c08f03d87a3d8c71b1e7381b5e0af3d7988daf6ad48fe0d802fc4034688a172311aeb06432e4d7fb6df427dfa7c5c3418444079554eeb69e15749e2da618354078301ad788357cb26881e7497fbfba3df01b8684914bc0a754146534568085989f3c63d7c6745c6dfcffd2a57c7ca6223d02a87a8c314684176b612a57cc4fd6bdaff075d15d7163fbd9282467488ba0bebe15b81927bb8c33b26cba98e84b18d865554f53761faf1b41ef2c7ca7845f8ca764261a64e299bf091c8ff26d7ab84fe0faaf44f0e83e81822cebaff99206d73d008744a4094d72b8021c0c52ac606744151c198988920dd23b9a1f66,
0x1c5e1717e95ef127f970c5b4b89b8e333ac149439a91fb703dae6c996afdcff12b216df7b4f1c40bd37588dc9adb8e7481887afe70b14cf7173f9bbf522ebe57926a14cd233c50618bb4996ea4a0f4d70ad2fba2859b3dd25944165f49c1fa452e51dc5531fdeab4723db87c3eec8f98f82b965960ee86eccdc81e1c6f27889a479b00e62d2ca79cd70fe7002c1ba2e0b250165ea0d44601aee8fb1dc72786827e3962d69840e5aa2a5fd205ec431a2a97bb177cfccdab540ab237bf48c6a3e6c135625e9a95c3238215bdaaba7f214a92e189e678be8d7eaba02acb4aaf63c523996f6d12fac6121909b193f3d611f652b3aeb3df445c8f729515aabfe54f1459aee6eb31abcf8a0b4420baaafc69d63a5cd48c05cc0eed9d1478594fe6174f8106f8fc3a9fdcefcba0131625dd827f019441e1f774283165a7065616b79df108bc307b052b9eacd2081618121e456ea3751a2824cce6c7b655783e0039423b211fe7e954ea,
0x494d1d1e3ce90b0355b6c3964d74f8ba469efa7cafe4d6209c28b89e6135b97185a9f474b892dc6acad7f5a0c35d928291c9a94690922445c6db90f16b99be9b862991ab78b1b909871ecc5f3dfa393ae8c86a60672a58afd36aab35208a65544d53f1ac9aa26d7c0a927b9f09d3661e56a0318df5c43423ad863807684de31402ee1a45e0146af96ec5fbef8f52d0bc57d791f92d7ba7d98fae97010f83b92214eca4949135e8a96e546ada516d476fe76611175515137ced98bbb579059c9179dd73b3d7fab672eb93e4e01d773ef2d524bd4f7084bff75e4700d693a4013e6879b89d4a8af5d39d102cb10487384c0659665cf334b54400bddf1af99013d3aadc7c7832624738b0c0e6be5b7f8c9bc0477742217deaaa4c82409062a75c8e79ea1209a050874bce8104a0366927099b298eddb2912c18241bf4a5dd003e10b146446016e9671178d0eef0c291726,
0x46178b1125c60e0bf3ad05cbce00490599b55214d042ee2c5c734f383bc31873fbcde80fe5bd7ecdcfda1dbf999019e09c7b47db3108062c2511304760ea82fc0fc473e954d7d416ebc3d7491c38676473d729e0d2624f907fdbd75374c9fa05f7543c9108c3d1d63953603e4160bd4f99a38b11194f8e0d2957e185ac88e271dfe7aad2767a7f0319fd6563d71a06bfcfc3c80c504100592c47a21df84e2fbb583c5bf403c25f88bb3d87882a458d869923c3c415b90c318905767a9978f9b1901b4ef47f27e38af6f585a5394df4b570f657abe34bea8ee47eece466044b7d3a3a3c057290b16a9fe37c5b113f62e7b8cc9e20a6ba5e7264a79e296aebb2955381d01f0234421a027d36a4cb1087eb12a4c90016f8989cb047552eee0694788062ff7820f8be5715084a28a04cab087e741924a1c80c58e54b90363461c9f68f9398995bd5614f84df1266cfe5f4779011bf8a424e7,
0x6ff2de54a34c8239cd9d44659a7f7c405abd170598fa021040f6b422cf079161fb74c4b95cc9c2986272c1c248da6685607ae91587cd94106ca1775b8600c4b7a52e4656b6984c5694cd4423443e4081bac4b4e159cd7a324c3116e74211483085cd370420d7096929c4cd85041db2f3a47d0c3f8e718df0e4c5c246771c2b473418dec4be8bb61e118281a0c139149bd7d0fc95d3b448cc068f6f8f59a1205771008ccf2b001ec92d680f5825fa503b6da4efe32875ebd68653e91886bb9b98af16d2ee4155e9d768fa16a92953d60c0d5cb62328cc267822dcbc349f7bd75c01e93d647671d7c8b15f883581458240b4016c43f134af1a504d3001acdc12c0cbeb6dbc22cc1829358a976fce4dea32326a3db7f3917741b0fc05fc411a2dd79141a928333b8ba50006928ede4d9c5e6582a4ba8b84eb9ceb9ce1d89675dd088f11c33dc7cb74518dad22bb694a9d70b7a30cad6fd38929cabfc6646d3e678c79f5cadec6969,
0x164112b5c07ae9b80a5f142a851c02be2e160018e1ef34b59bb07f6526484959111cbea4c6807f64b42d1eb6fdc00c60909cccb0588fe85c6609d6de45f402d93d341fb84c017131403eb5a61704b8edb809a5b036c6f42cb1d6e01d5947ea6043b3ca0ff7d52055836144cd7b6060bb7a201f0723b52675166773a2b99bc3e16e13f7a61618c4cdd2a428c276a3e0f30156443bf1dd0e1b7e87e4febc591cc556800103db27864b8d3c6138f57313104c170e20069e05e548b493b69c9959d039a446813172bc7b40aa2d44d65c975b318b85f9fa78ed6b9b9aeb54b89f1e7ddb17005d6f172ae86d9ed5b795387b29c9e780544baa81674ada45dc080210c64eaed578152785d05e75113a1ba0019036caf78adba47b1e0d82b2c34343643b2624971494fe88d1447be1cc5c0ea7565d3ed7d829f01aa0aeb429e89e71d9a84ae4d5b5e4655456ecd85b4804c6cecab2e6b2f5849dff0dcad748e4c3c51554449dc2fae9,
0x1109014e0222a3ba4827f0dbf54eea2e0bc016f4e95d88b9650a242c2d87e0c2b27f3e349074a627daeddb2320511d4a8544f19cc2439ba329ab7570c9c0643fda17bd07c00d684503161f8bce33290fb75ab9bc4be5c9cb8a9e04886ca1dc3da3050fdd9a83884fc80b2c83b5953b683ae2aefb7dfea8c67251a2586f15dbdfd810b39d86265a34e523f82dd44048b9cea3253fe6793bc0a41e32e219a291155d384b4a7dbcb7aa8a26d730ccab4a26818bfc3ff0fbee246516ce717aab6c34476d8775fd2820d048c96fc6e6db87ddb4895f8983b578602159a39a91e86cb580f414baf58cc0a2e7539694f93f2bc2f588f4b004f86cebbf2737c14d20da44de82ed7abf380de85f91b674d25aca878ec62f502a4c3f689df2eee1642fd3d65b76d5bf59ca3443f3c37a12aa9528f4d2b9d36da72b2dc4d5f19c859e2eaecee29564739f02d5b635801c806d0f0d6f6992bb8024e1a2ee87bf1727f1c289ba4b475961172c037e99badd5c2c85a5875dc72d4792801aec,
0x18e9c4f85f7a0d78259806c57757d3495505e1e57248758bc8a9595f64ec8946c725998a25c95a5232c1ac057ff9062a9cc6bd1a841ef79154458693a039038b55e447b701908cc3cebc31314bb444d0139261a653db4160e41b11a3eada7f288663fe43f17f3f5147879e398f891c032ec677daede04c33bd344cd38b6e8c46e30cfae986a009fe271c94d81da38056419d633740f002b84340d2aa7608db0ede8b8001f9f6d861644424b58a61fc05a00e1e42d940d1865647128c200064266a18542f6f413e02832ba4f7c290f7174d8cf2c0f02373c99762aafe2d8046c6c7b205f707e87d014eed503db4905c6a696ebb462307140f8c7e52fed31003f535a43ef4e04bfc69f980424068bcdff817c42a0166ec505b07c85e266fc16e2b08e8a7c30641080427c64650dd6ae13cfe019d033be149634de31dfd95280a3d0bef3c34a3c2761f5b31a4fe7e718378644855fb5c4e05eec5447b5b300cf30109264a4014ac313bb106077b67f039be9,
0x4453c5df49b3629a3f064d4319a61f673beb337b44b57e4c7e2945d7835461b9206a64b276e236b222f525914ac58490a623abdf445dc29998c227b1f3a646e4d1eccbc7a330586c6c96c8c9f0f68c08b03e75475b377817fd78518f383bc63aec4a57d43d3a4ce60242f2b8399430d88e6f7b6045593071fd0f0305e950f82c0ab41ed3149e00147730c53fe61d9c9e1843ea58f243b70c98bb0810c932ba5169244b8af7eb2b44e9a55dccbe171d56913a5af0e29c1173f65c3d81733899488b7af3a153809d971111e6997d767426c4da104bf7b23d7fd446b940448fd0471987fbc70b174e4be51cde0dec027b0ee07781f39215ab36f9dd4f468f95da0b18c34ff14f8491544c36dfcc4d9ea1fc00129e0c15e10527cd218f6f239b833e768d2246c694c8bbe717216e77edffdcdb3e603c54a026d73c1701c0844aff2eef51f51182e6ccded625dae628a2ebd66,
0x6154a11d0c480834eeae5614c4539f97a2f9257230e15e5fbc19d8be171b301e17bfda029c9690dec5ee55e5219628bf752dc7fdc18546334925f00ab0a0285a9375b0454eae1282970c98fd65a932a19937750ea04093128d04d0b06ea7eaa76f14093a2ec3ef9509fa5073d0964df49d167dc103b9b751d7ed4419f09c3f076a011edca666046eefd286370d80fdf6dcd315f9c3a2ed8ca0b529aaf3b0eb3698e671b0344114a8d850fedf36e890623c913a5c6098a3b43114f910fd22054702ad16683021c7b1a3b8c1234ece2d2b2ec96e10860682f4805ea8cd47a0b84412971e2af2db70f8a4851aed5dbfa0580e76d722585b1e1753696f191ee43008cce456808a5d2d1cf17899d62afaac1fe3eafafd744fd4080f562d21a938462bf06d26d69d3ba795a987323a14797ea4429b771ff558e5f1dcefaa3128cff35417a52dd0197411d6ca0f713008b6c37db6415e401f8f592250502d73217a0c8ca5d530ff16af09e9,
0x1d1c5f4a2d840f1779ad35bd88852fe9138af474b5d0ee73d8d77b16f77e4291dbf396105742315f9351d36a92cd1b2a9fba40cc9465fecea23f470c231e5a6970bf8330c0abb1a0eaef5f9d064004828371d181d62a5dd78672a767a9adcc327b30b67dc8de30396541cf284122fa873012b6a2c10913a3468e83107c6463aa6cc9718e4f3239f2a644df0606779ee482c5fdd182c7375f1b0bb1e060f3730cbefb481e82cc1f0b7c7365d4069481c71dd76aa74206bb06300c9d781d0d0e2870a160581fb27704281f2cc95e77d824a8e65b5b1805fac3cbaddef5db5cdbfc3769bea74fa4d8903246b50aa37cc4c0085b5437a4b88fd90b1d3308e29d724b3d41eed32eec58169f5113649c2630c8c57194212b6ea6b850eeb522f56d7874e4e50ba857d640d2f1bf9b1b7954b6909653e03da063d61089402746f4b4f573c38b01ae973803aaeae7124d880eb66,
0x5e01847bbd1143193ad3cf3a0a042cbb38cc362e92fbe2ffd42ddd46d1f482c3454b162c56edb35351f87f562a3168b2108346806b72134b8f34422b91f94c2efb76d3d0f98ab81d146d57736b6f6cbc1042126ad49ff4378d7cb8cd4d82b05461fe65c9d39ca6f113759a21c00e13eec303cf467ecc67a5b5a1b3ed050ead588ed3ee88c1762a1c806dbd7bcbb908640585d6562e3741eaa35e423bbf998b193c99d60e74ec5be1a576f662eaa326059035e1b697525dd7a3bd90321354349bf261b45c88b0a6cf7fff2899f5567e529e946a646e2adbbcaef1b4c6b9ae7be0dad37a801b17f82688fe156783799dc8990ffe6e88284e7a03ad31fe4e5f68679c582301f99b866872360b394a34abb426e6ae354c348a78a25be767e04ba0930686e315fb8f62237533468d7599ec98b5a3622e787bc876abe4678812cc861114862a918b468f67fc92cd8d29904ad4eaf0e171ba45275175b1f60bafbf08643569,
0x72c642df883286fd892157b6701a591d5b650b64b12094106cdacaff922e88ee9b8e7304353a0cff9b2750a1b01f0dfe774c3672eefaffd8fe78b3a5f271181d97ff16b0326576c2352d90ad13e2dad3165d395b52b81dae6234358c5a051e600976bf0f13ff4bd797550450a638f9b75261d6aa45f7d42d868b942016b2c2d85b06425c9e8e0cd807d05d4c6f94b4b9be910adb23150a735cc8c52ee4aa346a7b1a0cb5f6d6196a2fa723acd4c7b1375c4651aed42de4145832ce19146e9b9be5864d1696f622d27392e508979bb0fc249b085d9b54f5df46409196bc7a1608f80f3cd71b22be252092d4f10de2f4affb58d91a7376218e38ca2aeb01a7016a2123e0d7ff93e15d6552157c70dcbd0086aaf42b009c5b0882ee19f36e80a0fc79009a39c8646893321dec7d6405c7724c656ae5c00dce1490d5578697829bd3c6ef0f02eba3c85d681bd3b363e9f8eae7a39e052836a5ef43b4ea7406b2085a0686f093a829,
0x4a14ab3677689f230bfba8a25a07acfdb4b001264000ff6d7e67a28c088194a339c6ea83c8717c906b0a634f8675fd9d03b54dd76588e1bb3f3231e77abf05319fc54c90fcbfa7b380f2bcf5ed213e14e7c2000331c1e6503aa4f85c0f78037c0ca7dff780a569830db5d1bb8c7452ab1951ab1c992cec33cd3625109c88901dffbcf99c2342854948d08c2bf6587f633f288f5d37309af0098fee6b90e2a9638bbddd297d2364a0bb6735f41428c3a4540dd81e988b20940c37376f00a4f9b9846151aaca770f98fa91fb5866aa6a5a6d458406f112717950a73bf755b229cdadbe4dd8a4317e3855fcc06c5a8f08c1f1e249f58feeef27cffeff72bf73ab902696bda4192ba62c94e4701a3f9ef73ee40c1689f38e1915fdb7cdc02d9281f4424765c1decedc4df0c49189c3bd9f325e2b21b355f9873a836d3b5b685737b306e810bcc0221dde8b3c8235219f902e3b7d834bbf6251a0290f12230d6d0924a0c7c28fd2d480e8c734df333100d452b69dd6b,
0x1dd1433a400dba0c274a3cb8ff8bd4ef65e8b924e059b8a629b4d4158eb5eb090ab8145f10d381cb5b2bdc997b023f2be5cd92cf730ca6781bcdacfcc18e4522a1c338000b95a795631edb014b4c85c58f0297fc0d101c3a883e19b9be828516be3a7bbffb2877224d499ff4b4c77a3d43e42b9395975650543ff85cf94fe8758ba856a4f748237efc01bba1d66981f41cec0b6a484b6206366600ae8ac5ea71b2ce364323c344fa3ff2d20995a3f70df069b63eb220fe4d665eeb6300fa13d0633190d0b5968dd7e411fc1c27da1302266bfe1dfe59b997964c5c23a96a3deffc403ec854e5d66a073a6406658ec34d4a9dd92d31ff4823763cd48bc6ee464dd7b7ae18a6de83799f3dd6a58e4a4fa838a290480861ea039085f6f81c535f7869f93db3af0dba89a2122b44754ea5a28e3e27fc9baef1a404810e2ddfa1086bbcd6d5b1f053024e10c381a95bf2aa82641122f140087916d0d20fcd824515d5fec65408f8e0e15f7d5a3860838e6407c5efb28bb3c14ace185bc66b,
0x7463e32ca72b218ff5f82e6fe2076383fa7ab8d859e3d03d5d589ebe3b43434cfb80d6852e9ad13b4cdbd59008f976209f299ae8253a60b2ed885484eca9875fe3f8a8592274702ba68f43a3213bd95113d5dee0373340a4a5275090aa849f5106f282589ae59a246c446c4f8911025f5a022d8203241b345087ad9fecc30343f0fd5c082666504f7975fa2910c8f77e7d44527f5b22f1055c2791ec58e2a913250bc69b7672a65c8b3bfc3e81cd52b81be815466ae3e393cb2deb5e371a0dc1c30dd1009ae2387de745843a858c1370a655f3593da1fa9bec046292d0939ddb4ebb2d337a28771d72502c642d2873fc3daf518a1443071820e1f400702561e7190ef9b22f39f40a94256bdee81c727f1b7ed02823085e924904ef6a06cc20022c7f60237cd8e12b2ccc530842acb80f1504c62974f48c9e4b3619eb4b69848855ba9a62febb276f75afd106981e478a79812c17f95f57ae6a213d5df3ad2bc789ae985a8e3ca607a751ea,
0x1d897de70bb7e1ca9da9c8cda10804ee755044058585d0268e00a1aa7e1009914c066cec9c7f08cb7ed1cb2d61e2bda433d4d1471ed208736209c414f0cf63443a54950d3d622c104dfabce42f3d3a5556b7428c28cc3050f45e49d83095b1d7fb6565b58b1423b191b9e321309b206567420b452603ba83a0fca259d6753783c70c70809e47313e12b363d53c01b32f72de0094c6e4f08b2fd6392dc959890fea13a78547ea553520bbbe035982caefdd9919f8d9e380472c385c1fa708eb17eda7bca22fa1a0e79b81f77d563c3c74af17cfa1e46ea7b913fc336e2220c8db4c5c9a95a7bc2381bc62e5dff402534dd54dc95fe62b830d64ecc9b71f95698df1825140335160bb305cf86508202e654674dd9dcd1ca0b04e09e14f00835970823201cc36b96f53c73b4ef378993ac88171e92261167f99082df23881a665cc47759ca6c2b72c3edbaea72e7b65aa0f78f7fa7518a63d69daf25bf971904527ec6ec4092df07b1024bd41f4574a55c8be84958c60fc1d09f81643f448363579eda7ed,
0x13c140cf54f90142034a967c376d8a897293d1c69b11a66f1aad819316f35e86e980ddd0d8c896ec96f346333552972805a472c7d740d88ef9313f2fbb0bbf49f81354e02b2b19cf40f46b6638b401db1fc71aef2d0444edf6d2063bb016a247bc70727b22d5ba13100f9461ca9bd1f022010f51216b37dbba7ba06581379eddea178ae48495a2008f8ca7645056dc292b428a1abfa55f3d11b0f6286e5473db4e32071c297a16e3fc5266067fcaef55cd43e3abc245ac2c94334783e3755715bcae29bbb775ac2e7cc93db13ff7f3f70291dcf7edd1253e23276fda7533d0e12109237e5f9117c32994a043d4637abeb60845df9b5c0da5854a457b136062a280b5e17824c0abc6047ce2647dbf7f194c4cefaa2795c0e4318065966b7ceb7f3d8ffde4e48d0692f0ef8ec37ee7b8ef5cca79a4b41c90df96be572f58d2386c70093372452e77947fba4ca60481fd4451efa7818b95c0993b7cc1a08bedc1b5627b3aa9d87350dce323637ce63d1c98583bdef5229eb,
0x7202905cdef0e93e37a0e02d558657539163f432ee700ab75f66e8edc06141588333726af102fe11835f487baaf307e70dcbd465368834d8d11e9e58d4c94d96c3ed3a2370dc259b537fef2f9ef83b8dfc509e4b90bd283026d65670a082de0803242b94ece85f97eadd95800210c6b96d3587d7edb677f64a0af1da096e357c3090286e4be4c390e4421870d3ecd976a15ec169ddf27fa8f4ef0d0f0f6aa9eb320a5653d8da7563f53376748fa6871d7191da5b338b8e30d30d3b04fbb77c16f465b798802e1012d16e918491c956d83437da365ae7e7f157037584009054aded2ff8e33107974ebfe92fa9b9c948d32f776912fa9c28e3805ed70e91d67a17e3b997378676e6f411b689e63db23940de81c5e39149b4de083be1a43b03a77efae41087621b29f24e35f9dbbbf756e847d8159b24af187175300a95da86213dffed33767d31535c26151d0c2ed2c93d7481b380137757fe338496e891a5848cbb9253e1b73bb9278dd06e26873954908aa7bffcbc89740c89d6a5a51afe904c5ced,
0x79d42fd392e173af6ceff4493e4af267804126405312f6017fb277f570d5219f16d0b98951e610443b2831d57c29514f4c1aa71210a82fea3d01c2f83570614470de29ff44463344d275f32bb8019cb4144f1e76be3b598338d58e4c38b3976ec2191819117597e3184f0dc6b83f4a92111cc7cd9d1df4ad0543466c055cd8252e9c50e32b29117587358f0868ec3b896851d2480a984220e827253e326e79584d0f83a8f8dc1a02b4872314090583af7828380817dd75c3c32e2656d61369113da3253018cb682f340fc163767a5fa21bd550b37e164ed9911a08a4088932ffa43b5c04385cbe1b00471263a997f7f81bb005e741f6436582fe1d359c0e0c0dad13f421c5afe206d214b8e86ca134866bb15f3e6c4726c051af882f23f7f3ed819576bbd316834c71861b22055c317b97e030c918c1204128356e4aa9820d2182680b5eeb60f25bf456fbba09c20cb75a2f30f8a163af2e56ab8f1520ba02e44e7a930dc160ddb64416b84356dc39393187fa79eadc786aa8aa20f4f6c,
0x1985cd68ba64e414113828ab49612180dce1d5000bf322915d6f77fbc3724c88ec445591b7c56191875525b110a283cf4619003050a200c4ec10f10e1adf9e29ee7e2aa370c8d2cf068cc8a83cac2293c3607cfa6941e121e9bd1d240405d61ae74948df59c027a3dcf46ef272ef78080a20cb4145090929c55685e8a4fbee6b28fa08c4b57ca5b70d088806484908835458d4227a99f5fe1e5f5685bb5c6a58c4df1e7c35c1c7adf4151e64088fe0b8c5830d0d45ddf3781dcb5ce575cffd9e713782ef055299aa49630eb3af0db1be2b325237adb8a1269e4ee9020f93123f4e14baee0b0f407e90c31267682bbcdeec4518a126161a5b0371e951a46342947dfbc707a8a2996caa370c37887aab9dc415dcb76ba3c7379bb2e4ae09b1450096a6bf3794f6834f02cab2ea8e928a442c67c13213483f9018c9331251bf71f892974a9486e64b67abfa5db9d2b2b0a7ad20ff477822b4834b80df3a324a340e988508d212175f22205b063dee01805d2ee15b5fc1a0085f490fb5ea4718f32d,
0x1d92637de7ab8c2b55f3b516fa74323a3474366cf29c46c7f61ed43daa12fcf8a6df94e10d3cb07989686b78eaa2e75c9c8709b308dc5364ae86b23decd4490b350abe16e863c7aca0884aec62768ba205cbc0b4e1ac920114dd707438e21f1a9f7b325f8a77c3cc1546f09b8226444560da0d7bc9ce75ea573db5920d152773772c536e209f5607ea57dc10e9a9b563da0581baf391e51715b192fa871dc2739c5d3506576828a51382e71d3b7928e05e9b3193589cc156d455d6f6da875b772054f06a25ff350e26cd08609b284491609b3ea5d2182b61e22a8313e0b93f81d0cfafb519eae362ea96d4cd6fb6ce7b5516188d1352c05aa9c5e36be6aed34a903fa991c03e6f550a758ded058e7b526951496258b1ab7a970e68c97b8723c4d8e59cbd286372b9d3ca7bfa7fe209cc3133c1d094b3e685a9a1b6c298510df335f7969c46e3a73bb4b8b5e86dd5aaa9f7e26ec638f2b06abef5c4ecff251a074d9ad405a70b6413933e2653a66320acf2e51edfb51276713e4c8a363a20f325dc0cc28faaf471cfa6f906e4502e,
0x44235d22e85403027f984e26411c7e4ba7334300276dc32c83cd673ab27909765e9b57234894e674ec4dd97579b30ae0bc55e91e5ca4d0be90a532b0db920e7abda4bf99406c8ec7bdc8663776166bbf0f50e836fa07a8f94247d36326d875341d9f6942a5f92d25920b17d99c74362d2be5c5328be2ea20f1dc220e99da9ae1a73deed937014ff87f8adc0bbea7c56ea934a0b35398bff2b5c3c9f706ccd9cf5aa1c78b8056218702eed4e1ac0595dac7d3478e4eba23b2c404dba9fd04fa0903cebf8ba2f6ee8172f7d61680b44277c14ae1bbc174eb9b68f10bf4815c0e8f5901f813480df9aa49d0bb9565e636ad7adb21c613bf8ec16688376fac2260882694e1e5707f81357e1e2052cd528f65419fedba15ac530d194ec824a2a2f80584244e033e7a01b7e2c0beb44a8054b881c3a80f09aec94c0fefa405e34d97d4e238305e4dfbbabe94409278722d814350c8e9342fa203decabee311b9d6db3875b4a1a910ffb10b3abc9cc7418c31ae3b7fb4da4332bc45058d1b3154f050044bd40007ec,
0x1cc9f841c6e0909568681c605029829f5fd791ff33c8b3e0783ff65c9ca7c8852b63010ca6685b11aa75b98913870f8c3a71418cd2ad2578da4b4ebac4819ffd463204b98d90a6d9e1ebaf5fd9e9b32e54e1de434ab2b1a2b516390d779081996a2aed155f4e1212db1dbd4c0433c33cf72881407587f10182fea695c70b0c0b81a4e960390df1c547ac5ab5f04b173b14fcc55161ba404104cd2efc3094cd9e34fcc870d8a79eca101892a18ec2d326838d0ba38461d6b5d9592df173b7c20ba258b718509038a05d1e84058bb0da3032a492b5672a22d969e54ae153002a5eed3929c4f48b827b8754bc64a8b495060b322d49064f59668e8a49726ea8c86079257d9fb961b0060d4c8fce8d2f8f27496873b889c84af717d0174f819c727d038b07eb1d9b420706dff7f0f505b4c3c563fdad7537f0d8d5ad528db1bdc69e638c16f9767633c36831fda0c50d13b897974a64197fa630a626f29611a2414e9d56120d69a4ef62c247a71eb67c90f0c44a07c12b,
0x6724dd3b574149374227dd89e3d6dd9a4d435b1621f0d21a4279d7e633b290cc75689d32df78719c39cf9438a772303721a232e0eb92dcf9e5387c86e67d8d9c097187817e150b73008bc9b18f6f802ebd7d810e8f4d7dd191999c4a5d0c7f650c818c1370baa5470c39caf6f375e95accba530588cc165fceee5da1bfd1a8132308fe97f70beeb7a76d7ffd221f92be519e7dd5623ffb3a53ec7f0f491a85c27062dcea9e2f8451a51520a8de82fda9beee342c062d8a80ac7229c2e8e919514d87fba83404368dfd4348e94d62615a47df57a97aa608832f4f3c973e62b2896286d467951e60b7a9635a957089c01c4287beed69e39c261973229a242a00993fec8815e2f481dbf6c1cef32c6fb852027a24b46e035077faefa4200380f29496a7c18e0f9ae46260b5100540edfaba30c039719fa9441cc38c70ec8da4c0eebf40cb9a030f4235feaa384406f59846af54a2e06e00289e3665269d60f650304a29d7f73417db8c9591dcc0de54dbc74d0c081823ab54bb29de0832290ec,
0x1540fe122bad96123bd212f6a1c294312d64259190ea2803a6265f14c6615a1f5942a53aa90ed0dd62d74b0d29b0627ae91c9d0280ab97f98f8050b68bbe2aba08e6eddc486018d67874a99ff2db49bf1a3b91bb21112906470835a35c76eda041bd6c5a16bc209253fd222e3ad7d6ba389aef6a6adb4479a5c74dde8c8890f510eb0c092e1217b544f7331f20ad52bc5e10e06ac18de4cff2211d8e3cecc749343dfbfe92852ab04667d7b02c4c8b6839456b40c6e11d9033fae4452e147c355c60b3060c7bfc1a149292de1075d28a8e307a6e65615308c2fc799284ccce9b9c8344f9f759619326bbbbe3499762e19bd3654674dfc776cafa6d8621b91117f93fbd52691ca8da1123007115fb1314e8d0ae7fa49c4874c1a0a469a67ea9a031980ac00868235e7d258650c8cbd3ba9a55ec61efdc7ba2cba2f6378958cf78f5eee8ff86da6534c2d1b91bc1e21ac316c826371c68dfe3e08873464be9ac083a7c6939951f9e43e906a3bbfc70b133fe85d88da89dcc92e9faafac,
0x4c018eb9751f32c1f98a616d181899d1f329cc64cbf4b8168a25d4ae34d8114d3b5fb353bf2889eedf2bd7c093915fb86dc838d13787ae9319c2492bdf170aa6eb3e28a5a5d51ddfc4b14f1110abd6b27f0071d8e72c8c3b1fa30ca6e705b6af2f207f29031c829e474f0a8f75c0a0945de0ef94c011e8bedc0ced83e4015d1e420907985adabb0b1a037b244b0330985df05c22e2088db39834ad82db122bcce6c21839c6b329c2d3892442d3ea5cc98fac3756b0ccdef48d0ac31b5db5e25ac3408f1d6c348319bd9221d490102784e044fc62772ce76499b9639d278307910f1c69fb1fc17ac4d3e7525389a2f6c570091d214061972836a0956c2e54d95de437f0d25b3f3fd0aa87f64530a20a0abecb9409a9324d4a00b7a70f5b514af87423150047c7c033c768af4c5eba88553eeef85fb5fdd734a6c1c6cead2e222a698b463c4a0b6ccfcdbb17601045f8602ef9c8ddb6f4a8180a33abc8646060d6def310eb1870d2ea2eb8386f87925005194231c00fdd4c3c3625546f5bcf43827047666c36d46fa8ec6a2d,
0x7459cfcbb8c72c27798685a4ccb5c14e8fb08eb564604cada67ca3378a56320ba62c1a292c1b349f22abc50670799b0e7fe8743bad865bdbd2ae19cd2f3f0881818aa51bd493fca4685474ea234efdeef473736be6816a2998d2e5ab234dfc6182c91471f70b5fac5d0659eedebf317f92ea3b6630c788307d3ff1ea4b72671f126f686af3de47d4aec657835ce6c622e4ec7b71e1317b80269d133e962e4c2dc4d2d1a91f62d707348ac26f500c30df28315b5d62bf512e66ba4690f1aeddfd58f8f5a110bb21c243f592978a05d745cd6b2c69718033a95516a3dcc68867785c930238b01d56da515155c9604148e5718c4345c3808873e862fbbd0e60edb1661e3c121bfb10a177c3459eb649d37420d03cd9c66f04ced22fe37f61b509a7e16fc0df130abf97686009e81a5ec025b271568564134d59c1ede9891afc74677c8274c407c39c40482e244b4351169ff44a21d388aefab13ebc4517c44cd7e7823ac0142d30c0a2e1412042b9f44515eaf9dc9e99347fd2883267087316ecd5ea92b69f2c961a5e1088c75886d586c820ac97c5530,
0x18a98a9dcba30838451d346d88aad579268c145152169e682315847fa19443a7b292dc28d95834087f8965a4d119dc7251e12413d2046b22eea227087de754817c18e9643564e42503b994fa28515bfe7411c891fd2caebc9115716129088215e46fb846a40ff79ebb5a481b2f45450e1120a410eb5e215e3e943fda40ff90ee632481b2f4f58ce123e335643a436698dcf77fe519252d0a2d8c41254d009240e5423eabeeaf8f8984e2e7ce56b49c54b2c960a241c74c317bcfed79360048196b552f47cd981994818e7ad6250cd3619a9ee9de6bf94c25c042eb02672a193470ae0e79652749fd4a014f34b9c0a5d8b2c4ad34b5d6a142fcee16055e9076294f8716427e13bfa2956ac03a92b067551adc1dcc205a3559626a63559b1b0b888ec988223742c141d7c8b8836f759c8b90e4d128786d062f45a56bcb410ca60427353cbf695eb00319d41b480e65d5dd65d910ea57881aad20be3bc443133bd549f45e10bc0a8433ee64540503374cea13892c773287853d589d73943105ae6a08fded1d591a26d8b272b37fd8362ee,
0x154142180c27c45412aa8c77844919727c7183a3229619ab220c91963e87fe2d1c7513a1127529b4f1244d99e33a0184b0a3bc92c86a360ad83288a494802198cd148d2d0530a0e58fb060301c373663362c026eeb630b731637cfc5d23e8103babbde03021c093fea14307a3e0b6b00ccf1d605b7f3923c05509e26818617b6b609bfab06267422bd5640e70393d9c5390a6e1f6f2853c8a8707fb369ae7e486fef3742047bd8a71d8600da548b116b1c26938e4dc7f2b1c35d7b11e061ab3b265a350221b5cc91b90b03f4917d30462db37eda86d3f0883c8c9bebac41cd936ca842cf633a117f89606034c3a2d20d9ee184c379037ed0a5c126dc177249041668fb32b02767a127d068881e27958ef9c499a5e8df700209f1e3146960c04342ad4e29a1ab89302ec4100f1c4e3d902cbdb78cd063260838479c8b0ff04b57c4d5b49cba80116404d01e226f657f71582c8cf7ceac227ee7ae45a04d39afedcb08595d0a43d090185d064e122a,
0x5c2319b6997666e9f5edbdd645f03a9ee1769c80f00a2260b7c09a644e649f5b2c4aac20eaab800b610b4f6806a00b99024d618043ab6fcf91821b186cf9e80cf472ba39ea064765da094bc23cf203d1ef8cf343047e5431be312e862a334ab5ae17a16d278f480009bbfa83490063a709aada40d00712d0e4421e5c9339108c3258a142105574dc42f88259872f521d90ed34af4e7486f8b35506c51fb60466e62599e48fef690ed690afd1486f7c5e2cb82f959ed16c30568048d6b9b1b213c6ea9dc94152e5cf61d08c806b26681ca83101116e8625841c07bc72ba3cd25050ec1bbcf4208497c5f292f0583452eb8108c16034e5fc511903c029288f88d11a37b3b03270c1969379da5d41402ce8c12e102839489547960140bf7ee2f7ae245a9274368143354140851b83d6a5ccc6fa0cae0de683210ffee1e175fc2c0725e80f4770e01a476438e01c5560768758056e32aed79a0c04df5945210d1d06af216c6b827058b4d0c681af23def1a66820e6270c888b3788ac53d275fb8b412c,
0x1a0595e70e738588b95a79fbf0684203b14f284580d51b76d7a8a0868cbdaa207a0fa0f45b218f271774a6508626cb72a7e0a06a188d60238705f181630710311403d6f39c0af924487ec81901f3f88b2e1a0b7bb565a8fa8fcab10c8129eb58903da10161c75bb3c646a101eb24295a3bab38a38e1d2d8586c283887388f7bec8420aa46366d44661e70014919b8d6a355b4babb109375a441222ce9cc21a6e15efcc148c2b255e709aed845a30c41d0bfad21421bf38dc8f41455673374cf866b1d9895a7879eab5aae9a36c745b577bc62a8d07c72b0ad09f62676861a6fa3b94c10e4fb036e462b48301bd864d00cd8237dc7a1b25258122913fb6fd98148eb902d93499ade0d1ab241ced53f20421c79c8e3a4148ae32c8fdc99aecbd935241cee7ecbc021a9af0a7fc1979acabd50e384fc28dbc51d96493e2948c300615b59c54f72b79558258c5a3235f90e80906cbe4871e5012be452188032a4a258cac13d5790e8bc9e7f1cdcaa35039fc861a97da6b35b2c,
0x6daf8b0850302d3b433cb30818563550d895c143e0c871da50d1bc7e9d1550d85ccb5cdf40105f78a78f5d416135970ec48ce2c56f64da2bed0103689488599436cc81f152c18a593d901dbbf8e7db537ea7a0616e2feda7eb84b7ee152cdc634420c052d26254d0b8054f432562f01d24623fda6480946325bd06398158de20fc7c65d53bc0338051d9290c1c4683ce323c4d869986249208ed7b9708805180a956e3c302c3a3d90f8702d45a4628e0044a8526846050e18f770fb96b046b4b3f46a20388ceaa32992a389a98dd2a7c28e4277eaa6e63bc2d4e535082de8c580015036e40ff68cb008ba3000f06d0166ec12a7f148a98c991adb10b6e56e5aeb488dacb8eb1788891b01fa3000bf7d21a92970915db23bccf848ae80b32e8209233f73b9a943931dccf87b02ecd9357ce2427bb0f653fe2224bf507666a22455be0e5ca301f879c67cc29c83aad43f6b28a40f0a5f0bc3810e535e96be09015a4108e5a297db935a4f001349a8e5543b0dc47cc32fe58e29d9e9d0f27060e9a0175aea8caea9b19c7a435070b2297b82f,
0x60d19d90d0110433c825c8b170e2d3b035ebffa13a1ff4c8964d89e49aa2a5d0d847980c0f00858d1fcb503cb21c80cee0e2686a2a8f405190441d1e5de9254dc5d3f0ac397619663da2e28470922f19e39ec8428690d076902a1cab0573101bd231eef8aa44146785c707c5863e22b69e78b1849b4b49a148d64fc5291024bb3dcb1be692fae7c54522c848bc230eebb41f834e9827422e6d5c3f840931c3f83467b284a2ca5695cf4183a888976e913807617da1a68628a6a783ede48344e20572a4c2865c503646a021d67116a6ee8688a2aed4130c8f11e120679f3004b9d4819a9b804685b0dcb924030a9b7acb06d90d0cff2496780a1bf631512fda2123b53f6566a078d157020a3e33d01a415bf9c6494b97ec60434791478e3f4b4182fa095c5f420e045e2fbd897810d7e2d290c78366e4f6ff12204079d8f3586b8bb27b9c9c8183c1cc00ea991e429e9633be6e2c04368d5891c5202841cdd1d9c1486d64c4738b840ff530ef4c7d052a2764f6020088444456c7ea04a11293522fa0219ba4196b3906b5298473d083417880b16120698419ec509830,
0x18c186096e703001c759eba7bc77025948fadc2f30623b2d876eebcd5e231f691d1317350203fbc18ecccdf2b60030e4d868ba7f871929672357fba604e63d23a3d10c312e5a57450030cbf487703d918f2681ec68641358582bf6b80a4c970742f488e4ad99d9dd9cc1e7c3f9b734a4467e8697f8a21a3a3edff54fecac19d9a44b5ce4ca45894aef319b821ccd04b37cfde64c8c104e8abe307ee63d85929ba92a46fd43f808f444356b6492bc2d1de632df0a3479b097f87fc614228d682a20d78614972b961844d2a2008093dc87bb71ede8840cbd368400aff14b9d6be616a60a49419f8ee217147172894278ce4b2a0b4d4e5288680a45a3281dcf04637e2eb615bb254787394b4a4cd6df8eb5f62f872d55352a2a31e01fae8e2360a61b5c332f4c0274fc6d23906654805e2134cf8170ae2a6ef7eb9e5029527e84227f2217d38970912196e7fd0c76364638a82c3664c8cafa651cc37ea18b80ac0afce96d07b122725a8014968315d1db56b4ba4cf2aa05351a0904c15bb07220c768c3845adddf4f325162506d4afb5fdaf,
0x19c1a4ada725c89303e28b94c81e80aef208c85594f555dfc83a7c3768004b1a0e218f51d8045863367d3a18e7e4797d4864ae3319842b043ca570d5e9be908c8f225f42cde323c8684b122660ed7cd9778c4dba88f8d2400d1f97982d792ebedc6a800462466a984412d84b44bd8719743458b2136a902456ffedc85832c8c2fa2d22225f09550cd312e35888fd63c512f6f301a3a12dc922c5502cd9fc4e5a5374c0c09ea259289b34b66e4c00a434554b07909241f921904092da226de2d08ccf10c4587884bc0dc3bdb085462fb4ff1083b7c98ae47881061c588f94bea9dd1381e48e2b168bb236838c191dee5a81745b96632c4d3713bbbfdc17226afb348bca17b6885b2a4d8b72808dcdce0e7ae9500becaa0547c6a6a8f7e9c2f0a30a7ee6feda2ce68562339dc43f05c16b52adf23aab903232701f6716382b16fbc8f3c0bc0ad0413d05cb1c3aed86804a72ac002be646205b0e10b97deb707439f97f56f36743d01833a659967050993d11a46100e1c4673075b14a60e829a06c6503c0d69671e6df8e3806df9f08a04d47d3a0bf2a2f,
0x124173b674dd06c7832cc363e2f70c70201f0890e14a216797d5b818c73e5ce93d85120492e8ac802024284b53a808efb78830938a6aa9b59c6d08dc745bc57589ddacf8b0ee04a9371ffeee6383abce88d6bc2b1950d086e41135de04bb0e14d9f36899fb345be77330edb1e1d2eb679f58cf061b9c53ee4a7846afb79db0fac6141b45a8239bfc58821a9909184d201d476c65cb0bf7d96204177966c9886ccdc0ed98234515f87240ee6dc91bb594e0792501f785d01e5c65328539c806313dfca880646e2c08bc22e8d702027e6e31ae1f422e212e2482da1df798df0ed3993a861396d7496e9c98531dad4f4f8d2cb9b60abd1b35a2eed1a5b21091dd21d147d53cb9ee3883fd391317391f7a940982d20afd6bad37878f87f5faa909fa17c2f9f011f772f6a46220a215f5326e481070d6ab1cd6e79056f4a0133c2528315dc5c037abe01ec26825db1727910a6d00df46315a4b0ed580835b1657c769e4a5c2610d920abb5feeac5312e57a7abc4e217935b6da0a456a6c928458872456885181ab633459a232e,
0x4943a8832a43d88dc7edc947a4f8d3b0043072986271a1c96dad488d4f1f108cd161eece56c0d2ab547cdcfa92570dd84196206aa811ccc7ab6e992efe0b8e0840a198892dddf88c3c92ad5fc3bf3b11acac13b5f99978b064fca173388d70a289290c9939aca3ed9892651f1fc41864449fba8d483dccecb8c1cd8553e429f63b8a169df1a5f373d0b62d66e1116d67c99ff0a1a29353e88aba4ea7221e409240cc42a32488c46d0595588870e3ec907bab35693637eb9d93f6f553f689121fec1b3e5836b1af83efded84a1600a6e898382883b4758b083c0cf46a68ea432e1ecf168a853004768e0d58351024154cb6be335b221ce4c48801d929e3553e9d9310106c699f12e5541419a33bb01bb728ab5565dd63938c718007f6643306ab833a5e7a8c87b281031bb98d871f9aa4b2be0d148dc71d78aa38091f79af1081558c7bfe9098db1c7c9ad778e155adf3692f058455b28678354a81d715db4d0d430ec9b55f38580914fe02ce846187b315459d3c3017c7f225ce625564e4512b8adbbf34de2fd838ae8fc86b7534ec959a0c74221d502b040a162f,
0x6e08dcbc525f92f2038ccd2b354c9c3dfbd83227cba099bf43c8c15c4099e8927183727f43502f5245cd8f2cedf94785e7674c378642822d83c6ff61011bb6a4c1830d0942d988ec2a818ef15beb48b916e85ab48e818d991bbb5b798c5ba53d4a05c9b18eaf0805e2385577e4ef9adedbe219934a50e04a72cbc1b45f14b9ac382e4a72958ec92c766972f93bcd312b9c89358a744062f2d84215ee68d5724364aca3a52e483d7f45ef77c4fc16d294d66010be9612207f76726b856ee25cad0601849440c7efcc386bb08bbc52248c11d030f234215ac6395e13fb757d8444cd5672c86e4f53bf7d5d554fb347c0351ed112aafb8473dc92a23b2cad52522232a8b0f1ee1d1d0aab480ee52bca9b2b66597ffcd383f61185d4695a8a21793578175360e02bb11b7258db5fa1bc6bb968a3781f5fa8e33910788a22b977f40b5930042a5adeac241bc9bf6057e1b477b29d8fe2f7156d5a832bb3f00cefdea63b9bebc96c2096d45a8c88e20c510b6a18f42fa483042fa6b0cff7ce5f7451943ff2a074f299dabc6e0f94c38fac776b60a92f,
0x51c6ac1ed3930a6f0e96ea2e0da1ed99348a023e36aee5ce40dabfb1a5842439198822ada03432424278c4c8f05de5e5b65023441ef15f464d0256efa4328cf0618b1059f6530e20f6e7e17c02415933642590518b36387734107b153bf4db0ad68f15269d0daf1fd454d6834c9ec9cc6df0ec7a86859ed0cdb32242a31891c4a07f9e6088feaef9381848f05cabd870087017b15c8141178fe64665e8d59187b0afc8c6164d679b68917f6d74923888fd7140d1d8b79fe03b0d18989aefa13be0882f55499e18482859e3c13ac0501acd0ec5456342637933020b0a3207f14e63805dd79cb4d5fc384fd71f98fc08f8ac72c7fcc30b6ef29a4570d57b83f4c660a7bc921127f0231e9a2ab3250c22c80be9e8436f4c1c625d8321fdab31cf02456022e3f0022820eee4d582c8abdcb7d4415d7d28e40c90dac9dffa4b6a0280b857904458f9303e19c33ff564f84b3574ba744030b6486d5534e3702deb63780a3cb040536202c65f5052988f66ee66712560d019901ab06ebbc12f09bc585773e1b5b3305c1efaf7e052d50200eff391ee0f389bbad89101a2f,
0x725f90dc6900249792047253a24631a441af31f086d7f9ed23340411b1b85733697c35711cb2ac384b0a6129650dbe4561c0ffcb33e6caa4a713de6a5089ce430b5f6563d69879ad0a618589b54d336aed1926c11b1f3744570e23af6b60e5429e31ac79b42929295c690988322505eeb197dd87cd49af4d330c2b9657cfde793cfd95422df8d98a7b48f5bb478fec74e41fe37bbe0ac17c73efc5888e45f4250302a6707a494d9aa9caa001fbdae24d6dc55b34dc55b0324028d36a6c652d151da39b83c59b4c7a79f8655508aed15fc130a9156c24f4682c5b154c9ec768a283ab360f48c1f0516b68c6a1e000feb65d3300080ac9b85b2da21705ea3cd5b8648d873ca2902dd00940244ebad2b881a0c8c5b00beec04607411a761c0fc0db3dd175f200c49a505b644d01c020f5f27724c149ffbd4e85406825ed97a1c200e2c8bedb26780f05ec5574947e360e2ef8978f6e3c74a955bde5a8714e51a9aee0c3721b235d3d20a765ff06bcd8052377ef0f4981a1354a0a8ab42160dac852be9e4047262e42ac220e3f5ab619f92060c3641575e404faf0f77e00c2f,
0x6170d64ff5b89ac439c19e021cb5fe1ef8483e63257ff530d1019208e92cbfb799b3c09939b4227a42419c7d95f304b33636d496897abe03241d3718126da8b4a11c874a77a21cf293ee7e8963217f9f3722f6f12b7f34eb89be0a8bc3247fe860be8c4059d2adac29475dd38d08979c5c9856021a5a6b022ec89bf9548bcd20a4f79152b8917376114b621986f14024489f7b35994320a4d848fe081900314691aa5e82b01d4aedcf8f64ff018881684a0bcc70122cd6d6f03c2100e7901e2e02b8f005f33ddc32b4cf009e401da6ecca2039460b6c75d27c03332f84f7d43e1ad0971102101a03f4dc05a8e917c05d8de3d0d830505eade5a6d62780450e0f556c98570675d3dfd37032b308b97373580c5f65b0d2e04415dfea43b4a0a80ebf715c974020261f63e3f9464b1a61ced4f1424e013362702c4958ace240d184dd8a63d8c4c220a6d854a82e05c425c8ce420f05e35e69ce6d2907fc5fd7681d38ac0c681c5a8a8198d50e6101e401edb7da6ae820427344c0432db23aafe6ba8da67d129512ed1d3b3f8953e3a77660de382474c34fba4932ed,
0x152eeed2fd18a21bfc6ffc2d71955e904c89c9a1baec52e6a0883a0a2300610ec2d5587e74f071cec80c47b0e5eb900179604562e4f8473335388f3d28085ac4d71a04d58d63696125f66819cfb4d0f1a66454120b151dcd1153e51af05bba4ffa903aaaa69504ccba61d5991e4082f94775822155a8cb260ac22050b002202829891c84e1e4245a31b7738bbc93e8b3f07c5cbc6791c4b0ababe8852ca8661c4a395a151e8351729dae06957c254061c83bc82dbbdb2e90c62d4f7e2ce0c4970941914043b587e18f533e077d60dc0926e30c9e1cca242b01beeca640f8f9c0d7226f4c3810bc48474871689a722d01b8ef8f4b812ad94df1baba6a61dba1a0837bfebd702154dd60f3cabd2dbf6a43632e634e38c35acc2cc78a4e082d8e7213066da522b361503477fc92ca11042116019c71c021fb5cba30b03c74b8b4f90c08115c943a0e001c0c5173430dc73a22e10502780753f00d5908c7ad602596fee995029,
0x6814e1e87084d384543780381e38f634ca070285b2a952e393354de2060669a0153f600a08f398a23d46d79c4e73c014ae2975862083821b4342031c5d01baac068ce15470f618ae7442036c63f4c6aad7c12b629156521ad6da2a719284ea114b964d44396c118441c9e5152c6b1baf82ce4a1d6e9a5cf9350044b78c393cb6984002323e8282e0fc6245012cffb192b70e368b84f6b8aed9f05cb03a0e59cc65fd68cee9292e88542023963a886902794636d8a41a06f66ea59a02c343b7bb2204082e07a96a170a0ef5f1e09bc183cbfbfc80b1c48030f449a19020aee431c18faae69251f190d9ada1cee64c035ca101179a9f173e2155e66edc3712cfd2f6a639e30106384127eed97f470686765722d6a384953e269b87aabc75b8c0c12058e2120288fb27e11e716bd055084014ccf62e4983365293347b6180c1ca8ab612c020eb6d11e833295c1030638496fb18a01c4a3ee62cd17a32a2c4c11fa13e78aa84967c1902002256089b67e2a,
0x60e9a7c2230a82e901edde5a0174e4d944880590cce0b9208c3e78519c8105613e3b320077f97113020b02a6b81d0921d17a439a77adae03439963cd2b8a1adb0fa486400b1c65da991ddd02e930047ba97a6f2a0383190e2d5e8a04399325eb946347890cc0d84b1f5d6dc9fe9988b5b5736770d15198b136d90a53832be624a344367764f843007ef84ee3a1410230aa801a3c4113baab98036b858b9548e34021755da1b380cada673d60b05d222b0159066ffdd949c70321384765cba328dda63b1b8a11a7f00a0017d8967f83623232306ec8a08f47a01b4ba26779c5c88a0903819d4be3e86786a03543a8080a6f9dd7d34c4e5a22af294fb47fae1a2f2ec9c39160904804cbdd29ca428af44bbda69ef4b631d35a2fb531647369cd9627b39b15b9370a32c3b3ec102564069da68d1b86721b812ae8e2aa068e2767b4a1008bdf0f90a3385d05c48528299706b733c569dd4cf73ccf0f8e6810923050ca377bcc9a26e2fb1e92341f3b602a0817efa306cc20d8931fe7009c8e5789dd02d,
0x125767b6d600374a9ef2e681840cc61fc771610292e5e71024e3911a878189f4ad611909171a97ab37490635482b8a85046bf27cea0a740df84f23085c42f798b8d2a260d83b0582728dafa0d635db2c240e0401d8ae8a8a13e02683bc0c3f2592fe8a18500fa6e580d5d8db586a04cf61d2f62cba4326a8932df71883368c8055986d704cf73117b7cba44362c672df642d4cc83047c414d2e01129f0e2810ce4de1e60fdd19a9dd7b54f4dbd39168ec84f7e788719c27bb9c565abb00342d9994b946867a2033599bfe1a9b8e251f0b84ba70a4d3daab9895ddf6a85cd9afd06a1679a07172a3a76971cf23ef75c015083869b063a164a0c5e96c12b1db863d7afbe4cbaf10af1043a4e8a2c8ae776e0841d371a9020fee486632ad5300d85fa15ba5ff7e010fc7f5243f811bd2b97dd84e75ab05a02a1924063727c8208506bda26140a666b0e11806303465d6c2b55d58612e249e7b6c8c9a8c144c06f41af9f96c29,
0x1b0d36ee11a3188ee9fe2c10973663cda3cc9cdf4a00b0c9fc04ee185be9a8d2ae503329876f82e69caff11c0395e61742d74dbac086ad3c59e81f64bac25de33e753aba0c0454900b919ae9ad317060f162799291e0f0cde2ea349e0d02b1803af241a21a077c14484dd0eb003249e6c9b4789dece0480e216625fb6c446b469dbd6250c6003d55ae9ae993b4daab3025b01296afcd358020bc69b7b6085506a1ad82b0adba6178880c0eb11909d419cbaf1e50721b6206eea09851901590c2cf01b914637f07da5c5516403faa1c30964f5bb9c26ee327d3d652e63c8a5a285b835e6f7424b3ad89b4bcbb5b167c9eabef448b55a89f57a1065212dff6be088d6ad996f328d6d02eca05b08a261e804aee4a0b75c4c01318ac5a683c017c01ebdb8d1b03f3dd5804c0e166913aac984caaf7fc501a00436492d28a12302cf51c1a131ef1cb6cca736442865a0c1ee9528300091b059f70004b6e49b655cbaf8c6e84529,
0x6358ba5d71c1c34c574119d051c2dd8a46081544f316e708a16099be7058678fbe564fc0e59fc9acb3041296d03534172d5c6c836c261b3497d784481598f39aa167777070f88ca0191300f0c94cabb6e6cb3b0e41f23c876f36ffdd88db399eff3cc897461d2d0b3aaa613ad4878ee40f5108d62fff7ea06457d5fea8584f5d9cbe8781765b89ade5841255ad77203575caaa2442b2fa41878f23a06f8260b237d96b1b202f0f7266c0e04218711606a86551d7e6a1507186bbcbdc9f1466128ae02d4c5dede7f0fd9434c2cb2e03a5a6052153e219580985e74330b2b058aac0c370aadc498356ccb507ab38bc3cdbe7324b52523c653c1e29318a9255605a79bc23ba0d918910c6da5838fbf0468ca66b8a43d316087e442c2a58ea18828e3996750a39292788df6aec759c6c7088103013811c809bc505f8caee6524d5e84ea54380a442023bd70290098c5f43b7e53c31c4162ed988425d048463a36ecb8b0ab628a4fbc790a2725c2cc4502b,
0x14c93a2eab094bcc0b502dc025cf6c71fa04984fa64a0962071e6d6d750836d68da0470e180e5e322f9ee441aa2d0f493329591835a13c5033615b5920c52eba045c083735c4cd665c31163542d8c41615bf6ae5baa0a2691f5c7ba8366c6d1f5e22d206e6900262d074b14fde6e410dd81b859da0600e355103f63e03d397de28d10950cd394828470b89df4a2045d5fbeabb683b8bcb3228d8d1f35af9627c7084d3643fb18916bc93794ea0482c63a32ca0c2dd452cc3f0a58ea7d85b63146018833085fa88b954d40a472f2ed23c27d2104f2238104001a0acc48e3885a684db8088b580df8a18d9b1ca794c7057ad06578d844333ab280864a629422a215177e116f74772b57c7f07ecca178d82fbda210c57db9374e50650d8dc1142b5a5e9d602c698b74e1668e8ecd4febaa58b11e46ed490511d4eb17b625c5e69721a858f736f425821073badb32914e98a51a2f5351a7a880f50a63f437031b27469978e3e48508bb62a5c20d14a0f8b809003ee4dbc823e70b18c7e881dc1e65b2a2d,
0x1381126f04904878af0c13c5350118d3eabf7be14578353411d02855cad7e8a4c6c1b9c7bd0bf528f25931ba7f9c7f4c703cd878154fa5416b81c33d71d343ca14035cc540b98100039233590373c89068b845aff2589d16309701c105e0c06f9eb2229842a7ad1cfcf1926cbfb038090b6e808cf7e8e0f4e4979d50389e8eb87c43149f33984478866a5e8430c5625908c141d3025791589d10025740bdd81409d2655b442870275df880f3784b926680076b63957cb8322bf4464ae970223b760f88990d678b125d0defae5682379e0bca5310e6b1da745c5435af1a6bf0b28394ebd77102fa3125dc45c177f202ab253ef9d6cb01102af641d68ad8f6defc8c49f82b57fcd211770680f80a230b18899ee04365eee8f26c382a532ccd0f0a6c9f2d700ac11af3edab717365aa2e239646e2c57743c18c90364170f91852bb7c1d40c806b8427fc6463466f37845662b5fbdbf192f914ec2a4b932f763b74479866c25fc295b0b6c526940c1361199487aef04e40665119588c452c,
0x76a2b99771cc3148a9dad89e35081fb31ac0a31f10b979013fbd37a164a3f3cd4df0548a440b251b1a23be9ba7e508a404ded649a3d2d835fcf338cb12a1978a2493d34b1b6bcc0823244c09dd7700e7d8319f9553eb87890597c8f4a814f17f261b0f286dadb4c487016d5804bcf0b58d1906ba33ff243114c7787d56cd26537c0ea2ccbfc54b8a5833f1632710122e48e8a70274303d725bfc6e4a6df465c6565087bae577a280db4afabd2c54cbdd235f4620b6b4266116e1617681a49beb2194637bcd69b7ef2f99ac2220f27a76fc9dab9955870383bc0f7bbbcd86ecf80c5228df6d5b8548ca000ca18182882222eb9f885bcb41bfd42808049e5ba0cc76daf631ac1126c2982b23ce43545eb362008320f80a5a94d109d7348c4caf3b4a6211210d368f49c799205edd62880ad5e485436588801c739fb627d4da4b145c8589316e5841771859d52250a156d7f2b170691197b6987840a8553ff3716501e046b5157b84c30e83efcdcf70984857953a6a7182ec9696ad7088374263c1fda1c242b9d349bc2d,
0x711fa0d7e030b9e34da49c51647764bde647e81c05966b2e2f70727ee929c7e376910828577337da43784a509b32e52871e26610f7b72f4270869a3743058100ca4544b803f1ae3cb4e5192199be4a24b9faed02d9243a080ffd5121c180aa4a695923171d65893ad047699841c7b45bb803c17db03686a808f76b0d4c8c07076333c75590c1383d2963f8c792088eecc0c2557013bd045be13ba5471185f6d1bae705d9836dc80c8b0d7f7635c0102d43c4792659fc2d084652684eee1e0a105eb831279086cd757e0605c8ffef42e022021efdb8e10d3959b4920db2a3205cdc08890dbbbbe832411a4719c9746851dbadc874875e52a8437a80697fa26e17dae2670fc05c4badb8d88d6020a6876ce2c5d024ebcf8bd481614d054d328c1283e1976bf8f0385e4f4bca601b025c268301d091dceb6c72d20a1578849cd203682695c19383428ba85585d80e0a918678eba0e0502398369019557604d4920aa3a6c72fea317af35fc320470295283fc8a8052bd572a900c2142e3423582c,
0x130a27acaf4eba29e26a8704b4389577a4f7af5604f161f551fe03035a27b0c97b01008af7b1bd711c57d653e823b9b689e87e49a811dc0a958ee1411c5ec9e25880cc64fbb3cff056b9988a3bbc4b7bb97ebc8e10656ed853f84e7808d8b2f7218c427096f87cca1a67654aa8849c1d9c2b40d1b2f02e1699c685a954f7fa571c6de69915eb70c0dea3a38c621c76dfbc7641d1b6d209d6fe1060c9c01ab5fd0c4cdb015e98437ab2e75af580938b6238b8a04836cfa620604a77d10bafb0fe676b6f8d216afa8d29a16249c73c6d5e028a89d9c6e1cc360baf30f4281ac1c58129503f8afd45595071c9cf9cbb1a8de855f0c5b28c08071bd4831127dd018897e15ea94b84d0c3820658d65f6640172233ba0de1c63d17116307f7a06d5cb85265a2a9fcb065dd4572b9f438f7f9a477205c1afd1f66c8c1a61f95bf310e9598c1d4a2d2f14ce903c5c1ab6ef48f8c1a57307fad10e9cc1b5cea2423a6ab7264123dad322c8c85fbd013c8234690debbf5032105c9e26e11a98de18f40bd310323de0a3bf972e8a04eb5a2e,
0x629fcaeffe3a1a3eef3da02035ee01ff0205503e9b1422c0d7ad794208183700a5204e2882904318719836a927afe4ab11623e2f48cd51a2ee4470d56a06a44f8eea20548e0252a21cff66bccc215a630e62b202e42cf81031479cee41f8c6efa1adcb13392cc93e76263133b8140274774a10dc21d9e10106a22fc555f4bb2093bdfc5b122a8d9d32c320b1cd1caff3802cb642a1acb40e3095c3ff3cf261b8a44aef4b20b3214d6c18322cecc91345f21da2a8e23a23ae83c49ea25800bd7866f680f900406ab37b5e0350088236cfe8e1b81f12af4610e0106e1f2a3653e9165a0fb31d78c813233aec6c4ae1225e02ffe8a43df7fee12084b805a1afeec20448801a37be6cef0fe017ae9680ce0ba0297368248c02a03fe6519a530240aa5d13a3601c4afb875fa607184c214ebb41d0243820716207c091b0f3054c242c902244c2070704592c0ec2fa0149026ded9706a01efa8dd1c033b81876f0fdf28b7073fd781b7f01a01003396ec9a885f024f1de7070fee03ed402295a6bebd797ae1cfcd330b29ab,
0x7cf453797a22fb99754f52a9056dc45de4dfc96c213c44926ed42715e0132bf0689d4d419172d2e8f60a996a0c1886fb8041533405c188f4f896740113f225bf5b91206a0eef2d765d1d37301a026a6498dda2c21ddd4ae9dc085389b6c7a70a1122027784c086123ba4cfb1ce1433e5b8c18a637527e4628460220e49018ef5da8ccbc65c9212d1b2171ee86ae8a16304e75fdd1224b47a8929f9e4b0f12927fe0bd3e6268510fbe30d93858a91244f87e418157b30c0f68e42bc82857379aa2ef30900fb859694cca239e63e358fdc164fb9992aefff7312c482d66f09e795159e0e16507b42c458a09bc18ed060d4eea5a256811d671419f084b0498bd620228d68175fc38bdb8c64aa49cf6be5f249b2dd612a2888a157253fce2cb375e6c9276a3359a126c661f381431df6c9706c862807b25c8404b8cd7d8ae1113e0c4bd590b1f59d6a0a445b7d064bdf22461ad21802ad917c926663155ac7b40f41ce6cbe2d679006db04aa,
0x5c6611ebdc60840b92e122e218380e281f102c87040f120363f4dc10964f47293ab545a80d6d2b045539290b2a8e55d4920c3c9228869f781a0c18a95d54906171ba70f94194e4531772c736a922907ea646902ffb2cda6f9718b0505ea58db9bc623f4f13f5a93bd105c2852599db28a99c31c69b2ee2a4681942d0d7818e5ec2968d861fd0e0a0f012bafd1fa581b2873e3295278354a3e024de76ddcbbc43f9eab24466c6b61372349e79b36b8f9377e6fa3e70953c15b02da13618e7656dc2523e519073991ba3b6a5f450960968f7071a01ce5fd4c019e1b3c5b50bdc328a149c3ff32d3c089c6e95a27eba175bf8e313a6fcb10d5a5d2170a9cd41750343e9482c318ad24922e9b0676a220e00ec958407d805fdfcee454964ff9b3db4f2c39a7ec945b5a84b7ab10d6f2866a160d81104153ae6c3205f0455bfa4b85d47a3b082e75815cf04167445e904097753ee21f03130cefe9f78c98cddb10762628e8d00692a,
0x6c37f1a7b714071ec78541a6b0c08b60c614e0d28fbd56c7608f004eb1f4ca962ff3aec6f94a916ce2e1ccb4d50c7b20d4ebd2a2098618aa57db4e2a26420d603dafcd0c88bdcc9eebdfd8268f536de65718a7dedb27a2c1840c9ecdfb2018384fb655054b10e8df20dd43886f9197b3b15bb61d3450844642893f433cd06874aef23a1767ea0c238d43f37a437bb99e0be82883df321fc2290f46a3ec397c0f09438418ffbadfc670146bff20f72b04f8ec0f372c39d339cb96700825098210dc2ec92fe8f90103033e345b023196aa0fce8c989c48f74a30670faa53b84726c7af9d637912bf123826a0eb6172d2a1ed23a38b229340e2f4430b088e76ee26fdbc491b32a1e686bb6f2291da942903e9998f65d91906e952367b1230258f8a1857a803c89be34ec13cd35c325e340bbfc2cbb51e436822218412e6c2355ebab316326feda6a5e144684eca54e850adc89b5c2f1894097eae6c1c025f782374ca563998aec40a64db369e68048bba308acc2b,
0x1825b97fb2088136af122208419dbc8dc488079d08fa481650e1ff2c9f1eb8b0b86b81bec60a069a11b8725e68a5229476a2869a8333b7080c9ea7f880815527be3e28b05dff52ae8204da7514cf5e3fa5fb52cadf7a3437a924ccebda810c239915204938a315d458f2e42a09b2b03d7b8dcc906a6ef10eef1c23a284f94d72ee191a5878aacc1bb720d23c0a0fb00ca2ecc33d5a6a0aec49aa5c20499f40f5820ad43f040422611ebcdea2055d19ad84271456f10169880a255ba695fbc567d36e5b46706fe53ed71e838141f89953bc2e00f8a00a7901c5c22cf9532054053f4d9031c3505920d773a68f11fc35a29e014d8a4d1e5867072a75b64cf80811866df4eff2e15c380d76401c63cf79b43905c05eddaa3a1c392d75218e05602da011d15e02809deb3833a0a65ead9b39f0102328cd240f3b0094fe2aae18e836628d74dc0e5ccc1d755e8a3c54219ff58f652431fda0e03316fc85c0256be4e56490431358af5b810290fb812b84419bb7c48e1b0600a73554b0d2b,
0x501c2ba4f7293cf62b3bb3380a21f291d6e3240f27acb3eded2bfcd2a7dae4ed0a2a13f9cad640b7d138d9c82a6368f4712ce0b3c0982f8c74ef8467b40e5990c8b0bd6c63db0e48078c606496161dee5df7ff22c00e50af0e1c643475a7375c70673bbea622981461771574285ec8efe74f09bc8e5a32d0317012ae1d504af508f330e2b36402762329aee9e4bdc2c30118773c2ad8dc310464f47a4504742856a6fa24d299b2c5ebd5a05694fbb8c0078b75702ad071b714a30b936872879afd199353fed9b8660f9efd41aa2de79fbc0c0297649acc6b32d829360ac7399359ea5e462dfd7b97ea0c75e14291f3310dd2a5a9189e994c44f48c30764b704175f0e0a34825bec8f782821c1207d7a830bcd90f4205d85d31e43096b395bfbb1845f399e6a6648d95ec108db368caf0314278f1b1a10989d5906a69a8f28d12eb500b6b3bbb060ab694a48f2c139687840073de4e54170f6aa940b3f2a9d690073149305fc94bb8aa,
0x1509221ecd22062dd57960bc09ff9177c980c68d76b95b0842132e51d44b98b15678cbbbd14b8a33a1fa2dd5bdcc5133299eff804bd82748230607d729afd8160a28f96b1e0cfeac336bc0b196fa092aa0639a5889bac116999eb5f933a014d1e2696484e43d128c74dec56d9d344089c5c90919fd4f498338108d5c3a4f68c5d96c826b0c8c2a288e185356f0ed8609c8da7f6642e4830923c8c8beb33bd805356d8e18e89c9498dfc22d41b383c8890b79e36f978e2fa8a1a9a80c17a80a32190889f28ba3cc58fd79fd070228c7c8b11e93f5ddbd7b52d63cd453d0514a2e2b5f64d2013c16dce8a9a291cbaa63eae8de294e0d9ad1a209679c3750857155d1bb2b6d8ded3cc8669f4a642215290ba3a0c8f61a617c0f403f3446c2e98d0daafaae8f9a257da174de04da885922efc2528c4218a2ec9055c3a3a7207711341509096ed620c84e36b1f49c760c066b1153933696038345c329c9564be536294d8f718a9,
0x446ab2f0479b4628fc8be8a304addb1033e2296cbe83315888f96a5f3a63bee4f602ef0aa381edb77d3d6e62a9750b9df1e24981bb32ee4610ae6fd2bfbf22249453d79cfb440614e9b685394bfadcd0f506005ee686a3b16113d75014a329d93c80fa4909e3c5134f8d138cf4d51f60eebcffe970ca76fb46203488a4c12ad1489ff4536288f3376a909b08e92dfdaa408dbfaecf2f851ebc979019a141b4ed6f6778ca87da9826711e8f240647c31bd2e9df59c11a3ea8b0490f2a200f96f0b21bf9e9ab063faa539a25046a37121c7e31ea948761704180964c3d6357402f945a2b383f1b97923ac8990667237ce9e1d8231ff6bfe5c02b378c7488f23ad4e48f39237c8dccd6808da7a0783663177bc147b48c6f4d63980e10a1c0b453a8dbce3e9dec0a2886e8f5a09ca18205d608c343d3e3e88489c76d568e3819e2f818712eae85d96c2402d1b87203c305bfd20df0b090c7238d9178c7d0302b758acc7ee8dab1e0853054c9b69091d28e500322b,
0x6701ebd0b4049bc8240626d208443dff9548a80264149625ffd11a361081c99852f0a322acbe6b5d4295ec3bae8724234299871ec21890f66fb94184ce55df49e90cfff02845f28af2d965d9ac30d9e0daeb0f2d5793d4b970a0e1d49b6a43acef1f0dcc0f7c7b59ae793045a8e62ad492f412eb7ce24bd1684a1b083ced0061c827c2404f33208400723e35720d63583d4b04bea4686c4d8cabdd3b5bc529f08edb92e49c2b6336a80215a86ed8e04835e64bd79c241569eb8efe5341156678f56b9484abdd4de0093573e8190f0386d9a75f3a6019d0c54aa7670f818ca8c8dc1210958ad742c8e69a2e68ab58173cfa5e8febb3f446d66306b89d7cbd3fd98d0b9b6ecfbcf86435cc922588156edc9b97da31b9e5307bb824457b0e4265a2c08cb5389c10350d2128bec63482210fd455040ede19f49822c238903a28e40948690b9d860ca3eb04b7440bf49927342829330e5962305f87308643a0c4fe64f91ee263729123d18c6a7542de6b450841e1ed4814a0a8835d990c372adf1022d62d,
0x193ce1ae552e107dabeaa2a923b9aa52bd76421a200ab54027a786d300361bd2de8c412e8cc5cc2c0f7782595f83b704a323c7d33685c49ff0e1f7350faa55498183938ed455fa2822b30220da14473d08b88e6c84f858b86161c4cb1c385522b7d53ad56a1687b5301611de343021c715c3484826d8e7bf481c7a4f7c6f3718e35ae15ea6fa424663e2df1dd0e2155e5e4ca78675ce2619a481cdf78abb9ea8179ccd012d7a04982a75166783f7935d50d40777a7cebf4f071f1f5e3799b628f5522cb4be2ae96b7ec75a3007521463c80a6434c61e3b418bb480b3e5c0ec63d34cfaa0884669edfff094deb5a9ecc123d8df8a05e39763959ffd85e0398f39c48924a50447a40b5bb91c5a644cc379ea7f90067955032aae0147f1a76d9301b9e16932b7f3aca0cc7c7f465b5e03d0ac8d8fd0d150291234c5ace0e2248085ad4bc8643a6b234aacb6385adab9f925b1ccf9ef22369ff99efc0422fb31fc1d489167b8657f10ffb2e8506f209836132be2481672c4093cda65fb0015793690b8a14ec2e,
0x1b5fc8b41aa112586486517d23a7f4c2eb0241b4ea4d7a6081701c18bb81017785b87ce2c36f40c74c6c1b0eb8c3bbd8d23608869bdb105804016b5950ae0091d65f29826fc62c2d236d8c0390970a155294627b1f28c628097f08bc5775821908ea48bac37fa22c7cfb81cb629829ad9030cf603ecb4a0a088c3848528ea60f60a84d11859a6b523e30cbd28e7fd050913659d20f8669de2590ed2188912501ad00e9164d901701a6d76f6eacc22fec87fa7f04b0109fe0e184292786de8604a99d446c8988fdcb7b098416339fd9c80176285195fea6976960a70840ced70d1a225b0182041c32f061ad0b2c11cebcc9d29f82febd3d6665c1c75b6efbee054b85240f97d3e4ae424f6ada93096647aa5ebaa70dee68327c187844b3956e8dc030b81fbc085683dacaf40abdae78b8ae1b5be65fd8f26deb5539b6a836b6296937cc2138cb46ca4df88af251c41e88a9d994e88951a00b45ea9a3b1bb9ef924614688afc1aa4c8722620c0ce1185db3ed94aa18ce08f32ff6c5ca7de0f0c83dcd80743fd5ec5ca902d0ae,
0x191c4d52b785f0600a538e600c36c7ce27b5581135e2b693ea31af8fed8cf86f93e3ecde62609bf2cbcfbe021cff2a54fa80c03ad1923f50515f0d7ad6500854ef7e5f000aeaedc80cce324498cdc6918db04aea050da7114e55580aef471f2a423222d545a9718eae8806fc0716538b6fc580a0888dd72eba0c43671c1e04452d0173755ca09f9d72f6d30192d20e9a0d318028f1082dd1dad1588f2c8e019fb798b86d062b50ed7ce75731f6a32643c5fde6bf2cf1bc1c15010d633d19610872111dde305921fb59ce623a1e463db510a3e21b01f8c8b873e90790aaa71ef6ca93261a02659d178ef7af28548bc9f8003e8430976776f0251ff83d7351504bef16a6886f94a5405c384a6d55d6eb850bf529479dc06195a8869a7029eced09925b048d68b302bf05e360ad59660cd08bb4fae64de8cd7e1d585cd6fc1ea2e0844b49a382b9dabd8b12c18c8cd711c6ce5cdd6765d4f21c80c9d53c10e356e76140b00ff87da684847fe31d502146e08f9ee18f6e4fd5c302c,
0x7109e5b82e20ac141aa439d42445a6ce357922171ed1891e343cf40cce1c0a0a51e7584f473768c7f08b276487d2c76eb11b0530cf1035c6ab96e1c2a7c238221a2f8ec98a998697fef1f0db496fe3e50b9b0fee4e21dc1880d09db1621ae323c7d028a048c559ac06d088b3e202bf06fa6bcd6f61750bb9ac09d6db5a24b333bb658b1459bae3597a0ab1585ecc4a24b5a2c0621b230c0facad7a0ecdf1392a6a39801699d0f9754ef707e08ad1ebb1a895c7add861feacd4b8ca9d51096bab678c05e93aa8e069ca9347a05bc781c308a582346ceebfa12eefdc8e40afaf7393ea82191e38cbf71b71628bc04fc3a2802a0ae2e7b2c9c1bf7c758e25f33a450525e580d759995d8b1303c616ea3b4a04ef6d35012c2b312a06baa56f95f1d6bb86205deafb3de8daa3e022110c39c339dd552008d2f664273a61215ff3abed80f68eb7b29640c9945aaa4640934a4db07e80931e6b78c700c34878aba0a08c3cf5ec446822dd671213d00d37b82fd09e82cb1eeed989034e796a37e503154e1bc78ec04d40528058762f,
0x65ba3cd2afc5680313bda583c8e16577a35f80063d458e41f6490b1d4592585e61429c9440360c5b3ea43e36f0b3032b75b328e6e79b2dee098d823a92e55ae0a1f4442a033cb34f3a2dc4c92b7db336802f1f656af668894788593bdc74f4547ca04aeed77bfd9198147207732e040443df0201c245cd44836e02edad06a5690941e34423ecf7ac1fd9a16c7a830be7068e9bb1605a2bc1b5f50544c6d2f53169f44a990800eeeef7024c68860578da91b17cd0d9a512d57191a5206c3db4b780f948fea1c51c930972a2588f56c80444be395c082cbdfc30f758d15ba5b08c20894305a01b3812064f1b782a9e72d575de3639ba6293b5823dde4c43af5682f30e60946ac8e5ee6a8d4e8343e103b11e2515aa8f6927a46c2de75d0a26e8479d4294770e7840efd5c8cd33559abe2fe4e0e0f7b51a832508001959a86d5b7247513a8f6265c167254770cdb059b25773111b499cc25e9f47acb74375ae14f7ab09ad4b91bebbcfd4908df7e3987485656d9188d29980dc333701b26d835bf430e7f18b22c78d1eef35496c3fae,
0xeba1894993085c24ad0c41d0607bcb2a33d0370538861765857ca0baec83e81212db0f6f34e22d9ea706e04680c1e92fdabe2410068fc7235df96c0c0c2b28eca2a]
def hintWords : Nat → List Nat
  | 0 => [
]
  | 1 => [
]
  | 2 => [
]
  | 3 => [
]
  | 4 => [
]
  | 5 => [
]
  | 6 => [
]
  | 7 => [
]
  | 8 => [
]
  | 9 => [
]
  | 10 => [
]
  | 11 => [
0x143eee50d29d51fe767957995acfa3df18673a7e8d2767ca4f0ad1f7b9a7bc88e9dc90e23e218258a540951c63ccd04,
0x73f6624cd3fcb562ba41909f442c0e414d1916410d14a2464a3c48f6555ccc052f3ca0c735f3b5945f3cf3a1cf8cc92f3cc3,
0x78a58db455ae7aa2f362ee68ab9491894c110dc110f4de27344620c8af377cb6fbd2f3fd512eada5c9b89608aa5d875ded0180a24edd899c4,
0x1213149ec024f43015f03410b4b575c3fa66afcb725190b9b7365eda45]
  | 12 => [
0x7d3e6286d79b3f517258c7a505f719965c6519c314355f442e275c15c57b4304174275920c7589d75530ffdb6d83,
0x15d3e58c411f1680256122ce22dcf2c2f7c6d2ea6dcf9c4a32320225746cd1311836b24dc77cd4ca9af0b5182f19c28d8a839b6483,
0x6b9721073411e967850b552555acd257495b38b3214e8d1ce4939c9e84fdebacb59beba51e2317acaddc8f767fad20d18fd47afee2c4,
0x73c95ca11b657b65486f1051348f91513a75a8d0c22550c11ce9f3dc57e988f266cc6555722d54b570b558f5cf3def3cc3,
0x58ef0c0977c24c3b32c95c2f3283ca2da549447cf7bcd254848a53a2a0d57a37115c94ce9b121658c11b5ce8f3d552360cef98903,
0x5193ab8965309d41392ac65f7143fab232d6a1ca813f51eb023c5346ccdf82bda2cde8f17e1de2c9f53107220efd4a031c8d22456b04,
0x148ed032c21d92214eb2156970cb649d9036cc832c4de3cba47d4b23f17fae888df744f2ee704fd17eba7ad24de4c6bb7dde3ca7d05,
0x12066456528581ec2c8ab511cd30080b7cc0d3dca9a95e2345845af26f588d2e0eef57d23630cb45fde679526f1810234118a2b6c4,
0x742649ec86396e58a045331c40f93f7a2d5949a9819de8316c02020f6245ad5900c76d33033a93491a045820cff963ab74272220c545137a84,
0x52313ff94b02dcda301a7370fe4924e8d7a0c463dcb373155654fe54948c87a4ee7f218ec9c46958b3479468ec8f3733f471d7ab54a4944,
0x7263e8673d0858b34ae23e419a19ede254b3de50a556b273ca8ec7bdee9e18bcd8452234947f36355a48f6c6888e89111f013777c4,
0x52efcd3eca3afeb8e30b73e7ac92e9cf9c3b08bf8895bc0efc4fc7c8f531f147dc35d5478f147924d1947416d308dd64bf554bf16321b18c5,
0x6dd1c75a8444dc99f642ba31078e36a715c45fb8d792775e38b2f59a36c6b4ac1fb8d640c60f52c9744ab4a969033b93f9494fcf64bb73e85,
0x163275fb197a38d62025cb83fab2e3725976548a3f2a493e4f6911822e05d8c816de5e2360a126f37a14255bdca86138c4799c6f14753f10f44,
0x6b827c6c4b783a74a52510b3c8d69a9eca46c8f38acb46f60e6aeeabd64a67086e7511c127c2888b873f236fd5a8fe713fecae3ff571d171d7080a9153d44,
0x73b032953fb2aa0bbdce5df4ff5cc0aaeffb76a10bc110b9894b664ad2a28b5c13251a8c943a235b819244971ed9889ff71d77ea82c251b4f004,
0x1c6156b1bcb033456968bb3f559980b8929f0b88d55d4ca5fab5d94eb93274fc1f7f38ae52e6b9f515655e73b5c9bcba2ac4,
0x6849b2516e6dabb4af82853e7e5242210d711176121a310dc6ba8abaceacf72f39a9be55b7f24558c2dcab68989eab4aafef604c914f44,
0x1c93f956d35d50a8dbad314b6c550a1b2be4c9ce758cae57397305645e2ae6574f64a2b7122ebad56ca7c4ab53b6f2f763e572f5b1b3158b2176da2e7de9b3c6,
0x6def8589d1aaa199bffb46ef1c29d130b6bea595ff7b4cde4bc9af6a4add19191989a5eac10ed51bf0ee7bf4b6c522fbe7dd553912d4cd9c05,
0x546764a62565f2ffe524f55e7cea3d5f647675d5622f66cd7d3f49f5bf727d8bad822887ac89efb3ebfebe9248bf531071138942349590451044,
0x762191449ba8fa55fb919d9efabff1c8b95d5f5528611997d7915ed2bcf22f768616cd2ba6160fd5f7a9c46e7ec557dcdfe93fdd4f7d3244,
0x7b57119eae535ee657cfffd6ff4e9b5d57f5aad5e44f93322f01094fd5987cace4ad8e2cfa9169b4af565d1a41f62ac27923290f49c4,
0x6df78f88ec69eace941338b74c65f97f565ce5626542c2bf541034b56bfcbeaf140978d3cb97ac93fefa9e329bed2d229315b4a5d3545,
0x74ad32df9225ca5ca542d5de23f26b41af9c923b4f35eb227186cb250b4b714c9b2ac4c95174fb8d31e06bd3265f32ff1e90b25265b79905,
0x6cf08d41c17f2fdb38e11505032384bcf05dfacc8b481890b3f032444c6155b334e599c9827aedfb1cb4d38c2bd2de777c617d61ad55e34c45,
0x55b231905812219c4043247449b43f3bd4e1051fb58f2825f65a82ec8ef1033435ececc0f753de17d96cf4f34f097c384bb2cf482e196c8f7ca92f19005,
0x72df12d76c2a2de4100b8404dc576d782c58bd4b37ddf628d7a198c022b25f914a08fb6d67307b7fdc85df0d1afad2591aab145d5e688e3854f42b604d2c46,
0x62e89399094e066cd16feb4a5356e1f9dfd2fb089795295f8f0e1beaf9343be1b785348ec26a93065595b69fbd927554bc21a2f1273b25b46145e17e6006,
0x77a5a52883582e46c1c92c824e8081d71cd58e960c18572a5142b40e5882c182360b07c1d0b241c672e37828d97dcb3b466f8710c7e6c307331c4,
0x6eda49c0ccf68a4886cf79154909fdb749191635d868df7931b7b4df7444544c7564a59464a58f891d8c71d1a5465846a091cda12d620617859cd2445,
0x53f8dd495d0a3402617e86af1125c508afd39a82c1713b252c8b0898d358c585a9d42467610a397765eb3764537a9cc153486878d5bee1d7afb73a1b4fd5fac06,
0x52bb573db1e81ef925d3ca85b880f5975aeab6ea343741596fee868c865867a4adcb0d59d5097125f792c72d6c278be9eebe3ec7c62a6451e08ce18d53946,
0x156a93bafe74a2389fd17af5b239234d1357fd2fbd167406035885fb1d25089e525dc0c7efe64980d0ad15854bdd23983c5d59d36c27d56b2588fcb26cfd2c5,
0x140f5a3625e64aab9778fd95b65ff0b6c5b252eeaa579e5c089c5e10f3d0e8644f2fd675f8477359cf9e91e6bf5be55ece41cbcbcf15d955525e16621362a86,
0x1fad69bbda1bc9af1e8b3e1dfa9f3b849106ebeb55a3f36c2622f575bf2da9556bbe4eda8c88bccc7d5da407f3ea1faf37af8662caa37e634ee3f28ac716634f3e447,
0x14030aa77f1ab3c75732cac707dab3f7efa107a540d01e1c3c79ffa92b2c7c497f3d5eeacfdc1d0c4406f66766df0503cfcda2f3b2f3432d74292269386679276c3f47,
0x1e77ed49de9f5f62fb811080d28e5de35f4fb3fd28ac5776f9a908bfdc949eb5febf58d0c322ba734a2d7b5899ff8e0a3f142deae88b980ffc977cb6227fe286,
0x1436428405a5642cb4727b6512650d8646a2d1fc212f9482607170b2f10c0503295f525d5750d2f151763ed4cb20353773b3b2f521e49fa54fca08864d8c27a7bc5,
0x1c226d09489b25c8ba2f2d7794c1af7f1167530ca2355b749b2222d126fd6149951c44ac1cda6625527ba0b4b2f90b3b654ffd56b7de4845843f1389b492755b045,
0x1585845235716562a8acb8ac845c625eaff1dfe083ca689495ec213820f1a85e153eac7063faafcf815461d4d3d1c8cb3251a8645ecc646d28ac534d9bed7db31aa06,
0x703dd301474fa20885c24449d2f2450f169526048d2551f04923e85e988d981a16953d251dda2ff605748ddec8c4f542051e72d827fac90f6af5ac7751607005,
0x1c355c426d1a4569f7f43eb77201802736ef4c3cc48e739252b421ff6c875dd559796b6b095f1b0b2f32a25c9060526cdc247562182492133ed62359182269585,
0x1522b1468c46a56977d1add16b044f4b7f6aa0ebea582f558b1d8bb41fce898ab57b24949d33ab1415f46fbc12726554669496ca53b0ff4be096bcad51cc8c4bad46,
0x1b5b2c394fada412e6aff33776cbb66b734a471b211ae3de9ebdb04235e42426fb326e632bf03166f5f3ade7abf429a9a0ad3d6f7b32746b37db272bc3329bdb9fc47,
0x1dc26f5c9cd232f548bb494d771712f7189dcb6e48da48552509686822f789a5cb32b3f0955c4bd73cf52fb2c95d34153eaf837f6bdd0caff6dd671596b405,
0x1cf8494ca55e487ff0e525a552c122898948154bb5a12f06955a55e524084cc90201695d8350d65d9a5310f5d7395c8a50d5d34b974f250fe2194b79208b2285,
0x6da0872614b3b2953cf15551550f0a756efbfa726cfa9d9d9c9c1da5cd384815ae68572112f01235f986251415f5c802289a9490d7c15a21b04904c25933645,
0x53f01899549408243fb3cdc14b5250f15f3d695d714b5f714987d2ba8d920156bd4c152f3652edce48ca50cd433b5f2d53cd12572d10904bc34886b7715d2c5,
0x501ca2e369cc959b2e2cdf959c90293586ce5209af4f327a23955738f1af8abe5ad814ea2baef934d17d57881c37255a9382454ea7e4abc7c94dd14de933346,
0x4875a554b2515755448f15772dc9d48452d7e7997c4b5255f898d921f022d4142bb482d5a58350f33b354a8fb26ea35707ce65d72730a7510f4d322885,
0x19606130af909c4426d18da25dcc8a44d66b1a5a18392f9d7934eb66927d274e5201335ebe2689494e7045d6b8842011e71c7669088445216b257104,
0x1db09369ea1d3b72a260e3ee3fe1ea14e8726924a7cf9fe43f12d3fd26de13fc874fe78fb8c80c5d7911205ec25fa1834bc985ad1e6a2c84,
0x6cdabd2c4743dafeb7d32d0d1f5b91fab7a479f8d1117f5449d672f653495feb8db2fa49b3a4deb6c36e906e5ddd0f7bf8df0eb1f56c5,
0x7a976e5666724e355fcac2d3a7de5ac6c3fc6b71e9c6abcb76aa27b27d7c3fc7f489d027fadc7909ff5ab7ddba64d8d47c97d504f48904,
0x14ab74d31b1275e98ad913a5bb92ba475fbbdf72cbd37b52754449d9110f5b72e912c57bd15272e97bc43d3d4143dee5bbd7d36bf72dd745,
0x152d33c0dd7704cd775eed355d374d91ad9a34dab5424956bad95210edf36f53aec51f6db453cc534743dbdf5354fdd63f5351e7cc83afc5,
0x1ed2318b4d39cbf508507e44ebab76ffaea6fa7a1235eaeb70f189f3cb5095aa5858c26bb0cf6fad4cf2d405e4dbedf9350ad5242b45,
0x1af4d63d4aec978f352cce7b2cc62b5052133aef1f36c715741a10b148da69913aeacf224ceaddbaefeb71a307bed13e4dfbb40985,
0x1ad6095277096b4ab36835ae5476b5efd0d7e86bbe615c546df79809281bba89e457330fbc735cae6c049450af8bb9b50784,
0x164d6777f310c414c6030d132557314140e6e610f9bd7fe64f14b7c9254f1dd19259dc76255b7499c7fe0b05b094160105b2c43,
0x52ea9f533bef970c3454a442e7c8cf1913d80e233603a9efc67cb5d4cb7c8872322acf8bcf23654975e2f4b96d3f346870aa5a7459961cc5,
0x441940844280f12226340af0f8722ea5021136323c4d940ac6712c4c7620ebc3f0822144888e1888d98d917c3af0e263789cbaf0ec652247280a027dd7c8fac8f5f69ebbc4,
0x1f08fc62c4d857512b547f07b41c7388fb61f9dc2994abf12bd6dd9c5b1e2aca59f3b5dc5d89aefc2089e1f0f89624a13be1f12b1e1cb89a3ea2184,
0x1bf9c27d3222156c4fb5f4da13c42f6a4051820a42501f54e13a105115cf122559482e4a58cf8694bc308cfcbbf97b1289428421f3b64c729e584,
0x15d1034c47a3faaa849d9861c98ae85b716bcfb789ae59afa04575a85ae64461d409524ee61eee36cb89acb6045445587a6f2115daaa323e36ee36a9c456f5b103985,
0x124e824c406849c3a0884a2b9b284a1fcc5894bcda847eb210cba9fc5ac96d25eea26a3d9bbbb49a40e98142a2be89ac82633f216f2cad25adbb210e9da05,
0x676570f01034ead0af0aba0a74848d1ce859f8212762041492109c3c547c3e6b9e7d0d1da10210525fe5acca36874ea353044e85aa0d0381a0c84eb1884c14fa0ac20c5,
0x63a46ea016d8c4b129ef8bcb450041a17d51609729673d27a5e84a93489c6e56c6f65f7971a5243c68afe444d9dd8f92aa49e0160ab215a63aca2ef9ea859e15ba246,
0x12537e121342bd8490db3d7109208bc9e4996dbe8292b0d2c5d8eea5e129cb42e8a8f0ca68894e8a3f85bc7c26e082e2fbccd142515db16745a5cb3c94a325200862ac6,
0x72563258fca57e592f12f4db76cb9183f51876fbe634591135f3cb9384405724f2971be15f25680b733247b049709945958b3631d674de894e79793b4524bc86,
0x1c5abfbcd7a9f898c896d85dc83e462109c02f143df3ee2469ee63bdabf298b47c20fa85e100259abd46d20f731c4ee493dd6d564d080ee96e2b6cfc0955b5c6c6c24c6,
0x7294361a1405fc5ef4a7859f1af276f27fc3217df19c7fa3fbf7412864f7ade533e34bfc98ead55a44a64dba1a746c3d8a084f1a1d468955a3a13c907dbb795446,
0x158a5760b2457647a088058d0944dd64aa0312c12c8257ca92b1247a0feb5efc5668ff3a12bb5f5bb3f1dac48882414d497747f1da992595b42492b50243e57b69044186,
0x7fe8fbe542af47f8b0413443d277f5abc58c956a11f6a35a5ad04de2c623e24241764861980a555e8b4a6536f116a42d21a3342f0afb1a4daf8d1c4d5e611513862c6,
0x73a595fc1151302878a53b464523c9928636a2c6ff16f92b2d5ed7484c3fa43422bbff57a549923fd2d59efd47abf70828c8a265b76ea15e9547a5505e9069bdb6137586,
0x78753876924c114df6c114656f6904ee4dd68ed4730128e45c15655b491cedf5bb49f536b03275366227015148ac20bc52bc2c3e1b148f3f19725cb43564a261ab756c2a302a07,
0x4986408562496cd192ccbe6e7bac9a5dbb710406ea5a2458bb7ecb8a30f7445f473a48d8b462ae951815dc4d6c8e95788c8a2c3e79a2e8d3156488d1849fac1224406,
0x1bb4a9ed8b3f6e0eedddbe06ef3dd458be7b5ddaa1eda6dc5c9ed62c5e79cb38b7693674d295d7ca1e736ac350c5ec85c1c5ca5d4b76bbcf6e88b8f475c6,
0x1d64d64d929486950654ccc949ad63850f7a289353d54d6752079743964e5a8a4953f49f4197596482974bda0b5e1a8a4967ef97dc5125dd0a5d78646d28c5,
0x745b926a93896173a88b65a50b0e892783cfd1c065d910936be595d4d489114d889e64f1564adcc24708b68c3c904a0ad8fa1af16cc864eb50b9848b61bac489ac6,
0x7598fd264c8d611684c498e688371df92bd27ee28b5c7421697c76092e90d271d230324da7fda023fc74fa4d3ebc8775ca128ea42744a8d421179a2c36e74e43faf54a22f4aa8ebd46,
0x185c6e37baf4c1ec1958a5c633608b633f5fd866b7c321e84a2150cb07cb05e3d7f26af77afc8f2b22f2d4b47e2fec1fc30fdafcb1f9db47af4993d0792e986c7a2ee6e93a7cfd3db08,
0x15c63238a0d62d329b4415f8f83c063e564b1cacca7f075115eac638fc97da0992db167f1ebc59e5389a57c62a754bfd7add78320d8d8720887e3daeedcabb30928f1c6,
0x6424b5bedaf27e726335875827d9a105bf2d9a11411dd92e7f78bd3442d1114d2d8d5c6fc8e21699c3092f2a4db46644126db88e28dab8c63c40a8ae235493bb7e7a385,
0x1c533558b5c6d614cbba2278d5291796d6d995723332918f8b9fbe368c8d9cc24227cadadcd6e90e98cc9235be66264a244d6d844eb541530fabc64d2f26307b5c26646,
0x12454b348ba88b99bea13f0e4ea22f2b1d6eb7265ae8e8684a8b2b7ccdecd6845deccebdda330da0a6fbc911229fb7ca4c91baded8c1d04361c92d11b999d9a4b59d1f46,
0x72d99261699e6669aab1afbf6d8b084c261d9ace7099f4b99a909ba33b42ee4e332870f1089a8e5b2eca12e83e4b090990c25210862b8bafa5b2884a32a667da12c5,
0x75259058358ead69aa4fe2b33acd2e6654e227e11984f18ead5232dd806bccd0b11f69654848485e8a9ac84af1173f8e574e6899652111b21d6d238f05abdae0f1218882246,
0x1c1a6485fbdba9bce9d23219a48fd83df6659443a6f07d5d55c2e277c40b1a767b39098bef274a660e2a41099524ea9c89bd3f452e7aa465041684bb891e3683a0c4085,
0x6c6f899ed72488746f5774e3d1a7c90c448e7171ee721d7082b7b0474acde0a9bbcf7059fba52bf1f59c4427cf268a061976a24890934bb1b6921b7aead6f0e0e76686,
0x14c64e568b1767122eb9490c4893a3a3a26368106c42c88a66a76696fac41692524453b93dd909269b59cb65c2fb723b744c692dfa0b34497d6af75d483afd3a463ec7c3b86,
0x18198acb3e2b38e42550c3a56d774a8eb4c9e532681269804ba095ba759aa714985feb966401822df1bab5248c427ec6e8c9f88426766a322f73756497baa08586ccd8228c606,
0x57aa0c6e32209f4b2f682c13a82b78d56ec5059cdca9284f245b9b0b8dded58e70588a09c9154109ad8f20e8cc6a775c8201b98f431672eed484a4a2446388f42615068d72cc6,
0x1ddb845a77fbee1bdbf93f4e77d26afc6fafcfa5694f868946922ccdf9e86f8ddfae046eebb13eebf35ef8d0a55abf7966bef8cbf6fa42fb3e92886d94d159c5d4551d4bd156c7,
0x14a35912433d12c58528c74d38fdd5d99c3569f8ce4a14af74870f7d49a64038aad425252bc7b4ccfe1354529262770f755eb8ee4b90e9f52bfb955e95ccc4a86ebf70b728b8a647,
0x1cda070094c56d7b624804d57fbdd2c551b746a537d8050e7715c14fabddbf6c84ced5e1137d8739a14668d6f877d81472c32397bfb5492b7d13fe44fd24cf167abf57f697c6,
0x55ebf56ebefe6fd7af51be60878c946a5168458ce54a8b36bfcf6b2646dcb74a104d86973b9f33bdc06877fbe53ea51edb0a8f391758bbcc9025d12dc9b9210b0d5210852786,
0x1cfc4cd1054d91b5ec045e6b3d8526934eea74f96cc82d46b537bfacc3a127b32a0d91080a8358bada76c6e9d1f07139fafa085a020d056bb6251acb04231fa523bbb7687aae46,
0x1f7ff45b26b12cc74930b54913b8f0547d6aec126b648bf10d5061307d7f6b7cd224ef251fb345ae928ebf756d46f39886c89de4caa6e4dd93c14260b7a0f065b7b4524503047,
0x15bd3552fd6798b8975bd122448d01afd0e6f829b296ed6c44adf13b152e4080a9b6f4f35aacda013a8f5badd1fa62e9c7ecc96ebc84f551e1562d61f5da253438f038125be06,
0x52bedc6da5ffaacd12b2aceaffbebbe49791c54930b4ae6e6d0ee3ea5d12450f1d02ea4dd48cf4dead22f25abdea7dd13e6b5bf45ba76fc75617de6f56f35142ea49ed51f5387,
0x70d8c3a1d164dee46ffe546115597c8c8fc9acd2c11f73428655275499bd798c9af94ca9c4e8bc98d5917cce1323ac41ecac6f2ca874abdc264b7181c76fcd123b786dadc6,
0x1e7aa2238dd124d63c43484676ebed0e5d6fa4d0a3336868ca69e982479152ab17bfa461b0695a6c087a8f6c8c526590c40b6afd54b7c0ee9488e5a65720a3492350daab58c43e1c6,
0x1dcacf6a8c8abb4ea2cc54467fcde3889ac3ff2cd56e6db7290899ac13b669ef68a4b5f4c23d4bb24666081e0bfb7428cd18ad0a0109f7b4922cbedeec7efbcad7562386,
0x71892412f30799462b94d3f3ba752ecb462561bb31199d6fc9034ae3f4e95965d14a09f9b43e6081aad10c4482c425e82c1a051c8ec78dd9ef112a8ca55bfebd2295ec472bfc6,
0x15029d3fab4da7d4384c8eade26d6696f38266bb549fb52aad0fbfda4b51ee188aa082113ca44c89e3b6fb9f531782d12fc9d24141a64a60723fb704f76e47166926bec5e8aae5c6,
0x14e6974af34487f28c5a6ff860173a2c6face4674db920d3942a36104bd7ab15cd06dcb09885d7ec370b8db4ec7a291582a845121ab51e13438553311c36714789e36f2bf6ce986,
0x14f24f0cc4739b2b1b3d2a1b3ca8ca21b28864164cdb53f6d7bb34251ce44d4bb3dc6eee84f9a7198ecc7b2068746e7d435b493ad3bbc1a8529b356e098157bd850dbfc646c6,
0x785a9b4a4095abf50d5b7bf175b3fe14099cde66ea8f4f91ff8d428af28252ea3388647ea95f291d5b229767ff2fb95e292fc650e3567a57dbbebd5479a8a4c6a6e04506,
0x1da21fee5cc40f768dda7d9285217aa46a576a0939b3ef8ad2fbcba4f69e5fabf628e575c549cd6235645f539d42d8c76770ebd5e279852651b488c5853edc0a7e48bf30c6,
0x1ddd1c4a16fb33dd21b0a0b5b5b1c9cde135d6ea746b9d2a8774b851a753d870180ceaae78fc6f92068fe844917e3f24f2aa4c4b7cd8b23e86d567f05afcacbc6e21840d4dd46,
0x1badcc346a73eb0307b748e2514ea40bbab700a78e42ae33d47ae4575fef7f5b75304ab5b97ef2f7d4cc34c6b907d3c0d6c5e94b5409448eb22f21064690a55737f63524fb4c47,
0x68e690b92cf2a90e88da4697db30c4071f8948616169ccfa2356c1d05de6136ccf760fe28790cc440939b09c6c2ccdd524179bcc4e37b91343a14866e7777f5a809aa4cef5c44006,
0x513b5572ab76425890a986c12196333adab680f2b021dadcea7774c51e8d1caa97a2479314c2271ab3c5ccf7348e2ab4edf421ac26911b9d943c2d127796c93d00bb556686,
0x1c060b31db2786ff27f2a5539c5fda5a2049a6cd07a1516917b1701372787b3e12b4b598e5be3b0e8346ec3422103010da5c2aff3a9045b21643b6c252db7b47a8b4b94d76646,
0x48aacb1abe466588361d152532924c655078b456ec687462c7410c8b49cfff599b57e5caada4acb2a84c566743a0526bae2612e8df18bcaaa732bc5dadf26e084686d21d1df46,
0x74888c9927c49540e9b0104fe8a44a0ede1b038ac5a3d19a3ddbd254331688416027d056adb36a720f5d218b5221f01effdd253ed3387486140e573c9accd343fb9695cf6906,
0x14572d464f3be57b835a4d5fefea2f6f3a2ec7ce831449f1f19411f40ab59a90802a3ce4d72e900acc17bccaef0ea88622909a6d8afa9ac73c9e201934d97d2109d65f4963c6,
0x7129ada303cf47cf6d163b6c0cbd025d7843b16afaab844662a927ae814441d3874461d15a057d8db2032ba04fc624f7f404130f692793426eb6ed4e2935df13e81cee2d6a146,
0x6778e8129cdd30f959f19cdcce4b11111903138337b80c4433eb1333433527143110ecae495d125743069b5187a5dc00a1247a09083,
0x1cccbdaaf79f71a085cbf684a4f5e41bd2b314d289241c0e52bde53ea53cce65979bd756af4fe6f96faf2b6455995498fbe1c963f1bf33c5a945,
0x1c263513309140c39a704e5c4ac10645a58c20c0ff3a80c32c94ed013f2fd2038a90b9de7834b4f58594741e563b830f36cc44508107ca3dccda6a85,
0x6e405aca4e93b405fcec287995958c3b5cb334fc2830484bc3092b0c7cb40cf4ec2340b38255094b2d2166749cb5fb38bb2d3094ef39396fe9359c5,
0x5231f0c257b13e45b4031323b2c43ffcf0d78a4ec0b10127b53eb1bcc69e7d6448d775840d7849932f0326cc0c32f045cdcc212cc317337df269e05,
0x57e3ff431d032d712b0ac5dc32d46c9fca9229e656f35ccb0c305c4c4cef7df5fcb53449f1f8fbbcec7c32a80df040404244c20cba4b4415cb16c5,
0x1ff837558f99148bed770106b1bff71bab2c153a71bbbeba03520b4f9972b9f7525664ccfc153fa3f055fe9693a78e6f282bfef1dff2c5c30ae50a1e86,
0x160bbea197262a4bd997b647af1e95d91123d7d98d152f653dd6bfcbdeb3f1633eae99fb6fe7e9271ed66e0aded4307f956bf52898951fd7b229a086,
0x7b5eaacf50fd4d5e4f4dd089c395db8ccb6cb409e6545ff951332d7a9fe85a29592e7409699b5d85640d50b3569088dc96d776bfafa64f4cd15d685,
0x1cf6223055d7b376d7c40eaff2b42fd7d758fd34b10b27035b324c2297f3d7955bd54d314fde303e502210310824d5c42bd53256cbdbd36ce332345,
0x1bd67046ebef059afb25e52af0aaa8a44e515ebbd84068f7ff377bdb2b6c9b2786d2495e5f0c54aca429121f7db87ef56983acbd688fff4befd539b6c6,
0x1c32a13598be68f25d61f22dbe69a6df98c3d9babfb5c21b9ba177cb0527766c9dcd54a2644d6c95d5cc34bc13909009e24c8ed3d7030f85ffb2121745,
0x1caf51f7f2122c916d29731e8cb75d47414455cf2545bc5de84dc53840526fa62e93138459777cc8544f5433a44456f240a5439ffd57ea94522a6985,
0x15df75b7dadf366dc67cb74e953db9feda615774d0ce61fc5ac1270513873f8a5d79c52c8f9349b6ea51ac5052d4efb237cb57501170ede1ab47bbb186,
0x6a8f056646e5b5c4defa56c2f4c44617549a39433cfad3b47be95b5dc28a5cea9baf92d77e99552fd2651a93f3eb288bcd5f92daf57e295dd1585,
0x1259985cd7975bd57187d29c7bf720b23ac1112c834fa94d31335e7beacf7d51d323590825ba5435d32ffbb1597fa45ce49585d5776d725ce3005,
0x1f95aa5243619fa100a5afe17d9233049ea5c088d55901af25a3cb988928bbeba8494077ed316feeb55f9b686e40109225da86efea342eed15d436ad44ab4c6,
0x533bc94099ffbca28bb50ed2ac5bef948d74d32a825ebd028521a5cd9bca51cb952a16f2da8edff49541004753f51ed4659514940fb2d832097b297c5,
0x57d07be70c0ab5df938a264258c0b0cb1b1ea8d8ecfb30358aa4bfc40637a4dc989cb2d72cb2d724040ec95cbfcb2ca9ddba0335430280d98bbc85,
0x6ced2a3cc8823b0a90d4d8122e3ddd50102ad74766a8f36397a4e33d755302cab1c80c1dc8d5a657717eac6aaa66248d03e6254f88b24a902cb35e45,
0x164b3d03ccd2b3f723d6e648c0b9ba0f03553c7070aa9794f7b3e22fbab0eaf186a269cad3c335073f72ac31b7d490858e41d7029b8eebf4e4a4b5a3c45,
0x7260487b17b2b29792aeee2a269455fb31aabd63bd2c6cf9386623cf3dd40bb18c0aacdd6abbd2b92b492a2d363be4ec92eec34d4f25012aca490f1c5,
0x48cd8904558233736c367023363945240859f3d3d8d5b1175725618eb3174d7985242813028a896071ae955195d15753cd40e766ace55449cd2ac4bcf9d3ec5,
0x15d60cc50c53175812d7b589e31d20689cfd39a7658be57e7ce5eb2cd89f710b13637b634af80a681c48489d8d8db1f61372732cdcad7346ccf548cd7617b705,
0x1cf356699d84d1664552f5a2f8c888633ad5214b8ae1172122b2e0a1c726b1bf97d463bdaa3fd66ba250b3621562e0e4a3582ecebf745156314e93eae5531d3aa61104b06,
0x1fd808a9197ff6fe467945ca59fc542df0c844ea4520b3df7864fc6ea128d1c686e380d1a8752320e4b2a672b1f139d4faa33a9af88822b350dd33afa259b58f122c6,
0x1cd356ebf251b622d7c213568520a8868bf1acfd9cf52bc79ec8846243ed6a2a948a451f461d11a19b230d23c507351a8b482cba4a44788baf269b57f5a67a6546,
0x131f4e5f5fa3285e392b353ed9f66354d19d8026654ffea4f24eccf4d5858a9636368f06cac9edd61d3d4655f5dafacb653413d136c0b35084d942646b95745,
0x14ec988a8cfb441cbee9451cdd28242f88d85772c94d984834c7896a8aab641cb58a69479bb3bb777cfaf4e8ea4a227d15784b9fcaedc8da4ae407e58425ff7a44d06,
0x1d3575fdc404fc8b09142227732c4571f3c86c2b09ec84a27a8897bcfab7d2519232162c4de37776a21f09276799d42c25a65bdaaf476a74149888824be2497c5,
0x1cf55c77cfc8cec3254ac87e71f07237f5795f654b8d966152131e41d7c7a13f751b433d1b393f0c487dfcadb55c7c372aa637c560ab663657d53655d1b7c5,
0x7210fc5b4c84b23a16d60a5fbf239e463b76d683b3a617b763c6a2c8fac89191faa6fa98cdb2bb2b72347b31ac9e9f1a2abd9d9c89192aed786a2d1a7a8d48cf1d3c7,
0x14fdf0496dbab274c7c087d5d75eb96086c55e96b5fa96366fdf57db4cedb841c65c7750b3f4af47e318b77137f2f73e98c796bd461441b558f58e9505,
0x75e0d7bd3887975f43af30ce52b61368eb1477f84427f4987150f12b3e9df641128db2ce6c223b4bc3835629c9f99b3201af5100c7e95d207b22349f3a5854a7c6,
0x1a9161265118f4615a917c0ce41523c5bb4260b1a748bcf12b31bc5d629cb1446f5aa211fb7c48c50a84f9fda8ad707c5aa9ea236c614ee54be14445eb0986a086,
0x53da29c5fa43d63b27227563973a087a011984466a6be3d0f831f861130542472448b9d31390eb98eb95774a7851d0ab64652e9058929a68ab537995bd15e98999c6,
0x54713016b374171533f471f5e9accb089e884d1f501712b371b894c45c0bfd226acff12bb227190101031d717392bb0c154b6805d9f6daa49091711f0505185,
0x1e5451bdf1eb15345098b9fa4392154e05421a7e443c8c97262a7e2cec27f253c0864ca1d0f8d08a04243472af95dc086f9df063f1a3ec60cde7e69304348a106,
0x561cfc3b5ab66e3676ab2ff6930e5f5f52d50c43ae7375b29c4db22bf286b7329337c7f7ffb505c2b1caa4f0f7ccc8c25871961a3e9d3d18c9dd158671615bb7e3e62e47,
0x73117b4ec68fc9865848c7355cbd41e55eca4123f9a1117471e9af824fe4f0c227faca86c97ef535068547ea53a4523af67bb352364eff6d451fa70dad4ca5a72d86,
0x1a539a26682b990e389fbd8defca995a32d470906051592d363767bf6790f2b0f467036bee75b3a9ccb3f3b577085e91d5d12f21f3f0c4389dd34cc7489d61b3d4747605,
0x66e4bc42b692451eea346ed5152b4aabcad77ee3bb86a887a78eef6e411a9e257d01825a45a122e6bea2d5888fa845da1a9a2146c8f7b33f38e9c68d4894c8d56e546,
0x1c83ab8b5054a53509456952c7e8b68a4b7c59bbc45912e3fc8b9bf5b0dd7d306470f93fffed545b4ecd998f1c5e4f19197feb4a8f94ba2f75ab92c1d3f496cdd8587c3f87,
0x536c5ec53336aa6e5fb377278d58a2d11ec4fd17d69b5fe4f76db50d0dee8555b0cda1d5bc8a9fd8b6cda2d6b17dbb79e2a63815ac14db791ac9d30c15fed64ea2495a5565c7,
0x1a9402516e57d5ed7c0ecd9e7c1c2d7faab5b5faddc8d51d8447fe7aabc902b1fab1c05218bc556f3287c7326ace1d19d557d3fd426f9a612a9fd245bb612ab77910c466508747,
0x53a4749fe4c14dd12dba2f5419bc5ea7655648c4ba3f468e25e4032fdf0ffd4eb7198ea51cd2280c4667719485331cc46e06965a55c060f449651a632ca7f96b35feb5ac56686,
0x14557ce55fb2bd6ffe9e3cab195b17dd13caa321224a704cb727d71b5305465cb0dd832244f7a7a5356a31febd94645d1fba5223bbd68cfccf6e3cd39a5a76a7d10740971db76b487,
0x1c2e222f6f11cbb9762d5bdc976688ee4e2cb5247722dbd51adac84570bcbe6f6134c241f3ab14a082ea90444feb63c7315c115f541e890b432e916de461405171544f457f20e5482b47,
0x1d77211aafc6ac31d48dba9b03f743a9a272f4d7bbb92fdc2e8d494471b81d233ad9f6711f846527adaaa14e567c770245939fd48713f760503d511d3ad4d73911fdf7495304372f287,
0x778e14810a48573f25ef4add3256323736df846d21209ddb78854e9aef32c5b52c0cf93b39dd197403752c5772246b23f676cf71344cac9085f3a70446565c0b4350509427bb30d0f187,
0x1e95572dd7fd7cf4f5424333f0b25697b45523c85b33aef662361e48f5f317cab36e0d0b7132c158ecf3b59329b8b0f253e5311868caddd938b4f191d9e671943f4ecc3d8d2b4f4e87,
0x6d92c557373cd5e7c9b2e3c3d13d1c79455ff0b45f20c7b274f272a8ffee74ff0f12e916c9a2106446fd5450751cf4c134fdf4f0a0e78c40bd131553165d25b01f7dfd09215b60e807,
0x727d4834df0c50842d2946bd41daeb2753eb7ce923eccb2840b75c49c2677adb6f1112a164a9a566ca88646450bde08b5054a128dd2076167398ffaadceb25bf249f859e8412506,
0x72b035bd2a1709d87ed385912b45ed5374dfcefeefc71703c9c3c57c746b3eeafa144e75d70a419238def4ebcb4dacd541ab37d61c4cb85c7f149361fe537585879e6d6147b6dd747,
0x14b2eed11f9d98c85045ba3b532ecd3755b4de0cf3dd15da76e37433187c125f485539f03dbd0f25004450ead41f5e1b332fd6db5d56b4dde4223f8d4fc112db6a4e95d3a924a85587,
0x71549e15573dcfa3d6bddbfefde3a5b3b16f663dccb5ffed52ed78bbf45d9e4b2fb3c4e7ebb5ee17ea95d2cbd7a4fb9ad67367bdbd576a1d299eba2f6df2463399de0ebaf9a19ed788,
0x70ffb4fdedf702bfd99c46cb40d9572e75de716a2ce132590cf6b73db50482c4e2719a75b85e2a7c167b072b2785f6b8d0e03520f46774652ee1532bac9d75cea311e86,
0x57f84c1a368eaf30b85163c3f0c36211bca82ed658e45afbbd8b77e458bb12f236452512231e81c8d9e5e95191ebe0806733780ed0708bebcb8f395cd7af2734a046,
0x1d4ab232839dfb1a0e592ce67b3e216fda2e2274cc2603139c8be7e8add6762c7f5921b318ec2af35cfc60e72356f9f406637203c588f3b0f2a5216d9537be4a6746,
0x1c6a76ae8a35dee2def5cada3a4a99595a6daede9462413b0d241d2f38e90bb44c3bc1217eaed9d6698943e0741559ec0ed119da1019b6070e86705,
0x121b0e8a28a28a28bfda3688cce888fe56a75f15b347db66389dd5075b05]
  | 13 => [
0x1e14d2ee54d45aad5699a64b55b18c6334913347bee493b93b25ada3bd714c6432e28caf9d785d4dc2ad6394dd73b394fbf0bfcd74d638c5,
0x6ea14023a696121a0dd46b42311e1d38f5ccbca404ae4279f90885db5224906cc06942a34cb427c28d4f9fc4aaed20a8199056981b7c952da9c4,
0x6b5be15757a9ab9f7adaf46b201568b6bbf7f4d92b3d74513455cebfcd33ac82676bcf49fcd95f8d95fe2418bba2de0e0862118742ae742cc5,
0x1cafc1cefde48242feb792912d44af623d88444ea16fcf3af2d45134ab64efebacf3d588d27cb4e5063d0d5d22b63facd288f243ed2e88a4344203c9c5,
0x147c90b5d1d777743ca6312ecd2cbb4cebb5b96922e232cdb2bb15043b10f3a88940c93526ed6d66d143dff32358c47a2b9bb447bb94fcaee45,
0x7614613b2c38825c97ed594d7fbd95558e1115302b52b7149c123aecfdeed3223973643c499e67504cbaad753b9335ac9d450fdd6db29636dbdb56c5,
0x1aa49512427afdf57c38b313ee2ccf057fe561e0adf040d5f403576f8387555f4cd0cff407293e889ac4a22fe52533948f1d937eaff5199294f1c094edd89af1f740fcafe507,
0x77978a649fa18fcb65fe12793d330d819646ac17d93473a7bfa4f5b1326c57cef91ab0617614acd52b977d9adf3edb0a55efedbbc96dabdec965ee55dcc549ad79efb6fb11f6e5f5c8,
0x752452c42d348ffe5cbea3d3442d28da9f54fe3367fee4513e9fae9aa93cd4ae5d56aad2c1593af7e6f0b0956c4a4965424911925db1d5bfdf1c6933f94914856a9fcfe7c3e47,
0x1bd4611afd432766655445517249bf7616253b5e379fcf75405abbb5d1a5030bf383810548ef35a654b4c6463f185523f18fcc890be2bd5c67716463e771f77fd5682c2c4b0bf87,
0x64526bd4cb8af3174505d89157106e94c9619158d3e58d704155fdd808dbdc254954a85c79d625c94448f5f1783da47b909d0bff69d49902cf51fd946eef148e3677b1684ca36447,
0x518932092a76ad23b3a5a09d8aa5a0b5a05c922be48c932c93756ea027e370da353921924ffedd2469dfabbfac13650f3098babb208b6fa44a8b2cd8e312c87a392aa48d14cb06,
0x580c5715dd7356b64296034afaf4192a7e9c5c5e1440180e7756b5fa61175a9420840391f0403588410fe136ba45d6a02e4fc1b3344009927d72ed310ecaccaea237eaa405,
0x1a1d41a961317436b4e87a59d22f85c52269fe2282a78560220d27e9d0ad9da4746b64a80a4287d05827f9de23419dc5e13329aef602baf0b3cd6019d677289fa7980d0e779ee0c5,
0x16034a80e49fbf80bf168320690cf2b15c5781e259d62690a74180a4b765789e229c56009267792497389a449225b567d0a69e44088320f7cca1e92a1316b20e9a0096632b2585,
0x1df25d13224137d566a57eed216d9f21ab95e11fd7ec10243632ff2ca0cfa2f7a473f6ed7c8f270a744937959ad0d69446ec2417d291f9dc3f9239ba93808685d96e946bf56a086,
0x146f4948ed4fff93ad2d8fec4ffffd28e4f63a2bd9115222142c0fa47f513d4e977fc4522b410bd09646d3d57f3f6144e296989850b43ff893d51fce22296b47ef91f968a47ee07,
0x156caa29b195a69d4a511c492fd1f9b40cead88d7fe90b6eb9dcda8a42c7433bf78496ac98afb3498914a463d08ada4b4221f6c60d5d9c5f282b67d228fcd46496c163e86,
0x49ee1e182ecbd9d1cbe23469ce2d9aa42ee335d8fd02789f2478bd0e0b633c80a98fd931ca16f62e27f9ca6b219f20ae25325e6532d88ba8e598abb1094ab6b6314e09ee205,
0x694949b30b3023d191969191adbe2d362a1a07695e864d76986154032580217056e619aa629a5fe2d9aa472c891652860b2f6a778c4b842ea10acc6535f134b3b87985,
0x794972c02091526580c3629073daf2882c5ccaa931659586cc6ba85b256331b58981ad6b547bf92fa386590f72c431744a54a9448913004,
0x149595dda45463d4f1d5094f33d5744c35ea866aaf53993e541c3d7a0702853f55f3f23251f316ed86444c8cc92f5dc8539244a9aa4d405e42c3d05,
0x664f9517210b009fc56576accd72e087aab996046d70551728d750102cccf4041914e343c71cc4dd627d4930939aab3fa355111f1b54d1b1d054d6c5,
0x1d50f37c4ff58ed0595bab3312dc7d638c5f5aabb5b51634a35b171f6b231cf59c5349fd759545e5e91143e68584aa303d9f57090d1d4aa24b2309e62005,
0x18e2a58ea5958b65218665c8b21d93d9cd20e2a6eeb8ebac3295655f0c8e9409f8fcaf12ca57f45f402255997af694197cd110a9545967d67011a7d6a85,
0x164721c130446320462b9da7cd62f367cd50ba25503d490e58bcde393a9a6ac6d0c214c6e5819d7374eb31d4d62ca939ce679aa6389d531ac5d8849aa1542f2c4,
0x1e9f101753d750289ce985dec515d4423564a0eb8baab0c38d49915975c98d028840299778959226ee3c9871a6d768dc1dd4462f32715ea6cea6d11924de8734afe9306,
0x1f5afbbb29be99746e7bb504dc49f7bf38257278b3f6911c9cdc1bcafa3c1c9c99da5a1d4acc9a7b5e4442b393f3620773c111dcc042327db63692fe4dae2d848a9f507,
0x732c146b6de96567849a2d29a9492b1535fd7be6d892dbd609b815d54b0ce964beed4eeae97c155cda919da6372111eb0de4de3634a57bbc214683afef97e4bd74ba806,
0x1dff7214a9e8bfad408ea0ae2e37dbbc5dbd2552c8554e6ddd12dbd613d2fcf36ec1a5b30ab4c6ef0ac4beeec97aea95828f126f1895fc97dc98af709ea6377a4aa946,
0x1485f4a58f8934da57e7c54a4e16c4c6dc3f39a512bb3118b54a538ef38e0b093c39554a455f3d36a9dff12daa4961c292c4b9c4a4fa954a24935cd6399a9f73e5c6,
0x71b1b09311313dd4c4deccc4c562d3480c54daecc641c8c7404fcf1ff4fc7c4c7e3723131f4c421b7d2df424dffd2fd356d034b494d0101034b41374903485,
0x1d426a9f4b26884cb6314f6797c95d867ac5e2292540c3f4aca9c7d42f742dea67b4e38105cac41616bcb2b2db6de032909093586c34d4cc9373646717ec44d26c5,
0x1d68de38ac39325c62ad912ccae1304b340a9caea5357f7329344334e956f9952a619a4ebd8d54a93d49d1a2b11f2469495f915d24b4afeef909af5f113084febe924a2486,
0x544b84069d6d82beb8ea40f5a018fe270d7e811eb9aa64dc23fc23dca5e0c291241932be4171e9649629188ecc90a63743f65d525dfbe2b2bbf712c40abd4b8446e1684ea6172c6,
0x68e6a95f7c66a74aa188aa528aa496f1eb235b2d76efa378ee22c92bb440d697d1f26290557a6782e16d96c2ad69e6b22b30091674b14592cc1755ad841ae99091b5760a2a906,
0x52d5bb4bbfaac27f33ce4fe1362ebffb0877619c58b03665a010acc6ae4bab0397fcea9fe046a7f1eae453e33f6529557db209f8cf153a17b148c5da2a750b340d20517a14a4587,
0x52540ecd264735d0ab88642fe3ee5392ff1a47310e8a2dbf723713eccb483eb35324d5de4c69beed38d4ae3e6ce4a369105db7b197321bdf43bbb1886e3f9306761531c2432cf3c7,
0x76cf644e990b4c6f524f2d2906a69cd646e5fcb2db8da3b574547ee8e6bc11a43fc7150e49f1dd496ecd83e91dce3ef0c853ef4f6a43c8773bb633598ac93da93323b63ed0a4e3807,
0x76567fbf84479f3b93c947a625502c4f8b32dec1a5b169c875245c536b7bfe5c615c4370bd75af3a20d2bf2de20fb69653373dbf3c31319abd0b66c71457d43e44e753491bff4887,
0x1c548160fcc1f0d7adb4521cd4cb4ae6c67143467057dc8dad6bdc1c83d15c49af945144b54515fab4f6870559a0a2e2467329e43214b33548f94b322bb49d4ad73fc2450840be07,
0x1d3edcf7b773275df0d0da146d5bed4650380f5ecc54aae213c29917ddf4840e8321b2bef359502cece4074848d05cdfce085ce96c97efad73a8c634542d4b089ddcecb393f3507,
0x1c1271769e5b2cb94bdda2b262d7dbb33f5da6eaab3ce472e425099a4ae2b1f89263df37dd51854c41cc1074ae499911ac1e035926648abcab35dcbebf9574b980a9342b54ce046,
0x1f351d7b5bf1d45c4b650ba750c810cdb4794142f36eccfe55b114e4b0daf3ba73643010ec29f5ea9ebd0deea5b7403ae896ceb58382dbdd5d4f14fffd5b1100bb4211c212a246a247,
0x1fad9d41ccccef971e4ead1cafd5f101ecd349a290751ffbc9314a77fcbbf15bc98747bcb36a311bf40f3d6c4076751b2e3d7bc14ab3736c8104517f17bfea721bf6a2e0995c12cc507,
0x79bcd414451d9c5d9404175cf1cdb8fd4321bc56b5dbdb4f4ffff6e9d049b3a233bd6a73d21ca74be3bd0891e751e875bd516e7d9d10daf9dbcd27b32442ea3ba7b6ebfd285a07,
0x5409cd05a7a53fcb83cb7237ec2a717b510cba830d4b174210e7ebd3714ecd1b57dab4f7dd4cd10d1944b8d4f6acc9d5199c4c6adc0f1f8f275aea50de55e134958f4e1314990ec287,
0x150d557aaf5f047a3996b29fec855d171e8958cf67e94c062da2f3362f22890a4a39eeffd301138681cbe6fa2cb5fa5201abbb49d5bf895f84ae6106a05751edba0901d74a43c6,
0x1c793550f52da759f7d637fe71f5eb7bfd1b3cf35877a9a573a456cf396ac0539ecabdfc7c7513c73c5820b510b98a2c4f7f1ab413416f9ac1e5657674371fc7abb6abc95b119ce87,
0x18846376a626f69083337328af71902dc8384cfbda2f59aaad0a3d0db4751e553bb34f35960f14dcfbd3b7a48be7f7b7f0e8a4f6bbb7d1dc57d0b5e31cd2d4f9c4c8ce5e07,
0x1f9f343beb26d27cd3fd3cf349fca0a4238e775d8f0a97b2b7d285b34900a751fa5bb16e9b3c790ba9ae4fcb269a5589781ab050d1eb2a30e42e93bd51f89095119206,
0x727cb0232e564ce6e183410a52e05a68b792b661324089921e9c25bc30ce75f4dce7874e649f136f6c89488b58921ad9b4258eeafc5f28513ff2b6a2db8f33d368fe5606,
0x6cac545c647ba39e3d13453fd49ecce3264e6b3093cefe96c7b4e4d15c8b374ffab309ad93f9bb9386adb6bcc33479fbc497fb5575c1b65f70d958e59e970885c371f5d45e587,
0x1b191b3b04b6db66c1485f35d5dd0d4561554dd10c958d3d41f992df8c0b47374d034313250941425674bff7c38baab78d5849aa162d9f9dffd4694cf0dc5a6ed3a4c519d73753840c7,
0x1b8ff4f6c533d090db4ed2dda513a552c648102d54b6e17dd099d64a10f5e96941bebb26b2557b155f8eed42f4bbc4ad97d41934f44265fd56adf95dc4f92447d065177527d8db4e07,
0x1c3b3e3dedcd091d551502c949aa130be4aa8fff376d1d43504acc84c5645994e4e54253ee958f15efd52357126f6b647efd5a42533d89ec0fe3f90e4895ae559b02eb1e5ac96e5147,
0x14751f9bf75f34fba0baa1c9604a91c8dcc2028d9f446336a04c63918aa5520e562c8ae951299649bcd90bcdff5227955a56f9aeb6312a2c2a6eb6e6a923c4aed348a4ea746,
0x74776612447d1d58caf47d902a1451c4ab46443e6574e9a28f5666666c11c8a603bb97256a008de328e33508e248c051b4b09155b69d1dc2779552667569256e6777a584a046,
0x1caeef2e4aa969a32aeac2ed15d1025e207711ba3bc9223f33750281255ab454acc615ee655ba72fbbdfbd5a8ec347574b4d2dddc45664986c496aa34911bf33434a006,
0x7d91b5231eafcb0924613cb4847c94e60985147f225e46b610249e3f2b13dec15f5f488ef798caac101a88472f99957e66eead0135d4a9df8ca846f57415ab0bb477ddb3a46,
0x1ca7c4791ad24ab75d5e29a25dd480fe41334a6a19acae2082a0292014599cc67b79771e92235770aa68308ffbf31a44023f4929cca9094e64816e7710e4763125714180d3646,
0x149ab68e9a37755df7cb96ed5abc82a9b4d995bb33ee8a03312a57b89ee212fbbbf77ed01477633de6561f28fb5810947515244c4129586f57d257fc5867b0fa86,
0x1f7fedabbd22ee12eb70f2eac25d248d50d1aac1aa44fbcedca3aa472bffe76c6625e968dc2470d5eacc76dca2bf47121aaef74729af87ec8240d691ff93d9bbddb86,
0x1924389d63c8e7cb8ec5ea810ed3ecd53bac6eb2058af5f7424661241159757672516f2d6b879fda3ca2a7687523091e73cc2e1ab4247ce7e1a2f30aae8a39793806,
0x154122e7e09466f2d8893a1b0ecc91ea08eecb0e1d52d139aace67266c5ce4e152f9cf636579b3bd226b24551da21151b44511c23d4aaebe91172048bda79544bd2311a5286,
0x153915cc4079d9e780c3a9f369c9248b319099a90a879e43756f71bb9c44754f92aef7529517a89f9bc06433e1227572044f267efcd4b3f69b143a9f23272dbe936490a1c6,
0x709169ec030886aa4073687c6913f04370848c8b61089e2b20875390fe645b37b3c38da287c6d4f7875122da49da21ace110d9f0e477a123c26ad4865e6f50f870998cb7451a1c6,
0x1abe35602aa1f65ab46b4959062150862290e9cce29737531b010c48b25448ae414a82c22133ed3c659508422648b0e1c33d0d8905557f84ce11c21a86c580c392dee6d0a706,
0x1c1f6c1d223facca25bfa8e3a5b178846af9199c55e7147b909bb0d108067a980c9a16186ce6137f1d0a4d19fd1f5345b71e92ca49115e56b52f322be31e6d0d450d886,
0x72912d148fc6ad0bcf4bf751842902fef8513abeb6767473910c6b6cc437bae53ef842bbb661d04cdb4a9fa40a5b26e509fba642f6733a31acb5949a1546bbdb5afef93c46c7,
0x7ce0ad216f6092a83c1dfa09348dfc669f0d39168f4250c8102990ff62528b4c9a9342a750e4d06249e61079cc5e532b1b458cd694c084e59b28af22b5500ab24155004146,
0x56da7678ec85f5fe056495cc60a9a9ad63ad115d9a8142bc4721715d79a2f2eb1638ed5abf990cadcb188426db77794c84bf631118c12091f2b0a093445553aabc97d26086,
0x15473bdef1499452fe3368a812da5487372f511891d2dfc4d2d44b29510cfd1a5bbb4b746902fd42510f3a489b9a4d49fc3dde8f6e9ccc5455074824b3518c250aa153547207,
0x719188b53e6155b92f9184b2d508accee2f21aa762526988e2732495cb2913c91c4ae55990b198ca5da9f489e85439cf8959abccd6251d6961f292f3a67d3c4714e92e9846,
0x54a4215d3f07a29382f48295e11e834b263423b0f8b37ed058ca597d5a574f864712194bed3624728483a2f504529ab72a46eb64c1868794de7e57ae90994c7655229e2a786,
0x50e18e98d0e4933c2efa38fefb5d5475faed63ad0d4891a098026493cb9b2992f56d0b0888e428ce53cd382e18142588a5dddd67099fa8fe1d972648c25c5,
0x57457e449926463635d764d37d315e89ed724ab628c0958b32c9725cc36f35dcc7358dda4cdcef7d9bcf0cccf03,
0x502546a50205c8106722041ff6552954f94a552832b50a653e4c8fdfc7bc971cf129418f29f24d5b59da0b7ffa86b2a6ce84,
0x73df8b1130960dbed79ce5e39976a799b343ff0f73e3044e7de2996e970d70b90fde28ba7ff9bb042bb6a11d0a8d3d46c39c45,
0x15cad2e25965586d8ed87a8d4274ea145aff46bbb8967125b2a7ea5fe5c397e9d67ecb883d4987f931fd7f7f8d12a4aa298be04,
0x7a43cfac38cd038ce4950fcd74bd16dc90a1be4e37f112ed7ad32b35838d7c41a2c8b5f34d759907efa64393cbd0fef274544b05,
0x1dbb8445e5111474418d030691274042409fb6d94444c0dd8937497b56f4573d31cf1d7fd3f5c83422db74b332deb16cb6cc3,
0x7e7f3849b6d6e7651d5fa4fd333326451e24d5050a43290d634cd4311490a1196e2ddf49d0df5f47104697066518c3,
0x72fe1f6cbe0cb24b273035d4c0bf269adb3fc45b5b5cd9f11709b1bccdb2f5f9ccf0bcbc3322d4c0bdcf32683,
0x1ca4f2410a7d9bcc0cbfc4e4c0cbbcc8b5303fcc0fbbdc445bcc92f6d4bfd6d5d6935c26d649359302c9aff122dbe1c3,
0x151b024fc11c41f1b541e466507935351b054c4da44d890f54c511d31171562d51298a92ecc0fcf3dfcc45ba4e4d6f042ffcd47fe7c2c3,
0x5190b0991e58d878709fef975573f0e8c546850d9533cc93330b70e84e5d2594264342d159017655640a2742c25a9d616ebcc5b5fe319e740d85,
0x6918309e977a28d8897d3dd83460e24d3d5020e062f3093c15c141ee2d13df6c5323c10cd62573578b583b789ad9921183b062c03,
0x14e41aff6e7aed4b24bb7cb292aa854c3eecfd384b568d2f30e94302baa556eb4a6b8654b556ebf56156abe9858755db307c4,
0x4c55f39f775acc513876b8735d7bcf517cfd4a30988355d40ddf52500c5a317726ca722f490e3492de0bdf5fbf7c903,
0x58d85424daa3642fac6113084b776c7b564a416bd7ea759491b6ec04b5affec49fc977d7d7ef21d684ead6b5d7eeb6e203df24684,
0x75c4c2c4f43997d53bb93d1d2af5db756ad6550cf3ce6c84a4fd92b45eaeedc8dc5ef1d3b7c944ed01835d55ae7c57e7de5c949eea40613ebc5,
0x72bd4d54895de955432b597f9f4d7196acf164599f54f9d3acc2c3519fdd64c24ec88959e91d0f7c24bad310fb4bf73fa221f0d0c447c6f8c5,
0x51b5bb6cd3962c2590d456122ec74bab5ce5cd0b5554b4451ee55e53e94f1f5d79feebb2b5d6d4552404a95710ed9bf4045c254db7eb393145,
0x19f2953509293f840ee455dd315d0d5fa4ec685aeedd7571d6e58d595314fb4c535dd759146dbd5f4b501432bb554341e9617339bced538985,
0x7f459d1354d45dfa95195f7c04acfb58a35dd69775ea5525153d655a99212b740e6ef15d56645bd3a6c147e5b5342c3eed62d9537c535acc5,
0x664151d9a146445aa2d404d5d1b981e3118d3858a681958c944778844320b2a8097c8c9ac4d7b0aae4d3907b5c0ab26aaafddc1a478ed904,
0x1ed266534050ca5cf5595d51465751b7249f3dce78ec8aa43d57163ffbfa2545539703fed175c3abc4fa91507652fb5971926d5e45bba945,
0x14946ebaaba5357cb44d76c14b5147fd691f454ab2b08d72ffea41c6e63abb53f9549fabbdf48f3f6e4f57dab853a748c4aba52aba27949745,
0x77e9c18c9b98ea9804a5e86fa343014235fab048c84cd2414d898447d9e20ebd32a56ac347efe08fa7d9fa4560ee59faa54b455ab493ac0984,
0x18f54451637032910ee49cf94357f25dd0ee8eacd06a53e75ce445cfea11b8db1a9455f0d16e5d955fac0c9215107a4445a30335cfb0d25505,
0x1c057c3df94117ecf64cc5036d1ecbd51250e4f5054bfca5cb54bbcaa51a3f4dff6484f4ba2445485e55414955bb0b907b49c254e97fe49c0ac5,
0x1e702d910573f4049a177ad7ff1b94548c7a10bbdfafff5157a35fd126495fa2ae6de10fd4d415753d729152d5d27f953d43192f6575b4489185,
0x7ef16511757354140409f9409d127bfacf4149409b19090755a4c4cb16f64052ff1398f1b05cd52ff8113f4bd0ee958d94b6ff6555fb3fed745,
0x1666249d12abff010552d4f82fc221cb847c0a36750d95a9c945b931a8cfeda43c04827dc9775046c7e5a9776ebcd6e68843e5ff067bfc4,
0x197fb9724d848227f2231a3dca43bb3f2872675fb0498c7dd5a1436daa5057a2dd497f6621a6a28851a1571fea3ed799aad68f98cc8d5365885,
0x14dacfaab3357b57e873b3199be26524d43b450c6995a2d69129509972f4488997ef1b1abf7090abbe598ad5effabdd79e4f566684,
0x77aba272ac2cc38970faaef1a71f5539f2fdbfb0802610fd57ab79771b086b7197640e2bab2b324bfbe9efc71b306f5547eeaafab45,
0x67d1012bdb11e8a3ad7565ab1c10a72525c69c2bb1531e11b724c10f9c892c67f35d52b616ea516bc23fb0619710a9d7cc6a97da702145,
0x7621a398f4fe525695ac282630ddcebe846f2bc89efbf0b77eb008450c9a2bab65430b0946de9c56a8b3b9e782fa146ccc88a3f50af25605,
0x1a697f0d4e67d51465eab597131441afe5f0d37188b950a19526564c62dc206457b8a99dab319db930b12319426e261cb8359655b4816408c4,
0x1a7317091a979517c7447a5b2a988264b2d1906f4cb82a729c70348e6a2faea9c2a25ef86a497b5eccb2acb69d3d0e3293e217869aa22fb884,
0x686baf9cf133e4e25f2e57b0af9381dd24255edd5020687a5329dc4e594652a380a4c4d08aa441576b2ebd524a225d6f25af25a4df12f6fcc4,
0x147d29c5a1b77477aedb89ed242ed3a77466633c9ad25893fd89d26e319b362497bf08d1f211a6c553fd895354891ea22d5fa62359f95042caf719c6c5,
0x146231254978c6f6d3e8d1531978c818492b2d0d7a8ca5d74b9eeda644cbd62431245cbac3a58bf7984c39d1e76fa9e0a9d51c0c519c1dc4,
0x19f293cd4f54be9846ca20b0126955e6e82148c57ce19355fd1ed9b5a5a5c285f88208508aaa75798e0a7d546c499cbb57188857860fd8f6e4a0544,
0x1d74560e3a149cfb8ae2ca36a125c1dffa14024a9ccba1623ed0b31128cd88f3249442d6df2ce3050d029ca210e8a5174258d1a9f97b0465acdde4ee85,
0x12012f556e2c93a5c93488cb222a09edef76bac67875cf370c6452c159257b4f21b1a7723c88dd542dd2957afcb72fc9a33a1639d4e4ef1fc945,
0x1c6d96d8522b0b4d01218c4662afbf3f2d25c1f1d85b4b4949dfa4204bcfcbd344da10652cfc74d8181134d86d045d361d69370d24fc5a40914bad5bc44aebdcd85,
0x55353547d389da8b94f4924931525c9a5f1074f516c717e50c6512a7c3d0824ed30d02b2589360f7a9d91a2c8ded3c3c8c265d218cd9310a58ecb54d620d16b62597e85,
0x1a7824fa9d1e94c5207009f9751148fd6520c028d2c8640e89fbfaae29a611f6f0cbfb889d21915d3ee4fea2e7b702c29aa7593aeab0cb5bcfacb756adac4a2c79c6,
0x596257076e8d495524f60b1f6d4ef3d3013d09194d4b9df5752a5149289024184df53ef7bbbd1f2a9ef5df4945dfd73ec8930ad24220b3525bdde2498cfb2605,
0x1d75d4d8922040982de4cdfd4bf322bb5243e704fa1d4789dec222d098824348413b5ad76cbcad587424a24b6da5dee7ab362bad451cf7b2bb5152118c16198b2085,
0x195ae521742ab6a9519b51396ca45068f55fd57aab6d64a5da281d528f5901a7af8c25d5ba96d5a49534b193cecd2e580606a847b00cb9d118945b69a87d28d43a06,
0x1aba13f4e84ac90283fa456264c80a1b1b3cb1bcd3cac4f20975a95c94e49eb287d7bb8d554a89118e9a2b1ccaab5359266853516af6c3e42bb4e792bad7a93b6c6,
0x1e2a958e4e3d08c6d8b8dea7d94235657af7f674b52b69afe2ba2e64b8f9109cbb9a65e3af42fef23963427bf12f3c3879d2ba3ef5ba1abf16f7cb512aa593ceb7f06547,
0x156de51f140b15f842557b7e5ecf9bfa8b626962a65f54c97b55abbc38d4b097d3a902a9c0a4101927a66c6cc65a4f6d41a134ac564b157f0918d018495a2fe6486,
0x1854192cd7186525023f618f4649d34cd5610b9f975dcc8dbeecf5cdf5fbe86d525499d3dd629d0d32471fa5a5e9d13c449f4173822f3db5149ca30351e4d13745,
0x6be54925d43654d5d8726e5dde2b74a2130a9fd6724858b57b4c9ac551f47e2ccdacc9caf89ce4db0d7e0b1d321098385ce9e52f630de673c149c95ffb22c6a2806,
0x1f79edfc37e556d4230a7557826b6742aea12cdea14e574d25a428bb65a0890d28852a455da2a2dad26f118227d16b68587cbbe09cac2a27939b29a25842750a82d3986,
0x1bfa7c118a44e550b1f1cf1d15ea094f96428e9e5a25f542c9b3f0caac5c78608a79d212541163978e8f0af61e9d91a12785e0b2a9ef34abf7bf430253fb4b6fc7946,
0x1a3b34ee8efd13ba7f122420d4eaa472df7e557649b65259696ca09aeca84955108ac135e84b68d952b6a62a9c52a06921f4688e43d7099a5a36936452f68fcd206,
0x715cd3de91fa525e92bde9d5c5f14268ce9543d2ecb09b937c180a0422877d154ead79fc4c2e102c37d906aeaba897cd212d155d85446a503496a854eaaff62e3a06,
0x55e85a842267f49ad55084d0b2dbe56047f30a440a41417f2041f4e5efa762725326bdacefa4baca89c30a9fc9455f8b6544f5af76342838f8414af169491945586,
0x1a99652544265b44ed69454a8ad8814ceccb3975b9578d82a7892e4a3954d8abeaf4efc8a8a4fffadd76a67765ea699dbd16a44da29644d6a664ea893082d9352b786,
0x1c0b2226b8ec9d5bd98a98daac64da93facddbc4c50da8ac9a914cd0dbc8fa784413055aed2277a7a5b72b76d1d8e8adaa5829d072f2a971a972f2416812c8adb46d26c6,
0x151ea96bd182e8b5c7ec3acaffb4171b32a9b7206e292867877b2f83e28e728bfd44b32b8543b2a3ed74416ef1e5d1d88d1e080100c69757300e4442af929422d53f986,
0x6822fa28d4689eab051e699823e94b2dd4d310295c0a7d2a055a266ae517e3d5541ab129856a97c0a8d451a64b3aa32ca7d6be78fbd26ecabfe3c3669ad22b2b786,
0x15e7013082078a70556a234b89a20387c767e8e047c4860d3493f569c2cb1196d39995998e605958387a5877c3c3d2a7810260d80c1c6be1dbce3f29382fc6a2704,
0x6ba3b85e2590d09af3888d1205822db6ccd3a2b638969a8c5bf145c899d791ee16932b4c1f6482d316d46911414948f049a3b6f9ae91c952f35f8e4bbeddff945446,
0x49faecd940b842f42cc849274854d9987c1696d13084439e505550cce269095f1d0937ed97f1443ab56c262b29365df67714b2c751c9333786cce32150c751649085,
0x155e151e2b390aa34341929dc57f2bfd7595094226406236b425ff25573dcce9b4c9624bd585409a624bc7e24ab942b9b67eb932c148b77b19e255d6befa1b76a006,
0x1c56d68c2aac6514c9043588ccd790a173991e2d7f5c030053e0c9d109cea96664159101c0c5514d96c42c0e410903473308c8dc0e2ad4d9a22490292d292bb05b2645,
0x716048bacb4b997936fe8a4f94726ee2f481d7dcc9c090a5e26e9e47366cbd3a327460c1667126ea4b2b257167ab67d5cb422e65bf9a7859bbc97d67422f1b3c6,
0x1a642d1c88b8bc446615f5f0decd69481af13725457c81a734b5d037100bedab8ddae42866e630e99c7dc4aafb30ca364af5debb4b5d538fc0b79398918f206b2bf453a40c6,
0x1ba46f57f5e65912859ea5d489bb03ee324b5726bdf1b48028530bec76af6b942e357d4dba3f4a437fa84816ae44dbe4753799d2903482655d714b36fa0737bd211781346,
0x49aa151d9ade975fa37a2ba5f6e6a3f79b208521f4b0254e23afee9f25e426f0e6f064c559e529526f38183c7e3195e1e8dde2708cc5d23958dc5e68d4cc543219145,
0x160ea95270653318fc094a1f8b67d94a7ef211228157e35839d8fdb0e846449dce7c3648c2842132f315f5a5a7a5981c7c79f2f65762d9fa5a96db0c14b1b66527f05,
0x714da9af662b122f0fc935d73b0a5a313e9a46100e15d599fc3d44c11c4e6e313aec3a85489740ad2e6cd559f9ba8918338aa5e2d26cdf19122feb76a48e5f67eb2b646,
0x1b6a54ec9a84716f2697c9fb2c7885677df83d4ecb1b5f64349465563f88b416f27c321c9ea09ad222090c8f6bdc4e5f5ca1f5c924ab9d336292c767f4d6d6246919a86,
0x1dfd8a5b6488a671dfd6257a4445937e92b887ef4d2f751761653f8ea692d54d8324f9ccfd3e3a6dad1ca5670946066bd87ed172d27418a9498585cca923ee822205,
0x64d8fab9232804364997361b71a252a94cca1f5f949b91c5965aab68b54f76ec4431555513f06e51ca0c04fd7aab6c407faf1589ac7129cd8bd862703690eb1d461d274c6,
0x7210cc3d357e4b1fa11db0c7cf5764e4b6c7e3f154f5fa973f6da7f7653798b502215f8ad591c599f7173983552cb1953778040a014a9344cd5b51bd2984063bc9a5a2586,
0x7779a4c61f1eac402cd316f0987cc22d0f3d5e9fc7a75feadd8d5fdb20adc0eeede117b9259e3fc95dde4881fa55f646eec8826346a56fafbb96d27286a4c62b54f8d124306,
0x511d2cbd65535bff0fb2392fc14ee6d3856fffb77d32dae4cfa443ed7477e4d57e4efeb5a557854e105e94c3e70a7ea3a3a50444a3955f199d344fbbca8a4e8a5503baa24d07,
0x156aaf8e69ba18d8f6dd207af9e959eaa4622d0373358cc6aaf6baf476e1698120fd93cb74b21d59afd35b30a1c4a156d5349b0f13536b3200bed421bfe3f6ea8ddade286,
0x726a5bd2103c5514e46a54eaeb8a6c52bd1986c6472296c2a552fb432188690dc68948ed9fb653e8c64332891d110cb6acd12927a22da216187acaf4f605ba3e9a026e286,
0x74cd9c8f4ea9ab7ef32e5ac7a7c4be04da8ac5fab7d129244f4e333a60c547dd055a93762834d75d9332945b1d3e2b7d6bb7b1bc559f5093b0e9928ba596146,
0x6fc9114119411b145d75b511292ac8a444c5512946f9086c4c4d4404fed62eb7752527ed450dd2475ae2576d6d0311316f5f6f7d467ed3f53ad7b93c5,
0x1f4d121c5bc81962ad421df2f2241ecbbd028dda5165e537cd160408316b9a5ab96ee5aa79c202f438f1e6c88fbb480bbf5dacdf8c4,
0x14aaf2990255897486e9757c4a32bd65d2a5f7b2ef06e5abb4d10a1d9038445da54eb078808aa4852855e457af6349cdb8116f61004,
0x1c7196a40ab9eb6db6dae9eae3cef6b3bbead75daad679e7c79e3bbb6e75eaeaaa9f8ea79f8eb847e31a963b5842aa9ea7945,
0x70269aa8a90d9e212adfc10c3026dffdf090f204925f062f27492c7049223d2126db5db62323244bf05236d7f15081883,
0x1c9c6f8038065b2f30d9e16c53db826423592c6c2d8942d217a463478a13c2c4d25c0c353d6748d30a2c1c151fc0887214e02,
0x7051c9cbe71b9ecf84e28dd2868283252ef0db9cd89fdb18784c9623236e135c23623279cd1d57987f60ac10f970d1604fffcd6964ff6753f38b83c85,
0x1cb8eeaab26de6310f3616caf3cdca58c85863ba5e28cfe5b356311c217631ec20d84c1882494bbc706122cbcf6978452af2c6be136c3b04239dbd85,
0x15019884e6eb5b113cd8bab2d2b70af2594b32a3fbe840793651129cc6dd9e31881b698a5ac6635c8fabce20406a27efc04966c9051a4e9552a2eae5f4302d98a3a085,
0x145eedb5c46e21063711a4293fa038e20c0988d557a8afdb1d1f8bdee9c45a853e4289e3b1c2069fa711ca0628680c48d2ff94350934940e1aa50bc4,
0x1f7f89c5c4e9d20ec2b02d6c5fe1324362ac87d14f49ab7138bcf1841d0a8e43a8a45221728ed3b9c1261334a3842711bee1c7c8ee70979f5ab1fc68c4,
0x6348b2e64f1887c924b3e2c42303a2d0c44f4f98c54820b652e88b722fa7b5c9f5a4e22e7d543fe98bc97cea303cc67edb39c9aac8a2303a5dd2ab77acab7b4c5,
0x1f37b94dcad6f961c818e5a24804fbb3ab0294652c58b37b396ed211228afa584526f9d390bb9c0cb0c69789a9b6148866a9cd13265a8b4c120d7348b6c5,
0x1104bafc3e7cc2a5f0885b8d084637e266442952e5ba75b3cb28bcc322f35a4b9fdc97f1234e9bb08804f62eae4b7d72a62f925b44e88ee43039c996a6f28d6c5,
0x1c3e1219107abd5e9c9769174a6db2313247b084713a44f11a57c4b77aa136c26afe998ade4e2cdced4a052506695ea44ea116c43d3fb254122f702076b9379ec9dd527086,
0x7b665391ac4b5cce659e95361157e7ce8d281cbbcc5697ba451589f1a75be9d3df111acf99c362d739ad128b0c9753e035a4851c45792d15c4f107a649eb3eaaf22f30c4606,
0x159a2492a9f7e0884ebde98c026372ba26a4bfd118d5ae175bfc32cf063082908fb49b6e40f7384fa87a843336aa586590fafd6275608b4d2ef657c86c723aa222b2daae7d66ca4446,
0x7e3e7f70fb621214a76e9e631a13d1024c736ad67ea4d33e295bfa5368a9e7b630753333ea6a2fc958c3d36ab41283456a4d37a23916da4c943564df4011854913546033ebebc7,
0x68f72051c5954c89fdfd84afe8e54a908e84014bb2ba9d4691efaf5d0fda588b49958396277979b54eaebb2abf3d39fb520ee9eaa497dfed72aebedf58d4ff95756d521234607,
0x15329d58c08897dd76831a792a9fc065f09a244631048658e3b12b2d5102a189b1852c8847e2d65489ff5d092dd86a968b9c0e97269159a9f5f5b960d3893f1e564afa037519c06,
0x152715354c7b508c19444a7554fe2d1ed5f94992eeeed64e2a252a7c53ed2f5483214ff6ff406c9194b6b7c64ede216045b4d0b9a48d66f9e5b5855f77f314481e54b6a6a677c07,
0x1ad8b17b72c49d5febda155c905f7e2179f4cd25de2c06126a4492e71398fb189c82e887cf4ea00999195113622789038ec91198be881aad9ba0f39893b8540e7ca62123a0241886,
0x50a82b7b29ba74647ed244887ddbeb96ca14a6a481689d0d3898cd8cc1a235a1d6b8ed8a6958a55e9114427fcd520e9920285deedc6ef3d65b11a147ad24e9fc2a750b9921186,
0x1bbb4c6f1db26135f892d0db2f92e85426e173b067eb1e1dc8190eff691bbc58ef2a11df74105b1268aaf9f515db1bb5c6b50245236092d6d4b9e26ea3a982576292aa4b9786,
0x5478333dd0286435c271cc89b13c4bec912b2259dceaed4642e76288f534bec735cbce44f1234b92551d451a20882d08ce4fde6696d547af6046351752c492851c39239d8d1bf86,
0x144a52160fc653299e0e2b79a33ffbd33a683010a4c91d426fb5b9db0a99cb3850e8a6df3a884c92b5edc4da5222bfdaef5df8932289c287f25c9c61c3eba44e75e37aa286,
0x53645f1ecf8518fa9252516a386a051e6ade8333310fc7f78241b57723b552047fe9184a3854de1502cf1572a0ecb4c0c2cfe46f39f6febfa0bf96b526824916c4decf4ef787,
0x5458a967222d33f1a84494da05968f5045d28badcc6a2745ae056ecf6ac6901a74f52bf0d438a236bca1133244121ac99265328dc199d0d29c4aeeae972be898372842684486,
0x1f79edd59ed673a5184e24d1b492dff78f2f2e812c46151de4650decf4ac984591fe58e4fa7e773150fa92d6c6523b3fbeb9f17594ac44f32e12490bed80845f38b290ac94d87,
0x1ff9450356e91c50b07e38d42daaee29895cdfbdcbda55195bea9caffbcdcd97da5678f0abffeecfee855b6a1d21d1fbea49d394232f55cdb484b2cf90057e0b5150dd4628c7,
0x1cc4ab24aa4a50b502d5168ddf2ff1187695e8a549c62abe252696514e0135a4adf499de49a692b8b5aedc6ecd7336d6e3a363768a5ba991bb12b4488e546a7a6de224b5ddf46,
0x159a448ea57a33fc0fa4a6db3662d3fb6f0399b6a922889d9d9556172284c3d5dbe49bb4c7e2ec64d5c8624195409b5a2faa47d4e03598d26d5209245091bc6e6886120dda606,
0x1228a0d26e4d6048ceb5ef1c0e9aa9844a4b07b95f90243b3d52e12397fb8c8133d25c4815297bbf3324595f2c9b642e272c101bcaec92277c9241a6b68bccd2ed5ca6db6474d286,
0x6fa56b926c5d55b696a8bd66c736904f4ccee7b24b15445ac92bc6482eaf30e44763bac2a871281da904ca818180d073bc9eceedb0a7080ef08a90a5aa5748bcb046d03eb9ef86,
0x15b1039e8f4c2db03acd5b6de9221b86466572acaf74db474948542fd54bd5a904219815a44085d0d382d72594ea11bf303fb51b0a12d0b9244114db7b522c6f6751bcd4dac6,
0x7e39eb75f2ae962bfbfdf99cbb7f340d12d34662a5e27d502c9ddbee9412661922dd56f9fea790eedbec05b367716e4df8900bee14fbb7e106fbfabcd9df8cf99646722307,
0x7ed54b7d850f0545e54712844d474694443503487d122546abdbb347ed05b7fc9dfb427feed144225307f5a99959eb70f17eff3c68945f4beecd88249b3f33c7c2274ac7a7c07,
0x656a5c21b490142e6732bcc8625695f7b88c1524a6136d4d8623d2b08864235648f6cd9e609aeb94697482a35d9aac945060526bf436feee044ddc928b4a7f127159296041c6,
0x14ca7918d7d7f6c9ff4a39f5549eea312c94ca43a5ab347195ee0a85893ea44591857f8f678fd7d12e4d3eeed13ff54519c1a94e538dd542b119e9ddeb4aea956e2d6c14af0b287,
0x1d0d1d89344cee13abf5a66f06e724453a63c7a5e9fabc46d5fa15442c36512375013e26efb20d3c984a108d98bc149ce116b6a99e99275992188549a6b6f55de4e922c91afc6,
0x528bebd41544fafa5ad2f46301585414eac5c93996f4b258d5aedb141bc91d47330aa522ed104fbd39ffd46dcd7c74d2f77333b6c945fdaf93ccd555746d6ed6ff58ecb7f2a363c7,
0x1ce2d5649055e12fe6b1d7e76e8dcd52be26f9a4decbceb95576d389b21f76e4be2717e3ea2f4ab24c2688b2630ba3b8a5f441b56d499336586a67a41ec68df2cc90adc892a46,
0x147d9b365193fce3111d6d5957aef86ab793285eac9dd7a667def64975adfa267a7356ee13890f982bf80219b346a4c568924824b645419cc34711a3679b91bdd04506,
0x53ca2ae8b8e93d1d51d32457eba1797509bbd8617ead2d25392d304825de1905af110151e07dd2f75b02aa2469923d96e7c56f8d23a9351e0b048fc92abda8d164d602646,
0x5488749d3f70cbcad640ceca9c5c92682552125070ca210888b6681ce9465ef20f0f057f7b4d9c4a5550cf5ee60c1554e444da1024a3055dcef07336efe85,
0x78c9c9c30de5c2f17173ccaf31dc85d0d1d5b9391285dd331b4e9d648a97147c4cd9d6e3cbf0b56e2458fa356ecb40d1a1f4d0d57275f19469b589b05,
0x735027c9d0afb8516b87bcf037cb59fe2ad0153bccd754a74eefd45bed74975248bb27410d1fbcfcb0ed6f4d174531496d03373c9f38cf0ef205,
0x7df521592d2d2f6535cd04349b159679cbcd5152cd73766747723324dc88893214884cd5b4cd16f34a5d56d2d345d456cb277a72246b5bc7d6c3366b1c5,
0x19f1091481bc8f93e4355a2208456b61bb4abc3b5590126bcfa087e222d45bf2b79884590f09077fb7ebc9a55e0579d55d7af26926a4d944904,
0x1bf199ce6471abf02a519d271688a2232191bb4a7a95321f67f2787d66c2129df9d2e1c6ed5e9ab598bc21b67919372efcda70254e454a9c4,
0x74185ce4666e2e17b5e4e24b72220c8894921e09b066d2708ca04bf16b961e438ab82930e294b16226a4a49371a36a223e45305a43ba7bdd11044,
0x52f251506c4120b9d88f0bbcd40c2d0c9768c64acb5ed21062dea432f352d37355a8ee295138e8bfe3336383393585efa4d225894c4d42b30b023c8805,
0x1e75aef6bfb85de2e7ef29506133de2af39253a7afdcaf48fc335593523025bd295b0139460564fcd11212d6881ea15d93395af5d20930814da1745,
0x6d615074978707270a3726eeb7e961109e90bcf0f5bba6d598f834bc744cedb3ba22a975cf925a0527fd1f93fda908fb3fe659e18acaa096c25ee5c9e86,
0x1f38b57ad56bd6cbbe1502c2961c2a2b6a3c97b252c997ce8994ab49d043da95932e2c552eec72ceea8c9890c4615a5851e5d75f1c84ea22a257565cdb86,
0x1935fef3ba255d5f0ec9e6272cbbcd0bb4f62481ef2fb3243a4a20693efb4f63881a53ea243b2058e5957f9293fbad8e109f92ba51c720107ecaaebbb05,
0x1e123104a049b42a11399343808a49043cfd4245eaac142a1e4083ab94b10ec4e729da84218184142d3a1aa97ab541271253f392652891e5223c626244,
0x49e2c558b3506a512893d83ce7b51573835dc422633a917b93c2a306bbe890fd070443f76edb527a1706ef1fd05be66656efad738ad6ecb8cad48ef596fddd46,
0x1d2804cd4ea944eddc1e3f6f4f42868dc7d5462093b31738d5fb2d64938b04eabb4615aefc46641555ca6d3aa151a6edeb27fb2ee80fbf943913ab5d785048adf186,
0x1fc8ddbe5168ac8aad81d4d76496455bc75059e1f4087dddd4b89578948daf34f4b2551335c22bb20483cb2148462d5f57373f1d7ba20896416074f32b47346fc5,
0x75cf58dbfdbab6e52e0f6bab29de69d58d15fd3f6b550e07da6a8f8487bc16b11835eb50e336d5d39acd3b7485628a8aa1248ac09cbdeed56482365f8c42686,
0x1e1f1e1e5d3e3e5d2b0ccd89cadfd9bb9e09054a8d0fe24726e53b72b32ff42ab736ed100d0a949b96337f575b62a7ae6edffe2d2aa9ece1b1a1e8bb92dc46a8bb6547,
0x1fe89a6a157ed83b8d45f4de9a5a9557c7d2fd749af88860e81df66fe555b92f4bc9b157aca82555aae20e9a44754749fc8143c0d3c577b0ad8ec2a0f71bd43b715dc6,
0x7bfb33d4e92df84a3e3b0cf43aca56f72e9666f94eb0fb97b1ddcb4d65a4abe77ce7a7b1f1ffe6a8fc6439f2fdf8756ae72f397de133fbe9bd71fc68b138b775ac47,
0x696470f5fcb2fc33b3a432f2e43caef9fcb633b6287390bd7eccdcb83c8d64ce7aca93e2e7ab7eea17d2e6876bf68ac7ce4e332f5b771e9fd36e8e77ef5ea6aa907,
0x528ba52e616d4718814024f2e2d55bd58feece9e6c514563957cd368c97cf6b8267fdfbb04445cb56a1a87f45c4c146e6bca232e2b905909757babd32ba476346,
0x500ad9ea8e6bd58a9a42454ead96a6f3e559c12bad048a55da51a056180426d24a3a221721dfa5b9bdf6e430c2c10f020fd2575ebcca5cbcf7a5ef6c605cc1506,
0x7779959955a9f14f535741e495e3f2e52bced42526484a7caf4466c31f24b2f7124d2c93bea9d8a691ad05cbf5f565dbf6902a6c0226fdf4679e4b6f98042e846,
0x15da2752d89d23093ab67aaea66714b83e3c4822997c78e450cbeb9eadf9c90d8526ba4172bd29498762692c815665c3a2794aed212c8642e3565a44dfb5dad2b86,
0x1cf5386fa89d637aa93065f32fd088d04bcad0cdd3e887d24495250a32c3e8ead1c9652224d097c8825899cc5f22e8a09dd64150aefa07348ec2d858426585,
0x1c4a545ac52697cf23a1fda4b8cc6fd783f5985bb6e7422ad03ef547221ac55116d9d76ed58ddd576b48ed4d79d8143f5b8b84aa5ad216a2912b2be2bbdf6e7b46,
0x698cdcb20d3ae66a6d9d5d952ddc1e31d5a0522ead869764aed721ce58a712b159d665a823e7cac5fb7a7349008861480fd4f3ff65eddd2d33874923beb9105,
0x723aa76ee55b76f22cf890506beda206552efbc4bee568b640fc444b4727f3b88d3a81715f048ac26bfb253e20af6c59222b4ec64be7a7e5667e23a5edd7e32746,
0x63253268acadef5b3c6b96faef3c39e93f26702817abbf9e2d63fa66d413a0e078ed5d43e2a0c32427e63348150424775f89b98914765df2e53f0234c43665dea46,
0x6fa42cb18ad94fc14b6066cd27acdb40a735d86bd25588b51637bc4a1f3173645c45dcdc2515ebe74623595d051bc8f5ea30234a227349524746fa3c86752a085,
0x1851e973839f8e4df977c9c13925c23266923706bfa988cabda8decaaf1c74e6974304beb88fe1b13496af871137b211379f4f6241fbde23f6c75e2527a646,
0x3a0b83c4247c6b1664d99db3e2aff3524ea6f9f29ba94a932952a9bf3ff9259295fabe57224b7ddd129d684]
  | 14 => [
0x1d9e6113c8d6dd2ac7da210895cb3c523abda730b0de3c5775ef0b4256bec4451fccadd8f2d2ce95e97cd1eff2908d4bb63f4a45d304ffe161abd3cace71b42393dfdf4a41f821e234c7,
0x1d030b91308f58f2f5d53440aa95855f3ec010aededc8a968b73574d351ddbd7db62c92ed5547e930a2cb2dee511e1af41b0f4397bd59b6e043b2ecf6f3e87b0c097a9ad3b365fb47,
0x1f7b5bd5034ad3300daf44d2655186ed447319054ba572d6b74434acb1534eb11af423a38eab32696ccb39fb119b8d3dcb351909b7f0c8f33c138cbb5ee92146bcb67c4e0c5d7aec7,
0x1dbddebb2aeff87c389edddad90eb76610b68be7b1bb653988b3f9badeefacd80d7702fd08f14f20371f572b9595aea1ae96bf315c986f3bd889666912e035d77b656934f8ec337b66d48,
0x1a1dec456bcf195a4f3f2efd6af830244506d68cdba1865d345175714b5a950eef2985b532c0dcbbb64496ac1dd5d30d579505936e31515ad3f9af5ef5b54df1ff964bf1fe31649c7,
0x75dafc8a03c45e79e8572534eec22bb9c8c76a6f2582d8f39f5afdef25d5effe2a5c6df221ec4ff7116f6eb3db86d6fdfc9b9f2d7f07bdf04e71b708d623e3a6be4d68d12c2a15ddef08,
0x1ea52ed3e7926728b14cc6aeedfbc8e7779319646f9fce9761a1d3ccacaf71a899ceaaf69dc626bd81d6737bfd9b87d36bbebde3b69a045b05e565b8fddc17fb23c7b8462d7c6d34f48,
0x18aad49f9ac4724e1f6a03c6d90b824a6d354415335144a4fc442679dbf8f3974fa2f618f1ec2753f3ab5558f88c9cb0f3894eaf312b9257c6229b3e40fe20a662b4b206,
0x535511786c711c5f1105be4b5526c933e39ecdbcb739269a532790097c73f2b8a542488d668b5117b5c841d079340ae482fff441f388c52663e28081f2c110bb533354b61846,
0x1c56231a3f019fe71c2925cfe039d10dd9e107a8e6bb484cd4e4e652d4ab402879110d060957c48b6a4710edae350fbfc6c62035f75cd64ba5c29f688ebc496368f444ada86,
0x15bd7d2fa40245589849af31a4512bfd9e0f44e4e1134061aa6b5017b476315a447f0df715e28b736a350dba930e64ba5f5e80c365f18845fa0f366f1bb1f9a57a9bd9386,
0x14d7b9c834d4b5f5c546379a53279c56a488918fbf22e4b4de75242301add0205498321d650240c8d9255090995965c7191616d8222982cda13692792712886da67e9e66d65c6,
0x563c13386d6ea114422829f5ac329730699c7a05353c225527eaea17457d029fc7eb35494c227f0da05c2e646da82a560975bfd4a2f55496c0b0cc101c6a2149de4e43404706,
0x71d5ddf0dd83586ff0fa5d5b99ec2d2ca05b6731bafd01014f60b48dc5202e2c52bbfcce2949a95a6ad868317a4bfa492b4d02210a8e4ce6bd29228d5cdeeeb747abf5f686,
0x14f5ec1ecf8b91fc8e9c9afd5de119f139c536824971454c5758c287217776da95c7ddb6ec5684d5358e242d8dcea8916bb6dd08bae48a912c6a5362874968af226ea264a546,
0x7f51df3fff3fff9b4487fff7cd06cfbe43d1ff5ffd7a64e2d3cf93e7f6d2d10bf046b8ffa678fc3e76f610fc5abe442e1667e78fa31a4746d70d6944303fbb1294774f187,
0x61666d3ff63e7914b85aeff5314d9ae3a49a4913fd8945111afefeb4be43ffd0194ff5324243fd2ef9ff4073f17ff038f92336d01f3ffdb4ed1942ffa431e53fffe491f4687,
0x6676fbf727e852b67f939267e85dbfca93db042a3c6960db1a6d2b5fe252c36050f0f0243548bd59e7d1f657d9998b3e99e43c55eacd259adde06d62f9af86,
0x49a2132c89f6b7dcc645add32b7b2a54710ff499f7aab77fb862284c3a23c956ecbde402ffe65177d1378a20840141854aa712eb8db680852235843b52416b54b3e7a5685806,
0x1c2f91137a41d2a4106f4bff1917373397482709ec361baa358bc52217885a57a219774685d44baf5284e01228510ca2a5243532a5e044278cd9af33673a9522b3766b2105,
0x537eb35139133eb45a93b8c141eb3442071d2b7e52b5566d48b78b7993bb775c4ac751d949d5fd23cf51d456786a2946fc29b5d6d37fd99167827c5,
0x140decd3c34bf33ebd3472228744bb290ffff2914f56e8b32bffdebac74453444d9ecaeb4ccdcbed39eefb1fa27a349c1c54949e15351abc763605,
0x486bb461c4c84c4f4187108395e3b09c6089f023b03093d989324295b61e683ac91a263d9665d19c0a8e050087b39a4e4f8f855518e80cccb8f1d034644,
0x14d50c8c121e79f2fddf9d3d2dbfd575337fc4ec7b205d835b6dad122f1f474a86454821f21112f144d7321b1750beaf435c74b20355f893106c4ea45,
0x775fd4d25e5ddb372f757533e42ed7113048dcbaaaef414d090784bcbf2c5621ec5555474df76d3dd314fa931f8c24edf5d2d6a7650dd137d4b83845,
0x50fb5ea753d47b375171d1ecc9334d2b843a127bda48ce8480605208042f30bd5cdd1f1f31f489ccef1475181d24841d749d290ec499517a5eeb432c5,
0x195078857d38538934230dc10c80d7c4d3c23dcd1cb6b7d2cec8557ac7ec88c7ca2331d3735e5f4d40f5490ec609775c52010b7c721b5b5c35347790d751c5,
0x12557fe41cedfe2d82cd60abab6b5f8b6094e93e505068d562d692fecf3621688cfc87e0c8ac7c3bf3d5503508ddb89eb853273a815b9d3d7203d5d53448b0d185,
0x6cd8d85b2509cded96273893cbd0cf20f3997262e2432123232f1f66c55cb48e37b2089e342dd33b3fed498d920a8d941c9d2d77e761c9524882462573f880dfe2c5,
0x503a84273fe37b4662a109fcc88cd146a5a632fcb67f10acfc8d0f0d7a58cd7d79497e9c8e3f8483be191bf394d7c8d04a2a77a8227f252a3e104f0f094427226723407,
0x594c5e373f4dd45be61629010937414f6d1887207549d90f2d1e7455888894c2388d50d72b81249351b318bcfed7bfca66a2e924a9d7e385524b3894d948e05,
0x6812732e889f5c91b1433064148de89e1d15475d4b1888cb7348884de74b5b549e4ad1d082d74560f508d10647ebd9e3892d174918486ed1151f02248ed155545,
0x73d56788142dfa1f3e5958663b092942ad7369ee12d2d0bc4cc224724ac3d8c4e618f63f567e65298a5052efc237689aa0f5a222bedd6652f517bec3a0f3b965f2485,
0x18e86869996af58aba5abb0f3f96ad59ba7f1cca1b15570afa240351ac57a774de88ccf95ee9794e91e482121a2ece47ee1c8e67523772f7217539cb92453ab8c5e386,
0x6b207025d934f4bcfcacf6f6b3b43516fb8af4cd9c2dd42dd419084e09e4ed1ec814b5e44c982434a42c2c7cf27726d83e23384a74914bf3172d03aab1272085,
0x73596d51c92c93929172b8d927e855cd5264f089159a18c54c426e5fd01178cd5495c22f63ecf3766b44c7c565b5b370f0f5a0a9694ac4341dc82721f7c822285,
0x121a5d15efbb48bf5d824b5d8cf21117341deea491ff43acb40914eabccb088a5ad891ad9aa7b670f0d9cf2015990d2a1e9647d9d44eaaec241d154f591e05,
0x1d0b4b7e3b20150a094b25c768aa3b73bbc6e1d3aef512eb3eac4a0d56b9a8d5a8e5a694024bda62321565d53f52a67416df3f526bd93495332bfeb93a9a686,
0x18d5b257d351d4a3cbd25b4dd253c3565845c0d0a9662434140a35bf9b79070c45ae76daf544ad9278432016f3b0512473b7e80ddba0f11484cdd756b45,
0x72b1d736b7b4116ed649cfffbcf16e4349cff5063cf074eecea850902fcd45374d6481c3c2cad3ca4aff458ec05a494d4ccedd7a5cfd5af534dc58c5,
0x1dd905ff7372b6eab72aaa872aaa93baaaaa67db8bbbba0a29c9de9e710951508c230f81c720709c1504448943,
0x6b308196b5ca0eabed69d9692cca762ac57ac991ae5735112ebb15d72957bdb6d4348683937757de32123bf4c3,
0x48a445aaf9a869430c9740af57c795e4d28c564ba9e3ce445bab69766e988a47be906e812b5e120de482d2517953612a5ade9c4,
0x1a167e44b346d21151ffe408f664527bc954fc19d2e4b93848bd24b4da87bfbd2aa5c7912d94fac08f6d55bf4a9f975483,
0x73249d89796b3d93590ecd399c926351399a4cb126e6e26e6fd734d256a809395a5334fc96a94c845a6450517674b346c3,
0x1b39cead51f852caaa9171c1178d5416a2b32ab5b36f5575d36daf45ba8c70828e9178d64b62cf2aa5f2ea22f364a59d74864b45,
0x1b533c9937d33b5041d7524e4624f566c17e7d50c5194f147724a984657f05d5508714655fd18a8440d48d5f921d5937ad75543,
0x7fa507f712fbc41fedd121c9089c83e474a93dbfbc41fef1121ce2edf48d0e628b320fac22490e75bf6cedd07fb7459d4444,
0x739bc8e68f08fc831a39956bf14caeaa2ed77556bf35ee753becacba54ba6c4b3833cce10e6b5b788944ecde25f6e804,
0x1c43fa6312bf4eff3713acbb52b76b3212d88adaa514533453f4d705c889a516647d7cb19b15cb19c3,
0x5309cc4ab16aa4a917d5d5d5218c2594c54e2ca16239a6a717255822885ac241,
0x48d9b2661199093494242a6742438d48ea191988a818d8a921d467af019c46c93a511a76362af2aa622ab6aa22beb3303,
0x533231b44a2ead26b620b368d244d095369c90d0b319114722f24c509e2bd236fb44f4a1452f8930edcd9598a79b14955be74599ef904,
0x67c4f3e4337bcbb24fcb2bc4d423fe9790f1dbc938c0a984daa35f5225f1ae48a70af52a4b74a8999a4bb76e16572ad362e11c4,
0x1497fdd47188f943d4d7c2b532dbe0819fd885ae264f48578f924fa532bdf9f5d72825fef7bde7996b4c873dd3aabcb5e723e44,
0x192fddaa7851e3dd2ce302ec6523e32012d4716a04d6f65cba5d35f486f9515a14d7e373391e68c81bb1b8876d59bdb61b3b24a0d284,
0x78164798d052ec181082a8837e3b5e8e8f2b8f4a5d5edb6549f985042fd1daed5dffea8d8695510552db0968a9969b8983,
0x7f8bd75f4ecdbb2354dd3dfbeb76449a51a4f9053bfb64735d5e8f411aaeef61e3a72627b514903c8d5d3bc3,
0x1573c954e575f54c725c7955ed7db548168a1c3589360cfc28325640c12f5f708fd70c5f305e0895fa185c8b73b83,
0x56ed57fcc7cc8ec7f237a1c021f0a14a33b61a1461949ed2655d2c1231c9d97567488630ce211191cc2f0d67fc08574b03,
0x72e15020ff73fb9a950c2d9d2826825dcf9fd6d5e9cc8b50a4fa9530479a66b79e6ed3a818f7cf17d96a54296faa67be44,
0x4a07b142ee111874d96274e883f23987b2947fef907130e1d16e7e7b759efa33a547dfe7c92fe4296b6ca1ff54e90264374d0bf84,
0x7f5eaf74d625770b8ede455cee518294151916b8263f101a2bd554940cd8c559b8c22b02452487e0b8a9535bec2425746b89522048d5455f39031ac31be85,
0x1b84f48b25b4508e8a188c4ee16ceac993ff4f30966ec3080c0c2fea56ca21e7ad2ccec5dafa7cd211187642317ca608b868e08853a108839c4,
0x4456daa8c142691745b4558a22bb4d142288b4eb24c550a34509643d688db1b41d19450bf02c4cec456dcf0b158779e90f0510b6d18cc1c2555c1a19c804,
0x77b2984c4ec3849301164111c84b09c4f555db6cf4564602293b07e9cf2257c11149b836cb23488fad60119f319813e89d825e3d3cb7610ab0895a584,
0x1d6921199189d04558230859ca1340d072a58ace82084ddec456a22c9556b9cfaf0eb6a09bad508b6118b75a09d4ee6845c0a2040cacc39d66c4,
0x7c7e3ce0c80aed67d1ba85f2422884c2e6ac52dadd1a8d58a472b24d591e04693697a2c617298c41a3120b718f275b428f652928610cc57c233231822991a04,
0x1536cdb49b6d04ff02b3a200c4c840f75be4a86f58ec915819cb5494d5ca0103e5854b2c070ee9acad89fb89cc64f5514ce4f21d36a4e164be72b1d84,
0x162da138808fa1999aae75c50c87dc5e07327721a332af6f9c069966bffab9cc482125175977844e412fe481a378c879658684f72d51622e7b42a28ad2aaf55faa946,
0x501b55abbab9d5590fc9a5c654dafb8c616423964818ebd4955aa83c060e351d1ba9bb154d12440489f2b6eec02a12d81d0675634f74865ca3935e746d5fa0f1dc057d146,
0x159f941da4741ccac5de253b8a5faaee2cbde8dd8052fcf7873e032cbff8b38cb8cc70a296dda232697982e1a8dcbf8cec4b0681e4487b78fe1a28495c46a6cc3f1b4bc6,
0x1554958a5570b5e1f565a3e6c09269347c20ff76ae33a3f051d0616aed59c659d1276925caafe665775a5821e8176aa577c507e20b2335c21ecd07dd3aaf81ac12cc0c6,
0x1a699558a5103692fb7368167acd79e42ffea9497e2d56bb63d6a1f758c74a2e7eae71cc5f5020e96d7bd4b6e96eb24d27b6f15db7dd4a84af85d605576967ef341c6aac6,
0x70d58ac46ae754e45358d4a43870575f2a2e7f655bfa446b372b1656b4508f9f5cf982a8da8a5ca112c9046ae5591b27a33523c10d2f6d2a965eb0ac0e8487afeda106,
0x700a523296c9716495aa138949105238c2bf55494787bbde0086a56ae80885ee0afcf7c56b11cd9f014d76e7dd22a7d6d413b20e4d712b85369513fa3ae7f77233b6925d710c6,
0x6a2732dbcc497af990a0818150357db352146163faa7878ee89299c9b379160a7a74550df320dba513fab706c5a1fe647224820682b109cb3d3fb395af890f2ebc1d542203087,
0x16557b0e9ddbfcc02e9124a55ebb617a171953241139b17341988eaf864e18cf280d64a52c94e0b849e9a9c7ee7e0d87dc70c841177b1cc421759eae8dcc272cbfb5adcda06,
0x562b8546ff5c44a1e85cab482525030bc3ef916b46084cf36908e61f76ea1b3034762ab55b5a25a592af577bc3ed573e7165f86e3583f075df7d26048ad2532dd7e0548a5fb486,
0x1cceb74b97640b09e9854aaa4ae498e0351b9c4ae27f0467dd913ddea218528132b0209875423c83236061c94d4e2583ca0482eed25a3367491a691ba0234985068104809fa5f96c6,
0x1f0bb407cfcf7703e2466b098c928e45be5544cb6281008987bea8d75925924e25d5744964a37ee5733fa9fe500faa759beb5322bc56f9110a7c192c0ffebc652d4c77732f07,
0x18c5853ec5f9c7b09a41b23fbb137ca95dbded2e257f16cd4c39ec3e16fe5bbd67dea1394c506521618ec5a4515d7ff95d621744faf8921587bbe377ed47a0c86b90ccf5d26a847,
0x1d7279231082d31d925f5eb740b326ca7d08fdfed6fedb438ccef0f92972cc13698e0d2585e03458ad13f82eb03b899b54666cb2cd7645084c322982ab06405d88be243400802546,
0x1cda9701811993d9c3078db47d8ee7661406c54eba4661d1b8d02a252e172c538462458787976124167300dfdcc56c7e66346720fc33a804b70d592823c935baca5e946abc6,
0x52ab8a26c27749c4049cc51452e51a9bc04154d87958bf6af44e7b27e70ffa6316db52220f511baed22770632de809c4c46af7d30bc010563249a9f62b18a0daee311b28e4496fc6,
0x538d9c43ebb161ebe2f0d4a82351052f621b5f763125c522936e44aa967d079a97cde8dcfafaa8f955166decb9c41d15c0dab072050105d86ebe90c9af7fbd2f08aaed8814f87,
0x7ee7ee92bb7f9d4938f9553ef357fd64269ead138340796ed45c2f2918c05df4b5f4e5f0515c66b239254810dda7e947de48150e352159d3d9fecf47fe78f8abb69a0beeaf34807,
0x514442b707823b08433d3a3c500d845f36d2fa8cb0eee6e5d454051d00e5c13089dfeb1f042d1fd1d404f71d25b04950581f0d644f02f36059fb901d2527159146319d6401074f7307,
0x155e9d9a32661512c7b72a4c1f5273c90e57d2a61d7e58bcc61f3c417497f51b1c3a0f0ab957e1f77eeca9d73d124ae5367d806ad3fbca53ad60bc435e9c2509a26c409737f0f286,
0x62105c2e0131654324885998ba54ea666a32a4b58caa9612e7aa68d24e1bb53ae572e585a3b867c345d6f15dea99b11ed393c4c417c42083e754a7484a014fc21e0152ca968c446,
0x6340db5cccc427d02de089ec810927d3695e6bcc5632c46d740203437d78cd04323faa085d0a38eebabb1d0502119ad1b3347e5b0efc8dd2c93601c4f1c45c8665d045,
0x5308bd9b742f9095fd935cb217716b793093273ae7e74f9c091febf9ba3815732aa208dfc4b7bb2c37351a37ecaf885cd6172306313d23412057cc57a9973566a106,
0x72f68a582a5bce2f8cae0e1a5359fea986867e94d2187963f27a61778595a37f0914dee1f089a72f4bbe592d07de7ccaec41395c0c49710bcba3c8ec50c5,
0x1dba523500e64cb2584a537dd8a7b730d83b110d37ca1085353cfc4ea29caa63fb1a88cb4edb413068d4e9aa0284482862f8de9d8e2b2cc1a0cb43eb4532005,
0x68a44368f63a68c18435349e4acb572858b6679a79374e2b2854d89ddb0c37fc85ecb0b21916129f6143434a5465480ed6584a4874b534eea127b78696e1e86e85,
0x48b22523935724132a023586e84490f75658145bd17871914ea9150ffbab1c1a3175481df4d68d01bb757cce3c0c9d7a099bb4bc8dfeeb524c8c13fe6482441c644abe746,
0x1f3a39f42944f2a149e2e71788de3a1dfed466834b1f051357283a10cd0e14daa3e2d342d1555bd675b15fe3f5b4eb40548b2427b156e3427bb290e44137ffd69fc54025a5b007,
0x4972bb7ecb09d328427db1c5f104eb83c78ac0691029c2373549b0f4a34791a422b9314f7260867b4bee953da770dea5d16a6be945a25364895d2bf24ec3eb7579291aad6aec6,
0x4966a33a7387b2370a12bd3ab0dc273feb54383d86875d8a59a875ab65825b8e0beab4c90ad0917b5abcbe23b11a47634fa51468effa19daf20e4749b633468bd127102a6da2046,
0x1e275b82cb89c6ed5d0706450e9cd85463345435692fd37527a3e18d8b0b3b5089a630396c8a592d5ad203bc94a9d61f6db4826e8050273832113ee818ee3f879284fc5,
0x7699f288ac6e123195baa840e3ba2dbb77818051e793d9fde4d78e152b6938814feea667885e679adb699d5b62d9119c42033d676b9bd0a1081e5f5f9cedbacba5f5ecaae606,
0x7fef49e848fe8eded21d8bd1affce432e44aea793f82bcba455e23389c0e9a3ee3109b21c44b29db738d5ca516a90e59765bd1243c9eacf619943bd7ffb2ba6a10737abc62bc6,
0x1dc9250263e7296a75f792309ac4aae9eed448bc273516255a41e8e074b964d286fe0b7841f9e0525dd513ba6f4916b4df743114cdb0c92908daa92b531aa759a716c9ad96b86,
0x1ca043d4b1c6d6efc969ee255bd4daae3d64bcd205544bb5e89443142d8912e41eef3b8bf74eaf98a29208ae4d373e521a1261144,
0x724954be155e4158dfb3d40990cf90e4d3bc393d90c37615b1861b4b0e24c4f5db625d88b515139d9265075c10926d83,
0x6fd5bf0f110c96c8c446bf954b2635d5502de1012c8cdf0dedc2d9f74ee302538c2a20f24e4ed5d8ab2df8ab2a93b8df720f2b8ab8c13384ce05,
0x7acbe30536a5bc14d627456756053703308654609672f2b32baa924b46d06758d2632f090f4224bdac426d57431fba068126d56aefb9281cbc3c4ca9adb4b06685,
0x1cccfc1c1cb4a6329c1d159cbcd2137f7d150b1f035c9645a6553a40c6c05985508cd5eb0953a25896e96f72f4d54e991ca40eb3d2b37924d5826d82e3370b57085,
0x1db20edfc8322b1081c22473edd02471f193bfd8c2cace6609ac2ec3c0af9f69922a16329db2638c340a898ab9245e98065737a45c640cbd5c362ae26f013709505,
0x50c85831311154c8b21095c507be93d056e842079cec5cb2071d4ac4f6076e0cb613719945d4d6a5b23166e3120ed6393994d4a470bf21b154d82c34ecc9ac446245,
0x71b7b128ccbdf4fd7091e354cdbb5b376d0b052ccfa0525acff095b08cd66174f37554b7434423583d3d62148864d4ab227076aaa253f1f608b9765867e2c7cc5,
0x146c8e50fe5942ce1c722ff5127348828b2d4e72233f37152f0986decc94cfca1894d43ad8cd4d423889c8baecbd0ff2edd6a2d676b256177016ae63560826445,
0x1b99a4a4251eb4aa58bd4d114d4226531d6d21b6d4332ec7bc48a5042c7c7d559df2131b7f372f11032f6898960f5f0c8743d6cdc660c9f586548927d0c9acb885,
0x1c6a115a87c6cdd494d5a3f57557f457cb4453af695b715a8f265688adc5d4be12a245bebdec55fdbc3382fb99acaab5e7171dddd53af76250e34b59d2645,
0x724723cbbbc95b11edc5d61e89cc88c19d70c37d20254ab39d5448eb0b691a6c2aa54ba276b9b29949491f4b8d6f60b1982224af92cd677c4,
0x1cfb993943b581bd091f687246ee0d8cbcf37e625e739e2448c42266c1bfdeae6f6060b07711b6ef7a9236f53dfb050e54f50ef53424b984,
0x48f8b39dd650a16a55e9d4db044cd546a6d686ade6e66fe35f6aae82125e25d9b2e5d9a58f54a39ff92310c8b2fee52c121619504,
0x6a45d598e4461e7a92887b8879df545b57285eba0bb24adbc24aedab892bb7a1d7bb573622568a336629184a295ae74a14709315db84,
0x1d95ce6cc4252a23bf56435fd3511239b8a3ca142843bd751d7d50f3fb9527b9176a826295084c15d42842917dad5b246156b424f04,
0x54111466ddb89b7cc49a6d60ee24ee5c894a8cf5b2a656249ac9154d77130875cc868e48ce6b1fa3225934d7a8de4ced6ea29b895890e44,
0x7157fd1d2d0ade13bc429952946e15d37e46ff1938e1130ec913b015f9d67e3b58c71c9638c64c55ea594ac453956549313937efb14b42f85,
0x1c658644f5b5199755265ee57f4d5c7c58c5790a759c512d95055d510eda66524ce155530f8465e4299353f1c76e60c5077424354a735346e05,
0x7349a09160b5739108afb323ddd7cb3ad5d50dc35067460205158b82c73b86815f328b104895cc9560b87a548e3f8a043c0914583,
0x1415906bd9220ffa60e7b6509ca77ae250f55f7ae1fc2085a3aa452053766e2565b6cf90bfb77bd539dce681128160a65a936a39beb8c9744,
0x7589c46ad5899dfaffdd7feff89557acdfd59178817d764d54b8c9548ac0d343c3f50c972363a18c1e9cad3341d248e972036e574968cbf2939d0a85,
0x62a316dca259dc2bebe495482d287d0afefc375650e8dd5d3cbf584b8b572aab513307f7aa333c2debaf7165e55768ecaf4f259290eaa7a5f6eb8f4c20f396c6,
0x16296080af52311bf56de2a6f7c92d122655ec456af5e8f76d6d3c1d584925998123f7b255de87a5a925b40cbd0cc25b5b6b630f51904e653ed6d6a6f2d088eec5,
0x1c19d5116905d55d99520b2ad159dc156e38cb244492923275f36d643592e1584dc48b3b67dd683a7f16708223c8bc3de23d9ff956fd89aa43132f1d620f138dc5,
0x7125b7fc7dea121577ba22d6d7a1908be955318ab6130e2abbaae0b75f93ebedea9ea29f2e8d3a84d378ed88d14b169bd943cb291419de1be5ab907bb75858edc6,
0x150e5cd514ca19952e2a943879a2b9a866739952b2ab74b7fea456eb3e2134ebaf0864ca5b7586402e17c8653275716377510891cf5565a377656e3b2b0f26a84ca2c6,
0x543204b5202023a1823d7523cf15507155709f5889605a55ce23145d73ca3183259557365cf2355b2ca2339c56141703c3,
0x5262e66ae6faa8abaf3af58a6cd033d79b8b6de6b4bc7858e3c970ae2cd5b8b1c163330cb317eca48ac71b727240f353621f5ad25545,
0x1c3f4c6755054fe10b78b88c9f0549244360fe226ae1afa4c919d82853fa1acdb3f24a106d808d52621cf8903139c7efd6856c43,
0x72efd47e92ad92f9d87911abd7bd5c0be9cbdc8a15a359aafb22a396951e4a9648d1a5ed887bea3f285d6ef8874d221239840ca87ab44,
0x1e733a3fa2cfdef32579764f13d1011e4c5ce8922ee625b8a8bb12cfdf573e8289fbdc59d52bc48917117f1f4e9f16a4f2f90c4,
0x707d5e0e5389b975d1c6ad17d3f08cb172d579f36a67717abe67fe0bdeeaf99af2578b89c43b564945a9377aaf375162e2cd5884,
0x7a9c96914eac3b68243f60c4890ee54ab1ea0693b64d2b4cc5bb62dd1e0ba4be7508e5afcb78b12bc6bfab7f4da7bd57f15887c5b14744,
0x61ad91438d2fb554be70f512fee7b824fb1c70d564fe8a39e2c931a31e79d5da4a28a28fbe57d92f9e7ee7949ff5a3445e44b5464b45,
0x1415ea3cf7b247cccb8b44]
  | 15 => [
0x76927df62df61f9ea24eb2dc85caa8d4b25a293b2eb9e6a1355d2094cf6556dbb524ed4b0c13ad611670967bbd47848ed52516dfff492dca308e29f961c5cae5cb96f06,
0x76b72f5dcf5dc3c54fb231faed13938cbed7bbb9ab47b74721975c24548e9fb347a491f9ee3e0dd656ef7fb3c56c3e0d8eb7794be471fb336bae066b269245b011bfae966f86f7ffc8,
0x6bf1d29491ca3f1fdc539039237a45af5d21434dff3c521663dd46ae08a6c499a4d22466d12abbd13ab6c7e38912a08ba975a47702bf2257d48487769d23895c83677d06,
0x1456389a4de113b652652530cb0c4aa928a526508fc32152b6122de14e8dabf85cd04ed1864c6249278c1108ce49c0c58e8fa51a8918d3724eb81084,
0x51ee4e5155c4922e249965196c812095585d98b650d152f6337a812c8a97672e35d8b86bfbed3f668615679e54872cb9a1662cbc249cd4a48548955285,
0x715cf766cdb475bda8b446d4dafb6edc93366b8912df5fa8aba899c869fd29a5afc6c2a2cf8779a3420b764516ba9fd11a493e1f5967a23adef393227c6,
0x1c2fd0644b4927f3efb574152cc89564a8b5e8a4844d4c641454b46c0cd4fef0b6e35920913a42b34b351f772669b2f48815951b157197b84eb244848b05,
0x72bdc335522b9617188acd93e41d44acf9474dc9a552afee4e6c48ccf6c45c6fd1d492b24f55fd1113fdd47c8c65db9653905372d4d16ed3247992c5,
0x5091b2721012c8f20081d440bd1bbfe0c1339c1cefe1bdcd0afc15d20b3081ff8910ae23b379c1eac594d4e9d21528ad9cecc8e4824243c9cb415954a005,
0x5355947bc7fb0087e5112d164ca4d6d6c2e919233737b55e96afc1cc8743cde7845492052f9b149456674fe7bd94fcd4bd58d2d1c80c1b2448c9c2e85,
0x766de2eed8d16c5c4ec9a31ef2283d145db9a5bccc7d1b313b6d22664924495122cdef0a533f5289a67847686321474c233194b196fbf564b244,
0x7bba451770cdae2a5d98b22a54226999e92db1d221c0824b3c92080ec9880c58113c49b37ddba1f125c9ec5da2eec244d804a761d64b3533984,
0x6953113a4dc1ae6105928baaeb2ccc5d7905c4ae07f8c4b917b7b78b4acd212eda64da4b5db36e24ab678b162d1a1d8f66466f2835843ccc8cd9c4,
0x153fb94b2de5aa48415553f39849bd0f6470e44fc3c550471436e5ced0912c507ba4b96f6da449ae630963541c9299020fd6a7bbe91013a243e6d436109285,
0x79dddb895324688975aa3b70609911d5e6216a43f27dc47eae63736376bc24bedbe86da47c3fe2541dc15519b5b582874ed56aa66f00505e91c4,
0x7f613712d86227c868bad082bfb05872b2d0a6d1a50fedba11c41155710282ddaca70e5d1a393dabd85a92c377a7bc8ca229560a8118ab421335a84,
0x7ac7b15e9405d2430b82f9855c9ad8d049cbd32340f7c4f57c1854c51c2419b8ac145450152448fea90c41271517056838949040617ee5266255b16b6405,
0x694e4ae6c5772c108924b2c99915e475ede9b136657e591bc9b48415e71ec6e4d463bd47049bab4c5918bdf5fb3881014d4654e4fa4ff39bb8102b09bd1205,
0x71a840546308fb985c8b189a51e65891339af2101295f462f797b9d13246670369615ecc4d3a888340b126ac457419127d21cc084694c40988114d22a729905,
0x1bd611d27451f749625667eb110789a7503575253e988d9244c523dc92b5d528f51074a29c09114a90c991f45277dca1f726fa39d12caf0c90f98940309a45,
0x1c563532320492da594c5d9e34cdb54e59efa2455f66593845303ef24054fde18550bbb75c5b101469aeb707fb53f0b4915967934eb723eb443e2f55b5e085,
0x50caecee0f2c75ca27ec3bcb74933f20894955bdff5beca8b5daf9416056a9a42a3a1e1113b21ea97a59ea5b1bf617b47efb0f09f535971aa041af32abffe343a086,
0x77a95c0d55caab07a108b987e51da8d8a1202e295aa0ca6e104c52e371850f1c9b72c48ab96df789692bc75391cd4aa08b27bdea3572a48eaf972a9d2782c6bebfd50fac6,
0x1db804962775ba4d1a587e2057b90eb877207209640f9c953dd3b4589a3e7e47d7d1dd64b47e86845eab97f8bd1d70d2226a1c62f487106a58abf8bf4e90440a53723c6,
0x7256b72061ce26295502ad739b04b6c6cfc9db57e05fa0701915faae945c568a56aa91cc2c6f99967ed02b493ef8907d2d5c29c577c6154d67a13ba4d0682478959a806,
0x1663e93b96abdf0bf2dd15c1a563e855646ac75cfeb6b4234ab9ca5c8a57ca9b862c82251051b004c52db92eb825f868a772c9659906d9aaff43c0daef9a4aa2967a193186,
0x5417482795cda96c41668fd9ae15b9f468089a4a9e759a59698cdccdf3280b70d7abbf9a8f889d0c5928a50494d5a4555629812b9e8907d8a0b45180c3d509a20b1ed65c6,
0x1f24c94b18862b48027387cb563376b2119c5207cb06406892945cfb660aeeab997051bdf34b8838a4ad5a54091bfb8bf0c555dd51cc575407cdde58d203e62f2389c3846,
0x1f8aac1ee87330a9a8c825ec391fa3aaf1d846a73268a5ed35916b009291852ca25766cfe6aaf715552b89d1b566b5e2df142bed052cd9f22640be5fb15ad8922d9acb2046,
0x491fdcee412c89a71c12d47f415d2828a2bcf1cb2afae263a12659af9365f33977cb55634b4db3f58ab5524be2108ead1249dcb2ff5fab5455fc363a3038660dac56e646,
0x7fd21f8eb92c9140d6e440d104269fd5164e97f4821ab728d2483cec3e3e545b9dc45b6aefe511f9bee0c5a1e65bf5101a7c1e591bb5bf820e1ead7abca8c9c7aef2d04fe5e47,
0x55590f841b24bf621b740a664ecb32e728b0b6a8a581c4b14e1574243d12b3a55555a28eeb578a502510ab3d13d612141ee8b05c449e3e97f9151a3cd02ce81c92e66ac86,
0x746887a3c1a30789c4906526ce892fa64a1a8b52795587aa3eafd2b8821a9451668825b5cd0cb7c208bf4ad122b90a295cd4340dad1dfd68a3b71cb4e4a7cd5bc892aba06,
0x52b1954c47029626f8ed24013b9be41c851daaac8e8dc955ee912cab20d6b4712e76ebe020caf4931a22ebeaa8795a0ca67cb2112b4f0917de3eb45f517dedb59a889a435ee446,
0x14ae2573b6d052b4b9cf9861496dcb9d590a2495911a2fd3315f1673b7c7dcb32072b46820b1b111e62bc31c45d1b337fb6ce2396030798992a3e20798d886884028286cc6,
0x5289d5848d2e7d59a7e4528815748dda08323c8cfcb54b1cb45f2b1259b019a4b7ce2b95fee55ec5684036f7e0a891a143931f8b355a82d64d25aa3aca3a10294ceac86,
0x1d0bfbfff68102c8cd9554d0ca88e51d71a7f990406a36755e53f60f5aefd10cda50bea26ef82dfeaf34b82a3ff3fc622fb1a97a0dcbbca9f4476aa109d8b376bb2ff4b047,
0x1ab5713a157396389cd1e9323f369cd16c53a974b2af01a25c257de388b124e52c8c66701834a909665935eb195c917d42ff5305c22f93a4669f0a5d2fe3f8233f70295b49d227986,
0x78ed21464a29a4fec12897c44c83e8fd06a5a56112cd7b656a7cb48c1f21eaf29aa8f1aead17d7161b532a8aab9c4ad925929f4d771c82e624fe20f6d358155495fe046,
0x57cb36259a1207aebcb6055d9bca268435fdace33b546614aa056ca59fca3d3283a48406cef07759fea4bc297cbdc1894469732cd72a4a67f48c6333d4239132064036e2367a06,
0x1b0a3f6fed68cfaa89e4ba1ee72a73baf88178be7b17f91da08c63f0254108417f52cbcb9ddc8bcccf37af7511d1df2461d79cd83453011183c2e4dd7cd4cc83fbf62756f3d07,
0x1dacef68bf874da2e668238f4d68baeee58b159af3866e76e52907654263969198581c7fb5882e009923d3e4198f27a9c58e534a6ddcbd530f278806745,
0x714f1843c24a5c7394a92742d552a612e16e34b977bc25cb05a616c4157f82b5bffd124d4adac774d504b2824e2a55448984,
0x165b5baf93162d441d5941518d4021d2b5a2a408a5419cf1b5b48d57eacf1c790c1e533a25534588f430658bc54d392143150d883,
0x7510f561e4991492a7535995c5cd5dfab55155116d55abf24d190f5f585ed47554c62492b2d8fd494552eb94aeed269d2da0bb495f440db51b896c0b05,
0x1c4775369cfe127234eecd54ee9efd7f2e043f2d6a07adb88a1c28bca9ef199e7ff0f840287428fbc6d56951ffab578f5e139288ae7a8dea2e26345cef1b46,
0x5639f4ead583427d47356b472729ca4cc54a99ef2befec8fbf5f273a1b072eebfc025e8ea4a293c22af6950df9080c593f68cb4d15fabf0b1c515a9c1546,
0x70e93d86cfa7b4ed8db514294c362e58386079a1ad7bd155657af6034602beab89fe3521c9d3e2d9cffda4027565cf86dd7aa7b2ffc78919f271ee48a42506,
0x183fb5f470b7d1523da032774f7fb51480a030952e62aa854f4ebdac516044f7ffc17dc707e42e06ae9d58bda510a9d57ea14ca3ef7367724c9b59fc77b5a46,
0x53ef9a1c91cd57018857c40839591fc5be6be56777ae2c368304926fe972aeef3060cbf67e3aa0e6541fa3f96a72710942937413c97b04,
0x552d86b1055315266517f1763cff72d532ef325f9cd7ddef2e8ba3769de0884c96ab90eb5c59ece308246e6f083435a21deb2404,
0x1e474a776d3def6a1475e1f9555ce252354e7bf7abb28bf9da2bed969ca07ca5ebb48024a59755172d292648fa749b524338a8b62f7053885b85,
0x488c5934040efefeca8cb8ee50e2396ec713aaafaa1d4b6e53fb79bccd235a249aedc8766eb64cc089741cf24b20b008825e552c9a7d64facbe585,
0x123e393958bde6309d95f64c79d5dced76cec91ff988bd48c8fde6a598796721baf502acf37f43934bd92cd05d4f613b22d3a32563f36faf7ed9985,
0x14aea96552b9f3611ab369276b6c99f422332265bd73d9804aa5594b4c1e69ec8461d21054fadb92749c65883c8892188dfcc1b9d56ea99292beef648ec5,
0x1f3fa76a41a1632c3661b7a0f166b695eec913e45344909cc2453f81d1ed0f6beab6bc14a63c968b3c926b040ca5d5a4050c31b311e4f3526456e6d2e52daf86,
0x1c3cccfdfe5fb8c2586524286649b5be8696455fc3aecd869d8c58e7acf51fb8223528bf098ff1b36ad51d8c58d155f0a8b3a2a820f169a9a34f3c67491846,
0x1997acae12bc57ab7c2e3ea60c08dc782b4cc5aa1e6a097d4105cebbd48dc92713aa94aebdcf4f39252e4e124d591d4332ce9f2b5d43024a970b86dac53f984a6c06,
0x7c22f5087d9a0b6257357b210f9d45cdd4d88d4271610f727b11038a130b697922686c05ca5d397337137eae176a8fd6f88243d98cdb58c5deb55a8fda9764d6085,
0x55f6f536880da8d8020ec4fbd3a9a56ddb62956e584c4d95d5d699065301158edc58c462682a77b2da8da9945ccbdef139266dba1f22757a5600918f820987a2c5,
0x1a1986c76987a0b5b0f137f748f515dff6c64b35c86cac6a1d73d4cb9448ec8ff374f6ca5bcfc54ccd51422236a550971773b6d22155e5a158e4b4841677398b2005,
0x5354772bc39d24d15644d35dc4aff48d849434367c87dcdcc7a5b89db24bd62354ad0a6fd22891a2089d55927d4b089e55dd049f61f7a9663259edac65fb484c4985,
0x7ead455f0f15f24ae13a0c05d893d513f1c043d3d9a8d0ba353997a7c7d53728d05472f1c5521cb988163b2e128824545d1de19b049af5ab045,
0x75d2b1fa202de36c8b9f431b54db75bf63c4fc1ad0493f27488ef263a2316b3d1217943cd8f37a7053d7cffac354258564248dc8a0d28a7d7785,
0x503f66e4f3bf48ed9090c79b1cd8b5313de5e011beeb74c4a2b071b7685754b88e472854d5a36943ae1439734252e9ca8747cc4ba0d0bb725df5aed4ce3646,
0x1c31f6aff2d94592e6b2ffd2164dcf10e924a9725b2a61cfd494afb7f2a6928fee3b0ac92ba6efc8785e5721faec8554fd5d26f27b38efc99716d5528c85af46,
0x1c12b7f27f074dd9ef5daf9d0991208045cbc57abfe13363008c4e4457d8537de1052c81bbcfc62b0f251a6935c392b3d6016557dd3c27e564ec45dc0ce5aaa86,
0x7a211515123c7629546954ff0ca22b1f34ecdc8ed545f5a5d474cf19145fbae16928b223f928d359551aba4424b2168a21669de584ef1b0df7ed7ffe234bdd206,
0x60967965965960978d743c5c364f0ec9c80c526b27549050eabc9cbed7c88cb1fbfc2fd9261f8dd1491d426487f56fec8556153b6d34922f27116ede05,
0x155668f7dd8d11a7f77f6c77111108ca8e2673c292294178c5238ce08e54723cc71fcc4641,
0x59b49c56655211559c55d10cd759a7df23357759e77fd10b5d5f8e586185dd26561541,
0x1c228811333896728b0994695f8a26309b394dbb79991add021adbbf87a1084217d4f5885294cc11d29af733ab6c4,
0x1707b75e6d510efb54e395c15918d829a8670ab71116a7374ae1f3db4fb2a54f3ed032d5276f36db55bdb647da9d127bcb2a28eebcfba53e9ec5,
0x130e4bdafd124ba2b5112812ed7ccaa9b58b00b61cac8c29cbacdbc323a0c61b7f071ad82511b6aaa22cc9195ad235b1523321681446b4c6844,
0x14ba3b92491e9be418ca595725e42759405f95606705560b8f6492364c512670be6018fbb5d248d5f3ace8f231d94263893ae57cf7790e1cb04,
0x1e461e03228042dac1792cec11090ceff0d605ada0ea82a7a693053e8acd5884a32656ae092ae9f36b7086d6d6c32a4992a440da52417ae8911e8542444,
0x7e51d024ebb118ddf5d1f7e7c50a550e1c1cae6b4bf082c69e21e2fe7abee51fe31ed1044e1f7fe84cbc0c563b1afe8c59c2d410d4562ba73e8162bf2ca705,
0x61c4cbcec664c812252bcc240fef29143c864b9ce5fdccc9d5f8ad91fe506138c164bfbff8d477d575acc52a888c54f158ed421e051fef2347f47aa022321c085,
0x1dff154d0d0834e2436e9bf0c171ab09af5c1ac98a2ad199ecf1bd763d2f175798f18d3e9fceb267e87486bce80cc8020d3e8a4ace39395119899df74f26f3945101ae22d106,
0x563d10142cd14a2c62e78b1a761f7b739ea365de89a73d4e3492a508a8cf1ea126d0ca68475d1ea9f8f2a641d6edcd9413b87b5a48c4031d4c2b325cf0e0f39afb6346,
0x159a717eaf4feaaa2db5e1e34cd3c683aac599a67bfa266a4d7e10bc71248042ac7270acd62437fe7802259a4ee3b486e99edd0e2618c816f8907b50b4157ea81442f8882146,
0x523b950cf578b163577fae755bda68aac9ac5b6ca2b7dd724783171d1432213ef35ae7754ab52fc78a79c2baa289fccaeae4cb25cd04b3350748a1d47a9607c8ba13bad686,
0x1ed73162f4814b2df3985168fa268fc1e4a89c26dbb02322ac92fcd5b8ecb08d788614ba4cc9a5f8894dff486452c56358a04809259726de2aece9dde8e6118912619c6,
0x1c5567a1ffa83a51a30b3d2a74769b68e546e3213358e7544344e379824f488c9394bf469908e258b0f16256e1a191fff219ebca6203a18b7a95f26d7aed58f57b5bed86,
0x743027705b9af532fb1643b77aedded9b0cfaa42d06dea39cf9a1d1a151540cda3d44913a56740a1c7578bde3badfec3ba9e9140556cff91e82c0edb3a5b5d4d1dacfa8d607,
0x742c9dda7c4a4a9cf5509a51d32b3c82bb14da708d150b365957d4a89f994fb7a2952c7afb4cb084b8de687a3218799a3c9f6db7aeb9ce94c6c6a82fad75ed210558b268b3558c7,
0x7890abfa755fad2d07d7ab51343b35bc8b15ca3232232545b9cbef910a1997529358cae0997ecb8e653df8cc5645ce1275e65626b0c2c1b3b16c5aa9251b069bb5592b175e2006,
0x77e1b13cb2dca8a33f23772229e5e9b7c3dd65108cc8aebe28d5f5b55a78fb7527ee30c46926ded0b637872b1574a1211532d0d2b1a64b2e5b396244bc865aca4c737164fc06,
0x165243959577ca1c52594216d6f6230c607f18172a9dd52c2aa503cb11eab1361c73f7ed20b53df010249e4a4493c95708cc27e7ac9dcfa27b73a5e66a22572f5453ca586,
0x50e9eec8687809d097999884b6224932309fb149dab3e6349ac58bb1de8e24ecc584219079954318d56f744ba2f62024798cb0bc533144d27a33096303fddf8d4ce61e9175c4a06,
0x482302d4c97084ffa905dcc5b3d945c48ca2f8942db5f9d90ad185e462f0d5e6081b1d6050a1e6b2c4d52ec596df516c358c2f097e3c8964097ec31717d2df084388412c8ac97d6272d006,
0x6b104bd75697de98d26abb3bb65be16eeb57313b8e4db66b87b5f8ab7bedce0f25e899e420394d1fcafe85add8b9f201e0dce7fe8a4d6a5fc044d5d44596ca7eed13cc6e6b71a2dbe3c8,
0x1606afd85fce8c208c6304a0cde2382079ab12b8ac2c1c62568ace113264cc2666e72ea9f94dd4564f8fe049755121ec78996195ec135b508ca1b3df2484f5318f200a722ec88876ec6,
0x70b46acb15c1d735f2da2533402bb024356a90c65044b2b9465a3d75d6e5751755a536fdb8965cc555a15556d4112397b7e04156f5d90e975a14b4db8309a5a699c4532c6f4e6979f34947,
0x7fbc99267a0d2fc7d13c49065bdeca7339bef93f17df6a44d55ee58be7caea49b0d5a427bee822aeadca217acc6f76db58646bcf15f7cd31b81b8f46bf73f7e9725a2a420642120b5ed08,
0x15e7ad26e049966e551b7737c32341b9f118c53787771ed7cc5feb516cebd2aff10da4c470d98a04871fe2e54caf5e6692cd8c0720ba57b721f0cba90cb41a9aad30914139fa6847,
0x1a5597037c42388f9622f574f5e83bb52f8fefb9418b5c2e398ee6775d85e76f641b6f0edb03f39f7ee0995d178aedb2c96c3299fe1f42ef9de3e2efe8d73324ce71bada2b1a1ccbe888,
0x111db95f5567983e4c259d9be6687c88970939c33d0c54e1a842970b708dabd2bae2087b1c21ac288651884a1b492dffd054103f16616463004,
0x1d5257a4b3f91295389122c4a54a44a4c26080f17c7de602bc4a533b7e1f8897012e669b03ae6188d409d83660505c9b5044356ba81373914748c1d44,
0x63594e99e520c97d799c693382c865ec9f655d41085ff94a7a9347104e6128a4a74520edb3567333104bf33c3,
0x79c873b8638db512ccdf89e463d5a0cf9f37dda09796e32928455ef9bb722cedb4d597a5c94cb858b13ed93dbc71845663dc4,
0x1be396e92c464c8804fd2b6759ad43e516c365b311995b3b52b649cb30e405f8764d7e3201845169afdd77b8ecafcccf28ac720a28b184,
0x441886dc18144f062ebcfa811769f5a8555e75ad43859193ad6b5054c365eb5ad6a88c0de65a468f4679022cc1d0a0ce30c22a699453284,
0x1d494da992f2d72c926e652429b24266327053c838090f66d882e2049c89ec2ac2ca65020204ccd2f6d720ea49219636a70f09b5caceca18dbb02745,
0x609d47aa185c2c21b29d5d2aea3f26157bce626064d894a469f110d0f39c9f828ca926244ac2caecad44dc74f56996b066e063304359c590cf4a81185,
0x1b75ae54f954535588fa25119920e321f09723c0a217098959922198ec9da148924895b99824bb2498f809dd9837d4bf2326b9b1883b903015f75332d4bfbccac5,
0x1528557153fe24249f3cc54fd50b18765545c045c3db5c146846c753db652a32969490962449ca3a91b2df7822b90501035ce5ba5eee51cc5,
0xdb2a8fe4fc552c8abc582f8480404444ccc80874e56264a21263104]
  | 16 => [
0x574895f2b782cf8f5c8abda8d496162605ad5577554c7c22038acae45e2895be010d4efacf09b3829d3ab040ae544b3c2bf4ea4d33cf76bae21f3794ed6d2a76faa86,
0x718ad923cb39a79eb8a3c62d748e7de2b6cb74aabe6eb32ce8ca7b78875723770927370776bdc9a5cd0c8cd565a8d618d52f79615794c5,
0x1a3a8c2658bd159a5288b889e269fad34c1542318d463550a95011a9a54525555b14f1736f6ccff4cb2ae08e182cb6c8628e0e2686db23c608b78adc85,
0x1dc605162492915cf901c413cc2e472aaac190fdf47babe46a909429d8d2315db7cef93ec52f92126e96214c6f765e18bcb0327d89227a6c7f0f3959ab5fd62aedfb29c9e60202c2c6,
0x1f693476e33eb163e2b5546ba8f19c034d045af2b4d17bb35093345bd3996ab396b5a84595f54f4f01d1cedde0cc796b3ab65045153a9f53149f8c5937c0b1c4716ffcc59fc5393507,
0x7886510d8946db9b76109963e6b29ae878b8e51a6d88908f9d3b5a45524d8ccb5461287aa6e368c64ee0b9c9ea109ccad9cc55b25b653d69603479460583a55296f85,
0x4807cd992df41586bd3a73755ff29116403648fc64722a52191e5ec6d5921c75120486c14eacd62a1c125f05a5c99fe5a12b14822ee665d45834f7ed34bde61b1eb1a44406,
0x51fb8831204329a825105de52f366267c8dda95e2cf5e708aec317a9cf6aaf9d8ebb799f50ae2bc6f393518d8e41e86d95a9df2ab21e3751c7a99a83c01035162716b86,
0x1dffa40e1f0bbdfd1b965d51b55ca1d0d2c0db5d67407bca91addadd62279ea55445eaa8931da1c6a1297952bf95490b5911fbb98c8619544230562c5ed283b787cae06,
0x57f9bc5734ee0509a54fc3e3550599c9bf1c95f90240920b19916464872c3472efa023e98ce6e4d22558b35ff5c282ca22adeaae6753b84c0e9f3a8c4d585361245859a4c6,
0x70d8949153df70a8af29235758e84279daf6576977d18882ba3ac51084512196f8afe423390a120b117a0d04c916c79efeb0412972fb8c9920c171d9b30a8c86ede461c6,
0x7eedf762513530589c76b1d41455a0565292046a49679b75865ae4ede5ab6a963ebce1365e36a76866ea824145546d27c14ea315ab2d6a421aed7dff6b489ffdc0e506,
0x1e059e22f7891f59cd0586536d9bc6df40d86611b2a865794e5796c9a1296cc8d6018a673ae6a91e325c2fa9e4f2174c932369d2e5f8f6649fe2b5594ec8e57549e86217192e385,
0x1e3b33b9b54ce4e7943eb74aa52297c68beda624242e8674fc853d9d95c211ee96990bff05a0dfa756ac33dcfb2d16bdd4c650ac52a8fbf9a436970ca540c9a95fca846,
0x73a9cb52713bc8d6d519ab4a79ba1223a6e5069d059add25a748e5734bf4b910f1e763a4928858c541eff4ca7c9d91d8655ab2cad52f32a6556644b9a2f2a2e963305806,
0x141cbd4e2d5caed9d74a1149d8b0882c16096be57f5db8cadd325d6969b7e09848945527cdc2911fa90492e11da4c9b3c410ec4a2cf2e144b3584d8abfee914a10191286,
0x1cc43901fab255f9e6f6d26b7f5c6cb40b311e4bbbf450d88b69b576cfffe2f50f43e113dcce557b2b190aee90aea84f6ed3acdf2c1cecb9240fef566ba156a1d3e8885170c7,
0x1475c8f8e41ab517852132b5eba5cd457eafea17171daad084f256e6a925fbdac3a6125f55972f286a744baab851d3bfb18745a1d1e0101ed77b35f10e4ba5722b9be4186,
0x1c4ce930b71b73f249b55145aee63881beddedb63b918909b3ffbc9b5589dd521e6b493d9c35d5ebcd527a15904252e630925982774c9f5b5d6619060c5,
0x51e1cc8325f2d7759d0747171b3330b4087495acf5bbb329d858cc58225689e9f9d24723e2f7311f3574935dce25990d8b595ca61c90ce83461ed22980dd82d05,
0x7e52cdc3a2affdc72031749449e61b1a7c321f774e2d2136c8f58ef67733bba21ce1f1777b7a7ed465ca4922d46823ed20e24edf4c97514a249829d19385,
0x7250e16501f6442c1f050a2504a24b609376a7747d0f5814cece5f20e2cd5557b545110ea856207ef848f29682d1676ae256e4448e593227eefc59c8bf346,
0x66a70f7ac8d272234f963ab7b2908ad55e4653e9711507be755167112b824b211e42392d6115350d436a8822134f3212608dc9cedf5b5cc1c3f6745d98c5,
0x1ba4ed791c927a698483314d7885073eec3da8d65637f155ed48c8ae16411d4a83b694a3584badb3c1ce233139cf4c53028b33be6bfa0684,
0x7385916d7a13679449a2a4e45c84cec4122dbd2e9374eb89c80111ad1453cc3c0acb1c8ad32452b119a6c2cc93975d5662a844dc851117d3204,
0x1b0715584861329e4490a80e194d695ced648740963341594c484d3098ad3c24645d0cb4f1e59c6282ad954d101b24daf962a8c569f11f5af04,
0x1e78729acf3965a236eb3c62ad169e5b55f78940e361f9dd6b0efea82b8baf79b322e72dd172e3f5ce52b117b7ceca2c50e6df203b2a97725052b974b6e552686,
0x76697c5abac6c50689d083c42910b825f21efa670b9ea5df1392d6736295bddf9a07b6151e2701844d2fe4564b22f03a1531e1d5bd9a53f7950eba077e3f561be2f46,
0x71952520b9209218ccf2356daf87c506291193c5a2afd90df2c23a2615018fc210c5b54beabc126f7253857527645287a20d1581554356aa41d85e2c5056953b449a886,
0x6220539c9010b0994c313cdff78643a3331cb312a75759c89fe9028d56e4b2d2a5db4eacf76651ea5b63b7eb3f93412b1b65499bde5f036f09233db43f7bf286,
0x77d955e796a8ff39304d444bcf257ae6a6a74aeb8d2b4aa9597b5ae2bf5d7ea5daa97b8b15c2ae74960918adba7f2daadaa308bef68ced22aad304a8d967aa446,
0x1a8adcbb74f26ba2f52551528bd3223d27736a9908f48f7d6a6b32b36bfc7c6ef4e5c63dbc954e299f116af2b3a8f7bd11817757c67dfd115b54863ae55d7ad46,
0x54a95b2b4bb94c62b7573501045c696a202f70a7a845ab310a3d62ea3684561c1ab1609b5462e1a65273905132ea14f351f91ab9fc843f557fe3c76a57d9c53d65b2506,
0x6341815a864f2febd2412fbfc565101bb956d56b12ab50e0d428f42e3946a44faf123132d8215f3ca75519d4ca6f594d635ec65d54997c53e8dd66cf1dd2f805d6086,
0x49e7f4e12a18afbbe33143775ccd653ef7df8a0d1286182d1b1783c1a0184a1084a0f23208c1,
0x444435946c2146464314ab75e91737dd92f1a493676659a74214184ce58e9813b9b968278d2e02,
0x7ea53dae4ca555495754e7392590a897b252a739c5f0a6896887b0a215f9b8f8d9d08aab65675d07b5adc5e046caa6d88484,
0x729a413dc8e322abe8e512be8d5e1c3a1490d8de51291f53a18ec71e8291f4ffbe40a3048134d3f21a13029124383,
0x1a92a046644f79d564f9037a1a3f3bbbd2e6e54132b6291d4d1888cc67ed768920966f4725c94d2653ddd9440d6604ad62bdd4e555acb044,
0x576a45a736ed240caac28eac3308909eb776eab0191c8aa66171f3e32ada32a22b069b56c6818d045c50314a0528949a819d1b23676ff3c095844,
0x1b43b850a7ba7cf7e61f28d10aa8bd577e79d6a14985188810bc126bc7d067c3850ac4cb71a6a695b657fe7d029aac58a50fc4,
0x70fd941113b20d79955d1a0be43993c6963f34cbfb0d0814e6c2626cd560c49f124adc9eea8502249973ce9e8b14f1ba4e54c3,
0x56a6437504653a136ae593a3519df95a3da93f7f7ff847f53bfe83e9356d8913751cd06adf6cfed2f5bb3768c88931267d4ebc4,
0x1cb6593d19b9fc78d17f9b20679ad2121fa69775cbff2892667c4a8a97cab789ade20e9c1bde75683e8adec2248811decb04,
0x125b0b1e294a52254b042f7affb64f4c841c3911ef48ab8bd0214ead1e950a512dffb2a12a7cb89468c60e6d4f9c8a7ab2fb4d8c4,
0x1cf091973fc7146f74cd3e4cd5d692d62a4fbb04254d906a4a41e7042bfc5eabb51c624f464ad10bbb14aa555442dd05254224cdaeb15ecdc5,
0x1405d5157824913122a81211fdc71c77bf459ed596b05141e85]
  | 17 => [
0x789b74c4d99ee4aedde8ed21d4a124a362766213dd4505524e27a7d0523247145cc31824101139021515b42c03,
0x6a8293ca4b0b192634887d8744246a8c3d394da63122487eb9f4a3a4a4deea06aa621a30d2693de9fcd2a11e35adb1fc911b2b9245e3d44,
0x7debb4eea1c8cc22f7f4cb3f492c9086834b3a2b9335cba8925935c9886fc2424ff64bb4ac3f4792fd9d2482cbb7e4d8b11fd5f55dc9f385,
0x73faf4440bd1bb4850c34b20e60b36c133c59449be449947e5afbec712dca48888c25151876f516f3f3a2021b0ddc0993f7668ba6093d07045,
0x1cb14041424a27909629a2520d359142efa2c0b735137519133934db5a23e52542ba4a9f5d20992c17ac2661b7d5e0a64b593ef58984,
0x51d4f1c1315afd9591b2d091d6f0f95058c4e97317510f558b2dd65d4ac9cd5254444951935c045da24cca5350c04df73d1f2465ff70ff294a4f7145,
0x141e156eb8691ce69d58889781c4f5d59a090dcb2e30c93d881597cc18cdefc5e65d009bcd23e16c50287540cca3adf2d9adf5c3dcf149a66fc34166849343d8e3dc6,
0x75ca59f91343d6013f55150d37e54b7869295e3a8cd7e292f94872cb4c4da030432215f027e5b99cba350e0d2d15cf305476b2886d742f08b829bd12049e8b222c5,
0x5252947b08e6651f4f75b083dce58481ef4822aa326a690f22e4270aaa4370d5af36e8fa793299e111def8a19109990d4e0f4244545b4c21015a6d4b90cc64b55ad5649f5fe186,
0x1be4210ba548ae485d2b9bcddae3e2fb72250e45714a655932a09d4a259175151caba112b95d3e3713fb7eaebaf71874c69f364910b93448353e851913db7824bb3b6fb92306,
0x63294331a4e68255a6adcdc7b7c5af194d1a87903a208ba291188d1a3ac6a8ff19a0a8920e90a3544182436038a0a6c8a5b3b3283246f84cdd164fe584,
0x5266e2ab24c6b1667c9bde2494c1753154874e0b7a445d19a1949c8b9b4ebba92319a740a6f5eee9f43dad638d53908c84,
0x504d4ddcad0fc11c72416c411faccaba1763c39d2414de8891c08ff5566495819a919c93285b8b726e6722cb33d83]
  | 18 => [
0x1a710780c7c6a722d8114911a3e64843a6a7655952b67733b731d49632ca1ff15aa4e89279629469572352c0d20ff37796bc4f36af04,
0x73e76f565b54a8a0c80b63c3a217b323190b571855bce49e78f447d44ecc5dd0661062dc488363134505722a2ce5a972d2c828e8cdf6c5c940952935505,
0x6124654c3e7a762104f26890c1f1140a4d1a9c983]
  | 19 => [
0x76d3957592fa530c2087e382]
  | 20 => [
0x1c1]
  | 21 => [
0x1b214045a4ce649ca8c3014729cf40bfbd99fd14a2a155abcef5128ded569132e51ab0aada9b2e62092f49356e0cd831e2209088644d3a84,
0x49727b3896549e93d531099e2474f0f34cb93a8a6758538e8c84742cb6269dd4304efbcd68ad6fa54c89ac7a40d54b08b0fd24b9a282534d21293e1705,
0x1c793d9f157a4cf0d27170a7be74dd3df36db4d5c404fd34d20913ef123fad05214f1c2de892485c35b034a563348b08c4991545452116d804a20f21505,
0x1defcf8fd010655b084e9174c62add3d1281495f56e3daa3c992abe63c58b269408f27336b4bb087af360911484c5598f1ac524554301492273144,
0x57cae4d732cc96615845f2ec9de2b76888f89d6404eeebfe3d06873d95884810545b06136adb1d47bf6d44752c42b13e906929b2151267d05c459b4a84ed70ee57ad106,
0x6a55e1a9415b3f25c2f63cb41d3c8679ead4d132c1a02142c5d9034ac5187371dcb76c9d0487d4273be648dedb18af40e2b2cb120b42313c4347a547b13bf9fce4a20a4a46,
0x57d030f16b4184ebdd0d4875d616141035f3597cfd64994777667d07cc8cfdae08dc72916fa9698a40bbc236cfc8a4020aedfa4152ad0395be113f9c5,
0x192acc9ed4212d233bee7ab022cc422432edc74dad7f2de44dce1389545524245c917c92a5aab2ead9c09e8585645484add5253e555370c9f9d0d85bc5,
0x1db8937adfc7a9ca144aa05bb217bd641bfa1bcd567d761b165514814391352123ac262823921152699f65cc4bcc968c56308420d0391ae744,
0x156509a432442734fbcc26e7a32d895d6c7c2298223d02ae08aa5f5a34848b2c51464ea2e8a94a89dab5b83959d2ca2280afebd16644b6de08ae63c9045,
0x12275896b38da87a6a556e9b6fa540e32806ad49647e4c8a75d25694ad16b8f2c26dc8466d983a54f8a6d00463cabb1cae54a86ca239a07b2d9074d5c81235bb663cd246,
0x14272d31cb4f93bfb5154544e053c82c640bcf658651e421bbb6f5d12473934caae8a9e0d4104c1e24638eb7eb0841afac7db248910b5ba5b9b7bfde6d653b23dfde5efd0640ed47,
0x5715cd4552319d294a25b530ad4ef07a70d19d13562b2ec1fb16acb119fd42b5e172548a0ce33f4b70fdd1fa2ce6d12cce9e7f22bf0ea366f758f0feb0d6e57bb7381ea43b9f907,
0x497e8b41b102a9d06d74717084b7224a7c2ef259524883bc88c210add11a21be77bbccdd8dcc3635ce28b5fcb61a4b482317dbaec2e985acb6b474784244c8d8522e756d0921edf46,
0x51e94e3feae4d6b924452d191502710fb7dc5fd3f33282c42788567f289a42c3c2e3145bfd7f0d090cd8574761c97904d282466ff640095920d2e1b7bdb4a56aeaf9a4f09a06,
0x143ea92b595e4361463c367d52652c9122020dbdbab9512d8c29c85968d55b1dc840d34921e4a4ac4b818238431d47c921c3,
0x7164acb494291327fc36de80868b2c8b88f18e5a5e13032c147c1930a4d4c13078d0d4c550e042a555969887873f53c69bf7592e1fc83,
0x1ec18c91420e9fc5720cd46161ab8e668c450dd3416a550ca732b568efd105797c52fd2ab120d21476c494a403,
0x1d108f959490949b997422f56ba6d809b9b422a06253051c9f6d3d989bebe94aa6f33af6652abc35a0592ed3f5c03,
0x1e507940d58ea90c11dfc651343aba42331182d12771690cc32cae968c2c4d35c73d084c2b5f3ce1151d6ff6947d455d3f5c83,
0x7111cefa122bd49a149c6ddcdc4eede7426c55c2a3f09dcff14ea1452bed291428f53e248d6f51290427baf8a7af523a0d6a815c932ed2e3a314083a952d6d45dbb52c6,
0x7f50e91e326895eb4ada021a7986ea10e2646ad15ee8e0a1383a522c15161e826102aa979854a642b51cac65c21d9b30ca0ecd2fb06886731f9fac30adf0c5,
0x523bad42c5539edd0c2087e4f2641f36a3012e85d21d132fbb1aa9b794e46855060118bcec427f2231aa77a589673e53503670af7c4922a965658dea7b8a0c75ab2886,
0x1ce9afbc31bb29a6f28d480c251cf193f5d737f55b18945608b524754b6153c3c258d348cf96b415db35bd2318d230999892c69f28c838ede33fc5,
0x709e39951335dd05015e4abf4ac95f23a1870a3af7be56b0572ef17a1c5e5090be43ebdb7e4f4a9d194eb42cb4ccc354cd5588ed41511649c5,
0x7978b565ef732851ae45992ce5d5faf143d4be034e6cb94c744411e8087ab5aa59bf8442124538b7857ac20a8e2eee85ca09a4a21b384,
0x1938e1b25c2702b27b27842333239170fb93e5028420697307a42d4b888f302f61a5c8e66482a0735098ea214f96b10091977cc41a6a289b565a33b087e694ae85245,
0x1dbc4340d64ae8aa88aa5cfe08e9c9531957add2c9dd9c75e5550d31508907c613609cc1072d89f4f4cf5a1d8a71c97c6b997439f3f2988cd9085,
0x1c345a1f0f34954c9a2d80f7d9b8f88a08b1f493c4a6e5455a49493d27099ac3e2dd1d8c6562a4948e1dc21322ad3484fc5d8242cdcaa97b7fb44,
0x1478f0e7dccd419556d190d7efc1832e6dfcbaf21e895aa18c689bcb2982a25714a1dcc9d84524e31029584c262682323c48285c6e6e538f8b884,
0x15d356a6abb198693ef6c3e79294e292a23a38722f489e3292513318caff5cfbf22f4bcbcba23147049ec0c28b2a21f396695995f8715c4,
0x1ce9516eea1524cabd35f1530fb11f546bed3ea056994cc8441e22c0988daa75e2a5a916f23bdad4dfbcefaf9d408542161a5f6c4,
0x1a3baa493e462882c344cd217019650ca231475688cc546c9820522008887ed7b536e24d13363a1409ecba50bc61f53372b260ada094a19026088877c73c26ec5,
0x1e6bd4444cee2717fe4c32c636c506256bcfeed9f7e3c697895b0a6fe6722abfcbeeb187f4864d70cfb2910d4d31051e024b9a28997d495190824c2254db0d5946,
0x1e1b2d45926395e1b12166d73731381d8cd155d8c4bc85bce63584c7f412763d3b3c4e27591409265da3716c52a7087856a49e58529d8452b49f811f376d0e05,
0x54d4b19a3dd09498a89f81c24a29629ec5d11b9f0e7adab2fad263d76a5d96f44ca462ab0fe301b748d3d7276c1c97b727f05b0d3fb57a364643bd75e909b7246,
0x73db5c71d258e28a09649e69a55046d84365885c824ae545c21b27553b3d675f3d1f1d237f2d7aac0c15ec0526035cb4624936a47a08522c835b61312185,
0x6aaa33d0d492e5b2c49247949aaadf366cf71056eba67bf792dcffe508b2f93f846d4c6356c57483,
0x1f9c4bb235f8d4b152a26b4ac1363d483c90832c59734f196a11a760455fa623648dea42a333ae6e6eb383,
0x744481ca89611c0e24c84d33a030d4216859933ca120e025c49690730371a9660a56dbea8a79a6fb6422e8bc4bd182,
0x1918edade20fe672fae610fd48bb28520b8da6f2ecb9b1cd73542dc1d151acfc41ecc50ff4193642ce7e294e11ba688cc20d0bc449dd90a90c4c3c5225111305,
0x774d5824d3b26fcde6053caca24c55a458474b4bccb10b670db583372aa644ba918e659f0b71930564947dc25359862e938b4760950b8a0a9c52399121f8b945,
0x1e1972a10151d3211c6328401195055c5b523df898d5531f6a5ec56b557966e6ed76c85f44da54f30a257a6ec5c23c86718dcb41c9aaffd7b032b2d85,
0x1c92f3330955584b131b99e23da35b110217d27a8103ad39bbe645f3fa55e9a41e1df6436fab56b0c8dc5be0b99755e92d9b3e6d168c51774fb2e625835de6edb65e7db84046,
0x1497a945a8ea463ae9144d14b91b85bc53106ddf4d55a3eecb2756a24956b65a13c57aa773153bee4630f43292054d69d2c5d4b7423b11ec55e12d87854728aeb526b8d244a3007,
0x7261d75672975575de025a9934a2e6b146d14e65f0b55f28708a9faa6cfa6d968305c963a4cea0b475cb64a2a173f91c163b452d46a04acf4390c5622541bce442aca886,
0x54a686b66d16024a8d7e2026496c61544adf832426313b508d922656da1ea12a0de9942bd5e7a82d247831184a9ff4b5f8e9532ecc04,
0x154b722ff9130e9ccbe7120e2e66a4659ce51c7f2f2046aff75ba3c97e41548a9ad3283111f27a1410a799e7c896265642c6884,
0x566ea0308871f573b986a59fe37c725318be8d44cb0f7c7c422ae246cb69f259546e4d9c2c4d94d796ffe30852aaabb8aa5fce2c5aa84,
0x1452930a84d4f6c9ea21a13075929cf0383c71510a7eb5d488f536fd99d748bc9e1b3392e93b9d658ad962b0255895e2f3f4b4ee271363727f71a92cabd7ca1e7e6a546,
0x1d66cd4e022d57ee3554c6c10722e5822e791156e39f612aaa66bf1d329eaa6c2319c5cc62396b2a91f16c8fd825189a08e65e6a116c8fca09882c59c5,
0x52e1504b5254c1bf0eec75f1949727ca62572e8f0a7bbb1d32d61991fdc3d814735f4b966c77e16beaa041d27ea1ad13e82fad0116fd05,
0x797d48008453b4105e53986af4645d35a15a6e2d5aea2f857c3a8bb48ce956c73f33e5a850f7d2e2194e09769bc4ed3ca4c4,
0x1c0ddc6a4b7997c5815f4bc360bfd925226495191c4bf728c6cc53d34fa065c6f52ceadd8a29e809e8ae6b208b1dcb087e6022e6b60ae49698317185,
0x71d06bcd935a5bf0e1a6d8ad4e9309628f2cc5f26f8ec25449d562d6b20832617f488bc1e75731674f4485f09261b55bcf64375d6119320f1fad0be80442005,
0x72a095752b524742640873af45441a4ca519069d41b97a35ef5593081abe4c89e24c59b431d5268ad5e328c1350f2d8a44e634d304,
0x1c914433190fa80a253a0f2bfad32d80959d423cad7ccba8954843d218cb42557cab0fde477a010d462fc94359e665d1c59b06a105b44,
0x6f47d7cecd8f1f157ae41d95743c1667c2c49b4b67ddba4d4e58b5536561766bf1ceebb489368cdde45ad5095a9b5905dcf6f959193ad4e9d2c5,
0x59ee490c24c4c11a1260918939806698946b68dc996140c2c35f118f8f0f4d4fdbf6a50489d3c523d0f5991193db21f56920966ffe9f3a4baa9ec8c685205,
0x552a6454a45a5a8a9357355f4cdf96dfb7e3caaf59e1a0ab44d58e9be8a64a67808c4558c728d028a544251d15c4046a779cb89a2d52ee213adc99a2bf9971546,
0x1c942a2d4be9d46f6538bf554510509b56ec94a6b10b8fbba8d4d43e2dfe402430e898b4c5c04b9639e475642d1c3,
0x6f3526397da4c78d617f9134d21775617681030316542a58ca5d5a9e33b8c496cc1,
0x1cfe0f3331566364354f0182784ca8a6c185198be3246892c114a7d999132395577d604ec9ecb2a644202,
0x7ea1c812638d57e057214b106c06710f4905448804557621c3e42d947066270e0a226733772b3c071ac571d44718fa4252aae165f3701cb98c2147b169a372a60d61ae2a05,
0x58de398eec73687104dd43a020e4ee814327ea2a53d995665f56ffb9172b2a4825cb51179c6e5f226c3d6ea6b99d7b7107c501e3f51dd2879ea27ed292ec97c4ec9cb3497586,
0x1e9ab9d56d65a65211d4df651ac6aa7f95d45e7b8d4c82ef98dc595725a136c3b4772ed0acaeb762772efaa6e2c9535245415b47a495de6e5fcce81acdf5cd17441055f10f4530a907,
0x14152b10157deadaf7a14f07da1356ffce5c8d14d3963757957e4b6127d25269aeca6caacad90a2f9a4d60c94a07467db83e1f65539611e11430ce5498e405,
0x51a9266740bf15b220e1a9c2c8ad3e21e8b9d885a1cf823f683db4bf5f6cdd42bb205a47b9254d49f1bc9730b0d714cf934ab42bd16c4,
0x1438b68df5922c574cb157d04d2d162dd12598c9bd87b492088c0c24fd44dd896ccc24e664e0237a89918c4eae27e6350e96213010b93a531044,
0x74d909f924f508d4c89fd6c490866d522d509d861fd208e14e9d244f0cf3e60bc3591247c831cd147a88d34b1e543,
0x1474966d58ac2e1641482d13215476b61f10c338b50f3c98b1a626c76d8bca60652a3a5ad995ed0bde38c4ed3c5abcfe768615430a4d3d84,
0x5792ab42e091125134637d1523febd7f2bc4c4e4a3e16eb8e33a4893f4841c90306332df69a5278c19c2fb3011fb77f4af7939290c4,
0x55e2236acaae29c1740892e911097720aa6b9520de7dfa1af4c2242c8266531ebeaa69de3067e8c12c82474145c1224d37b238e9a9bb84,
0x719634a94e5063ea420205d4d4a8ff4a6da9f61add76453652914d9ed2b64c3eb5cb2e30c275122424926272343968c3,
0x6a42516a286118b6d8d8877a445c634cee39ffdc932a4cbe7ffb3b84e179db7bc421d9567853355dac6d945fa7b6944,
0x19542c82a9b0d288a48a2e34f05155f0494bf1db412116c80d3b2589ddf422bdcce322015b4d946c8d495b562fa6d4594814fb76d2a56554f7e1805,
0x1d52645eef0d21264d95f5348fd56c1950a557bf5b3d7161ca8f9fe304e12c2661c1c02586560204ff8b819f709e84643,
0x592a16958b055d3a12c62f89011dcfac4c7089b73a2a0cc46b8c62b812b88d31d041cc512a389973724d19e1127a26ced6c2ab66978a075e196c4,
0x6ef8d3c68ebd57a2e254d194fc65ae2154d1328a0d70bfc6a5559867635d62e76010fb3a7752a2a7d7cd62c3a6741f9054a1c1cd2115b9fdefbfd713d8eef346,
0x142449e691293f9e55b6f573db7be5dae3b75d2b2c28d77da8911e7dec147ce21222b4b9f07ffd2b8d3c7c155c5025d08bdb1b1c53c82552145,
0x4904620cc855216cb452ebe68d9b0959d8c4e2342de206083a52bf322c9b2abf0eec38b1234196f9f623cf9ce4525a4a2f6bac8d599059e984,
0x14a4cc54eadd3a7c69fb3509be54b3314f6d156f5ef21d9256b75bbd696b953c707316ac9736554c45aad6d0d45435e7017b5d490d6536789685,
0x14eae95c2a9360a23c5b5f8fc8d0ab5965f8962f57bccbf0a0c2ad72a46424d8beb97adc3ab0aeb55623c3a6fbd7e4be7a90d77fa9c4,
0x6349523094a119e3f4f635b5f893117e8962053956a54fa089994e15da312c5c4c5cb8891591242cb29c0bd0a6ce959d5545e844,
0x7eac5d753151772d4da2685218dc4e08c613cc447eac915172365ebd8b01,
0x1a62c1680e130d0383a00829f0283a68604399ee7b9f9d9e556823769c4ffff93ffffe4c1,
0x1efc8902090b93d59b21418de23d962ba294565d2a1a2845e9c542bcdc14ecfc8817eea6ebaa0913d4a79b029bb48fbce65d7d504,
0x49041d29f19ff18f3fafb3d79595c592dcad24b32c8f23d0cbbf1264e766720bc19c9775a9a90889726522a0589b84883,
0x1d7793e23b7e281047fd8a14348a8d6a77eea3c56ad2aec895747127ca144b502954bef94f8b5a752a15e6a9136654d954c4,
0x5954592517492c52c2d453043d75935d4c34555555cecebacaaa8bacacbbacbabdbb888c4b518f483,
0x54a4a71168bb0b41024bd613709de55a4e36bd6365eda30bca9813dd46f4212717db0a39d901072a0cc2,
0x1dcf77f3bb0a309849a8cc3a4a35a85510b759956bc7762b8e850abd1d0810c14f43f651fed47690ffce47b7f83,
0x1c2abf127c67a2a77b65f22b0c2ec8688182d851beae56be6bc86c91127496d20e4b7cff0433e15ab58eac3,
0x51edb889cd289ba9abe1ec873e5318c4122888190c0a1a25548304c52168d27e658d8b112e8ae14b9f6f282fe334994d31d24913497a9a38e04,
0x1c5e9a9ec52a4ba7c1c4ca70edd1231255d4c24259749a93e783809fab2e7e131485f41b2fa563178043b928910ec98e4960127f48d90a902184,
0x7d144b60a35aa4cab6e97f55e45fbd3475cb54756f4f8742ade5598c97bbd24840d89c88404c45963d5b30ecd30557b6cf7b462dd884,
0x7c4cc71a527491252137f52c1268da2c3041e75a147a58ed39193956bd7abfedd3befa193beb4df782caaa950b7ef7e60f61be5e85,
0x7a8762258994a28c709035ead676676011342ac91dbec3950a12468c9a7423cdfc395368b2cdebd527206acfab54f4485fcdd8d28097a04,
0x141d0ccc9c6c4d3578c79d0d19278afad1ced6c38d5b6cbf15536ebff46dd1d1d09123a92fcc10d1505224eaea70c24542e7fa92526dd3f5ce05,
0x1d2a3d39ad069048ead5cae54aad2d770f2516f43efc66150f8f0597cae29709c5dfbe095d5c53e8a86a955e0486495d531425c757233945c5f21a4d0b4d2f510f206,
0x76ff6d671bc1e6dff37b91df871ef10beb7b3e759df72f89e2ebf9f9be884c7249d1e14e785fbe2fba7f36bbf5ba188bbe4fafded76d7a308f276ab92f8f4df6511aceaf27a4cccbc8,
0x7c1c4d35b7799ac56179ca4504f4ad919d0edf8c81f73cae469ba2827b1bbd8eda1b48d46fa5d8d81f3a21a7de6bbb735d06f74d0bef6bf5fb6e941f85cd81f9789a2ec796952efbf208,
0x78dc2d2ebfe7a2a2757ed62dde23ed8ecc220beee335bccf6bbfba9f169f5d66d163f59a8b5fbba5a1f169355139079baf4b8be7b83e3405becdd739c83118597f7bbda72bafd9f4e0c8,
0x79b6bb0f0b4b78b756e0b06a6e2f2999c1d8eb98095e5e1f77dfe476d6f8aebb1768d36d3815db7673c570ca5338387e37fba1bcb8f976560d557ffb8decc97bd9ecae332782c76948,
0x1858ada53ae3d7ea4536513547675e18710b0cae411faafdf940b155e1f79cb6245629cc7a497fd151b7da62ff615219d496c529bdc366c8b683daf95f81c866312bd4fe306,
0x54b1c6559f2213678c9bf7d3d690e6afc5044f56a8ccbf52d2291f9da998622c9afd348bdd8460f25838345252b1c1c54c8a475a51dc277017480d6c51a85,
0x15441fb15173b6f4c5ac6545c87054f1cf9b7c2d0cdef66541d3d545d0f314ed31b4f2b4a68faf7632edb10d0d7d671f7212073567351f4a2d753f05,
0x1d50c39f26821e55d93363365de620eecfa50e3471cbb35efddb1169c1b738b645d5b3c4452b5010c8f9352a584ad2853ec852c40cae609144,
0x70a855af1695f863b1760aad5eb7841c3b41878ad06353a2a9749070e7ceb7160dda75e95da086bf230b2a9d2a17e8cebb26859af16b48a04,
0x72bd0fdb7db72cf7e7742dd0d23d415759e7b4adbceb4fbae744140fbdef9fbddf7ee5ffae7b42ae743f7febff7fc67f72e7bf85,
0x7f93ff93b1524c9211355533e4fed1308258268d24ac9d1060c951d23c41,
0x1ff93ffffe4ffffffff911113b3fff924fffe4c1,
0x75444d7544d5135d51135d513544d513fdf16b584d4d6133ffffc1,
0x5557cc54b37708a3757f491744384444ffe4eab7ab3ffd13edf01,
0x7ff1193f2d28423a508423a7252989db294e659b608236db6db5fb5f2f4ffc2,
0x1dcd740831c3852db223d87c47812d31e6451bc8855b26027aa8c464354698549db6db4fefdae47fc2,
0x737b6f38be7148e37bb5796e7259ce31bce356d5f7bce311e6b5a9471dcc7d9e5d1a2c6b9cf5628faa04,
0x1fffee47fed0e4393ffffffc8412dfc513ad4d14711f4710410fffc43504bfffb7d2fffe9d483,
0x1adaaa43eb2ed0bd9daaffcbdcccccc9dddbdcaddb9ca42bf6f7332efa72b3d0410503,
0x190810db1fe4647c8a8c9fffffe47ff54a3fff23ffea1191ffc8c8f91e202,
0x52411aab3f08d586c725f7f6a47daba9042746d6a9bf9268935959ea67b27f92498b02,
0x14e52b231d595a569ca4fe435fe97f48ff5f7947b8d88ec4310f9248f779c2d29ba575602,
0x7ed95ea11f6cac8ffe89423d423fa847f91916a6aa6525190add2b4a149c85ac2,
0x1deb9f42af09d07d0fd0fbbff72883a8507107fa8907fffffbddffbbfafb0850690a1f214293f9e7d0f926d1dea804,
0x1438f7bdede3dc45ff777ef779ece3883e879bea1ef39fe7bbbeef7a45bf6fd7fa6ff907907bbdea3ef38844,
0x7f8d261c8c8df302754a312ec48fdb546fb5ef7bde67f7d20de50a0eebbddef1fdf77943ddeffcdf756f7b94ef44,
0x1cb3151657e564f5df0d1524557593d16c555e575b16e8d33557d33d71c6271448b3c33cc0894cb1c2f1722d9871483,
0x738eef16d06fbaef759f6bbb43ce6fb5d7bbfee7deef37de735cf4bbddfb3de6fe8fbaeefc8710e4be884,
0x1decf3d431f3b5d735f555f257b1726d56db5e22882d1a4c81ce67179748152c726f8d20d3b73132880de44c94d408c5fa7cb7c86cd90d23a40a7ef2af3ac45,
0x738f45ccacfc459c9bb1337210d6f0d6577060f29c9f08644d15fc448ce455647d35856c7c0c1ced0f3bd14120f77270f4753468a75f01772a0d7d1970c5,
0x1e9b7973f7bfe293ca6505d927f10fd2ba99388e4121fb7df281f3fd0a84f281fc84efd27207f5240fcfd5505d10bfbea0519f90dea5fb427641cef9d50d286,
0x18dc7e68efcd058bbffffffaf797eaad0be8ef1b7eeee7ed05eefa5367be3b32a339a0f7e3f5b7eea42a11088eec854f70ea96fc83f093dff77edf9e46,
0x1bb9365fcd9b565dd9b8f0d9d746ef3a746cd7a78e8d59f564d30f9e68bc36dcdd23766d93286df1cada0b8f4dfb3d75cfa34e0e52376af9106,
0x77e5c7bb764b7ab46ecfcb16fe9b7268cbbf36de382be9e9a35e9ef931ebd3d3470dd93777d96756dc7875edd3b3765d5a3ce5e1cf7e8d7b86,
0x7861cfab7f4c5bf66ce79b1eef5c72ebd7a78e5d587271b3bb5eed7933f3d7c766be3a706adda3662b787674c19b96ce1a38e1ddc7be9cfbc6,
0x65ae62f5a9f655dcd4ee266deed149179111a121b3fe2d51dbd2df45bc74eed244554afde697cf875ee50e6b9a7867f5baf6aabe541d76afb9e3d7746,
0x1f9249755d608a486096495994db5963185d5885ebcf929313319985af69b85401,
0x711577714923776b7a63e398f095f31531316c54d511111153e493e44c1,
0x7ff93fff93fffffe4fffff93ffffe493ffa81,
0x64fa5feab7fffe4eab7ab3fffab3f93f93f93c1,
0x793fffe4fe493ffffe4fe4e4924ff93fff93e4c1,
0x1ceaa224f93a5fe4fe4e4fe493e4ffe4fffffffc1,
0x1e4ffe4e4fe4ff924fe4e4ffe4fffa5ff93ffa81,
0x15449553544d5135fe4ffe4fffffe4ffe4eaaaaa3fc1,
0x1912a6c89b6dbf9cdf88590b885fe58d929b24cc89a426c80,
0x1ffffffac97c66db644c899136c89b644d9136d80,
0x7fffffffffffffffc0,
0x7a0c2910a79a3970e28a19649a0911a963759e7429182830a38d091a79e333ffffff924eaa81,
0x19a38f7379ee8ab5cade3ae289d728fb7e5aa8ebc9a5e535d45ce639bd5f7abf75ccef52d733ce6f3cd404,
0x72acef0bcab39c614aca3046e7a48ef7bde72bced6bd10ce31b5e93851121b1acfcef5e855eb608602,
0x50a4a3a7cc9eadbc8db6dcc24d9256c89e3185ad5bcab2bd2739ca57a5ed58d2b654417b590c242,
0x51f22a11fff91f23e47fffc8d93f2364fd93725313d4a421084211f2bec9942,
0x75f7ebef9f22a327e47c8a84692492421bdfffff91fdf95fffffc8f82,
0x75fb6d6a36db6befda7fb6d3235fb4c8bf6d7da8d3fdb6d7df82,
0x1fb69fcf6a76bf6db6da7fb6db6d7dfb6dafdb591353649245e82,
0x51508c8f91fcff6db6bf6db6d7e9ec4d91562ad4dfb6db6bf6b5142,
0x14a27085b3316ccc597537cf7dc4cf313c8d55b3c211323133a23118d7501,
0x189e9f3d5276bd7aa727eb66c2ffb13f2efaad957d56cabea91916a745a02,
0x1fb69febf6db6db6db6b11f5fb5a8dafdb6d6a2fd32322a2a6a5182,
0x769e23dfafd7ebf6db5f3236bf5a8db6d3fdafdad45f3236b5142,
0x76d7edb5fb6d7eda644c89adabdb6db6d7eb11f4c8db5a8db6d82,
0x6fd7ebf5fb6db6bf6db6bf5a8d7edb5fafdb5fad46db6db6bc2,
0x7ffffffff93fffa5fffffffed524f89f354931101,
0x7edb6b513236dafbf5fb6db6d7ebf6db6d6db6db6db6cd6db42,
0x193ffa5fffe493ff9244ff93ff93913aa982535d7b01,
0x1e4fe4fffe4fffe4924ff93fff924fe4fff93fc1,
0x6c59c8808916283030a68229204792040419e0478b8d513fa5eaa89fffe9793f93c1,
0x793ffffffe4ed7ffe4fe491148f084c54ffe4a55e421441,
0x53fffff93fff924fffe4ff93f93fe4fff93f901,
0x7e4ffff93fffffeab7aad924fe9793f9393ff81,
0x1ffe4fe4e97aaa98ffe4fe4fe4fe4ffffe4fe4c1,
0x7ffff93f93fff93e4ffff93f93ff93f93fffc1,
0x53ffe4fe97fffffffe4fffff9393eacffff901,
0x1e4fe4ffe4ffe4fffe493e4ff93f924924fe4ff81,
0x1ff93ffe4ff93ffaadffff93ab3aadfffe97901,
0x64f924ff93fffffe4ffffffffffe97ff924fc1,
0x57ffffeab7aadfffeacffe4e4fe4fffe4fffc1,
0x1eaaaaa3ff93ff93f93924ff93ff9393ffff9281,
0x1fff93ffe4ff93f93f93ff93f93fe4f93f93f901,
0x1e4ff93fffffffe493ffe4f93e4ffffffe4e4c1,
0x793fff93ffffe4ff93e4f924fff93ff9393ffc1,
0x1e4fffe4fa5fffff93f93ff93ffe4ff924f924c1,
0x14fffe4ffff924fffffe4fe4ffe97f93f93ffc1,
0x1a8ffff93fe4e4fe4e4feace4ffe4fffff93ff81,
0x1f17f8bfc5fcc2fa2fc42ff176724bfc0,
0x14924924bfc5ffc85f885f45fe2ff50bc0,
0x1fe4ffe4ffffffffe4ffff93f93fff93fff901,
0x7ffffffffd2492ec4b924b925cb80,
0x7fffffffffffffffc0,
0x7fffffffffffffffc0,
0x7fffffffffffffffc0,
0x7fffffffffffffffc0,
0x72492492c8bb1249724924925cb22e5ffffc0,
0x65eaaa63ffffaaaaaaaaa51ffffffffffff81,
0x1fffffffffffffae4924940,
0x7fffffffffffffffc0,
0x7fffffffffffffffc0,
0x7fffffffffffffffc0,
0x7fffffffffffffffc0,
0x7fffffffffffffffc0,
0x7fffffffffffffffc0,
0x7fffffffffffffffc0,
0x7fffffffffffffffc0,
0x7fffffffffffffffc0,
0x7fffffffffffffffc0,
0x7fffffffffffffffc0,
0x7fffffffffffffffc0,
0x7fffffffffffffffc0,
0x7fffffffffffffffc0,
0x7fffffffffffffffc0,
0x7fffffffffffffffc0,
0x7fffffffffffffffc0,
0x7fffffffffffffffc0,
0x7fffffffffffffffc0,
0x7fffffffffffffffc0,
0x7fffffffffffffffc0,
0x7fffffffffffffffc0,
0x7fffffffffffffffc0,
0x7fffffffffffffffc0,
0x7fffffffffffffffc0,
0x7fffffffffffffffc0,
0x7fffffffffffffffc0,
0x7fffffffffffffffc0,
0x7fffffffffffffffc0,
0x7fffffffffffffffc0,
0x7fffffffffffffffc0,
0x7fffffffffffffffc0,
0x7fffffffffffffffc0,
0x7fffffffffffffffc0,
0x7fffffffffffffffc0,
0x7fffffffe96493e493fffffffffa5e9792aa81,
0x35df885cb925ddcb924b92e4977725c924925c80]
  | _ => []

end SyncHints


namespace SyncHints
open SyncCross SyncEnum

def unpackAux (k : ℕ) : ℕ → ℕ → List ℕ
  | 0, _ => []
  | n+1, w =>
    if w ≤ 1 then []
    else
      let u := w >>> k
      let h := Nat.log2 (u ^^^ (u-1))
      let q := (u >>> (h+1)) % 2^h + 2^h - 1
      let v := w % 2^k + q * 2^k
      v :: unpackAux k n (u >>> (2*h+1))

def unpackWords (w : List ℕ) : List ℕ :=
  w.flatMap fun a => unpackAux (a%64) 64 (a/64)

def sums (a : ℕ) : List ℕ → List ℕ
  | [] => []
  | d::ds => let v := a+d; v :: sums v ds

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def markBlocks : List (List ℕ) := eval% SyncStage.chunks 256 128 (sums 0 (unpackWords landmarkWords))

def landmarks : List ℕ := markBlocks.flatten

inductive Tree where
  | leaf (v : ℕ)
  | branch (l r : Tree)

def buildIndex : ℕ → List ℕ → Tree × List ℕ
  | 0, [] => (.leaf 0, [])
  | 0, x::xs => (.leaf x, xs)
  | h+1, xs =>
    let (l,ys) := buildIndex h xs
    let (r,zs) := buildIndex h ys
    (.branch l r, zs)

def lookup : ℕ → Tree → ℕ → ℕ
  | _, .leaf v, _ => v
  | 0, .branch _ _, _ => 0
  | k+1, .branch l r, i => lookup k (if i.testBit k then r else l) i

def advance (x : ℕ) : List ℕ → ℕ → List ℕ × ℕ
  | [], i => ([], i)
  | y::ys, i => if y ≤ x then advance x ys (i+1) else (y::ys,i)

def earlyStop (x : ℕ) : ℕ := min cut (2 ^ (Nat.log2 (2*x+1)))

def makeJobs (idx : Tree) :
    List ℕ → List ℕ → List ℕ → ℕ → List (ℕ × ℕ)
  | [], _, _, _ => []
  | x::xs, hs, ys, i =>
    if x < cut then
      (R 19 + x, R 19 + earlyStop x) :: makeJobs idx xs hs ys i
    else
      let p := advance x ys i
      let y := lookup 15 idx (p.2 + hs.headD 0)
      (R 19 + x, R 19 + y) :: makeJobs idx xs hs.tail p.1 p.2

def sources (t : ℕ) : List ℕ :=
  if t = 21 then landmarks.dropLast
  else (entries (R (t+1)) t 0 1).mergeSort

def jobsFor (t : ℕ) : List (ℕ × ℕ) :=
  let ys := landmarks
  makeJobs (buildIndex 15 ys).1 (sources t) (unpackWords (hintWords t)) ys 0

end SyncHints

namespace SyncCert
open SyncCross SyncHints
def offsetEnd : ℕ := 1088913899389454441
def dest := R 19+offsetEnd
end SyncCert


namespace SyncGlobal

open SyncCross SyncEnum SyncHints SyncCert SyncLane OMA.S_oeis_a063108

abbrev Chain := ℕ × List ℕ

def pairs (c : Chain) : List (ℕ × ℕ) := c.2.zip c.2.tail

def valid (c : Chain) : Prop :=
  ∀ p ∈ pairs c, ∀ i < c.1,
    ∃ k, step^[k] (cell 128 i p.1) = cell 128 i p.2

def endAt (a : ℕ) : List ℕ → ℕ
  | [] => a
  | b::bs => endAt b bs

lemma last_reached {n a : ℕ} {xs : List ℕ} {i : ℕ}
    (h : valid (n,a::xs)) (hi : i<n) :
    ∃ k, step^[k] (cell 128 i a) = cell 128 i (endAt a xs) := by
  induction xs generalizing a with
  | nil => exact ⟨0,rfl⟩
  | cons b bs ih =>
    obtain ⟨k₁,h₁⟩ := h (a,b) (by simp [pairs]) i hi
    have hh : valid (n,b::bs) := by
      intro p hp j hj
      apply h p _ j hj
      exact List.mem_cons_of_mem _ hp
    obtain ⟨k₂,h₂⟩ := ih hh
    exact ⟨k₂+k₁,by rw [Function.iterate_add_apply,h₁]; exact h₂⟩

end SyncGlobal


namespace SyncWitness
open SyncLane SyncSimd SyncCross SyncHints

def digitTable : Array ℕ :=
  ((List.range 10000).map fun x =>
    (max 1 (x%10)) * (max 1 (x/10%10)) * (max 1 (x/100%10)) * (max 1 (x/1000))).toArray

def quick (tab : Array ℕ) (x : ℕ) : ℕ :=
  x + tab[x%10000]! * tab[x/10000%10000]! * tab[x/100000000%10000]! *
    tab[x/1000000000000%10000]! * tab[x/10000000000000000]!

def walk (tab : Array ℕ) (g : ℕ) : ℕ → ℕ → ℕ → ℕ × ℕ
  | 0, x, k => (x,k)
  | r+1, x, k => if g≤x then (x,k) else walk tab g r (quick tab x) (k+1)


abbrev Chain := ℕ × List ℕ
abbrev Trace := ℕ × ℕ × List ℕ

def history (tab : Array ℕ) (g : ℕ) : ℕ → ℕ → ℕ → List ℕ → Trace
  | 0, x, total, xs => (total,x,(x::xs).reverse)
  | t+1, x, total, xs =>
    if g≤x then (total,x,(x::xs).reverse)
    else
      let z := walk tab g 256 x 0
      history tab g t z.1 (total+z.2) (x::xs)

def spine (ts : List Trace) (k : ℕ) : ℕ :=
  ts.foldl (fun z r => (z <<< 128) + (r.2.2[k]?.getD r.2.1)) 0

def makeChain (ts : List Trace) : Chain :=
  let d := ts.foldl (fun m r => max m r.1) 0
  (ts.length,(List.range ((d+255)/256+1)).map (spine ts))

def makeGroup (t : ℕ) : List Chain :=
  let js := jobsFor t
  let parts := SyncStage.chunks 256 (js.length/256+1) js
  let tasks := parts.map fun part => Task.spawn fun _ => part.map fun (x,b) => history digitTable b 130 x 0 []
  let traces := tasks.flatMap Task.get
  let sorted := traces.mergeSort (fun x y => decide (x.1 ≤ y.1))
  let n := 1024
  (SyncStage.chunks n (sorted.length/n+1) sorted).map makeChain

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
def bankData : List (List Chain) := eval% (List.range 22).map makeGroup

def bank (t : ℕ) : List Chain := bankData[t]?.getD []

end SyncWitness


namespace SyncRaw

open SyncWitness SyncGlobal SyncFast SyncLane

abbrev Row := ℕ × ℕ × ℕ

def rows (t : ℕ) : List Row :=
  (bank t).flatMap fun c => (pairs c).map fun p => (c.1,p)

def allRows := (List.range 22).flatMap rows

def raw (r : Row) := fastExact r.1 8 r.2.1 r.2.2

def groups := SyncStage.chunks 8 512 allRows

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def boxes : List Row := eval% groups.map SyncStack.stack

def checkBox (i : ℕ) := raw (boxes[i]?.getD (0,0,0))

lemma chunks_join {α : Type} (m n : ℕ) (xs : List α) (hlen : xs.length ≤ n*m) :
    (SyncStage.chunks m n xs).flatten = xs := by
  induction n generalizing xs with
  | zero => have : xs=[] := List.length_eq_zero_iff.mp (by simpa using hlen); subst xs; rfl
  | succ n ih =>
    rw [SyncStage.chunks]
    split
    next h => simpa using ((List.isEmpty_iff.mp h).symm)
    next =>
      rw [List.flatten_cons, ih, List.take_append_drop]
      rw [List.length_drop]
      rw [Nat.succ_mul] at hlen
      omega

lemma allValid (hlen : allRows.length ≤ 512*8) (same : boxes = groups.map SyncStack.stack)
    (checks : ∀ i < boxes.length, checkBox i = true) :
    ∀ t ≤ 21, ∀ c ∈ bank t, valid c := by
  intro t ht c hc p hp j hj
  have h : (c.1,p) ∈ allRows := List.mem_flatMap.mpr
    ⟨t,List.mem_range.mpr (by omega),List.mem_flatMap.mpr ⟨c,hc,List.mem_map.mpr ⟨p,hp,rfl⟩⟩⟩
  have hh : (c.1,p) ∈ groups.flatten := by rwa [groups,chunks_join _ _ _ hlen]
  obtain ⟨g,hg,hp'⟩ := List.mem_flatten.mp hh
  have hb : SyncStack.stack g ∈ boxes := same ▸ List.mem_map.mpr ⟨g,hg,rfl⟩
  obtain ⟨i,hi,he⟩ := List.mem_iff_getElem.mp hb
  have hr := checks i hi
  simp only [checkBox,List.getElem?_eq_getElem hi,Option.getD_some,he,raw] at hr
  exact SyncStack.covered (d:=8) hr hp' hj

end SyncRaw


namespace SyncPtr
open SyncCross SyncEnum SyncHints SyncCert SyncLane SyncGlobal OMA.S_oeis_a063108

abbrev Triple := ℕ × ℕ × ℕ

def slot (w x i : ℕ) := (x >>> (w*i)) % 2^w

lemma slot_eq (w x i : ℕ) : slot w x i = cell w i x := by
  simp [slot,cell,Nat.shiftRight_eq_div_pow]

def summaries (cs : List Chain) : List Triple :=
  cs.map fun c =>
    match c.2 with
    | [] => (0,0,0)
    | a::xs => (c.1,a,endAt a xs)

lemma summary_reach {cs : List Chain} (h : ∀ c ∈ cs, valid c)
    {v : Triple} (hv : v ∈ summaries cs) {i : ℕ} (hi : i<v.1) :
    ∃ k, step^[k] (slot 128 v.2.1 i) = slot 128 v.2.2 i := by
  obtain ⟨⟨n,zs⟩,hc,rfl⟩ := List.mem_map.mp hv
  cases zs with
  | nil => contradiction
  | cons a xs =>
    rw [slot_eq,slot_eq]
    exact last_reached (h _ hc) hi

def packList (w : ℕ) (xs : List ℕ) := xs.foldr (fun x a => x + (a <<< w)) 0

def split512 (xs : List ℕ) := SyncStage.chunks 512 (xs.length/512+1) xs

def buildMarks (xs : List ℕ) :=
  (SyncStage.chunks 256 (xs.length/256+1) xs).map (packList 64)

def markAt (ms : List ℕ) (i : ℕ) := slot 64 (ms[i/256]?.getD 0) (i%256)

def markVals (w : ℕ) := ((List.range 256).map (slot 64 w)).filter (· != 0)

def markPass (ms : List ℕ) (j : ℕ) :=
  markVals (ms[j]?.getD 0) == (landmarks.drop (256*j)).take 256

lemma markAt_mem {ms : List ℕ} (hm : ∀ j < ms.length, markPass ms j = true)
    {i : ℕ} (hn : markAt ms i ≠ 0) : markAt ms i ∈ landmarks := by
  have hj : i/256 < ms.length := by
    by_contra! hh
    simp [markAt,List.getElem?_eq_none hh,slot] at hn
  have hw := hm _ hj
  simp only [markPass,beq_iff_eq] at hw
  have h : markAt ms i ∈ markVals (ms[i/256]?.getD 0) :=
    List.mem_filter.mpr ⟨List.mem_map.mpr ⟨i%256,List.mem_range.mpr (Nat.mod_lt _ (by decide)),rfl⟩,by simpa using hn⟩
  rw [hw] at h
  exact List.drop_subset _ _ (List.take_subset _ _ h)

def original (t : ℕ) : List ℕ :=
  if t=21 then landmarks.dropLast else entries (R (t+1)) t 0 1

def one (vs : List Triple) (ms : List ℕ) (x code : ℕ) : Bool :=
  let lane := code%65536
  let cid := (code/65536)%65536
  let y := markAt ms (code / 4294967296)
  match vs[cid]? with
  | none => false
  | some v =>
    decide (lane<v.1) && (slot 128 v.2.1 lane == R 19+x) &&
      (slot 128 v.2.2 lane == R 19+y) && decide (x<y) && decide (y≤offsetEnd)

def progress (x : ℕ) := ∃ y ∈ landmarks, x<y ∧ y≤offsetEnd ∧
      ∃ i, step^[i] (R 19+x) = R 19+y

lemma one_sound {cs : List Chain} {ms : List ℕ} {x code : ℕ}
    (hc : ∀ c ∈ cs, valid c) (hm : ∀ j < ms.length, markPass ms j = true)
    (h : one (summaries cs) ms x code = true) : progress x := by
  simp only [one] at h
  split at h
  next => contradiction
  next v hv =>
    simp only [Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at h
    have hh := summary_reach hc (List.mem_of_getElem? hv) h.1.1.1.1
    rw [h.1.1.1.2,h.1.1.2] at hh
    exact ⟨_,markAt_mem hm (by have := h.1.2; omega), h.1.2,h.2,hh⟩

def verify (vs : List Triple) (ms : List ℕ) : List ℕ → ℕ → Bool
  | [], _ => true
  | x::xs,z => one vs ms x (z%2^48) && verify vs ms xs (z >>> 48)

lemma verify_sound {cs : List Chain} {ms xs : List ℕ} {z : ℕ}
    (hc : ∀ c ∈ cs, valid c) (hm : ∀ j < ms.length, markPass ms j = true)
    (h : verify (summaries cs) ms xs z = true) {x} (hx : x∈xs) : progress x := by
  induction xs generalizing z with
  | nil => contradiction
  | cons a xs ih =>
    simp only [verify, Bool.and_eq_true] at h
    have hp := h
    rcases List.mem_cons.mp hx with rfl | hx
    · exact one_sound hc hm hp.1
    · exact ih hp.2 hx

def mapMarks : Std.HashMap ℕ ℕ := Id.run do
  let mut m : Std.HashMap ℕ ℕ := {}
  for (x,i) in landmarks.zipIdx do m := m.insert x i
  return m

def mapSources (cs : List Chain) (mm : Std.HashMap ℕ ℕ) : Std.HashMap ℕ ℕ := Id.run do
  let mut m : Std.HashMap ℕ ℕ := {}
  for (v,j) in (summaries cs).zipIdx do
    let mut a := v.2.1
    let mut b := v.2.2
    for i in [:v.1] do
      let k := mm.getD (b%2^128 - R 19) 0
      m := m.insert (a%2^128 - R 19) (i+65536*(j+65536*k))
      a := a >>> 128
      b := b >>> 128
  return m

def genRefs (bank : ℕ → List Chain) (t : ℕ) : List ℕ :=
  let m := mapSources (bank t) mapMarks
  (split512 (original t)).map (fun xs => packList 48 (xs.map (fun x => m.getD x 0)))

def part (bank : ℕ → List Chain) (ms : List ℕ) (refs : ℕ → List ℕ)
    (ss : ℕ → List (List ℕ)) (t j : ℕ) :=
  verify (summaries (bank t)) ms ((ss t)[j]?.getD []) ((refs t)[j]?.getD 0)

lemma group {bank : ℕ → List Chain} {ms : List ℕ} {refs : ℕ → List ℕ}
    {ss : ℕ → List (List ℕ)} {t x : ℕ}
    (hc : ∀ c ∈ bank t, valid c) (hm : ∀ j < ms.length, markPass ms j = true)
    (hs : (ss t).flatten = original t)
    (hp : ∀ j < (ss t).length, part bank ms refs ss t j = true)
    (hx : x∈original t) : progress x := by
  rw [← hs] at hx
  obtain ⟨xs,hxs,hx⟩ := List.mem_flatten.mp hx
  obtain ⟨j,hj,he⟩ := List.mem_iff_getElem.mp hxs
  have hh := hp j hj
  simp only [part,List.getElem?_eq_getElem hj, Option.getD_some, he] at hh
  exact verify_sound hc hm hh hx

lemma finishPtr (bank : ℕ → List Chain) (ms : List ℕ) (refs : ℕ → List ℕ) (ss : ℕ → List (List ℕ))
    (hc : ∀ t ≤ 21, ∀ c ∈ bank t, valid c)
    (hm : ∀ j < ms.length, markPass ms j = true)
    (hs : ∀ t ≤ 21, (ss t).flatten = original t)
    (hp : ∀ t ≤ 21, ∀ j < (ss t).length, part bank ms refs ss t j = true)
    (last : landmarks.getLast? = some offsetEnd) :
    type_of% @OMA.S_oeis_a063108.main := by
  have fromMark (k x : ℕ) (hk : offsetEnd-x=k) (hx : x∈landmarks) :
      ∃ i, step^[i] (R 19+x)=dest := by
    induction k using Nat.strong_induction_on generalizing x with
    | h k ih =>
      by_cases he : x=offsetEnd
      · subst x; exact ⟨0,rfl⟩
      have hx' : x ∈ original 21 := by
        change x ∈ landmarks.dropLast
        have hh := List.dropLast_append_getLast? (l:=landmarks) offsetEnd (by simp [last])
        rw [← hh] at hx
        simpa [he] using hx
      obtain ⟨y,hy,h₁,h₂,j,hj⟩ := group (hc 21 (by decide)) hm (hs 21 (by decide)) (hp 21 (by decide)) hx'
      obtain ⟨l,hl⟩ := ih (offsetEnd-y) (by omega) y rfl hy
      exact ⟨l+j,by rw [Function.iterate_add_apply,hj,hl]⟩
  apply solution_of_finite (e:=offsetEnd) (by decide +kernel)
  intro t u ht hu hg
  let x := step u-R (t+1)
  have hx : x∈original t := by
    rw [original,if_neg (by omega)]
    simpa [x,prod_zero] using (entries_mem (g:=R (t+1)) (x:=0) hu (by simpa using hg))
  obtain ⟨z,hz,_,_,i,hi⟩ := group (hc t (by omega)) hm (hs t (by omega)) (hp t (by omega)) hx
  obtain ⟨j,hj⟩ := fromMark _ z rfl hz
  exact ⟨j+i,by rw [Function.iterate_add_apply]; exact (congrArg (step^[j]) hi).trans hj⟩

end SyncPtr


namespace SyncRaw
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
lemma window0 (j : ℕ) (hl : 0 ≤ j) (hu : j < 66) : checkBox j = true := by
  interval_cases j <;> decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
lemma window1 (j : ℕ) (hl : 66 ≤ j) (hu : j < 136) : checkBox j = true := by
  interval_cases j <;> decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
lemma window2 (j : ℕ) (hl : 136 ≤ j) (hu : j < 210) : checkBox j = true := by
  interval_cases j <;> decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
lemma window3 (j : ℕ) (hl : 210 ≤ j) (hu : j < 275) : checkBox j = true := by
  interval_cases j <;> decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
lemma window4 (j : ℕ) (hl : 275 ≤ j) (hu : j < 339) : checkBox j = true := by
  interval_cases j <;> decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
lemma window5 (j : ℕ) (hl : 339 ≤ j) (hu : j < 408) : checkBox j = true := by
  interval_cases j <;> decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
lemma checked (j : ℕ) (hj : j < boxes.length) : checkBox j = true := by
  have bound : boxes.length ≤ 408 := by decide +kernel
  by_cases h0 : j < 66
  · exact window0 j (by omega) h0
  by_cases h1 : j < 136
  · exact window1 j (by omega) h1
  by_cases h2 : j < 210
  · exact window2 j (by omega) h2
  by_cases h3 : j < 275
  · exact window3 j (by omega) h3
  by_cases h4 : j < 339
  · exact window4 j (by omega) h4
  exact window5 j (by omega) (by omega)
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
lemma paths : ∀ t ≤ 21, ∀ c ∈ SyncWitness.bank t, SyncGlobal.valid c := by
  apply allValid (by decide +kernel) (by decide +kernel) checked
end SyncRaw

namespace SyncDone
open SyncWitness SyncPtr SyncHints SyncCert SyncGlobal
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
def md : List ℕ := eval% buildMarks landmarks
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
def refData : List (List ℕ) := eval% (List.range 22).map (genRefs bank)
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
def sourceData : List (List (List ℕ)) := eval% (List.range 22).map (fun t => split512 (original t))
def refs (t : ℕ) := refData[t]?.getD []
def ss (t : ℕ) := sourceData[t]?.getD []
def tasks := (List.range 22).flatMap fun t => (List.range (ss t).length).map fun j => (t,j)
def pcheck (i : ℕ) := let p := tasks[i]?.getD (0,0); part bank md refs ss p.1 p.2
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
lemma part0 (k : ℕ) (hl : 0 ≤ k) (hu : k < 112) : pcheck k = true := by
  interval_cases k <;> decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
lemma part1 (k : ℕ) (hl : 112 ≤ k) (hu : k < 225) : pcheck k = true := by
  interval_cases k <;> decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
lemma part2 (k : ℕ) (hl : 225 ≤ k) (hu : k < 338) : pcheck k = true := by
  interval_cases k <;> decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
lemma hp (t : ℕ) (ht : t ≤ 21) (j : ℕ) (hj : j < (ss t).length) : part bank md refs ss t j = true := by
  have hm : (t,j) ∈ tasks := List.mem_flatMap.mpr ⟨t,List.mem_range.mpr (by omega),List.mem_map.mpr ⟨j,List.mem_range.mpr hj,rfl⟩⟩
  obtain ⟨i,hi,he⟩ := List.mem_iff_getElem.mp hm
  have bound : tasks.length ≤ 338 := by decide +kernel
  have hh : pcheck i = true := by
    by_cases a : i < 112
    · exact part0 i (by omega) a
    by_cases b : i < 225
    · exact part1 i (by omega) b
    exact part2 i (by omega) (by omega)
  simpa only [pcheck,List.getElem?_eq_getElem hi,Option.getD_some,he] using hh
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
lemma hm (j : ℕ) (hj : j < md.length) : markPass md j = true := by
  have h : md.length ≤ 111 := by decide +kernel
  have h' : j < 111 := by omega
  clear hj h
  interval_cases j <;> decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
lemma hs (t : ℕ) (ht : t ≤ 21) : (ss t).flatten = original t := by
  interval_cases t <;> decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
lemma last : landmarks.getLast? = some offsetEnd := by decide +kernel
end SyncDone

theorem OMA.solution : type_of% @OMA.S_oeis_a063108.main := by
  exact SyncPtr.finishPtr SyncWitness.bank SyncDone.md SyncDone.refs SyncDone.ss SyncRaw.paths SyncDone.hm SyncDone.hs SyncDone.hp SyncDone.last
