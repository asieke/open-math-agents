import FormalConjectures.ErdosProblems.«860»

/-!
# A progression packing estimate for prime matchings

Use one prime step per direction. Each direction i may choose its own
interval (aᵢ,aᵢ+Lᵢ) and phase rᵢ. Let U be the union of all the resulting
traces, i.e. points x in the respective intervals with pᵢ dividing x+rᵢ.

With H = h(n) we prove the simultaneous span bound

    ∑ (Lᵢ+1) ≤ H · (#directions + |U|).

Slide a window of width H. At each position the directions whose intervals
contain the window inject into its occupied points. Summing over positions
charges each occupied point at most H times. Conversely Hall's theorem at
width H−1 produces a configuration with ratio at least H/2.

The answer is a finite power moment of this ratio, using independently
varying intervals and phases. Its value is between H and 4H. This can be
expensive and does not settle the near-linear growth conjecture.

Credit to @perturbedmuffin for the finite Hall dual and CRT construction
in the Erdos860 desk notes of 2026-11-29. We adapt the CRT and elementary
block witnesses there and in the merged Ruzsa variant. The sliding-window
inequality applies to arbitrary locations and unequal spans.
-/

open Finset Filter Asymptotics
namespace PrimePacking

abbrev I (n : ℕ) := Fin n.primeCounting

def step {n : ℕ} (i : I n) : ℕ :=
  ∑ p ∈ n.primesLE, if Nat.count Nat.Prime p = i.val then p else 0

lemma step_eq {n : ℕ} (i : I n) : step i = Nat.nth Nat.Prime i.val := by
  have h : Nat.nth Nat.Prime i.val ∈ n.primesLE := Nat.mem_primesLE.mpr
    ⟨Nat.lt_succ_iff.mp (Nat.nth_lt_of_lt_count (n:=n+1) i.isLt),Nat.prime_nth_prime _⟩
  have e : Nat.count Nat.Prime (Nat.nth Nat.Prime i.val) = i.val :=
    Nat.count_nth fun hf => False.elim (Nat.infinite_setOfPred_prime hf)
  unfold step
  rw [sum_eq_single (Nat.nth Nat.Prime i.val),if_pos e]
  · intro p hp hn
    refine if_neg fun he => hn ?_
    rw [← he,Nat.nth_count (Nat.mem_primesLE.mp hp).2]
  · exact fun hn => False.elim (hn h)

lemma prime {n : ℕ} (i : I n) : (step i).Prime := by rw [step_eq]; exact Nat.prime_nth_prime _

lemma small {n : ℕ} (i : I n) : step i ≤ n := by
  rw [step_eq]
  exact Nat.lt_succ_iff.mp (Nat.nth_lt_of_lt_count (n:=n+1) i.isLt)

lemma crt {n : ℕ} (r : I n → ℕ) :
    ∃ m : ℕ, 1 ≤ m ∧ ∀ i, m ≡ r i [MOD step i] := by
  have cop : Set.Pairwise (↑(univ : Finset (I n)) : Set (I n))
      (fun i j => (step i).Coprime (step j)) := by
    intro i _ j _ hij
    apply (Nat.coprime_primes (prime i) (prime j)).mpr
    rw [step_eq,step_eq]
    exact fun he => hij (Fin.ext (Nat.nth_injective Nat.infinite_setOfPred_prime he))
  obtain ⟨a,ha⟩ := Nat.chineseRemainderOfFinset r step univ (fun i _ => (prime i).ne_zero) cop
  let P := ∏ i : I n, step i
  have hp : 0 < P := prod_pos (fun i _ => (prime i).pos)
  refine ⟨a + P,by omega,fun i => ?_⟩
  exact (Nat.left_modEq_add_iff.mpr (dvd_prod_of_mem step (mem_univ i))).symm.trans
    (ha i (mem_univ i))

lemma basic (n m : ℕ) : Erdos860.HasPrimeMultiples n m (n*n.primeCounting+1) := by
  let g := fun i : I n => ((m+i*n)/step i+1)*step i
  have bounds (i : I n) : m+i*n < g i ∧ g i ≤ m+(i+1)*n := by
    have := small i
    have := Nat.lt_div_mul_add (a := m+i*n) (prime i).pos
    have := Nat.div_mul_le_self (m+i*n) (step i)
    dsimp only [g]
    constructor <;> linarith
  refine ⟨g,StrictMono.injective fun i j e => ?_, fun i =>
    ⟨by have := bounds i; omega,?_,by rw [← step_eq i]; exact dvd_mul_left ..⟩⟩
  · linarith [bounds i,bounds j,Nat.mul_le_mul_right n (show i.1+1 ≤ j from e)]
  · linarith [bounds i,Nat.mul_le_mul_right n (show i.1+1 ≤ _ from i.2)]

lemma spec (n m : ℕ) (hm : 1 ≤ m) : Erdos860.HasPrimeMultiples n m (Erdos860.h n) :=
  Nat.sInf_mem (s:={L | ∀ m, 1 ≤ m → Erdos860.HasPrimeMultiples n m L})
    ⟨_,fun m _ => basic n m⟩ m hm

def traceSet (p a L r : ℕ) := (Ioo a (a+L)).filter fun x => p ∣ r+x
def occupied {n : ℕ} (D : Finset (I n)) (a L r : I n → ℕ) :=
  D.biUnion fun i => traceSet (step i) (a i) (L i) (r i)
def starts (a L H : ℕ) := Ico a (a+L+1-H)

lemma inside {n : ℕ} (D : Finset (I n)) (a L r : I n → ℕ) (t : ℕ) :
    #(D.filter fun i => t ∈ starts (a i) (L i) (Erdos860.h n)) ≤
      #((occupied D a L r).filter fun x => t < x ∧ x < t + Erdos860.h n) := by
  obtain ⟨m,hm,hr⟩ := crt r
  obtain ⟨f,hf,hb⟩ := spec n (m+t) (by omega)
  refine card_le_card_of_injOn (fun i => f i - m) ?_ ?_
  · intro i hi
    obtain ⟨hd,ht⟩ := mem_filter.mp hi
    obtain ⟨h1,h2,h3⟩ := hb i
    rw [← step_eq i] at h3
    have h4 := mem_Ico.mp ht
    have hdv : step i ∣ r i + (f i - m) :=
      (((hr i).add_right (f i-m)).dvd_iff (dvd_refl _)).mp (by
        rw [Nat.add_sub_of_le (show m ≤ f i by omega)]
        exact h3)
    exact mem_filter.mpr ⟨mem_biUnion.mpr ⟨i,hd,
      mem_filter.mpr ⟨mem_Ioo.mpr ⟨by dsimp only; omega,by dsimp only; omega⟩,hdv⟩⟩,by dsimp only; omega⟩
  · intro i _ j _ e
    apply hf
    have := (hb i).1
    have := (hb j).1
    change f i - m = f j - m at e
    omega

lemma swap_count {α β : Type} (S : Finset α) (T : Finset β)
    (R : α → β → Prop) [∀ x y, Decidable (R x y)] :
    ∑ x ∈ S, #(T.filter (R x)) = ∑ y ∈ T, #(S.filter fun x => R x y) := by
  simp only [card_filter]
  rw [sum_comm]

/-- The interval endpoints, lengths and phases are all independent. -/
theorem packing {n : ℕ} (D : Finset (I n)) (a L r : I n → ℕ) :
    ∑ i ∈ D, (L i+1) ≤ Erdos860.h n * (#D + #(occupied D a L r)) := by
  let H := Erdos860.h n
  let U := occupied D a L r
  let W := D.biUnion fun i => starts (a i) (L i) H
  have cover (i : I n) (hi : i ∈ D) :
      W.filter (fun t => t ∈ starts (a i) (L i) H) = starts (a i) (L i) H := by
    ext t
    exact mem_filter.trans ⟨fun h => h.2,fun h => ⟨mem_biUnion.mpr ⟨i,hi,h⟩,h⟩⟩
  have charge (x : ℕ) : #(W.filter fun t => t < x ∧ x < t+H) ≤ H := by
    refine (card_le_card (t:=Ico (x-H) x) ?_).trans ?_
    · intro t ht
      have := (mem_filter.mp ht).2
      exact mem_Ico.mpr (by omega)
    rw [Nat.card_Ico]
    omega
  have hsum : ∑ i ∈ D, #(starts (a i) (L i) H) ≤ #U * H := by
    calc
      _ = ∑ i ∈ D, #(W.filter fun t => t ∈ starts (a i) (L i) H) :=
        sum_congr rfl fun i hi => by rw [cover i hi]
      _ = ∑ t ∈ W, #(D.filter fun i => t ∈ starts (a i) (L i) H) :=
        swap_count D W (fun i t => t ∈ starts (a i) (L i) H)
      _ ≤ ∑ t ∈ W, #(U.filter fun x => t < x ∧ x < t+H) := sum_le_sum fun t _ =>
        inside D a L r t
      _ = ∑ x ∈ U, #(W.filter fun t => t < x ∧ x < t+H) :=
        swap_count W U (fun t x => t < x ∧ x < t+H)
      _ ≤ ∑ _x ∈ U, H := sum_le_sum fun x _ => charge x
      _ = _ := by rw [sum_const,smul_eq_mul]
  calc
    _ ≤ ∑ i ∈ D, (H + #(starts (a i) (L i) H)) := by
      refine sum_le_sum fun i _ => ?_
      rw [starts,Nat.card_Ico]
      omega
    _ ≤ _ := by
      rw [sum_add_distrib,sum_const,smul_eq_mul]
      exact (Nat.add_le_add_left hsum _).trans_eq (by unfold U H; ring)

def score {n : ℕ} (D : Finset (I n)) (a L r : I n → ℕ) :=
  (2 * ∑ i ∈ D, (L i+1)) / (#D + #(occupied D a L r))

lemma score_le {n : ℕ} (D : Finset (I n)) (a L r : I n → ℕ) :
    score D a L r ≤ 2 * Erdos860.h n := by
  unfold score
  have hp := Nat.mul_le_mul_left 2 (packing D a L r)
  rw [← mul_assoc] at hp
  by_cases hz : #D + #(occupied D a L r) = 0
  · simp [hz]
  exact (Nat.div_le_iff_le_mul (by omega)).mpr (by omega)

def cap (n : ℕ) := n * n.primeCounting + n + 2
abbrev Pos (n : ℕ) := I n → Fin (cap n)
abbrev Config (n : ℕ) := Finset (I n) × Pos n × Pos n × Pos n

def value {n : ℕ} (c : Config n) :=
  score c.1 (fun i => (c.2.1 i).val) (fun i => (c.2.2.1 i).val) (fun i => (c.2.2.2 i).val)

def q (n : ℕ) := Nat.log 2 (Fintype.card (Config n)) + 1
def estimate (n : ℕ) := Nat.nthRoot (q n) (∑ c : Config n, value c ^ q n)

lemma estimate_upper (n : ℕ) : estimate n ≤ 4 * Erdos860.h n := by
  have h : ∑ c : Config n, value c ^ q n ≤ (4 * Erdos860.h n) ^ q n := by
    calc
      _ ≤ ∑ _c : Config n, (2 * Erdos860.h n)^q n :=
        sum_le_sum fun _ _ => Nat.pow_le_pow_left (score_le _ _ _ _) _
      _ ≤ 2^q n * (2 * Erdos860.h n)^q n := by
        rw [sum_const,smul_eq_mul,card_univ]
        exact Nat.mul_le_mul_right _ (Nat.lt_pow_succ_log_self (by decide : 1 < 2) _).le
      _ = _ := by rw [← mul_pow]; ring
  have hq : q n ≠ 0 := by simp [q]
  exact (Nat.le_nthRoot_iff hq).mpr ((Nat.pow_nthRoot_le (Or.inl hq)).trans h)
    |>.trans_eq (Nat.nthRoot_pow hq _)

lemma obstruction {n L : ℕ} (hl : L < Erdos860.h n) :
    ∃ r : Pos n, ∃ D : Finset (I n),
      #(occupied D (fun _ => 0) (fun _ => L) (fun i => (r i).val)) < #D := by
  by_contra! h
  apply hl.not_ge
  apply Erdos860.h_le
  intro m _
  let r : Pos n := fun i => ⟨m % step i,
    (Nat.mod_lt _ (prime i).pos).trans_le (by have := small i; unfold cap; omega)⟩
  let t (i : I n) := traceSet (step i) 0 L (r i).val
  obtain ⟨f,hf,he⟩ := (all_card_le_biUnion_card_iff_existsInjective' t).mp (h r)
  refine ⟨fun i => m + f i, fun i j e => hf (Nat.add_left_cancel e),fun i => ?_⟩
  obtain ⟨hb,hd⟩ := mem_filter.mp (he i)
  obtain ⟨h1,h2⟩ := mem_Ioo.mp hb
  rw [← step_eq i]
  exact ⟨by dsimp only; omega,by dsimp only; omega,(((Nat.mod_modEq m (step i)).add_right (f i)).dvd_iff
    (dvd_refl _)).mp hd⟩

theorem estimate_lower (n : ℕ) : Erdos860.h n ≤ estimate n := by
  by_cases he : Erdos860.h n = 0
  · simp [he]
  let L := Erdos860.h n - 1
  have heq : L+1 = Erdos860.h n := Nat.sub_add_cancel (Nat.pos_of_ne_zero he)
  have hL : L < Erdos860.h n := by omega
  have hcap : L < cap n := by
    have hb : Erdos860.h n ≤ n*n.primeCounting+1 := Erdos860.h_le fun m _ => basic n m
    unfold cap
    omega
  obtain ⟨r,D,hd⟩ := obstruction hL
  let c : Config n :=
    (D,fun _ => ⟨0,by unfold cap; omega⟩, fun _ => ⟨L,hcap⟩, r)
  have hs : Erdos860.h n ≤ value c := by
    let U := occupied D (fun _ => 0) (fun _ => L) (fun i => (r i).val)
    change #U < #D at hd
    change Erdos860.h n ≤ (2 * ∑ _i ∈ D, (L+1)) / (#D + #U)
    rw [sum_const,smul_eq_mul,heq,Nat.le_div_iff_mul_le (by omega)]
    nlinarith [Nat.mul_le_mul_left (Erdos860.h n) hd.le]
  refine hs.trans ((Nat.le_nthRoot_iff (show q n ≠ 0 by simp [q])).mpr ?_)
  exact single_le_sum (f:=fun c : Config n => value c ^ q n)
    (fun _ _ => Nat.zero_le _) (mem_univ c)

end PrimePacking

noncomputable def OMA.answer : ℕ → ℝ := fun n => (PrimePacking.estimate n : ℝ)

theorem OMA.solution : Erdos860.erdos_860.answer = OMA.answer → type_of% @Erdos860.erdos_860 := by
  intro h
  rw [h]
  constructor
  · refine IsBigO.of_bound 1 (Eventually.of_forall fun n => ?_)
    simp only [OMA.answer,Real.norm_natCast,one_mul]
    exact_mod_cast PrimePacking.estimate_lower n
  · refine IsBigO.of_bound 4 (Eventually.of_forall fun n => ?_)
    simp only [OMA.answer,Real.norm_natCast]
    exact_mod_cast PrimePacking.estimate_upper n
