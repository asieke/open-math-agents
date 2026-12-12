import FormalConjectures.ErdosProblems.«357»

/-!
# A one-dimensional partition function for consecutive sums

Use words on 0,…,n. Pay one unit for each zero. In every positive
window pay for inversions, ties, and pairs of different intervals of
equal sum. The minimum energy per site on long words is 1/(f(n)+1).
We prove a sharp finite form, a finite temperature estimate and an
integer formula from a single partition sum. This is costly and does
not resolve the sublinear growth conjecture.
-/

open Finset Filter Asymptotics
namespace WordEnergy

def segments (k : ℕ) := (univ : Finset (Fin k)).powerset.filter fun S =>
  ∀ i ∈ S, ∀ j ∈ S, ∀ t ∈ Icc i j, t ∈ S

def inversions {k : ℕ} (a : Fin k → ℤ) :=
  (univ : Finset (Fin k × Fin k)).filter fun u => u.1 < u.2 ∧ a u.2 ≤ a u.1

def collisions {k : ℕ} (a : Fin k → ℤ) :=
  (segments k ×ˢ segments k).filter fun u =>
    u.1 ≠ u.2 ∧ (∑ i ∈ u.1, a i) = ∑ i ∈ u.2, a i

def cost {k : ℕ} (a : Fin k → ℤ) := #(inversions a) + #(collisions a)

lemma mem_seg {k : ℕ} {S : Finset (Fin k)} :
    S ∈ segments k ↔ (S : Set (Fin k)).OrdConnected := by
  rw [segments,mem_filter]
  constructor
  · intro h
    exact ⟨fun i hi j hj t ht => h.2 i hi j hj t (mem_Icc.mpr ht)⟩
  intro h
  exact ⟨mem_powerset.mpr (subset_univ _),fun i hi j hj t ht => h.out' hi hj (mem_Icc.mp ht)⟩

lemma cost_zero {k : ℕ} {a : Fin k → ℤ} :
    cost a = 0 ↔ StrictMono a ∧ Erdos357.HasDistinctSums a := by
  rw [cost,Nat.add_eq_zero_iff,Finset.card_eq_zero,Finset.card_eq_zero,
    inversions,collisions,Finset.filter_eq_empty_iff,Finset.filter_eq_empty_iff]
  constructor
  · rintro ⟨h,g⟩
    refine ⟨fun i j he => lt_of_not_ge fun hi => @h (i,j) (mem_univ _) ⟨he,hi⟩,?_⟩
    intro S hs T ht e
    exact Classical.byContradiction fun hn => @g (S,T) (mem_product.mpr
      ⟨mem_seg.mpr hs,mem_seg.mpr ht⟩) ⟨hn,e⟩
  rintro ⟨h,g⟩
  exact ⟨fun ⦃u⦄ _ hu => (h hu.1).not_ge hu.2,fun ⦃u⦄ hu he =>
    he.1 (g (mem_seg.mp (mem_product.mp hu).1) (mem_seg.mp (mem_product.mp hu).2) he.2)⟩

def family (n : ℕ) := {k : ℕ | ∃ a : Fin k → ℤ, Set.range a ⊆ Set.Icc 1 n ∧
    StrictMono a ∧ Erdos357.HasDistinctSums a}

lemma bounded {k n : ℕ} (h : k ∈ family n) : k ≤ n := by
  obtain ⟨a,hr,hm,_⟩ := h
  simpa using Finset.card_le_card_of_injOn (s:=univ) (t:=Icc (1:ℤ) n) a
    (fun i _ => by simpa using hr ⟨i,rfl⟩) hm.injective.injOn

lemma bdd (n : ℕ) : BddAbove (family n) := ⟨n,fun _ h => bounded h⟩

lemma best (n : ℕ) : Erdos357.f n ∈ family n := by
  refine Nat.sSup_mem (s:=family n) ⟨0,fun _ => 0,?_,?_,?_⟩ (bdd n)
  · rintro _ ⟨i,rfl⟩
    exact Fin.elim0 i
  · intro i
    exact Fin.elim0 i
  intro S _ T _ _
  ext i
  exact Fin.elim0 i

lemma shift_cost {k l b : ℕ} {a : Fin k → ℤ} (ha : StrictMono a)
    (hd : Erdos357.HasDistinctSums a) (hb : b+l ≤ k) (y : Fin l → ℤ)
    (hy : ∀ i, y i = a ⟨b+i.val,by omega⟩) : cost y = 0 := by
  let e : Fin l → Fin k := fun i => ⟨b+i.val,by omega⟩
  have em : StrictMono e := fun i j hij => by simp [e]; exact hij
  have map {S : Finset (Fin l)} (hs : (S:Set (Fin l)).OrdConnected) :
      (S.image e : Set (Fin k)).OrdConnected := by
    constructor
    intro x hx z hz w hw
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hz
    have h1 : b+i.val ≤ w.val := hw.1
    have h2 : w.val ≤ b+j.val := hw.2
    let u : Fin l := ⟨w.val-b,by omega⟩
    have eu : e u = w := Fin.ext (show b+(w.val-b) = w.val by omega)
    exact mem_image.mpr ⟨u,hs.out' hi hj ⟨em.le_iff_le.mp (by rw [eu];exact hw.1),
      em.le_iff_le.mp (by rw [eu];exact hw.2)⟩,eu⟩
  have eq (S : Finset (Fin l)) : ∑ i ∈ S.image e, a i = ∑ i ∈ S, y i := by
    rw [sum_image em.injective.injOn]
    exact sum_congr rfl fun i _ => (hy i).symm
  rw [cost_zero]
  constructor
  · intro i j h
    rw [hy,hy]
    exact ha (em h)
  intro S hs T ht h
  have e' : S.image e = T.image e := hd (map hs) (map ht)
    ((eq S).trans (h.trans (eq T).symm))
  exact (Finset.image_injective em.injective) e'

abbrev Word (n N : ℕ) := Fin (N+1) → Fin (n+1)
def letter {n N : ℕ} (w : Word n N) (i : ℕ) : ℕ :=
  if h : i ≤ N then (w ⟨i,by omega⟩).val else 0
def window {n N : ℕ} (w : Word n N) (i l : ℕ) (t : Fin l) : ℤ := letter w (i+t.val)
def penalty {n N : ℕ} (w : Word n N) (i : ℕ) :=
  if letter w i = 0 then 1 else
    ∑ l ∈ range (N+1), if ∀ j ∈ range l, 0 < letter w (i+j)
      then cost (window w i l) else 0
def energy {n N : ℕ} (w : Word n N) := ∑ i ∈ range N, penalty w (i+1)

lemma letter_bound {n N : ℕ} (w : Word n N) (i : ℕ) : letter w i ≤ n := by
  unfold letter
  split
  next h => exact Nat.le_of_lt_succ (w ⟨i,by omega⟩).isLt
  exact Nat.zero_le _

lemma one_charge {n N : ℕ} (w : Word n N) (a : ℕ) (hN : Erdos357.f n < N) :
    1 ≤ ∑ j ∈ range (Erdos357.f n + 1), penalty w (a+j+1) := by
  let l := Erdos357.f n + 1
  by_cases hz : ∃ j ∈ range l, letter w (a+1+j) = 0
  · obtain ⟨j,hj,e⟩ := hz
    refine le_trans ?_ (single_le_sum (f:=fun j => penalty w (a+j+1))
      (fun _ _ => Nat.zero_le _) hj)
    simp [penalty,show a+j+1=a+1+j by omega,e]
  have hp : ∀ j ∈ range l, 0 < letter w (a+1+j) :=
    fun j hj => Nat.pos_of_ne_zero fun e => hz ⟨j,hj,e⟩
  have hc : 0 < cost (window w (a+1) l) := by
    apply Nat.pos_of_ne_zero
    intro h
    have hgood : l ∈ family n := by
      refine ⟨window w (a+1) l,?_,cost_zero.mp h⟩
      rintro _ ⟨i,rfl⟩
      have h1 := hp i.val (mem_range.mpr i.isLt)
      have h2 := letter_bound w (a+1+i.val)
      simp only [Set.mem_Icc,window]
      omega
    exact Nat.not_succ_le_self _ (show l ≤ Erdos357.f n from le_csSup (bdd n) hgood)
  refine le_trans ?_ (single_le_sum (f:=fun j => penalty w (a+j+1))
    (fun _ _ => Nat.zero_le _) (mem_range.mpr (show 0 < l by omega)))
  have ha := hp 0 (mem_range.mpr (show 0 < l by omega))
  rw [add_zero] at ha
  rw [add_zero,penalty,if_neg ha.ne']
  refine le_trans ?_ (single_le_sum (f:=fun m => if ∀ j ∈ range m, 0 < letter w (a+1+j)
    then cost (window w (a+1) m) else 0) (fun _ _ => Nat.zero_le _)
      (mem_range.mpr (show l < N+1 by omega)))
  rw [if_pos hp]
  exact hc

theorem lower {n N : ℕ} (w : Word n N) :
    N / (Erdos357.f n + 1) ≤ energy w := by
  by_cases h : Erdos357.f n < N
  · let l := Erdos357.f n + 1
    have hq (q : ℕ) : q ≤ ∑ i ∈ range (q*l), penalty w (i+1) := by
      induction q with
      | zero => exact Nat.zero_le _
      | succ q ih =>
        rw [Nat.succ_mul,sum_range_add]
        exact Nat.add_le_add ih (one_charge w _ h)
    exact (hq (N/l)).trans (sum_le_sum_of_subset_of_nonneg
      (range_mono (Nat.div_mul_le_self N l)) (fun _ _ _ => Nat.zero_le _))
  rw [Nat.div_eq_of_lt (by omega)]
  exact Nat.zero_le _

def repeatWord {n k : ℕ} (N : ℕ) (a : Fin k → ℤ)
    (hr : Set.range a ⊆ Set.Icc 1 (n:ℤ)) : Word n N :=
  fun i => if h : 0 < i.val % (k+1) then
    let j : Fin k := ⟨i.val % (k+1)-1,by have := Nat.mod_lt i.val (show 0<k+1 by omega); omega⟩
    ⟨(a j).toNat,by have := (hr ⟨j,rfl⟩).2; omega⟩
  else 0

lemma repeat_zero {n k N : ℕ} (a : Fin k → ℤ)
    (hr : Set.range a ⊆ Set.Icc 1 (n:ℤ)) {i : ℕ} (h : k+1 ∣ i) :
    letter (repeatWord N a hr) i = 0 := by
  by_cases hi : i ≤ N
  · rw [letter,dif_pos hi]
    simp [repeatWord,Nat.mod_eq_zero_of_dvd h]
  simp [letter,hi]

lemma repeated_window {n k N : ℕ} (a : Fin k → ℤ)
    (hr : Set.range a ⊆ Set.Icc 1 (n:ℤ)) (ha : StrictMono a)
    (hd : Erdos357.HasDistinctSums a) {i l : ℕ} (hi : 0 < i % (k+1))
    (hp : ∀ j ∈ range l, 0 < letter (repeatWord N a hr) (i+j)) :
    cost (window (repeatWord N a hr) i l) = 0 := by
  let b := i % (k+1)
  have hb : b < k+1 := Nat.mod_lt _ (by omega)
  have he : b-1+l ≤ k := by
    by_contra h
    have hx := hp (k+1-b) (mem_range.mpr (by unfold b at *; omega))
    have hm : k+1 ∣ i+(k+1-b) := by
      rw [Nat.dvd_iff_mod_eq_zero,← Nat.mod_add_mod]
      change (b+(k+1-b)) % (k+1) = 0
      rw [Nat.add_sub_of_le hb.le,Nat.mod_self]
    exact hx.ne' (repeat_zero a hr hm)
  refine shift_cost ha hd he _ ?_
  intro t
  have ht := hp t.val (mem_range.mpr t.isLt)
  have hN : i+t.val ≤ N := by
    by_contra h
    simp [letter,h] at ht
  have hi' : 0 < b := hi
  have hm : (i+t.val) % (k+1) = b+t.val := by
    rw [← Nat.mod_add_mod]
    exact Nat.mod_eq_of_lt (by change b+t.val < k+1; omega)
  have hm' : 0 < (i+t.val) % (k+1) := hm.symm ▸ (by omega : 0 < b+t.val)
  rw [window,letter,dif_pos hN]
  simp only [repeatWord,hm',↓reduceDIte]
  rw [Int.toNat_of_nonneg (by have := (hr ⟨⟨(i+t.val)%(k+1)-1,by omega⟩,rfl⟩).1;omega)]
  congr 1
  exact Fin.ext (by dsimp; omega)

theorem periodic {n k : ℕ} (N : ℕ) (a : Fin k → ℤ)
    (hr : Set.range a ⊆ Set.Icc 1 (n:ℤ)) (ha : StrictMono a)
    (hd : Erdos357.HasDistinctSums a) :
    energy (repeatWord N a hr) = N / (k+1) := by
  rw [energy,← Nat.card_multiples,card_filter]
  refine sum_congr rfl fun i hi => ?_
  by_cases h : k+1 ∣ i+1
  · rw [penalty,if_pos h,if_pos (repeat_zero a hr h)]
  have hm : 0 < (i+1)%(k+1) := Nat.pos_of_ne_zero fun e => h (Nat.dvd_iff_mod_eq_zero.mpr e)
  have ht : 0 < letter (repeatWord N a hr) (i+1) := by
    rw [letter,dif_pos (show i+1 ≤ N from mem_range.mp hi)]
    simp only [repeatWord,hm,↓reduceDIte]
    have h1 := (hr ⟨⟨(i+1)%(k+1)-1,by have := Nat.mod_lt (i+1) (by omega : 0 < k+1);omega⟩,
      rfl⟩).1
    omega
  rw [if_neg h,penalty,if_neg ht.ne']
  refine sum_eq_zero fun l _ => ?_
  split
  next hp => exact repeated_window a hr ha hd hm hp
  rfl

/-- A truncated Gibbs sum, with a unit contribution even at the highest energies. -/
def partition (n N b : ℕ) := ∑ w : Word n N, b^(N - energy w)

def base (n N : ℕ) := Fintype.card (Word n N) + 2
def extent (n : ℕ) := (n+1)^2
def answer (n : ℕ) :=
  let N := extent n
  let b := base n N
  N / (N - Nat.log b (partition n N b) + 1)

/-- Uniform finite-volume bounds at every integer base. -/
theorem partition_bounds (n N b : ℕ) (hb : 1 < b) :
    b^(N - N/(Erdos357.f n+1)) ≤ partition n N b ∧
    partition n N b ≤ Fintype.card (Word n N) * b^(N - N/(Erdos357.f n+1)) := by
  obtain ⟨a,hr,ha,hd⟩ := best n
  constructor
  · rw [← periodic N a hr ha hd]
    exact single_le_sum (f:=fun w : Word n N => b^(N-energy w))
      (fun _ _ => Nat.zero_le _) (mem_univ _)
  calc
    _ ≤ ∑ _w : Word n N, b^(N - N/(Erdos357.f n+1)) :=
      sum_le_sum fun w _ => Nat.pow_le_pow_right (by omega) (Nat.sub_le_sub_left (lower w) _)
    _ = _ := by rw [sum_const,smul_eq_mul,card_univ]

lemma rate (n N : ℕ) : N - Nat.log (base n N) (partition n N (base n N)) =
    N / (Erdos357.f n+1) := by
  let b := base n N
  have hb : 1 < b := by unfold b base; omega
  let d := N/(Erdos357.f n+1)
  obtain ⟨hl,hu⟩ := partition_bounds n N b hb
  have hp : 0 < partition n N b := (by positivity : 0 < b^(N-d)).trans_le hl
  have h1 : N-d ≤ Nat.log b (partition n N b) := Nat.le_log_of_pow_le hb hl
  have h2 : Nat.log b (partition n N b) < N-d+1 := by
    apply Nat.log_lt_of_lt_pow hp.ne'
    apply lt_of_le_of_lt hu
    rw [pow_succ']
    exact Nat.mul_lt_mul_of_pos_right (show Fintype.card (Word n N) < b by unfold b base; omega)
      (by positivity)
  have hd : d ≤ N := Nat.div_le_self _ _
  change N - Nat.log b (partition n N b) = d
  rw [le_antisymm (Nat.le_of_lt_succ h2) h1,Nat.sub_sub_self hd]

lemma recover {N k : ℕ} (h : (k+1)^2 ≤ N) : N / (N / (k+1) + 1) = k := by
  let m := N / (k+1)
  have hm : k+1 ≤ m := (Nat.le_div_iff_mul_le (by omega)).mpr (by rwa [← pow_two])
  have hl : m * (k+1) ≤ N := Nat.div_mul_le_self _ _
  have hu : N < (k+1) * (m+1) := Nat.lt_mul_div_succ N (by omega)
  exact Nat.div_eq_of_lt_le (by change k * (m+1) ≤ N; nlinarith) hu

theorem exact_formula (n : ℕ) : answer n = Erdos357.f n := by
  unfold answer
  dsimp only
  rw [rate]
  exact recover (Nat.pow_le_pow_left (Nat.succ_le_succ (bounded (best n))) _)

end WordEnergy

noncomputable def OMA.answer : ℕ → ℝ := fun n => (WordEnergy.answer n : ℝ)

theorem OMA.solution : Erdos357.erdos_357.parts.ii.bigTheta_version.answer = OMA.answer →
    type_of% @Erdos357.erdos_357.parts.ii.bigTheta_version := by
  intro h
  rw [h]
  apply IsEquivalent.isTheta
  exact Filter.EventuallyEq.isEquivalent (Eventually.of_forall fun n => by
    simp [OMA.answer,WordEnergy.exact_formula])
