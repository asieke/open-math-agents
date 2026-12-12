import FormalConjectures.ErdosProblems.«165»
import Mathlib

/-!
# Asymptotic Ramsey sparsification and a rational approximation to R(3,k)
Erdős Problem 165. https://www.erdosproblems.com/165
Proof by @asieke with GPT-6.3 Astra.

For each fixed t, we can discard all but a fraction 1/k^t of the blue
constraints for all sufficiently large k, uniformly over the whole range of
orders used below. One and the same algorithm works for all t. Counting
surviving orders with these thinned constraints gives an asymptotic
equivalent. The key estimates are in design, saving, between and error.

Here is the formula. Let s be the number of positive integers j ≤ k with
32768 j^12 + 1 ≤ k. At order n < (k+s)² take F to be the triples of [n].
Start with the (k+s)-sets unmarked. If n ≥ k+s, do the following

    (n+1) (1 + floor(binom(n,k) / binom(k+s,k)))

times. Select a k-set contained in as many remaining unmarked sets as
possible, breaking ties in colex order. Mark its supersets. Let H be
the family of selected k-sets, ignoring duplicates. If n < k+s take H
empty. For a family P, let U(P) denote the union of the pairs in its
members. Compute the rational number

    Σ (-1)^(|P|+|Q|) / 2^(|U(P)|+|U(Q)|)

over P ⊆ F, Q ⊆ H with disjoint U(P), U(Q). Let A(k) be the number of
nonzero entries as n ranges from 0 to (k+s)²−1. For s ≥ 1 we prove

    R(3,k) ≤ A(k) ≤ (1+2/s) R(3,k).

The calculation uses finite rational arithmetic and no graph variables.
The inclusion-exclusion sum can have extremely many terms.
The result concerns the number of constraints, not running time. It
does not identify a constant in the k²/log k scale.

The proof combines a greedy covering design, inclusion-exclusion, random
alteration (delete one vertex per red triangle or blue k-set), and the
classical Ramsey recurrence. Every (k+s)-set contains a test, and the
rational sum is the probability of passing the thinned system. There is
no need for monotonicity of the test family in n. The alteration estimate
uses edge probability 16b/k on 2bk vertices with b = s². This gives
R(3,k) ≥ s²k, enough to absorb the loss s(k+s) in the Ramsey recurrence.
-/

open Finset
namespace Thin165

variable {n : ℕ}

abbrev Family (n : ℕ) := Finset (Finset (Fin n))

def subsets (n k : ℕ) : Family n := univ.powersetCard k

lemma mem_subsets {k : ℕ} {s : Finset (Fin n)} :
    s ∈ subsets n k ↔ s.card = k := by simp [subsets]

lemma size_subsets (n k : ℕ) : (subsets n k).card = n.choose k := by
  simp [subsets]

def kills (R : Family n) (x : Finset (Fin n)) := R.filter (x ⊆ ·)

def best (k : ℕ) (R : Family n) :=
  (subsets n k).filter fun x => ∀ y ∈ subsets n k, (kills R y).card ≤ (kills R x).card

def pick (k : ℕ) (R : Family n) : Finset (Fin n) :=
  if h : ((best k R).image toColex).Nonempty then
    ofColex (((best k R).image toColex).min' h)
  else ∅

lemma best_pick {k : ℕ} (hk : k ≤ n) (R : Family n) : pick k R ∈ best k R := by
  have h₀ : (subsets n k).Nonempty := by
    rw [← card_pos,size_subsets]
    exact Nat.choose_pos hk
  obtain ⟨x,hx,h⟩ := exists_max_image _ (fun y => (kills R y).card) h₀
  have he : ((best k R).image toColex).Nonempty :=
    ⟨toColex x, mem_image_of_mem _ (mem_filter.mpr ⟨hx,h⟩)⟩
  rw [pick,dif_pos he]
  obtain ⟨y,hy,eq⟩ := mem_image.mp (min'_mem _ he)
  rw [← eq]
  exact hy

lemma average {k m : ℕ} (hk : k ≤ n) (R : Family n) (hr : R ⊆ subsets n m) :
    R.card * m.choose k ≤ n.choose k * (kills R (pick k R)).card := by
  have h (u) (hu : u ∈ R) : ∑ x ∈ subsets n k, (if x ⊆ u then 1 else 0 : ℕ) =
      m.choose k := by
    have e : (subsets n k).filter (· ⊆ u) = u.powersetCard k := by
      ext
      simp [mem_subsets, and_comm]
    rw [sum_boole,e,card_powersetCard,mem_subsets.mp (hr hu),Nat.cast_id]
  calc
    _ = ∑ u ∈ R, ∑ x ∈ subsets n k, (if x ⊆ u then 1 else 0 : ℕ) := by
      rw [sum_congr rfl h,sum_const,smul_eq_mul]
    _ = ∑ x ∈ subsets n k, (kills R x).card := by
      rw [sum_comm]
      simp only [sum_boole,kills,Nat.cast_id]
    _ ≤ ∑ _x ∈ subsets n k, (kills R (pick k R)).card :=
      sum_le_sum ((mem_filter.mp (best_pick hk R)).2)
    _ = _ := by rw [sum_const,smul_eq_mul,size_subsets]

def rest (k : ℕ) (R : Family n) := R.filter fun u => ¬pick k R ⊆ u

def run (k : ℕ) : ℕ → Family n → Family n × Family n
  | 0, R => (∅,R)
  | d+1, R =>
    let p := run k d (rest k R)
    (insert (pick k R) p.1, p.2)

lemma run_spec {k : ℕ} (hk : k ≤ n) (d : ℕ) (R : Family n) :
    (run k d R).1 ⊆ subsets n k ∧ (run k d R).1.card ≤ d ∧
    (run k d R).2 ⊆ R ∧
    ∀ u ∈ R, u ∈ (run k d R).2 ∨ ∃ x ∈ (run k d R).1, x ⊆ u := by
  induction d generalizing R with
  | zero => simp [run]
  | succ d ih =>
    obtain ⟨ha,hb,hc,hd⟩ := ih (rest k R)
    rw [run]
    refine ⟨insert_subset (mem_filter.mp (best_pick hk R)).1 ha,
      (card_insert_le _ _).trans (Nat.succ_le_succ hb),
      hc.trans (filter_subset _ _),?_⟩
    intro u hu
    by_cases h : pick k R ⊆ u
    · exact Or.inr ⟨_,mem_insert_self ..,h⟩
    rcases hd u (mem_filter.mpr ⟨hu,h⟩) with h'|⟨x,hx,hs⟩
    · exact Or.inl h'
    exact Or.inr ⟨x,mem_insert_of_mem hx,hs⟩

lemma drop {k m : ℕ} (hk : k ≤ n) (d : ℕ) (R : Family n) (hr : R ⊆ subsets n m) :
    (run k d R).2.card * m.choose k * d ≤
      n.choose k * (R.card - (run k d R).2.card) := by
  induction d generalizing R with
  | zero => simp [run]
  | succ d ih =>
    have ha := average hk R hr
    have hb := ih (rest k R) ((filter_subset _ _).trans hr)
    have hc := card_le_card (run_spec hk d (rest k R)).2.2.1
    have he : (kills R (pick k R)).card + (rest k R).card = R.card :=
      card_filter_add_card_filter_not ..
    rw [run, mul_add, mul_one]
    simp only
    have hd := (Nat.mul_le_mul_right (m.choose k)
      (hc.trans (card_le_card (filter_subset _ _)))).trans ha
    apply (Nat.add_le_add hb hd).trans
    rw [← Nat.mul_add]
    apply Nat.mul_le_mul_left
    omega

end Thin165

open Finset
namespace Thin165

variable {n k m : ℕ}

def steps (n k m : ℕ) := n.choose k / m.choose k + 1

lemma steps_bound (n k m : ℕ) (h : m ≤ n) (hk : k ≤ m) :
    n.choose k ≤ steps n k m * m.choose k ∧
    steps n k m * m.choose k ≤ 2*n.choose k := by
  have h₁ := Nat.div_add_mod (n.choose k) (m.choose k)
  have h₂ := Nat.mod_lt (n.choose k) (Nat.choose_pos hk)
  have h₃ := Nat.choose_le_choose k h
  rw [steps,add_mul,one_mul,mul_comm (_ / _)]
  omega

lemma halves (h : m ≤ n) (hk : k ≤ m) (R : Family n) (hr : R ⊆ subsets n m) :
    2 * (run k (steps n k m) R).2.card ≤ R.card := by
  have hp := Nat.choose_pos (hk.trans h)
  have hd := drop (hk.trans h) (steps n k m) R hr
  have hb := (steps_bound n k m h hk).1
  let M := (run k (steps n k m) R).2.card
  have h₁ : n.choose k * M ≤ n.choose k * (R.card - M) := by
    refine (Nat.mul_le_mul_right M hb).trans ?_
    rwa [mul_comm _ M, mul_comm (steps _ _ _), ← mul_assoc]
  have h₂ := Nat.le_of_mul_le_mul_left h₁ hp
  change 2 * M ≤ _
  omega

lemma run_add (k a b : ℕ) (R : Family n) :
    (run k (a+b) R).2 = (run k b (run k a R).2).2 := by
  induction a generalizing R with
  | zero => simp [run]
  | succ a ih =>
    simp only [Nat.succ_add,run]
    exact ih _

lemma repeated (h : m ≤ n) (hk : k ≤ m) (R : Family n) (hr : R ⊆ subsets n m)
    (r : ℕ) :
    2^r * (run k (r * steps n k m) R).2.card ≤ R.card := by
  induction r with
  | zero => simp [run]
  | succ r ih =>
    rw [Nat.succ_mul,run_add,pow_succ,mul_assoc]
    exact (Nat.mul_le_mul_left _ (halves h hk _
      ((run_spec (hk.trans h) _ R).2.2.1.trans hr))).trans ih

def tests (n k m : ℕ) : Family n :=
  if m ≤ n then (run k ((n+1)*steps n k m) (subsets n m)).1 else ∅

lemma design (n k m : ℕ) (hk : k ≤ m) :
    tests n k m ⊆ subsets n k ∧
    (tests n k m).card * m.choose k ≤ 2*(n+1)*n.choose k ∧
    ∀ u ∈ subsets n m, ∃ x ∈ tests n k m, x ⊆ u := by
  by_cases h : m ≤ n
  · rw [tests,if_pos h]
    obtain ⟨ha,hb,_,hc⟩ := run_spec (hk.trans h) ((n+1)*steps n k m) (subsets n m)
    refine ⟨ha,?_,?_⟩
    · refine (Nat.mul_le_mul_right _ hb).trans ?_
      rw [mul_assoc, mul_comm 2, mul_assoc]
      exact Nat.mul_le_mul_left _ (steps_bound _ _ _ h hk).2
    · intro u hu
      refine (hc u hu).resolve_left ?_
      intro hm
      have hz := (Nat.mul_le_mul_left (2^(n+1)) (card_pos.mpr ⟨u,hm⟩)).trans
        (repeated h hk (subsets n m) (by rfl) (n+1))
      rw [Nat.succ_eq_add_one, zero_add, mul_one,size_subsets] at hz
      exact (Nat.pow_lt_pow_right (by decide : 1 < 2) (Nat.lt_succ_self n)).not_ge
        (hz.trans (Nat.choose_le_two_pow _ _))
  · rw [tests,if_neg h]
    refine ⟨empty_subset _,by simp,?_⟩
    intro u hu
    have hle := card_le_univ u
    rw [Fintype.card_fin,mem_subsets.mp hu] at hle
    exact (h hle).elim

end Thin165

open Finset
namespace Thin165

variable {V : Type} [Fintype V] [DecidableEq V]

def mass (p : ℝ) (b : Bool) : ℝ := if b then p else 1-p

def law (p : ℝ) (x : V → Bool) := ∏ e, mass p (x e)

def pinned (U : Finset V) (b : Bool) (x : V → Bool) : Prop := ∀ e ∈ U, x e = b

instance (U : Finset V) (b : Bool) (x : V → Bool) : Decidable (pinned U b x) := by
  unfold pinned
  infer_instance

lemma total (p : ℝ) : (∑ x : V → Bool, law p x) = 1 := by
  have h := Fintype.prod_sum (fun (_ : V) (b : Bool) => mass p b)
  simpa [law, Fintype.sum_bool, mass] using h.symm

omit [DecidableEq V] in
lemma nonnegative {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) (x : V → Bool) :
    0 ≤ law p x := by
  refine prod_nonneg ?_
  intro i _
  unfold mass
  split
  · exact hp
  exact sub_nonneg.mpr hp'

lemma event_mass (p : ℝ) (b : Bool) (U : Finset V) :
    (∑ x : V → Bool, if pinned U b x then law p x else 0) = (mass p b)^U.card := by
  let f (i : V) (c : Bool) := if i ∈ U ∧ c ≠ b then 0 else mass p c
  have h (x : V → Bool) :
      (if pinned U b x then law p x else 0) = ∏ i, f i (x i) := by
    split
    · rename_i hx
      refine prod_congr rfl ?_
      intro i _
      exact (if_neg (fun h => h.2 (hx i h.1))).symm
    · rename_i hx
      unfold pinned at hx
      push Not at hx
      obtain ⟨i,hi,hn⟩ := hx
      symm
      apply Finset.prod_eq_zero (mem_univ i)
      exact if_pos ⟨hi,hn⟩
  have g (i : V) : (∑ c, f i c) = if i ∈ U then mass p b else 1 := by
    by_cases hi : i ∈ U <;> cases b <;> simp [f,hi,mass]
  simp_rw [h]
  rw [← Fintype.prod_sum]
  simp_rw [g]
  rw [← prod_filter]
  have e : univ.filter (· ∈ U) = U := by ext; simp
  rw [e,prod_const]

lemma expected (p : ℝ) (b : Bool) (n j : ℕ) :
    (∑ x : Finset (Fin n) → Bool,
      law p x * ((#((subsets n j).filter fun u => pinned (u.powersetCard 2) b x) : ℕ) : ℝ)) =
      (n.choose j : ℝ) * (mass p b)^(j.choose 2) := by
  have h (x : Finset (Fin n) → Bool) :
      law p x * ((#((subsets n j).filter fun u => pinned (u.powersetCard 2) b x) : ℕ) : ℝ) =
      ∑ u ∈ subsets n j, if pinned (u.powersetCard 2) b x then law p x else 0 := by
    rw [← sum_filter,sum_const,nsmul_eq_mul,mul_comm]
  simp_rw [h]
  rw [sum_comm]
  have g (u) (hu : u ∈ subsets n j) :
      (∑ x : Finset (Fin n) → Bool, if pinned (u.powersetCard 2) b x then law p x else 0) =
      (mass p b)^(j.choose 2) := by
    rw [event_mass,card_powersetCard,mem_subsets.mp hu]
  rw [sum_congr rfl g,sum_const,nsmul_eq_mul,size_subsets]

end Thin165

open Finset SimpleGraph
namespace Thin165

variable {V : Type} {S : Finset V} {G : SimpleGraph V} {k n : ℕ}

def independent (G : SimpleGraph V) (A : Finset V) :=
  ∀ x ∈ A, ∀ y ∈ A, ¬G.Adj x y

def safe (G : SimpleGraph V) (S : Finset V) (k : ℕ) :=
  ∀ A ⊆ S, independent G A → A.card < k

lemma smaller_indep {A B : Finset V} (h : A ⊆ B) (hb : independent G B) : independent G A :=
  fun x hx y hy => hb x (h hx) y (h hy)

lemma safe_iff [Fintype V] :
    safe G univ k ↔ Gᶜ.CliqueFree k := by
  classical
  constructor
  · intro h A hA
    have h₁ : independent G A := by
      intro x hx y hy hxy
      exact (hA.1 hx hy hxy.ne).2 hxy
    exact (h A (subset_univ _) h₁).ne hA.2
  · intro h A _ hi
    by_contra! hge
    obtain ⟨B,hB,he⟩ := exists_subset_card_eq hge
    exact h B ⟨fun {x} hx {y} hy hne => ⟨hne,hi x (hB hx) y (hB hy)⟩,he⟩

lemma reduce (hg : G.CliqueFree 3) (hs : safe G S (k+1)) (h : S.Nonempty) :
    ∃ T ⊆ S, safe G T k ∧ S.card ≤ T.card + (k+1) := by
  classical
  obtain ⟨x,hx⟩ := h
  let U := S.filter (G.Adj x)
  have hu : U.card < k+1 := by
    apply hs U (filter_subset ..)
    intro y hy z hz h
    exact hg _ (is3Clique_triple_iff.mpr ⟨(mem_filter.mp hy).2,(mem_filter.mp hz).2,h⟩)
  let T := S.filter fun y => y ≠ x ∧ ¬G.Adj x y
  refine ⟨T,filter_subset ..,?_,?_⟩
  · intro A hA hi
    have ht (y) (hy : y ∈ A) : y ≠ x ∧ ¬G.Adj x y := (mem_filter.mp (hA hy)).2
    have hn : x ∉ A := fun h' => (ht _ h').1 rfl
    have hi' : independent G (insert x A) := by
      intro a ha b hb hab
      rcases mem_insert.mp ha with rfl|ha₁ <;> rcases mem_insert.mp hb with rfl|hb₁
      · exact hab.ne rfl
      · exact (ht _ hb₁).2 hab
      · exact (ht _ ha₁).2 hab.symm
      · exact hi _ ha₁ _ hb₁ hab
    have := hs (insert x A) (insert_subset hx (hA.trans (filter_subset ..))) hi'
    rw [card_insert_of_notMem hn] at this
    omega
  · have hsub : S ⊆ T ∪ insert x U := by
      intro a ha
      by_cases he : a = x
      · exact mem_union_right _ (mem_insert.mpr (.inl he))
      by_cases he' : G.Adj x a
      · exact mem_union_right _ (mem_insert_of_mem (mem_filter.mpr ⟨ha,he'⟩))
      exact mem_union_left _ (mem_filter.mpr ⟨ha,he,he'⟩)
    have h₁ := (card_le_card hsub).trans (card_union_le _ _)
    have h₂ := card_insert_le x U
    omega

lemma basic (hg : G.CliqueFree 3) (hs : safe G S k) :
    0 < k ∧ S.card < k*k := by
  have hk := hs ∅ (empty_subset _) (by simp [independent])
  rw [card_empty] at hk
  refine ⟨hk,?_⟩
  induction k generalizing S with
  | zero => omega
  | succ k ih =>
    rcases S.eq_empty_or_nonempty with h|h
    · rw [h,card_empty]; positivity
    obtain ⟨T,_,ht,hc⟩ := reduce hg hs h
    have h₀ := ht ∅ (empty_subset _) (by simp [independent])
    rw [card_empty] at h₀
    have := ih ht h₀
    nlinarith

def win (k n : ℕ) := ∀ G : SimpleGraph (Fin n), G.CliqueFree 3 → ¬safe G univ k

lemma ramsey : classicalRamsey 3 k = sInf {n | win k n} := by
  unfold classicalRamsey graphRamsey
  congr 1
  ext n
  simp only [Set.mem_ofPred_eq, win, ← not_cliqueFree_iff_top_isContained, safe_iff]
  exact forall_congr' (fun G => or_iff_not_imp_left.trans (by simp))

lemma upper (k : ℕ) : win k (k*k) := by
  intro G hg hs
  have h := (basic hg hs).2
  simp at h

lemma achieves (k : ℕ) : win k (classicalRamsey 3 k) := by
  rw [ramsey]
  exact Nat.sInf_mem (s := {n | win k n}) ⟨_,upper k⟩

end Thin165

open Finset SimpleGraph
namespace Thin165

variable {V : Type} {S : Finset V} {G : SimpleGraph V} {k n : ℕ}

lemma fails (hg : G.CliqueFree 3) (hs : safe G S k) (hn : n ≤ S.card) : ¬ win k n := by
  classical
  obtain ⟨U,hu,he⟩ := exists_subset_card_eq hn
  let f : Fin n → V := fun i => ((equivFinOfCardEq he).symm i).val
  have hf : Function.Injective f :=
    Subtype.val_injective.comp (equivFinOfCardEq he).symm.injective
  intro h
  apply h (G.comap f)
  · intro A ha
    obtain ⟨x,y,z,h₁,h₂,h₃,_⟩ := is3Clique_iff.mp ha
    exact hg _ (is3Clique_triple_iff.mpr
      (show G.Adj (f x) (f y) ∧ G.Adj (f x) (f z) ∧ G.Adj (f y) (f z) from ⟨h₁,h₂,h₃⟩))
  · intro A _ hi
    rw [← card_image_of_injective A hf]
    apply hs
    · intro x hx
      obtain ⟨i,_,rfl⟩ := mem_image.mp hx
      exact hu ((equivFinOfCardEq he).symm i).property
    · intro x hx y hy
      obtain ⟨i,hi',rfl⟩ := mem_image.mp hx
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hy
      exact hi i hi' j hj

lemma barrier (hg : G.CliqueFree 3) (hs : safe G S k) : S.card < classicalRamsey 3 k := by
  by_contra! hn
  exact fails hg hs hn (achieves _)

lemma win_iff : win k n ↔ classicalRamsey 3 k ≤ n := by
  constructor
  · intro hw
    rw [ramsey]
    exact Nat.sInf_le (s := {n | win k n}) hw
  · intro hn G hg hs
    have h := barrier hg hs
    rw [card_univ,Fintype.card_fin] at h
    omega

lemma base_lower (hk : 1 ≤ k) : k ≤ classicalRamsey 3 k := by
  have hs : safe (⊥ : SimpleGraph (Fin (k-1))) univ k := by
    intro A _ _
    have h := card_le_univ A
    rw [Fintype.card_fin] at h
    omega
  have h := barrier (cliqueFree_bot (by decide)) hs
  rw [card_univ,Fintype.card_fin] at h
  omega

lemma advance (hk : 1 ≤ k) :
    classicalRamsey 3 (k+1) ≤ classicalRamsey 3 k + (k+1) := by
  rw [← win_iff]
  intro G hg hs
  have h : (univ : Finset (Fin (classicalRamsey 3 k+(k+1)))).Nonempty :=
    ⟨⟨0,by omega⟩, mem_univ _⟩
  obtain ⟨T,_,ht,hc⟩ := reduce hg hs h
  have := barrier hg ht
  rw [card_univ,Fintype.card_fin] at hc
  omega

lemma allowance (hk : 1 ≤ k) (s : ℕ) :
    classicalRamsey 3 (k+s) ≤ classicalRamsey 3 k + s*(k+s) := by
  induction s with
  | zero => simp
  | succ s ih =>
    apply (advance (k := k+s) (by omega)).trans
    nlinarith

end Thin165

open Finset SimpleGraph
namespace Thin165

abbrev Coins (n : ℕ) := Finset (Fin n) → Bool
variable {n k : ℕ}

def graph (x : Coins n) : SimpleGraph (Fin n) where
  Adj a b := a ≠ b ∧ x {a,b} = true
  symm := ⟨fun _ _ h => ⟨h.1.symm,by rw [pair_comm]; exact h.2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

lemma encode (G : SimpleGraph (Fin n)) : ∃ x, graph x = G := by
  classical
  let x := fun e : Finset (Fin n) => decide (∃ a b, e = {a,b} ∧ G.Adj a b)
  refine ⟨x,?_⟩
  ext a b
  simp only [graph,x,decide_eq_true_eq]
  constructor
  · rintro ⟨hne,c,d,h,hadj⟩
    have ha : a = c ∨ a = d := by
      have : a ∈ ({c,d} : Finset (Fin n)) := h ▸ mem_insert_self ..
      simpa using this
    have hb : b = c ∨ b = d := by
      have : b ∈ ({c,d} : Finset (Fin n)) := by rw [← h]; simp
      simpa using this
    rcases ha with rfl|rfl <;> rcases hb with rfl|rfl <;> first | exact hadj | exact hadj.symm | contradiction
  · intro h
    exact ⟨h.ne,_,_,rfl,h⟩

lemma pinned_iff (x : Coins n) (c : Bool) (u : Finset (Fin n)) :
    pinned (u.powersetCard 2) c x ↔ ∀ a ∈ u, ∀ b ∈ u, a ≠ b → x {a,b} = c := by
  constructor
  · intro h a ha b hb hne
    exact h _ (mem_powersetCard.mpr ⟨insert_subset ha (singleton_subset_iff.mpr hb),by simp [hne]⟩)
  · intro h e he
    obtain ⟨hs,hc⟩ := mem_powersetCard.mp he
    obtain ⟨a,b,hne,rfl⟩ := card_eq_two.mp hc
    exact h a (hs (by simp)) b (hs (by simp)) hne

lemma blue (x : Coins n) (u : Finset (Fin n)) :
    pinned (u.powersetCard 2) false x ↔ independent (graph x) u := by
  rw [pinned_iff]
  constructor
  · intro h a ha b hb h'
    exact Bool.false_ne_true ((h _ ha _ hb h'.1).symm.trans h'.2)
  · intro h a ha b hb he
    exact Bool.eq_false_iff.mpr (fun hc => h a ha b hb ⟨he,hc⟩)

lemma red (x : Coins n) (u : Finset (Fin n)) :
    pinned (u.powersetCard 2) true x ↔ (graph x).IsClique (u : Set (Fin n)) := by
  rw [pinned_iff]
  exact ⟨fun h {_} ha {_} hb he => ⟨he,h _ ha _ hb he⟩,
    fun h _ ha _ hb he => (h ha hb he).2⟩

def avoids (x : Coins n) (F : Family n) (c : Bool) : Prop :=
  ∀ A ∈ F, ¬ pinned (A.powersetCard 2) c x

lemma pass_red (x : Coins n) : avoids x (subsets n 3) true ↔ (graph x).CliqueFree 3 := by
  simp only [avoids, mem_subsets, red]
  exact ⟨fun h A ha => h A ha.2 ha.1,fun h A ha hc => h A ⟨hc,ha⟩⟩

lemma pass_blue (x : Coins n) (k : ℕ) :
    avoids x (subsets n k) false ↔ safe (graph x) univ k := by
  simp only [avoids, mem_subsets, blue]
  constructor
  · intro h A _ hi
    by_contra! hge
    obtain ⟨B,hb,he⟩ := exists_subset_card_eq hge
    exact h B he (smaller_indep hb hi)
  · intro h A ha hi
    exact (h A (subset_univ _) hi).ne ha

lemma pass_lift (x : Coins n) {m : ℕ} (hk : k ≤ m) :
    avoids x (tests n k m) false → safe (graph x) univ m := by
  intro h
  apply (pass_blue _ _).mp
  intro A ha hi
  obtain ⟨u,hu,hsub⟩ := (design n k m hk).2.2 A ha
  exact h u hu ((blue x u).mpr (smaller_indep hsub ((blue x A).mp hi)))

end Thin165

open SimpleGraph Finset
namespace Thin165
variable {n k : ℕ}

def faults (x : Coins n) (j : ℕ) (b : Bool) :=
  (subsets n j).filter fun A => pinned (A.powersetCard 2) b x

lemma repair {x : Coins n} (hk : 0 < k) :
    n < classicalRamsey 3 k + ((faults x 3 true).card + (faults x k false).card) := by
  let D := faults x 3 true ∪ faults x k false
  have ne (A : Finset (Fin n)) (ha : A ∈ D) : A.Nonempty := by
    apply card_pos.mp
    rcases mem_union.mp ha with h|h
    · rw [mem_subsets.mp (mem_filter.mp h).1]; decide
    · rw [mem_subsets.mp (mem_filter.mp h).1]; exact hk
  let B := D.attach.image (fun a => a.val.min' (ne _ a.property))
  let U := (univ : Finset (Fin n)) \ B
  have clean (A) (ha : A ⊆ U) (hb : A ∈ D) : False :=
    (mem_sdiff.mp (ha (min'_mem _ (ne A hb)))).2
      (mem_image.mpr ⟨⟨A,hb⟩,mem_attach _ _,rfl⟩)
  let G : SimpleGraph (Fin n) := {
    Adj := fun a b => (graph x).Adj a b ∧ a ∈ U ∧ b ∈ U
    symm := ⟨fun _ _ h => ⟨h.1.symm,h.2.2,h.2.1⟩⟩
    loopless := ⟨fun _ h => h.1.ne rfl⟩ }
  have hg : G.CliqueFree 3 := by
    intro A h
    obtain ⟨a,b,c,h₁,h₂,h₃,rfl⟩ := is3Clique_iff.mp h
    refine clean _ (insert_subset h₁.2.1 (insert_subset h₁.2.2
      (singleton_subset_iff.mpr h₂.2.2))) (mem_union_left _ (mem_filter.mpr
        ⟨mem_subsets.mpr h.2,(red _ _).mpr ?_⟩))
    exact (is3Clique_triple_iff.mpr ⟨h₁.1,h₂.1,h₃.1⟩).1
  have hs : safe G U k := by
    intro A hA hi
    by_contra! hge
    obtain ⟨T,ht,hc⟩ := exists_subset_card_eq hge
    apply clean T (ht.trans hA)
    refine mem_union_right _ (mem_filter.mpr ⟨mem_subsets.mpr hc,(blue _ _).mpr ?_⟩)
    intro a ha b hb h
    exact hi a (ht ha) b (ht hb) ⟨h,hA (ht ha),hA (ht hb)⟩
  have h₁ := barrier hg hs
  have h₂ : B.card ≤ D.card := card_image_le.trans_eq (card_attach ..)
  have h₃ : D.card ≤ _ := card_union_le _ _
  have h₄ : U.card = n - B.card := by rw [show U = univ \ B from rfl,
    card_sdiff_of_subset (subset_univ B),card_univ,Fintype.card_fin]
  omega

lemma random_bound {p : ℝ} (hp : 0 ≤ p) (hq : p ≤ 1) (hk : 0 < k) (n : ℕ) :
    (n : ℝ) ≤ (classicalRamsey 3 k : ℝ) +
       (n.choose 3 : ℝ) * p^3 + (n.choose k : ℝ) * (1-p)^(k.choose 2) := by
  have h (x : Coins n) : law p x * n ≤ law p x * classicalRamsey 3 k +
      law p x * (faults x 3 true).card + law p x * (faults x k false).card := by
    rw [← mul_add, ← mul_add,add_assoc]
    apply mul_le_mul_of_nonneg_left _ (nonnegative hp hq _)
    exact_mod_cast (repair (x := x) hk).le
  have ha := sum_le_sum (s := univ) (fun x _ => h x)
  rw [sum_add_distrib,sum_add_distrib,← sum_mul,← sum_mul,total,one_mul,one_mul] at ha
  unfold faults at ha
  rw [expected,expected] at ha
  exact ha

end Thin165

open SimpleGraph Finset
namespace Thin165

lemma void_estimate {p : ℝ} (hp : p ≤ 1) {n k : ℕ}
    (h : (n : ℝ) ≤ p * (k.choose 2 : ℝ)) :
    (n.choose k : ℝ) * (1-p)^(k.choose 2) ≤ 1 := by
  have h₁ : (n.choose k : ℝ) ≤ (Real.exp 1)^n := by
    have h₂ := Real.add_one_le_exp 1
    have h₃ : (n.choose k : ℝ) ≤ 2^n := by exact_mod_cast Nat.choose_le_two_pow n k
    exact h₃.trans (pow_le_pow_left₀ (by norm_num) (by linarith) n)
  have h₄ : 1 - p ≤ Real.exp (-p) := by linarith [Real.add_one_le_exp (-p)]
  refine (mul_le_mul h₁ (pow_le_pow_left₀ (sub_nonneg.mpr hp) h₄ _)
    (by exact pow_nonneg (sub_nonneg.mpr hp) _) (by positivity)).trans ?_
  rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add, Real.exp_le_one_iff]
  linarith

lemma binom_lo {k : ℕ} (hk : 2 ≤ k) : k*k ≤ 4 * k.choose 2 := by
  rw [Nat.choose_two_right]
  have h : k*(k-1) = k*k-k := Nat.mul_sub_one k k
  by_cases he : k = 2
  · subst k; decide
  have ht : 3 ≤ k := by omega
  have h₁ : k + k + 2 ≤ k*k := by nlinarith
  have h₂ : 4 ≤ k*k := by nlinarith
  rw [h]
  omega

lemma scale {b k : ℕ} (hb : 1 ≤ b) (hk : (32*(b*b))^3 + 1 ≤ k) :
    b*k ≤ classicalRamsey 3 k := by
  have h₀ : 1 ≤ b*b := by nlinarith
  have h₁ : 32 * (b*b) ≤ (32*(b*b))^3 := Nat.le_self_pow (by decide) _
  have h₂ : b ≤ b*b := by nlinarith
  have h₂' : 2 ≤ k := by omega
  have h₃ : 0 < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
  let p : ℝ := 16*b/k
  let n := 2*b*k
  have hp : 0 ≤ p := by unfold p; positivity
  have hq : p ≤ 1 := by
    unfold p; rw [div_le_iff₀ h₃, one_mul]
    exact_mod_cast (show 16*b ≤ k by omega)
  have he : (n : ℝ) * p = 32 * ((b:ℝ)*b) := by
    unfold n p
    push_cast
    field_simp
    ring
  have hred : (n.choose 3 : ℝ) * p^3 ≤ (↑((32*(b*b))^3 : ℕ) : ℝ) := by
    have ht : (n.choose 3 : ℝ) ≤ (n:ℝ)^3 := by exact_mod_cast Nat.choose_le_pow n 3
    apply (mul_le_mul_of_nonneg_right ht (pow_nonneg hp 3)).trans
    rw [← mul_pow,he]
    push_cast
    exact le_rfl
  have hblue : (n : ℝ) ≤ p * (k.choose 2 : ℝ) := by
    have h : (k:ℝ)*k ≤ 4 * (k.choose 2 : ℝ) := by exact_mod_cast binom_lo h₂'
    unfold n p
    push_cast
    rw [div_mul_eq_mul_div, le_div_iff₀ h₃]
    nlinarith [mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α := ℝ) b),
      Nat.cast_nonneg (α := ℝ) (k.choose 2)]
  have h := random_bound hp hq (k := k) (by omega) n
  have hn : (n : ℝ) ≤ classicalRamsey 3 k + (↑((32*(b*b))^3 : ℕ) : ℝ) + 1 :=
    h.trans (add_le_add (add_le_add_right hred _) (void_estimate hq hblue))
  have hm : n ≤ classicalRamsey 3 k + (32*(b*b))^3 + 1 := by exact_mod_cast hn
  have hle := Nat.mul_le_mul_right k hb
  unfold n at hm
  nlinarith

end Thin165

open Finset
namespace Thin165

variable {V : Type} [DecidableEq V] [Fintype V]

def term (A B : Finset V) : ℚ :=
  if Disjoint A B then (1/2 : ℚ)^(A ∪ B).card else 0

lemma joint (A B : Finset V) :
    (∑ x : V → Bool, if pinned A true x ∧ pinned B false x then law (1/2) x else 0) =
    (term A B : ℝ) := by
  by_cases hd : Disjoint A B
  · let f (i : V) (b : Bool) : ℝ :=
      if (i ∈ A ∧ b ≠ true) ∨ (i ∈ B ∧ b ≠ false) then 0 else mass (1/2) b
    have h (x : V → Bool) :
        (if pinned A true x ∧ pinned B false x then law (1/2) x else 0) = ∏ i, f i (x i) := by
      split
      · rename_i hx
        refine prod_congr rfl ?_
        intro i _
        exact (if_neg (fun h => h.elim (fun a => a.2 (hx.1 i a.1))
          (fun a => a.2 (hx.2 i a.1)))).symm
      · rename_i hx
        symm
        rcases not_and_or.mp hx with h|h <;> unfold pinned at h <;> push Not at h <;>
          obtain ⟨i,hi,hn⟩ := h <;> apply Finset.prod_eq_zero (mem_univ i)
        · exact if_pos (.inl ⟨hi,hn⟩)
        · exact if_pos (.inr ⟨hi,hn⟩)
    have g (i : V) : (∑ b, f i b) = if i ∈ A ∪ B then 1/2 else 1 := by
      by_cases ha : i ∈ A
      · have hb := Finset.disjoint_left.mp hd ha
        norm_num [f,mass,ha,hb]
      by_cases hb : i ∈ B <;> norm_num [f,mass,ha,hb]
    simp_rw [h]
    rw [← Fintype.prod_sum]
    simp_rw [g]
    rw [← prod_filter]
    have e : univ.filter (· ∈ A ∪ B) = A ∪ B := by ext; simp
    rw [e,prod_const,term,if_pos hd]
    push_cast
    rfl
  · rw [term,if_neg hd,Rat.cast_zero]
    apply sum_eq_zero
    intro x _
    apply if_neg
    rintro ⟨ha,hb⟩
    exact hd (Finset.disjoint_left.mpr (fun {i} hi hj =>
      Bool.false_ne_true ((hb _ hj).symm.trans (ha _ hi))))

variable {n : ℕ}

def paint (F : Family n) := F.biUnion fun u => u.powersetCard 2

def hits (x : Coins n) (c : Bool) (F : Family n) :=
  F.filter fun A => pinned (A.powersetCard 2) c x

lemma sub_hits {x : Coins n} {c : Bool} {F P : Family n} (hp : P ⊆ F) :
    P ⊆ hits x c F ↔ pinned (paint P) c x := by
  constructor
  · intro h e he
    obtain ⟨A,ha,he⟩ := mem_biUnion.mp he
    exact (mem_filter.mp (h ha)).2 _ he
  · intro h A ha
    exact mem_filter.mpr ⟨hp ha, fun e he => h e (mem_biUnion.mpr ⟨_,ha,he⟩)⟩

lemma sign_sum (x : Coins n) (c : Bool) (F : Family n) :
    (∑ P ∈ F.powerset, if pinned (paint P) c x then (-1 : ℝ)^P.card else 0) =
    if hits x c F = ∅ then 1 else 0 := by
  have e : F.powerset.filter (fun P => pinned (paint P) c x) = (hits x c F).powerset := by
    ext P
    simp only [mem_filter, mem_powerset]
    exact ⟨fun h => (sub_hits h.1).mpr h.2,fun h => by
      have hs : P ⊆ F := h.trans (filter_subset ..)
      exact ⟨hs,(sub_hits hs).mp h⟩⟩
  rw [← sum_filter,e]
  have hh := congrArg (fun y : ℤ => (y : ℝ)) (sum_powerset_neg_one_pow_card (x := hits x c F))
  push_cast at hh
  exact hh

end Thin165

open Finset
namespace Thin165

variable {n : ℕ}

def signed (F H : Family n) : ℚ :=
  ∑ P ∈ F.powerset, ∑ Q ∈ H.powerset,
    (-1:ℚ)^P.card * (-1:ℚ)^Q.card * term (paint P) (paint Q)

lemma sign_hit (x : Coins n) (c : Bool) (F : Family n) :
    hits x c F = ∅ ↔ avoids x F c := by simp [hits,avoids,filter_eq_empty_iff]

lemma signed_eval (F H : Family n) :
    (signed F H : ℝ) =
    ∑ x : Coins n, if hits x true F = ∅ ∧ hits x false H = ∅ then law (1/2) x else 0 := by
  let B (x : Coins n) (c : Bool) (P : Family n) :=
    if pinned (paint P) c x then (-1:ℝ)^P.card else 0
  have ht (P Q : Family n) :
      (-1:ℝ)^P.card * (-1:ℝ)^Q.card * (term (paint P) (paint Q) : ℝ) =
      ∑ x : Coins n, B x true P * B x false Q * law (1/2) x := by
    rw [← joint, mul_sum]
    refine sum_congr rfl ?_
    intro x _
    unfold B
    split_ifs <;> simp_all only [zero_mul,mul_zero,and_true,and_false,not_true_eq_false]
  have hs (x : Coins n) (c : Bool) (L : Family n) :
      ∑ P ∈ L.powerset, B x c P = if hits x c L = ∅ then 1 else 0 := sign_sum x c L
  unfold signed
  push_cast
  simp_rw [ht]
  rw [sum_comm (s := F.powerset)]
  simp_rw [sum_comm (s := F.powerset) (t := (univ : Finset (Coins n)))]
  rw [sum_comm]
  refine sum_congr rfl ?_
  intro x _
  simp_rw [← sum_mul,hs]
  rw [← mul_sum,hs]
  split_ifs <;> simp_all only [zero_mul,mul_zero,one_mul,mul_one,and_true,and_false,
    not_true_eq_false]

lemma nonzero (F H : Family n) :
    signed F H ≠ 0 ↔ ∃ x : Coins n, avoids x F true ∧ avoids x H false := by
  rw [← Rat.cast_ne_zero (α := ℝ),signed_eval]
  constructor
  · intro h
    by_contra! hno
    apply h
    apply sum_eq_zero
    intro x _
    apply if_neg
    rw [sign_hit,sign_hit]
    exact fun hu => hno x hu.1 hu.2
  · rintro ⟨x,hx,hx'⟩
    apply ne_of_gt
    apply sum_pos' _ ⟨x,mem_univ _,?_⟩
    · intro y _
      split
      · exact nonnegative (by norm_num) (by norm_num) _
      exact le_rfl
    rw [if_pos ⟨(sign_hit ..).mpr hx,(sign_hit ..).mpr hx'⟩]
    apply prod_pos
    intro i _
    unfold mass
    split <;> norm_num

end Thin165

open SimpleGraph Finset
namespace Thin165

def sumAt (k s n : ℕ) := signed (subsets n 3) (tests n k (k+s))

def trials (k s : ℕ) :=
  (range ((k+s)*(k+s))).filter fun n => sumAt k s n ≠ 0

lemma between (k s : ℕ) :
    range (classicalRamsey 3 k) ⊆ trials k s ∧
    trials k s ⊆ range (classicalRamsey 3 (k+s)) := by
  have hk : k ≤ k+s := by omega
  constructor
  · intro n hn
    have hl := mem_range.mp hn
    have hu := (win_iff.mp (upper k)).trans (Nat.mul_le_mul hk hk)
    refine mem_filter.mpr ⟨mem_range.mpr (hl.trans_le hu),?_⟩
    have he : ¬win k n := mt win_iff.mp hl.not_ge
    unfold win at he
    push Not at he
    obtain ⟨G,hg,hs⟩ := he
    obtain ⟨x,rfl⟩ := encode G
    exact (nonzero ..).mpr ⟨x,(pass_red x).mpr hg,
      fun A ha => (pass_blue x k).mpr hs A ((design _ _ _ hk).1 ha)⟩
  · intro n hn
    obtain ⟨x,hr,hb⟩ := (nonzero ..).mp (mem_filter.mp hn).2
    have h := barrier ((pass_red _).mp hr) (pass_lift x hk hb)
    rw [card_univ,Fintype.card_fin] at h
    exact mem_range.mpr h

lemma compare (k s : ℕ) :
    classicalRamsey 3 k ≤ (trials k s).card ∧
    (trials k s).card ≤ classicalRamsey 3 (k+s) := by
  obtain ⟨h₁,h₂⟩ := between k s
  simpa using And.intro (card_le_card h₁) (card_le_card h₂)

/-- A deliberately conservative slack based on the elementary alteration estimate. -/
def cost (s : ℕ) := (32*((s*s)*(s*s)))^3 + 1

def slack (k : ℕ) :=
  ((range k).filter fun a => cost (a+1) ≤ k).card

lemma cost_mono : Monotone cost := by
  intro i j hij
  unfold cost
  gcongr

lemma within (k : ℕ) : slack k ≤ k :=
  (card_filter_le _ _).trans_eq (card_range k)

lemma admissible {k : ℕ} (hk : 1 ≤ k) : cost (slack k) ≤ k := by
  by_contra! bad
  have h : ((range k).filter fun a => cost (a+1) ≤ k) ⊆ range (slack k - 1) := by
    intro a ha
    apply mem_range.mpr
    have hh := (mem_filter.mp ha).2
    have : a+1 < slack k := lt_of_not_ge (fun hn => bad.not_ge ((cost_mono hn).trans hh))
    omega
  have h₁ := card_le_card h
  rw [card_range] at h₁
  change slack k ≤ slack k - 1 at h₁
  rw [show slack k = 0 by omega] at bad
  simp [cost] at bad
  omega

open Filter in
lemma diverges : Tendsto slack atTop atTop := by
  apply tendsto_atTop.2
  intro b
  filter_upwards [eventually_ge_atTop (cost b),eventually_ge_atTop b] with k h₁ h₂
  have h : range b ⊆ ((range k).filter fun a => cost (a+1) ≤ k) := by
    intro a ha
    exact mem_filter.mpr ⟨mem_range.mpr ((mem_range.mp ha).trans_le h₂),
      (cost_mono (mem_range.mp ha)).trans h₁⟩
  exact (card_range b).symm.le.trans (card_le_card h)

end Thin165

open SimpleGraph Finset Filter
namespace Thin165

lemma saving (t : ℕ) :
    ∀ᶠ k in atTop, ∀ n < (k+slack k)*(k+slack k),
      (tests n k (k+slack k)).card * k^t ≤ n.choose k := by
  let a := t+3
  filter_upwards [diverges.eventually (eventually_ge_atTop a),
    eventually_ge_atTop (8 * a.factorial)] with k hs hk
  intro n hn
  have hl : 2*(n+1) ≤ 8*k^2 := by
    have h := Nat.mul_le_mul (Nat.add_le_add_left (within k) k)
      (Nat.add_le_add_left (within k) k)
    nlinarith
  have hb : k^a ≤ a.factorial * (k+slack k).choose k := by
    calc
      _ ≤ (k+1)^a := Nat.pow_le_pow_left (by omega) _
      _ ≤ (k+1).ascFactorial a := Nat.pow_succ_le_ascFactorial ..
      _ = a.factorial * (k+a).choose k := by
        rw [Nat.ascFactorial_eq_factorial_mul_choose,Nat.choose_symm_add]
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.choose_le_choose _ (Nat.add_le_add_left hs k))
  have he : 2*(n+1) * k^t ≤ (k+slack k).choose k := by
    apply Nat.le_of_mul_le_mul_left _ (Nat.factorial_pos a)
    refine le_trans ?_ hb
    refine le_trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hl)) ?_
    calc
      _ = (8 * a.factorial) * k^(t+2) := by rw [pow_add]; ring
      _ ≤ k * k^(t+2) := Nat.mul_le_mul_right _ hk
      _ = k^a := by rw [mul_comm, ← pow_succ]
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 2*(n+1) by positivity)
  rw [← mul_assoc,mul_comm _ (tests _ _ _).card, mul_assoc]
  exact (Nat.mul_le_mul_left _ he).trans (design _ _ _ (Nat.le_add_right k _)).2.1

lemma error {k : ℕ} (hk : 1 ≤ k) (hs : 1 ≤ slack k) :
    classicalRamsey 3 k ≤ (trials k (slack k)).card ∧
    slack k * (trials k (slack k)).card ≤ (slack k+2)*classicalRamsey 3 k := by
  have hl := scale (b := slack k * slack k)
    (show 1 ≤ slack k * slack k by nlinarith) (admissible hk)
  obtain ⟨ha,hb⟩ := compare k (slack k)
  refine ⟨ha, (Nat.mul_le_mul_left _ (hb.trans (allowance hk _))).trans ?_⟩
  have h := Nat.mul_le_mul_left (slack k * slack k) (within k)
  nlinarith

end Thin165

open SimpleGraph Filter Asymptotics
open scoped Topology
namespace Thin165

def estimate (k : ℕ) := (trials k (slack k)).card

lemma accuracy :
    (fun k => (estimate k : ℝ)) ~[atTop] (fun k => (classicalRamsey 3 k : ℝ)) := by
  have h : Tendsto (fun k => (2:ℝ) / slack k) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp diverges)
  apply isEquivalent_of_tendsto_one
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (g := fun _ => (1:ℝ))
    (h := fun k => 1 + 2 / (slack k : ℝ)) tendsto_const_nhds ?_ ?_ ?_
  · simpa using (tendsto_const_nhds (x := (1:ℝ))).add h
  · filter_upwards [eventually_ge_atTop 1] with k hk
    have hr : (0:ℝ) < classicalRamsey 3 k := by
      exact_mod_cast (show 0 < classicalRamsey 3 k from hk.trans (base_lower hk))
    change (1:ℝ) ≤ (estimate k : ℝ) / classicalRamsey 3 k
    rw [le_div_iff₀ hr,one_mul]
    exact_mod_cast (compare k (slack k)).1
  · filter_upwards [eventually_ge_atTop 1, diverges.eventually (eventually_ge_atTop 1)]
      with k hk hs
    have hr : (0:ℝ) < classicalRamsey 3 k := by
      exact_mod_cast (show 0 < classicalRamsey 3 k from hk.trans (base_lower hk))
    have hp : (0:ℝ) < slack k := by exact_mod_cast (show 0 < slack k from hs)
    have he : (slack k : ℝ)*estimate k ≤ ((slack k:ℝ)+2)*classicalRamsey 3 k := by
      exact_mod_cast (error hk hs).2
    change (estimate k : ℝ) / classicalRamsey 3 k ≤ 1 + 2 / (slack k:ℝ)
    field_simp
    nlinarith

end Thin165

noncomputable def OMA.answer (k : ℕ) : ℝ := Thin165.estimate k

theorem OMA.solution : Erdos165.erdos_165.answer = OMA.answer → type_of% @Erdos165.erdos_165 := by
  intro h
  rw [h]
  exact Thin165.accuracy.symm
