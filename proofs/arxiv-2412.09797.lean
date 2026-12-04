import OMAStatements.S_arxiv_2412_09797
import Mathlib.Algebra.BigOperators.Group.List.Lemmas

namespace OMA.ArXiv241209797

open OMA.S_arxiv_2412_09797

theorem eval_append {G : Type} [Monoid G] (σ : ℕ → G) (u v : List ℕ) :
    eval σ (u ++ v) = eval σ u * eval σ v := by
  simp only [eval, List.map_append, List.prod_append]

theorem eval_cons {G : Type} [Monoid G] (σ : ℕ → G) (i : ℕ) (w : List ℕ) :
    eval σ (i :: w) = σ i * eval σ w := rfl

theorem move_left {G : Type} [Monoid G] (σ : ℕ → G) (u v : List ℕ) (j : ℕ)
    (h : ∀ i ∈ u, σ i * σ j = σ j * σ i) :
    eval σ (u ++ j :: v) = eval σ (j :: (u ++ v)) := by
  have hc : Commute (eval σ u) (σ j) := by
    apply Commute.list_prod_left
    intro x hx
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
    exact h i hi
  simp only [eval_append, eval_cons, ← mul_assoc, hc.eq]

theorem range_snoc (k : ℕ) :
    List.range' 1 (k + 1) = List.range' 1 k ++ [k + 1] := by
  simpa only [one_mul, Nat.add_comm 1 k] using
    (List.range'_concat (s := 1) (n := k) (step := 1))

theorem letters_in_range {s k N : ℕ} (hs : 1 ≤ s) (hsk : s + k ≤ N + 1) :
    ∀ i ∈ List.range' s k, 1 ≤ i ∧ i ≤ N := by
  intro i hi
  have := List.mem_range'_1.mp hi
  omega

theorem one_after_head (n a k : ℕ) (t : List ℕ)
    (ha : 1 < a) (hk : 1 ≤ k) (ht : 1 ∉ t) :
    outcome n (a :: (List.range' 1 k ++ t)) := by
  cases k with
  | zero => omega
  | succ k =>
    refine Or.inr (Or.inr ⟨[a], List.range' 2 k ++ t, ?_, by simp, by simp [ha.ne], ?_⟩)
    · rw [List.range'_succ]
      rfl
    · rw [List.mem_append, not_or]
      exact ⟨fun h => by have := List.mem_range'_1.mp h; omega, ht⟩

theorem split_range {j k : ℕ} (hj : 1 ≤ j) (hjk : j < k) :
    List.range' 1 k =
      List.range' 1 (j - 1) ++ j :: (j + 1) :: List.range' (j + 2) (k - (j + 1)) := by
  have hstart : 1 + (j - 1) = j := by omega
  have hlen : (j - 1) + (k - (j + 1) + 1 + 1) = k := by omega
  have h := List.range'_append (s := 1) (m := j - 1) (n := k - (j + 1) + 1 + 1)
    (step := 1)
  rw [one_mul, hstart, hlen, List.range'_succ, List.range'_succ] at h
  exact h.symm

theorem forward {G : Type} [Monoid G] (n : ℕ) (σ : ℕ → G)
    (comm : ∀ i j, 1 ≤ i → j ≤ 2 * n → i + 2 ≤ j → σ i * σ j = σ j * σ i)
    (braid : ∀ i, 1 ≤ i → i + 1 ≤ 2 * n →
      σ i * σ (i + 1) * σ i = σ (i + 1) * σ i * σ (i + 1))
    (t : List ℕ) (k : ℕ) (hk : 1 ≤ k) (hkn : k ≤ 2 * n)
    (ht : ∀ i ∈ t, 1 < i ∧ i ≤ 2 * n) :
    ∃ w, (∀ i ∈ w, 1 ≤ i ∧ i ≤ 2 * n) ∧ w.length = k + t.length ∧
      eval σ w = eval σ (List.range' 1 k ++ t) ∧ outcome n w := by
  induction t generalizing k with
  | nil =>
    exact ⟨List.range' 1 k, letters_in_range (by omega) (by omega),
      by simp, by simp, Or.inl ⟨k, hk, hkn, rfl⟩⟩
  | cons j rest ih =>
    obtain ⟨hj, hjn⟩ := ht j (List.mem_cons_self ..)
    have hr : ∀ i ∈ rest, 1 < i ∧ i ≤ 2 * n :=
      fun i hi => ht i (List.mem_cons_of_mem _ hi)
    have hr' (i : ℕ) (hi : i ∈ rest) : 1 ≤ i ∧ i ≤ 2 * n :=
      ⟨(hr i hi).1.le, (hr i hi).2⟩
    have hrest : 1 ∉ rest := fun hi => (lt_irrefl 1) (hr 1 hi).1
    have hinit : ∀ i ∈ List.range' 1 k, 1 ≤ i ∧ i ≤ 2 * n :=
      letters_in_range (by omega) (by omega)
    by_cases hnext : j = k + 1
    · subst j
      obtain ⟨w, hw, hlen, he, ho⟩ := ih (k + 1) (by omega) hjn hr
      rw [range_snoc, List.append_assoc] at he
      exact ⟨w, hw, by simp only [List.length_cons]; omega, he, ho⟩
    by_cases hlast : j = k
    · subst j
      have hs : List.range' 1 k = List.range' 1 (k - 1) ++ [k] := by
        simpa only [Nat.sub_add_cancel hk] using range_snoc (k - 1)
      refine ⟨List.range' 1 k ++ k :: rest, ?_, by simp, rfl,
        Or.inr (Or.inl ⟨List.range' 1 (k - 1), rest, k, hj, hjn, ?_⟩)⟩
      · simpa only [List.forall_mem_append, List.forall_mem_cons] using
          And.intro hinit (And.intro (And.intro hj.le hjn) hr')
      · rw [hs, List.append_assoc]
        rfl
    by_cases hfar : k + 2 ≤ j
    · refine ⟨j :: (List.range' 1 k ++ rest), ?_, ?_, ?_,
        one_after_head n j k rest hj hk hrest⟩
      · simpa only [List.forall_mem_append, List.forall_mem_cons] using
          And.intro (And.intro hj.le hjn) (And.intro hinit hr')
      · simp only [List.length_cons, List.length_append, List.length_range']
        omega
      · symm
        apply move_left
        intro i hi
        have := List.mem_range'_1.mp hi
        exact comm i j (by omega) hjn (by omega)
    have hjk : j < k := by omega
    have hjnext : j + 1 ≤ 2 * n := by omega
    let u := List.range' 1 (j - 1)
    let v := List.range' (j + 2) (k - (j + 1))
    have hu : ∀ i ∈ u, 1 ≤ i ∧ i ≤ 2 * n :=
      letters_in_range (by omega) (by omega)
    have hv : ∀ i ∈ v, 1 ≤ i ∧ i ≤ 2 * n :=
      letters_in_range (by omega) (by omega)
    have hmove : eval σ (v ++ j :: rest) = eval σ (j :: (v ++ rest)) := by
      apply move_left
      intro i hi
      have := List.mem_range'_1.mp hi
      exact (comm j i hj.le (hv i hi).2 (by omega)).symm
    refine ⟨(j + 1) :: (u ++ j :: (j + 1) :: (v ++ rest)), ?_, ?_, ?_, ?_⟩
    · simp only [List.forall_mem_append, List.forall_mem_cons]
      exact ⟨⟨by omega, hjnext⟩, hu, ⟨hj.le, hjn⟩, ⟨by omega, hjnext⟩, hv, hr'⟩
    · simp only [u, v, List.length_cons, List.length_append, List.length_range']
      omega
    · symm
      calc
        eval σ (List.range' 1 k ++ j :: rest) =
            eval σ (u ++ j :: (j + 1) :: (v ++ j :: rest)) := by
          rw [split_range hj.le hjk]
          simp only [u, v, List.append_assoc, List.cons_append]
        _ = eval σ (u ++ j :: (j + 1) :: j :: (v ++ rest)) := by
          simp only [eval_append]
          exact congrArg (fun x => eval σ u * (σ j * (σ (j + 1) * x))) hmove
        _ = eval σ (u ++ (j + 1) :: j :: (j + 1) :: (v ++ rest)) := by
          simp only [eval_append]
          congr 1
          simp only [eval_cons, ← mul_assoc, braid j hj.le hjnext]
        _ = eval σ ((j + 1) :: (u ++ j :: (j + 1) :: (v ++ rest))) := by
          apply move_left
          intro i hi
          have := List.mem_range'_1.mp hi
          exact comm i (j + 1) (by omega) hjnext (by omega)
    · apply one_after_head n (j + 1) (j - 1) _ (by omega) (by omega)
      simp only [List.mem_cons, List.mem_append, not_or]
      exact ⟨by omega, by omega, fun h => by have := List.mem_range'_1.mp h; omega, hrest⟩

theorem eval_op {G : Type} [Monoid G] (σ : ℕ → G) (w : List ℕ) :
    MulOpposite.unop (eval (fun i => MulOpposite.op (σ i)) w) = eval σ w.reverse := by
  simp only [eval, MulOpposite.unop_list_prod, List.map_map, Function.comp_def,
    MulOpposite.unop_op, List.map_reverse]

end OMA.ArXiv241209797

open OMA.S_arxiv_2412_09797 OMA.ArXiv241209797

theorem OMA.solution : type_of% @OMA.S_arxiv_2412_09797.main := by
  intro G _ n σ comm braid hn t ht
  have hstart : List.range' 1 1 = [1] := rfl
  constructor
  · obtain ⟨w, hw, hlen, he, ho⟩ := forward n σ comm braid t 1 (by omega) hn ht
    rw [hstart] at he
    exact ⟨w, hw, by omega, he, ho⟩
  · let τ := fun i => MulOpposite.op (σ i)
    have comm_op (i j : ℕ) (hi : 1 ≤ i) (hj : j ≤ 2 * n) (hij : i + 2 ≤ j) :
        τ i * τ j = τ j * τ i := by
      apply MulOpposite.unop_injective
      simpa only [τ, MulOpposite.unop_mul, MulOpposite.unop_op] using (comm i j hi hj hij).symm
    have braid_op (i : ℕ) (hi : 1 ≤ i) (hj : i + 1 ≤ 2 * n) :
        τ i * τ (i + 1) * τ i = τ (i + 1) * τ i * τ (i + 1) := by
      apply MulOpposite.unop_injective
      simpa only [τ, MulOpposite.unop_mul, MulOpposite.unop_op, mul_assoc] using braid i hi hj
    have ht_rev : ∀ i ∈ t.reverse, 1 < i ∧ i ≤ 2 * n :=
      fun i hi => ht i (List.mem_reverse.mp hi)
    obtain ⟨w, hw, hlen, he, ho⟩ :=
      forward n τ comm_op braid_op t.reverse 1 (by omega) hn ht_rev
    rw [hstart] at he
    change eval τ w = eval τ (1 :: t.reverse) at he
    have he_rev := congrArg MulOpposite.unop he
    simp only [τ, eval_op, List.reverse_cons, List.reverse_reverse] at he_rev
    simp only [List.length_reverse] at hlen
    exact ⟨w.reverse, fun i hi => hw i (List.mem_reverse.mp hi),
      by rw [List.length_reverse]; omega, he_rev, by simpa only [List.reverse_reverse] using ho⟩
