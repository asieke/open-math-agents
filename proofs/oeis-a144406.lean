import OMAStatements.S_oeis_a144406

open OMA.S_oeis_a144406

namespace OMA.A144406Proof

lemma compStep (n k : ℕ) (l : List ℕ) :
    l ∈ boundedComps n (k + 1) ↔ ∃ p ∈ Finset.Icc 1 (min n (k + 1)),
      ∃ t ∈ boundedComps n (k + 1 - p), p :: t = l := by
  rw [boundedComps, Finset.mem_biUnion]
  apply exists_congr
  intro p
  constructor
  · rintro ⟨hp, h⟩
    exact ⟨hp, Finset.mem_image.mp (by simpa only [dif_pos (Finset.mem_Icc.mp hp).1] using h)⟩
  · rintro ⟨hp, h⟩
    exact ⟨hp, by simpa only [dif_pos (Finset.mem_Icc.mp hp).1] using Finset.mem_image.mpr h⟩

lemma compMem (n k : ℕ) (l : List ℕ) :
    l ∈ boundedComps n k ↔ l.sum = k ∧ ∀ x ∈ l, 1 ≤ x ∧ x ≤ n := by
  induction l generalizing k with
  | nil =>
    cases k with
    | zero => simp [boundedComps]
    | succ k => simp [compStep]
  | cons a l ih =>
    cases k with
    | zero =>
      rw [boundedComps]
      simp only [Finset.mem_singleton, List.cons_ne_nil, false_iff, List.sum_cons,
        List.forall_mem_cons]
      omega
    | succ k =>
      rw [compStep]
      simp only [List.cons.injEq, Finset.mem_Icc, le_min_iff, List.sum_cons,
        List.forall_mem_cons]
      constructor
      · rintro ⟨p, ⟨hp, hpn, hpk⟩, t, ht, rfl, rfl⟩
        obtain ⟨hs, hb⟩ := (ih _).mp ht
        exact ⟨by omega, ⟨hp, hpn⟩, hb⟩
      · rintro ⟨hs, ⟨ha, han⟩, hb⟩
        exact ⟨a, ⟨ha, han, by omega⟩, l, (ih _).mpr ⟨by omega, hb⟩, rfl, rfl⟩

-- A pair records the lists on either side of a chosen occurrence of 1.
def splits : List ℕ → Finset (List ℕ × List ℕ)
  | [] => ∅
  | a :: l =>
    let rest := (splits l).image fun p => (a :: p.1, p.2)
    if a = 1 then insert ([], l) rest else rest

lemma memSplits (l u v : List ℕ) :
    (u,v) ∈ splits l ↔ l = u ++ 1 :: v := by
  induction l generalizing u with
  | nil => cases u <;> simp [splits]
  | cons a l ih =>
    cases u with
    | nil =>
      by_cases h : a = 1
      · simpa [splits, h] using (eq_comm (a := v) (b := l))
      · simp [splits, h]
    | cons b u =>
      by_cases h : a = 1 <;>
        simp [splits, h, ih, and_comm]

lemma cardSplits (l : List ℕ) : (splits l).card = l.count 1 := by
  induction l with
  | nil => simp [splits]
  | cons a l ih =>
    have hinj : Function.Injective (fun p : List ℕ × List ℕ => (a :: p.1, p.2)) := by
      rintro ⟨u,v⟩ ⟨w,z⟩ h
      simpa using h
    by_cases ha : a = 1
    · have hnew : ([],l) ∉ (splits l).image (fun p => (a :: p.1,p.2)) := by simp
      rw [splits, if_pos ha, Finset.card_insert_of_notMem hnew,
        Finset.card_image_of_injective _ hinj, ih]
      simp [ha]
    · simp [splits, ha, Finset.card_image_of_injective _ hinj, ih]

def marked (j : ℕ) : Finset (List ℕ × List ℕ) :=
  (boundedComps (j + 1) (j + 1)).biUnion splits

lemma cardMarked (j : ℕ) : (marked j).card = a045623 j := by
  unfold marked a045623
  rw [Finset.card_biUnion]
  · simp only [cardSplits]
  · intro a _ b _ hab
    apply Finset.disjoint_left.mpr
    rintro ⟨u,v⟩ ha hb
    exact hab ((memSplits _ _ _).mp ha |>.trans ((memSplits _ _ _).mp hb).symm)

lemma freeMem (k : ℕ) (l : List ℕ) :
    l ∈ boundedComps k k ↔ l.sum = k ∧ ∀ x ∈ l, 1 ≤ x := by
  rw [compMem]
  constructor
  · rintro ⟨hs, hb⟩
    exact ⟨hs, fun x hx => (hb x hx).1⟩
  · rintro ⟨hs, hb⟩
    exact ⟨hs, fun x hx => ⟨hb x hx, hs ▸ List.le_sum_of_mem hx⟩⟩

lemma memMarked (j : ℕ) (u v : List ℕ) :
    (u,v) ∈ marked j ↔ u.sum + v.sum = j ∧ ∀ x ∈ u ++ v, 1 ≤ x := by
  simp only [marked, Finset.mem_biUnion, memSplits, exists_eq_right,
    freeMem, List.sum_append, List.sum_cons, List.forall_mem_append, List.forall_mem_cons,
    le_refl, true_and]
  apply and_congr_left
  intro _
  omega

lemma monoComps (n k : ℕ) : boundedComps n k ⊆ boundedComps (n + 1) k := by
  intro l hl
  obtain ⟨hs,hb⟩ := (compMem _ _ _).mp hl
  exact (compMem _ _ _).mpr ⟨hs, fun x hx => ⟨(hb x hx).1, Nat.le_succ_of_le (hb x hx).2⟩⟩

def enlarge (n : ℕ) (p : List ℕ × List ℕ) : List ℕ :=
  p.1 ++ (n + 1) :: p.2

-- The index of the enlarged part recovers the length of the left list.
lemma enlargeInj (n j : ℕ) (hj : j ≤ n) :
    Set.InjOn (enlarge n) (marked j) := by
  rintro ⟨u,v⟩ huv ⟨w,z⟩ hwz he
  have hfree (a b : List ℕ) (h : (a,b) ∈ marked j) : n + 1 ∉ a := by
    intro hx
    have hle := List.le_sum_of_mem hx
    have hsum := ((memMarked j a b).mp h).1
    omega
  change u ++ (n + 1) :: v = w ++ (n + 1) :: z at he
  have heq := congrArg (List.idxOf (n + 1)) he
  simp only [List.idxOf_append_of_notMem (hfree _ _ huv),
    List.idxOf_append_of_notMem (hfree _ _ hwz), List.idxOf_cons_self, Nat.add_zero] at heq
  obtain ⟨rfl, ht⟩ := List.append_inj he heq
  simpa using ht

-- Removing a part of size n + 1 leaves total j in the two remaining lists.
lemma enlargeImage (n j : ℕ) (hj : j ≤ n) :
    (marked j).image (enlarge n) =
      boundedComps (n + 1) (n + 1 + j) \ boundedComps n (n + 1 + j) := by
  ext l
  rw [Finset.mem_image, Finset.mem_sdiff]
  constructor
  · rintro ⟨⟨u,v⟩, hp, rfl⟩
    obtain ⟨hs,hpos⟩ := (memMarked j u v).mp hp
    have hb (x : ℕ) (hx : x ∈ u ++ v) : 1 ≤ x ∧ x ≤ n + 1 := by
      have hle := List.le_sum_of_mem hx
      rw [List.sum_append, hs] at hle
      exact ⟨hpos x hx, by omega⟩
    simp only [enlarge, compMem, List.sum_append, List.sum_cons, List.forall_mem_append,
      List.forall_mem_cons]
    refine ⟨⟨by omega, fun x hx => hb x (List.mem_append_left _ hx),
      ⟨by omega, by omega⟩, fun x hx => hb x (List.mem_append_right _ hx)⟩, ?_⟩
    omega
  · rintro ⟨hbig,hsmall⟩
    obtain ⟨hs,hb⟩ := (compMem _ _ _).mp hbig
    have hpart : n + 1 ∈ l := by
      by_contra h
      apply hsmall
      refine (compMem _ _ _).mpr ⟨hs, fun x hx => ?_⟩
      have hne : x ≠ n + 1 := fun e => h (e ▸ hx)
      have hx' := hb x hx
      exact ⟨hx'.1, by omega⟩
    obtain ⟨u,v,rfl⟩ := List.append_of_mem hpart
    refine ⟨(u,v), (memMarked _ _ _).mpr ⟨?_, ?_⟩, rfl⟩
    · simp only [List.sum_append, List.sum_cons] at hs
      omega
    · intro x hx
      apply (hb x _).1
      simpa using (List.mem_append.mp hx).imp_right (Or.inr : x ∈ v → x = n + 1 ∨ x ∈ v)

lemma rowDiff (n j : ℕ) (hj : j ≤ n) :
    a144406Array (n + 1) (n + 1 + j) - a144406Array n (n + 1 + j) = a045623 j := by
  unfold a144406Array
  rw [← Finset.card_sdiff_of_subset (monoComps _ _), ← enlargeImage n j hj,
    Finset.card_image_of_injOn (enlargeInj n j hj), cardMarked]

end OMA.A144406Proof

open OMA.A144406Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a144406.main := by
  refine ⟨?_, fun j n _ hj => rowDiff n j hj, ?_⟩
  · intro n k _ hk
    unfold a144406Array
    congr 1
    apply Finset.Subset.antisymm _ (monoComps _ _)
    intro l hl
    obtain ⟨hs,hb⟩ := (compMem _ _ _).mp hl
    exact (compMem _ _ _).mpr ⟨hs, fun x hx =>
      ⟨(hb x hx).1, (List.le_sum_of_mem hx).trans (hs ▸ hk)⟩⟩
  · intro j
    apply tendsto_atTop_of_eventually_const (i₀ := j)
    intro n hn
    unfold a144406Array
    rw [Int.natAbs_natCast_sub_natCast_of_ge (Finset.card_le_card (monoComps n (n + 1 + j)))]
    exact rowDiff n j hn
