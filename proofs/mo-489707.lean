import OMAStatements.S_mo_489707

namespace OMA.W489707

def vtx {n : ℕ} (x : Fin n → ℕ) (A : Finset (Fin n)) : Fin n → ℕ :=
  fun i => if i ∈ A then x i + 1 else x i

def cnt {n : ℕ} (ℓ : (Fin n → ℕ) → ℕ) : ℕ → Finset (Fin n) → (Fin n → ℕ) → ZMod 2
  | 0, _, x => if ℓ x = 0 then 1 else 0
  | k+1, S, x => if (∀ A ∈ S.powerset, ℓ (vtx x A) ≤ k+1) then
        ∑ i ∈ S, (cnt ℓ k (S.erase i) x + cnt ℓ k (S.erase i) (vtx x {i})) else 0

lemma vtx_empty {n : ℕ} (x : Fin n → ℕ) : vtx x ∅ = x := by
  funext i; simp [vtx]

lemma vtx_vtx {n : ℕ} (x : Fin n → ℕ) (i : Fin n) (A : Finset (Fin n)) (hi : i ∉ A) :
    vtx (vtx x {i}) A = vtx x (insert i A) := by
  funext j
  by_cases hj : j = i
  · subst hj; simp [vtx, hi]
  · by_cases hjA : j ∈ A <;> simp [vtx, hj, hjA]

lemma vtx_comm {n : ℕ} (x : Fin n → ℕ) (i j : Fin n) :
    vtx (vtx x {i}) {j} = vtx (vtx x {j}) {i} := by
  funext l
  simp only [vtx, Finset.mem_singleton]
  split_ifs <;> rfl

lemma vtx_update {n : ℕ} (y : Fin n → ℕ) (i : Fin n) (t : ℕ) :
    vtx (Function.update y i t) {i} = Function.update y i (t+1) := by
  funext j
  by_cases hj : j = i
  · subst hj; simp [vtx]
  · simp [vtx, hj]

lemma sum_offdiag_symm {α : Type*} [DecidableEq α] (S : Finset α) (c : α → α → ZMod 2)
    (hc : ∀ i j, c i j = c j i) : ∑ i ∈ S, ∑ j ∈ S.erase i, c i j = 0 := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert a S ha ih =>
    rw [Finset.sum_insert ha, Finset.erase_insert ha]
    have h2 : ∀ i ∈ S, ∑ j ∈ (insert a S).erase i, c i j = c i a + ∑ j ∈ S.erase i, c i j := by
      intro i hi
      have hia : i ≠ a := fun h => ha (h ▸ hi)
      rw [Finset.erase_insert_of_ne hia.symm, Finset.sum_insert]
      simp [ha]
    rw [Finset.sum_congr rfl h2, Finset.sum_add_distrib, ih, add_zero]
    have h3 : ∑ i ∈ S, c i a = ∑ j ∈ S, c a j := Finset.sum_congr rfl (fun i _ => hc i a)
    rw [h3]
    exact CharTwo.add_self_eq_zero _

lemma cnt_sum_zero {n : ℕ} (ℓ : (Fin n → ℕ) → ℕ) (k : ℕ) (S : Finset (Fin n)) (x : Fin n → ℕ)
    (h : ∀ A ∈ S.powerset, ℓ (vtx x A) ≤ k) :
    ∑ i ∈ S, (cnt ℓ k (S.erase i) x + cnt ℓ k (S.erase i) (vtx x {i})) = 0 := by
  cases k with
  | zero =>
    apply Finset.sum_eq_zero
    intro i hi
    have hx : ℓ x = 0 := by
      have := h ∅ (by simp)
      rw [vtx_empty] at this
      omega
    have hxi : ℓ (vtx x {i}) = 0 := by
      have := h {i} (by simpa using hi)
      omega
    simp only [cnt, hx, hxi, if_true]
    exact CharTwo.add_self_eq_zero _
  | succ k =>
    have e1 : ∀ i ∈ S, cnt ℓ (k+1) (S.erase i) x = ∑ j ∈ S.erase i,
        (cnt ℓ k ((S.erase i).erase j) x + cnt ℓ k ((S.erase i).erase j) (vtx x {j})) := by
      intro i hi
      rw [cnt, if_pos]
      intro A hA
      apply h
      rw [Finset.mem_powerset] at hA ⊢
      exact hA.trans (Finset.erase_subset _ _)
    have e2 : ∀ i ∈ S, cnt ℓ (k+1) (S.erase i) (vtx x {i}) = ∑ j ∈ S.erase i,
        (cnt ℓ k ((S.erase i).erase j) (vtx x {i})
          + cnt ℓ k ((S.erase i).erase j) (vtx (vtx x {i}) {j})) := by
      intro i hi
      rw [cnt, if_pos]
      intro A hA
      rw [Finset.mem_powerset] at hA
      have hiA : i ∉ A := fun hh => (Finset.mem_erase.1 (hA hh)).1 rfl
      rw [vtx_vtx x i A hiA]
      apply h
      rw [Finset.mem_powerset]
      intro a ha
      rcases Finset.mem_insert.1 ha with rfl | ha
      · exact hi
      · exact Finset.mem_of_mem_erase (hA ha)
    have e3 : ∑ i ∈ S, (cnt ℓ (k+1) (S.erase i) x + cnt ℓ (k+1) (S.erase i) (vtx x {i}))
        = ∑ i ∈ S, ∑ j ∈ S.erase i,
          (fun i j => (cnt ℓ k ((S.erase i).erase j) x + cnt ℓ k ((S.erase i).erase j) (vtx x {j}))
            + (cnt ℓ k ((S.erase i).erase j) (vtx x {i})
              + cnt ℓ k ((S.erase i).erase j) (vtx (vtx x {i}) {j}))) i j := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [e1 i hi, e2 i hi, ← Finset.sum_add_distrib]
    rw [e3]
    apply sum_offdiag_symm
    intro i j
    show (cnt ℓ k ((S.erase i).erase j) x + cnt ℓ k ((S.erase i).erase j) (vtx x {j}))
            + (cnt ℓ k ((S.erase i).erase j) (vtx x {i})
              + cnt ℓ k ((S.erase i).erase j) (vtx (vtx x {i}) {j}))
        = (cnt ℓ k ((S.erase j).erase i) x + cnt ℓ k ((S.erase j).erase i) (vtx x {i}))
            + (cnt ℓ k ((S.erase j).erase i) (vtx x {j})
              + cnt ℓ k ((S.erase j).erase i) (vtx (vtx x {j}) {i}))
    rw [Finset.erase_right_comm, vtx_comm x i j]
    abel

lemma cnt_labels {n : ℕ} (ℓ : (Fin n → ℕ) → ℕ) : ∀ (k : ℕ) (S : Finset (Fin n)) (x : Fin n → ℕ),
    cnt ℓ k S x ≠ 0 → ∀ j ≤ k, ∃ A ∈ S.powerset, ℓ (vtx x A) = j := by
  intro k
  induction k with
  | zero =>
    intro S x hx j hj
    refine ⟨∅, by simp, ?_⟩
    rw [vtx_empty]
    by_contra hne
    apply hx
    have h0 : ¬ ℓ x = 0 := by omega
    simp [cnt, h0]
  | succ k ih =>
    intro S x hx j hj
    rw [cnt] at hx
    by_cases hA : ∀ A ∈ S.powerset, ℓ (vtx x A) ≤ k+1
    · rw [if_pos hA] at hx
      by_cases hjk : j = k+1
      · subst hjk
        by_contra hno
        push Not at hno
        apply hx
        apply cnt_sum_zero
        intro A hA'
        have := hA A hA'
        have := hno A hA'
        omega
      · have hj' : j ≤ k := by omega
        obtain ⟨i, hi, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hx
        have hor : cnt ℓ k (S.erase i) x ≠ 0 ∨ cnt ℓ k (S.erase i) (vtx x {i}) ≠ 0 := by
          by_contra hcon
          push Not at hcon
          apply hne
          rw [hcon.1, hcon.2, add_zero]
        rcases hor with h1 | h1
        · obtain ⟨A, hA', hl⟩ := ih _ _ h1 j hj'
          refine ⟨A, ?_, hl⟩
          rw [Finset.mem_powerset] at hA' ⊢
          exact hA'.trans (Finset.erase_subset _ _)
        · obtain ⟨A, hA', hl⟩ := ih _ _ h1 j hj'
          rw [Finset.mem_powerset] at hA'
          have hiA : i ∉ A := fun hh => (Finset.mem_erase.1 (hA' hh)).1 rfl
          rw [vtx_vtx x i A hiA] at hl
          refine ⟨insert i A, ?_, hl⟩
          rw [Finset.mem_powerset]
          intro a ha
          rcases Finset.mem_insert.1 ha with rfl | ha
          · exact hi
          · exact Finset.mem_of_mem_erase (hA' ha)
    · rw [if_neg hA] at hx
      exact absurd rfl hx

lemma sum_pi_split {n : ℕ} (s : Fin n → Finset ℕ) (i : Fin n) (c : ℕ)
    (F : (Fin n → ℕ) → ZMod 2) :
    ∑ x ∈ Fintype.piFinset s, F x =
      ∑ y ∈ Fintype.piFinset (Function.update s i {c}), ∑ t ∈ s i, F (Function.update y i t) := by
  rw [← Finset.sum_product' (s := Fintype.piFinset (Function.update s i {c})) (t := s i)
    (f := fun y t => F (Function.update y i t))]
  symm
  refine Finset.sum_nbij' (fun p => Function.update p.1 i p.2)
    (fun x => (Function.update x i c, x i)) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨y, t⟩ hp
    simp only [Finset.mem_product, Fintype.mem_piFinset] at hp ⊢
    intro j
    by_cases hj : j = i
    · subst hj; simpa using hp.2
    · have := hp.1 j
      rw [Function.update_of_ne hj] at this ⊢
      exact this
  · intro x hx
    simp only [Finset.mem_product, Fintype.mem_piFinset] at hx ⊢
    refine ⟨fun j => ?_, hx i⟩
    by_cases hj : j = i
    · subst hj; simp
    · rw [Function.update_of_ne hj, Function.update_of_ne hj]
      exact hx j
  · rintro ⟨y, t⟩ hp
    simp only [Finset.mem_product, Fintype.mem_piFinset] at hp
    have hyi : y i = c := by simpa using hp.1 i
    simp [← hyi]
  · intro x hx
    simp
  · rintro ⟨y, t⟩ hp
    rfl

lemma tele (f : ℕ → ZMod 2) (N : ℕ) :
    ∑ t ∈ Finset.range N, (f t + f (t+1)) = f 0 + f N := by
  induction N with
  | zero => simp [CharTwo.add_self_eq_zero]
  | succ N ih =>
    rw [Finset.sum_range_succ, ih]
    have h2 := CharTwo.add_self_eq_zero (f N)
    linear_combination h2

lemma cnt_total {n N : ℕ} (ℓ : (Fin n → ℕ) → ℕ)
    (h1 : ∀ v (i : Fin n), v i = 0 → ℓ v ≠ i.val)
    (h2 : ∀ v (i : Fin n), v i = N → ℓ v ≤ i.val)
    (h3 : ∀ v, ℓ v ≤ n) :
    ∀ k ≤ n, ∑ x ∈ Fintype.piFinset (fun j : Fin n => if j.val < k then Finset.range N else {N}),
      cnt ℓ k (Finset.univ.filter (fun j : Fin n => j.val < k)) x = 1 := by
  intro k
  induction k with
  | zero =>
    intro _
    have hfun : (fun j : Fin n => if j.val < 0 then Finset.range N else ({N} : Finset ℕ))
        = fun _ => {N} := by
      funext j; simp
    rw [hfun, Fintype.piFinset_singleton, Finset.sum_singleton]
    have h0 : ℓ (fun _ : Fin n => N) = 0 := by
      rcases Nat.eq_zero_or_pos n with hn | hn
      · have := h3 (fun _ => N); omega
      · have := h2 (fun _ => N) ⟨0, hn⟩ rfl
        simpa using this
    simp [cnt, h0]
  | succ k ih =>
    intro hk
    have hkn : k < n := hk
    have ih' := ih (by omega)
    clear ih
    generalize hκ : (⟨k, hkn⟩ : Fin n) = κ
    have hκv : κ.val = k := by rw [← hκ]
    generalize hs : (fun j : Fin n => if j.val < k+1 then Finset.range N else ({N} : Finset ℕ)) = s
    generalize hS : (Finset.univ.filter (fun j : Fin n => j.val < k+1)) = S
    have hsj : ∀ j : Fin n, s j = if j.val < k+1 then Finset.range N else {N} := by
      intro j; rw [← hs]
    have hSj : ∀ j : Fin n, j ∈ S ↔ j.val < k+1 := by
      intro j; rw [← hS]; simp
    have hunf : ∀ x ∈ Fintype.piFinset s, cnt ℓ (k+1) S x
        = ∑ i ∈ S, (cnt ℓ k (S.erase i) x + cnt ℓ k (S.erase i) (vtx x {i})) := by
      intro x hx
      rw [cnt, if_pos]
      intro A hA
      rw [Fintype.mem_piFinset] at hx
      rw [Finset.mem_powerset] at hA
      by_cases hk1 : k+1 < n
      · have hv : vtx x A ⟨k+1, hk1⟩ = N := by
          have hnot : (⟨k+1, hk1⟩ : Fin n) ∉ A := by
            intro hh
            have := (hSj _).1 (hA hh)
            simp at this
          have hx' := hx ⟨k+1, hk1⟩
          rw [hsj] at hx'
          simp at hx'
          simp [vtx, hnot, hx']
        exact h2 _ _ hv
      · have := h3 (vtx x A); omega
    have hsplit : ∀ i ∈ S, ∑ x ∈ Fintype.piFinset s,
        (cnt ℓ k (S.erase i) x + cnt ℓ k (S.erase i) (vtx x {i}))
        = ∑ y ∈ Fintype.piFinset (Function.update s i {N}), cnt ℓ k (S.erase i) y := by
      intro i hi
      have hi' := (hSj i).1 hi
      rw [sum_pi_split s i N]
      apply Finset.sum_congr rfl
      intro y hy
      rw [Fintype.mem_piFinset] at hy
      have hyi : y i = N := by simpa using hy i
      have hsi : s i = Finset.range N := by rw [hsj, if_pos hi']
      rw [hsi]
      have e : ∀ t, cnt ℓ k (S.erase i) (Function.update y i t)
            + cnt ℓ k (S.erase i) (vtx (Function.update y i t) {i})
          = (fun t => cnt ℓ k (S.erase i) (Function.update y i t)) t
            + (fun t => cnt ℓ k (S.erase i) (Function.update y i t)) (t+1) := by
        intro t
        rw [vtx_update]
      rw [Finset.sum_congr rfl (fun t _ => e t), tele]
      have hz : cnt ℓ k (S.erase i) (Function.update y i 0) = 0 := by
        by_contra hne
        obtain ⟨A, hA, hl⟩ := cnt_labels ℓ k _ _ hne i.val (by omega)
        rw [Finset.mem_powerset] at hA
        have hiA : i ∉ A := fun hh => (Finset.mem_erase.1 (hA hh)).1 rfl
        exact h1 _ i (by simp [vtx, hiA]) hl
      have hyy : Function.update y i N = y := by
        rw [← hyi]; exact Function.update_eq_self i y
      show cnt ℓ k (S.erase i) (Function.update y i 0)
        + cnt ℓ k (S.erase i) (Function.update y i N) = _
      rw [hz, hyy, zero_add]
    rw [Finset.sum_congr rfl hunf, Finset.sum_comm, Finset.sum_congr rfl hsplit]
    rw [Finset.sum_eq_single κ]
    · have e1 : Function.update s κ {N}
          = fun j : Fin n => if j.val < k then Finset.range N else {N} := by
        funext j
        by_cases hj : j = κ
        · subst hj; simp [hκv]
        · rw [Function.update_of_ne hj, hsj]
          have : j.val ≠ k := fun hh => hj (Fin.ext (by rw [hh, hκv]))
          by_cases hlt : j.val < k
          · rw [if_pos hlt, if_pos (by omega)]
          · rw [if_neg hlt, if_neg (by omega)]
      have e2 : S.erase κ = Finset.univ.filter (fun j : Fin n => j.val < k) := by
        ext j
        rw [Finset.mem_erase, hSj]
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨hne, hlt⟩
          have : j.val ≠ k := fun hh => hne (Fin.ext (by rw [hh, hκv]))
          omega
        · intro hlt
          refine ⟨fun hh => ?_, by omega⟩
          rw [hh, hκv] at hlt
          exact lt_irrefl _ hlt
      rw [e1, e2]
      exact ih'
    · intro i hi hne
      apply Finset.sum_eq_zero
      intro y hy
      rw [Fintype.mem_piFinset] at hy
      have hyi : y i = N := by simpa using hy i
      have hi' := (hSj i).1 hi
      have hik : i.val < k := by
        have : i.val ≠ k := fun hh => hne (Fin.ext (by rw [hh, hκv]))
        omega
      by_contra hne'
      obtain ⟨A, hA, hl⟩ := cnt_labels ℓ k _ _ hne' k le_rfl
      rw [Finset.mem_powerset] at hA
      have hiA : i ∉ A := fun hh => (Finset.mem_erase.1 (hA hh)).1 rfl
      have := h2 (vtx y A) i (by simp [vtx, hiA, hyi])
      omega
    · intro hκS
      exfalso
      apply hκS
      rw [hSj, hκv]
      omega

lemma kuhn {n N : ℕ} (ℓ : (Fin n → ℕ) → ℕ)
    (h1 : ∀ v (i : Fin n), v i = 0 → ℓ v ≠ i.val)
    (h2 : ∀ v (i : Fin n), v i = N → ℓ v ≤ i.val)
    (h3 : ∀ v, ℓ v ≤ n) :
    ∃ x : Fin n → ℕ, (∀ i, x i < N) ∧ ∀ j ≤ n, ∃ A : Finset (Fin n), ℓ (vtx x A) = j := by
  have htot := cnt_total ℓ h1 h2 h3 n le_rfl
  have hne : ∑ x ∈ Fintype.piFinset (fun j : Fin n => if j.val < n then Finset.range N else {N}),
      cnt ℓ n (Finset.univ.filter (fun j : Fin n => j.val < n)) x ≠ 0 := by
    rw [htot]; exact one_ne_zero
  obtain ⟨x, hx, hxne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
  rw [Fintype.mem_piFinset] at hx
  refine ⟨x, fun i => ?_, fun j hj => ?_⟩
  · have := hx i
    simpa using this
  · obtain ⟨A, _, hl⟩ := cnt_labels ℓ n _ _ hxne j hj
    exact ⟨A, hl⟩


theorem pm {n : ℕ} (h : (Fin n → ℝ) → (Fin n → ℝ)) (hc : Continuous h)
    (h0 : ∀ x i, x i = 0 → 0 ≤ h x i) (h1 : ∀ x i, x i = 1 → h x i ≤ 0) :
    ∃ x, h x = 0 := by
  by_contra hne
  have hne' : ∀ x, h x ≠ 0 := fun x hx => hne ⟨x, hx⟩
  have hQ : IsCompact (Set.Icc (0 : Fin n → ℝ) 1) := isCompact_Icc
  obtain ⟨x₀, hx₀, hmin⟩ := hQ.exists_isMinOn
    ⟨0, Set.mem_Icc.2 ⟨le_rfl, fun i => zero_le_one⟩⟩ (hc.norm.continuousOn)
  have hε : 0 < ‖h x₀‖ := norm_pos_iff.2 (hne' x₀)
  have huc := hQ.uniformContinuousOn_of_continuous hc.continuousOn
  obtain ⟨δ, hδ, hδ'⟩ := Metric.uniformContinuousOn_iff.1 huc ‖h x₀‖ hε
  obtain ⟨N₀, hN₀⟩ := exists_nat_one_div_lt hδ
  obtain ⟨N, hN⟩ : ∃ N : ℕ, N = N₀ + 1 := ⟨_, rfl⟩
  have hNpos : (0:ℝ) < (N : ℝ) := by rw [hN]; positivity
  have hNinv : (1:ℝ) / (N : ℝ) < δ := by rw [hN]; push_cast; exact hN₀
  obtain ⟨p, hp⟩ : ∃ p : (Fin n → ℕ) → (Fin n → ℝ), ∀ v i, p v i = (v i : ℝ) / N :=
    ⟨fun v i => (v i : ℝ) / N, fun _ _ => rfl⟩
  classical
  obtain ⟨P, hPdef⟩ : ∃ P : (Fin n → ℕ) → ℕ → Prop, ∀ v m, P v m ↔
      ((∃ hm : m < n, h (p v) ⟨m, hm⟩ < 0 ∨ v ⟨m, hm⟩ = N) ∨ m = n) :=
    ⟨fun v m => ((∃ hm : m < n, h (p v) ⟨m, hm⟩ < 0 ∨ v ⟨m, hm⟩ = N) ∨ m = n), fun _ _ => Iff.rfl⟩
  have hP : ∀ v, ∃ m, P v m := fun v => ⟨n, (hPdef v n).2 (Or.inr rfl)⟩
  obtain ⟨ℓ, hℓ⟩ : ∃ ℓ : (Fin n → ℕ) → ℕ, ∀ v, ℓ v = Nat.find (hP v) := ⟨_, fun _ => rfl⟩
  have hℓ3 : ∀ v, ℓ v ≤ n := fun v => by
    rw [hℓ]; exact Nat.find_min' (hP v) ((hPdef v n).2 (Or.inr rfl))
  have hℓ2 : ∀ v (i : Fin n), v i = N → ℓ v ≤ i.val := fun v i hv => by
    rw [hℓ]
    exact Nat.find_min' (hP v) ((hPdef v i.val).2 (Or.inl ⟨i.isLt, Or.inr hv⟩))
  have hspec : ∀ v, P v (ℓ v) := fun v => by rw [hℓ]; exact Nat.find_spec (hP v)
  have hℓ1 : ∀ v (i : Fin n), v i = 0 → ℓ v ≠ i.val := by
    intro v i hv hl
    have hs := (hPdef v _).1 (hspec v)
    rw [hl] at hs
    rcases hs with ⟨hm, hlt | heq⟩ | heq
    · have hpi : p v i = 0 := by rw [hp, hv]; simp
      have := h0 (p v) i hpi
      exact absurd hlt (not_lt.2 this)
    · have : v i = N := heq
      omega
    · exact absurd heq (ne_of_lt i.isLt)
  obtain ⟨x, hxN, hlab⟩ := kuhn (N := N) ℓ hℓ1 hℓ2 hℓ3
  have hvle : ∀ (A : Finset (Fin n)) (i : Fin n), vtx x A i ≤ N := by
    intro A i
    have := hxN i
    unfold vtx
    split_ifs <;> omega
  have hmem : ∀ v : Fin n → ℕ, (∀ i, v i ≤ N) → p v ∈ Set.Icc (0 : Fin n → ℝ) 1 := by
    intro v hv
    refine Set.mem_Icc.2 ⟨fun i => ?_, fun i => ?_⟩
    · rw [hp]; exact div_nonneg (Nat.cast_nonneg _) hNpos.le
    · rw [hp]
      exact (div_le_one hNpos).2 (by exact_mod_cast hv i)
  have hz : p x ∈ Set.Icc (0 : Fin n → ℝ) 1 := hmem x (fun i => (hxN i).le)
  have hclose : ∀ (A : Finset (Fin n)) (i : Fin n),
      |h (p x) i - h (p (vtx x A)) i| < ‖h x₀‖ := by
    intro A i
    have hd : dist (p x) (p (vtx x A)) < δ := by
      refine (dist_pi_lt_iff hδ).2 (fun j => ?_)
      rw [Real.dist_eq, hp, hp]
      refine lt_of_le_of_lt ?_ hNinv
      unfold vtx
      split_ifs
      · push_cast
        rw [show (x j : ℝ) / N - ((x j : ℝ) + 1) / N = -(1 / (N:ℝ)) by ring, abs_neg,
          abs_of_pos (by positivity)]
      · rw [sub_self, abs_zero]; positivity
    have := hδ' (p x) hz (p (vtx x A)) (hmem _ (hvle A)) hd
    have := (dist_pi_lt_iff hε).1 this i
    rwa [Real.dist_eq] at this
  obtain ⟨i, hi⟩ : ∃ i, ‖h x₀‖ ≤ |h (p x) i| := by
    by_contra hcon
    push Not at hcon
    have hlt : ‖h (p x)‖ < ‖h x₀‖ := (pi_norm_lt_iff hε).2 (fun i => by
      rw [Real.norm_eq_abs]; exact hcon i)
    exact absurd (isMinOn_iff.1 hmin _ hz) (not_le.2 hlt)
  rcases le_abs.1 hi with hpos | hneg
  · obtain ⟨A, hA⟩ := hlab i.val (le_of_lt i.isLt)
    have hs := (hPdef _ _).1 (hspec (vtx x A))
    rw [hA] at hs
    have hcl := abs_lt.1 (hclose A i)
    rcases hs with ⟨hm, hlt | heq⟩ | heq
    · have hlt' : h (p (vtx x A)) i < 0 := hlt
      linarith
    · have heq' : vtx x A i = N := heq
      have hpi : p (vtx x A) i = 1 := by
        rw [hp, heq']; exact div_self hNpos.ne'
      have := h1 _ i hpi
      linarith
    · exact absurd heq (ne_of_lt i.isLt)
  · obtain ⟨A, hA⟩ := hlab n le_rfl
    have hcl := abs_lt.1 (hclose A i)
    have hfind : ¬ P (vtx x A) i.val := by
      have hlt : i.val < Nat.find (hP (vtx x A)) := by rw [← hℓ, hA]; exact i.isLt
      exact Nat.find_min (hP (vtx x A)) hlt
    apply hfind
    rw [hPdef]
    refine Or.inl ⟨i.isLt, Or.inl ?_⟩
    show h (p (vtx x A)) i < 0
    linarith

theorem brouwer_bdd {n : ℕ} (g : (Fin n → ℝ) → (Fin n → ℝ)) (hg : Continuous g) (R : ℝ)
    (hR : ∀ x i, |g x i| ≤ R) : ∃ x, g x = x := by
  obtain ⟨R', hR'⟩ : ∃ R' : ℝ, R' = |R| + 1 := ⟨_, rfl⟩
  have hRR : ∀ x i, |g x i| ≤ R' := fun x i =>
    (hR x i).trans (by rw [hR']; linarith [le_abs_self R])
  obtain ⟨φ, hφ⟩ : ∃ φ : (Fin n → ℝ) → (Fin n → ℝ), ∀ x i, φ x i = R' * (2 * x i - 1) :=
    ⟨fun x i => R' * (2 * x i - 1), fun _ _ => rfl⟩
  have hφc : Continuous φ := by
    have : φ = fun x i => R' * (2 * x i - 1) := by funext x i; exact hφ x i
    rw [this]
    exact continuous_pi fun i =>
      continuous_const.mul ((continuous_const.mul (continuous_apply i)).sub continuous_const)
  have hcont : Continuous (fun x : Fin n → ℝ => fun i => g (φ x) i - φ x i) :=
    continuous_pi fun i =>
      ((continuous_apply i).comp (hg.comp hφc)).sub ((continuous_apply i).comp hφc)
  obtain ⟨x, hx⟩ := pm (fun x i => g (φ x) i - φ x i) hcont
    (by
      intro x i hxi
      have := abs_le.1 (hRR (φ x) i)
      have h2 : φ x i = -R' := by rw [hφ, hxi]; ring
      show 0 ≤ g (φ x) i - φ x i
      linarith)
    (by
      intro x i hxi
      have := abs_le.1 (hRR (φ x) i)
      have h2 : φ x i = R' := by rw [hφ, hxi]; ring
      show g (φ x) i - φ x i ≤ 0
      linarith)
  refine ⟨φ x, ?_⟩
  funext i
  have := congrFun hx i
  have h3 : g (φ x) i - φ x i = 0 := this
  linarith

theorem weak_main {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (K : Set E) (T : (E →L[ℝ] ℝ) → (E →L[ℝ] ℝ))
    (hK : IsCompact (toWeakSpace ℝ E '' K)) (hT : Continuous T)
    (ha : ∀ φ : E →L[ℝ] ℝ, ∃! x : E, x ∈ K ∧ (∀ y ∈ K, T φ x ≤ T φ y) ∧ T φ x ≤ 0)
    (hb : ∃ C : ℝ, ∀ φ : E →L[ℝ] ℝ, ‖T φ - φ‖ ≤ C) : (0 : E) ∈ K := by
  by_contra h0
  obtain ⟨C, hC⟩ := hb
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0)
  have hev : ∀ φ : E →L[ℝ] ℝ,
      Continuous (fun w : WeakSpace ℝ E => φ ((toWeakSpace ℝ E).symm w)) :=
    fun φ => WeakBilin.eval_continuous (topDualPairing ℝ E).flip φ
  have hex := fun φ => (ha φ).exists
  choose m hm using hex
  have hmu : ∀ φ x, (x ∈ K ∧ (∀ y ∈ K, T φ x ≤ T φ y) ∧ T φ x ≤ 0) → x = m φ :=
    fun φ x hx => (ha φ).unique hx (hm φ)
  have hKne : K.Nonempty := ⟨m 0, (hm 0).1⟩
  -- norm boundedness of `K` (uniform boundedness principle)
  obtain ⟨M, hM0, hM⟩ : ∃ M : ℝ, 0 ≤ M ∧ ∀ x ∈ K, ‖x‖ ≤ M := by
    have hpt : ∀ φ : E →L[ℝ] ℝ, ∃ c, ∀ x : K,
        ‖(NormedSpace.inclusionInDoubleDual ℝ E (x : E)) φ‖ ≤ c := by
      intro φ
      have hcomp := hK.image (hev φ)
      obtain ⟨c, hc⟩ := hcomp.isBounded.exists_norm_le
      refine ⟨c, fun x => ?_⟩
      have hmem : φ (x : E) ∈ (fun w : WeakSpace ℝ E => φ ((toWeakSpace ℝ E).symm w)) ''
          (toWeakSpace ℝ E '' K) :=
        ⟨toWeakSpace ℝ E x, ⟨x, x.2, rfl⟩, by simp⟩
      rw [NormedSpace.dual_def]
      exact hc _ hmem
    obtain ⟨C', hC'⟩ := banach_steinhaus hpt
    refine ⟨max C' 0, le_max_right _ _, fun x hx => ?_⟩
    apply NormedSpace.norm_le_dual_bound ℝ x (le_max_right _ _)
    intro f
    have h1 := (NormedSpace.inclusionInDoubleDual ℝ E x).le_opNorm f
    rw [NormedSpace.dual_def] at h1
    have h2 : ‖NormedSpace.inclusionInDoubleDual ℝ E x‖ ≤ C' := hC' ⟨x, hx⟩
    calc ‖f x‖ ≤ ‖NormedSpace.inclusionInDoubleDual ℝ E x‖ * ‖f‖ := h1
      _ ≤ max C' 0 * ‖f‖ :=
        mul_le_mul_of_nonneg_right (h2.trans (le_max_left _ _)) (norm_nonneg _)
  -- continuity of the minimizer in the weak topology
  have hmw : Continuous (fun φ : E →L[ℝ] ℝ => toWeakSpace ℝ E (m φ)) := by
    rw [continuous_iff_continuousAt]
    intro φ₀
    change Filter.Tendsto (fun φ : E →L[ℝ] ℝ => toWeakSpace ℝ E (m φ)) (nhds φ₀)
      (nhds (toWeakSpace ℝ E (m φ₀)))
    apply hK.tendsto_nhds_of_unique_mapClusterPt
    · exact Filter.Eventually.of_forall (fun φ => ⟨m φ, (hm φ).1, rfl⟩)
    · rintro w ⟨x, hxK, rfl⟩ hcl
      have key : ∀ ε > 0, ∃ φ, (∀ z ∈ K, |T φ z - T φ₀ z| ≤ ε) ∧
          T φ₀ x - ε < T φ₀ (m φ) := by
        intro ε hε
        have hU : {w : WeakSpace ℝ E | T φ₀ x - ε < T φ₀ ((toWeakSpace ℝ E).symm w)}
            ∈ nhds (toWeakSpace ℝ E x) := by
          apply IsOpen.mem_nhds
          · exact isOpen_lt continuous_const (hev (T φ₀))
          · simp [hε]
        have hfreq := mapClusterPt_iff_frequently.1 hcl _ hU
        have hV : ∀ᶠ φ in nhds φ₀, dist (T φ) (T φ₀) < ε / (M + 1) :=
          (hT.tendsto φ₀).eventually (Metric.ball_mem_nhds _ (by positivity))
        obtain ⟨φ, hφU, hφV⟩ := (hfreq.and_eventually hV).exists
        refine ⟨φ, fun z hz => ?_, ?_⟩
        · have h1 : ‖(T φ - T φ₀) z‖ ≤ ‖T φ - T φ₀‖ * ‖z‖ := (T φ - T φ₀).le_opNorm z
          rw [dist_eq_norm] at hφV
          have h2 : ‖T φ - T φ₀‖ * ‖z‖ ≤ ε / (M + 1) * (M + 1) :=
            mul_le_mul hφV.le (by linarith [hM z hz]) (norm_nonneg _) (by positivity)
          have h3 : ε / (M + 1) * (M + 1) = ε := by field_simp
          rw [sub_apply, Real.norm_eq_abs] at h1
          linarith
        · simpa using hφU
      have hxm : x = m φ₀ := by
        apply hmu
        refine ⟨hxK, fun y hy => ?_, ?_⟩
        · by_contra hlt
          push Not at hlt
          obtain ⟨φ, hφ1, hφ2⟩ := key ((T φ₀ x - T φ₀ y) / 3) (by linarith)
          have h1 := (hm φ).2.1 y hy
          have h2 := abs_le.1 (hφ1 (m φ) (hm φ).1)
          have h3 := abs_le.1 (hφ1 y hy)
          linarith
        · by_contra hlt
          push Not at hlt
          obtain ⟨φ, hφ1, hφ2⟩ := key (T φ₀ x / 2) (by linarith)
          have h1 := (hm φ).2.2
          have h2 := abs_le.1 (hφ1 (m φ) (hm φ).1)
          linarith
      rw [← hxm]
  -- finitely many functionals separate `K` from zero
  have hcov : toWeakSpace ℝ E '' K ⊆
      ⋃ φ : E →L[ℝ] ℝ, {w : WeakSpace ℝ E | φ ((toWeakSpace ℝ E).symm w) ≠ 0} := by
    rintro w ⟨x, hxK, rfl⟩
    have hx0 : x ≠ 0 := fun h => h0 (h ▸ hxK)
    obtain ⟨g, -, hg⟩ := exists_dual_vector ℝ x (norm_ne_zero_iff.2 hx0)
    refine Set.mem_iUnion.2 ⟨g, ?_⟩
    simp only [Set.mem_ofPred_eq, LinearEquiv.symm_apply_apply]
    rw [hg]
    simpa using hx0
  obtain ⟨t, ht⟩ := hK.elim_finite_subcover _
    (fun φ => isOpen_ne_fun (hev φ) continuous_const) hcov
  obtain ⟨n, hn⟩ : ∃ n : ℕ, n = t.card := ⟨_, rfl⟩
  obtain ⟨ψ, hψ⟩ : ∃ ψ : Fin n → (E →L[ℝ] ℝ), ∀ φ ∈ t, ∃ i, ψ i = φ := by
    subst hn
    refine ⟨fun i => ((t.equivFin.symm i : t) : E →L[ℝ] ℝ), fun φ hφ => ?_⟩
    exact ⟨t.equivFin ⟨φ, hφ⟩, by simp⟩
  have hsep : ∀ x ∈ K, ∃ i, ψ i x ≠ 0 := by
    intro x hx
    obtain ⟨φ, hφt, hφ⟩ := Set.mem_iUnion₂.1 (ht ⟨x, hx, rfl⟩)
    obtain ⟨i, hi⟩ := hψ φ hφt
    refine ⟨i, ?_⟩
    rw [hi]
    simpa using hφ
  -- a positive lower bound for the sum of squares on `K`
  have hfc : Continuous (fun w : WeakSpace ℝ E => ∑ i, (ψ i ((toWeakSpace ℝ E).symm w)) ^ 2) :=
    continuous_finsetSum _ (fun i _ => (hev (ψ i)).pow 2)
  obtain ⟨w₀, hw₀, hmin⟩ := hK.exists_isMinOn (hKne.image _) hfc.continuousOn
  obtain ⟨x₀, hx₀K, rfl⟩ := hw₀
  obtain ⟨δ, hδ⟩ : ∃ δ : ℝ, δ = ∑ i, (ψ i x₀) ^ 2 := ⟨_, rfl⟩
  have hδpos : 0 < δ := by
    obtain ⟨i, hi⟩ := hsep x₀ hx₀K
    have h1 : 0 < (ψ i x₀) ^ 2 := by positivity
    have h2 : (ψ i x₀) ^ 2 ≤ ∑ i, (ψ i x₀) ^ 2 :=
      Finset.single_le_sum (f := fun i => (ψ i x₀) ^ 2) (fun j _ => sq_nonneg _)
        (Finset.mem_univ i)
    rw [hδ]; linarith
  have hδle : ∀ x ∈ K, δ ≤ ∑ i, (ψ i x) ^ 2 := by
    intro x hx
    have := isMinOn_iff.1 hmin _ ⟨x, hx, rfl⟩
    rw [hδ]
    simpa using this
  -- apply Brouwer
  obtain ⟨lam, hlam⟩ : ∃ lam : ℝ, lam = (C * M + 1) / δ := ⟨_, rfl⟩
  have hlampos : 0 < lam := by rw [hlam]; positivity
  have hφc : Continuous (fun c : Fin n → ℝ => ∑ i, c i • ψ i) :=
    continuous_finsetSum _ (fun i _ => (continuous_apply i).smul continuous_const)
  have hgc : Continuous (fun c : Fin n → ℝ => fun i => lam * ψ i (m (∑ j, c j • ψ j))) := by
    apply continuous_pi
    intro i
    exact continuous_const.mul ((hev (ψ i)).comp (hmw.comp hφc))
  obtain ⟨c, hc⟩ := brouwer_bdd _ hgc (|lam| * ((∑ i, ‖ψ i‖) * M)) (by
    intro c i
    rw [abs_mul]
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    have hmK := (hm (∑ j, c j • ψ j)).1
    calc |ψ i (m (∑ j, c j • ψ j))| ≤ ‖ψ i‖ * ‖m (∑ j, c j • ψ j)‖ := (ψ i).le_opNorm _
      _ ≤ (∑ i, ‖ψ i‖) * M := by
        apply mul_le_mul _ (hM _ hmK) (norm_nonneg _)
          (Finset.sum_nonneg (fun j _ => norm_nonneg _))
        exact Finset.single_le_sum (f := fun i => ‖ψ i‖) (fun j _ => norm_nonneg _)
          (Finset.mem_univ i))
  obtain ⟨φ, hφ⟩ : ∃ φ : E →L[ℝ] ℝ, φ = ∑ j, c j • ψ j := ⟨_, rfl⟩
  rw [← hφ] at hc
  have hx := hm φ
  have hci : ∀ i, c i = lam * ψ i (m φ) := fun i => (congrFun hc i).symm
  have hval : φ (m φ) = lam * ∑ i, (ψ i (m φ)) ^ 2 := by
    have h1 : φ (m φ) = ∑ i, c i * ψ i (m φ) := by
      rw [hφ]
      simp
    rw [h1, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [hci i]; ring
  have h1 : φ (m φ) - T φ (m φ) ≤ C * M := by
    have h2 : ‖(T φ - φ) (m φ)‖ ≤ ‖T φ - φ‖ * ‖m φ‖ := (T φ - φ).le_opNorm _
    have h3 : ‖T φ - φ‖ * ‖m φ‖ ≤ C * M :=
      mul_le_mul (hC φ) (hM _ hx.1) (norm_nonneg _) hC0
    rw [sub_apply, Real.norm_eq_abs] at h2
    have h4 := abs_le.1 (h2.trans h3)
    linarith
  have h2 : T φ (m φ) ≤ 0 := hx.2.2
  have h3 : lam * δ ≤ φ (m φ) := by
    rw [hval]
    exact mul_le_mul_of_nonneg_left (hδle _ hx.1) hlampos.le
  have h4 : lam * δ = C * M + 1 := by
    rw [hlam]; field_simp
  linarith

end OMA.W489707

theorem OMA.solution : type_of% @OMA.S_mo_489707.main := by
  intro E _ _ _ K T _ hK hT ha hb
  exact OMA.W489707.weak_main K T hK hT ha hb
