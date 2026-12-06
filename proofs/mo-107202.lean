import OMAStatements.S_mo_107202

namespace MO107202
open OMA.S_mo_107202

def modG (k : ℕ) {n : ℕ} (H : SimpleGraph (Fin n)) : SimpleGraph (Fin n) where
  Adj u v := (H.Adj u v ∧ ¬(u.val < k ∧ v.val < k)) ∨ (u.val < k ∧ v.val = k) ∨
    (v.val < k ∧ u.val = k)
  symm := ⟨by
    intro u v h
    rcases h with ⟨h1, h2⟩ | h | h
    · exact Or.inl ⟨h1.symm, fun h3 => h2 ⟨h3.2, h3.1⟩⟩
    · exact Or.inr (Or.inr h)
    · exact Or.inr (Or.inl h)⟩
  loopless := ⟨by
    intro u h
    rcases h with ⟨h1, _⟩ | h | h
    · exact H.loopless.irrefl u h1
    · omega
    · omega⟩

noncomputable def pick {n : ℕ} (H : SimpleGraph (Fin n)) : SimpleGraph (Fin n) := by
  classical exact if H.Connected then H else Hᶜ

lemma pick_connected {n : ℕ} (hn : 0 < n) (H : SimpleGraph (Fin n)) : (pick H).Connected := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  unfold pick
  split_ifs with h
  · exact h
  · exact (H.connected_or_connected_compl).resolve_left h

lemma modG_connected {n k : ℕ} (hk : k < n) {H : SimpleGraph (Fin n)} (hH : H.Connected) :
    (modG k H).Connected := by
  have key : ∀ u v, H.Adj u v → (modG k H).Reachable u v := by
    intro u v h
    by_cases hu : u.val < k ∧ v.val < k
    · have h1 : (modG k H).Adj u ⟨k, hk⟩ := Or.inr (Or.inl ⟨hu.1, rfl⟩)
      have h2 : (modG k H).Adj ⟨k, hk⟩ v := Or.inr (Or.inr ⟨hu.2, rfl⟩)
      exact h1.reachable.trans h2.reachable
    · have h3 : (modG k H).Adj u v := Or.inl ⟨h, hu⟩
      exact h3.reachable
  have hreach : ∀ u v, H.Reachable u v → (modG k H).Reachable u v := by
    intro u v huv
    rw [SimpleGraph.reachable_iff_reflTransGen] at huv
    induction huv with
    | refl => exact SimpleGraph.Reachable.refl _
    | tail _ hab ih => exact ih.trans (key _ _ hab)
  rw [SimpleGraph.connected_iff] at hH ⊢
  exact ⟨fun u v => hreach u v (hH.1 u v), hH.2⟩

noncomputable def xx (n k : ℕ) (m : ℕ) : ℝ := (m : ℝ) / n + if k ≤ m then 2 else 0

noncomputable def pp (n k : ℕ) : Fin n → Plane := fun i => EuclideanSpace.single 0 (xx n k i)

lemma dist_pp {n k : ℕ} (i j : Fin n) :
    dist (pp n k i) (pp n k j) = |xx n k i - xx n k j| := by
  simp [pp, Real.dist_eq]

lemma xx_strictMono {n k : ℕ} (hn : 0 < n) : StrictMono (xx n k) := by
  intro m m' h
  unfold xx
  have : (m:ℝ)/n < m'/n := div_lt_div_of_pos_right (by exact_mod_cast h) (by positivity)
  split_ifs with h1 h2 <;> (try omega) <;> linarith

lemma weight_mono {n : ℕ} (p : Fin n → Plane) {B P : SimpleGraph (Fin n)} (h : B ≤ P) :
    weight p B ≤ weight p P := by
  unfold weight
  apply Finset.sum_le_sum
  intro i _
  apply Finset.sum_le_sum
  intro j _
  split_ifs with h1 h2 h2
  · exact le_refl _
  · exact absurd ⟨h1.1, h h1.2⟩ h2
  · exact dist_nonneg
  · exact le_refl _

lemma weight_path {n k : ℕ} (hn : 0 < n) (hk : 1 ≤ k) (hkn : k ≤ n) :
    weight (pp n k) (SimpleGraph.pathGraph n) ≤ 3 := by
  classical
  unfold weight
  have hinner : ∀ i : Fin n, (∑ j : Fin n, if i < j ∧ (SimpleGraph.pathGraph n).Adj i j then
      dist (pp n k i) (pp n k j) else 0) ≤ xx n k (i.val+1) - xx n k i.val := by
    intro i
    by_cases hi : i.val + 1 < n
    · rw [Finset.sum_eq_single ⟨i.val+1, hi⟩]
      · rw [if_pos ⟨by rw [Fin.lt_def]; simp, by rw [SimpleGraph.pathGraph_adj]; left; rfl⟩,
          dist_pp, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr ((xx_strictMono hn).le_iff_le.mpr
            (by simp)))]
      · intro j _ hj
        rw [if_neg]
        rintro ⟨h1, h2⟩
        rw [SimpleGraph.pathGraph_adj] at h2
        rw [Fin.lt_def] at h1
        apply hj
        ext
        simp
        omega
      · simp
    · rw [Finset.sum_eq_zero]
      · exact sub_nonneg.mpr ((xx_strictMono hn).monotone (by omega))
      · intro j _
        rw [if_neg]
        rintro ⟨h1, h2⟩
        rw [SimpleGraph.pathGraph_adj] at h2
        have := j.isLt
        rw [Fin.lt_def] at h1
        omega
  calc _ ≤ ∑ i : Fin n, (xx n k (i.val+1) - xx n k i.val) :=
        Finset.sum_le_sum (fun i _ => hinner i)
    _ = ∑ m ∈ Finset.range n, (xx n k (m+1) - xx n k m) :=
        Fin.sum_univ_eq_sum_range (fun m => xx n k (m+1) - xx n k m) n
    _ = xx n k n - xx n k 0 := Finset.sum_range_sub _ _
    _ = 3 := by
        unfold xx
        rw [if_pos hkn, if_neg (by omega)]
        have : (n:ℝ) ≠ 0 := by positivity
        field_simp
        norm_num

lemma weight_T {n k : ℕ} (hn : 0 < n) (hkn : k < n) (H T : SimpleGraph (Fin n))
    (hTG : T ≤ modG k H) (hT : T.IsTree) : (k:ℝ) ≤ weight (pp n k) T := by
  classical
  unfold weight
  have hrow : ∀ i : Fin n, (if i.val < k then (1:ℝ) else 0) ≤
      ∑ j, if i < j ∧ T.Adj i j then dist (pp n k i) (pp n k j) else 0 := by
    intro i
    split_ifs with hi
    · obtain ⟨r, hr⟩ : ∃ r, T.Adj i r := by
        obtain ⟨w⟩ := hT.1.preconnected i ⟨k, hkn⟩
        cases w with
        | nil => simp at hi
        | cons h _ => exact ⟨_, h⟩
      have hGr := hTG hr
      have hrk : k ≤ r.val := by
        rcases hGr with ⟨_, h2⟩ | h | h <;> omega
      have hir : i < r := by rw [Fin.lt_def]; omega
      calc (1:ℝ) ≤ dist (pp n k i) (pp n k r) := by
            rw [dist_pp]
            unfold xx
            rw [if_neg (by omega), if_pos hrk]
            have h1 : (i.val:ℝ)/n < 1 := by
              rw [div_lt_one (by positivity)]
              exact_mod_cast i.isLt
            have h2 : 0 ≤ (r.val:ℝ)/n := by positivity
            rw [abs_sub_comm, abs_of_nonneg (by linarith)]
            linarith
        _ = (if i < r ∧ T.Adj i r then dist (pp n k i) (pp n k r) else 0) := by
            rw [if_pos ⟨hir, hr⟩]
        _ ≤ _ := Finset.single_le_sum
            (f := fun j => if i < j ∧ T.Adj i j then dist (pp n k i) (pp n k j) else 0)
            (fun j _ => by split_ifs <;> simp [dist_nonneg]) (Finset.mem_univ r)
    · exact Finset.sum_nonneg (fun j _ => by split_ifs <;> simp [dist_nonneg])
  calc (k:ℝ) = ∑ i : Fin n, (if i.val < k then (1:ℝ) else 0) := by
        rw [Fin.sum_univ_eq_sum_range (fun m => if m < k then (1:ℝ) else 0) n]
        rw [← Finset.sum_range_add_sum_Ico _ hkn.le]
        rw [Finset.sum_congr rfl (fun m hm => if_pos (Finset.mem_range.mp hm)),
          Finset.sum_congr rfl (fun m hm => if_neg (by simp at hm; omega))]
        simp
    _ ≤ _ := Finset.sum_le_sum (fun i _ => hrow i)

end MO107202

open MO107202

theorem OMA.solution : type_of% @OMA.S_mo_107202.main := by
  intro a ha
  classical
  set k : ℕ := ⌈3*a⌉₊ + 1 with hk
  have hk3 : 3 * a < k := by
    have := Nat.le_ceil (3*a)
    rw [hk]; push_cast; linarith
  refine ⟨Nat.card (Bool × (Fin (k+1) → Fin (k+1) → Bool)), k+2, Nat.card_pos, ?_⟩
  intro n hn
  have hn0 : 0 < n := by omega
  have hkn : k < n := by omega
  refine ⟨pp n k, ?_, ?_, ?_⟩
  · intro i j h
    have h2 : dist (pp n k i) (pp n k j) = 0 := by rw [h, dist_self]
    rw [dist_pp, abs_eq_zero, sub_eq_zero] at h2
    exact Fin.ext ((xx_strictMono hn0).injective h2)
  · intro i
    simp [pp]
  · have hexp : ∀ H : SimpleGraph (Fin n),
        OMA.S_mo_107202.expensive a (pp n k) (modG k (pick H)) := by
      intro H
      refine ⟨modG_connected hkn (pick_connected hn0 H), ?_⟩
      have hP : (SimpleGraph.pathGraph n).Connected :=
        (SimpleGraph.connected_iff _).mpr ⟨SimpleGraph.pathGraph_preconnected n, ⟨⟨0, hn0⟩⟩⟩
      obtain ⟨B, hBle, hB⟩ := hP.exists_isTree_le
      refine ⟨B, hB, fun T hTG hT => ?_⟩
      have h1 := weight_mono (pp n k) hBle
      have h2 := weight_path (k := k) hn0 (by omega) hkn.le
      have h3 := weight_T hn0 hkn _ T hTG hT
      have h4 : a * OMA.S_mo_107202.weight (pp n k) B ≤ a * 3 :=
        mul_le_mul_of_nonneg_left (h1.trans h2) ha.le
      linarith
    let Φ : SimpleGraph (Fin n) → {G // OMA.S_mo_107202.expensive a (pp n k) G} ×
        (Bool × (Fin (k+1) → Fin (k+1) → Bool)) :=
      fun H => (⟨modG k (pick H), hexp H⟩, (decide H.Connected,
        fun i j => decide (H.Adj ⟨i.val, by have := i.isLt; omega⟩
          ⟨j.val, by have := j.isLt; omega⟩)))
    have hΦ : Function.Injective Φ := by
      intro H1 H2 h
      simp only [Φ, Prod.mk.injEq, Subtype.mk.injEq] at h
      obtain ⟨hG, hc, hf⟩ := h
      have hc' : (H1.Connected ↔ H2.Connected) := by simpa using hc
      ext u v
      by_cases huv : u.val ≤ k ∧ v.val ≤ k
      · have := congrFun (congrFun hf ⟨u.val, by omega⟩) ⟨v.val, by omega⟩
        simpa using this
      · have hA : ∀ H : SimpleGraph (Fin n), (modG k (pick H)).Adj u v ↔ (pick H).Adj u v := by
          intro H
          constructor
          · rintro (⟨h1, _⟩ | h | h)
            · exact h1
            · omega
            · omega
          · intro h1
            exact Or.inl ⟨h1, by omega⟩
        have hp : (pick H1).Adj u v ↔ (pick H2).Adj u v := by rw [← hA, ← hA, hG]
        unfold pick at hp
        by_cases h1 : H1.Connected
        · have h2 := hc'.mp h1
          simpa [h1, h2] using hp
        · have h2 : ¬ H2.Connected := fun h => h1 (hc'.mpr h)
          simp only [h1, h2, if_false, SimpleGraph.compl_adj] at hp
          by_cases he : u = v
          · subst he
            simp
          · tauto
    have := Nat.card_le_card_of_injective Φ hΦ
    rw [Nat.card_prod, mul_comm] at this
    exact this
