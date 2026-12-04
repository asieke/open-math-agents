import OMAStatements.S_arxiv_2511_02760

namespace OMA.S_arxiv_2511_02760.DetourProof

variable {V E : Type*} {r s : E → V} {H : Set V}

lemma within_some (m i : ℕ) : Within (some m) i ↔ i ≤ m := by
  simp [Within]

lemma within_of_le {n : Option ℕ} {i j : ℕ} (hij : i ≤ j) (hj : Within n j) :
    Within n i := by
  intro m hm
  exact hij.trans (hj m hm)

lemma within_shift {n : Option ℕ} {k : ℕ} (hk : Within n k) (i : ℕ) :
    Within (n.map (fun m => m - k)) i ↔ Within n (k + i) := by
  cases n with
  | none => simp [Within]
  | some m =>
    have hkm := (within_some m k).mp hk
    simp only [Option.map_some, within_some]
    omega

lemma mem_along {n : Option ℕ} {v : ℕ → V} {e : ℕ → Option E}
    (hHer : ∀ a, r a ∈ H → s a ∈ H)
    (hEdges : ∀ i, Within n (i + 1) → ∃ a, e i = some a ∧ r a = v i ∧ s a = v (i + 1))
    {i j : ℕ} (hij : i ≤ j) (hj : Within n j) (hi : v i ∈ H) : v j ∈ H := by
  induction j, hij using Nat.le_induction with
  | base => exact hi
  | succ j hij ih =>
    have hprev : v j ∈ H := ih (within_of_le (Nat.le_succ j) hj)
    obtain ⟨a, _, hr, hs⟩ := hEdges j hj
    rw [← hs]
    exact hHer a (by rwa [hr])

lemma restrict {K : Set V} (h : HasDistinctDetours r s Set.univ)
    (hSource : ∀ u ∈ K, (∀ a, r a = u → s a ∉ K) → ∀ a, r a ≠ u)
    (hClosed : ∀ (m : ℕ) (w : ℕ → V) (f : ℕ → Option E),
      PathIn r s Set.univ (some m) w f → w 0 ∈ K → w m ∈ K →
      ∀ i, Within (some m) i → w i ∈ K) :
    HasDistinctDetours r s K := by
  intro n v e hv hinj hend
  have hGlobal : PathIn r s Set.univ n v e := ⟨fun _ _ => Set.mem_univ _, hv.2⟩
  obtain ⟨m, w, f, hw, ⟨i, hi, hstart⟩, ⟨j, hj, hfinish⟩, hnew⟩ :=
    h n v e hGlobal hinj (by
      intro d hd a ha
      have hdWithin : Within n d := by simp [hd, Within]
      exact False.elim (hSource (v d) (hv.1 d hdWithin) (hend d hd) a ha))
  have hStartMem : w 0 ∈ K := hstart ▸ hv.1 i hi
  have hFinishMem : w m ∈ K := hfinish ▸ hv.1 j hj
  exact ⟨m, w, f, ⟨hClosed m w f hw hStartMem hFinishMem, hw.2⟩,
    ⟨i, hi, hstart⟩, ⟨j, hj, hfinish⟩, hnew⟩

lemma extend (hHer : ∀ a, r a ∈ H → s a ∈ H)
    (hIn : HasDistinctDetours r s H) (hOut : HasDistinctDetours r s Hᶜ) :
    HasDistinctDetours r s Set.univ := by
  classical
  intro n v e hv hinj hend
  by_cases hEntry : ∃ i, Within n i ∧ v i ∈ H
  · let k := Nat.find hEntry
    have hk : Within n k ∧ v k ∈ H := Nat.find_spec hEntry
    have hBefore {l : ℕ} (hl : l < k) (hlWithin : Within n l) : v l ∉ H :=
      fun h => Nat.find_min hEntry hl ⟨hlWithin, h⟩
    let n' := n.map (fun d => d - k)
    let v' := fun i => v (k + i)
    let e' := fun i => e (k + i)
    have hWithin (i : ℕ) : Within n' i ↔ Within n (k + i) := within_shift hk.1 i
    have hPath : PathIn r s H n' v' e' := by
      constructor
      · intro i hi
        exact mem_along hHer hv.2 (Nat.le_add_right k i) ((hWithin i).mp hi) hk.2
      · intro i hi
        simpa only [v', e', Nat.add_assoc] using
          hv.2 (k + i) (by simpa only [Nat.add_assoc] using (hWithin (i + 1)).mp hi)
    have hInjective : Set.InjOn v' {i | Within n' i} := by
      intro i hi j hj hij
      have heq : k + i = k + j := hinj ((hWithin i).mp hi) ((hWithin j).mp hj) hij
      exact Nat.add_left_cancel heq
    have hTerminal : ∀ d, n' = some d → ∀ a, r a = v' d → s a ∉ H := by
      intro d hd a ha
      cases hn : n with
      | none => simp [n', hn] at hd
      | some m =>
        have hkm : k ≤ m := hk.1 m hn
        have hd' : m - k = d := by simpa [n', hn] using hd
        have hLast : k + d = m := by omega
        have hr : r a = v m := by simpa only [v', hLast] using ha
        exact fun _ => hend m hn a hr (Set.mem_univ _)
    obtain ⟨m, w, f, hw, ⟨i, hi, hstart⟩, ⟨j, hj, hfinish⟩, p, hp, hnew⟩ :=
      hIn n' v' e' hPath hInjective hTerminal
    refine ⟨m, w, f, ⟨fun _ _ => Set.mem_univ _, hw.2⟩,
      ⟨k + i, (hWithin i).mp hi, hstart⟩, ⟨k + j, (hWithin j).mp hj, hfinish⟩, p, hp, ?_⟩
    intro l hl
    by_cases hkl : k ≤ l
    · have hshift : k + (l - k) = l := by omega
      have hshiftNext : k + ((l - k) + 1) = l + 1 := by omega
      have hsWithin : Within n' ((l - k) + 1) :=
        (hWithin _).mpr (by rwa [hshiftNext])
      simpa only [e', hshift] using hnew (l - k) hsWithin
    · have hlOutside : v l ∉ H :=
        hBefore (Nat.lt_of_not_ge hkl) (within_of_le (Nat.le_succ l) hl)
      obtain ⟨a, ha, har, _⟩ := hw.2 p ((within_some _ _).mpr hp)
      obtain ⟨b, hb, hbr, _⟩ := hv.2 l hl
      intro heq
      have hab : a = b := Option.some.inj (ha.symm.trans (heq.trans hb))
      apply hlOutside
      rw [← hbr, ← hab, har]
      exact hw.1 p ((within_some _ _).mpr (Nat.le_of_lt hp))
  · have hPath : PathIn r s Hᶜ n v e :=
      ⟨fun i hi hmem => hEntry ⟨i, hi, hmem⟩, hv.2⟩
    obtain ⟨m, w, f, hw, hstart, hfinish, hnew⟩ :=
      hOut n v e hPath hinj (by
        intro d hd a ha _
        exact hend d hd a ha (Set.mem_univ _))
    exact ⟨m, w, f, ⟨fun _ _ => Set.mem_univ _, hw.2⟩, hstart, hfinish, hnew⟩

end OMA.S_arxiv_2511_02760.DetourProof

open OMA.S_arxiv_2511_02760
open OMA.S_arxiv_2511_02760.DetourProof

theorem OMA.solution : type_of% @OMA.S_arxiv_2511_02760.main := by
  intro V E r s H hHer hSat
  constructor
  · intro hGlobal
    constructor
    · apply restrict hGlobal
      · intro u hu hLocal a ha
        exact hLocal a ha (hHer a (by rwa [ha]))
      · intro m w f hw hstart _ i hi
        exact mem_along hHer hw.2 (Nat.zero_le i) hi hstart
    · apply restrict hGlobal
      · intro u hu hLocal a ha
        apply hu
        apply hSat u ⟨a, ha⟩
        intro b hb
        by_contra hout
        exact hLocal b hb hout
      · intro m w f hw _ hfinish i hi hmem
        exact hfinish (mem_along hHer hw.2 ((within_some m i).mp hi)
          ((within_some m m).mpr (Nat.le_refl m)) hmem)
  · rintro ⟨hIn, hOut⟩
    exact extend hHer hIn hOut
