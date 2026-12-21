import OMAStatements.S_mo_75729
import Mathlib

open OMA.S_mo_75729

theorem OMA.solution : type_of% @OMA.S_mo_75729.main := by
  classical
  let fl : (ℤ × ℤ → Bool) → (ℤ × ℤ → Bool) → (ℤ × ℤ → Bool) := fun s c p => xor (c p) (s p)
  have hfl : ∀ s c, fl s (fl s c) = c := by
    intro s c
    funext p
    simp [fl]
  have hflc : ∀ s, Continuous (fl s) := fun s => continuous_pi fun p =>
    (continuous_of_discreteTopology (f := fun b : Bool => xor b (s p))).comp (continuous_apply p)
  let sf : (ℕ → Bool) → ℤ × ℤ → Bool := fun f q =>
    if q.2 = 0 ∧ 3 ∣ q.1 ∧ 0 ≤ q.1 then f (q.1 / 3).toNat else false
  let G : (ℕ → Bool) → (ℤ × ℤ → Bool) → (ℤ × ℤ → Bool) := fun f c =>
    fl (sf f) (gameOfLife (fl (sf f) c))
  have hG : ∀ f, TopologicallyConjugate gameOfLife (G f) := by
    intro f
    let h : (ℤ × ℤ → Bool) ≃ₜ (ℤ × ℤ → Bool) :=
      { toFun := fl (sf f)
        invFun := fl (sf f)
        left_inv := hfl (sf f)
        right_inv := hfl (sf f)
        continuous_toFun := hflc _
        continuous_invFun := hflc _ }
    refine ⟨h, fun c => ?_⟩
    show fl (sf f) (gameOfLife (fl (sf f) (fl (sf f) c))) = _
    rw [hfl]
    rfl
  have hzero : gameOfLife (fun _ => false) = fun _ => false := by
    funext p
    simp [gameOfLife, liveNeighborCount, mooreNeighbors]
  have hoff : ∀ f (q : ℤ × ℤ), ¬ (q.2 = 0 ∧ 3 ∣ q.1) → sf f q = false := by
    intro f q hq
    simp only [sf]
    rw [if_neg]
    tauto
  have hinj : Function.Injective G := by
    intro f g hfg
    by_contra hne
    obtain ⟨n, hn⟩ : ∃ n, f n ≠ g n := by
      by_contra h
      exact hne (funext fun n => by_contra fun h' => h ⟨n, h'⟩)
    let d : ℤ × ℤ → Bool := fun p => xor (sf f p) (sf g p)
    have hfix : gameOfLife d = d := by
      have h1 := congrFun hfg (sf f)
      have e1 : G f (sf f) = sf f := by
        show fl (sf f) (gameOfLife (fl (sf f) (sf f))) = sf f
        have : fl (sf f) (sf f) = fun _ => false := by funext p; simp [fl]
        rw [this, hzero]
        funext p
        simp [fl]
      have e2 : G g (sf f) = fl (sf g) (gameOfLife d) := rfl
      rw [e1, e2] at h1
      have := congrArg (fl (sf g)) h1
      rw [hfl] at this
      rw [← this]
    let p0 : ℤ × ℤ := (3 * (n : ℤ), 0)
    have hd0 : d p0 = true := by
      have hf : sf f p0 = f n := by simp [sf, p0]
      have hg : sf g p0 = g n := by simp [sf, p0]
      show xor (sf f p0) (sf g p0) = true
      rw [hf, hg]
      cases hfn : f n <;> cases hgn : g n <;> simp_all
    have hk : liveNeighborCount d p0 = 0 := by
      unfold liveNeighborCount
      rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
      intro q hq
      have hq' : ¬ (q.2 = 0 ∧ 3 ∣ q.1) := by
        simp only [mooreNeighbors, p0, List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
      simp [d, hoff f q hq', hoff g q hq']
    have := congrFun hfix p0
    simp only [gameOfLife, hk, hd0] at this
    simp at this
  intro hcount
  have hsub : Set.range G ⊆ {g | TopologicallyConjugate gameOfLife g} := by
    rintro _ ⟨f, rfl⟩
    exact hG f
  have hc : (Set.range G).Countable := hcount.mono hsub
  have : Countable (ℕ → Bool) := by
    have := hc.to_subtype
    exact Function.Injective.countable (f := fun f => (⟨G f, f, rfl⟩ : Set.range G))
      (fun a b h => hinj (congrArg Subtype.val h))
  have h3 : Cardinal.mk (ℕ → Bool) = 2 ^ Cardinal.aleph0 := by clear this hc hsub hcount; simp
  have h2 := Cardinal.mk_le_aleph0 (α := ℕ → Bool)
  rw [h3] at h2
  exact absurd h2 (not_le.mpr (Cardinal.cantor _))
