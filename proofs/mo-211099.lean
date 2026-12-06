import OMAStatements.S_mo_211099

open Filter Topology Set

namespace OMA.W211099

open OMA.S_mo_211099

universe u v

lemma smul_mem {G : Type v} {X : Type u} [TopologicalSpace X] [Group G] [MulAction G X] (g : G) :
    (fun x : X => g • x) ∈ envelopingSemigroup G X :=
  subset_closure ⟨g, rfl⟩

lemma isClosed_env {G : Type v} {X : Type u} [TopologicalSpace X] [Group G] [MulAction G X] :
    IsClosed (envelopingSemigroup G X) := isClosed_closure

/-- The enveloping semigroup is closed under composition. -/
lemma comp_mem {G : Type v} {X : Type u} [TopologicalSpace X] [Group G] [MulAction G X]
    [ContinuousConstSMul G X] {p q : X → X} (hp : p ∈ envelopingSemigroup G X)
    (hq : q ∈ envelopingSemigroup G X) : p ∘ q ∈ envelopingSemigroup G X := by
  have h1 : ∀ g : G, (fun x => g • q x) ∈ envelopingSemigroup G X := by
    intro g
    have hc : Continuous (fun r : X → X => fun x => g • r x) :=
      continuous_pi fun x => (continuous_const_smul g).comp (continuous_apply x)
    have hm : MapsTo (fun r : X → X => fun x => g • r x)
        (Set.range fun (g : G) (x : X) => g • x) (Set.range fun (g : G) (x : X) => g • x) := by
      rintro _ ⟨h, rfl⟩
      exact ⟨g * h, by funext x; simp [mul_smul]⟩
    exact map_mem_closure hc hq hm
  have hc : Continuous (fun r : X → X => r ∘ q) :=
    continuous_pi fun x => continuous_apply (q x)
  have hm : MapsTo (fun r : X → X => r ∘ q)
      (Set.range fun (g : G) (x : X) => g • x) (envelopingSemigroup G X) := by
    rintro _ ⟨g, rfl⟩
    exact h1 g
  have := map_mem_closure hc hp hm
  rwa [isClosed_env.closure_eq] at this

variable {G : Type v} {X : Type u} [TopologicalSpace X] [CompactSpace X] [T2Space X] [Group G]
  [MulAction G X] [ContinuousConstSMul G X]

/-- Double-limit argument: in a minimal WAP system every element of the enveloping semigroup
is surjective. -/
lemma surj (hmin : ∀ x : X, Dense (MulAction.orbit G x))
    (hwap : ∀ p ∈ envelopingSemigroup G X, Continuous p)
    {u : X → X} (hu : u ∈ envelopingSemigroup G X) : Function.Surjective u := by
  by_contra hns
  rw [Function.Surjective, not_forall] at hns
  obtain ⟨a, ha⟩ := hns
  have huc : Continuous u := hwap u hu
  have hrc : IsClosed (Set.range u) := (isCompact_range huc).isClosed
  have hsub : Set.range u ⊆ ({a} : Set X)ᶜ := by
    rintro _ ⟨x, rfl⟩ h
    exact ha ⟨x, h⟩
  obtain ⟨V, hVo, hVr, hVa⟩ := normal_exists_closure_subset hrc isOpen_compl_singleton hsub
  have haV : ({a} : Set X) ⊆ (closure V)ᶜ := by
    intro z hz hzV
    rw [Set.mem_singleton_iff] at hz
    subst hz
    exact hVa hzV rfl
  obtain ⟨U, hUo, hUa, hUV⟩ :=
    normal_exists_closure_subset isClosed_singleton isClosed_closure.isOpen_compl haV
  have haU : a ∈ U := hUa rfl
  -- key step
  have step : ∀ (F W : Set X), F.Finite → IsOpen W → W.Nonempty →
      ∃ g : G, (∀ t ∈ F, g • t ∈ V) ∧ (W ∩ (fun x => g • x) ⁻¹' U).Nonempty := by
    intro F W hF hWo hWne
    have hcov : (Set.univ : Set X) ⊆ ⋃ h : G, (fun x => h • x) ⁻¹' W := by
      intro y _
      obtain ⟨z, hzW, ⟨h, rfl⟩⟩ := (hmin y).inter_open_nonempty W hWo hWne
      exact Set.mem_iUnion.2 ⟨h, hzW⟩
    obtain ⟨H, hH⟩ := isCompact_univ.elim_finite_subcover _
      (fun h => hWo.preimage (continuous_const_smul h)) hcov
    let I : Set X := Set.image2 (fun (h : G) (t : X) => h⁻¹ • t) (H : Set G) F
    have hI : I.Finite := Set.Finite.image2 _ H.finite_toSet hF
    have hNo : IsOpen (Set.pi I (fun _ => V)) := isOpen_set_pi hI (fun _ _ => hVo)
    have huN : u ∈ Set.pi I (fun _ => V) := fun i _ => hVr ⟨i, rfl⟩
    obtain ⟨_, hgN, g, rfl⟩ := mem_closure_iff.1 hu _ hNo huN
    obtain ⟨h, hh⟩ := Set.mem_iUnion.1 (hH (Set.mem_univ (g⁻¹ • a)))
    obtain ⟨hhH, hw⟩ := Set.mem_iUnion.1 hh
    refine ⟨g * h⁻¹, ?_, h • g⁻¹ • a, hw, ?_⟩
    · intro t ht
      rw [mul_smul]
      exact hgN _ (Set.mem_image2_of_mem hhH ht)
    · show (g * h⁻¹) • h • g⁻¹ • a ∈ U
      simpa [mul_smul] using haU
  -- total choice function
  have step' : ∀ σ : Set X × Set X, ∃ (x : X) (g : G),
      σ.1.Finite → IsOpen σ.2 → σ.2.Nonempty →
      (x ∈ σ.2 ∧ (∀ t ∈ insert x σ.1, g • t ∈ V) ∧
        (σ.2 ∩ (fun y => g • y) ⁻¹' U).Nonempty) := by
    rintro ⟨F, W⟩
    by_cases hc : F.Finite ∧ IsOpen W ∧ W.Nonempty
    · obtain ⟨hF, hWo, x, hx⟩ := hc
      obtain ⟨g, hg1, hg2⟩ := step (insert x F) W (hF.insert x) hWo ⟨x, hx⟩
      exact ⟨x, g, fun _ _ _ => ⟨hx, hg1, hg2⟩⟩
    · exact ⟨a, 1, fun h1 h2 h3 => absurd ⟨h1, h2, h3⟩ hc⟩
  choose xf gf hsf using step'
  let seq : ℕ → Set X × Set X := fun n => Nat.rec (∅, Set.univ)
    (fun _ σ => (insert (xf σ) σ.1, σ.2 ∩ (fun y => gf σ • y) ⁻¹' U)) n
  have hseq_succ : ∀ n, seq (n + 1) =
      (insert (xf (seq n)) (seq n).1, (seq n).2 ∩ (fun y => gf (seq n) • y) ⁻¹' U) :=
    fun n => rfl
  have hinv : ∀ n, (seq n).1.Finite ∧ IsOpen (seq n).2 ∧ (seq n).2.Nonempty := by
    intro n
    induction n with
    | zero => exact ⟨Set.finite_empty, isOpen_univ, ⟨a, trivial⟩⟩
    | succ n ih =>
      obtain ⟨h1, h2, h3⟩ := ih
      obtain ⟨hx, hg1, hg2⟩ := hsf (seq n) h1 h2 h3
      rw [hseq_succ]
      exact ⟨h1.insert _, h2.inter (hUo.preimage (continuous_const_smul _)), hg2⟩
  have hspec : ∀ n, xf (seq n) ∈ (seq n).2 ∧
      (∀ t ∈ (seq (n + 1)).1, gf (seq n) • t ∈ V) := by
    intro n
    obtain ⟨h1, h2, h3⟩ := hinv n
    obtain ⟨hx, hg1, hg2⟩ := hsf (seq n) h1 h2 h3
    exact ⟨hx, hg1⟩
  have Fmono : Monotone (fun n => (seq n).1) :=
    monotone_nat_of_le_succ fun n => by
      rw [hseq_succ]; exact Set.subset_insert _ _
  have Wanti : Antitone (fun n => (seq n).2) :=
    antitone_nat_of_succ_le fun n => by
      rw [hseq_succ]; exact Set.inter_subset_left
  have hV : ∀ m n, m ≤ n → gf (seq n) • xf (seq m) ∈ V := by
    intro m n hmn
    refine (hspec n).2 _ (Fmono (Nat.succ_le_succ hmn) ?_)
    show xf (seq m) ∈ (seq (m + 1)).1
    rw [hseq_succ]
    exact Set.mem_insert _ _
  have hU : ∀ m n, n < m → gf (seq n) • xf (seq m) ∈ U := by
    intro m n hnm
    have h1 : xf (seq m) ∈ (seq (n + 1)).2 := Wanti (Nat.succ_le_of_lt hnm) (hspec m).1
    rw [hseq_succ] at h1
    exact h1.2
  -- pass to limits along an ultrafilter
  let 𝒰 : Ultrafilter ℕ := Ultrafilter.of atTop
  have h𝒰 : (𝒰 : Filter ℕ) ≤ atTop := Ultrafilter.of_le atTop
  let φ : ℕ → (X → X) := fun n x => gf (seq n) • x
  let xs : ℕ → X := fun n => xf (seq n)
  let s : X → X := (𝒰.map φ).lim
  have hs : Tendsto φ 𝒰 (𝓝 s) := (𝒰.map φ).le_nhds_lim
  let t : X := (𝒰.map xs).lim
  have ht : Tendsto xs 𝒰 (𝓝 t) := (𝒰.map xs).le_nhds_lim
  have hsE : s ∈ envelopingSemigroup G X :=
    isClosed_env.mem_of_tendsto hs (Eventually.of_forall fun n => smul_mem _)
  have hsc : Continuous s := hwap s hsE
  have hpt : ∀ x, Tendsto (fun n => gf (seq n) • x) 𝒰 (𝓝 (s x)) :=
    fun x => tendsto_pi_nhds.1 hs x
  have h1 : ∀ m, s (xs m) ∈ closure V := fun m =>
    isClosed_closure.mem_of_tendsto (hpt (xs m))
      (((eventually_ge_atTop m).filter_mono h𝒰).mono fun n hn => subset_closure (hV m n hn))
  have h2 : s t ∈ closure V :=
    isClosed_closure.mem_of_tendsto ((hsc.tendsto t).comp ht) (Eventually.of_forall h1)
  have h3 : ∀ n, gf (seq n) • t ∈ closure U := fun n =>
    isClosed_closure.mem_of_tendsto (((continuous_const_smul (gf (seq n))).tendsto t).comp ht)
      (((eventually_gt_atTop n).filter_mono h𝒰).mono fun m hm => subset_closure (hU m n hm))
  have h4 : s t ∈ closure U :=
    isClosed_closure.mem_of_tendsto (hpt t) (Eventually.of_forall h3)
  exact hUV h4 h2

/-- Every element of the enveloping semigroup of a minimal WAP system has a left inverse. -/
lemma left_inv (hmin : ∀ x : X, Dense (MulAction.orbit G x))
    (hwap : ∀ p ∈ envelopingSemigroup G X, Continuous p)
    {p : X → X} (hp : p ∈ envelopingSemigroup G X) : ∃ q : X → X, ∀ x, q (p x) = x := by
  have hcomp : IsCompact (envelopingSemigroup G X) := (isClosed_env (G := G) (X := X)).isCompact
  have hcr : ∀ r : X → X, Continuous (fun q : X → X => q ∘ r) :=
    fun r => continuous_pi fun x => continuous_apply (r x)
  have hS : IsCompact ((fun q : X → X => q ∘ p) '' envelopingSemigroup G X) :=
    hcomp.image (hcr p)
  have hne : ((fun q : X → X => q ∘ p) '' envelopingSemigroup G X).Nonempty :=
    ⟨_, Set.mem_image_of_mem _ hp⟩
  have hmul : ∀ a ∈ (fun q : X → X => q ∘ p) '' envelopingSemigroup G X,
      ∀ b ∈ (fun q : X → X => q ∘ p) '' envelopingSemigroup G X,
      a ∘ b ∈ (fun q : X → X => q ∘ p) '' envelopingSemigroup G X := by
    rintro _ ⟨q1, hq1, rfl⟩ _ ⟨q2, hq2, rfl⟩
    exact ⟨q1 ∘ p ∘ q2, comp_mem hq1 (comp_mem hp hq2), rfl⟩
  obtain ⟨m, ⟨q, hq, rfl⟩, hmm⟩ := @exists_idempotent_in_compact_subsemigroup (Function.End X) _
    (inferInstanceAs (TopologicalSpace (X → X))) (inferInstanceAs (T2Space (X → X)))
    hcr ((fun q : X → X => q ∘ p) '' envelopingSemigroup G X) hne hS hmul
  have hmE : q ∘ p ∈ envelopingSemigroup G X := comp_mem hq hp
  have hsurj := surj hmin hwap hmE
  refine ⟨q, fun x => ?_⟩
  obtain ⟨w, hw⟩ := hsurj x
  have := congrFun hmm w
  change (q ∘ p) ((q ∘ p) w) = (q ∘ p) w at this
  rw [hw] at this
  exact this

end OMA.W211099

theorem OMA.solution : type_of% @OMA.S_mo_211099.main := by
  intro G X _ _ _ _ _ _ hmin hwap x y hxy p hp hpxy
  obtain ⟨q, hq⟩ := OMA.W211099.left_inv hmin hwap hp
  apply hxy
  rw [← hq x, hpxy, hq y]
