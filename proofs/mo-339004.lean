import OMAStatements.S_mo_339004

lemma OMA.gen_inv {K M N : Type*} [Field K] [AddCommGroup M] [Module K M]
    [AddCommGroup N] [Module K N] (f : M →ₗ[K] N) :
    ∃ g : N →ₗ[K] M, ∀ x, f (g (f x)) = f x := by
  obtain ⟨r, hr⟩ := LinearMap.exists_rightInverse_of_surjective f.rangeRestrict
    (LinearMap.range_rangeRestrict f)
  obtain ⟨p, hp⟩ := LinearMap.exists_leftInverse_of_injective (LinearMap.range f).subtype
    (Submodule.ker_subtype _)
  refine ⟨r ∘ₗ p, fun x => ?_⟩
  have h1 : p (f x) = ⟨f x, LinearMap.mem_range_self f x⟩ :=
    LinearMap.congr_fun hp ⟨f x, LinearMap.mem_range_self f x⟩
  have h2 := congrArg (fun φ => (φ ⟨f x, LinearMap.mem_range_self f x⟩ : N)) hr
  simp only [LinearMap.comp_apply, LinearMap.id_apply] at h2
  simp only [LinearMap.comp_apply]
  rw [h1]
  simpa using h2

noncomputable def OMA.hom {K : Type*} [Field K] {V : ℕ → Type*} [∀ n, AddCommGroup (V n)]
    [∀ n, Module K (V n)] (d : ∀ n, V (n+1) →ₗ[K] V n)
    (g : ∀ n, V n →ₗ[K] V (n+1)) : ∀ n, V n →ₗ[K] V (n+1)
  | 0 => g 0
  | n+1 => g (n+1) ∘ₗ (LinearMap.id - OMA.hom d g n ∘ₗ d n)

lemma OMA.contract {K : Type*} [Field K] {V : ℕ → Type*} [∀ n, AddCommGroup (V n)]
    [∀ n, Module K (V n)] (d : ∀ n, V (n+1) →ₗ[K] V n)
    (h0 : LinearMap.range (d 0) = ⊤)
    (h : ∀ n, LinearMap.range (d (n+1)) = LinearMap.ker (d n)) :
    ∃ δ : ∀ n, V n →ₗ[K] V (n+1),
      d 0 ∘ₗ δ 0 = LinearMap.id ∧
      ∀ n, d (n+1) ∘ₗ δ (n+1) + δ n ∘ₗ d n = LinearMap.id := by
  have hdd : ∀ n (x : V (n+2)), d n (d (n+1) x) = 0 := by
    intro n x
    have : d (n+1) x ∈ LinearMap.ker (d n) := by
      rw [← h n]; exact LinearMap.mem_range_self _ _
    simpa using this
  choose g hg using fun n => OMA.gen_inv (K := K) (d n)
  set δ := OMA.hom d g with hδ
  have M0 : ∀ x : V 0, d 0 (δ 0 x) = x := by
    intro x
    have : x ∈ LinearMap.range (d 0) := by rw [h0]; trivial
    obtain ⟨z, rfl⟩ := this
    exact hg 0 z
  have step : ∀ n (x : V (n+1)), d n (δ n (d n x)) = d n x →
      d (n+1) (δ (n+1) x) + δ n (d n x) = x := by
    intro n x hx
    have hy : x - δ n (d n x) ∈ LinearMap.ker (d n) := by
      simp [hx]
    rw [← h n] at hy
    obtain ⟨z, hz⟩ := hy
    have e : δ (n+1) x = g (n+1) (x - δ n (d n x)) := rfl
    rw [e, ← hz, hg (n+1) z, hz]
    abel
  have main : ∀ n, (∀ x : V (n+1), d (n+1) (δ (n+1) x) + δ n (d n x) = x) := by
    intro n
    induction n with
    | zero =>
      intro x
      exact step 0 x (M0 _)
    | succ m ih =>
      intro x
      refine step (m+1) x ?_
      have := ih (d (m+1) x)
      rw [hdd] at this
      simpa using this
  exact ⟨δ, LinearMap.ext M0, fun n => LinearMap.ext fun x => main n x⟩

theorem OMA.solution : type_of% @OMA.S_mo_339004.main := by
  intro K G _ _ _ _ d ε hε hd0 _ _ hex
  refine OMA.contract (V := OMA.S_mo_339004.CE K G) d ?_ hex
  rw [LinearMap.range_eq_top]
  intro a
  refine ⟨exteriorPower.ιMulti K 0 (Fin.elim0 : Fin 0 → G) ⊗ₜ[K]
    (algebraMap K (UniversalEnvelopingAlgebra K G) a), ?_⟩
  rw [hd0]
  exact ε.commutes a
