import OMAStatements.S_mo_374940

-- Counterexample: I = ℕ, X k = the clopen subset {x | x n = false for all n < k} of
-- Cantor space ℕ → Bool, bonding maps = inclusions (open maps, since each X j is open
-- in X i).  A compatible family is constant, with value in the intersection of all the
-- X k, which is the single zero point.  So the inverse limit is one point, and the image
-- of the whole limit in X 0 is {0}, which is not open.  The presheaves are constant at
-- the trivial group.

open CategoryTheory

namespace OMA.Cex374940

-- The decreasing clopen sets A k = {x | x n = false for n < k} of Cantor space.
abbrev A (k : ℕ) : Set (ℕ → Bool) := {x | ∀ n, n < k → x n = false}

lemma A_eq (k : ℕ) :
    A k = ⋂ n ∈ {n : ℕ | n < k}, (fun x : ℕ → Bool => x n) ⁻¹' {false} := by
  ext x
  simp [A]

lemma isOpen_A (k : ℕ) : IsOpen (A k) := by
  rw [A_eq]
  exact (Set.finite_lt_nat k).isOpen_biInter
    fun n _ => (isOpen_discrete _).preimage (continuous_apply n)

lemma isClosed_A (k : ℕ) : IsClosed (A k) := by
  rw [A_eq]
  exact isClosed_biInter
    fun n _ => (isClosed_discrete _).preimage (continuous_apply n)

-- The stages: X k is the clopen subspace A k of Cantor space.
abbrev X (k : ℕ) : Type := {x : ℕ → Bool // ∀ n, n < k → x n = false}

instance instCompactX (k : ℕ) : CompactSpace (X k) :=
  isCompact_iff_compactSpace.mp (isClosed_A k).isCompact

-- Bonding maps: the inclusions.
def f {i j : ℕ} (h : i ≤ j) (x : X j) : X i :=
  ⟨x.1, fun n hn => x.2 n (lt_of_lt_of_le hn h)⟩

lemma continuous_f {i j : ℕ} (h : i ≤ j) : Continuous (f h) :=
  Continuous.subtype_mk continuous_subtype_val _

lemma isOpenMap_f {i j : ℕ} (h : i ≤ j) : IsOpenMap (f h) := by
  intro U hU
  obtain ⟨V, hV, rfl⟩ := isOpen_induced_iff.mp hU
  have key : f h '' (Subtype.val ⁻¹' V) = Subtype.val ⁻¹' (V ∩ A j) := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨hx, x.2⟩
    · rintro ⟨hy, hy2⟩
      exact ⟨⟨y.1, hy2⟩, hy, Subtype.ext rfl⟩
  rw [key]
  exact (hV.inter (isOpen_A j)).preimage continuous_subtype_val

-- The zero point of X 0.
def z : X 0 := ⟨fun _ => false, fun _ _ => rfl⟩

-- The points e n (indicator of n) of X 0; they converge to z.
def e (n : ℕ) : X 0 := ⟨fun m => decide (m = n), fun m hm => absurd hm (Nat.not_lt_zero m)⟩

lemma tendsto_e : Filter.Tendsto e Filter.atTop (nhds z) := by
  rw [tendsto_subtype_rng]
  rw [tendsto_pi_nhds]
  intro m
  refine tendsto_nhds_of_eventually_eq ?_
  filter_upwards [Filter.eventually_gt_atTop m] with n hn
  simp [e, z, hn.ne]

lemma not_isOpen_z : ¬ IsOpen ({z} : Set (X 0)) := by
  intro h
  have hz : ({z} : Set (X 0)) ∈ nhds z := h.mem_nhds rfl
  obtain ⟨n, hn⟩ := (tendsto_e.eventually hz).exists
  have h1 : (e n).1 n = z.1 n := by rw [Set.mem_singleton_iff.mp hn]
  simp [e, z] at h1

end OMA.Cex374940

open OMA.Cex374940

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_374940.main) := by
  intro h
  have h' := @h ℕ _ _ _ X _ _ _ (fun {i j} hij => f hij)
    (fun i => rfl) (fun i j k hij hjk => rfl) (fun i j hij => continuous_f hij)
    (fun i j hij => isOpenMap_f hij)
    (fun i => (Functor.const _).obj (AddCommGrpCat.of PUnit))
    (fun i j hij U => rfl) ⊤ 0
  apply not_isOpen_z
  convert h' using 1
  ext y
  constructor
  · rintro rfl
    exact ⟨⟨fun i => ⟨fun _ => false, fun _ _ => rfl⟩, fun i j hij => rfl⟩, trivial, rfl⟩
  · rintro ⟨x, -, rfl⟩
    apply Subtype.ext
    funext n
    have h1 := congrArg Subtype.val (x.2 0 (n + 1) (Nat.zero_le _))
    have h2 := (x.1 (n + 1)).2 n (Nat.lt_succ_self n)
    have h3 : (x.1 0).1 n = (x.1 (n + 1)).1 n := by rw [← h1]; rfl
    rw [h3, h2]; rfl
