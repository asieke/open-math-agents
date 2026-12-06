import OMAStatements.S_mo_460186

open FirstOrder FirstOrder.Language

namespace OMA.P460186

open OMA.S_mo_460186

structure Good {k : ℕ} (p : Fin k → ℝ) (W : Fin k → Fin k → ℝ) (q : ℕ) {n : ℕ}
    (label : Fin n → Fin k) (G : SimpleGraph (Fin n)) : Prop where
  pos : ∀ v, p (label v) ≠ 0
  zero : ∀ u v, W (label u) (label v) = 0 → ¬ G.Adj u v
  one : ∀ u v, u ≠ v → W (label u) (label v) = 1 → G.Adj u v
  ext : ∀ S : Finset (Fin n), S.card < q → ∀ N : Finset (Fin n), N ⊆ S → ∀ i, p i ≠ 0 →
    (∀ s ∈ S, W (label s) i = 0 → s ∉ N) → (∀ s ∈ S, W (label s) i = 1 → s ∈ N) →
    ∃ v, v ∉ S ∧ label v = i ∧ ∀ s ∈ S, (G.Adj v s ↔ s ∈ N)

theorem Good.mono {k : ℕ} {p : Fin k → ℝ} {W : Fin k → Fin k → ℝ} {q q' : ℕ} (h : q' ≤ q)
    {n : ℕ} {label : Fin n → Fin k} {G : SimpleGraph (Fin n)} (hg : Good p W q label G) :
    Good p W q' label G :=
  ⟨hg.pos, hg.zero, hg.one, fun S hS => hg.ext S (lt_of_lt_of_le hS h)⟩

structure Match {k n₁ n₂ m : ℕ} (l₁ : Fin n₁ → Fin k) (G₁ : SimpleGraph (Fin n₁))
    (l₂ : Fin n₂ → Fin k) (G₂ : SimpleGraph (Fin n₂))
    (xs : Fin m → Fin n₁) (ys : Fin m → Fin n₂) : Prop where
  lab : ∀ j, l₁ (xs j) = l₂ (ys j)
  eq : ∀ j j', xs j = xs j' ↔ ys j = ys j'
  adj : ∀ j j', G₁.Adj (xs j) (xs j') ↔ G₂.Adj (ys j) (ys j')

theorem Match.symm {k n₁ n₂ m : ℕ} {l₁ : Fin n₁ → Fin k} {G₁ : SimpleGraph (Fin n₁)}
    {l₂ : Fin n₂ → Fin k} {G₂ : SimpleGraph (Fin n₂)}
    {xs : Fin m → Fin n₁} {ys : Fin m → Fin n₂} (h : Match l₁ G₁ l₂ G₂ xs ys) :
    Match l₂ G₂ l₁ G₁ ys xs :=
  ⟨fun j => (h.lab j).symm, fun j j' => (h.eq j j').symm, fun j j' => (h.adj j j').symm⟩

theorem extend {k : ℕ} {p : Fin k → ℝ} {W : Fin k → Fin k → ℝ} {n₁ n₂ m : ℕ}
    {l₁ : Fin n₁ → Fin k} {G₁ : SimpleGraph (Fin n₁)}
    {l₂ : Fin n₂ → Fin k} {G₂ : SimpleGraph (Fin n₂)}
    (hg₁ : Good p W (m + 1) l₁ G₁) (hg₂ : Good p W (m + 1) l₂ G₂)
    {xs : Fin m → Fin n₁} {ys : Fin m → Fin n₂} (hm : Match l₁ G₁ l₂ G₂ xs ys) (x : Fin n₁) :
    ∃ y, Match l₁ G₁ l₂ G₂ (Fin.snoc xs x : Fin (m + 1) → Fin n₁)
      (Fin.snoc ys y : Fin (m + 1) → Fin n₂) := by
  classical
  by_cases hx : ∃ j, xs j = x
  · obtain ⟨j₀, rfl⟩ := hx
    refine ⟨ys j₀, ?_⟩
    have h1 : (Fin.snoc xs (xs j₀) : Fin (m + 1) → Fin n₁) =
        fun j => xs (Fin.lastCases j₀ (fun i => i) j) := by
      funext j
      refine Fin.lastCases ?_ (fun i => ?_) j <;> simp
    have h2 : (Fin.snoc ys (ys j₀) : Fin (m + 1) → Fin n₂) =
        fun j => ys (Fin.lastCases j₀ (fun i => i) j) := by
      funext j
      refine Fin.lastCases ?_ (fun i => ?_) j <;> simp
    rw [h1, h2]
    exact ⟨fun j => hm.lab _, fun j j' => hm.eq _ _, fun j j' => hm.adj _ _⟩
  · replace hx : ∀ j, xs j ≠ x := fun j h => hx ⟨j, h⟩
    have hS : (Finset.univ.image ys).card < m + 1 :=
      Nat.lt_succ_of_le (le_trans Finset.card_image_le (by simp))
    obtain ⟨y, hyS, hyl, hyadj⟩ := hg₂.ext (Finset.univ.image ys) hS
      ((Finset.univ.filter (fun j => G₁.Adj x (xs j))).image ys)
      (Finset.image_subset_image (Finset.filter_subset _ _)) (l₁ x) (hg₁.pos x)
      (by
        intro s _ hW hsN
        obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hsN
        rw [← hm.lab j] at hW
        exact hg₁.zero _ _ hW (Finset.mem_filter.1 hj).2.symm)
      (by
        intro s hs hW
        obtain ⟨j, _, rfl⟩ := Finset.mem_image.1 hs
        rw [← hm.lab j] at hW
        exact Finset.mem_image.2 ⟨j, Finset.mem_filter.2 ⟨Finset.mem_univ _,
          (hg₁.one _ _ (hx j) hW).symm⟩, rfl⟩)
    have hy : ∀ j, ys j ≠ y := fun j h => hyS (h ▸ Finset.mem_image_of_mem ys (Finset.mem_univ j))
    have hadj : ∀ j, G₂.Adj y (ys j) ↔ G₁.Adj x (xs j) := by
      intro j
      rw [hyadj _ (Finset.mem_image_of_mem ys (Finset.mem_univ j))]
      constructor
      · intro h
        obtain ⟨j', hj', hjj⟩ := Finset.mem_image.1 h
        have : xs j' = xs j := (hm.eq j' j).2 hjj
        rw [← this]
        exact (Finset.mem_filter.1 hj').2
      · intro h
        exact Finset.mem_image.2 ⟨j, Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩, rfl⟩
    refine ⟨y, ⟨fun j => ?_, fun j j' => ?_, fun j j' => ?_⟩⟩
    · refine Fin.lastCases ?_ (fun i => ?_) j
      · simp [hyl]
      · simp [hm.lab i]
    · refine Fin.lastCases ?_ (fun i => ?_) j <;> refine Fin.lastCases ?_ (fun i' => ?_) j'
      · simp
      · simp only [Fin.snoc_last, Fin.snoc_castSucc]
        exact ⟨fun h => absurd h.symm (hx i'), fun h => absurd h.symm (hy i')⟩
      · simp only [Fin.snoc_last, Fin.snoc_castSucc]
        exact ⟨fun h => absurd h (hx i), fun h => absurd h (hy i)⟩
      · simp only [Fin.snoc_castSucc]
        exact hm.eq i i'
    · refine Fin.lastCases ?_ (fun i => ?_) j <;> refine Fin.lastCases ?_ (fun i' => ?_) j'
      · simp
      · simp only [Fin.snoc_last, Fin.snoc_castSucc]
        exact (hadj i').symm
      · simp only [Fin.snoc_last, Fin.snoc_castSucc]
        rw [G₁.adj_comm, G₂.adj_comm]
        exact (hadj i).symm
      · simp only [Fin.snoc_castSucc]
        exact hm.adj i i'

/-- Realization of a bounded formula in a graph. -/
def Rz {n m : ℕ} (G : SimpleGraph (Fin n)) (φ : Language.graph.BoundedFormula Empty m)
    (xs : Fin m → Fin n) : Prop :=
  letI : Language.graph.Structure (Fin n) := G.structure
  φ.Realize default xs

theorem term_var {m : ℕ} (t : Language.graph.Term (Empty ⊕ Fin m)) :
    ∃ j : Fin m, t = Term.var (Sum.inr j) := by
  cases t with
  | var a =>
    cases a with
    | inl e => exact e.elim
    | inr j => exact ⟨j, rfl⟩
  | func f ts => exact isEmptyElim f

theorem ef {k : ℕ} (p : Fin k → ℝ) (W : Fin k → Fin k → ℝ) {m : ℕ}
    (φ : Language.graph.BoundedFormula Empty m) :
    ∃ r : ℕ, ∀ (n₁ n₂ : ℕ) (l₁ : Fin n₁ → Fin k) (G₁ : SimpleGraph (Fin n₁))
      (l₂ : Fin n₂ → Fin k) (G₂ : SimpleGraph (Fin n₂)),
      Good p W (m + r) l₁ G₁ → Good p W (m + r) l₂ G₂ →
      ∀ (xs : Fin m → Fin n₁) (ys : Fin m → Fin n₂), Match l₁ G₁ l₂ G₂ xs ys →
      (Rz G₁ φ xs ↔ Rz G₂ φ ys) := by
  induction φ with
  | falsum => exact ⟨0, fun _ _ _ _ _ _ _ _ _ _ _ => Iff.rfl⟩
  | equal t₁ t₂ =>
    refine ⟨0, fun n₁ n₂ l₁ G₁ l₂ G₂ _ _ xs ys hm => ?_⟩
    obtain ⟨j₁, rfl⟩ := term_var t₁
    obtain ⟨j₂, rfl⟩ := term_var t₂
    exact hm.eq j₁ j₂
  | rel R ts =>
    refine ⟨0, fun n₁ n₂ l₁ G₁ l₂ G₂ _ _ xs ys hm => ?_⟩
    cases R
    obtain ⟨j₁, h₁⟩ := term_var (ts 0)
    obtain ⟨j₂, h₂⟩ := term_var (ts 1)
    have a : Rz G₁ (BoundedFormula.rel graphRel.adj ts) xs ↔ G₁.Adj (xs j₁) (xs j₂) := by
      show G₁.Adj _ _ ↔ _
      beta_reduce
      rw [h₁, h₂]; rfl
    have b : Rz G₂ (BoundedFormula.rel graphRel.adj ts) ys ↔ G₂.Adj (ys j₁) (ys j₂) := by
      show G₂.Adj _ _ ↔ _
      beta_reduce
      rw [h₁, h₂]; rfl
    rw [a, b]
    exact hm.adj j₁ j₂
  | imp f₁ f₂ ih₁ ih₂ =>
    obtain ⟨r₁, h₁⟩ := ih₁
    obtain ⟨r₂, h₂⟩ := ih₂
    refine ⟨max r₁ r₂, fun n₁ n₂ l₁ G₁ l₂ G₂ hg₁ hg₂ xs ys hm => ?_⟩
    have a := h₁ n₁ n₂ l₁ G₁ l₂ G₂ (hg₁.mono (by omega)) (hg₂.mono (by omega)) xs ys hm
    have b := h₂ n₁ n₂ l₁ G₁ l₂ G₂ (hg₁.mono (by omega)) (hg₂.mono (by omega)) xs ys hm
    exact imp_congr a b
  | all f ih =>
    obtain ⟨r, h⟩ := ih
    refine ⟨r + 1, fun n₁ n₂ l₁ G₁ l₂ G₂ hg₁ hg₂ xs ys hm => ?_⟩
    constructor
    · intro H y
      obtain ⟨x, hx⟩ := extend (hg₂.mono (by omega)) (hg₁.mono (by omega)) hm.symm y
      exact (h _ _ _ _ _ _ (hg₁.mono (by omega)) (hg₂.mono (by omega)) _ _ hx.symm).1 (H x)
    · intro H x
      obtain ⟨y, hy⟩ := extend (hg₁.mono (by omega)) (hg₂.mono (by omega)) hm x
      exact (h _ _ _ _ _ _ (hg₁.mono (by omega)) (hg₂.mono (by omega)) _ _ hy).2 (H y)

theorem ef_sentence {k : ℕ} (p : Fin k → ℝ) (W : Fin k → Fin k → ℝ)
    (φ : Language.graph.Sentence) :
    ∃ q : ℕ, ∀ (n₁ n₂ : ℕ) (l₁ : Fin n₁ → Fin k) (G₁ : SimpleGraph (Fin n₁))
      (l₂ : Fin n₂ → Fin k) (G₂ : SimpleGraph (Fin n₂)),
      Good p W q l₁ G₁ → Good p W q l₂ G₂ → (satisfies G₁ φ ↔ satisfies G₂ φ) := by
  obtain ⟨r, h⟩ := ef p W (m := 0) φ
  refine ⟨r, fun n₁ n₂ l₁ G₁ l₂ G₂ hg₁ hg₂ => ?_⟩
  have := h n₁ n₂ l₁ G₁ l₂ G₂ (hg₁.mono (by omega)) (hg₂.mono (by omega)) default default
    ⟨fun j => j.elim0, fun j => j.elim0, fun j => j.elim0⟩
  exact this


/-- single-coordinate weight -/
def mw {k n : ℕ} (W : Fin k → Fin k → ℝ) (l : Fin n → Fin k) (e : Fin n × Fin n) (b : Bool) : ℝ :=
  if e.1 < e.2 then (if b = true then W (l e.1) (l e.2) else 1 - W (l e.1) (l e.2))
  else (if b = true then 0 else 1)

/-- pattern weight -/
def gg {k n : ℕ} (W : Fin k → Fin k → ℝ) (l : Fin n → Fin k) (N : Finset (Fin n))
    (v s : Fin n) : ℝ :=
  if s ∈ N then W (l v) (l s) else 1 - W (l v) (l s)

/-- A coding of graphs by Boolean matrices. -/
def IsCode {n : ℕ} (c : SimpleGraph (Fin n) → Fin n × Fin n → Bool) : Prop :=
  ∀ G e, c G e = true ↔ (e.1 < e.2 ∧ G.Adj e.1 e.2)

theorem exists_code (n : ℕ) : ∃ c : SimpleGraph (Fin n) → Fin n × Fin n → Bool, IsCode c := by
  classical
  exact ⟨fun G e => decide (e.1 < e.2 ∧ G.Adj e.1 e.2), fun G e => by simp⟩

theorem sw_eq {k n : ℕ} (p : Fin k → ℝ) (W : Fin k → Fin k → ℝ) (l : Fin n → Fin k)
    (G : SimpleGraph (Fin n)) {c : SimpleGraph (Fin n) → Fin n × Fin n → Bool} (hc : IsCode c) :
    sampleWeight p W l G = (∏ v, p (l v)) * ∏ e, mw W l e (c G e) := by
  unfold sampleWeight
  congr 1
  rw [Finset.prod_filter]
  refine Finset.prod_congr rfl (fun e _ => ?_)
  unfold mw
  by_cases h : e.1 < e.2
  · by_cases h2 : G.Adj e.1 e.2
    · have : c G e = true := (hc G e).2 ⟨h, h2⟩
      simp [h, h2, this]
    · have : c G e = false := by
        rw [← Bool.not_eq_true]; exact fun h3 => h2 ((hc G e).1 h3).2
      simp [h, h2, this]
  · have : c G e = false := by
      rw [← Bool.not_eq_true]; exact fun h3 => h ((hc G e).1 h3).1
    simp [h, this]

theorem code_inj {n : ℕ} {c : SimpleGraph (Fin n) → Fin n × Fin n → Bool} (hc : IsCode c) :
    Function.Injective c := by
  intro G G' h
  ext u v
  rcases lt_trichotomy u v with huv | huv | huv
  · have h1 := hc G (u, v)
    have h2 := hc G' (u, v)
    rw [h] at h1
    simp only [huv, true_and] at h1 h2
    exact h1.symm.trans h2
  · subst huv
    simp
  · have h1 := hc G (v, u)
    have h2 := hc G' (v, u)
    rw [h] at h1
    simp only [huv, true_and] at h1 h2
    rw [G.adj_comm, G'.adj_comm]
    exact h1.symm.trans h2

theorem code_range {k n : ℕ} (W : Fin k → Fin k → ℝ) (l : Fin n → Fin k)
    {c : SimpleGraph (Fin n) → Fin n × Fin n → Bool} (hc : IsCode c)
    (x : Fin n × Fin n → Bool) (hx : x ∉ Set.range c) : ∏ e, mw W l e (x e) = 0 := by
  by_contra hne
  apply hx
  have hsup : ∀ e, x e = true → e.1 < e.2 := by
    intro e he
    by_contra hlt
    apply hne
    refine Finset.prod_eq_zero (Finset.mem_univ e) ?_
    simp [mw, hlt, he]
  refine ⟨SimpleGraph.fromRel (fun u v => x (u, v) = true), ?_⟩
  funext e
  rw [Bool.eq_iff_iff, hc]
  simp only [SimpleGraph.fromRel_adj]
  constructor
  · rintro ⟨h1, h2, h3 | h3⟩
    · exact h3
    · exact absurd (hsup _ h3) (not_lt.2 h1.le)
  · intro h
    exact ⟨hsup e h, (hsup e h).ne, Or.inl h⟩

/-- Transfer of a weighted graph sum to a product-weighted matrix sum. -/
theorem sum_graph {k n : ℕ} (W : Fin k → Fin k → ℝ) (l : Fin n → Fin k)
    {c : SimpleGraph (Fin n) → Fin n × Fin n → Bool} (hc : IsCode c)
    (F : SimpleGraph (Fin n) → ℝ) (H : (Fin n × Fin n → Bool) → ℝ) (hF : ∀ G, F G = H (c G)) :
    ∑ G, (∏ e, mw W l e (c G e)) * F G = ∑ x, (∏ e, mw W l e (x e)) * H x := by
  refine Finset.sum_of_injOn c (code_inj hc).injOn (fun _ _ => Finset.mem_univ _) ?_ ?_
  · intro x _ hx
    rw [code_range W l hc x (fun h => hx (by simpa using h)), zero_mul]
  · intro G _
    rw [hF]

/-- Cylinder computation. -/
theorem cyl {k n : ℕ} (W : Fin k → Fin k → ℝ) (l : Fin n → Fin k)
    (C : Fin n × Fin n → Bool → Prop) [∀ e b, Decidable (C e b)] :
    ∑ x : Fin n × Fin n → Bool, (∏ e, mw W l e (x e)) * (if ∀ e, C e (x e) then (1 : ℝ) else 0) =
      ∏ e, ∑ b, mw W l e b * (if C e b then (1 : ℝ) else 0) := by
  rw [Fintype.prod_sum]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  rw [Finset.prod_mul_distrib]
  congr 1
  rw [Finset.prod_ite_zero]
  simp


/-- The single-coordinate constraint. -/
def CC {n : ℕ} (S N T : Finset (Fin n)) (e : Fin n × Fin n) (b : Bool) : Prop :=
  e.1 < e.2 → ((e.1 ∈ T → e.2 ∈ S → (b = true ↔ e.2 ∈ N)) ∧
    (e.1 ∈ S → e.2 ∈ T → (b = true ↔ e.1 ∈ N)))

instance instDecCC {n : ℕ} (S N T : Finset (Fin n)) (e : Fin n × Fin n) (b : Bool) :
    Decidable (CC S N T e b) := by
  unfold CC; infer_instance

theorem CC_code {n : ℕ} {c : SimpleGraph (Fin n) → Fin n × Fin n → Bool} (hc : IsCode c)
    {S N T : Finset (Fin n)} (hd : Disjoint T S) (G : SimpleGraph (Fin n)) :
    (∀ e, CC S N T e (c G e)) ↔ ∀ v ∈ T, ∀ s ∈ S, (G.Adj v s ↔ s ∈ N) := by
  constructor
  · intro h v hv s hs
    have hne : v ≠ s := fun h' => Finset.disjoint_left.1 hd hv (h' ▸ hs)
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · have h1 := (h (v, s) hlt).1 hv hs
      have h2 := hc G (v, s)
      simp only [hlt, true_and] at h2
      exact h2.symm.trans h1
    · have h1 := (h (s, v) hlt).2 hs hv
      have h2 := hc G (s, v)
      simp only [hlt, true_and] at h2
      rw [G.adj_comm]
      exact h2.symm.trans h1
  · intro h e hlt
    have h2 := hc G e
    simp only [hlt, true_and] at h2
    refine ⟨fun h1 h3 => h2.trans (h _ h1 _ h3), fun h1 h3 => h2.trans ?_⟩
    rw [G.adj_comm]
    exact h _ h3 _ h1

theorem single {k n : ℕ} (W : Fin k → Fin k → ℝ) (hsym : ∀ i j, W i j = W j i)
    (l : Fin n → Fin k) (S N T : Finset (Fin n)) (hd : Disjoint T S) (e : Fin n × Fin n) :
    ∑ b, mw W l e b * (if CC S N T e b then (1 : ℝ) else 0) =
      (if e.1 < e.2 ∧ e.1 ∈ T ∧ e.2 ∈ S then gg W l N e.1 e.2 else 1) *
      (if e.1 < e.2 ∧ e.1 ∈ S ∧ e.2 ∈ T then gg W l N e.2 e.1 else 1) := by
  have hd1 : ∀ x, x ∈ T → x ∉ S := fun x h => Finset.disjoint_left.1 hd h
  rw [Fintype.sum_bool]
  by_cases hlt : e.1 < e.2
  · by_cases a1 : e.1 ∈ T
    · have a3 : e.1 ∉ S := hd1 _ a1
      by_cases a2 : e.2 ∈ S
      · by_cases n2 : e.2 ∈ N
        · simp [mw, CC, gg, hlt, a1, a2, a3, n2]
        · simp [mw, CC, gg, hlt, a1, a2, a3, n2]
      · simp [mw, CC, hlt, a1, a2, a3]
    · by_cases a3 : e.1 ∈ S
      · by_cases a4 : e.2 ∈ T
        · by_cases n1 : e.1 ∈ N
          · simp [mw, CC, gg, hlt, a1, a3, a4, n1, hsym (l e.2) (l e.1)]
          · simp [mw, CC, gg, hlt, a1, a3, a4, n1, hsym (l e.2) (l e.1)]
        · simp [mw, CC, hlt, a1, a3, a4]
      · simp [mw, CC, hlt, a1, a3]
  · simp [mw, CC, hlt]

theorem prodK {n : ℕ} (S T : Finset (Fin n)) (hd : Disjoint T S) (f : Fin n → Fin n → ℝ) :
    ∏ e : Fin n × Fin n, ((if e.1 < e.2 ∧ e.1 ∈ T ∧ e.2 ∈ S then f e.1 e.2 else 1) *
      (if e.1 < e.2 ∧ e.1 ∈ S ∧ e.2 ∈ T then f e.2 e.1 else 1)) =
      ∏ v ∈ T, ∏ s ∈ S, f v s := by
  rw [Finset.prod_mul_distrib]
  have h2 : ∏ e : Fin n × Fin n, (if e.1 < e.2 ∧ e.1 ∈ S ∧ e.2 ∈ T then f e.2 e.1 else 1) =
      ∏ e : Fin n × Fin n, (if e.2 < e.1 ∧ e.2 ∈ S ∧ e.1 ∈ T then f e.1 e.2 else 1) :=
    Fintype.prod_equiv (Equiv.prodComm (Fin n) (Fin n)) _ _ (fun e => rfl)
  rw [h2, ← Finset.prod_mul_distrib]
  have h3 : ∀ e : Fin n × Fin n,
      (if e.1 < e.2 ∧ e.1 ∈ T ∧ e.2 ∈ S then f e.1 e.2 else 1) *
        (if e.2 < e.1 ∧ e.2 ∈ S ∧ e.1 ∈ T then f e.1 e.2 else 1) =
      if e.1 ∈ T then (if e.2 ∈ S then f e.1 e.2 else 1) else 1 := by
    intro e
    by_cases a1 : e.1 ∈ T
    · by_cases a2 : e.2 ∈ S
      · have hne : e.1 ≠ e.2 := fun h => Finset.disjoint_left.1 hd a1 (h ▸ a2)
        rcases lt_or_gt_of_ne hne with h | h
        · simp [a1, a2, h, not_lt.2 h.le]
        · simp [a1, a2, h, not_lt.2 h.le]
      · simp [a1, a2]
    · simp [a1]
  simp_rw [h3]
  rw [Fintype.prod_prod_type]
  rw [← Finset.prod_subset (Finset.subset_univ T)]
  · refine Finset.prod_congr rfl (fun a ha => ?_)
    rw [← Finset.prod_subset (Finset.subset_univ S)]
    · exact Finset.prod_congr rfl (fun b hb => by simp [ha, hb])
    · intro b _ hb; simp [ha, hb]
  · intro a _ ha; simp [ha]

/-- The vertex `v` realizes the pattern `N` on `S`. -/
def Wk {n : ℕ} (S N : Finset (Fin n)) (v : Fin n) (G : SimpleGraph (Fin n)) : Prop :=
  ∀ s ∈ S, (G.Adj v s ↔ s ∈ N)

/-- Probability of a cylinder: prescribed adjacency between `T` and `S`. -/
theorem cylG {k n : ℕ} (W : Fin k → Fin k → ℝ) (hsym : ∀ i j, W i j = W j i)
    (l : Fin n → Fin k) {c : SimpleGraph (Fin n) → Fin n × Fin n → Bool} (hc : IsCode c)
    (S N T : Finset (Fin n)) (hd : Disjoint T S)
    (dec : ∀ G : SimpleGraph (Fin n), Decidable (∀ v ∈ T, Wk S N v G)) :
    ∑ G : SimpleGraph (Fin n), (∏ e, mw W l e (c G e)) *
        (@ite ℝ (∀ v ∈ T, Wk S N v G) (dec G) 1 0) =
      ∏ v ∈ T, ∏ s ∈ S, gg W l N v s := by
  rw [sum_graph W l hc _ (fun x => if ∀ e, CC S N T e (x e) then (1 : ℝ) else 0)]
  · rw [cyl]
    simp_rw [single W hsym l S N T hd]
    exact prodK S T hd _
  · intro G
    have h := CC_code hc (N := N) hd G
    by_cases h' : ∀ v ∈ T, Wk S N v G
    · rw [if_pos h', if_pos (h.2 h')]
    · rw [if_neg h', if_neg (fun h'' => h' (h.1 h''))]

open Classical in
/-- Inclusion-exclusion: from all cylinder probabilities to the probability that no index
in `V` satisfies its condition. -/
theorem incl_excl {Ω ι : Type} [Fintype Ω] (μ : Ω → ℝ) (A : ι → Ω → Prop)
    (V : Finset ι) (c : ι → ℝ)
    (h : ∀ T ⊆ V, ∑ ω, μ ω * (if ∀ v ∈ T, A v ω then (1 : ℝ) else 0) = ∏ v ∈ T, c v) :
    ∑ ω, μ ω * (if ∀ v ∈ V, ¬ A v ω then (1 : ℝ) else 0) = ∏ v ∈ V, (1 - c v) := by
  have h1 : ∀ ω, (if ∀ v ∈ V, ¬ A v ω then (1 : ℝ) else 0) =
      ∑ T ∈ V.powerset, (-1) ^ T.card * (if ∀ v ∈ T, A v ω then (1 : ℝ) else 0) := by
    intro ω
    have e1 : (if ∀ v ∈ V, ¬ A v ω then (1 : ℝ) else 0) =
        ∏ v ∈ V, (-(if A v ω then (1 : ℝ) else 0) + 1) := by
      have : ∀ v, (-(if A v ω then (1 : ℝ) else 0) + 1) = if ¬ A v ω then (1 : ℝ) else 0 := by
        intro v
        by_cases hv : A v ω <;> simp [hv]
      simp_rw [this]
      rw [Finset.prod_ite_zero]
      simp
    rw [e1, Finset.prod_add]
    refine Finset.sum_congr rfl (fun T _ => ?_)
    rw [Finset.prod_const_one, mul_one, Finset.prod_neg, Finset.prod_ite_zero]
    simp
  have h2 : ∏ v ∈ V, (1 - c v) = ∑ T ∈ V.powerset, (-1) ^ T.card * ∏ v ∈ T, c v := by
    have : ∀ v, (1 - c v) = -c v + 1 := fun v => by ring
    simp_rw [this]
    rw [Finset.prod_add]
    refine Finset.sum_congr rfl (fun T _ => ?_)
    rw [Finset.prod_const_one, mul_one, Finset.prod_neg]
  simp_rw [h1, Finset.mul_sum]
  rw [Finset.sum_comm, h2]
  refine Finset.sum_congr rfl (fun T hT => ?_)
  rw [← h T (Finset.mem_powerset.1 hT), Finset.mul_sum]
  refine Finset.sum_congr rfl (fun ω _ => ?_)
  ring

/-- Inclusion-exclusion with arbitrary decidability instances. -/
theorem incl_excl' {Ω ι : Type} [Fintype Ω] (μ : Ω → ℝ) (A : ι → Ω → Prop)
    (V : Finset ι) (c : ι → ℝ)
    (dec1 : ∀ (T : Finset ι) (ω : Ω), Decidable (∀ v ∈ T, A v ω))
    (dec2 : ∀ ω : Ω, Decidable (∀ v ∈ V, ¬ A v ω))
    (h : ∀ T ⊆ V, ∑ ω, μ ω * (@ite ℝ (∀ v ∈ T, A v ω) (dec1 T ω) 1 0) = ∏ v ∈ T, c v) :
    ∑ ω, μ ω * (@ite ℝ (∀ v ∈ V, ¬ A v ω) (dec2 ω) 1 0) = ∏ v ∈ V, (1 - c v) := by
  have h' := incl_excl μ A V c (fun T hT => by
    rw [← h T hT]
    refine Finset.sum_congr rfl (fun ω _ => ?_)
    congr)
  rw [← h']
  refine Finset.sum_congr rfl (fun ω _ => ?_)
  congr

/-- The failure event of one extension pattern. -/
def BadE {k n : ℕ} (p : Fin k → ℝ) (W : Fin k → Fin k → ℝ) (S N : Finset (Fin n)) (i : Fin k)
    (l : Fin n → Fin k) (G : SimpleGraph (Fin n)) : Prop :=
  p i ≠ 0 ∧ (∀ s ∈ S, W (l s) i = 0 → s ∉ N) ∧ (∀ s ∈ S, W (l s) i = 1 → s ∈ N) ∧
    ∀ v, v ∉ S → ¬ (l v = i ∧ Wk S N v G)

open Classical in
theorem graph_bound {k n : ℕ} (p : Fin k → ℝ) (W : Fin k → Fin k → ℝ)
    (hW : ∀ i j, W i j ∈ Set.Icc (0 : ℝ) 1) (hsym : ∀ i j, W i j = W j i)
    (δ : ℝ) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hδ : ∀ a b, (W a b ≠ 0 → δ ≤ W a b) ∧ (W a b ≠ 1 → δ ≤ 1 - W a b))
    (l : Fin n → Fin k) {c : SimpleGraph (Fin n) → Fin n × Fin n → Bool} (hc : IsCode c)
    (S N : Finset (Fin n)) (i : Fin k) :
    ∑ G : SimpleGraph (Fin n), (∏ e, mw W l e (c G e)) *
        (if BadE p W S N i l G then (1 : ℝ) else 0) ≤
      ∏ v, (if v ∉ S ∧ l v = i then 1 - δ ^ S.card else 1) := by
  have hr : (0 : ℝ) ≤ 1 - δ ^ S.card := sub_nonneg.2 (pow_le_one₀ hδ0.le hδ1)
  have hRHS : (0 : ℝ) ≤ ∏ v, (if v ∉ S ∧ l v = i then 1 - δ ^ S.card else 1) := by
    refine Finset.prod_nonneg (fun v _ => ?_)
    split_ifs
    · exact hr
    · exact zero_le_one
  by_cases hcons : p i ≠ 0 ∧ (∀ s ∈ S, W (l s) i = 0 → s ∉ N) ∧ (∀ s ∈ S, W (l s) i = 1 → s ∈ N)
  · have key : ∀ G : SimpleGraph (Fin n), (if BadE p W S N i l G then (1 : ℝ) else 0) =
        (if ∀ v ∈ Finset.univ.filter (fun v => v ∉ S ∧ l v = i), ¬ Wk S N v G
          then (1 : ℝ) else 0) := by
      intro G
      have hiff : BadE p W S N i l G ↔
          ∀ v ∈ Finset.univ.filter (fun v => v ∉ S ∧ l v = i), ¬ Wk S N v G := by
        constructor
        · intro hb v hv hw
          have hv' := (Finset.mem_filter.1 hv).2
          exact hb.2.2.2 v hv'.1 ⟨hv'.2, hw⟩
        · intro hb
          exact ⟨hcons.1, hcons.2.1, hcons.2.2, fun v hv hh =>
            hb v (Finset.mem_filter.2 ⟨Finset.mem_univ _, hv, hh.1⟩) hh.2⟩
      by_cases hb : BadE p W S N i l G
      · rw [if_pos hb, if_pos (hiff.1 hb)]
      · rw [if_neg hb, if_neg (fun h => hb (hiff.2 h))]
    simp_rw [key]
    rw [incl_excl' (fun G : SimpleGraph (Fin n) => ∏ e, mw W l e (c G e)) (fun v G => Wk S N v G)
      (Finset.univ.filter (fun v => v ∉ S ∧ l v = i)) (fun v => ∏ s ∈ S, gg W l N v s)
      (fun T G => Classical.propDecidable _) (fun G => inferInstance)
      (fun T hT => cylG W hsym l hc S N T (Finset.disjoint_left.2
        (fun x hx hxS => (Finset.mem_filter.1 (hT hx)).2.1 hxS)) _)]
    rw [← Finset.prod_filter]
    refine Finset.prod_le_prod (fun v hv => ?_) (fun v hv => ?_)
    · refine sub_nonneg.2 (Finset.prod_le_one (fun s _ => ?_) (fun s _ => ?_))
      · unfold gg
        split_ifs
        · exact (hW _ _).1
        · exact sub_nonneg.2 (hW _ _).2
      · unfold gg
        split_ifs
        · exact (hW _ _).2
        · exact sub_le_self _ (hW _ _).1
    · have hv' := (Finset.mem_filter.1 hv).2
      refine sub_le_sub_left ?_ 1
      rw [← Finset.prod_const]
      refine Finset.prod_le_prod (fun _ _ => hδ0.le) (fun s hs => ?_)
      unfold gg
      rw [hv'.2, hsym i (l s)]
      split_ifs with hN
      · exact (hδ _ _).1 (fun h0 => hcons.2.1 s hs h0 hN)
      · exact (hδ _ _).2 (fun h1 => hN (hcons.2.2 s hs h1))
  · refine le_trans (le_of_eq ?_) hRHS
    refine Finset.sum_eq_zero (fun G _ => ?_)
    rw [if_neg (fun hb : BadE p W S N i l G => hcons ⟨hb.1, hb.2.1, hb.2.2.1⟩), mul_zero]

theorem label_sum {k n : ℕ} (p : Fin k → ℝ) (hp1 : ∑ i, p i = 1) (S : Finset (Fin n))
    (i : Fin k) (d : ℝ) :
    ∑ l : Fin n → Fin k, (∏ v, p (l v)) * ∏ v, (if v ∉ S ∧ l v = i then 1 - d else 1) =
      (1 - p i * d) ^ (n - S.card) := by
  simp_rw [← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun (v : Fin n) (c : Fin k) => p c * (if v ∉ S ∧ c = i then 1 - d else 1))]
  have h1 : ∀ v : Fin n, ∑ c, p c * (if v ∉ S ∧ c = i then 1 - d else 1) =
      if v ∈ S then 1 else 1 - p i * d := by
    intro v
    by_cases hv : v ∈ S
    · simp [hv, hp1]
    · have h2 : ∀ c, p c * (if v ∉ S ∧ c = i then 1 - d else 1) =
          p c - (if c = i then p c * d else 0) := by
        intro c
        by_cases hc : c = i
        · simp [hv, hc]; ring
        · simp [hc]
      simp_rw [h2]
      rw [Finset.sum_sub_distrib, hp1, Finset.sum_ite_eq' Finset.univ i (fun c => p c * d)]
      simp [hv]
  simp_rw [h1]
  rw [Finset.prod_ite, Finset.prod_const_one, one_mul, Finset.prod_const]
  congr 1
  have h3 : Finset.univ.filter (fun v => ¬ v ∈ S) = Sᶜ := by
    ext v; simp
  rw [h3, Finset.card_compl, Fintype.card_fin]

theorem sw_nonneg {k n : ℕ} (p : Fin k → ℝ) (W : Fin k → Fin k → ℝ) (hp0 : ∀ i, 0 ≤ p i)
    (hW : ∀ i j, W i j ∈ Set.Icc (0 : ℝ) 1) (l : Fin n → Fin k) (G : SimpleGraph (Fin n)) :
    0 ≤ sampleWeight p W l G := by
  unfold sampleWeight
  refine mul_nonneg (Finset.prod_nonneg (fun v _ => hp0 _)) (Finset.prod_nonneg (fun e _ => ?_))
  split_ifs
  · exact (hW _ _).1
  · exact sub_nonneg.2 (hW _ _).2

open Classical in
theorem event_bound {k n : ℕ} (p : Fin k → ℝ) (W : Fin k → Fin k → ℝ)
    (hp0 : ∀ i, 0 ≤ p i) (hp1 : ∑ i, p i = 1)
    (hW : ∀ i j, W i j ∈ Set.Icc (0 : ℝ) 1) (hsym : ∀ i j, W i j = W j i)
    (δ : ℝ) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hδ : ∀ a b, (W a b ≠ 0 → δ ≤ W a b) ∧ (W a b ≠ 1 → δ ≤ 1 - W a b))
    (c0 : ℝ) (hc0 : 0 < c0) (hc1 : c0 ≤ 1) (hcp : ∀ i, p i ≠ 0 → c0 ≤ p i)
    (q : ℕ) (S N : Finset (Fin n)) (hS : S.card ≤ q) (i : Fin k) :
    ∑ l : Fin n → Fin k, ∑ G : SimpleGraph (Fin n),
        sampleWeight p W l G * (if BadE p W S N i l G then (1 : ℝ) else 0) ≤
      (1 - c0 * δ ^ q) ^ (n - S.card) := by
  obtain ⟨c, hc⟩ := exists_code n
  have hq1 : δ ^ q ≤ 1 := pow_le_one₀ hδ0.le hδ1
  have hq0 : 0 < δ ^ q := pow_pos hδ0 q
  have hr0 : 0 ≤ 1 - c0 * δ ^ q := by nlinarith
  by_cases hpi : p i = 0
  · refine le_trans (le_of_eq ?_) (pow_nonneg hr0 _)
    refine Finset.sum_eq_zero (fun l _ => Finset.sum_eq_zero (fun G _ => ?_))
    rw [if_neg (fun hb : BadE p W S N i l G => hb.1 hpi), mul_zero]
  · have hpi1 : p i ≤ 1 := by
      rw [← hp1]
      exact Finset.single_le_sum (fun j _ => hp0 j) (Finset.mem_univ i)
    have hS1 : δ ^ S.card ≤ 1 := pow_le_one₀ hδ0.le hδ1
    have hS0 : 0 < δ ^ S.card := pow_pos hδ0 _
    have hqS : δ ^ q ≤ δ ^ S.card := pow_le_pow_of_le_one hδ0.le hδ1 hS
    calc ∑ l : Fin n → Fin k, ∑ G : SimpleGraph (Fin n),
          sampleWeight p W l G * (if BadE p W S N i l G then (1 : ℝ) else 0)
        = ∑ l : Fin n → Fin k, (∏ v, p (l v)) * ∑ G : SimpleGraph (Fin n),
            (∏ e, mw W l e (c G e)) * (if BadE p W S N i l G then (1 : ℝ) else 0) := by
          refine Finset.sum_congr rfl (fun l _ => ?_)
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl (fun G _ => ?_)
          rw [sw_eq p W l G hc, mul_assoc]
      _ ≤ ∑ l : Fin n → Fin k, (∏ v, p (l v)) *
            ∏ v, (if v ∉ S ∧ l v = i then 1 - δ ^ S.card else 1) := by
          refine Finset.sum_le_sum (fun l _ => ?_)
          exact mul_le_mul_of_nonneg_left (graph_bound p W hW hsym δ hδ0 hδ1 hδ l hc S N i)
            (Finset.prod_nonneg (fun v _ => hp0 _))
      _ = (1 - p i * δ ^ S.card) ^ (n - S.card) := label_sum p hp1 S i _
      _ ≤ (1 - c0 * δ ^ q) ^ (n - S.card) := by
          refine pow_le_pow_left₀ ?_ ?_ _
          · nlinarith [hp0 i]
          · have := hcp i hpi
            have h4 : c0 * δ ^ q ≤ p i * δ ^ S.card :=
              mul_le_mul this hqS hq0.le (hp0 i)
            linarith

theorem sw_zero_of_p {k n : ℕ} (p : Fin k → ℝ) (W : Fin k → Fin k → ℝ) (l : Fin n → Fin k)
    (G : SimpleGraph (Fin n)) (v : Fin n) (h : p (l v) = 0) : sampleWeight p W l G = 0 := by
  unfold sampleWeight
  rw [Finset.prod_eq_zero (Finset.mem_univ v) h, zero_mul]

theorem sw_zero_of_adj {k n : ℕ} (p : Fin k → ℝ) (W : Fin k → Fin k → ℝ)
    (hsym : ∀ i j, W i j = W j i) (l : Fin n → Fin k)
    (G : SimpleGraph (Fin n)) (u v : Fin n) (hW0 : W (l u) (l v) = 0) (ha : G.Adj u v) :
    sampleWeight p W l G = 0 := by
  unfold sampleWeight
  rcases lt_or_gt_of_ne ha.ne with h | h
  · rw [Finset.prod_eq_zero (i := (u, v)) (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩)
      (by simp [ha, hW0]), mul_zero]
  · rw [Finset.prod_eq_zero (i := (v, u)) (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩)
      (by simp [ha.symm, hsym (l v) (l u), hW0]), mul_zero]

theorem sw_zero_of_nonadj {k n : ℕ} (p : Fin k → ℝ) (W : Fin k → Fin k → ℝ)
    (hsym : ∀ i j, W i j = W j i) (l : Fin n → Fin k)
    (G : SimpleGraph (Fin n)) (u v : Fin n) (hne : u ≠ v) (hW1 : W (l u) (l v) = 1)
    (ha : ¬ G.Adj u v) : sampleWeight p W l G = 0 := by
  have ha' : ¬ G.Adj v u := fun h' => ha h'.symm
  unfold sampleWeight
  rcases lt_or_gt_of_ne hne with h | h
  · rw [Finset.prod_eq_zero (i := (u, v)) (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩)
      (by simp [ha, hW1]), mul_zero]
  · rw [Finset.prod_eq_zero (i := (v, u)) (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩)
      (by simp [ha', hsym (l v) (l u), hW1]), mul_zero]

/-- Sets of fewer than `q` vertices. -/
def smallSets (n q : ℕ) : Finset (Finset (Fin n)) :=
  Finset.univ.filter (fun S => S.card < q)

/-- Index set of the union bound. -/
def idx (n q k : ℕ) : Finset (Finset (Fin n) × Finset (Fin n) × Fin k) :=
  smallSets n q ×ˢ smallSets n q ×ˢ Finset.univ

open Classical in
theorem pointwise {k n : ℕ} (p : Fin k → ℝ) (W : Fin k → Fin k → ℝ)
    (hp0 : ∀ i, 0 ≤ p i) (hW : ∀ i j, W i j ∈ Set.Icc (0 : ℝ) 1) (hsym : ∀ i j, W i j = W j i)
    (q : ℕ) (l : Fin n → Fin k) (G : SimpleGraph (Fin n)) :
    (if Good p W q l G then 0 else sampleWeight p W l G) ≤
      ∑ t ∈ idx n q k, sampleWeight p W l G *
        (if BadE p W t.1 t.2.1 t.2.2 l G then (1 : ℝ) else 0) := by
  have hnn : ∀ t : Finset (Fin n) × Finset (Fin n) × Fin k, 0 ≤ sampleWeight p W l G *
      (if BadE p W t.1 t.2.1 t.2.2 l G then (1 : ℝ) else 0) := by
    intro t
    refine mul_nonneg (sw_nonneg p W hp0 hW l G) ?_
    split_ifs <;> norm_num
  by_cases hg : Good p W q l G
  · rw [if_pos hg]
    exact Finset.sum_nonneg (fun t _ => hnn t)
  · rw [if_neg hg]
    by_cases h0 : sampleWeight p W l G = 0
    · rw [h0]
      exact Finset.sum_nonneg (fun t _ => by rw [zero_mul])
    · by_contra hcon
      apply hg
      refine ⟨fun v h => h0 (sw_zero_of_p p W l G v h),
        fun u v hW0 ha => h0 (sw_zero_of_adj p W hsym l G u v hW0 ha),
        fun u v hne hW1 => by_contra (fun ha => h0 (sw_zero_of_nonadj p W hsym l G u v hne hW1 ha)),
        fun S hS N hNS i hpi hz ho => ?_⟩
      by_contra hno
      apply hcon
      have hbad : BadE p W S N i l G :=
        ⟨hpi, hz, ho, fun v hv hh => hno ⟨v, hv, hh.1, hh.2⟩⟩
      have hmem : (S, N, i) ∈ idx n q k := by
        simp only [idx, smallSets, Finset.mem_product, Finset.mem_filter, Finset.mem_univ,
          true_and, and_true]
        exact ⟨hS, lt_of_le_of_lt (Finset.card_le_card hNS) hS⟩
      calc sampleWeight p W l G
          = sampleWeight p W l G * (if BadE p W S N i l G then (1 : ℝ) else 0) := by
            rw [if_pos hbad, mul_one]
        _ ≤ _ := Finset.single_le_sum (f := fun t : Finset (Fin n) × Finset (Fin n) × Fin k =>
            sampleWeight p W l G * (if BadE p W t.1 t.2.1 t.2.2 l G then (1 : ℝ) else 0))
            (fun t _ => hnn t) hmem

theorem card_small (n q : ℕ) : (smallSets n q).card ≤ q * (n + 1) ^ q := by
  have hsub : smallSets n q ⊆
      (Finset.range q).biUnion (fun m => Finset.powersetCard m (Finset.univ : Finset (Fin n))) := by
    intro S hS
    have hS' : S.card < q := (Finset.mem_filter.1 hS).2
    exact Finset.mem_biUnion.2 ⟨S.card, Finset.mem_range.2 hS',
      Finset.mem_powersetCard.2 ⟨Finset.subset_univ _, rfl⟩⟩
  calc (smallSets n q).card
      ≤ ((Finset.range q).biUnion
          (fun m => Finset.powersetCard m (Finset.univ : Finset (Fin n)))).card :=
        Finset.card_le_card hsub
    _ ≤ ∑ m ∈ Finset.range q, (Finset.powersetCard m (Finset.univ : Finset (Fin n))).card :=
        Finset.card_biUnion_le
    _ ≤ ∑ m ∈ Finset.range q, (n + 1) ^ q := by
        refine Finset.sum_le_sum (fun m hm => ?_)
        rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
        calc n.choose m ≤ n ^ m := Nat.choose_le_pow n m
          _ ≤ (n + 1) ^ m := Nat.pow_le_pow_left (Nat.le_succ n) m
          _ ≤ (n + 1) ^ q := Nat.pow_le_pow_right (Nat.succ_pos n) (Finset.mem_range.1 hm).le
    _ = q * (n + 1) ^ q := by simp

open Classical in
theorem bad_bound {k n : ℕ} (p : Fin k → ℝ) (W : Fin k → Fin k → ℝ)
    (hp0 : ∀ i, 0 ≤ p i) (hp1 : ∑ i, p i = 1)
    (hW : ∀ i j, W i j ∈ Set.Icc (0 : ℝ) 1) (hsym : ∀ i j, W i j = W j i)
    (δ : ℝ) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hδ : ∀ a b, (W a b ≠ 0 → δ ≤ W a b) ∧ (W a b ≠ 1 → δ ≤ 1 - W a b))
    (c0 : ℝ) (hc0 : 0 < c0) (hc1 : c0 ≤ 1 / 2) (hcp : ∀ i, p i ≠ 0 → c0 ≤ p i) (q : ℕ) :
    ∑ l : Fin n → Fin k, ∑ G : SimpleGraph (Fin n),
        (if Good p W q l G then 0 else sampleWeight p W l G) ≤
      ((idx n q k).card : ℝ) * ((1 - c0 * δ ^ q) ^ n * ((1 - c0 * δ ^ q)⁻¹) ^ q) := by
  have hq1 : δ ^ q ≤ 1 := pow_le_one₀ hδ0.le hδ1
  have hq0 : 0 < δ ^ q := pow_pos hδ0 q
  have hr0 : 0 < 1 - c0 * δ ^ q := by nlinarith
  have hr1 : 1 - c0 * δ ^ q ≤ 1 := by nlinarith
  calc ∑ l : Fin n → Fin k, ∑ G : SimpleGraph (Fin n),
        (if Good p W q l G then 0 else sampleWeight p W l G)
      ≤ ∑ l : Fin n → Fin k, ∑ G : SimpleGraph (Fin n), ∑ t ∈ idx n q k,
          sampleWeight p W l G * (if BadE p W t.1 t.2.1 t.2.2 l G then (1 : ℝ) else 0) :=
        Finset.sum_le_sum (fun l _ => Finset.sum_le_sum
          (fun G _ => pointwise p W hp0 hW hsym q l G))
    _ = ∑ l : Fin n → Fin k, ∑ t ∈ idx n q k, ∑ G : SimpleGraph (Fin n),
          sampleWeight p W l G * (if BadE p W t.1 t.2.1 t.2.2 l G then (1 : ℝ) else 0) :=
        Finset.sum_congr rfl (fun l _ => Finset.sum_comm)
    _ = ∑ t ∈ idx n q k, ∑ l : Fin n → Fin k, ∑ G : SimpleGraph (Fin n),
          sampleWeight p W l G * (if BadE p W t.1 t.2.1 t.2.2 l G then (1 : ℝ) else 0) :=
        Finset.sum_comm
    _ ≤ ∑ t ∈ idx n q k, ((1 - c0 * δ ^ q) ^ n * ((1 - c0 * δ ^ q)⁻¹) ^ q) := by
        refine Finset.sum_le_sum (fun t ht => ?_)
        have hS : t.1.card < q := (Finset.mem_filter.1 (Finset.mem_product.1 ht).1).2
        refine (event_bound p W hp0 hp1 hW hsym δ hδ0 hδ1 hδ c0 hc0 (by linarith) hcp q
          t.1 t.2.1 hS.le t.2.2).trans ?_
        have hSn : t.1.card ≤ n := by simpa using Finset.card_le_univ t.1
        have e : (1 - c0 * δ ^ q) ^ (n - t.1.card) =
            (1 - c0 * δ ^ q) ^ n * ((1 - c0 * δ ^ q)⁻¹) ^ t.1.card := by
          rw [inv_pow, eq_mul_inv_iff_mul_eq₀ (pow_ne_zero _ hr0.ne'), pow_sub_mul_pow _ hSn]
        rw [e]
        exact mul_le_mul_of_nonneg_left
          (pow_le_pow_right₀ ((one_le_inv₀ hr0).2 hr1) hS.le) (pow_nonneg hr0.le _)
    _ = ((idx n q k).card : ℝ) * ((1 - c0 * δ ^ q) ^ n * ((1 - c0 * δ ^ q)⁻¹) ^ q) := by
        rw [Finset.sum_const, nsmul_eq_mul]

theorem total {k n : ℕ} (p : Fin k → ℝ) (W : Fin k → Fin k → ℝ) (hp1 : ∑ i, p i = 1)
    (hsym : ∀ i j, W i j = W j i) :
    ∑ l : Fin n → Fin k, ∑ G : SimpleGraph (Fin n), sampleWeight p W l G = 1 := by
  obtain ⟨c, hc⟩ := exists_code n
  have h1 : ∀ l : Fin n → Fin k,
      ∑ G : SimpleGraph (Fin n), sampleWeight p W l G = ∏ v, p (l v) := by
    intro l
    have h2 := cylG W hsym l hc ∅ ∅ ∅ (Finset.disjoint_empty_left _)
      (fun G => Classical.propDecidable _)
    have h3 : ∀ G : SimpleGraph (Fin n), (∀ v ∈ (∅ : Finset (Fin n)), Wk ∅ ∅ v G) :=
      fun G v hv => by simp at hv
    have h4 : ∑ G : SimpleGraph (Fin n), ∏ e, mw W l e (c G e) = 1 := by
      rw [Finset.prod_empty] at h2
      refine Eq.trans (Finset.sum_congr rfl (fun G _ => ?_)) h2
      rw [if_pos (h3 G), mul_one]
    simp_rw [sw_eq p W l _ hc]
    rw [← Finset.mul_sum, h4, mul_one]
  simp_rw [h1]
  rw [← Fintype.prod_sum (fun (_ : Fin n) (c : Fin k) => p c)]
  simp [hp1]

theorem exists_delta {ι : Type} [Fintype ι] (f : ι → ℝ) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ ∀ i, 0 < f i → δ ≤ f i := by
  classical
  have hne : (insert (1 : ℝ) ((Finset.univ.image f).filter (fun x => 0 < x))).Nonempty :=
    ⟨1, Finset.mem_insert_self _ _⟩
  refine ⟨(insert (1 : ℝ) ((Finset.univ.image f).filter (fun x => 0 < x))).min' hne, ?_,
    Finset.min'_le _ _ (Finset.mem_insert_self _ _), fun i hi => Finset.min'_le _ _
      (Finset.mem_insert_of_mem (Finset.mem_filter.2
        ⟨Finset.mem_image_of_mem f (Finset.mem_univ i), hi⟩))⟩
  have hm := Finset.min'_mem _ hne
  rcases Finset.mem_insert.1 hm with h | h
  · rw [h]; exact one_pos
  · exact (Finset.mem_filter.1 h).2

open Classical in
theorem bad_tendsto {k : ℕ} (p : Fin k → ℝ) (W : Fin k → Fin k → ℝ)
    (hp0 : ∀ i, 0 ≤ p i) (hp1 : ∑ i, p i = 1)
    (hW : ∀ i j, W i j ∈ Set.Icc (0 : ℝ) 1) (hsym : ∀ i j, W i j = W j i) (q : ℕ) :
    Filter.Tendsto (fun N : ℕ => ∑ l : Fin (N + 1) → Fin k, ∑ G : SimpleGraph (Fin (N + 1)),
      (if Good p W q l G then 0 else sampleWeight p W l G)) Filter.atTop (nhds (0 : ℝ)) := by
  obtain ⟨d1, h10, h11, h12⟩ := exists_delta (fun ab : Fin k × Fin k => W ab.1 ab.2)
  obtain ⟨d2, h20, h21, h22⟩ := exists_delta (fun ab : Fin k × Fin k => 1 - W ab.1 ab.2)
  obtain ⟨d3, h30, h31, h32⟩ := exists_delta p
  have hδ0 : 0 < min d1 d2 := lt_min h10 h20
  have hδ1 : min d1 d2 ≤ 1 := (min_le_left _ _).trans h11
  have hδ : ∀ a b, (W a b ≠ 0 → min d1 d2 ≤ W a b) ∧ (W a b ≠ 1 → min d1 d2 ≤ 1 - W a b) := by
    intro a b
    constructor
    · intro h
      exact (min_le_left _ _).trans (h12 (a, b) (lt_of_le_of_ne (hW a b).1 (Ne.symm h)))
    · intro h
      exact (min_le_right _ _).trans (h22 (a, b) (sub_pos.2 (lt_of_le_of_ne (hW a b).2 h)))
  have hc0 : 0 < d3 / 2 := by positivity
  have hc1 : d3 / 2 ≤ 1 / 2 := by linarith
  have hcp : ∀ i, p i ≠ 0 → d3 / 2 ≤ p i := by
    intro i hi
    have := h32 i (lt_of_le_of_ne (hp0 i) (Ne.symm hi))
    linarith
  have hq1 : (min d1 d2) ^ q ≤ 1 := pow_le_one₀ hδ0.le hδ1
  have hq0 : 0 < (min d1 d2) ^ q := pow_pos hδ0 q
  obtain ⟨r, hr⟩ : ∃ r : ℝ, r = 1 - d3 / 2 * (min d1 d2) ^ q := ⟨_, rfl⟩
  have hr0 : 0 < r := by rw [hr]; nlinarith
  have hr1 : r < 1 := by rw [hr]; nlinarith
  have hbound : ∀ N : ℕ, (∑ l : Fin (N + 1) → Fin k, ∑ G : SimpleGraph (Fin (N + 1)),
      (if Good p W q l G then 0 else sampleWeight p W l G)) ≤
      ((q : ℝ) ^ 2 * k * (r⁻¹) ^ q * r⁻¹) * (((N + 2 : ℕ) : ℝ) ^ (2 * q) * r ^ (N + 2)) := by
    intro N
    refine (bad_bound p W hp0 hp1 hW hsym _ hδ0 hδ1 hδ _ hc0 hc1 hcp q).trans ?_
    rw [← hr]
    have hcard : ((idx (N + 1) q k).card : ℝ) ≤ ((q : ℝ) * ((N + 2 : ℕ) : ℝ) ^ q) ^ 2 * k := by
      have e1 : (idx (N + 1) q k).card =
          (smallSets (N + 1) q).card * ((smallSets (N + 1) q).card * k) := by
        simp [idx, Finset.card_product]
      have e2 : (smallSets (N + 1) q).card ≤ q * (N + 2) ^ q := card_small (N + 1) q
      have e3 : ((smallSets (N + 1) q).card : ℝ) ≤ (q : ℝ) * ((N + 2 : ℕ) : ℝ) ^ q := by
        exact_mod_cast e2
      have e4 : (0 : ℝ) ≤ (smallSets (N + 1) q).card := Nat.cast_nonneg _
      rw [e1]
      push_cast
      calc ((smallSets (N + 1) q).card : ℝ) * (((smallSets (N + 1) q).card : ℝ) * (k : ℝ))
          = (((smallSets (N + 1) q).card : ℝ) * ((smallSets (N + 1) q).card : ℝ)) * (k : ℝ) := by
            ring
        _ ≤ (((q : ℝ) * ((N : ℝ) + 2) ^ q) * ((q : ℝ) * ((N : ℝ) + 2) ^ q)) * (k : ℝ) := by
            have e5 : ((smallSets (N + 1) q).card : ℝ) ≤ (q : ℝ) * ((N : ℝ) + 2) ^ q := by
              have := e3
              push_cast at this
              exact this
            exact mul_le_mul_of_nonneg_right (mul_le_mul e5 e5 e4 (e4.trans e5))
              (Nat.cast_nonneg k)
        _ = ((q : ℝ) * ((N : ℝ) + 2) ^ q) ^ 2 * (k : ℝ) := by ring
    calc ((idx (N + 1) q k).card : ℝ) * (r ^ (N + 1) * (r⁻¹) ^ q)
        ≤ (((q : ℝ) * ((N + 2 : ℕ) : ℝ) ^ q) ^ 2 * k) * (r ^ (N + 1) * (r⁻¹) ^ q) :=
          mul_le_mul_of_nonneg_right hcard
            (mul_nonneg (pow_nonneg hr0.le _) (pow_nonneg (inv_nonneg.2 hr0.le) _))
      _ = ((q : ℝ) ^ 2 * k * (r⁻¹) ^ q * r⁻¹) * (((N + 2 : ℕ) : ℝ) ^ (2 * q) * r ^ (N + 2)) := by
          have e6 : r ^ (N + 2) = r ^ (N + 1) * r := pow_succ r (N + 1)
          rw [e6]
          field_simp
          ring
  have hlim : Filter.Tendsto (fun N : ℕ => ((q : ℝ) ^ 2 * k * (r⁻¹) ^ q * r⁻¹) *
      (((N + 2 : ℕ) : ℝ) ^ (2 * q) * r ^ (N + 2))) Filter.atTop (nhds (0 : ℝ)) := by
    have hbase := tendsto_pow_const_mul_const_pow_of_abs_lt_one (2 * q)
      (abs_lt.2 ⟨by linarith, hr1⟩)
    have h2 := (hbase.comp (Filter.tendsto_add_atTop_nat 2)).const_mul
      ((q : ℝ) ^ 2 * k * (r⁻¹) ^ q * r⁻¹)
    rw [mul_zero] at h2
    exact h2
  refine squeeze_zero (fun N => ?_) hbound hlim
  refine Finset.sum_nonneg (fun l _ => Finset.sum_nonneg (fun G _ => ?_))
  split_ifs
  · exact le_rfl
  · exact sw_nonneg p W hp0 hW l G

end OMA.P460186

theorem OMA.solution : type_of% @OMA.S_mo_460186.main := by
  classical
  intro k _ p W hp0 hp1 hW hsym φ
  obtain ⟨q, hq⟩ := OMA.P460186.ef_sentence p W φ
  have hB := OMA.P460186.bad_tendsto p W hp0 hp1 hW hsym q
  have htot : ∀ n : ℕ, ∑ l : Fin n → Fin k, ∑ G : SimpleGraph (Fin n),
      OMA.S_mo_460186.sampleWeight p W l G = 1 := fun n => OMA.P460186.total p W hp1 hsym
  have hnn : ∀ (n : ℕ) (l : Fin n → Fin k) (G : SimpleGraph (Fin n)),
      0 ≤ OMA.S_mo_460186.sampleWeight p W l G :=
    fun n l G => OMA.P460186.sw_nonneg p W hp0 hW l G
  by_cases h : ∃ (n : ℕ) (l : Fin n → Fin k) (G : SimpleGraph (Fin n)),
      OMA.P460186.Good p W q l G ∧ OMA.S_mo_460186.satisfies G φ
  · right
    obtain ⟨n₀, l₀, G₀, hg₀, hs₀⟩ := h
    have hall : ∀ (n : ℕ) (l : Fin n → Fin k) (G : SimpleGraph (Fin n)),
        OMA.P460186.Good p W q l G → OMA.S_mo_460186.satisfies G φ :=
      fun n l G hg => (hq _ _ _ _ _ _ hg₀ hg).1 hs₀
    have hlow : Filter.Tendsto (fun N : ℕ => 1 - ∑ l : Fin (N + 1) → Fin k,
        ∑ G : SimpleGraph (Fin (N + 1)),
          (if OMA.P460186.Good p W q l G then 0 else OMA.S_mo_460186.sampleWeight p W l G))
        Filter.atTop (nhds (1 : ℝ)) := by
      have := (tendsto_const_nhds (x := (1 : ℝ))).sub hB
      rw [sub_zero] at this
      exact this
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlow tendsto_const_nhds ?_ ?_
    · intro N
      show 1 - _ ≤ OMA.S_mo_460186.sentenceProbability p W φ (N + 1)
      unfold OMA.S_mo_460186.sentenceProbability
      rw [← htot (N + 1), ← Finset.sum_sub_distrib]
      refine Finset.sum_le_sum (fun l _ => ?_)
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_le_sum (fun G _ => ?_)
      by_cases hg : OMA.P460186.Good p W q l G
      · rw [if_pos hg, if_pos (hall _ l G hg), sub_zero]
      · rw [if_neg hg, sub_self]
        split_ifs
        · exact hnn _ l G
        · exact le_rfl
    · intro N
      show OMA.S_mo_460186.sentenceProbability p W φ (N + 1) ≤ 1
      unfold OMA.S_mo_460186.sentenceProbability
      rw [← htot (N + 1)]
      refine Finset.sum_le_sum (fun l _ => Finset.sum_le_sum (fun G _ => ?_))
      split_ifs
      · exact le_rfl
      · exact hnn _ l G
  · left
    have hnone : ∀ (n : ℕ) (l : Fin n → Fin k) (G : SimpleGraph (Fin n)),
        OMA.P460186.Good p W q l G → ¬ OMA.S_mo_460186.satisfies G φ :=
      fun n l G hg hs => h ⟨n, l, G, hg, hs⟩
    refine squeeze_zero (fun N => ?_) (fun N => ?_) hB
    · show 0 ≤ OMA.S_mo_460186.sentenceProbability p W φ (N + 1)
      unfold OMA.S_mo_460186.sentenceProbability
      refine Finset.sum_nonneg (fun l _ => Finset.sum_nonneg (fun G _ => ?_))
      split_ifs
      · exact hnn _ l G
      · exact le_rfl
    · show OMA.S_mo_460186.sentenceProbability p W φ (N + 1) ≤ _
      unfold OMA.S_mo_460186.sentenceProbability
      refine Finset.sum_le_sum (fun l _ => Finset.sum_le_sum (fun G _ => ?_))
      by_cases hg : OMA.P460186.Good p W q l G
      · rw [if_pos hg, if_neg (hnone _ l G hg)]
      · rw [if_neg hg]
        split_ifs
        · exact le_rfl
        · exact hnn _ l G
