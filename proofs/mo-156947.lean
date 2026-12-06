import OMAStatements.S_mo_156947

namespace OMA.S_mo_156947

-- The number of test calls made by `run` is the length of the batch.
theorem run_snd {α : Type} (test : α → Bool) (l : List α) :
    (run test l).2 = l.length := by
  induction l with
  | nil => rfl
  | cons a as ih => simp [run, ih]

-- `run` accepts iff every test in the batch accepts.
theorem run_fst {α : Type} (test : α → Bool) (l : List α) :
    (run test l).1 = true ↔ ∀ a ∈ l, test a = true := by
  induction l with
  | nil => simp [run]
  | cons a as ih => simp [run, ih]

-- Every instruction occurs in the program.
theorem mem_program {n : ℕ} (op : Op n) : op ∈ program n := by
  unfold program
  rcases op with a | a | ⟨a, b, c⟩ | ⟨a, b, c⟩
  · simp
  · simp
  · simp [List.pair_mem_product]
  · simp [List.pair_mem_product]

theorem len_prod {α β : Type} (l₁ : List α) (l₂ : List β) :
    (List.product l₁ l₂).length = l₁.length * l₂.length :=
  List.length_product l₁ l₂

theorem program_length (n : ℕ) : (program n).length = 2 * n + 2 * n ^ 3 := by
  unfold program
  simp [len_prod]
  ring

theorem words_length {n : ℕ} (C : Cert n) : (words C).length = 1 + n + n * n := by
  unfold words
  simp [len_prod]
  omega

-- The group structure on `Fin n` read off from an accepted certificate.
abbrev certGroup {n : ℕ} (m : Fin n → Fin n → Fin n) (e : Fin n) (inv : Fin n → Fin n)
    (h1 : ∀ a, m e a = a ∧ m a e = a) (h2 : ∀ a, m (inv a) a = e ∧ m a (inv a) = e)
    (h3 : ∀ a b c, m (m a b) c = m a (m b c)) : Group (Fin n) where
  mul := m
  one := e
  inv := inv
  div := fun a b => m a (inv b)
  div_eq_mul_inv := fun _ _ => rfl
  mul_assoc := h3
  one_mul := fun a => (h1 a).1
  mul_one := fun a => (h1 a).2
  inv_mul_cancel := fun a => (h2 a).1

theorem vt_part (n : ℕ) (G : SimpleGraph (Fin n)) (ask : Fin n → Fin n → Bool)
    (h : ∀ v w, ask v w = true ↔ RootIso G v w) :
    (vtAlg ask).2 = n - 1 ∧ ((vtAlg ask).1 = true ↔ ∀ v w, RootIso G v w) := by
  cases n with
  | zero =>
    refine ⟨rfl, ?_⟩
    constructor
    · intro _ v
      exact v.elim0
    · intro _
      rfl
  | succ k =>
    simp only [vtAlg]
    refine ⟨by simp [run_snd], ?_⟩
    rw [run_fst]
    constructor
    · intro h0
      have key : ∀ w, RootIso G 0 w := by
        intro w
        refine Fin.cases ?_ ?_ w
        · exact ⟨SimpleGraph.Iso.refl, rfl⟩
        · intro i
          exact (h _ _).1 (h0 i (List.mem_finRange i))
      intro v w
      obtain ⟨f, hf⟩ := key v
      obtain ⟨g, hg⟩ := key w
      refine ⟨f.symm.trans g, ?_⟩
      rw [← hf, ← hg]
      simp
    · intro h0 i _
      exact (h _ _).2 (h0 _ _)

theorem verify_fst {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (C : Cert n) :
    (verify G C).1 = true ↔ ∀ op : Op n, localTest G C.2.2 C.1 C.2.1 op = true := by
  unfold verify
  rw [run_fst]
  constructor
  · intro h op
    exact h op (mem_program op)
  · intro h op _
    exact h op

theorem cayley_part (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    IsCayley G ↔ ∃ C : Cert n, (verify G C).1 = true := by
  constructor
  · rintro ⟨K, g, f, S, h1, h2, h3⟩
    refine ⟨(f.symm 1, fun a => f.symm (f a)⁻¹, fun a b => f.symm (f a * f b)), ?_⟩
    rw [verify_fst]
    intro op
    rcases op with a | a | ⟨a, b, c⟩ | ⟨a, b, c⟩
    · simp [localTest]
    · simp [localTest]
    · simp [localTest, mul_assoc]
    · simp [localTest, h3, mul_assoc]
  · rintro ⟨⟨e, inv, m⟩, hC⟩
    rw [verify_fst] at hC
    have h1 : ∀ a, m e a = a ∧ m a e = a := by
      intro a
      simpa [localTest] using hC (Sum.inl a)
    have h2 : ∀ a, m (inv a) a = e ∧ m a (inv a) = e := by
      intro a
      simpa [localTest] using hC (Sum.inr (Sum.inl a))
    have h3 : ∀ a b c, m (m a b) c = m a (m b c) := by
      intro a b c
      simpa [localTest] using hC (Sum.inr (Sum.inr (Sum.inl (a, b, c))))
    have h4 : ∀ a b c, G.Adj (m a b) (m a c) ↔ G.Adj b c := by
      intro a b c
      simpa [localTest] using hC (Sum.inr (Sum.inr (Sum.inr (a, b, c))))
    refine ⟨Fin n, certGroup m e inv h1 h2 h3, Equiv.refl _, {s | G.Adj e s}, ?_⟩
    show (e ∉ {s | G.Adj e s}) ∧ (∀ a, a ∈ {s | G.Adj e s} ↔ inv a ∈ {s | G.Adj e s}) ∧
      ∀ x y, G.Adj x y ↔ m (inv x) y ∈ {s | G.Adj e s}
    refine ⟨?_, ?_, ?_⟩
    · exact G.irrefl
    · intro a
      have := h4 (inv a) e a
      rw [(h1 (inv a)).2, (h2 a).1] at this
      show G.Adj e a ↔ G.Adj e (inv a)
      rw [← this]
      exact ⟨fun h => h.symm, fun h => h.symm⟩
    · intro x y
      have := h4 (inv x) x y
      rw [(h2 x).1] at this
      exact this.symm

end OMA.S_mo_156947

theorem OMA.solution : type_of% @OMA.S_mo_156947.main := by
  refine ⟨?_, ?_⟩
  · intro n G ask h
    exact OMA.S_mo_156947.vt_part n G ask h
  · intro n G _
    refine ⟨fun C => ⟨OMA.S_mo_156947.words_length C, ?_⟩, OMA.S_mo_156947.cayley_part n G⟩
    unfold OMA.S_mo_156947.verify
    rw [OMA.S_mo_156947.run_snd, OMA.S_mo_156947.program_length]
