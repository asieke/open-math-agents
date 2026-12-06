import OMAStatements.S_arxiv_2403_19804

namespace OMAProofFibTree

/-- `V ν s b l`: `l` is a valid continuation after the value `b`; `s` says whether the step
into `l` is strict. -/
def V (ν : ℕ) : Bool → ℕ → List ℕ → Prop
  | _, _, [] => True
  | true, b, a :: l => ν ≤ a ∧ a < b ∧ V ν false a l
  | false, b, a :: l => ν ≤ a ∧ a ≤ b ∧ V ν true a l

/-- the index form of the alternating chain condition -/
def C (η : ℕ) (L : List ℕ) : Prop :=
  ∀ i (h : i + 1 < L.length), if Even (i + η) then L[i + 1] < L[i] else L[i + 1] ≤ L[i]

theorem C_cons (η b a : ℕ) (l : List ℕ) :
    C η (b :: a :: l) ↔ (if Even η then a < b else a ≤ b) ∧ C (η + 1) (a :: l) := by
  constructor
  · intro h
    refine ⟨by simpa using h 0 (by simp), fun i hi => ?_⟩
    have := h (i + 1) (by simpa using hi)
    simpa [add_assoc, add_comm 1 η] using this
  · rintro ⟨h0, h⟩ i hi
    cases i with
    | zero => simpa using h0
    | succ i =>
      have := h i (by simpa using hi)
      simpa [add_assoc, add_comm 1 η] using this

theorem V_bound (ν : ℕ) : ∀ (l : List ℕ) (s : Bool) (b : ℕ), V ν s b l → ∀ m ∈ l, ν ≤ m ∧ m ≤ b
  | [], _, _, _ => by simp
  | a :: l, true, b, h => by
      obtain ⟨h1, h2, h3⟩ := h
      intro m hm
      rcases List.mem_cons.mp hm with rfl | hm
      · exact ⟨h1, h2.le⟩
      · have := V_bound ν l false a h3 m hm
        exact ⟨this.1, this.2.trans h2.le⟩
  | a :: l, false, b, h => by
      obtain ⟨h1, h2, h3⟩ := h
      intro m hm
      rcases List.mem_cons.mp hm with rfl | hm
      · exact ⟨h1, h2⟩
      · have := V_bound ν l true a h3 m hm
        exact ⟨this.1, this.2.trans h2⟩

theorem V_len (ν : ℕ) : ∀ (l : List ℕ) (s : Bool) (b : ℕ), ν ≤ b → V ν s b l →
    l.length + 2 * ν + (if s then 1 else 0) ≤ 2 * b + 1
  | [], s, b, hb, _ => by
      cases s <;> simp <;> omega
  | a :: l, true, b, _, h => by
      obtain ⟨h1, h2, h3⟩ := h
      have := V_len ν l false a h1 h3
      simp at this ⊢
      omega
  | a :: l, false, b, _, h => by
      obtain ⟨h1, h2, h3⟩ := h
      have := V_len ν l true a h1 h3
      simp at this ⊢
      omega

theorem link (ν μ : ℕ) : ∀ (l : List ℕ) (η b : ℕ), b ≤ μ →
    (((∀ m ∈ l, ν ≤ m ∧ m ≤ μ) ∧ C η (b :: l)) ↔ V ν (decide (Even η)) b l) := by
  intro l
  induction l with
  | nil =>
    intro η b _
    simp [V, C]
  | cons a l ih =>
    intro η b hb
    rw [C_cons]
    by_cases hη : Even η
    · have hη' : ¬ Even (η + 1) := by simpa [Nat.even_add_one] using hη
      have e := ih (η + 1) a
      simp only [hη, hη', decide_true, decide_false, if_true] at e ⊢
      constructor
      · rintro ⟨hm, hab, hC⟩
        have ha := hm a (by simp)
        exact ⟨ha.1, hab, (e ha.2).mp ⟨fun m hm' => hm m (by simp [hm']), hC⟩⟩
      · rintro ⟨h1, h2, h3⟩
        have ha : a ≤ μ := h2.le.trans hb
        obtain ⟨hm, hC⟩ := (e ha).mpr h3
        refine ⟨?_, h2, hC⟩
        intro m hm'
        rcases List.mem_cons.mp hm' with rfl | hm'
        · exact ⟨h1, ha⟩
        · exact hm m hm'
    · have hη' : Even (η + 1) := by simpa [Nat.even_add_one] using hη
      have e := ih (η + 1) a
      simp only [hη, hη', decide_true, decide_false, if_false] at e ⊢
      constructor
      · rintro ⟨hm, hab, hC⟩
        have ha := hm a (by simp)
        exact ⟨ha.1, hab, (e ha.2).mp ⟨fun m hm' => hm m (by simp [hm']), hC⟩⟩
      · rintro ⟨h1, h2, h3⟩
        have ha : a ≤ μ := h2.trans hb
        obtain ⟨hm, hC⟩ := (e ha).mpr h3
        refine ⟨?_, h2, hC⟩
        intro m hm'
        rcases List.mem_cons.mp hm' with rfl | hm'
        · exact ⟨h1, ha⟩
        · exact hm m hm'

theorem F_eq (n ν μ η : ℕ) (h1 : 1 ≤ ν) (h2 : ν ≤ μ) (h3 : μ ≤ n) :
    OMA.S_arxiv_2403_19804.F n ν μ η = (List.cons μ) '' {l | V ν (decide (Even η)) μ l} := by
  ext L
  simp only [OMA.S_arxiv_2403_19804.F, Set.mem_ofPred_eq, Set.mem_image]
  constructor
  · rintro ⟨hl1, _, hhead, hm, hC⟩
    cases L with
    | nil => simp at hl1
    | cons b l =>
      simp only [List.head?_cons, Option.some.injEq] at hhead
      subst hhead
      refine ⟨l, ?_, rfl⟩
      exact (link ν b l η b le_rfl).mp ⟨fun m hm' => hm m (by simp [hm']), hC⟩
  · rintro ⟨l, hV, rfl⟩
    obtain ⟨hm, hC⟩ := (link ν μ l η μ le_rfl).mpr hV
    have hlen := V_len ν l _ μ h2 hV
    refine ⟨by simp, ?_, by simp, ?_, hC⟩
    · simp only [List.length_cons]
      have : (0 : ℕ) ≤ (if decide (Even η) = true then 1 else 0) := Nat.zero_le _
      omega
    · intro m hm'
      rcases List.mem_cons.mp hm' with rfl | hm'
      · exact ⟨h2, le_rfl⟩
      · exact hm m hm'

theorem S_succ (ν b : ℕ) (hb : ν ≤ b) :
    {l | V ν true (b + 1) l} = {l | V ν true b l} ∪ List.cons b '' {l | V ν false b l} := by
  ext l
  cases l with
  | nil => simp [V]
  | cons a l =>
    simp only [Set.mem_ofPred_eq, V, Set.mem_union, Set.mem_image, List.cons.injEq]
    constructor
    · rintro ⟨h1, h2, h3⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp h2 with h | rfl
      · exact Or.inl ⟨h1, h, h3⟩
      · exact Or.inr ⟨l, h3, rfl, rfl⟩
    · rintro (⟨h1, h2, h3⟩ | ⟨l', h3, rfl, rfl⟩)
      · exact ⟨h1, by omega, h3⟩
      · exact ⟨hb, by omega, h3⟩

theorem W_succ (ν b : ℕ) (hb : ν ≤ b + 1) :
    {l | V ν false (b + 1) l} =
      {l | V ν false b l} ∪ List.cons (b + 1) '' {l | V ν true (b + 1) l} := by
  ext l
  cases l with
  | nil => simp [V]
  | cons a l =>
    simp only [Set.mem_ofPred_eq, V, Set.mem_union, Set.mem_image, List.cons.injEq]
    constructor
    · rintro ⟨h1, h2, h3⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp (Nat.lt_succ_of_le h2) with h | rfl
      · exact Or.inl ⟨h1, by omega, h3⟩
      · exact Or.inr ⟨l, h3, rfl, rfl⟩
    · rintro (⟨h1, h2, h3⟩ | ⟨l', h3, rfl, rfl⟩)
      · exact ⟨h1, by omega, h3⟩
      · exact ⟨hb, le_rfl, h3⟩

theorem S_disj (ν b : ℕ) (T : Set (List ℕ)) :
    Disjoint {l | V ν true b l} (List.cons b '' T) := by
  rw [Set.disjoint_left]
  rintro l hl ⟨l', _, rfl⟩
  exact absurd hl.2.1 (lt_irrefl _)

theorem W_disj (ν b : ℕ) (T : Set (List ℕ)) :
    Disjoint {l | V ν false b l} (List.cons (b + 1) '' T) := by
  rw [Set.disjoint_left]
  rintro l hl ⟨l', _, rfl⟩
  exact absurd hl.2.1 (by omega)

theorem S_base (ν : ℕ) : {l | V ν true ν l} = {[]} := by
  ext l
  cases l with
  | nil => simp [V]
  | cons a l =>
    simp only [Set.mem_ofPred_eq, V, Set.mem_singleton_iff]
    constructor
    · rintro ⟨h1, h2, _⟩
      omega
    · intro h
      simp at h

theorem W_base (ν : ℕ) : {l | V ν false ν l} = {[], [ν]} := by
  ext l
  cases l with
  | nil => simp [V]
  | cons a l =>
    simp only [Set.mem_ofPred_eq, V, Set.mem_insert_iff, Set.mem_singleton_iff, List.cons.injEq]
    constructor
    · rintro ⟨h1, h2, h3⟩
      have ha : ν = a := le_antisymm h1 h2
      subst ha
      have : l ∈ {l | V ν true ν l} := h3
      rw [S_base] at this
      exact Or.inr ⟨rfl, this⟩
    · rintro (h | ⟨rfl, rfl⟩)
      · simp at h
      · exact ⟨le_rfl, le_rfl, trivial⟩

theorem count (ν : ℕ) : ∀ d : ℕ,
    ({l | V ν true (ν + d) l}).Finite ∧ ({l | V ν true (ν + d) l}).ncard = Nat.fib (2 * d + 2) ∧
    ({l | V ν false (ν + d) l}).Finite ∧
      ({l | V ν false (ν + d) l}).ncard = Nat.fib (2 * d + 3) := by
  intro d
  induction d with
  | zero =>
    simp only [Nat.add_zero, Nat.mul_zero, Nat.zero_add]
    rw [S_base, W_base]
    refine ⟨Set.finite_singleton _, by simp, by simp, ?_⟩
    rw [Set.ncard_pair (by simp)]
    rfl
  | succ d ih =>
    obtain ⟨fS, cS, fW, cW⟩ := ih
    have eS := S_succ ν (ν + d) (Nat.le_add_right _ _)
    have eW := W_succ ν (ν + d) (by omega)
    have fS' : ({l | V ν true (ν + d + 1) l}).Finite := by
      rw [eS]; exact fS.union (fW.image _)
    have cS' : ({l | V ν true (ν + d + 1) l}).ncard = Nat.fib (2 * d + 4) := by
      rw [eS, Set.ncard_union_eq (S_disj ν _ _) fS (fW.image _),
        Set.ncard_image_of_injective _ (List.cons_injective), cS, cW]
      exact (Nat.fib_add_two (n := 2 * d + 2)).symm
    have fW' : ({l | V ν false (ν + d + 1) l}).Finite := by
      rw [eW]; exact fW.union (fS'.image _)
    have cW' : ({l | V ν false (ν + d + 1) l}).ncard = Nat.fib (2 * d + 5) := by
      rw [eW, Set.ncard_union_eq (W_disj ν _ _) fW (fS'.image _),
        Set.ncard_image_of_injective _ (List.cons_injective), cS', cW]
      exact (Nat.fib_add_two (n := 2 * d + 3)).symm
    exact ⟨fS', cS', fW', cW'⟩

end OMAProofFibTree

theorem OMA.solution : type_of% @OMA.S_arxiv_2403_19804.main := by
  intro n ν μ h1 h2 h3
  obtain ⟨_, cS, _, cW⟩ := OMAProofFibTree.count ν (μ - ν)
  have hμ : ν + (μ - ν) = μ := by omega
  rw [hμ] at cS cW
  rw [OMAProofFibTree.F_eq n ν μ 1 h1 h2 h3, OMAProofFibTree.F_eq n ν μ 2 h1 h2 h3,
    Set.ncard_image_of_injective _ (List.cons_injective),
    Set.ncard_image_of_injective _ (List.cons_injective)]
  have e1 : decide (Even 1) = false := by decide
  have e2 : decide (Even 2) = true := by decide
  rw [e1, e2]
  exact ⟨cW, cS⟩
