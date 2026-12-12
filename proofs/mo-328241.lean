import OMAStatements.S_mo_328241

/-!
# Generation via sieves and images

Source: https://mathoverflow.net/questions/328241 by FKranhold.
Credit: @asieke, GPT-6.3 Astra.

Saturate tree expressions just once by precomposition. Bifunctoriality
makes this a closed system of sieves. For images one must instead descend
the operations, which takes lifting against the subobject inclusions.
-/

open CategoryTheory OMA.S_mo_328241
universe v u w
namespace GenerationProof

variable {I : Type w} {C : Type u} [Category.{v} C] {D : System I C}

def sat (D : System I C) : Family D.O :=
  fun i X f => ∃ (Y : C) (t : Y ⟶ D.O i) (a : X ⟶ Y), Eval D i Y t ∧ a ≫ t = f

lemma saturated (D : System I C) : Closed D (sat D) where
  seed i X f hf := ⟨X, f, 𝟙 X, .start hf, Category.id_comp f⟩
  sieve i X Y f a hf := by
    obtain ⟨U, t, b, ht, rfl⟩ := hf
    exact ⟨U, t, a ≫ b, ht, Category.assoc _ _ _⟩
  step i j X f a ha hf := by
    obtain ⟨U, t, b, ht, rfl⟩ := hf
    exact ⟨U, t ≫ a, b, .step ha ht, (Category.assoc _ _ _).symm⟩
  join i j k X Y f g a ha hf hg := by
    obtain ⟨U, t, b, ht, rfl⟩ := hf
    obtain ⟨V, s, c, hs, rfl⟩ := hg
    refine ⟨D.ten U V, _, D.map b c, .join ha ht hs, ?_⟩
    rw [D.comp, Category.assoc]

lemma sieves : Joint D.O (Eval D) ↔ SieveTest D := by
  constructor
  · intro he S hS i Z p q h
    apply he i Z p q
    intro X f hf
    apply h X f
    clear h p q
    induction hf with
    | start ha => exact hS.seed _ _ _ ha
    | step ha _ ih => exact hS.step _ _ _ _ _ ha ih
    | join ha _ _ ih ik => exact hS.join _ _ _ _ _ _ _ _ ha ih ik
  · intro h i Z p q he
    apply h _ (saturated D) i Z p q
    rintro X f ⟨Y, t, a, ht, rfl⟩
    rw [Category.assoc, Category.assoc, he Y t ht]

lemma through {B : I → C} {m : ∀ i, B i ⟶ D.O i} (h : OMA.S_mo_328241.Sub D B m)
    {i X f} (hf : Eval D i X f) : ∃ z : X ⟶ B i, z ≫ m i = f := by
  induction hf with
  | start ha => exact h.seed _ _ _ ha
  | step ha _ ih =>
    obtain ⟨b, rfl⟩ := ih
    obtain ⟨t, ht⟩ := h.step _ _ _ ha
    exact ⟨b ≫ t, by rw [Category.assoc, ht, Category.assoc]⟩
  | join ha _ _ ih ik =>
    obtain ⟨b, rfl⟩ := ih
    obtain ⟨c, rfl⟩ := ik
    obtain ⟨t, ht⟩ := h.join _ _ _ _ ha
    exact ⟨D.map b c ≫ t, by rw [Category.assoc, ht, D.comp, Category.assoc]⟩

lemma subobjects (he : Joint D.O (Eval D)) : SubTest D := by
  intro B m _ h i
  constructor
  intro Z p q hp
  apply he i Z p q
  intro X f hf
  obtain ⟨z, rfl⟩ := through h hf
  rw [Category.assoc, Category.assoc, hp]

lemma descent {B : I → C} {m : ∀ i, B i ⟶ D.O i} {H : Family B} (h : Images D B m H) :
    OMA.S_mo_328241.Sub D B m where
  seed i X f hf := h.factor i X f (.start hf)
  step i j a ha := by
    apply h.lift i _ _ (m j) (h.mono j)
    intro X f hf
    rw [← Category.assoc]
    exact h.factor _ _ _ (.step ha (h.above i X f hf))
  join i j k a ha := by
    apply h.pair i j _ _ (m k) (h.mono k)
    intro X Y f g hf hg
    have hfg := h.factor _ _ _ (.join ha (h.above i X f hf) (h.above j Y g hg))
    rwa [D.comp, Category.assoc] at hfg

lemma converse (hi : HasImages D) (hs : SubTest D) : Joint D.O (Eval D) := by
  obtain ⟨B, m, H, h⟩ := hi
  intro i Z p q he
  have : Epi (m i) := hs B m h.mono (descent h) i
  apply (cancel_epi (m i)).mp
  apply h.cover i
  intro X f hf
  rw [← Category.assoc, ← Category.assoc]
  exact he X _ (h.above i X f hf)

lemma least {B : I → C} {m : ∀ i, B i ⟶ D.O i} {H : Family B} (h : Images D B m H) :
    Least D B m := by
  refine ⟨descent h, ?_⟩
  intro A n hn hs i
  have hl : ∃ u : B i ⟶ A i, u ≫ n i = m i := by
    apply h.lift i _ _ (n i) (hn i)
    intro X f hf
    exact through hs (h.above _ _ _ hf)
  obtain ⟨u, hu⟩ := hl
  have : Mono (n i) := hn i
  refine ⟨u, hu, fun v hv => (cancel_mono (n i)).mp ?_⟩
  exact hv.trans hu.symm

lemma present {T : I → C} {e : ∀ i, T i ⟶ D.O i} {L : Family T}
    (h : Presentation D T e L) : (∀ i, Epi (e i)) ↔ Joint D.O (Eval D) := by
  constructor
  · intro hep i Z p q hp
    have : Epi (e i) := hep i
    apply (cancel_epi (e i)).mp
    apply h.joint i
    intro X f hf
    rw [← Category.assoc, ← Category.assoc]
    exact hp X _ (h.leg i X f hf)
  · intro hj i
    constructor
    intro Z p q hp
    apply hj i Z p q
    intro X f hf
    obtain ⟨Y, g, a, _, rfl⟩ := h.repr i X f hf
    simp only [Category.assoc, hp]

end GenerationProof

theorem OMA.solution : type_of% @OMA.S_mo_328241.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro I C _ D
    exact ⟨fun _ _ _ => GenerationProof.present, fun _ _ _ => GenerationProof.least,
      GenerationProof.sieves, GenerationProof.subobjects,
      fun hi => ⟨GenerationProof.subobjects, GenerationProof.converse hi⟩⟩
  · intro R _ f g _
    exact Subsingleton.elim f g
  · intro h
    obtain ⟨z, hz⟩ := h (1 / 2)
    change (z : ℚ) = 1 / 2 at hz
    have e : (z : ℚ) * 2 = 1 := by rw [hz]; norm_num
    have : z * 2 = 1 := by exact_mod_cast e
    omega
