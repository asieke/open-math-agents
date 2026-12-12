import OMAStatements.S_mo_216081

/-!
# Deletion profile and small witnesses for lattice flatness

Source https://mathoverflow.net/questions/216081

We use a flat bounded sublattice instead of an arbitrary antichain.
For the finite witness bound, view distinct complements as adjacent.
We give the full argument using Hajnal's clique collection inequality
(1965), in the spirit of the Erdős–Gallai bound for critical vertex
covers (1961). See also “A Set and Collection Lemma”,
https://www.combinatorics.org/ojs/index.php/eljc/article/view/v21i1p40.
The arbitrary-set step first extracts a finite obstruction by branching
at a conflicting pair. No local finiteness of the lattice is needed.
-/

open Cardinal Set OMA.S_mo_216081
namespace LatticeLoad

universe u
variable {L : Type u} [Lattice L] [BoundedOrder L]

theorem keep (S : Set L) :
    ∃ T ⊆ S, T.Pairwise IsCompl ∧ #(↥(S \ T)) = deletions S := by
  unfold deletions
  apply csInf_mem (s := {p | ∃ T ⊆ S, T.Pairwise IsCompl ∧ #(↥(S \ T)) = p})
  exact ⟨_, ∅, empty_subset S, pairwise_empty _, rfl⟩

theorem budget {S : Set L} {p : Cardinal.{u}} :
    deletions S ≤ p ↔ ∃ T ⊆ S, T.Pairwise IsCompl ∧ #(↥(S \ T)) ≤ p := by
  constructor
  · intro h
    obtain ⟨T, ht, hp, he⟩ := keep S
    exact ⟨T, ht, hp, he.trans_le h⟩
  · rintro ⟨T, ht, hp, he⟩
    exact le_trans (csInf_le' ⟨T, ht, hp, rfl⟩) he

theorem deletions_mono {A B : Set L} (h : A ⊆ B) : deletions A ≤ deletions B := by
  obtain ⟨T, _, hp, he⟩ := keep B
  apply budget.mpr
  refine ⟨A ∩ T, inter_subset_left, hp.mono inter_subset_right, ?_⟩
  rw [← he]
  exact mk_le_mk_of_subset (by grind)

theorem deletions_zero {S : Set L} : deletions S = 0 ↔ S.Pairwise IsCompl := by
  constructor
  · intro h
    obtain ⟨T, _, hp, he⟩ := keep S
    have hh : S \ T = ∅ := mk_set_eq_zero_iff.mp (he.trans h)
    exact hp.mono (sdiff_eq_empty.mp hh)
  · intro h
    apply le_antisymm _ zero_le
    exact budget.mpr ⟨S, Subset.rfl, h, by simp⟩

theorem flat_union {A B : Set L} (ha : A.Pairwise IsCompl) (hb : B.Pairwise IsCompl)
    (hc : ∀ x ∈ A, ∀ y ∈ B, IsCompl x y) : (A ∪ B).Pairwise IsCompl := by
  intro x hx y hy h
  rcases hx with hx | hx <;> rcases hy with hy | hy
  · exact ha hx hy h
  · exact hc x hx y hy
  · exact (hc y hy x hx).symm
  · exact hb hx hy h

theorem add_deletions {A B : Set L} (hd : Disjoint A B)
    (hc : ∀ x ∈ A, ∀ y ∈ B, IsCompl x y) :
    deletions (A ∪ B) = deletions A + deletions B := by
  apply le_antisymm
  · obtain ⟨U,hu,pu,eu⟩ := keep A
    obtain ⟨V,hv,pv,ev⟩ := keep B
    have hi : (A ∪ B) \ (U ∪ V) ⊆ (A \ U) ∪ (B \ V) := by grind
    refine budget.mpr ⟨U ∪ V, union_subset_union hu hv,
      flat_union pu pv (fun x hx y hy => hc x (hu hx) y (hv hy)), ?_⟩
    rw [← eu, ← ev]
    exact (mk_le_mk_of_subset hi).trans (mk_union_le _ _)
  · obtain ⟨T, _, ht, he⟩ := keep (A ∪ B)
    have ha : deletions A ≤ #(↥(A \ T)) :=
      budget.mpr ⟨A ∩ T, inter_subset_left, ht.mono inter_subset_right,
        mk_le_mk_of_subset (by grind)⟩
    have hb : deletions B ≤ #(↥(B \ T)) :=
      budget.mpr ⟨B ∩ T, inter_subset_left, ht.mono inter_subset_right,
        mk_le_mk_of_subset (by grind)⟩
    have hi : Disjoint (A \ T) (B \ T) := hd.mono sdiff_subset sdiff_subset
    rw [← he, union_sdiff_distrib, mk_union_of_disjoint hi]
    exact add_le_add ha hb

theorem isolated {x y : L} (hx : IsAtom x ∧ IsCoatom x)
    (hy : y ∈ proper L) (hne : x ≠ y) : IsCompl x y := by
  refine ⟨disjoint_iff.mpr (hx.1.2 _ (lt_of_le_of_ne inf_le_left ?_)),
    codisjoint_iff.mpr (hx.2.2 _ (lt_of_le_of_ne le_sup_left ?_))⟩
  · intro he
    have hxy : x ≤ y := inf_eq_left.mp he
    exact hy.2 (hx.2.2 y (hxy.lt_of_ne hne))
  · intro he
    have hyx : y ≤ x := sup_eq_left.mp he.symm
    exact hy.1 (hx.1.2 y (hyx.lt_of_ne hne.symm))

theorem flat_iff : (proper L).Pairwise IsCompl ↔ perfect L := by
  constructor
  · intro h x hx
    refine ⟨⟨hx.1, fun y hy => ?_⟩, ⟨hx.2, fun y hy => ?_⟩⟩
    · by_contra hd
      have hm : y ∈ proper L := ⟨hd, (hy.trans_le le_top).ne⟩
      exact hd ((inf_eq_left.mpr hy.le).symm.trans (h hm hx hy.ne).inf_eq_bot)
    · by_contra hd
      have hm : y ∈ proper L := ⟨(bot_le.trans_lt hy).ne', hd⟩
      exact hd ((sup_eq_right.mpr hy.le).symm.trans (h hx hm hy.ne).sup_eq_top)
  · exact fun h x hx _ hy hn => isolated (h x hx) hy hn

section

/-! ## Existence of the capacity, its zero set and invariance -/

variable {M : Type u} [Lattice M] [BoundedOrder M]

def feasible (L : Type u) [Lattice L] [BoundedOrder L] (b : ℕ) (p : Cardinal.{u}) : Prop :=
  ∃ T ⊆ proper L, T.Pairwise IsCompl ∧ (b : Cardinal) * #(↥(proper L \ T)) ≤ p * #T

theorem load_spec (L : Type u) [Lattice L] [BoundedOrder L] (b : ℕ) :
    feasible L b (load L b) := by
  apply csInf_mem (s := {p | feasible L b p})
  rcases (proper L).eq_empty_or_nonempty with he | ⟨x,hx⟩
  · exact ⟨0, ∅, empty_subset _, pairwise_empty _, by simp [he]⟩
  · exact ⟨b * #(↥(proper L)), {x}, singleton_subset_iff.mpr hx, pairwise_singleton _ _,
      by rw [mk_singleton, mul_one]; exact mul_le_mul_right (mk_le_mk_of_subset sdiff_subset) _⟩

theorem capacity {b : ℕ} {p : Cardinal.{u}} :
    load L b ≤ p ↔ feasible L b p := by
  constructor
  · intro h
    obtain ⟨T,ht,hc,hm⟩ := load_spec L b
    exact ⟨T,ht,hc,hm.trans (mul_le_mul_left h _)⟩
  · exact fun h => csInf_le' (s := {q | feasible L b q}) h

theorem load_zero {b : ℕ} (hb : 0 < b) : load L b = 0 ↔ perfect L := by
  rw [← flat_iff]
  constructor
  · intro h
    obtain ⟨T, _, hp, hm⟩ := load_spec L b
    rw [h, zero_mul, nonpos_iff_eq_zero] at hm
    have hd := (mul_eq_zero.mp hm).resolve_left (Nat.cast_ne_zero.mpr hb.ne')
    exact hp.mono (sdiff_eq_empty.mp (mk_set_eq_zero_iff.mp hd))
  · intro h
    exact le_antisymm (capacity.mpr ⟨proper L, Subset.rfl, h, by simp⟩) zero_le

theorem map_proper (e : L ≃o M) : e '' proper L = proper M := by
  ext y
  obtain ⟨x,rfl⟩ := e.surjective y
  simp only [e.injective.mem_set_image, proper, mem_ofPred_eq, ne_eq]
  rw [← e.map_bot, ← e.map_top, e.injective.eq_iff, e.injective.eq_iff]

theorem load_map_le (e : L ≃o M) (b : ℕ) : load M b ≤ load L b := by
  obtain ⟨T,ht,hc,he⟩ := load_spec L b
  apply capacity.mpr
  refine ⟨e '' T, ?_, ?_, ?_⟩
  · rw [← map_proper e]
    exact image_mono ht
  · rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩ hn
    exact e.isCompl_iff.mp (hc hx hy (ne_of_apply_ne e hn))
  · rw [← map_proper e, ← image_sdiff e.injective,
      mk_image_eq e.injective, mk_image_eq e.injective]
    exact he

theorem load_map (e : L ≃o M) : load L = load M :=
  funext fun b => le_antisymm (load_map_le e.symm b) (load_map_le e b)

end

/-! ## Finite and infinite values, and dilution -/


theorem finite_load (h : (proper L).Finite) (b p : ℕ) :
    load L b ≤ p ↔
      ((b : Cardinal) + p) * deletions (proper L) ≤ (p : Cardinal) * #(↥(proper L)) := by
  have aux (T : Set L) (ht : T ⊆ proper L) :
      (b : Cardinal) * #(↥(proper L \ T)) ≤ (p : Cardinal) * #T ↔
      ((b : Cardinal) + p) * #(↥(proper L \ T)) ≤ (p : Cardinal) * #(↥(proper L)) := by
    have hf : (p : Cardinal) * #(↥(proper L \ T)) < ℵ₀ :=
      mul_lt_of_lt le_rfl natCast_lt_aleph0 (lt_aleph0_iff_set_finite.mpr h.sdiff)
    rw [← add_le_add_iff_of_lt_aleph0 hf, ← add_mul, ← mul_add,
      add_comm (#T), mk_sdiff_add_mk ht]
  constructor
  · intro hm
    obtain ⟨T,ht,hp,he⟩ := capacity.mp hm
    have hd : deletions (proper L) ≤ #(↥(proper L \ T)) := budget.mpr ⟨T,ht,hp,le_rfl⟩
    exact (mul_le_mul_right hd _).trans ((aux _ ht).mp he)
  · intro hm
    obtain ⟨T,ht,hp,he⟩ := keep (proper L)
    exact capacity.mpr ⟨T,ht,hp,(aux _ ht).mpr (by rw [he]; exact hm)⟩

theorem infinite_load (h : ℵ₀ ≤ #(↥(proper L))) (hn : ¬ perfect L) (b : ℕ) (hb : 0 < b) :
    ((∃ T ⊆ proper L, T.Pairwise IsCompl ∧ #T = #(↥(proper L))) → load L b = 1) ∧
    ((¬ ∃ T ⊆ proper L, T.Pairwise IsCompl ∧ #T = #(↥(proper L))) →
      load L b = #(↥(proper L))) := by
  have hu : load L b ≤ #(↥(proper L)) := by
    obtain ⟨x, hx⟩ := mk_set_ne_zero_iff.mp (aleph0_pos.trans_le h).ne'
    refine capacity.mpr ⟨{x}, singleton_subset_iff.mpr hx, pairwise_singleton _ _, ?_⟩
    rw [mk_singleton, mul_one]
    exact mul_le_of_le h (natCast_lt_aleph0.le.trans h) (mk_le_mk_of_subset sdiff_subset)
  constructor
  · rintro ⟨T,ht,hp,he⟩
    refine le_antisymm (capacity.mpr ⟨T,ht,hp,?_⟩)
      (Cardinal.one_le_iff_ne_zero.mpr fun hz => hn ((load_zero hb).mp hz))
    rw [one_mul, he]
    exact mul_le_of_le h (natCast_lt_aleph0.le.trans h) (mk_le_mk_of_subset sdiff_subset)
  · intro hs
    apply le_antisymm hu
    by_contra! hsmall
    obtain ⟨T,ht,hp,he⟩ := load_spec L b
    have hT : #T < #(↥(proper L)) :=
      (mk_le_mk_of_subset ht).lt_of_ne (fun e => hs ⟨T,ht,hp,e⟩)
    have hd : #(↥(proper L \ T)) < #(↥(proper L)) := by
      have hb' : (1 : Cardinal.{u}) ≤ b := by exact_mod_cast hb
      exact lt_of_le_of_lt ((one_mul _).symm.le.trans ((mul_le_mul_left hb' _).trans he))
        (mul_lt_of_lt h hsmall hT)
    exact (add_lt_of_lt h hd hT).ne (mk_sdiff_add_mk ht)

theorem small_ratio {s n : Cardinal.{u}} (h : s < n) :
    ∃ b : ℕ, (↑(b + 1) : Cardinal) * s ≤ (b : Cardinal) * n := by
  rcases lt_or_ge n ℵ₀ with hf | hi
  · have hs := h.trans hf
    have hk : s.toNat < n.toNat := by
      suffices (s.toNat : Cardinal.{u}) < n.toNat by exact_mod_cast this
      rwa [cast_toNat_of_lt_aleph0 hs, cast_toNat_of_lt_aleph0 hf]
    have he : (↑(s.toNat + 1) : Cardinal.{u}) ≤ n := by
      nth_rw 1 [← cast_toNat_of_lt_aleph0 hf]
      exact_mod_cast hk
    refine ⟨s.toNat, ?_⟩
    rw [cast_toNat_of_lt_aleph0 hs, mul_comm]
    exact mul_le_mul_right he _
  · exact ⟨1, by rw [Nat.cast_one, one_mul]
                 exact (mul_lt_of_lt hi (natCast_lt_aleph0.trans_le hi) h).le⟩

theorem dilute {A : Set L} (ha : A ⊆ proper L) (hi : ∀ x ∈ A, IsAtom x ∧ IsCoatom x) :
    deletions (proper L) = deletions (proper L \ A) ∧
      (#(↥(proper L \ A)) < #A → ∃ b : ℕ, load L (b + 1) ≤ b) := by
  have hp : A.Pairwise IsCompl := fun x hx _ hy h => isolated (hi x hx) (ha hy) h
  have hc : ∀ x ∈ A, ∀ y ∈ proper L \ A, IsCompl x y :=
    fun x hx _ hy => isolated (hi x hx) hy.1 (by rintro rfl; exact hy.2 hx)
  constructor
  · have h := add_deletions disjoint_sdiff_right hc
    rwa [union_sdiff_cancel ha, deletions_zero.mpr hp, zero_add] at h
  · intro h
    obtain ⟨b, hb⟩ := small_ratio h
    exact ⟨b, capacity.mpr ⟨A,ha,hp,hb⟩⟩

/-! ## Finite extraction by branching -/


theorem one_more {S : Set L} {x : L} {k : ℕ}
    (h : deletions (S \ {x}) ≤ k) : deletions S ≤ (↑(k + 1) : Cardinal) := by
  obtain ⟨T, ht, hp, he⟩ := budget.mp h
  refine budget.mpr ⟨T, ht.trans sdiff_subset, hp, ?_⟩
  have hs : S \ T ⊆ ((S \ {x}) \ T) ∪ {x} := by grind
  rw [Nat.cast_add, Nat.cast_one]
  exact (mk_le_mk_of_subset hs).trans
    ((mk_union_le _ _).trans (add_le_add he (mk_singleton x).le))

theorem one_less {S T : Set L} {x : L} {k : ℕ} (ht : T ⊆ S) (hp : T.Pairwise IsCompl)
    (he : #(↥(S \ T)) ≤ (↑(k + 1) : Cardinal)) (hx : x ∈ S) (hn : x ∉ T) :
    deletions (S \ {x}) ≤ k := by
  refine budget.mpr ⟨T, by grind, hp, ?_⟩
  have hi : insert x ((S \ {x}) \ T) = S \ T := by grind
  have hm : x ∉ (S \ {x}) \ T := by simp
  rw [← hi, mk_insert hm, Nat.cast_add, Nat.cast_one] at he
  exact (add_le_add_iff_of_lt_aleph0 one_lt_aleph0).mp he

theorem conflict {S : Set L} {k : ℕ} (h : ¬ deletions S ≤ k) :
    ∃ x ∈ S, ∃ y ∈ S, x ≠ y ∧ ¬ IsCompl x y := by
  by_contra! hf
  exact h ((deletions_zero.mpr hf).le.trans zero_le)

/-- A finite obstruction exists even for an infinite bounded lattice. -/
theorem finite_conflict {S : Set L} {k : ℕ} (h : ¬ deletions S ≤ k) :
    ∃ F : Finset L, (F : Set L) ⊆ S ∧ ¬ deletions (F : Set L) ≤ k := by
  classical
  induction k generalizing S with
  | zero =>
    obtain ⟨x,hx,y,hy,hn,hc⟩ := conflict h
    refine ⟨{x,y}, by simp; grind, fun hf => ?_⟩
    rw [Nat.cast_zero, nonpos_iff_eq_zero, deletions_zero] at hf
    exact hc (hf (by simp) (by simp) hn)
  | succ k ih =>
    obtain ⟨x,hx,y,hy,hn,hc⟩ := conflict h
    obtain ⟨F,hF,hf⟩ := ih (S := S \ {x}) fun he => h (one_more he)
    obtain ⟨G,hG,hg⟩ := ih (S := S \ {y}) fun he => h (one_more he)
    let E := insert x (insert y (F ∪ G))
    have hE : (E : Set L) ⊆ S := by
      simp only [E, Finset.coe_insert, Finset.coe_union]
      grind
    refine ⟨E, hE, fun he => ?_⟩
    obtain ⟨T,ht,hp,hd⟩ := budget.mp he
    by_cases hm : x ∈ T
    · have hny : y ∉ T := fun hy' => hc (hp hm hy' hn)
      apply hg
      refine (deletions_mono ?_).trans (one_less ht hp hd (by simp [E]) hny)
      simp only [E, Finset.coe_insert, Finset.coe_union]
      grind
    · apply hf
      refine (deletions_mono ?_).trans (one_less ht hp hd (by simp [E]) hm)
      simp only [E, Finset.coe_insert, Finset.coe_union]
      grind

theorem finite_budget (F : Finset L) (k : ℕ) :
    deletions (F : Set L) ≤ k ↔
      ∃ T : Finset L, T ⊆ F ∧ (T : Set L).Pairwise IsCompl ∧ F.card ≤ T.card + k := by
  classical
  have aux (T : Finset L) (h : T ⊆ F) :
      #(↥((F : Set L) \ (T : Set L))) ≤ (k : Cardinal) ↔ F.card ≤ T.card + k := by
    rw [← Finset.coe_sdiff, show #(↥((↑(F \ T)) : Set L)) = ((F \ T).card : Cardinal) from
      mk_coe_finset, Nat.cast_le]
    have := Finset.card_sdiff_add_card_eq_card h
    omega
  rw [budget]
  constructor
  · rintro ⟨T,ht,hp,he⟩
    have hf := F.finite_toSet.subset ht
    refine ⟨hf.toFinset, Finset.coe_subset.mp (by simpa), by simpa, ?_⟩
    apply (aux _ (Finset.coe_subset.mp (by simpa))).mp
    simpa only [hf.coe_toFinset] using he
  · rintro ⟨T,ht,hp,he⟩
    exact ⟨T, Finset.coe_subset.mpr ht, hp, (aux _ ht).mpr he⟩

/-! ## The small witness bound -/


/-- Hajnal's argument with the running intersection X and running union Y.
If every point can be missed, we shrink X to empty without decreasing the
sum of the two sizes. -/
theorem clique_collection {F : Finset L} {r : ℕ}
    (hmax : ∀ T : Finset L, T ⊆ F → (T : Set L).Pairwise IsCompl → T.card ≤ r)
    (homit : ∀ x ∈ F, ∃ T : Finset L, T ⊆ F ∧ (T : Set L).Pairwise IsCompl ∧
      r ≤ T.card ∧ x ∉ T)
    (X Y : Finset L) (hxy : X ⊆ Y) (hyf : Y ⊆ F)
    (hjoin : ∀ x ∈ X, ∀ y ∈ Y, x ≠ y → IsCompl x y) :
    X.card + Y.card ≤ F.card := by
  classical
  induction X using Finset.strongInductionOn generalizing Y with
  | _ X ih =>
    rcases X.eq_empty_or_nonempty with rfl | ⟨x,hx⟩
    · simpa using Finset.card_le_card hyf
    obtain ⟨T,ht,hp,hr,hn⟩ := homit x (hyf (hxy hx))
    have hsm : X ∩ T ⊂ X := (Finset.ssubset_iff_of_subset Finset.inter_subset_left).mpr
      ⟨x,hx,fun hm => hn (Finset.mem_inter.mp hm).2⟩
    have hj : ∀ a ∈ X ∩ T, ∀ b ∈ Y ∪ T, a ≠ b → IsCompl a b := by
      intro a ha b hb hne
      obtain ⟨haX,haT⟩ := Finset.mem_inter.mp ha
      rcases Finset.mem_union.mp hb with hbY | hbT
      · exact hjoin _ haX _ hbY hne
      · exact hp haT hbT hne
    have hrec := ih _ hsm (Y ∪ T)
      (Finset.inter_subset_left.trans (hxy.trans Finset.subset_union_left))
      (Finset.union_subset hyf ht) hj
    have hc : (↑(X ∪ (Y ∩ T)) : Set L).Pairwise IsCompl := by
      intro a ha b hb hne
      simp only [Finset.coe_union, Finset.coe_inter, mem_union,
        Finset.mem_coe] at ha hb
      rcases ha with ha | ⟨ha,haT⟩ <;> rcases hb with hb | ⟨hb,hbT⟩
      · exact hjoin _ ha _ (hxy hb) hne
      · exact hjoin _ ha _ hb hne
      · exact (hjoin _ hb _ ha hne.symm).symm
      · exact hp haT hbT hne
    have hm := hmax _ (Finset.union_subset (hxy.trans hyf)
      (Finset.inter_subset_left.trans hyf)) hc
    have h1 := Finset.card_union_add_card_inter X (Y ∩ T)
    rw [← Finset.inter_assoc, Finset.inter_eq_left.mpr hxy] at h1
    have h2 := Finset.card_union_add_card_inter Y T
    omega

theorem minimal_size {F : Finset L} {k : ℕ} (hbad : ¬ deletions (F : Set L) ≤ k)
    (hmin : ∀ G : Finset L, G ⊆ F → G.card < F.card → deletions (G : Set L) ≤ k) :
    F.card ≤ 2 * (k + 1) := by
  classical
  let r := F.card - (k + 1)
  have hmax (T : Finset L) (ht : T ⊆ F) (hp : (T : Set L).Pairwise IsCompl) :
      T.card ≤ r := by
    have h : ¬ F.card ≤ T.card + k := fun h => hbad ((finite_budget F k).mpr ⟨T,ht,hp,h⟩)
    omega
  have homit (x : L) (hx : x ∈ F) : ∃ T : Finset L, T ⊆ F ∧ (T : Set L).Pairwise IsCompl ∧
      r ≤ T.card ∧ x ∉ T := by
    have hc := Finset.card_erase_of_mem hx
    have hn := Finset.card_pos.mpr ⟨x,hx⟩
    obtain ⟨T,ht,hp,he⟩ := (finite_budget _ k).mp
      (hmin (F.erase x) (Finset.erase_subset _ _) (by omega))
    exact ⟨T, ht.trans (Finset.erase_subset _ _), hp, by omega,
      fun hm => (Finset.mem_erase.mp (ht hm)).1 rfl⟩
  rcases F.eq_empty_or_nonempty with hf | ⟨x,hx⟩
  · simp [hf]
  obtain ⟨T,ht,hp,hr,_⟩ := homit _ hx
  have h := clique_collection hmax homit T T (Finset.Subset.refl T) ht
    (fun _ ha _ hb h => hp ha hb h)
  omega

theorem samples {S : Set L} {k : ℕ} : deletions S ≤ k ↔ samplesPass S k := by
  classical
  constructor
  · exact fun h F hF _ => (finite_budget _ _).mp ((deletions_mono hF).trans h)
  · intro h
    by_contra hb
    have hex : ∃ n : ℕ, ∃ F : Finset L, F.card = n ∧ (F : Set L) ⊆ S ∧
        ¬ deletions (F : Set L) ≤ k := by
      obtain ⟨F,hs,hf⟩ := finite_conflict hb
      exact ⟨_,F,rfl,hs,hf⟩
    obtain ⟨F,he,hs,hf⟩ := Nat.find_spec hex
    have hmin (G : Finset L) (hg : G ⊆ F) (hl : G.card < F.card) :
        deletions (G : Set L) ≤ k := by
      by_contra h'
      exact hl.not_ge (he.le.trans (Nat.find_min' hex
        ⟨G,rfl,(Finset.coe_subset.mpr hg).trans hs,h'⟩))
    exact hf ((finite_budget F k).mpr (h F hs (minimal_size hf hmin)))

end LatticeLoad

open LatticeLoad

theorem OMA.solution : type_of% @OMA.S_mo_216081.main := by
  intro L _ _
  exact ⟨fun _ _ _ e => load_map e, fun _ hb => load_zero hb, finite_load, infinite_load,
    fun _ ha hi => dilute ha hi, fun _ _ h hc => add_deletions h hc, fun _ _ => samples⟩
