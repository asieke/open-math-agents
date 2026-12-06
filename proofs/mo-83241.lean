import OMAStatements.S_mo_83241

namespace OMA.S_mo_83241

lemma one_add_pow_eq {k : Type} [Field k] (p : ℕ) [Fact p.Prime] [CharP k p]
    (R : Type) [CommRing R] [Algebra k R] (x : R) (hx : x ^ p = 0) : (1 + x) ^ p = 1 := by
  rcases subsingleton_or_nontrivial R with h | h
  · exact Subsingleton.elim _ _
  · have : CharP R p := charP_of_injective_algebraMap (algebraMap k R).injective p
    rw [add_pow_char, one_pow, hx, add_zero]

lemma sub_one_pow_eq {k : Type} [Field k] (p : ℕ) [Fact p.Prime] [CharP k p]
    (R : Type) [CommRing R] [Algebra k R] (y : R) (hy : y ^ p = 1) : (y - 1) ^ p = 0 := by
  rcases subsingleton_or_nontrivial R with h | h
  · exact Subsingleton.elim _ _
  · have : CharP R p := charP_of_injective_algebraMap (algebraMap k R).injective p
    rw [sub_pow_char, one_pow, hy, sub_self]

def theEquiv (k : Type) [Field k] (p : ℕ) [Fact p.Prime] [CharP k p] : PointsEquiv k p where
  equiv R _ _ :=
    { toFun := fun x => ⟨1 + x.val, one_add_pow_eq (k := k) p R x.val x.property⟩
      invFun := fun y => ⟨y.val - 1, sub_one_pow_eq (k := k) p R y.val y.property⟩
      left_inv := fun x => by ext; simp
      right_inv := fun y => by ext; simp }
  natural R S _ _ _ _ f x := by simp

lemma zmod2_cases : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide

theorem part2 : ¬ ∃ E : PointsEquiv (ZMod 2) 2, RespectsLaw E := by
  rintro ⟨E, hE⟩
  -- lifting maps
  have key : ∀ (S : Type) [CommRing S] [Algebra (ZMod 2) S] (z : S) (hz : z ^ 2 = 0),
      (E.equiv S ⟨z, hz⟩).val = algebraMap (ZMod 2) S
          (E.equiv (DualNumber (ZMod 2)) ⟨DualNumber.eps, by simp [pow_two]⟩).val.fst
        + algebraMap (ZMod 2) S
          (E.equiv (DualNumber (ZMod 2)) ⟨DualNumber.eps, by simp [pow_two]⟩).val.snd * z := by
    intro S _ _ z hz
    let φ : DualNumber (ZMod 2) →ₐ[ZMod 2] S :=
      DualNumber.lift ⟨(Algebra.ofId _ _, z), by simpa [pow_two] using hz, fun a => Commute.all _ _⟩
    have h := E.natural (DualNumber (ZMod 2)) S φ ⟨DualNumber.eps, by simp [pow_two]⟩
    have h2 : (⟨φ DualNumber.eps, by rw [← map_pow]; simp [pow_two]⟩ : Alpha 2 S) = ⟨z, hz⟩ := by
      ext; simp [φ]
    rw [h2] at h
    rw [← h]
    rfl
  set e := (E.equiv (DualNumber (ZMod 2)) ⟨DualNumber.eps, by simp [pow_two]⟩).val with he
  have h0 := key (DualNumber (ZMod 2)) 0 (by simp)
  have h0p := (E.equiv (DualNumber (ZMod 2)) ⟨0, by simp⟩).property
  have h1 := key (DualNumber (ZMod 2)) DualNumber.eps (by simp [pow_two])
  have hinj : (E.equiv (DualNumber (ZMod 2)) ⟨0, by simp⟩).val ≠
      (E.equiv (DualNumber (ZMod 2)) ⟨DualNumber.eps, by simp [pow_two]⟩).val := by
    intro h
    have := congrArg Subtype.val ((E.equiv _).injective (Subtype.ext h))
    have := congrArg TrivSqZeroExt.snd this
    simp at this
  have hx : (TrivSqZeroExt.inl (DualNumber.eps : DualNumber (ZMod 2)) : DualNumber (DualNumber (ZMod 2))) ^ 2 = 0 := by
    rw [pow_two, ← TrivSqZeroExt.inl_mul]; simp
  have hy : (DualNumber.eps : DualNumber (DualNumber (ZMod 2))) ^ 2 = 0 := by simp [pow_two]
  have hxy : (TrivSqZeroExt.inl (DualNumber.eps : DualNumber (ZMod 2)) + DualNumber.eps : DualNumber (DualNumber (ZMod 2))) ^ 2 = 0 := by
    rw [pow_two]; ext <;> simp
    decide
  have hL := hE (DualNumber (DualNumber (ZMod 2))) ⟨_, hx⟩ ⟨_, hy⟩ ⟨_, hxy⟩ rfl
  rw [key (DualNumber (DualNumber (ZMod 2))) _ hx, key (DualNumber (DualNumber (ZMod 2))) _ hy, key (DualNumber (DualNumber (ZMod 2))) _ hxy] at hL
  rw [h1] at hinj
  rw [h0] at hinj h0p
  clear_value e
  clear h0 h1 key
  generalize e.fst = a at *
  generalize e.snd = b at *
  have ha := zmod2_cases a
  have hb := zmod2_cases b
  rcases ha with rfl | rfl
  · simp at h0p
  rcases hb with rfl | rfl
  · simp at hinj
  simp only [map_one, one_mul] at hL
  have := congrArg (fun w => TrivSqZeroExt.snd (TrivSqZeroExt.snd w)) hL
  simp at this

end OMA.S_mo_83241

theorem OMA.solution : type_of% @OMA.S_mo_83241.main := by
  exact ⟨fun k _ p _ _ => ⟨OMA.S_mo_83241.theEquiv k p⟩, OMA.S_mo_83241.part2⟩
