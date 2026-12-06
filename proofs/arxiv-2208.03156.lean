import OMAStatements.S_arxiv_2208_03156

open FirstOrder FirstOrder.Language OMA.S_arxiv_2208_03156

namespace OMA.P2208

/-- If `f ≤ n` on an ultrafilter-large set, then `f` is eventually constant. -/
lemma exists_eq_of_le (u : Ultrafilter ℕ) (f : ℕ → ℕ) :
    ∀ n : ℕ, (∀ᶠ a in (u : Filter ℕ), f a ≤ n) → ∃ k, ∀ᶠ a in (u : Filter ℕ), f a = k := by
  intro n
  induction n with
  | zero => intro h; exact ⟨0, h.mono fun a ha => by omega⟩
  | succ n ih =>
    intro h
    have h2 : ∀ᶠ a in (u : Filter ℕ), f a = n + 1 ∨ f a ≤ n := h.mono fun a ha => by omega
    rcases (Ultrafilter.eventually_or).1 h2 with h3 | h3
    · exact ⟨n+1, h3⟩
    · exact ih h3

end OMA.P2208

open OMA.P2208 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2208_03156.main := by
  -- the ultrapower of ℕ by a nonprincipal ultrafilter
  let U : Ultrafilter ℕ := Filter.hyperfilter ℕ
  let emb : ℕ ↪ₑ[arithmetic] ((U : Filter ℕ).Product (fun _ : ℕ => ℕ)) :=
    { toFun := fun n => ((fun _ => n : ℕ → ℕ) : (U : Filter ℕ).Product (fun _ : ℕ => ℕ))
      map_formula' := by
        intro k φ x
        have := Ultraproduct.realize_formula_cast (M := fun _ : ℕ => ℕ) (u := U) φ
          (fun i _ => x i)
        exact this.trans Filter.eventually_const }
  refine ⟨(U : Filter ℕ).Product (fun _ : ℕ => ℕ), inferInstance, emb, ?_, ?_⟩
  · intro hs
    obtain ⟨k, hk⟩ := hs ((id : ℕ → ℕ) : (U : Filter ℕ).Product (fun _ : ℕ => ℕ))
    have hk' : ∀ᶠ a in (U : Filter ℕ), k = a := Quotient.exact' hk
    apply Filter.notMem_hyperfilter_of_finite (Set.finite_singleton k)
    exact hk'.mono fun a ha => ha.symm
  · intro z hz n
    induction z using Quotient.inductionOn' with
    | h f =>
    have hrw : (![emb n, (Quotient.mk'' f : (U : Filter ℕ).Product (fun _ : ℕ => ℕ))] :
        Fin 2 → (U : Filter ℕ).Product (fun _ : ℕ => ℕ)) =
        fun i => ((![(fun _ => n : ℕ → ℕ), f] i : ℕ → ℕ) :
          (U : Filter ℕ).Product (fun _ : ℕ => ℕ)) := by
      funext i; fin_cases i <;> rfl
    rw [hrw]
    erw [relMap_quotient_mk']
    show ∀ᶠ a in (U : Filter ℕ), n < f a
    by_contra hne
    have h1 : ∀ᶠ a in (U : Filter ℕ), f a ≤ n := by
      have := Ultrafilter.eventually_not.2 hne
      exact this.mono fun a (ha : ¬ n < f a) => Nat.le_of_not_lt ha
    obtain ⟨k, hk⟩ := exists_eq_of_le U f n h1
    apply hz
    refine ⟨k, ?_⟩
    exact Quotient.sound' (hk.mono fun a ha => ha.symm)
