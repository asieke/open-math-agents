import OMAReductions.R_wp_is_every_finitely_presented_periodic_group_finite_R1_H2_R1
import Mathlib

/- In a finitely generated torsion group, each term of the derived series
has finite index. At each stage Schreier's theorem gives finite generation
again, so the next abelian quotient is finite. -/

private lemma finite_ab (G : Type) [Group G] [Group.FG G] (ht : IsMulTorsion G) :
    (commutator G).FiniteIndex := by
  have hs : Function.Surjective (Abelianization.of : G →* Abelianization G) :=
    QuotientGroup.mk_surjective
  have : Group.FG (Abelianization G) := Group.fg_of_surjective hs
  apply Subgroup.finiteIndex_iff_finite_quotient.mpr
  exact CommGroup.finite_of_fg_isMulTorsion (Abelianization G)
    (IsMulTorsion.of_surjective hs ht)

private lemma finite_derived (G : Type) [Group G] [Group.FG G] (ht : IsMulTorsion G)
    (n : ℕ) : (derivedSeries G n).FiniteIndex := by
  induction n with
  | zero => rw [derivedSeries_zero]; infer_instance
  | succ n ih =>
    let H := derivedSeries G n
    have : H.FiniteIndex := ih
    have h := finite_ab H (ht.subgroup H)
    have e : (commutator H).map H.subtype = derivedSeries G (n+1) := by
      rw [commutator, Subgroup.map_commutator, ← MonoidHom.range_eq_map, H.range_subtype]
      rfl
    rw [← e, Subgroup.finiteIndex_iff, Subgroup.index_map_subtype]
    exact mul_ne_zero h.index_ne_zero ih.index_ne_zero

theorem OMA.solution :
    OMA.R_wp_is_every_finitely_presented_periodic_group_finite_R1_H2_R1.H1 := by
  rintro G _ hfg ht ⟨N, hi, hs⟩
  apply (Subgroup.finite_iff_finite_and_finiteIndex N).mpr
  refine ⟨?_, hi⟩
  obtain ⟨n, hn⟩ := hs.solvable
  have h := (finite_derived N (ht.subgroup N) n).index_ne_zero
  rw [hn, Subgroup.index_bot] at h
  exact Nat.finite_of_card_ne_zero h
