import OMAStatements.S_mo_296792
import Mathlib

open CategoryTheory AlgebraicGeometry OMA.S_mo_296792

theorem OMA.solution : type_of% @OMA.S_mo_296792.main := by
  intro X J _ A H B R inc res alg hol hcomp halg hhol hres
  have key : QuasiIso (inc ≫ res) := by
    rw [HomologicalComplex.quasiIso_iff_evaluation]
    intro U
    have h1 := halg U
    have h2 := hhol U
    have h3 := hres U
    rw [← hcomp, Functor.map_comp] at h1
    have h4 := (quasiIso_iff_comp_right _ _).mp h1
    rw [Functor.map_comp]
    infer_instance
  infer_instance
