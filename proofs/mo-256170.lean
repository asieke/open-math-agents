import OMAStatements.S_mo_256170
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_256170.main := by
  intro Prov H hcons hgod hmp f M T _
  exact ⟨f, fun x => x + T x, fun _ => rfl, fun _ => rfl,
    fun hp => hgod (hmp _ _ (fun _ => hcons) hp)⟩
