import OMAStatements.S_mo_457497

open OMA.S_mo_457497

namespace OMA.S_mo_457497

def wordParity (u : Fin 2 → Bool) : Bool :=
  Bool.xor (u 0) (u 1)

theorem distance_two_of_parity_eq :
    ∀ u v : Fin 2 → Bool, u ≠ v → wordParity u = wordParity v → distance u v = 2 := by
  decide +kernel

def twoWordCode : Finset (Fin 2 → Bool) :=
  {fun _ => false, fun i => decide (i = 1)}

end OMA.S_mo_457497

theorem OMA.solution : type_of% @OMA.S_mo_457497.main := by
  constructor
  · intro s hs
    have hinj : Set.InjOn wordParity (s : Set (Fin 2 → Bool)) := by
      intro u hu v hv heq
      by_contra hne
      have hfar := distance_two_of_parity_eq u v hne heq
      have hbound := (hs u hu v hv hne).2
      omega
    have hcard : s.card ≤ (Finset.univ : Finset Bool).card :=
      Finset.card_le_card_of_injOn wordParity (fun _ _ => Finset.mem_univ _) hinj
    simpa using hcard
  · refine ⟨twoWordCode, ?_, ?_⟩
    · unfold valid
      decide +kernel
    · decide +kernel
