import OMAStatements.S_mo_416266

theorem OMA.solution : type_of% @OMA.S_mo_416266.main := by
  intro G _ _ H K hH hK
  have dvdH : 696729600 ∣ Nat.card G := hH ▸ Subgroup.card_subgroup_dvd_card H
  have dvdK : 10321920 ∣ Nat.card G := hK ▸ Subgroup.card_subgroup_dvd_card K
  have lcm_eq : Nat.lcm 696729600 10321920 = 1393459200 := by decide +kernel
  have dvdG : 1393459200 ∣ Nat.card G := lcm_eq ▸ Nat.lcm_dvd dvdH dvdK
  exact Nat.le_of_dvd Nat.card_pos dvdG
