import OMAStatements.S_mo_117540

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_117540.main) := by
  rintro ⟨P, hinv, hd⟩
  have hmono : StrictMono (fun x : ℝ => x ^ 3) := Odd.strictMono_pow (by decide)
  have hcont : Continuous (fun x : ℝ => x ^ 3) := continuous_pow 3
  have hsurj : Function.Surjective (fun x : ℝ => x ^ 3) := by
    apply hcont.surjective
    · exact Filter.tendsto_pow_atTop (by norm_num)
    · exact Filter.tendsto_atBot_atBot.2 fun b => ⟨min b (-1), fun x hx => by
        nlinarith [sq_nonneg x, min_le_left b (-1), min_le_right b (-1)]⟩
  let e : ℝ ≃o ℝ := StrictMono.orderIsoOfSurjective _ hmono hsurj
  let h : ℝ ≃ₜ ℝ := e.toHomeomorph
  have key := hinv (ContinuousMap.id ℝ) h
  have hcomp : ((⟨h, h.continuous⟩ : C(ℝ, ℝ)).comp (ContinuousMap.id ℝ)) =
      ⟨fun x => x ^ 3, hcont⟩ := by
    ext x; rfl
  rw [hcomp] at key
  have h1 : P (ContinuousMap.id ℝ) := by
    rw [hd _ (by simpa using contDiff_id)]
    intro x; simp
  have h2 : ¬ P ⟨fun x => x ^ 3, hcont⟩ := by
    rw [hd _ (by simpa using contDiff_id.pow 3)]
    intro H; apply H 0; simp
  exact h2 (key.2 h1)
