import OMAStatements.S_mo_138866

open scoped Real

namespace OMA.Mo138866

lemma dist_lt_of_arg_sub_lt {u v : ℂ} {d : ℝ} (hd : 0 < d)
    (hu : ‖u‖ = d) (hv : ‖v‖ = d) (hangle : |u.arg - v.arg| < π / 3) :
    dist u v < d := by
  have hsquared : (dist u v) ^ 2 = 2 * d ^ 2 - 2 * d ^ 2 * Real.cos (u.arg - v.arg) := by
    rw [Complex.dist_eq, Complex.sq_norm, Complex.normSq_sub]
    simp only [Complex.normSq_eq_norm_sq, Complex.mul_re, Complex.conj_re, Complex.conj_im]
    rw [← Complex.norm_mul_cos_arg u, ← Complex.norm_mul_cos_arg v,
      ← Complex.norm_mul_sin_arg u, ← Complex.norm_mul_sin_arg v, hu, hv, Real.cos_sub]
    ring
  have hcos := Real.cos_lt_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith [Real.pi_pos]) hangle
  rw [Real.cos_pi_div_three, Real.cos_abs] at hcos
  have hgap := mul_pos (pow_pos hd 2) (sub_pos.mpr hcos)
  apply (sq_lt_sq₀ dist_nonneg hd.le).mp
  nlinarith only [hsquared, hgap]

lemma card_contacts_le_three (a : ℂ) (d : ℝ) (hd : 0 < d) (N : Finset ℂ)
    (hhalf : ∀ x ∈ N, -(π / 2) < (x - a).arg ∧ (x - a).arg ≤ π / 2)
    (hcontact : ∀ x ∈ N, dist x a = d)
    (hseparated : ∀ x ∈ N, ∀ y ∈ N, x ≠ y → d ≤ dist x y) : N.card ≤ 3 := by
  classical
  -- Each sector is open on the left and closed on the right.
  let sector : ℝ → Fin 3 := fun t => if t ≤ -(π / 6) then 0 else if t ≤ π / 6 then 1 else 2
  let lower : Fin 3 → ℝ := fun k => -(π / 2) + (k.val : ℝ) * (π / 3)
  have bounds (t : ℝ) (ht : -(π / 2) < t ∧ t ≤ π / 2) :
      lower (sector t) < t ∧ t ≤ lower (sector t) + π / 3 := by
    unfold sector
    split_ifs with h₁ h₂ <;> norm_num [lower] <;> constructor <;> linarith [ht.1, ht.2]
  have hinj : Set.InjOn (fun x : ℂ => sector (x - a).arg) (N : Set ℂ) := by
    intro x hx y hy hsector
    change x ∈ N at hx
    change y ∈ N at hy
    change sector (x - a).arg = sector (y - a).arg at hsector
    by_contra hne
    have hxangle := bounds _ (hhalf x hx)
    have hyangle := bounds _ (hhalf y hy)
    rw [hsector] at hxangle
    have hangle : |(x - a).arg - (y - a).arg| < π / 3 := by
      rw [abs_lt]
      constructor <;> linarith only [hxangle.1, hxangle.2, hyangle.1, hyangle.2]
    have hclose := dist_lt_of_arg_sub_lt (u := x - a) (v := y - a) hd
      (by simpa only [Complex.dist_eq] using hcontact x hx)
      (by simpa only [Complex.dist_eq] using hcontact y hy) hangle
    rw [dist_sub_right] at hclose
    exact (not_lt_of_ge (hseparated x hx y hy hne)) hclose
  have hcard := Finset.card_le_card_of_injOn _
    (t := (Finset.univ : Finset (Fin 3))) (fun _ _ => Finset.mem_univ _) hinj
  simpa only [Finset.card_univ, Fintype.card_fin] using hcard

end OMA.Mo138866

theorem OMA.solution : type_of% @OMA.S_mo_138866.main := by
  classical
  intro S d hd
  induction S using Finset.induction_on_min_value (fun z : ℂ => toLex (z.re, z.im)) with
  | empty => simp
  | insert a s ha hmin ih =>
    intro hS
    have hsep (x : ℂ) (hx : x ∈ s) (y : ℂ) (hy : y ∈ s) (hne : x ≠ y) : d ≤ dist x y :=
      hS x (Finset.mem_insert_of_mem hx) y (Finset.mem_insert_of_mem hy) hne
    obtain ⟨c, hc⟩ := ih hsep
    let N := s.filter (fun x => dist x a = d)
    have hN {x : ℂ} (hx : x ∈ N) : x ∈ s ∧ dist x a = d := Finset.mem_filter.mp hx
    -- The lexicographic minimum excludes the downward vertical direction.
    have hhalf (x : ℂ) (hx : x ∈ N) : -(π / 2) < (x - a).arg ∧ (x - a).arg ≤ π / 2 := by
      have hlex := Prod.Lex.toLex_le_toLex'.mp (hmin x (hN hx).1)
      refine ⟨Complex.neg_pi_div_two_lt_arg_iff.mpr ?_, Complex.arg_le_pi_div_two_iff.mpr ?_⟩
      · rcases lt_or_eq_of_le hlex.1 with hlt | heq
        · exact Or.inl (by simpa only [Complex.sub_re, sub_pos] using hlt)
        · exact Or.inr (by simpa only [Complex.sub_im, sub_nonneg] using hlex.2 heq)
      · exact Or.inl (by simpa only [Complex.sub_re, sub_nonneg] using hlex.1)
    have hcard := OMA.Mo138866.card_contacts_le_three a d hd N hhalf
      (fun _ hx => (hN hx).2) (fun x hx y hy => hsep x (hN hx).1 y (hN hy).1)
    have hcolors : (N.image c).card < (Finset.univ : Finset (Fin 4)).card := by
      rw [Finset.card_univ, Fintype.card_fin]
      exact lt_of_le_of_lt (Finset.card_image_le.trans hcard) (by decide)
    obtain ⟨k, _, hk⟩ := Finset.exists_mem_notMem_of_card_lt_card hcolors
    have hne {x : ℂ} (hx : x ∈ s) : x ≠ a := fun heq => ha (heq ▸ hx)
    have hnew (x : ℂ) (hx : x ∈ s) (heq : k = c x) : d < dist a x := by
      apply lt_of_le_of_ne (hS a (Finset.mem_insert_self _ _) x (Finset.mem_insert_of_mem hx) (hne hx).symm)
      intro he
      exact hk (Finset.mem_image.mpr ⟨x, Finset.mem_filter.mpr ⟨hx, (dist_comm x a).trans he.symm⟩, heq.symm⟩)
    refine ⟨Function.update c a k, ?_⟩
    intro x hx y hy hxy heq
    rcases Finset.mem_insert.mp hx with rfl | hxs
    · have hys := (Finset.mem_insert.mp hy).resolve_left hxy.symm
      exact hnew y hys (by simpa only [Function.update_self, Function.update_of_ne hxy.symm] using heq)
    · rcases Finset.mem_insert.mp hy with rfl | hys
      · rw [dist_comm]
        exact hnew x hxs (by simpa only [Function.update_self, Function.update_of_ne hxy] using heq.symm)
      · exact hc x hxs y hys hxy (by
          simpa only [Function.update_of_ne (hne hxs), Function.update_of_ne (hne hys)] using heq)
