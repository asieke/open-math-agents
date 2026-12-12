import OMAStatements.S_mo_339981

namespace OMA.S_mo_339981

variable {Γ X : Type} [Group Γ] [MetricSpace X] [MulAction Γ X] [IsIsometricSMul Γ X]
  {p : X} {δ R : ℝ}

lemma act_dist (g : Γ) (x y : X) : dist (g • x) (g • y) = dist x y :=
  (isometry_smul X g).dist_eq x y

lemma inv_dist (g : Γ) (x y : X) : dist x (g⁻¹ • y) = dist (g • x) y := by
  rw [← act_dist g x,smul_inv_smul]

lemma back_dist (g : Γ) (x : X) : dist x (g⁻¹ • x) = dist x (g • x) := by
  rw [inv_dist,dist_comm]

lemma prod_swap (p x y : X) : prod p x y = prod p y x := by
  unfold prod
  rw [dist_comm x y,add_comm]

lemma pass (h : HyperbolicAt p δ) {x y z : X}
    (h1 : R + δ ≤ prod p x y) (h2 : R + δ ≤ prod p y z) : R ≤ prod p x z := by
  linarith [(le_min h1 h2).trans (h x y z)]

lemma translate (g : Γ) (p x y : X) :
    prod p x y - 2 * dist p (g • p) ≤ prod p (g • x) (g • y) := by
  unfold prod
  rw [act_dist]
  have hx := dist_triangle (g • p) p (g • x)
  have hy := dist_triangle (g • p) p (g • y)
  rw [act_dist,dist_comm (g • p) p] at hx hy
  linarith

noncomputable def turn (p : X) (g : Γ) : ℝ := prod p (g • p) (g⁻¹ • p)

/-- A four-point argument with an arbitrary comparison point bounds the
gap to the infimal displacement. -/
lemma gap_le_turn (h : HyperbolicAt p δ) (g : Γ) : gap p g ≤ turn p g + δ := by
  let : Nonempty X := ⟨p⟩
  have hb : BddBelow (Set.range fun x : X => dist x (g • x)) :=
    ⟨0,by rintro _ ⟨x,rfl⟩; exact dist_nonneg⟩
  have hl := ciInf_le hb p
  unfold gap
  rw [abs_of_nonneg (sub_nonneg.mpr hl),sub_le_comm]
  apply le_ciInf
  intro x
  have h1 := dist_triangle (g • p) (g • x) x
  rw [act_dist,dist_comm (g • x)] at h1
  have h2 := dist_triangle (g • x) x p
  rw [dist_comm (g • x) x,dist_comm x p] at h2
  suffices dist p (g • p) - dist x (g • x) ≤
      min (prod p (g • p) x) (prod p x (g⁻¹ • p)) by
    exact sub_le_comm.mp (this.trans (h _ _ _))
  unfold prod
  rw [back_dist,inv_dist]
  exact le_min (by linarith) (by linarith)

/-- A point z nearly invariant at infinity under g lies beyond the
initial segment shared by the forward and backward orbit points. -/
lemma toward (h : HyperbolicAt p δ) (g : Γ) (z : X)
    (hr : 2*(R+δ) ≤ turn p g) (hz : R+δ ≤ prod p z (g • z)) :
    R ≤ prod p z (g • p) := by
  have hu : turn p g ≤ 2*dist p (g • p) := by
    unfold turn prod
    rw [back_dist]
    linarith [show 0 ≤ dist (g • p) (g⁻¹ • p) from dist_nonneg]
  have hs : prod p z (g⁻¹ • p) + prod p (g • z) (g • p) = 2*dist p (g • p) := by
    unfold prod
    rw [back_dist,inv_dist,act_dist,dist_comm (g • z) p,dist_comm z p]
    ring
  by_cases h1 : R + δ ≤ prod p (g • z) (g • p)
  · exact pass h hz h1
  have h2 : R + δ ≤ prod p z (g⁻¹ • p) := by linarith
  apply pass h h2
  rw [prod_swap]
  change R+δ ≤ turn p g
  have hn : 0 ≤ turn p g := by
    unfold turn prod
    linarith [dist_triangle_left (g • p) (g⁻¹ • p) p]
  linarith

lemma shift_overlap (h : HyperbolicAt p δ) (g f : Γ)
    (hr : R + δ ≤ turn p g)
    (hs : R + δ + 2*dist p (f • p) ≤ turn p (g * f⁻¹)) :
    R ≤ prod p (g⁻¹ • p) (f • g⁻¹ • p) := by
  apply pass h (y := g • p)
  · rw [prod_swap]
    exact hr
  unfold turn prod at hs
  rw [mul_inv_rev, inv_inv, mul_smul, mul_smul] at hs
  have h1 := dist_triangle p (g • p) (g • f⁻¹ • p)
  have h2 := dist_triangle (g • p) (g • f⁻¹ • p) (f • g⁻¹ • p)
  rw [act_dist,back_dist] at h1 h2
  unfold prod
  linarith

def ApproxPair (Γ : Type) [Group Γ] [MulAction Γ X] (p : X) : Prop :=
  ∀ (a b : Γ) (R : ℝ), ∃ z : X, R ≤ prod p z (a • z) ∧ R ≤ prod p z (b • z)

lemma pair_overlap (h : HyperbolicAt p δ) (ha : ApproxPair Γ p) {a b : Γ}
    (h1 : 2*(R+δ+δ) ≤ turn p a) (h2 : 2*(R+δ+δ) ≤ turn p b) :
    R ≤ prod p (a • p) (b • p) := by
  obtain ⟨z,hz,hz'⟩ := ha a b (R+δ+δ)
  exact pass h ((toward h a z h1 hz).trans_eq (prod_swap _ _ _)) (toward h b z h2 hz')

lemma pair_fixed (hδ : 0 ≤ δ) (h : HyperbolicAt p δ) (ha : ApproxPair Γ p)
    (a b : Γ) (h1 : 2*(R+δ+δ+2*dist p (b • p)+δ) ≤ turn p a) :
    R ≤ prod p (a • p) (b • a • p) := by
  obtain ⟨z,hz,hz'⟩ := ha a b (R+δ+δ+2*dist p (b • p)+δ)
  have hh := toward h a z h1 hz
  have hb := translate b p z (a • p)
  have hn : 0 ≤ dist p (b • p) := dist_nonneg
  apply pass h (y := z)
  · rw [prod_swap]
    linarith
  apply pass h (y := b • z) <;> linarith

lemma unique_fixed (hδ : 0 ≤ δ) (h : HyperbolicAt p δ) (ha : ApproxPair Γ p)
    (hu : ∀ R : ℝ, ∃ a : Γ, R ≤ turn p a) : ExactlyOne Γ p := by
  choose A hA using fun n : ℕ => hu n
  let U (n : ℕ) := A n • p
  have hd (R : ℝ) : ∃ N : ℕ, ∀ i ≥ N, R ≤ turn p (A i) := by
    obtain ⟨N,hN⟩ := exists_nat_gt R
    exact ⟨N,fun i hi => hN.le.trans ((Nat.cast_le.mpr hi).trans (hA i))⟩
  have he (R : ℝ) : ∃ N : ℕ, ∀ i ≥ N, ∀ j ≥ N, R ≤ prod p (U i) (U j) := by
    obtain ⟨N,hN⟩ := hd (2*(R+δ+δ))
    exact ⟨N,fun i hi j hj => pair_overlap h ha (hN i hi) (hN j hj)⟩
  refine ⟨U,⟨he,fun b R => ?_⟩,fun v hv R => ?_⟩
  · obtain ⟨N,hN⟩ := hd (2*(R+δ+δ+2*dist p (b • p)+δ))
    exact ⟨N,fun i hi => pair_fixed hδ h ha (A i) b (hN i hi)⟩
  obtain ⟨N,hN⟩ := he (R+δ)
  obtain ⟨M,hM⟩ := hd (2*(R+δ+δ))
  let m := max N M
  obtain ⟨J,hJ⟩ := hv.2 (A m) (R+δ+δ)
  refine ⟨max J N,fun i hi => ?_⟩
  apply pass h (hN i ((le_max_right _ _).trans hi) m (le_max_left _ _))
  rw [prod_swap]
  exact toward h _ _ (hM m (le_max_right _ _)) (hJ i ((le_max_left _ _).trans hi))

lemma upper (hδ : 0 ≤ δ) (h : HyperbolicAt p δ) (hn : ¬ ExactlyOne Γ p) :
    ∃ (a b : Γ) (C : ℝ), 0 ≤ C ∧
      ∀ g : Γ, gap p g ≤ C ∨ gap p (g * a) ≤ C ∨ gap p (g * b) ≤ C := by
  by_contra! hbad
  apply hn
  apply unique_fixed hδ h
  · intro a b R
    let C := max R 0 + 2*δ + 2*dist p (a • p) + 2*dist p (b • p)
    obtain ⟨g,hg,h1,h2⟩ := hbad a⁻¹ b⁻¹ C (by unfold C; positivity)
    have hg' := hg.trans_le (gap_le_turn h g)
    have h1' := h1.trans_le (gap_le_turn h (g * a⁻¹))
    have h2' := h2.trans_le (gap_le_turn h (g * b⁻¹))
    have ha : 0 ≤ dist p (a • p) := dist_nonneg
    have hb : 0 ≤ dist p (b • p) := dist_nonneg
    have hR := le_max_left R 0
    unfold C at hg' h1' h2'
    refine ⟨g⁻¹ • p, shift_overlap h g a ?_ ?_, shift_overlap h g b ?_ ?_⟩ <;> linarith
  · intro R
    obtain ⟨g,hg,_⟩ := hbad 1 1 (max R 0 + δ) (by positivity)
    exact ⟨g,by linarith [le_max_left R 0,gap_le_turn h g]⟩

lemma gap_conj (p : X) (c u : Γ) :
    dist p ((c*u*c⁻¹) • p) - dist p (u • p) ≤ gap p (c*u*c⁻¹) := by
  have hb : BddBelow (Set.range fun x : X => dist x ((c*u*c⁻¹) • x)) :=
    ⟨0,by rintro _ ⟨x,rfl⟩; exact dist_nonneg⟩
  have hh := ciInf_le hb (c • p)
  have he : (c*u*c⁻¹) • c • p = c • u • p := by simp only [mul_smul, inv_smul_smul]
  rw [he,act_dist] at hh
  exact (sub_le_sub_left hh _).trans (le_abs_self _)

lemma lower (h : ∀ h : Γ, ∃ u : Γ, ∀ R : ℝ, ∃ c : Γ,
    Commute c h ∧ R < dist p ((c*u*c⁻¹) • p)) (a b : Γ) (C : ℝ) :
    ∃ g : Γ, C < gap p (g*a) ∧ C < gap p (g*b) := by
  let h₀ := a⁻¹ * b
  obtain ⟨u,hu⟩ := h h₀
  obtain ⟨c,hc,hbig⟩ := hu (C + dist p (u • p) + dist p ((u*h₀) • p) + dist p (h₀ • p))
  have he : c*u*c⁻¹*h₀ = c*(u*h₀)*c⁻¹ := by
    rw [mul_assoc (c*u), hc.inv_left.eq]
    group
  have hh := dist_triangle p ((c*u*c⁻¹*h₀) • p) ((c*u*c⁻¹) • p)
  rw [dist_comm ((c*u*c⁻¹*h₀) • p) ((c*u*c⁻¹) • p),mul_smul (c*u*c⁻¹) h₀,act_dist,
    ← mul_smul,he] at hh
  have h1 : 0 ≤ dist p (u • p) := dist_nonneg
  have h2 : 0 ≤ dist p ((u*h₀) • p) := dist_nonneg
  have h3 : 0 ≤ dist p (h₀ • p) := dist_nonneg
  refine ⟨c*u*c⁻¹*a⁻¹,?_,?_⟩
  · rw [inv_mul_cancel_right]
    linarith [gap_conj p c u]
  · rw [mul_assoc (c*u*c⁻¹) a⁻¹ b,he]
    linarith [gap_conj p c (u*h₀)]

end OMA.S_mo_339981

open OMA.S_mo_339981

theorem OMA.solution : type_of% @OMA.S_mo_339981.main := by
  intro Γ X _ _ _ _ p δ hδ h hn
  exact ⟨upper hδ h hn,lower⟩
