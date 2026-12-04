import OMAStatements.S_arxiv_2104_02766

namespace OMA.S_arxiv_2104_02766

variable {V E P G X : Type} [Group G] [Group X] [MulDistribMulAction G X]

lemma gaugeHolonomy (D : CellPaths V E P) (g : V → G) (c : (E → G) × (P → X))
    {u v : V} (w : Walk D.src D.dst u v) :
    holonomy (gaugeTransform D g c).1 w = g u * holonomy c.1 w * (g v)⁻¹ := by
  induction w with
  | nil v => simp [holonomy]
  | forward e w ih =>
    simp only [holonomy]
    rw [ih]
    simp only [gaugeTransform]
    group
  | backward e w ih =>
    simp only [holonomy]
    rw [ih]
    simp only [gaugeTransform]
    group

lemma gaugeTransport (a b h : G) (x : X) :
    (a * h * b⁻¹)⁻¹ • (a • x) = b • (h⁻¹ • x) := by
  calc
    (a * h * b⁻¹)⁻¹ • (a • x) = ((a * h * b⁻¹)⁻¹ * a) • x :=
      (mul_smul _ _ _).symm
    _ = (b * h⁻¹) • x := by rw [show (a * h * b⁻¹)⁻¹ * a = b * h⁻¹ by group]
    _ = b • (h⁻¹ • x) := mul_smul _ _ _

lemma gaugeFullyFlat (D : CellPaths V E P) (g : V → G) (c : (E → G) × (P → X))
    (hc : FullyFlat D c) : FullyFlat D (gaugeTransform D g c) := by
  constructor
  · intro p
    rw [gaugeHolonomy, hc.1 p]
    simp
  · intro e
    rw [gaugeHolonomy, gaugeHolonomy]
    simpa only [gaugeTransform, gaugeTransport] using
      congrArg (fun x : X => g (D.src e) • x) (hc.2 e)

end OMA.S_arxiv_2104_02766

open OMA.S_arxiv_2104_02766

theorem OMA.solution : type_of% @OMA.S_arxiv_2104_02766.main := by
  intro V E P G X _ _ _ _ _ _ _ _ D
  let action : MulAction (V → G) {c : (E → G) × (P → X) // FullyFlat D c} :=
    { smul := fun g c => ⟨gaugeTransform D g c.val, gaugeFullyFlat D g c.val c.property⟩
      one_smul := by
        intro c
        apply Subtype.ext
        change gaugeTransform D (1 : V → G) c.val = c.val
        apply Prod.ext
        · funext e
          simp [gaugeTransform]
        · funext p
          simp [gaugeTransform]
      mul_smul := by
        intro g h c
        apply Subtype.ext
        change gaugeTransform D (g * h) c.val = gaugeTransform D g (gaugeTransform D h c.val)
        apply Prod.ext
        · funext e
          simp only [gaugeTransform, Pi.mul_apply]
          group
        · funext p
          simp [gaugeTransform, Pi.mul_apply, mul_smul] }
  exact ⟨action, fun _ _ => rfl⟩
