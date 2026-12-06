import OMAStatements.S_mo_171573

open OMA.S_mo_171573

namespace OMA.P171573

universe u
variable {k : Type u} [Field k]

-- Translation by `a`, as an algebra endomorphism of the function algebra.
def shiftAlg (a : ℤ) : (ℤ → k) →ₐ[k] (ℤ → k) where
  toFun g := fun n => g (n + a)
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl

-- Reflection `n ↦ -n`, as a linear endomorphism of the function space.
def reflLin : (ℤ → k) →ₗ[k] (ℤ → k) where
  toFun g := fun n => g (-n)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

-- Sums: use the join of the two translation-stable spaces.
theorem shiftFinite_add {f g : ℤ → k} (hf : ShiftFinite k f) (hg : ShiftFinite k g) :
    ShiftFinite k (f + g) := by
  obtain ⟨W₁, h₁, hf₁, hs₁⟩ := hf
  obtain ⟨W₂, h₂, hg₂, hs₂⟩ := hg
  refine ⟨W₁ ⊔ W₂, inferInstance, Submodule.add_mem_sup hf₁ hg₂, ?_⟩
  intro g hg a
  obtain ⟨x, hx, y, hy, rfl⟩ := Submodule.mem_sup.1 hg
  exact Submodule.add_mem_sup (hs₁ x hx a) (hs₂ y hy a)

-- Products: use the span of pairwise products, stable since translation is multiplicative.
theorem shiftFinite_mul {f g : ℤ → k} (hf : ShiftFinite k f) (hg : ShiftFinite k g) :
    ShiftFinite k (f * g) := by
  obtain ⟨W₁, h₁, hf₁, hs₁⟩ := hf
  obtain ⟨W₂, h₂, hg₂, hs₂⟩ := hg
  refine ⟨W₁ * W₂, ?_, Submodule.mul_mem_mul hf₁ hg₂, ?_⟩
  · have e₁ : W₁.FG := Module.Finite.iff_fg.1 h₁
    have e₂ : W₂.FG := Module.Finite.iff_fg.1 h₂
    exact Module.Finite.iff_fg.2 (e₁.mul e₂)
  · intro g hg a
    have key : (W₁ * W₂).map (shiftAlg a).toLinearMap ≤ W₁ * W₂ := by
      rw [Submodule.map_mul]
      refine Submodule.mul_le.2 ?_
      rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
      exact Submodule.mul_mem_mul (hs₁ x hx a) (hs₂ y hy a)
    exact key (Submodule.mem_map_of_mem hg)

-- Constants: the line spanned by the constant function one.
theorem shiftFinite_const (c : k) : ShiftFinite k (algebraMap k (ℤ → k) c) := by
  refine ⟨Submodule.span k {1}, inferInstance, ?_, ?_⟩
  · rw [Submodule.mem_span_singleton]
    exact ⟨c, by ext n; simp⟩
  · intro g hg a
    rw [Submodule.mem_span_singleton] at hg ⊢
    obtain ⟨c, rfl⟩ := hg
    exact ⟨c, rfl⟩

-- Reflection: the reflected space is stable, translating by the opposite amount.
theorem shiftFinite_neg {f : ℤ → k} (hf : ShiftFinite k f) :
    ShiftFinite k (fun n => f (-n)) := by
  obtain ⟨W, hW, hfW, hs⟩ := hf
  refine ⟨W.map reflLin, inferInstance, ⟨f, hfW, rfl⟩, ?_⟩
  rintro _ ⟨h, hh, rfl⟩ a
  refine ⟨fun n => h (n + (-a)), hs h hh (-a), ?_⟩
  funext n
  simp only [reflLin, LinearMap.coe_mk, AddHom.coe_mk]
  congr 1
  ring

-- Matrix coefficients are translation finite: take all coefficients `n ↦ l (r n w)`.
theorem repFun_shiftFinite {f : ℤ → k} (hf : RepFun k f) : ShiftFinite k f := by
  obtain ⟨V, _, _, _, r, v, l, h0, hadd, hfl⟩ := hf
  let φ : V →ₗ[k] (ℤ → k) := LinearMap.pi (fun n => l.comp (r n))
  refine ⟨LinearMap.range φ, inferInstance, ⟨v, funext fun n => (hfl n).symm⟩, ?_⟩
  rintro _ ⟨w, rfl⟩ a
  refine ⟨r a w, ?_⟩
  funext n
  simp [φ, hadd]

-- Translation finite functions are matrix coefficients: act by translation on the stable
-- space and evaluate at zero.
theorem shiftFinite_repFun {f : ℤ → k} (hf : ShiftFinite k f) : RepFun k f := by
  obtain ⟨W, hW, hfW, hs⟩ := hf
  refine ⟨W, inferInstance, inferInstance, hW,
    fun a => ((shiftAlg a).toLinearMap).restrict (fun g hg => hs g hg a), ⟨f, hfW⟩,
    (LinearMap.proj 0).comp W.subtype, ?_, ?_, ?_⟩
  · ext g n
    show (g : ℤ → k) (n + 0) = (g : ℤ → k) n
    rw [add_zero]
  · intro a b
    ext g n
    show (g : ℤ → k) (n + (a + b)) = (g : ℤ → k) (n + a + b)
    rw [add_assoc]
  · intro n
    show f n = f (0 + n)
    rw [zero_add]

-- Comultiplication: expand `r b v` in a basis `e_i`, giving
-- `f (a + b) = ∑ i, l (r a e_i) * e_i^* (r b v)`.
theorem repFun_comul {f : ℤ → k} (hf : RepFun k f) :
    ∃ (d : ℕ) (p q : Fin d → ℤ → k), (∀ i, RepFun k (p i) ∧ RepFun k (q i)) ∧
      ∀ a b, f (a + b) = ∑ i, p i a * q i b := by
  obtain ⟨V, i₁, i₂, i₃, r, v, l, h0, hadd, hfl⟩ := hf
  let B := Module.finBasis k V
  refine ⟨Module.finrank k V, fun i a => l (r a (B i)), fun i b => B.coord i (r b v), ?_, ?_⟩
  · intro i
    exact ⟨⟨V, i₁, i₂, i₃, r, B i, l, h0, hadd, fun _ => rfl⟩,
      ⟨V, i₁, i₂, i₃, r, v, B.coord i, h0, hadd, fun _ => rfl⟩⟩
  · intro a b
    rw [hfl, hadd, LinearMap.comp_apply]
    have key := congrArg (fun w => l (r a w)) (B.sum_repr (r b v))
    simp only [map_sum, map_smul, smul_eq_mul] at key
    rw [← key]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [mul_comm]

end OMA.P171573

open OMA.P171573

theorem OMA.solution : type_of% @OMA.S_mo_171573.main := by
  intro k _
  have hiff : ∀ f : ℤ → k, RepFun k f ↔ ShiftFinite k f :=
    fun f => ⟨repFun_shiftFinite, shiftFinite_repFun⟩
  refine ⟨hiff, ⟨{ carrier := {f | RepFun k f}
                   mul_mem' := ?_
                   add_mem' := ?_
                   algebraMap_mem' := ?_ }, fun f => Iff.rfl⟩, ?_, fun f => repFun_comul⟩
  · intro f g hf hg
    exact (hiff _).2 (shiftFinite_mul ((hiff _).1 hf) ((hiff _).1 hg))
  · intro f g hf hg
    exact (hiff _).2 (shiftFinite_add ((hiff _).1 hf) ((hiff _).1 hg))
  · intro c
    exact (hiff _).2 (shiftFinite_const c)
  · intro f hf
    exact (hiff _).2 (shiftFinite_neg ((hiff _).1 hf))
