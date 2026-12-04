import OMAStatements.S_mo_374486

namespace OMA.S_mo_374486.Solution

variable {K V E : Type} [Field K]
variable {s t : E → V} {A : Set V} {B : Set E}

theorem walk_constant {f : V → Bool} (hf : ∀ e ∈ B, f (s e) = f (t e))
    {u v : V} (p : Walk s t B u v) : f u = f v := by
  induction p with
  | nil => rfl
  | fwd e he p ih => exact ih.trans (hf e he)
  | rev e he p ih => exact ih.trans (hf e he).symm

theorem indecomposable_iff_root :
    Indecomposable s t A B ↔ ∃ r : A, ∀ v : A, Nonempty (Walk s t B r v) := by
  classical
  constructor
  · rintro ⟨⟨r, hr⟩, h⟩
    let f (v : V) : Bool := if Nonempty (Walk s t B r v) then true else false
    have hf : ∀ e ∈ B, f (s e) = f (t e) := by
      intro e he
      have heq : Nonempty (Walk s t B r (s e)) ↔ Nonempty (Walk s t B r (t e)) :=
        ⟨fun ⟨q⟩ => ⟨.fwd e he q⟩, fun ⟨q⟩ => ⟨.rev e he q⟩⟩
      simp only [f, heq]
    refine ⟨⟨r, hr⟩, fun v => ?_⟩
    have hfr : f r = true := if_pos ⟨.nil r⟩
    have hfv : f (v : V) = true := (h f hf r hr v v.property).symm.trans hfr
    by_contra hn
    simp [f, hn] at hfv
  · rintro ⟨r, p⟩
    refine ⟨⟨r, r.property⟩, ?_⟩
    intro f hf u hu v hv
    obtain ⟨pu⟩ := p ⟨u, hu⟩
    obtain ⟨pv⟩ := p ⟨v, hv⟩
    exact (walk_constant hf pu).symm.trans (walk_constant hf pv)

theorem transport_ne_zero {w : E → K} (hw : ∀ e, w e ≠ 0 ↔ e ∈ B)
    {u v : V} (p : Walk s t B u v) : transport w p ≠ 0 := by
  induction p with
  | nil => exact one_ne_zero
  | fwd e he p ih => exact mul_ne_zero ih ((hw e).mpr he)
  | rev e he p ih => exact mul_ne_zero ih (inv_ne_zero ((hw e).mpr he))

variable {w z : E → K} {g : V → K}

theorem path_gauge (hg : ∀ v, g v ≠ 0)
    (hz : ∀ e, z e = g (t e) * w e / g (s e))
    {u v : V} (p : Path s t u v) :
    pathWeight z p = g v * pathWeight w p / g u := by
  induction p with
  | nil => simp [pathWeight, hg u]
  | snoc e p ih =>
    rw [pathWeight, pathWeight, ih, hz e]
    field_simp [hg (s e), hg u]

theorem walk_gauge (hw : ∀ e, w e ≠ 0 ↔ e ∈ B) (hg : ∀ v, g v ≠ 0)
    (hz : ∀ e, z e = g (t e) * w e / g (s e))
    {u v : V} (p : Walk s t B u v) :
    transport z p = g v * transport w p / g u := by
  induction p with
  | nil => simp [transport, hg u]
  | fwd e he p ih =>
    rw [transport, transport, ih, hz e]
    field_simp [hg (s e), hg u]
  | rev e he p ih =>
    rw [transport, transport, ih, hz e]
    field_simp [hg (s e), hg (t e), hg u, (hw e).mpr he]

theorem valid_gauge {R : ∀ u v : V, Set (Path s t u v →₀ K)}
    (hw : Valid s t A B R w) (hg : ∀ v, g v ≠ 0)
    (hz : ∀ e, z e = g (t e) * w e / g (s e)) : Valid s t A B R z := by
  refine ⟨?_, hw.2.1, ?_⟩
  · intro e
    rw [hz e, div_ne_zero_iff, mul_ne_zero_iff]
    simp [hg, hw.1 e]
  · intro u hu v rel hrel
    calc
      rel.sum (fun p c => c * pathWeight z p) =
          (rel.sum (fun p c => c * pathWeight w p)) * (g v / g u) := by
        unfold Finsupp.sum
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro p _
        change rel p * pathWeight z p = (rel p * pathWeight w p) * (g v / g u)
        rw [path_gauge hg hz p]
        ring
      _ = 0 := by rw [hw.2.2 u hu v rel hrel, zero_mul]

theorem unique_normalization {R : ∀ u v : V, Set (Path s t u v →₀ K)}
    (hw : Valid s t A B R w) (r : A) (p : ∀ v : A, Walk s t B r v)
    (hp : p r = .nil (r : V)) :
    ∃! z : E → K, Valid s t A B R z ∧ Isomorphic s t w z ∧
      ∀ v : A, transport z (p v) = 1 := by
  classical
  let g (v : V) : K := if hv : v ∈ A then (transport w (p ⟨v, hv⟩))⁻¹ else 1
  have gon (v : A) : g (v : V) = (transport w (p v))⁻¹ := by
    simp [g, v.property]
  have hg (v : V) : g v ≠ 0 := by
    by_cases hv : v ∈ A
    · rw [gon ⟨v, hv⟩]
      exact inv_ne_zero (transport_ne_zero hw.1 (p ⟨v, hv⟩))
    · simp [g, hv]
  have gr : g (r : V) = 1 := by simp [gon, hp, transport]
  let z (e : E) : K := g (t e) * w e / g (s e)
  have hz (e : E) : z e = g (t e) * w e / g (s e) := rfl
  refine ⟨z, ⟨valid_gauge hw hg hz, ⟨g, hg, hz⟩, ?_⟩, ?_⟩
  · intro v
    rw [walk_gauge hw.1 hg hz, gon, gr, div_one]
    exact inv_mul_cancel₀ (transport_ne_zero hw.1 (p v))
  · intro y hy
    obtain ⟨h, hh, hyGauge⟩ := hy.2.1
    have hon (v : A) : h (v : V) = h (r : V) * g (v : V) := by
      have hnorm := hy.2.2 v
      rw [walk_gauge hw.1 hh hyGauge] at hnorm
      have hmul := (div_eq_iff (hh (r : V))).mp hnorm
      rw [one_mul] at hmul
      rw [gon, ← hmul, mul_assoc, mul_inv_cancel₀ (transport_ne_zero hw.1 (p v)), mul_one]
    funext e
    by_cases he : e ∈ B
    · obtain ⟨hs, ht⟩ := hw.2.1 e he
      rw [hyGauge e, hz e, hon ⟨s e, hs⟩, hon ⟨t e, ht⟩]
      field_simp [hh (r : V), hg (s e)]
    · have hw0 : w e = 0 := by
        by_contra hne
        exact he ((hw.1 e).mp hne)
      simp [hyGauge, hz, hw0]

end OMA.S_mo_374486.Solution

open OMA.S_mo_374486.Solution

theorem OMA.solution : type_of% @OMA.S_mo_374486.main := by
  intro K V E inst s t A B R w hw
  exact ⟨indecomposable_iff_root, fun r p hp => unique_normalization hw r p hp⟩
