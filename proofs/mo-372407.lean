import OMAStatements.S_mo_372407

def AllT {H X : Type*} [Group H] (ρ : H →* Equiv.Perm X) : Prop :=
  ∀ n : ℕ, ∃ R : Finset (Fin n → X), ∀ x : Fin n → X, ∃ y ∈ R, ∃ h : H, ∀ j, x j = ρ h (y j)

def transpH {H X Y : Type*} [Group H] (e : X ≃ Y) (ρ : H →* Equiv.Perm X) :
    H →* Equiv.Perm Y where
  toFun h := e.symm.trans ((ρ h).trans e)
  map_one' := by ext y; simp
  map_mul' a b := by ext y; simp

lemma transpH_apply {H X Y : Type*} [Group H] (e : X ≃ Y) (ρ : H →* Equiv.Perm X) (h : H)
    (y : Y) : transpH e ρ h y = e (ρ h (e.symm y)) := rfl

lemma transpH_inj {H X Y : Type*} [Group H] (e : X ≃ Y) (ρ : H →* Equiv.Perm X)
    (hρ : Function.Injective ρ) : Function.Injective (transpH e ρ) := by
  intro a b hab
  apply hρ
  ext x
  have := congrArg (fun f : Equiv.Perm Y => e.symm (f (e x))) hab
  simpa [transpH_apply] using this

def prodHom {A B X Y : Type*} [Group A] [Group B] (ρ1 : A →* Equiv.Perm X)
    (ρ2 : B →* Equiv.Perm Y) : A × B →* Equiv.Perm (X × Y) where
  toFun ab := Equiv.prodCongr (ρ1 ab.1) (ρ2 ab.2)
  map_one' := by ext <;> simp
  map_mul' a b := by ext <;> simp

lemma prodHom_apply {A B X Y : Type*} [Group A] [Group B] (ρ1 : A →* Equiv.Perm X)
    (ρ2 : B →* Equiv.Perm Y) (a : A) (b : B) (u : X × Y) :
    prodHom ρ1 ρ2 (a, b) u = (ρ1 a u.1, ρ2 b u.2) := rfl

lemma prodHom_inj {A B X Y : Type*} [Group A] [Group B] (ρ1 : A →* Equiv.Perm X)
    (ρ2 : B →* Equiv.Perm Y) [Nonempty X] [Nonempty Y] (h1 : Function.Injective ρ1)
    (h2 : Function.Injective ρ2) : Function.Injective (prodHom ρ1 ρ2) := by
  rintro ⟨a, b⟩ ⟨a', b'⟩ hab
  have hx : ∀ u : X × Y, (ρ1 a u.1, ρ2 b u.2) = (ρ1 a' u.1, ρ2 b' u.2) := fun u => by
    simpa [prodHom_apply] using congrArg (fun f : Equiv.Perm (X × Y) => f u) hab
  have e1 : a = a' := by
    apply h1; ext x
    obtain ⟨y⟩ := ‹Nonempty Y›
    exact congrArg Prod.fst (hx (x, y))
  have e2 : b = b' := by
    apply h2; ext y
    obtain ⟨x⟩ := ‹Nonempty X›
    exact congrArg Prod.snd (hx (x, y))
  rw [e1, e2]

lemma allT_prod {A B X Y : Type*} [Group A] [Group B] (ρ1 : A →* Equiv.Perm X)
    (ρ2 : B →* Equiv.Perm Y) (h1 : AllT ρ1) (h2 : AllT ρ2) : AllT (prodHom ρ1 ρ2) := by
  classical
  intro n
  obtain ⟨R1, hR1⟩ := h1 n
  obtain ⟨R2, hR2⟩ := h2 n
  refine ⟨(R1 ×ˢ R2).image (fun p j => (p.1 j, p.2 j)), ?_⟩
  intro x
  obtain ⟨y1, hy1, a, ha⟩ := hR1 (fun j => (x j).1)
  obtain ⟨y2, hy2, b, hb⟩ := hR2 (fun j => (x j).2)
  refine ⟨fun j => (y1 j, y2 j), Finset.mem_image.2 ⟨(y1, y2), Finset.mem_product.2 ⟨hy1, hy2⟩, rfl⟩,
    (a, b), fun j => ?_⟩
  rw [prodHom_apply]
  exact Prod.ext (ha j) (hb j)

lemma allT_of_inj {H X : Type*} [Group H] (ρ : H →* Equiv.Perm X)
    (hρ : ∀ n : ℕ, ∃ R : Finset (Fin n ↪ X), ∀ x : Fin n ↪ X, ∃ y ∈ R, ∃ h : H,
      ∀ j, x j = ρ h (y j)) : AllT ρ := by
  classical
  intro n
  choose R hR using hρ
  refine ⟨Finset.univ.biUnion (fun k : Fin (n+1) =>
    (Finset.univ : Finset (Fin n → Fin (k : ℕ))).biUnion (fun π =>
      (R k).image (fun f : Fin (k : ℕ) ↪ X => (f : Fin (k : ℕ) → X) ∘ π))), ?_⟩
  intro x
  set S : Finset X := Finset.univ.image x with hS
  have hcard : S.card < n + 1 := by
    have h1 : S.card ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_image_le
    simp only [Finset.card_univ, Fintype.card_fin] at h1
    omega
  let e : S ≃ Fin S.card := S.equivFin
  let π : Fin n → Fin S.card := fun j => e ⟨x j, Finset.mem_image_of_mem x (Finset.mem_univ j)⟩
  let f0 : Fin S.card ↪ X := ⟨fun i => (e.symm i).1, by
    intro a b hab
    exact e.symm.injective (Subtype.ext hab)⟩
  have hf0 : ∀ j, f0 (π j) = x j := fun j => by
    show (e.symm (e _)).1 = x j
    rw [Equiv.symm_apply_apply]
  obtain ⟨y, hy, h, hh⟩ := hR S.card f0
  refine ⟨(y : Fin S.card → X) ∘ π, ?_, h, fun j => ?_⟩
  · exact Finset.mem_biUnion.2 ⟨⟨S.card, hcard⟩, Finset.mem_univ _,
      Finset.mem_biUnion.2 ⟨π, Finset.mem_univ _, Finset.mem_image_of_mem (fun f : Fin S.card ↪ X => (f : Fin S.card → X) ∘ π) hy⟩⟩
  · rw [← hf0 j, hh (π j)]
    rfl

lemma oligo_of_allT {H X : Type*} [Group H] (ρ : H →* Equiv.Perm X)
    (hinj : Function.Injective ρ) (hall : AllT ρ) (e : X ≃ ℕ) :
    OMA.S_mo_372407.Oligomorphic H := by
  classical
  refine ⟨transpH e ρ, transpH_inj e ρ hinj, fun n => ?_⟩
  obtain ⟨R, hR⟩ := hall n
  have key : ∀ y : {y // y ∈ R.filter (fun y => Function.Injective (e ∘ y))},
      Function.Injective (e ∘ y.1) := fun y => (Finset.mem_filter.1 y.2).2
  refine ⟨(R.filter (fun y => Function.Injective (e ∘ y))).attach.image
    (fun y => (⟨e ∘ y.1, key y⟩ : Fin n ↪ ℕ)), ?_⟩
  intro x
  obtain ⟨y, hy, h, hh⟩ := hR (fun j => e.symm (x j))
  have hyi : Function.Injective (e ∘ y) := by
    intro a b hab
    have hab' : y a = y b := e.injective hab
    have : e.symm (x a) = e.symm (x b) := by rw [hh a, hh b, hab']
    exact x.injective (e.symm.injective this)
  refine ⟨⟨e ∘ y, hyi⟩, Finset.mem_image.2 ⟨⟨y, Finset.mem_filter.2 ⟨hy, hyi⟩⟩,
    Finset.mem_attach _ _, rfl⟩, h, fun j => ?_⟩
  have := hh j
  rw [transpH_apply]
  simp only [Function.comp, Function.Embedding.coeFn_mk, Equiv.symm_apply_apply]
  rw [← this]
  simp

lemma finite_allT {H X : Type*} [Group H] [Finite X] (ρ : H →* Equiv.Perm X) : AllT ρ := by
  classical
  have := Fintype.ofFinite X
  intro n
  exact ⟨Finset.univ, fun x => ⟨x, Finset.mem_univ _, 1, fun j => by simp⟩⟩

lemma kernel_data (K : Type*) [Group K] [Countable K]
    (hK : Finite K ∨ OMA.S_mo_372407.Oligomorphic K) :
    ∃ (X : Type) (ρ : K →* Equiv.Perm X),
      Nonempty X ∧ Countable X ∧ Function.Injective ρ ∧ AllT ρ := by
  rcases hK with hK | ⟨ρ, hρ, hall⟩
  · have := Fintype.ofFinite K
    let ρ0 : K →* Equiv.Perm K := MulAction.toPermHom K K
    have h0 : Function.Injective ρ0 := by
      intro a b hab
      have := congrArg (fun f : Equiv.Perm K => f 1) hab
      simpa [ρ0] using this
    refine ⟨Fin (Fintype.card K), transpH (Fintype.equivFin K) ρ0,
      ⟨⟨0, Fintype.card_pos⟩⟩, inferInstance, transpH_inj _ _ h0, ?_⟩
    exact finite_allT _
  · exact ⟨ℕ, ρ, ⟨0⟩, inferInstance, hρ, allT_of_inj ρ hall⟩

theorem OMA.solution : type_of% @OMA.S_mo_372407.main := by
  intro K G Q _ _ _ _ _ _ i p hi hp hrange hQ hK ⟨s, hs, hcomm⟩
  obtain ⟨X, ρK, hXne, hXc, hKinj, hKall⟩ := kernel_data K hK
  obtain ⟨ρQ, hQinj, hQall⟩ := hQ
  have hQall' := allT_of_inj ρQ hQall
  let φ : K × Q →* G := MonoidHom.noncommCoprod i s hcomm
  have hφ : ∀ k q, φ (k, q) = i k * s q := fun k q => by simp [φ]
  have hbij : Function.Bijective φ := by
    constructor
    · rw [← MonoidHom.ker_eq_bot_iff, eq_bot_iff]
      rintro ⟨k, q⟩ hk
      rw [MonoidHom.mem_ker, hφ] at hk
      have h1 : p (i k) = 1 := by
        have : i k ∈ p.ker := hrange ▸ ⟨k, rfl⟩
        exact this
      have hq : q = 1 := by
        have := congrArg p hk
        rw [map_mul, h1, one_mul, ← MonoidHom.comp_apply p s q, hs] at this
        simpa using this
      subst hq
      rw [map_one, mul_one] at hk
      have := hi (hk.trans (map_one i).symm)
      subst this
      rfl
    · intro g
      have hmem : g * (s (p g))⁻¹ ∈ p.ker := by
        rw [MonoidHom.mem_ker, map_mul, map_inv, ← MonoidHom.comp_apply p s, hs]
        simp
      rw [← hrange] at hmem
      obtain ⟨k, hk⟩ := hmem
      exact ⟨(k, p g), by rw [hφ, hk]; simp⟩
  let ψ : K × Q ≃* G := MulEquiv.ofBijective φ hbij
  let ρP := prodHom ρK ρQ
  have : Nonempty ℕ := ⟨0⟩
  have hPinj : Function.Injective ρP := prodHom_inj ρK ρQ hKinj hQinj
  have hPall : AllT ρP := allT_prod ρK ρQ hKall hQall'
  have : Infinite (X × ℕ) := by
    obtain ⟨x0⟩ := hXne
    exact Infinite.of_injective (fun n : ℕ => (x0, n)) (fun a b hab => (Prod.mk.inj hab).2)
  have : Countable (X × ℕ) := by infer_instance
  obtain ⟨e⟩ := nonempty_equiv_of_countable (α := X × ℕ) (β := ℕ)
  refine oligo_of_allT (ρP.comp ψ.symm.toMonoidHom) ?_ ?_ e
  · exact hPinj.comp ψ.symm.injective
  · intro n
    obtain ⟨R, hR⟩ := hPall n
    refine ⟨R, fun x => ?_⟩
    obtain ⟨y, hy, a, ha⟩ := hR x
    exact ⟨y, hy, ψ a, fun j => by simpa using ha j⟩
