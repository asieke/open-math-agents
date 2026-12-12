import OMAStatements.S_mo_237919

/-!
Use two indeterminates u,v. Put F = ℂ(u), and work in an algebraic
closure of F(v). The rational functions v/(v-a), a in F, are linearly
independent over F. On the line for a = 0 prescribe the original
exponential. Other lines permit independent prescriptions because the
multiplicative group is divisible. Reserve a whole family for surjectivity.
The construction actually allows simultaneous formulas for any countable
list of pairs of functions on the original complex numbers.
-/

open OMA.S_mo_237919
namespace ExpExtension
noncomputable section
open Cardinal
open scoped Polynomial

variable {F T : Type} [Field F] [Field T] [Algebra F T]

private lemma x_ne {k : Type} [Field k] (a : k) :
    (RatFunc.X : RatFunc k) ≠ algebraMap k (RatFunc k) a := by
  intro h
  apply RatFunc.transcendental_X (K := k)
  rw [h]
  exact isAlgebraic_algebraMap _

private lemma rat_size (k : Type) [Field k] [Infinite k] : #(RatFunc k) ≤ #k := by
  let f (p : k[X] × k[X]) :=
    algebraMap k[X] (RatFunc k) p.1 / algebraMap k[X] (RatFunc k) p.2
  have h : Function.Surjective f := fun x => ⟨(x.num, x.denom), x.num_div_denom⟩
  refine (Cardinal.mk_le_of_surjective h).trans ?_
  have hp : #k[X] ≤ #k := Polynomial.cardinalMk_le_max.trans
    (max_le le_rfl (Cardinal.aleph0_le_mk k))
  rw [Cardinal.mk_prod, Cardinal.lift_id,
    Cardinal.mul_eq_self (Cardinal.aleph0_le_mk _)]
  exact hp

private lemma enough (ht : #T ≤ #ℂ) :
    ∃ q : ℂ → (AlgebraicClosure T)ˣ, Function.Surjective q := by
  have h : #(AlgebraicClosure T)ˣ ≤ #ℂ := calc
    _ ≤ #(AlgebraicClosure T) := Cardinal.mk_le_of_injective Units.val_injective
    _ ≤ max #T ℵ₀ := Algebra.IsAlgebraic.cardinalMk_le_max T _
    _ ≤ #ℂ := max_le ht (Cardinal.aleph0_le_mk _)
  obtain ⟨e⟩ := (Cardinal.le_def _ _).mp h
  exact ⟨_, Function.invFun_surjective e.injective⟩

private def pole (v₀ : T) (a : F) : T := v₀ / (v₀ - (algebraMap F T) a)

private lemma coords {v₀ : T} (hv : Transcendental F v₀) (hne : v₀ ≠ 0) :
    ∃ P : T →ₗ[F] (F →₀ F), ∀ (a x : F), P (x • pole v₀ a) = Finsupp.single a x := by
  have hl : LinearIndependent F (pole (F := F) v₀) := by
    have hinj : Function.Injective (LinearMap.mulLeft F v₀) :=
      fun _ _ h => mul_left_cancel₀ hne h
    have hw := hv.linearIndependent_sub_inv.map'
      (LinearMap.mulLeft F v₀) (LinearMap.ker_eq_bot.mpr hinj)
    unfold pole
    simpa only [Function.comp_def, LinearMap.mulLeft_apply, div_eq_mul_inv] using hw
  let M := Finsupp.linearCombination F (pole (F := F) v₀)
  obtain ⟨P, hP⟩ := M.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hl)
  refine ⟨P, fun a x => ?_⟩
  rw [← Finsupp.linearCombination_single F (v := pole (F := F) v₀) x a]
  exact DFunLike.congr_fun hP (Finsupp.single a x)

variable {K : Type} [Field K]

private lemma divisible [IsAlgClosed K] : Nonempty (DivisibleBy (Additive Kˣ) ℤ) := by
  let : DivisibleBy (Additive Kˣ) ℕ :=
    divisibleByOfSMulRightSurj _ _ (by
      intro n hn a
      obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq (a.toMul.val) (Nat.pos_of_ne_zero hn)
      have hz0 : z ≠ 0 := by
        intro he
        rw [he, zero_pow hn] at hz
        exact a.toMul.ne_zero hz.symm
      refine ⟨Additive.ofMul (Units.mk0 z hz0), ?_⟩
      apply Additive.toMul.injective
      apply Units.ext
      change (↑((Units.mk0 z hz0) ^ n) : K) = _
      rw [Units.val_pow_eq_pow_val]
      exact hz)
  exact ⟨AddGroup.divisibleByIntOfDivisibleByNat _⟩

private def complexExp (i : ℂ →+* K) : ℂ →+ Additive Kˣ where
  toFun z := Additive.ofMul (Units.mk0 (i (Complex.exp z))
    ((map_ne_zero i).mpr (Complex.exp_ne_zero _)))
  map_zero' := by
    apply Additive.toMul.injective
    apply Units.ext
    change i (Complex.exp 0) = 1
    simp
  map_add' z w := by
    apply Additive.toMul.injective
    apply Units.ext
    change i (Complex.exp (z+w)) = i (Complex.exp z) * i (Complex.exp w)
    simp [Complex.exp_add]

private def valE (H : K →+ Additive Kˣ) (x : K) : K := (H x).toMul.val

private lemma exp_add (H : K →+ Additive Kˣ) (x y : K) :
    valE H (x+y) = valE H x * valE H y := by
  unfold valE
  rw [map_add]
  rfl

private lemma assign [IsAlgClosed K] [CharZero F] {v₀ : T}
    (hv : Transcendental F v₀) (hne : v₀ ≠ 0)
    (i₀ : ℂ →+* F) (j : T →+* K) (i : ℂ →+* K)
    (hi : ∀ z, j ((algebraMap F T) (i₀ z)) = i z) (d : F → Kˣ) :
    ∃ H : K →+ Additive Kˣ, (∀ z, valE H (i z) = i (Complex.exp z)) ∧
      ∀ a : F, a ≠ 0 → valE H (j (pole v₀ a)) = d a := by
  classical
  obtain ⟨divK⟩ := divisible (K := K)
  let : DivisibleBy (Additive Kˣ) ℤ := divK
  have baer := Module.Baer.of_divisible (Additive Kˣ)
  obtain ⟨base, hbase⟩ := baer.extension_property_addMonoidHom
    i₀.toAddMonoidHom i₀.injective (complexExp i)
  choose b hb using (fun a : F => baer.extension_property_addMonoidHom
    (Int.castAddHom F) Int.cast_injective (zmultiplesHom _ (Additive.ofMul (d a))))
  let g (a : F) := if a = 0 then base else b a
  obtain ⟨P, hP⟩ := coords hv hne
  let h := (Finsupp.liftAddHom g).comp P.toAddMonoidHom
  obtain ⟨H, hH⟩ := baer.extension_property_addMonoidHom j.toAddMonoidHom j.injective h
  have he (a x : F) : H (j (x • pole v₀ a)) = g a x := by
    change (H.comp j.toAddMonoidHom) _ = _
    rw [hH]
    change Finsupp.liftAddHom g (P _) = _
    rw [hP, Finsupp.liftAddHom_apply_single]
  refine ⟨H, fun z => ?_, fun a ha => ?_⟩
  · have ht := he 0 (i₀ z)
    have h0 : pole v₀ (0 : F) = 1 := by
      simp [pole, div_self hne]
    have ht' : H (i z) = complexExp i z := by
      rw [h0, Algebra.smul_def, mul_one, hi] at ht
      rw [ht]
      simpa only [g, if_pos rfl] using! DFunLike.congr_fun hbase z
    unfold valE
    rw [ht']
    rfl
  · have ht := he a 1
    rw [one_smul, show g a = b a from if_neg ha] at ht
    have ht' : b a 1 = Additive.ofMul (d a) := by
      simpa using DFunLike.congr_fun (hb a) (1:ℤ)
    unfold valE
    rw [ht, ht']
    rfl

private def tag (i : ℂ →+* K) (u : K) (p : ℕ × ℂ) :=
  i (p.1 + (1 : ℂ)) * u + i p.2

private lemma tag_inj {i : ℂ →+* K} {u : K} (hu : ∀ z, u ≠ i z) :
    Function.Injective (tag i u) := by
  rintro ⟨m, z⟩ ⟨n, y⟩ h
  change i (m + (1:ℂ)) * u + i z = i (n + (1:ℂ)) * u + i y at h
  by_cases hm : m = n
  · subst m
    exact Prod.ext rfl (i.injective (add_left_cancel h))
  apply False.elim
  apply hu ((y-z) / ((m+(1:ℂ))-(n+1)))
  rw [map_div₀, map_sub, map_sub]
  have hn : i (m + (1:ℂ)) - i (n+1) ≠ 0 := by
    apply sub_ne_zero.mpr
    exact i.injective.ne (fun hh => hm (Nat.cast_injective (add_right_cancel hh)))
  apply (eq_div_iff hn).mpr
  linear_combination h

private lemma tag_nc {i : ℂ →+* K} {u : K} (hu : ∀ z, u ≠ i z)
    (p : ℕ × ℂ) (w : ℂ) : tag i u p ≠ i w := by
  rintro h
  apply hu ((w - p.2) / (p.1 + (1:ℂ)))
  rw [map_div₀, map_sub]
  have hn : (p.1 : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero p.1
  apply (eq_div_iff ((map_ne_zero i).mpr hn)).mpr
  unfold tag at h
  linear_combination h

private lemma tag_ne {i : ℂ →+* K} {u : K} (hu : ∀ z, u ≠ i z)
    (p : ℕ × ℂ) : tag i u p ≠ 0 := by
  simpa using tag_nc hu p 0

private def arg (i : ℂ →+* K) (u v : K) (p : ℕ × ℂ) := v / (v - tag i u p)

private lemma prescribe [IsAlgClosed K] [CharZero F] {v₀ : T}
    (hv : Transcendental F v₀) (hne : v₀ ≠ 0)
    {i₀ : ℂ →+* F} {u₀ : F} (hu : ∀ z, u₀ ≠ i₀ z) (j : T →+* K)
    (d : ℕ × ℂ → Kˣ) :
    let k := j.comp (algebraMap F T)
    let i := k.comp i₀
    let u := k u₀
    let v := j v₀
    ∃ H : K →+ Additive Kˣ, (∀ z, valE H (i z) = i (Complex.exp z)) ∧
      (∀ p, v - tag i u p ≠ 0) ∧ ∀ p, valE H (arg i u v p) = d p := by
  classical
  intro k i u v
  let D : F → Kˣ := Function.extend (tag i₀ u₀) d (fun _ => 1)
  obtain ⟨H, hH, hD⟩ := assign hv hne i₀ j i (fun _ => rfl) D
  have ht (p) : tag i u p = j ((algebraMap F T) (tag i₀ u₀ p)) := by
    simp [tag, i, u, k]
  refine ⟨H, hH, fun p => ?_, fun p => ?_⟩
  · rw [ht]
    apply sub_ne_zero.mpr
    intro h
    have he : v₀ = (algebraMap F T) (tag i₀ u₀ p) := j.injective h
    exact hv (he.symm ▸ isAlgebraic_algebraMap (R := F) _)
  · have he : arg i u v p = j (pole v₀ (tag i₀ u₀ p)) := by
      rw [arg, ht, pole, map_div₀, map_sub]
    rw [he, hD _ (tag_ne hu _)]
    exact congrArg Units.val ((tag_inj hu).extend_apply d _ p)

private def odd (p : ℕ × ℂ) := (2*p.1+1, p.2)
private def even (p : ℕ × ℂ) := (2*p.1+2, p.2)

private lemma data_table {i : ℂ →+* K} {u : K} (hu : ∀ z, u ≠ i z)
    (q : ℂ → Kˣ) (f g : ℕ × ℂ → ℂ) :
    ∃ d : ℕ × ℂ → Kˣ, (∀ z, d (0,z) = q z) ∧
      (∀ p, (d (odd p) : K) = u + i (f p)) ∧
      (∀ p, (d (even p) : K) = tag i u (odd p) / i (Complex.exp (g p))) := by
  let a (p : ℕ × ℂ) := Units.mk0 (u + i (f p)) (by
    intro he
    exact hu (-(f p)) (by rw [map_neg]; linear_combination he))
  let b (p : ℕ × ℂ) := Units.mk0 (tag i u (odd p) / i (Complex.exp (g p)))
    (div_ne_zero (tag_ne hu _) ((map_ne_zero _).mpr (Complex.exp_ne_zero _)))
  let d (p : ℕ × ℂ) := if p.1 = 0 then q p.2 else if p.1 % 2 = 1 then
    a ((p.1-1)/2, p.2) else b ((p.1-2)/2, p.2)
  refine ⟨d, fun z => by simp [d], ?_, ?_⟩
  · rintro ⟨n,z⟩
    dsimp [d, odd]
    rw [if_pos (by omega), show 2*n/2 = n by omega]
    rfl
  · rintro ⟨n,z⟩
    dsimp [d, even]
    rw [if_neg (by omega), show (2*n+2-2)/2 = n by omega]
    rfl

/-- Extend the chosen right inverse from disjoint families of inputs. -/
private lemma fill_log {i : ℂ →+* K} {E : K → K}
    (he : ∀ z, E (i z) = i (Complex.exp z)) (hs : ∀ x, x ≠ 0 → ∃ t, E t = x)
    {r t : ℕ × ℂ → K} (hr : Function.Injective r) (hd : ∀ p z, r p ≠ i z)
    (ht : ∀ p, E (t p) = r p) :
    ∃ L : K → K, (∀ x, x ≠ 0 → E (L x) = x) ∧
      (∀ z, L (i z) = i (Complex.log z)) ∧ ∀ p, L (r p) = t p := by
  classical
  let L (x : K) := if h : ∃ z, i z = x then i (Complex.log h.choose)
    else if k : ∃ p, r p = x then t k.choose else Function.invFun E x
  have hi (z) : L (i z) = i (Complex.log z) := by
    have h : ∃ y, i y = i z := ⟨z, rfl⟩
    unfold L
    rw [dif_pos h, i.injective h.choose_spec]
  have hj (p) : L (r p) = t p := by
    have h : ¬ ∃ z, i z = r p := by rintro ⟨z,hz⟩; exact hd p z hz.symm
    have k : ∃ q, r q = r p := ⟨p, rfl⟩
    unfold L
    rw [dif_neg h, dif_pos k, hr k.choose_spec]
  refine ⟨L, ?_, hi, hj⟩
  intro x hx
  by_cases h : ∃ z, i z = x
  · obtain ⟨z, rfl⟩ := h
    rw [hi, he, Complex.exp_log ((map_ne_zero i).mp hx)]
  by_cases k : ∃ p, r p = x
  · obtain ⟨p, rfl⟩ := k
    rw [hj, ht]
  unfold L
  rw [dif_neg h, dif_neg k]
  exact Function.invFun_eq (hs x hx)

private lemma agrees {i : ℂ →+* K} {E L : K → K}
    (ha : ∀ x y, E (x+y) = E x * E y) (hn : ∀ x, E x ≠ 0)
    (hr : ∀ x, x ≠ 0 → E (L x) = x)
    (he : ∀ z, E (i z) = i (Complex.exp z))
    (hl : ∀ z, L (i z) = i (Complex.log z)) : ExtendsComplex i E L := by
  refine ⟨ha, hn, hr, he, hl, ?_, ?_, ?_⟩
  · intro z
    have hsin : Complex.sin z =
        (Complex.exp (Complex.I * z) - Complex.exp (-(Complex.I * z))) /
          (2 * Complex.I) := by
      rw [Complex.sin, neg_mul, mul_comm z, div_eq_div_iff (by norm_num)
        (mul_ne_zero two_ne_zero Complex.I_ne_zero)]
      linear_combination 2 * (Complex.exp (-(Complex.I * z)) -
        Complex.exp (Complex.I * z)) * Complex.I_sq
    rw [sine, ← map_mul, ← map_neg, he, he, hsin, map_div₀, map_sub, map_mul, map_ofNat]
  · intro z
    rw [cosine, ← map_mul, ← map_neg, he, he, Complex.cos, neg_mul,
      mul_comm z, map_div₀, map_add, map_ofNat]
  · intro z
    rw [arc, ← map_mul, ← map_one i, ← map_add, ← map_sub, ← map_div₀, hl,
      Complex.arctan, map_mul, map_div₀, map_neg, map_ofNat]

private lemma via_trig {i : ℂ →+* K} {E : K → K} {f : ℂ → ℂ}
    (h : ViaExp i E f) : ViaTrig i E f := by
  obtain ⟨a, b, c, h⟩ := h
  refine ⟨a, b, c, fun z => ⟨(h z).1, ?_⟩⟩
  have hi := (map_ne_zero i).mpr Complex.I_ne_zero
  have ht : (2 : K) ≠ 0 := by simpa only [map_ofNat] using (map_ne_zero i).mpr (two_ne_zero : (2:ℂ) ≠ 0)
  dsimp only [sine, cosine]
  rw [mul_div_cancel₀ _ hi]
  refine Eq.trans ?_ (h z).2
  field_simp
  ring

private lemma via_arc {i : ℂ →+* K} {L : K → K} {f : ℂ → ℂ}
    (h : ViaLog i L f) : ViaArc i L f := by
  obtain ⟨a, b, c, h⟩ := h
  refine ⟨a, b, c, fun z => ?_⟩
  have hi := (map_ne_zero i).mpr Complex.I_ne_zero
  have ht : (2 : K) ≠ 0 := by simpa only [map_ofNat] using (map_ne_zero i).mpr (two_ne_zero : (2:ℂ) ≠ 0)
  have hplus : a + i z + 1 ≠ 0 := by simpa only [map_add, map_one, add_assoc] using (h (z+1)).1
  refine ⟨(h z).1, hplus, (h z).2.1, ?_⟩
  let y := a + i z
  let x := (y - 1) / ((y + 1) * i Complex.I)
  have hnav : 1 - x * i Complex.I = 2 / (y + 1) := by
    unfold x y
    field_simp
    ring
  have hn : 1 - x * i Complex.I ≠ 0 := hnav.symm ▸ div_ne_zero ht hplus
  have hratio : (1 + x * i Complex.I) / (1 - x * i Complex.I) = y := by
    apply (div_eq_iff hn).mpr
    unfold x y
    field_simp
    ring
  refine ⟨hn, ?_⟩
  change 2 * i Complex.I * arc i L x - _ = _
  rw [arc, hratio]
  have hs : i Complex.I ^ 2 = -1 := by rw [← map_pow, Complex.I_sq, map_neg, map_one]
  have hc : 2 * i Complex.I * (-i Complex.I / 2) = 1 := by
    field_simp
    linear_combination -hs
  rw [← mul_assoc, hc, one_mul]
  exact (h z).2.2

private lemma solve_in_field [IsAlgClosed K] [CharZero F] {v₀ : T}
    (hv : Transcendental F v₀) (hne : v₀ ≠ 0)
    {i₀ : ℂ →+* F} {u₀ : F} (hu₀ : ∀ z, u₀ ≠ i₀ z) (j : T →+* K)
    (q : ℂ → Kˣ) (hq : Function.Surjective q)
    (f g : ℕ × ℂ → ℂ) :
    ∃ (i : ℂ →+* K) (E L : K → K), ¬ Function.Surjective i ∧ ExtendsComplex i E L ∧
      ∀ n, ViaExp i E (fun z => f (n,z)) ∧ ViaLog i L (fun z => g (n,z)) := by
  let k := j.comp (algebraMap F T)
  let i := k.comp i₀
  let u := k u₀
  let v := j v₀
  have hu : ∀ z, u ≠ i z := fun z => k.injective.ne (hu₀ z)
  obtain ⟨d, hd₀, hd₁, hd₂⟩ := data_table hu q f g
  obtain ⟨H, he, hne', htab⟩ := prescribe hv hne hu₀ j d
  have hs (x : K) (hx : x ≠ 0) : ∃ t, valE H t = x := by
    obtain ⟨z, hz⟩ := hq (Units.mk0 x hx)
    refine ⟨arg i u v (0,z), ?_⟩
    exact (htab (0,z)).trans (by rw [hd₀, hz]; rfl)
  let r (p : ℕ × ℂ) := tag i u (odd p)
  let t (p : ℕ × ℂ) := i (g p) + arg i u v (even p)
  have hr : Function.Injective r := by
    rintro ⟨m,x⟩ ⟨n,y⟩ hxy
    have h := tag_inj hu hxy
    change (2*m+1,x) = (2*n+1,y) at h
    obtain ⟨h1, h2⟩ := Prod.mk.inj h
    exact Prod.ext (by dsimp; omega) h2
  have ht (p) : valE H (t p) = r p := by
    have hn := (map_ne_zero i).mpr (Complex.exp_ne_zero (g p))
    unfold t r
    rw [exp_add, he, htab, hd₂, mul_div_cancel₀ _ hn]
  obtain ⟨L, hl, hc, hj⟩ := fill_log he hs hr (fun p => tag_nc hu (odd p)) ht
  refine ⟨i, valE H, L, fun h => ?_, agrees (exp_add H) (fun x => (H x).toMul.ne_zero) hl he hc,
    fun n => ?_⟩
  · obtain ⟨z,hz⟩ := h u
    exact hu z hz.symm
  let a := i ((2*n+1 : ℕ) + (1:ℂ)) * u
  let c := i ((2*n+2 : ℕ) + (1:ℂ)) * u
  constructor
  · refine ⟨a,v,u, fun z => ⟨hne' (odd (n,z)), ?_⟩⟩
    change valE H (arg i u v (odd (n,z))) - u = _
    rw [htab, hd₁, add_sub_cancel_left]
  · refine ⟨a,v,c, fun z => ⟨tag_ne hu (odd (n,z)), hne' (even (n,z)), ?_⟩⟩
    change L (r (n,z)) - arg i u v (even (n,z)) = _
    rw [hj]
    exact add_sub_cancel_right _ _

private theorem encode [CharZero F] [Infinite F] {i₀ : ℂ →+* F} {u₀ : F}
    (hu₀ : ∀ z, u₀ ≠ i₀ z) (hF : #F ≤ #ℂ) (f g : ℕ × ℂ → ℂ) :
    ∃ (K : Type) (_ : Field K) (i : ℂ →+* K) (E L : K → K),
      ¬ Function.Surjective i ∧ ExtendsComplex i E L ∧
      ∀ n, ViaExp i E (fun z => f (n,z)) ∧ ViaLog i L (fun z => g (n,z)) := by
  obtain ⟨q, hq⟩ := enough ((rat_size F).trans hF)
  exact ⟨AlgebraicClosure (RatFunc F), inferInstance,
    solve_in_field (RatFunc.transcendental_X (K:=F)) RatFunc.X_ne_zero hu₀
      (algebraMap (RatFunc F) (AlgebraicClosure (RatFunc F))) q hq f g⟩

end
end ExpExtension

open ExpExtension

theorem OMA.solution : type_of% @OMA.S_mo_237919.main := by
  let f (p : ℕ × ℂ) := match p.1 with
    | 0 => Complex.log p.2
    | 1 => asinC p.2
    | 2 => acosC p.2
    | _ => Complex.arctan p.2
  let g (p : ℕ × ℂ) := match p.1 with
    | 0 => Complex.exp p.2
    | 1 => Complex.sin p.2
    | 2 => Complex.cos p.2
    | _ => Complex.tan p.2
  obtain ⟨K, _, i, E, L, hs, h, hh⟩ := encode (x_ne (k:=ℂ)) (rat_size ℂ) f g
  exact ⟨K, inferInstance, i, E, L, hs, h, (hh 0).1, (hh 0).2, via_trig (hh 1).1,
    via_trig (hh 2).1, via_trig (hh 3).1, via_arc (hh 1).2, via_arc (hh 2).2,
    via_arc (hh 3).2⟩
