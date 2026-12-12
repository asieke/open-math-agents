import OMAStatements.S_mo_59321

/-! ## Ordered minor sums of either parity -/

namespace Schur593
open OMA.S_mo_59321 Finset Filter Polynomial
open scoped Classical
noncomputable section

variable {F V : Type} [Field F] [AddCommGroup V] [Module F V] {n : ℕ}

lemma altAdd {f g : List V → F} (hf : Alternates F f) (hg : Alternates F g) :
    Alternates F (fun t => f t + g t) where
  scale a c x t := by rw [hf.scale, hg.scale, mul_add]
  plus a x y t := by rw [hf.plus, hg.plus]; ring
  swap a x y t := by rw [hf.swap, hg.swap]; ring
  repeatZero a x t := by rw [hf.repeatZero, hg.repeatZero, add_zero]

lemma altFront {f : List V → F} (hf : Alternates F f) (x : V) :
    Alternates F (fun t => f (x::t)) where
  scale a := hf.scale (x::a)
  plus a := hf.plus (x::a)
  swap a := hf.swap (x::a)
  repeatZero a := hf.repeatZero (x::a)

lemma sz {f : List V → F} (hf : Alternates F f) (t : List V) : f (0::t) = 0 := by
  simpa using hf.scale [] 0 0 t

lemma frontScale {f : List V → F} (hf : Alternates F f) (a : F) (x : V) (t : List V) :
    f ((a • x)::t) = a * f (x::t) := hf.scale [] a x t

lemma frontSub {f : List V → F} (hf : Alternates F f) (x y : V) (t : List V) :
    f ((x-y)::t) = f (x::t) - f (y::t) := by
  have h := hf.plus [] (x-y) y t
  simp only [List.nil_append, sub_add_cancel] at h
  exact eq_sub_of_add_eq h.symm

lemma frontAdd {f : List V → F} (hf : Alternates F f) (x y : V) (t : List V) :
    f ((x+y)::t) = f (x::t) + f (y::t) := hf.plus [] x y t

lemma firstSwap {f : List V → F} (hf : Alternates F f) (x y : V) (t : List V) :
    f (x::y::t) = -f (y::x::t) := hf.swap [] x y t

lemma firstZero {f : List V → F} (hf : Alternates F f) (x : V) (t : List V) :
    f (x::x::t) = 0 := hf.repeatZero [] x t

lemma cutAdd (φ : V →ₗ[F] F) (t : List V) (f g : List V → F) :
    cut φ t (fun l => f l + g l) = cut φ t f + cut φ t g := by
  induction t generalizing f g with
  | nil => simp [cut]
  | cons x l ih =>
    rw [cut, cut, cut, ih (fun s => f (x::s)) (fun s => g (x::s))]
    ring

variable (D : Volume F V n) (v : ℕ → V)

def layer : ℕ → Bool → List V → F
  | 0, o, t => if o then 0 else D.det t
  | j+1, o, t => layer j o t + layer j (!o) (v j::t)

lemma layerAlt (j : ℕ) (o : Bool) : Alternates F (layer D v j o) := by
  induction j generalizing o with
  | zero =>
    cases o
    · exact D.alt
    · constructor <;> intros <;> simp [layer]
  | succ j ih =>
    exact altAdd (ih o) (altFront (ih (!o)) (v j))

abbrev ev (j : ℕ) := layer D v j false
abbrev od (j : ℕ) := layer D v j true

lemma evStep (j : ℕ) (t : List V) :
    ev D v (j+1) t = ev D v j t + od D v j (v j::t) := by rfl

lemma odStep (j : ℕ) (t : List V) :
    od D v (j+1) t = od D v j t + ev D v j (v j::t) := by rfl

lemma totalAdd (j : ℕ) : total v (j+1) = total v j + v j := sum_range_succ v j

lemma oddFormula (j : ℕ) (t : List V) : od D v j t = ev D v j (total v j::t) := by
  induction j generalizing t with
  | zero =>
    have h : total v 0 = 0 := by simp [total]
    unfold ev
    rw [h, sz (layerAlt D v 0 false)]
    rfl
  | succ j ih =>
    let f := ev D v j
    have h : Alternates F f := layerAlt D v j false
    rw [odStep, ih, evStep, ih, totalAdd]
    change f _ + f _ = f _ + f _
    rw [frontAdd h, frontAdd (altFront (altFront h (total v j)) (v j)),
      firstSwap h (total v j) (v j) (total v j :: t),
      firstZero (altFront h (v j)), firstZero (altFront h (total v j))]
    ring

end
end Schur593

/-! ## Contraction determines the skew form -/

namespace Schur593
open OMA.S_mo_59321 Finset Filter Polynomial
open scoped Classical
noncomputable section

variable {F V : Type} [Field F] [AddCommGroup V] [Module F V] {n : ℕ}

lemma cutUpdate (f : List V → F) (h : Alternates F f)
    (φ : V →ₗ[F] F) (x s y : V) (ih : ∀ t, cut φ t f = f (y::t)) (t : List V) :
    cut φ t (fun a => f a + f (s::x::a)) =
      f ((y + φ x • s - φ s • x)::t) + f (s::x::(y + φ x • s - φ s • x)::t) := by
  have hk := ih (s::x::t)
  rw [cut, cut, firstSwap h y s (x::t), firstSwap (altFront h s) y x t] at hk
  have ha := altFront (altFront h s) x
  rw [cutAdd, ih, frontSub h, frontAdd h, frontScale h, frontScale h,
    frontSub ha, frontAdd ha, frontScale ha, frontScale ha,
    firstZero (altFront h s), firstSwap h s x (s::t), firstZero (altFront h x)]
  linear_combination hk

variable (D : Volume F V n) (v : ℕ → V)

lemma cutEven (φ : V →ₗ[F] F) (j : ℕ) (t : List V) :
    cut φ t (ev D v j) = ev D v j (skew v φ j::t) := by
  induction j generalizing t with
  | zero =>
    change cut φ t D.det = D.det (0::t)
    rw [D.laplace, sz D.alt]
  | succ j ih =>
    have he : ev D v (j+1) =
        fun l => ev D v j l + ev D v j (total v j::v j::l) := by
      funext l
      rw [evStep, oddFormula]
    rw [he, skew]
    exact cutUpdate _ (layerAlt D v j false) φ _ _ _ ih t

lemma pairing (φ : V →ₗ[F] F) (j : ℕ) (x : V) :
    φ x * ev D v j [] = ev D v j [skew v φ j, x] := by
  have h := cutEven D v φ j [x]
  simpa only [cut, sub_zero] using h

def operator (j : ℕ) : (V →ₗ[F] F) →ₗ[F] V where
  toFun φ := skew v φ j
  map_add' φ ψ := by
    induction j with
    | zero => simp [skew]
    | succ j ih =>
      simp only [skew, ih]
      simp only [LinearMap.add_apply, add_smul]
      abel
  map_smul' c φ := by
    induction j with
    | zero => simp [skew]
    | succ j ih =>
      simp only [skew, ih]
      simp only [LinearMap.smul_apply, smul_eq_mul, RingHom.id_apply,
        smul_sub, smul_add, smul_smul]

lemma solve [FiniteDimensional F V] (j : ℕ) (hn : ev D v j [] ≠ 0) :
    ∃! φ : V →ₗ[F] F, skew v φ j = total v j := by
  have hi : Function.Injective (operator (F:=F) v j) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro φ hφ
    change skew v φ j = 0 at hφ
    ext x
    have eq := pairing D v φ j x
    unfold ev at eq
    rw [hφ, sz (layerAlt D v j false)] at eq
    exact (mul_eq_zero.mp eq).resolve_right hn
  have hdim : Module.finrank F (V →ₗ[F] F) = Module.finrank F V := by
    rw [Module.finrank_linearMap, Module.finrank_self, mul_one]
  have hs := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mp hi
  exact (Function.bijective_iff_existsUnique _).mp ⟨hi, hs⟩ (total v j)

lemma update [FiniteDimensional F V] (j : ℕ) (hn : ev D v j [] ≠ 0) :
    ev D v (j+1) [] = ev D v j [] * pivot F v j := by
  have h := solve D v j hn
  have e := pairing D v h.exists.choose j (v j)
  rw [h.exists.choose_spec] at e
  rw [evStep, oddFormula, ← e, pivot, dif_pos h]
  ring

end
end Schur593

/-! ## The upper triangular marker and alternant normalization -/

namespace Schur593
open OMA.S_mo_59321 Finset Filter Polynomial
open scoped Classical
noncomputable section

variable {F V : Type} [Field F] [AddCommGroup V] [Module F V] {n : ℕ}

variable (D : Volume F V n) (v : ℕ → V)

lemma badParity (hn : Even n) (j : ℕ) (o : Bool) (t : List V)
    (h : t.length % 2 ≠ o.toNat) : layer D v j o t = 0 := by
  obtain ⟨a, ha⟩ := hn
  induction j generalizing o t with
  | zero =>
    cases o
    · simp only [Bool.toNat_false] at h
      exact D.vanish t (by omega)
    · rfl
  | succ j ih =>
    rw [layer, ih o t h, ih (!o) (v j::t), zero_add]
    cases o <;> simp at h ⊢ <;> omega

lemma evalMinors (z : F) (j : ℕ) (t : List V) :
    (minors D v j t).eval z =
      ev D (columns n v z) j t + od D (columns n v z) j t := by
  induction j generalizing t with
  | zero => simp [minors, ev, od, layer]
  | succ j ih =>
    rw [minors, eval_add, eval_mul, eval_pow, eval_X, ih, ih, evStep, odStep]
    let w := columns n v z
    have h (o : Bool) : layer D w j o (w j :: t) =
        z^(j+1-n) * layer D w j o (v j :: t) :=
      frontScale (layerAlt D w j o) (z^(j+1-n)) (v j) t
    unfold ev od
    rw [h true, h false]
    ring

lemma marked (hn : Even n) (z : F) (j : ℕ) :
    (minors D v j []).eval z = ev D (columns n v z) j [] := by
  rw [evalMinors]
  exact add_eq_left.mpr (badParity D _ hn j true [] (by simp))

lemma shortMinor (j : ℕ) (t : List V) (hlt : j+t.length < n) :
    minors D v j t = 0 := by
  induction j generalizing t with
  | zero => rw [minors, D.vanish t (by omega), map_zero]
  | succ j ih =>
    rw [minors, ih _ (by omega), ih _ (by simp; omega), mul_zero, add_zero]

lemma fullMinor (j : ℕ) (t : List V) (he : j+t.length = n) :
    minors D v j t = C (D.det (((List.range j).map v) ++ t)) := by
  induction j generalizing t with
  | zero => simp [minors]
  | succ j ih =>
    rw [minors, shortMinor D v j t (by omega), ih _ (by simp; omega),
      show j+1-n=0 by omega, pow_zero]
    simp [List.range_succ]

lemma base : minors D v n [] = C (initial D v) := by
  rw [fullMinor D v n [] (by simp), List.append_nil, initial]

lemma constant (j : ℕ) (hj : n ≤ j) :
    (minors D v j []).eval 0 = initial D v := by
  induction j, hj using Nat.le_induction with
  | base => rw [base, eval_C]
  | succ j hj ih =>
    rw [minors, eval_add, eval_mul, eval_pow, eval_X, zero_pow (by omega), zero_mul,
      add_zero, ih]

lemma good (hn : Even n) (h : initial D v ≠ 0) (j : ℕ) (hj : n ≤ j) :
    ∀ᶠ z : F in cofinite, ev D (columns n v z) j [] ≠ 0 := by
  have hp : minors D v j [] ≠ 0 := by
    intro e
    apply h
    rw [← constant D v j hj, e, eval_zero]
  rw [eventually_cofinite]
  refine (Polynomial.finite_setOfPred_isRoot hp).subset ?_
  intro z hz
  change ¬ ev D (columns n v z) j [] ≠ 0 at hz
  exact (marked D v hn z j).trans (not_not.mp hz)

end
end Schur593

/-! ## Polynomial continuation and the infinite product -/

namespace Schur593
open OMA.S_mo_59321 Finset Filter Polynomial
open scoped Classical
noncomputable section

variable {F V : Type} [Field F] [AddCommGroup V] [Module F V] {n : ℕ}

variable (D : Volume F V n) (v : ℕ → V)

def normalized (N : ℕ) : F[X] :=
  minors D v (n+N) [] * C (initial D v)⁻¹

lemma specialize (N : ℕ) :
    (normalized D v N).eval 1 = schurSum D v N := by
  rw [normalized, eval_mul, eval_C, schurSum, div_eq_mul_inv]

lemma stabilize (k N M : ℕ) (hk : k ≤ N) (h : N ≤ M) :
    (normalized D v M).coeff k = (normalized D v N).coeff k := by
  induction M, h using Nat.le_induction with
  | base => rfl
  | succ m hm ih =>
    rw [← ih, normalized, normalized, coeff_mul_C, coeff_mul_C, ← add_assoc, minors,
      coeff_add, coeff_X_pow_mul', if_neg (by omega), add_zero]

lemma unique [Infinite F] (N : ℕ) (p q : F[X])
    (hp : represents n v N p) (hq : represents n v N q) : p = q := by
  apply Polynomial.eq_of_infinite_eval_eq
  apply Set.infinite_of_finite_compl
  have h : ∀ᶠ z in cofinite, p.eval z = q.eval z :=
    (hp.and hq).mono (fun _ hz => hz.1.trans hz.2.symm)
  exact eventually_cofinite.mp h

variable [FiniteDimensional F V]

lemma finiteProduct (hn : Even n) (h : initial D v ≠ 0) (N : ℕ) :
    represents n v N (normalized D v N) := by
  induction N with
  | zero =>
    apply Eventually.of_forall
    intro z
    simp [normalized, base, h, partialProduct]
  | succ N ih =>
    filter_upwards [ih, good D v hn h (n+N) (by omega)] with z hz hgood
    unfold partialProduct at hz ⊢
    rw [prod_range_succ, ← hz, normalized, normalized, eval_mul, eval_C, eval_mul,
      eval_C, marked D v hn, marked D v hn, ← add_assoc, update D _ _ hgood]
    ring

end
end Schur593

/-! ## Removing the marker and recovering the content weight -/

namespace Schur593
open OMA.S_mo_59321 Finset Filter Polynomial
open scoped Classical
noncomputable section

variable {F V : Type} [Field F] [AddCommGroup V] [Module F V] {n : ℕ}

variable (D : Volume F V n) (a : ℕ → V) (q : F)

lemma contentStep (n r u : ℕ) : power n (r+u) - power n r =
    (u:ℤ) * (u - 2*((n:ℤ)-r)+1) := by
  unfold power
  push_cast
  ring

lemma minorList (j : ℕ) (t : List V) :
    (minors D a j t).eval 1 =
      ((List.range j).sublists.map fun s => D.det (s.map a ++ t)).sum := by
  induction j generalizing t with
  | zero => simp [minors]
  | succ j ih =>
    rw [minors, eval_add, eval_mul, eval_pow, eval_X, one_pow, one_mul,
      ih, ih, List.range_succ, List.sublists_concat, List.map_append, List.sum_append]
    simp only [List.map_map, Function.comp_def, List.map_append, List.map_singleton,
      List.append_assoc, List.singleton_append]

lemma rayWeight (hq : q ≠ 0) (s : List ℕ) (t : List V) :
    D.det (t ++ s.map (ray n a q)) =
    q^(degreeSum n s) * D.det (t ++ s.map a) := by
  induction s generalizing t with
  | nil => simp [degreeSum]
  | cons i s ih =>
    rw [List.map_cons, List.map_cons]
    change D.det (t ++ (q^power n i • a i)::s.map (ray n a q)) = _
    rw [D.alt.scale]
    have h := ih (t ++ [a i])
    simp only [List.append_assoc, List.singleton_append] at h
    rw [h, ← mul_assoc, ← zpow_add₀ hq]
    rfl

lemma startRay (hq : q ≠ 0) :
    initial D (ray n a q) = q^(degreeSum n (List.range n)) * initial D a :=
  rayWeight D a q hq (List.range n) []

lemma unmark (hq : q ≠ 0) (N : ℕ) :
    schurSum D (ray n a q) N = weighted D a q N := by
  rw [schurSum, minorList, startRay D a q hq, div_eq_mul_inv, ← List.sum_map_mul_right]
  unfold weighted
  congr 2
  funext s
  rw [List.append_nil]
  have h := rayWeight D a q hq s []
  simp only [List.nil_append] at h
  rw [h, zpow_sub₀ hq, mul_inv, div_eq_mul_inv, div_eq_mul_inv]
  ring

end
end Schur593

theorem OMA.solution : type_of% @OMA.S_mo_59321.main := by
  intro F V _ _ _ _ _ n hn D a q ha hq
  let b := OMA.S_mo_59321.ray n a q
  have hb : OMA.S_mo_59321.initial D b ≠ 0 := by
    unfold b
    rw [Schur593.startRay D a q hq]
    exact mul_ne_zero (zpow_ne_zero _ hq) ha
  refine ⟨Schur593.contentStep n, ?_, Schur593.normalized D b, ?_, Schur593.stabilize D b⟩
  · intro j hj
    filter_upwards [Schur593.good D b hn hb j hj] with z hz
    exact Schur593.solve D _ _ hz
  · intro N
    have h := Schur593.finiteProduct D b hn hb N
    exact ⟨h, fun r hr => Schur593.unique b N _ _ hr h,
      (Schur593.specialize D b N).trans (Schur593.unmark D a q hq N)⟩
