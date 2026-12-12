import OMAStatements.S_mo_129451

/-! ## The injective label sum -/

namespace Cycles129
open OMA.S_mo_129451 Finset
open scoped Classical
noncomputable section

variable {G M : Type} [Group G] [Fintype G] [AddCommGroup M] [Module ℂ M] {ρ : Representation ℂ G M}

variable {I : Type} [Fintype I] [DecidableEq I]

def labels (G : Type) [Group G] [Fintype G] (s : Finset I) : Finset (I → G) :=
  univ.filter fun x => (∀ i, i ∉ s → x i = 1) ∧ (∀ i ∈ s, x i ≠ 1) ∧ Set.InjOn x s

lemma label {s : Finset I} {x : I → G} : x ∈ labels G s ↔
    (∀ i, i ∉ s → x i = 1) ∧ (∀ i ∈ s, x i ≠ 1) ∧ Set.InjOn x s := by
  simp [labels]

lemma split {s : Finset I} {i : I} (hi : i ∉ s) (f : (I → G) → ℂ) :
    ∑ x ∈ labels G (insert i s), f x =
      ∑ x ∈ labels G s, ∑ a ∈ univ \ insert 1 (s.image x), f (Function.update x i a) := by
  symm
  rw [sum_sigma']
  refine sum_bij' (fun x _ => Function.update x.1 i x.2)
    (fun y _ => ⟨Function.update y i 1, y i⟩) ?_ ?_ ?_ ?_ (by intros; rfl)
  · rintro ⟨x,a⟩ h
    dsimp
    simp only [mem_sigma, label, mem_sdiff, mem_univ, mem_insert, mem_image,
      true_and, not_or, not_exists, not_and] at h
    obtain ⟨⟨out, nz, inj⟩, na, notin⟩ := h
    have ne : ∀ j ∈ s, j ≠ i := fun j hj eq => hi (eq ▸ hj)
    rw [label]
    refine ⟨?_, ?_, ?_⟩
    · intro j hj
      simp only [mem_insert, not_or] at hj
      rw [Function.update_of_ne hj.1, out _ hj.2]
    · intro j hj
      rcases mem_insert.mp hj with rfl | hj
      · simpa using na
      · rw [Function.update_of_ne (ne j hj)]
        exact nz _ hj
    · intro j hj k hk eq
      simp only [mem_coe, mem_insert] at hj hk
      rcases hj with rfl | hj <;> rcases hk with rfl | hk
      · rfl
      · rw [Function.update_self, Function.update_of_ne (ne k hk)] at eq
        exact (notin _ hk eq.symm).elim
      · rw [Function.update_self, Function.update_of_ne (ne j hj)] at eq
        exact (notin _ hj eq).elim
      · rw [Function.update_of_ne (ne j hj), Function.update_of_ne (ne k hk)] at eq
        exact inj hj hk eq
  · intro y hy
    obtain ⟨out, nz, inj⟩ := label.mp hy
    have ne : ∀ j ∈ s, j ≠ i := fun j hj eq => hi (eq ▸ hj)
    simp only [mem_sigma, label, mem_sdiff, mem_univ, mem_insert, mem_image,
      true_and, not_or, not_exists, not_and]
    refine ⟨⟨?_, ?_, ?_⟩, nz _ (mem_insert_self ..), ?_⟩
    · intro j hj
      by_cases e : j = i
      · simp [e]
      · rw [Function.update_of_ne e]
        exact out _ (by simp [e, hj])
    · intro j hj
      rw [Function.update_of_ne (ne _ hj)]
      exact nz _ (mem_insert_of_mem hj)
    · intro j hj k hk eq
      rw [Function.update_of_ne (ne _ hj), Function.update_of_ne (ne _ hk)] at eq
      exact inj (mem_insert_of_mem hj) (mem_insert_of_mem hk) eq
    · intro j hj eq
      rw [Function.update_of_ne (ne _ hj)] at eq
      exact ne j hj (inj (mem_insert_of_mem hj) (mem_insert_self ..) eq)
  · rintro ⟨x,a⟩ h
    have eq := (label.mp (mem_sigma.mp h).1).1 i hi
    dsimp at eq ⊢
    rw [Function.update_idem, Function.update_self, ← eq, Function.update_eq_self]
  · intro y _
    dsimp
    rw [Function.update_idem, Function.update_eq_self]

end
end Cycles129

/-! ## Eliminating a fresh slot by copying forbidden labels -/

namespace Cycles129
open OMA.S_mo_129451 Finset
open scoped Classical
noncomputable section

variable {G M : Type} [Group G] [Fintype G] [AddCommGroup M] [Module ℂ M] {ρ : Representation ℂ G M}

variable {I : Type} [Fintype I] [DecidableEq I]

def localCycle (s : Finset I) (f : (I → G) → ℂ) : Prop :=
  ∀ A ⊆ s, A.Nonempty → ∀ x : I → G, ∑ g : G, f (fun i => if i ∈ A then g * x i else x i) = 0

omit [Fintype I] in
lemma copied {s : Finset I} {i j : I} (hi : i ∉ s) (_hj : j ∈ s) {f : (I → G) → ℂ}
    (hf : localCycle (insert i s) f) : localCycle s (fun x => f (Function.update x i (x j))) := by
  intro A ha hn x
  let B := A ∪ (if j ∈ A then {i} else ∅)
  have sub : B ⊆ insert i s := by
    intro k hk
    by_cases h : j ∈ A <;> simp [B, h] at hk <;> grind
  have ne : B.Nonempty := hn.mono subset_union_left
  rw [← hf B sub ne (Function.update x i (x j))]
  refine sum_congr rfl fun g _ => congrArg f ?_
  funext k
  by_cases h : k = i
  · have hn' : i ∉ A := fun h => hi (ha h)
    by_cases a : j ∈ A <;> simp [h,B,hn',a]
  · by_cases a : j ∈ A <;> simp [B,h,a]

lemma sum_labels (s : Finset I) (f : (I → G) → ℂ) (hf : localCycle s f) :
    ∑ x ∈ labels G s, f x = (-1:ℂ) ^ s.card * s.card.factorial * f 1 := by
  induction s using Finset.induction_on generalizing f with
  | empty =>
    have h : labels G (∅ : Finset I) = {1} := by
      ext x
      simp only [label, notMem_empty, not_false_eq_true, forall_const, IsEmpty.forall_iff,
        coe_empty, Set.injOn_empty, implies_true, and_true, mem_singleton]
      exact ⟨fun hx => funext hx, fun h i => by rw [h]; rfl⟩
    simp [h]
  | @insert i s hi ih =>
    rw [split hi]
    have step : ∀ x ∈ labels G s,
        ∑ a ∈ univ \ insert 1 (s.image x), f (Function.update x i a) =
        - (f x + ∑ j ∈ s, f (Function.update x i (x j))) := by
      intro x hx
      obtain ⟨out, nz, inj⟩ := label.mp hx
      have e : ∑ a, f (Function.update x i a) = 0 := by
        rw [← hf {i} (by simp) (singleton_nonempty _) x]
        refine sum_congr rfl fun a _ => congrArg f ?_
        funext j
        by_cases h : j = i <;> simp [h,out i hi]
      have aux := sum_sdiff (f := fun a => f (Function.update x i a))
        (subset_univ (insert 1 (s.image x)))
      rw [e, sum_insert (by simp [mem_image]; exact nz), sum_image inj] at aux
      have ex : Function.update x i 1 = x := by rw [← out i hi, Function.update_eq_self]
      rw [ex] at aux
      exact eq_neg_of_add_eq_zero_left aux
    rw [sum_congr rfl step, sum_neg_distrib, sum_add_distrib, sum_comm (s := labels G s) (t := s)]
    have h0 := ih f (fun A h => hf A (h.trans (subset_insert ..)))
    rw [h0]
    have c : ∀ j ∈ s, ∑ x ∈ labels G s, f (Function.update x i (x j)) =
        (-1:ℂ) ^ s.card * s.card.factorial * f 1 := by
      intro j hj
      have h := ih _ (copied hi hj hf)
      simpa only [Pi.one_apply, show Function.update (1 : I → G) i 1 = 1 by
        exact Function.update_eq_self i (1 : I → G)] using h
    rw [sum_congr rfl c, sum_const, nsmul_eq_mul, card_insert_of_notMem hi, Nat.factorial_succ,
      pow_succ]
    push_cast
    ring

lemma nullity (small : Fintype.card G ≤ Fintype.card I)
    (f : (I → G) → ℂ) (hf : TopCycle f) : f = 0 := by
  have no : labels G (univ : Finset I) = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro x hx
    obtain ⟨_, nz, inj⟩ := label.mp hx
    have ne : 1 ∉ univ.image x := by simp [mem_image]; intro i; exact nz _ (mem_univ i)
    have h := card_le_univ (insert 1 (univ.image x))
    rw [card_insert_of_notMem ne, card_image_of_injOn inj, card_univ] at h
    omega
  funext x
  have t : localCycle univ (fun y => f (y * x)) := by
    intro A _ hn z
    rw [← hf A hn (z * x)]
    refine sum_congr rfl fun g _ => congrArg f ?_
    funext i
    by_cases hi : i ∈ A <;> simp [hi,mul_assoc]
  have e := sum_labels _ _ t
  rw [no, sum_empty, one_mul] at e
  exact (mul_eq_zero.mp e.symm).resolve_left (mul_ne_zero
    (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)))

end
end Cycles129

/-! ## Universal degree cutoff after descent -/

namespace Cycles129
open OMA.S_mo_129451 Finset
open scoped Classical
noncomputable section

variable {G M : Type} [Group G] [Fintype G] [AddCommGroup M] [Module ℂ M] {ρ : Representation ℂ G M}

lemma degree (F : Multiset (M × G) → ℂ) (hf : Descent ρ F)
    (s : Multiset (M × G)) (large : Fintype.card G ≤ s.card) : F s = 0 := by
  induction s using Quotient.inductionOn with
  | _ l =>
    rw [Multiset.quot_mk_to_coe, Multiset.coe_card] at large
    let f := fun (x : Fin l.length → G) => F (univ.val.map fun i => left (x i) (l.get i))
    have hc : TopCycle f := by
      intro A ha x
      let z := fun i => left (x i) (l.get i)
      let B := univ \ A
      have ea : A.val.map z ≠ 0 := Multiset.map_eq_zero.not.mpr (by
        intro eq
        have h : A.card = 0 := by change A.val.card = 0; rw [eq, Multiset.card_zero]
        exact ha.ne_empty (card_eq_zero.mp h))
      have split : (univ : Finset (Fin l.length)).val = A.val + B.val := by
        have e : A.disjUnion B disjoint_sdiff = univ := by
          rw [disjUnion_eq_union, union_comm]
          exact sdiff_union_of_subset (subset_univ _)
        exact congrArg Finset.val e.symm
      rw [← hf.2.2.2 _ (B.val.map z) ea]
      refine sum_congr rfl fun g _ => congrArg F ?_
      rw [split, Multiset.map_add, Multiset.map_map]
      congr 1
      · refine Multiset.map_congr rfl fun i hi => ?_
        have h : i ∈ A := hi
        simp [left,z,mul_assoc,h]
      · refine Multiset.map_congr rfl fun i hi => ?_
        have h : i ∉ A := (mem_sdiff.mp (show i ∈ B from hi)).2
        simp [z,h]
    have e := congrFun (nullity (by simpa) f hc) 1
    have h : (fun i => left ((1 : Fin l.length → G) i) (l.get i)) = l.get := by
      funext i
      simp [left]
    change F _ = 0 at e
    rw [h, val_univ_fin, Multiset.map_coe, ← List.ofFn_eq_map, List.ofFn_get] at e
    exact e

end
end Cycles129

/-! ## Symmetric extension via commuting insertion operators -/

namespace Cycles129
open OMA.S_mo_129451 Finset
open scoped Classical
noncomputable section

variable {G M : Type} [Group G] [Fintype G] [AddCommGroup M] [Module ℂ M] {ρ : Representation ℂ G M}

def forms (M : Type) [AddCommGroup M] [Module ℂ M] : Submodule ℂ (Multiset M → ℂ) where
  carrier := {f | (∀ v w b, f ((v + w) ::ₘ b) = f (v ::ₘ b) + f (w ::ₘ b)) ∧
    ∀ (a : ℂ) v b, f ((a • v) ::ₘ b) = a * f (v ::ₘ b)}
  zero_mem' := by simp
  add_mem' := by
    rintro f g ⟨a,b⟩ ⟨c,d⟩
    constructor <;> intros <;> simp only [Pi.add_apply, a, b, c, d] <;> ring
  smul_mem' := by
    rintro r f ⟨a,b⟩
    constructor <;> intros <;> simp only [Pi.smul_apply, smul_eq_mul, a, b] <;> ring

def shift (x : M) : Module.End ℂ (forms M) where
  toFun f := ⟨fun s => f.val (x ::ₘ s), by
    constructor
    · intro v w b
      simp only [Multiset.cons_swap x _ b, f.property.1]
    · intro a v b
      simp only [Multiset.cons_swap x _ b, f.property.2]⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def box (M : Type) [AddCommGroup M] [Module ℂ M] :=
  Algebra.adjoin ℂ (Set.range (shift (M := M)))

open scoped IsMulCommutative

instance boxRing : IsMulCommutative (box M) := by
  unfold box
  refine Algebra.isMulCommutative_adjoin ℂ (s := Set.range (shift (M := M))) ?_
  rintro _ ⟨x, rfl⟩ _ ⟨y,rfl⟩
  apply LinearMap.ext
  intro f
  apply Subtype.ext
  funext s
  exact congrArg f.val (Multiset.cons_swap y x s)

def enter : M →ₗ[ℂ] box M where
  toFun x := ⟨shift x, Algebra.subset_adjoin (Set.mem_range_self _)⟩
  map_add' x y := by
    apply Subtype.ext
    apply LinearMap.ext
    intro f
    apply Subtype.ext
    funext s
    exact f.property.1 x y s
  map_smul' a x := by
    apply Subtype.ext
    apply LinearMap.ext
    intro f
    apply Subtype.ext
    funext s
    exact f.property.2 a x s

def rep : S M →ₐ[ℂ] Module.End ℂ (forms M) :=
  (box M).val.comp (SymmetricAlgebra.lift (enter (M := M)))

lemma shift_ι (v : M) :
    rep (SymmetricAlgebra.ι ℂ M v) = shift v := by
  rw [rep, AlgHom.comp_apply, SymmetricAlgebra.lift_ι_apply]
  rfl

def extend (f : forms M) : Module.Dual ℂ (S M) where
  toFun a := (rep a f).val 0
  map_add' x y := by rw [map_add]; rfl
  map_smul' r x := by rw [map_smul]; rfl

omit [Fintype G] in
lemma extend_word (f : forms M) (s : Multiset (M × G)) :
    extend f (word ρ s) = f.val (s.map (fun p => ρ p.2 p.1)) := by
  have h : ∀ t : Multiset (M × G), ∀ b, (rep (word ρ t) f).val b =
      f.val (t.map (fun p => ρ p.2 p.1) + b) := by
    intro t
    induction t using Multiset.induction_on with
    | empty =>
      intro b
      simp only [word, Multiset.map_zero, Multiset.prod_zero, map_one, zero_add]
      rfl
    | @cons p t ih =>
      intro b
      rw [show word ρ (p ::ₘ t) = SymmetricAlgebra.ι ℂ M (ρ p.2 p.1) * word ρ t by
        simp [word], map_mul, shift_ι]
      change (rep (word ρ t) f).val (ρ p.2 p.1 ::ₘ b) = _
      rw [ih, Multiset.map_cons, Multiset.add_cons, Multiset.cons_add]
  exact (h s 0).trans (by rw [add_zero])

end
end Cycles129

/-! ## Spanning by words and the chamber action -/

namespace Cycles129
open OMA.S_mo_129451 Finset
open scoped Classical
noncomputable section

variable {G M : Type} [Group G] [Fintype G] [AddCommGroup M] [Module ℂ M] {ρ : Representation ℂ G M}

omit [Fintype G] in
lemma word_add (a b : Multiset (M × G)) : word ρ (a + b) = word ρ a * word ρ b := by
  simp [word]

omit [Fintype G] in
lemma cons_word (v : M) (g : G) (s : Multiset (M × G)) :
    word ρ ((v,g) ::ₘ s) = SymmetricAlgebra.ι ℂ M (ρ g v) * word ρ s := by simp [word]

omit [Fintype G] in
lemma blank : word ρ 0 = 1 := by simp [word]

omit [Fintype G] in
lemma active (g : G) (s : Multiset (M × G)) :
    action ρ g (word ρ s) = word ρ (s.map (left g)) := by
  induction s using Multiset.induction_on with
  | empty => simp [blank]
  | @cons p s ih =>
    obtain ⟨v,h⟩ := p
    rw [cons_word, map_mul, ih, Multiset.map_cons]
    simp [action, left, cons_word, SymmetricAlgebra.lift_ι_apply, map_mul]

omit [Fintype G] in
lemma zero_const {s : Multiset (M × G)} (hs : s ≠ 0) :
    SymmetricAlgebra.algebraMapInv (word ρ s) = 0 := by
  induction s using Multiset.induction_on with
  | empty => contradiction
  | @cons p s ih =>
    obtain ⟨v,h⟩ := p
    rw [cons_word, map_mul, SymmetricAlgebra.algebraMapInv_ι, zero_mul]

omit [Fintype G] in
lemma words (ρ : Representation ℂ G M) (x : S M) (P : S M → Prop)
    (add : ∀ a b, P a → P b → P (a+b))
    (smul : ∀ (c : ℂ) a, P a → P (c • a))
    (mon : ∀ s, P (word ρ s)) : P x := by
  induction x using SymmetricAlgebra.induction generalizing P with
  | algebraMap c =>
    simpa only [blank, Algebra.smul_def, mul_one] using smul c _ (mon 0)
  | ι v =>
    simpa [word] using mon ((v,1) ::ₘ 0)
  | add a b ha hb => exact add _ _ (ha _ add smul mon) (hb _ add smul mon)
  | mul a b ha hb =>
    refine ha (fun z => P (z * b)) ?_ ?_ ?_
    · intro u v hu hv
      rw [add_mul]
      exact add _ _ hu hv
    · intro c u hu
      rw [smul_mul_assoc]
      exact smul _ _ hu
    · intro s
      refine hb (fun z => P (word ρ s * z)) ?_ ?_ ?_
      · intro u v hu hv
        rw [mul_add]
        exact add _ _ hu hv
      · intro c u hu
        rw [mul_smul_comm]
        exact smul _ _ hu
      · intro t
        rw [← word_add]
        exact mon _

omit [Fintype G] in
lemma inject (ρ : Representation ℂ G M) : Function.Injective (chamber ρ) := by
  intro f g eq
  apply LinearMap.ext
  intro y
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective y
  change f (q ρ a) = g (q ρ a)
  refine words ρ a (fun b => f (q ρ b) = g (q ρ b)) ?_ ?_ ?_
  · intro b c hb hc
    rw [map_add, map_add, map_add, hb, hc]
  · intro r b hb
    rw [map_smul, map_smul, map_smul, hb]
  · intro s
    exact congrFun eq s

lemma twirling (s : Multiset (M × G)) (hs : s ≠ 0) :
    ∑ g : G, word ρ (s.map (left g)) ∈ hilbert ρ := by
  apply Ideal.subset_span
  constructor
  · intro k
    rw [map_sum]
    refine Fintype.sum_equiv (Equiv.mulLeft k) _ _ fun g => ?_
    rw [active, Multiset.map_map]
    have eq : left k ∘ left g = left (M := M) (k * g) := by
      funext p
      simp [left,mul_assoc]
    rw [eq]
    rfl
  · rw [map_sum]
    exact sum_eq_zero fun i _ => zero_const (by simpa)

lemma chamber_on (φ : Module.Dual ℂ (R ρ)) : Descent ρ (chamber ρ φ) := by
  change Descent ρ (fun s => φ (q ρ (word ρ s)))
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro v w g b
    simp only [cons_word, map_add, add_mul]
  · intro a v g b
    simp only [cons_word, map_smul, smul_mul_assoc, smul_eq_mul]
  · intro v g h b
    simp [cons_word]
  · intro a b ha
    have z : q ρ (∑ g, word ρ (a.map (left g))) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (twirling a ha)
    simp only [word_add]
    rw [← map_sum, ← map_sum, ← sum_mul, map_mul, z, zero_mul, map_zero]

end
end Cycles129

/-! ## Panel sums detect the whole Hilbert ideal -/

namespace Cycles129
open OMA.S_mo_129451 Finset
open scoped Classical
noncomputable section

variable {G M : Type} [Group G] [Fintype G] [AddCommGroup M] [Module ℂ M] {ρ : Representation ℂ G M}

lemma average (f : Module.Dual ℂ (S M))
    (hp : ∀ a b : Multiset (M × G), a ≠ 0 → ∑ g, f (word ρ (a.map (left g) + b)) = 0)
    (a b : S M) :
    ∑ g, f (action ρ g a * b) = (Fintype.card G : ℂ) * SymmetricAlgebra.algebraMapInv a * f b := by
  refine words ρ a (fun u => ∑ g, f (action ρ g u * b) =
    (Fintype.card G : ℂ) * SymmetricAlgebra.algebraMapInv u * f b) ?_ ?_ ?_
  · intro x y hx hy
    simp only [map_add, add_mul, sum_add_distrib]
    rw [hx,hy]
    ring
  · intro c x hx
    simp only [map_smul, smul_mul_assoc, smul_eq_mul, ← mul_sum]
    rw [hx]
    ring
  · intro s
    by_cases hs : s = 0
    · simp [hs,blank]
    rw [zero_const hs, mul_zero,zero_mul]
    simp only [active]
    refine words ρ b (fun u => ∑ g, f (word ρ (s.map (left g)) * u) = 0) ?_ ?_ ?_
    · intro x y hx hy
      simp only [mul_add,map_add,sum_add_distrib,hx,hy,add_zero]
    · intro c x hx
      simp only [mul_smul_comm, map_smul, smul_eq_mul, ← mul_sum, hx, mul_zero]
    · intro t
      simp only [← word_add]
      exact hp _ _ hs

lemma quot (f : Module.Dual ℂ (S M))
    (hp : ∀ a b : Multiset (M × G), a ≠ 0 → ∑ g, f (word ρ (a.map (left g) + b)) = 0) :
    ∃ φ : Module.Dual ℂ (R ρ), ∀ a, φ (q ρ a) = f a := by
  have hi : (hilbert ρ).restrictScalars ℂ ≤ LinearMap.ker f := by
    intro a ha
    change a ∈ Submodule.span (S M) {x | (∀ g, action ρ g x = x) ∧
      SymmetricAlgebra.algebraMapInv x = 0} at ha
    suffices h : ∀ b, f (a*b) = 0 by
      rw [LinearMap.mem_ker]
      simpa using h 1
    induction ha using Submodule.span_induction with
    | mem x hx =>
      intro b
      obtain ⟨fix, aug⟩ := hx
      have e := average f hp x b
      simp only [fix,aug,mul_zero,zero_mul,sum_const,card_univ,nsmul_eq_mul] at e
      exact (mul_eq_zero.mp e).resolve_left (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
    | zero => simp
    | add x y _ _ hx hy =>
      intro b
      rw [add_mul,map_add,hx,hy,add_zero]
    | smul r x _ hx =>
      intro b
      rw [smul_eq_mul, mul_comm r x,mul_assoc,hx]
  exact ⟨((hilbert ρ).restrictScalars ℂ).liftQ f hi, fun _ => rfl⟩

lemma equivariant (g : G) (φ : Module.Dual ℂ (R ρ)) :
    ∃ ψ : Module.Dual ℂ (R ρ), (∀ a, ψ (q ρ a) = φ (q ρ (action ρ g a))) ∧
      ∀ s, chamber ρ ψ s = chamber ρ φ (s.map (left g)) := by
  let f := (φ.comp (q ρ).toLinearMap).comp (action ρ g).toLinearMap
  have hp : ∀ a b : Multiset (M × G), a ≠ 0 → ∑ k, f (word ρ (a.map (left k) + b)) = 0 := by
    intro a b ha
    rw [← (chamber_on φ).2.2.2 _ (b.map (left g)) ha]
    refine Fintype.sum_equiv (Equiv.mulLeft g) _ _ fun k => ?_
    change φ (q ρ (action ρ g (word ρ _))) = φ (q ρ (word ρ _))
    rw [active,Multiset.map_add,Multiset.map_map]
    have e : left g ∘ left k = left (M := M) (g * k) := by funext p; simp [left,mul_assoc]
    rw [e]
    rfl
  obtain ⟨ψ,h⟩ := quot f hp
  refine ⟨ψ,h,fun s => ?_⟩
  change ψ (q ρ (word ρ s)) = _
  rw [h]
  exact congrArg (fun x => φ (q ρ x)) (active g s)

end
end Cycles129

/-! ## Multilinear descent and reconstruction -/

namespace Cycles129
open OMA.S_mo_129451 Finset
open scoped Classical
noncomputable section

variable {G M : Type} [Group G] [Fintype G] [AddCommGroup M] [Module ℂ M] {ρ : Representation ℂ G M}

lemma reconstruction (F : Multiset (M × G) → ℂ) :
    F ∈ LinearMap.range (chamber ρ) ↔ Descent ρ F := by
  constructor
  · rintro ⟨φ,rfl⟩
    exact chamber_on φ
  intro hf
  let u : M → M × G := fun v => (v,1)
  let t : M × G → M := fun p => ρ p.2 p.1
  have hs : ∀ a b : Multiset (M × G), F (a.map (u ∘ t) + b) = F (a + b) := by
    intro a
    induction a using Multiset.induction_on with
    | empty => simp
    | @cons p a ih =>
      obtain ⟨v,g⟩ := p
      intro b
      rw [Multiset.map_cons,Multiset.cons_add,Multiset.cons_add]
      have e : F ((u ∘ t) (v,g) ::ₘ (a.map (u ∘ t) + b)) =
          F ((v,g) ::ₘ (a.map (u ∘ t) + b)) := by
        simpa [u,t] using (hf.2.2.1 v 1 g (a.map (u ∘ t) + b)).symm
      rw [e, ← Multiset.add_cons, ← Multiset.add_cons, ih]
  let f : forms M := ⟨fun s => F (s.map u), by
    constructor
    · intro v w b
      simp only [Multiset.map_cons,u]
      exact hf.1 _ _ _ _
    · intro c v b
      simp only [Multiset.map_cons,u]
      exact hf.2.1 _ _ _ _⟩
  have he : ∀ s, extend f (word ρ s) = F s := by
    intro s
    rw [extend_word]
    change F ((s.map t).map u) = _
    rw [Multiset.map_map]
    simpa using hs s 0
  obtain ⟨φ,h⟩ := quot (ρ := ρ) (extend f) (fun a b ha => by
    simp only [he]
    exact hf.2.2.2 a b ha)
  exact ⟨φ,funext fun s => (h (word ρ s)).trans (he s)⟩

end
end Cycles129

open OMA.S_mo_129451 Cycles129

theorem OMA.solution : type_of% @OMA.S_mo_129451.main := by
  intro G _ _
  constructor
  · intro I _ _
    exact nullity
  intro M _ _ ρ
  exact ⟨inject ρ, reconstruction, degree, equivariant⟩
