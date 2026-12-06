import OMAStatements.S_mo_263382

namespace MO263382

abbrev F2 := FreeGroup Bool
def ga : F2 := FreeGroup.of true
def gb : F2 := FreeGroup.of false
def kap : F2 := ga * gb * ga⁻¹ * gb⁻¹

def act : Bool × Bool → ℤ × ℤ → ℤ × ℤ
  | (true, true), (p, q) => (2*p+q, p+q)
  | (true, false), (p, q) => (p - q, -p + 2*q)
  | (false, true), (p, q) => (2*p - q, -p + q)
  | (false, false), (p, q) => (p+q, p + 2*q)

def Reg : Bool × Bool → ℤ × ℤ → Prop
  | (true, true), (p, q) => (p > q ∧ q > 0) ∨ (p < q ∧ q < 0)
  | (true, false), (p, q) => (q > 0 ∧ -q < p ∧ p < 0) ∨ (q < 0 ∧ 0 < p ∧ p < -q)
  | (false, true), (p, q) => (q > 0 ∧ p < -q) ∨ (q < 0 ∧ p > -q)
  | (false, false), (p, q) => (q > 0 ∧ 0 < p ∧ p < q) ∨ (q < 0 ∧ q < p ∧ p < 0)

def vec (L : List (Bool × Bool)) : ℤ × ℤ := L.foldr act (1, 0)

def letter (x : Bool × Bool) : F2 := cond x.2 (FreeGroup.of x.1) (FreeGroup.of x.1)⁻¹

lemma mk_cons (x : Bool × Bool) (L : List (Bool × Bool)) :
    (FreeGroup.mk (x :: L) : F2) = letter x * FreeGroup.mk L := by
  rcases x with ⟨t, _ | _⟩
  · show _ = (FreeGroup.mk [(t, true)])⁻¹ * FreeGroup.mk L
    rw [FreeGroup.inv_mk, FreeGroup.mul_mk]; rfl
  · show _ = (FreeGroup.mk [(t, true)]) * FreeGroup.mk L
    rw [FreeGroup.mul_mk]; rfl

def Inv (L : List (Bool × Bool)) : Prop :=
  (∃ h : ℤ, (FreeGroup.mk L : F2) = kap ^ h ∧ (vec L).2 = 0 ∧ (vec L).1 ≠ 0) ∨
  (∃ h : ℤ, (FreeGroup.mk L : F2) = gb⁻¹ * kap ^ h ∧ (vec L).1 = (vec L).2 ∧ (vec L).2 ≠ 0) ∨
  (∃ h : ℤ, (FreeGroup.mk L : F2) = ga⁻¹ * kap ^ h ∧ (vec L).1 = -(vec L).2 ∧ (vec L).2 ≠ 0) ∨
  (∃ h : ℤ, (FreeGroup.mk L : F2) = ga⁻¹ * gb⁻¹ * kap ^ h ∧ (vec L).1 = 0 ∧ (vec L).2 ≠ 0) ∨
  (∃ x L', L = x :: L' ∧ Reg x (vec L))

lemma kap_id1 : gb⁻¹ * ga⁻¹ = ga⁻¹ * gb⁻¹ * kap⁻¹ := by
  simp only [kap]; group

lemma kap_id2 : gb * (ga⁻¹ * gb⁻¹) = ga⁻¹ * kap := by
  simp only [kap]; group

lemma inv_step (x : Bool × Bool) (L : List (Bool × Bool))
    (hred : FreeGroup.IsReduced (x :: L)) (hL : Inv L) : Inv (x :: L) := by
  have hv : vec (x :: L) = act x (vec L) := rfl
  have hm := mk_cons x L
  rcases hvec : vec L with ⟨p, q⟩
  rw [hvec] at hv
  unfold Inv
  rw [hv, hm]
  unfold Inv at hL
  rw [hvec] at hL
  simp only at hL
  rcases hL with ⟨h, e, h1, h2⟩ | ⟨h, e, h1, h2⟩ | ⟨h, e, h1, h2⟩ | ⟨h, e, h1, h2⟩ | ⟨y, L', e, hr⟩
  · -- cusp infinity
    rcases x with ⟨_ | _, _ | _⟩
    · -- b inverse : to cusp 1
      right; left; exact ⟨h, by rw [e]; rfl, by simp [act]; omega, by simp [act]; omega⟩
    · -- b : interior
      right; right; right; right; exact ⟨_, _, rfl, by simp [act, Reg]; omega⟩
    · -- a inverse : to cusp -1
      right; right; left; exact ⟨h, by rw [e]; rfl, by simp [act]; omega, by simp [act]; omega⟩
    · right; right; right; right; exact ⟨_, _, rfl, by simp [act, Reg]; omega⟩
  · -- cusp 1 : p = q
    rcases x with ⟨_ | _, _ | _⟩
    · right; right; right; right; exact ⟨_, _, rfl, by simp [act, Reg]; omega⟩
    · -- b : to infinity
      left; exact ⟨h, by rw [e]; simp [letter, gb], by simp [act]; omega, by simp [act]; omega⟩
    · -- a inverse : to cusp 0
      right; right; right; left
      exact ⟨h, by rw [e]; simp [letter, ga, mul_assoc], by simp [act]; omega, by simp [act]; omega⟩
    · right; right; right; right; exact ⟨_, _, rfl, by simp [act, Reg]; omega⟩
  · -- cusp -1 : p = -q
    rcases x with ⟨_ | _, _ | _⟩
    · -- b inverse : to cusp 0
      right; right; right; left
      refine ⟨h - 1, ?_, by simp [act]; omega, by simp [act]; omega⟩
      rw [e, zpow_sub_one]
      show gb⁻¹ * (ga⁻¹ * kap ^ h) = _
      rw [← mul_assoc, kap_id1]; group
    · right; right; right; right; exact ⟨_, _, rfl, by simp [act, Reg]; omega⟩
    · right; right; right; right; exact ⟨_, _, rfl, by simp [act, Reg]; omega⟩
    · -- a : to infinity
      left; exact ⟨h, by rw [e]; simp [letter, ga], by simp [act]; omega, by simp [act]; omega⟩
  · -- cusp 0 : p = 0
    rcases x with ⟨_ | _, _ | _⟩
    · right; right; right; right; exact ⟨_, _, rfl, by simp [act, Reg]; omega⟩
    · -- b : to cusp -1
      right; right; left
      refine ⟨h + 1, ?_, by simp [act]; omega, by simp [act]; omega⟩
      rw [e, zpow_add_one]
      show gb * (ga⁻¹ * gb⁻¹ * kap ^ h) = _
      rw [← mul_assoc, kap_id2]; group
    · right; right; right; right; exact ⟨_, _, rfl, by simp [act, Reg]; omega⟩
    · -- a : to cusp 1
      right; left
      exact ⟨h, by rw [e]; simp [letter, ga, mul_assoc], by simp [act]; omega, by simp [act]; omega⟩
  · -- interior
    subst e
    rw [FreeGroup.isReduced_cons_cons] at hred
    have hc := hred.1
    right; right; right; right
    refine ⟨_, _, rfl, ?_⟩
    rcases x with ⟨_ | _, _ | _⟩ <;> rcases y with ⟨_ | _, _ | _⟩ <;>
      simp [act, Reg] at hc hr ⊢ <;> omega

lemma inv_all : ∀ L : List (Bool × Bool), FreeGroup.IsReduced L → Inv L
  | [], _ => Or.inl ⟨0, by simp [FreeGroup.one_eq_mk], by simp [vec], by simp [vec]⟩
  | x :: L, h => inv_step x L h (inv_all L (List.IsChain.tail h))

abbrev SLZ := Matrix.SpecialLinearGroup (Fin 2) ℤ

def mA : SLZ := ⟨!![2, 1; 1, 1], by simp [Matrix.det_fin_two_of]⟩
def mB : SLZ := ⟨!![2, -1; -1, 1], by simp [Matrix.det_fin_two_of]⟩
def iota : F2 →* SLZ := FreeGroup.lift (fun t => cond t mA mB)

lemma sl_mul_00 {R : Type} [CommRing R] (M N : Matrix.SpecialLinearGroup (Fin 2) R) :
    (M * N).1 0 0 = M.1 0 0 * N.1 0 0 + M.1 0 1 * N.1 1 0 := by
  simp [Matrix.mul_apply, Fin.sum_univ_two]
lemma sl_mul_10 {R : Type} [CommRing R] (M N : Matrix.SpecialLinearGroup (Fin 2) R) :
    (M * N).1 1 0 = M.1 1 0 * N.1 0 0 + M.1 1 1 * N.1 1 0 := by
  simp [Matrix.mul_apply, Fin.sum_univ_two]
lemma sl_mul_01 {R : Type} [CommRing R] (M N : Matrix.SpecialLinearGroup (Fin 2) R) :
    (M * N).1 0 1 = M.1 0 0 * N.1 0 1 + M.1 0 1 * N.1 1 1 := by
  simp [Matrix.mul_apply, Fin.sum_univ_two]
lemma sl_mul_11 {R : Type} [CommRing R] (M N : Matrix.SpecialLinearGroup (Fin 2) R) :
    (M * N).1 1 1 = M.1 1 0 * N.1 0 1 + M.1 1 1 * N.1 1 1 := by
  simp [Matrix.mul_apply, Fin.sum_univ_two]

lemma sl_ext2 {R : Type} [CommRing R] (M N : Matrix.SpecialLinearGroup (Fin 2) R)
    (h00 : M.1 0 0 = N.1 0 0) (h01 : M.1 0 1 = N.1 0 1) (h10 : M.1 1 0 = N.1 1 0)
    (h11 : M.1 1 1 = N.1 1 1) : M = N := by
  apply Matrix.SpecialLinearGroup.ext
  intro i j
  fin_cases i <;> fin_cases j <;> assumption

lemma iota_ga : iota ga = mA := by
  unfold iota ga; rw [FreeGroup.lift_apply_of]; rfl
lemma iota_gb : iota gb = mB := by
  unfold iota gb; rw [FreeGroup.lift_apply_of]; rfl

lemma mA_val : mA.1 = !![2, 1; 1, 1] := rfl
lemma mB_val : mB.1 = !![2, -1; -1, 1] := rfl
lemma mAinv_val : (mA⁻¹).1 = !![1, -1; -1, 2] := by
  rw [Matrix.SpecialLinearGroup.coe_inv, mA_val, Matrix.adjugate_fin_two_of]
lemma mBinv_val : (mB⁻¹).1 = !![1, 1; 1, 2] := by
  rw [Matrix.SpecialLinearGroup.coe_inv, mB_val, Matrix.adjugate_fin_two_of]; simp

lemma iota_letter (x : Bool × Bool) (p q : ℤ) :
    ((iota (letter x)).1 0 0 * p + (iota (letter x)).1 0 1 * q,
      (iota (letter x)).1 1 0 * p + (iota (letter x)).1 1 1 * q) = act x (p, q) := by
  rcases x with ⟨_ | _, _ | _⟩
  · show ((iota gb⁻¹).1 0 0 * p + (iota gb⁻¹).1 0 1 * q,
      (iota gb⁻¹).1 1 0 * p + (iota gb⁻¹).1 1 1 * q) = _
    rw [map_inv, iota_gb, mBinv_val]
    simp [act]
  · show ((iota gb).1 0 0 * p + (iota gb).1 0 1 * q,
      (iota gb).1 1 0 * p + (iota gb).1 1 1 * q) = _
    rw [iota_gb, mB_val]
    simp [act]; ring
  · show ((iota ga⁻¹).1 0 0 * p + (iota ga⁻¹).1 0 1 * q,
      (iota ga⁻¹).1 1 0 * p + (iota ga⁻¹).1 1 1 * q) = _
    rw [map_inv, iota_ga, mAinv_val]
    simp [act]; ring
  · show ((iota ga).1 0 0 * p + (iota ga).1 0 1 * q,
      (iota ga).1 1 0 * p + (iota ga).1 1 1 * q) = _
    rw [iota_ga, mA_val]
    simp [act]

lemma iota_vec (L : List (Bool × Bool)) :
    ((iota (FreeGroup.mk L)).1 0 0, (iota (FreeGroup.mk L)).1 1 0) = vec L := by
  induction L with
  | nil => simp [vec, ← FreeGroup.one_eq_mk]
  | cons x L ih =>
    rw [mk_cons, map_mul, sl_mul_00, sl_mul_10]
    have : vec (x :: L) = act x (vec L) := rfl
    rw [this, ← ih, iota_letter]

lemma iota_kap : (iota kap).1 = !![-1, -6; 0, -1] := by
  unfold kap
  rw [map_mul, map_mul, map_mul, map_inv, map_inv, iota_ga, iota_gb]
  simp only [Matrix.SpecialLinearGroup.coe_mul, mA_val, mB_val, mAinv_val, mBinv_val]
  simp

lemma iota_kap_pow (n : ℕ) : ((iota kap) ^ n).1 = !![(-1 : ℤ) ^ n, (-1 : ℤ) ^ n * 6 * (n : ℤ); 0, (-1 : ℤ) ^ n] := by
  induction n with
  | zero => simp [Matrix.one_fin_two]
  | succ n ih =>
    rw [pow_succ, Matrix.SpecialLinearGroup.coe_mul, ih, iota_kap]
    simp
    ring_nf
    simp

lemma iota_kap_zpow (h : ℤ) : ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧
    (iota (kap ^ h)).1 = !![ε, ε * 6 * h; 0, ε] := by
  rcases Int.eq_nat_or_neg h with ⟨n, rfl | rfl⟩
  · refine ⟨(-1) ^ n, ?_, ?_⟩
    · rcases Nat.even_or_odd n with h | h <;> simp [h.neg_one_pow]
    · rw [zpow_natCast, map_pow, iota_kap_pow]
  · refine ⟨(-1) ^ n, ?_, ?_⟩
    · rcases Nat.even_or_odd n with h | h <;> simp [h.neg_one_pow]
    · rw [zpow_neg, zpow_natCast, map_inv, map_pow, Matrix.SpecialLinearGroup.coe_inv,
        iota_kap_pow, Matrix.adjugate_fin_two_of]
      simp

lemma alpha (w : F2) (hw : (iota w).1 1 0 = 0) : ∃ h : ℤ, w = kap ^ h := by
  have hI := inv_all w.toWord FreeGroup.isReduced_toWord
  have hv := iota_vec w.toWord
  rw [FreeGroup.mk_toWord] at hv
  rcases hvec : vec w.toWord with ⟨p, q⟩
  rw [hvec] at hv
  have hq : q = 0 := by
    have := congrArg Prod.snd hv
    simp at this; rw [← this]; exact hw
  unfold Inv at hI
  rw [hvec, FreeGroup.mk_toWord] at hI
  simp only at hI
  rcases hI with ⟨h, e, -, -⟩ | ⟨h, e, h1, h2⟩ | ⟨h, e, h1, h2⟩ | ⟨h, e, h1, h2⟩ | ⟨y, L', e, hr⟩
  · exact ⟨h, e⟩
  · omega
  · omega
  · omega
  · exfalso
    subst hq
    rcases y with ⟨_ | _, _ | _⟩ <;> simp [Reg] at hr


open OMA.S_mo_263382 in
lemma lift_rel (g : ℕ) {G : Type} [Group G] (f : Fin g ⊕ Fin g → G) (r : FreeGroup (Fin g ⊕ Fin g))
    (hr : r ∈ surfaceRelator g) :
    FreeGroup.lift f r = (List.ofFn fun i : Fin g =>
      f (Sum.inl i) * f (Sum.inr i) * (f (Sum.inl i))⁻¹ * (f (Sum.inr i))⁻¹).prod := by
  simp only [surfaceRelator, Set.mem_singleton_iff] at hr
  subst hr
  rw [map_list_prod, List.map_ofFn]
  congr 1
  apply congrArg
  funext i
  simp

open OMA.S_mo_263382 in
def homOf (g : ℕ) {G : Type} [Group G] (f : Fin g ⊕ Fin g → G)
    (h : (List.ofFn fun i : Fin g =>
      f (Sum.inl i) * f (Sum.inr i) * (f (Sum.inl i))⁻¹ * (f (Sum.inr i))⁻¹).prod = 1) :
    SurfaceGroup g →* G :=
  PresentedGroup.toGroup (f := f) (fun r hr => by rw [lift_rel g f r hr, h])

open OMA.S_mo_263382 in
lemma homOf_of (g : ℕ) {G : Type} [Group G] (f : Fin g ⊕ Fin g → G) (h) (x : Fin g ⊕ Fin g) :
    homOf g f h (PresentedGroup.of x) = f x :=
  PresentedGroup.toGroup.of _

open OMA.S_mo_263382 in
lemma surf_rel (g : ℕ) : (List.ofFn fun i : Fin g =>
    (PresentedGroup.of (Sum.inl i) : SurfaceGroup g) * PresentedGroup.of (Sum.inr i) *
      (PresentedGroup.of (Sum.inl i))⁻¹ * (PresentedGroup.of (Sum.inr i))⁻¹).prod = 1 := by
  have h := lift_rel g (fun x => (PresentedGroup.of x : SurfaceGroup g)) _ rfl
  have hl : (FreeGroup.lift fun x => (PresentedGroup.of x : SurfaceGroup g)) =
      PresentedGroup.mk (surfaceRelator g) := by
    ext x; simp [PresentedGroup.of]
  rw [← h, hl]
  exact PresentedGroup.one_of_mem (rels := surfaceRelator g) rfl

abbrev S2 := OMA.S_mo_263382.SurfaceGroup 2
def a1 : S2 := PresentedGroup.of (Sum.inl 0)
def b1 : S2 := PresentedGroup.of (Sum.inr 0)
def a2 : S2 := PresentedGroup.of (Sum.inl 1)
def b2 : S2 := PresentedGroup.of (Sum.inr 1)

lemma rel2 : a1 * b1 * a1⁻¹ * b1⁻¹ * (a2 * b2 * a2⁻¹ * b2⁻¹) = 1 := by
  have h := surf_rel 2
  simpa [List.ofFn_succ, a1, b1, a2, b2] using h

def al1 : F2 →* S2 := FreeGroup.lift (fun t => cond t a1 b1)
def al2 : F2 →* S2 := FreeGroup.lift (fun t => cond t b2 a2)
def al (i : Bool) : F2 →* S2 := cond i al2 al1

lemma al1_ga : al1 ga = a1 := by unfold al1 ga; rw [FreeGroup.lift_apply_of]; rfl
lemma al1_gb : al1 gb = b1 := by unfold al1 gb; rw [FreeGroup.lift_apply_of]; rfl
lemma al2_ga : al2 ga = b2 := by unfold al2 ga; rw [FreeGroup.lift_apply_of]; rfl
lemma al2_gb : al2 gb = a2 := by unfold al2 gb; rw [FreeGroup.lift_apply_of]; rfl

lemma al_kap1 : al2 kap = al1 kap := by
  unfold kap
  simp only [map_mul, map_inv, al1_ga, al1_gb, al2_ga, al2_gb]
  have h := rel2
  have h2 : a1 * b1 * a1⁻¹ * b1⁻¹ = (a2 * b2 * a2⁻¹ * b2⁻¹)⁻¹ := eq_inv_of_mul_eq_one_left h
  rw [h2]; group

lemma al_kap (i : Bool) (h : ℤ) : al i (kap ^ h) = al1 (kap ^ h) := by
  cases i
  · rfl
  · show al2 (kap ^ h) = al1 (kap ^ h)
    rw [map_zpow, map_zpow, al_kap1]

def NF (L : List (Bool × F2)) : Prop :=
  L.IsChain (fun x y => x.1 ≠ y.1) ∧ ∀ x ∈ L, (iota x.2).1 1 0 ≠ 0

def val (L : List (Bool × F2)) : S2 := (L.map (fun x => al x.1 x.2)).prod

lemma val_cons (x : Bool × F2) (L : List (Bool × F2)) : val (x :: L) = al x.1 x.2 * val L := by
  simp [val]

def InN (x : S2) : Prop := ∃ (h : ℤ) (L : List (Bool × F2)), NF L ∧ x = al1 (kap ^ h) * val L

lemma NF_tail (x : Bool × F2) (L : List (Bool × F2)) (h : NF (x :: L)) : NF L :=
  ⟨List.IsChain.tail h.1, fun y hy => h.2 y (List.mem_cons_of_mem _ hy)⟩

lemma N_mul (i : Bool) (f : F2) (x : S2) (hx : InN x) : InN (al i f * x) := by
  obtain ⟨h, L, hNF, rfl⟩ := hx
  have e : al i f * (al1 (kap ^ h) * val L) = al i (f * kap ^ h) * val L := by
    rw [← mul_assoc, ← al_kap i h, ← map_mul]
  rw [e]
  generalize f * kap ^ h = f'
  cases L with
  | nil =>
    by_cases hz : (iota f').1 1 0 = 0
    · obtain ⟨h', e'⟩ := alpha f' hz
      exact ⟨h', [], hNF, by rw [e', al_kap]⟩
    · refine ⟨0, [(i, f')], ⟨List.isChain_singleton _, ?_⟩, ?_⟩
      · intro x hx
        simp at hx; subst hx; exact hz
      · simp [val]
  | cons y L' =>
    rcases y with ⟨i', s⟩
    by_cases hi : i' = i
    · subst hi
      have e2 : al i' f' * val ((i', s) :: L') = al i' (f' * s) * val L' := by
        rw [val_cons, ← mul_assoc, ← map_mul]
      rw [e2]
      by_cases hz : (iota (f' * s)).1 1 0 = 0
      · obtain ⟨h', e'⟩ := alpha _ hz
        exact ⟨h', L', NF_tail _ _ hNF, by rw [e', al_kap]⟩
      · refine ⟨0, (i', f' * s) :: L', ⟨?_, ?_⟩, ?_⟩
        · have hc := hNF.1
          cases L' with
          | nil => exact List.isChain_singleton _
          | cons z L'' =>
            rw [List.isChain_cons_cons] at hc ⊢
            exact hc
        · intro x hx
          rcases List.mem_cons.mp hx with rfl | hx
          · exact hz
          · exact hNF.2 x (List.mem_cons_of_mem _ hx)
        · simp [val_cons]
    · by_cases hz : (iota f').1 1 0 = 0
      · obtain ⟨h', e'⟩ := alpha _ hz
        exact ⟨h', (i', s) :: L', hNF, by rw [e', al_kap]⟩
      · refine ⟨0, (i, f') :: (i', s) :: L', ⟨?_, ?_⟩, ?_⟩
        · rw [List.isChain_cons_cons]
          exact ⟨fun h => hi h.symm, hNF.1⟩
        · intro x hx
          rcases List.mem_cons.mp hx with rfl | hx
          · exact hz
          · exact hNF.2 x hx
        · simp [val_cons]

lemma S2_gen (x : Fin 2 ⊕ Fin 2) : ∃ (i : Bool) (f : F2), (PresentedGroup.of x : S2) = al i f := by
  rcases x with j | j <;> fin_cases j
  · exact ⟨false, ga, al1_ga.symm⟩
  · exact ⟨true, gb, al2_gb.symm⟩
  · exact ⟨false, gb, al1_gb.symm⟩
  · exact ⟨true, ga, al2_ga.symm⟩

lemma N_all (x : S2) : InN x := by
  induction x using PresentedGroup.induction_on with
  | H w =>
    have key : ∀ y : S2, InN y → InN (PresentedGroup.mk _ w * y) := by
      induction w using FreeGroup.induction_on with
      | C1 => intro y hy; simpa using hy
      | of x =>
        intro y hy
        obtain ⟨i, f, e⟩ := S2_gen x
        have : PresentedGroup.mk (OMA.S_mo_263382.surfaceRelator 2) (FreeGroup.of x) = al i f := e
        rw [this]; exact N_mul i f y hy
      | inv_of x _ =>
        intro y hy
        obtain ⟨i, f, e⟩ := S2_gen x
        have : PresentedGroup.mk (OMA.S_mo_263382.surfaceRelator 2) (FreeGroup.of x) = al i f := e
        rw [map_inv, this, ← map_inv]; exact N_mul i f⁻¹ y hy
      | mul x y hx hy =>
        intro z hz
        rw [map_mul, mul_assoc]; exact hx _ (hy _ hz)
    have := key 1 ⟨0, [], ⟨List.isChain_nil, by simp⟩, by simp [val]⟩
    simpa using this

abbrev SLR (R : Type) [CommRing R] := Matrix.SpecialLinearGroup (Fin 2) R

def cmapR (R : Type) [CommRing R] : SLZ →* SLR R :=
  Matrix.SpecialLinearGroup.map (Int.castRingHom R)
def iotaR (R : Type) [CommRing R] : F2 →* SLR R := (cmapR R).comp iota
lemma iotaR_entry (R : Type) [CommRing R] (s : F2) (i j : Fin 2) :
    (iotaR R s).1 i j = (((iota s).1 i j : ℤ) : R) := rfl

def ER {R : Type} [CommRing R] (t : R) : SLR R :=
  ⟨!![1, 12 * t; 0, 1], by simp [Matrix.det_fin_two_of]⟩
lemma ER_val {R : Type} [CommRing R] (t : R) : (ER t).1 = !![1, 12 * t; 0, 1] := rfl
lemma ERinv_val {R : Type} [CommRing R] (t : R) : ((ER t)⁻¹).1 = !![1, -(12 * t); 0, 1] := by
  rw [Matrix.SpecialLinearGroup.coe_inv, ER_val, Matrix.adjugate_fin_two_of]; simp

lemma conj_rel {G : Type} [Group G] (A B E : G)
    (h : (A * B * A⁻¹ * B⁻¹) * E = E * (A * B * A⁻¹ * B⁻¹)) :
    A * B * A⁻¹ * B⁻¹ * (E * B * E⁻¹ * (E * A * E⁻¹) * (E * B * E⁻¹)⁻¹ * (E * A * E⁻¹)⁻¹) = 1 := by
  have h1 : E * B * E⁻¹ * (E * A * E⁻¹) * (E * B * E⁻¹)⁻¹ * (E * A * E⁻¹)⁻¹ =
      E * (A * B * A⁻¹ * B⁻¹)⁻¹ * E⁻¹ := by group
  have h2 : (A * B * A⁻¹ * B⁻¹)⁻¹ * E = E * (A * B * A⁻¹ * B⁻¹)⁻¹ := by
    rw [inv_mul_eq_iff_eq_mul, ← mul_assoc, h, mul_assoc, mul_inv_cancel, mul_one]
  rw [h1, ← h2]; group

def fPhi {R : Type} [CommRing R] (t : R) : Fin 2 ⊕ Fin 2 → SLR R
  | Sum.inl i => if i = 0 then iotaR R ga else ER t * iotaR R gb * (ER t)⁻¹
  | Sum.inr i => if i = 0 then iotaR R gb else ER t * iotaR R ga * (ER t)⁻¹

lemma iotaR_kap_comm {R : Type} [CommRing R] (t : R) :
    iotaR R kap * ER t = ER t * iotaR R kap := by
  apply sl_ext2 <;>
    (simp [sl_mul_00, sl_mul_01, sl_mul_10, sl_mul_11, iotaR_entry, iota_kap, ER_val]; try ring)

lemma fPhi_rel {R : Type} [CommRing R] (t : R) : (List.ofFn fun i : Fin 2 =>
    fPhi t (Sum.inl i) * fPhi t (Sum.inr i) * (fPhi t (Sum.inl i))⁻¹ *
      (fPhi t (Sum.inr i))⁻¹).prod = 1 := by
  have hc : (iotaR R ga * iotaR R gb * (iotaR R ga)⁻¹ * (iotaR R gb)⁻¹) * ER t =
      ER t * (iotaR R ga * iotaR R gb * (iotaR R ga)⁻¹ * (iotaR R gb)⁻¹) := by
    have := iotaR_kap_comm t
    simpa only [kap, map_mul, map_inv] using this
  have := conj_rel (iotaR R ga) (iotaR R gb) (ER t) hc
  simpa [List.ofFn_succ, fPhi] using this

def Phi {R : Type} [CommRing R] (t : R) : S2 →* SLR R := homOf 2 (fPhi t) (fPhi_rel t)

def Ei {R : Type} [CommRing R] (t : R) (i : Bool) : SLR R := cond i (ER t) 1

lemma Phi_al1 {R : Type} [CommRing R] (t : R) (f : F2) : Phi t (al1 f) = iotaR R f := by
  have : (Phi t).comp al1 = iotaR R := by
    refine FreeGroup.ext_hom _ _ (fun b => ?_)
    cases b
    · show Phi t (al1 gb) = iotaR R gb
      rw [al1_gb]; exact homOf_of 2 (fPhi t) _ (Sum.inr 0)
    · show Phi t (al1 ga) = iotaR R ga
      rw [al1_ga]; exact homOf_of 2 (fPhi t) _ (Sum.inl 0)
  exact congrArg (fun g => g f) this

lemma Phi_al2 {R : Type} [CommRing R] (t : R) (f : F2) :
    Phi t (al2 f) = ER t * iotaR R f * (ER t)⁻¹ := by
  have : (Phi t).comp al2 = (MulAut.conj (ER t)).toMonoidHom.comp (iotaR R) := by
    refine FreeGroup.ext_hom _ _ (fun b => ?_)
    cases b
    · show Phi t (al2 gb) = ER t * iotaR R gb * (ER t)⁻¹
      rw [al2_gb]; exact homOf_of 2 (fPhi t) _ (Sum.inl 1)
    · show Phi t (al2 ga) = ER t * iotaR R ga * (ER t)⁻¹
      rw [al2_ga]; exact homOf_of 2 (fPhi t) _ (Sum.inr 1)
  exact congrArg (fun g => g f) this

lemma Phi_al {R : Type} [CommRing R] (t : R) (i : Bool) (f : F2) :
    Phi t (al i f) = Ei t i * iotaR R f * (Ei t i)⁻¹ := by
  cases i
  · show Phi t (al1 f) = 1 * iotaR R f * 1⁻¹
    rw [Phi_al1]; simp
  · exact Phi_al2 t f

lemma iotaX_entry (s : F2) (i j : Fin 2) :
    (iotaR (Polynomial ℤ) s).1 i j = Polynomial.C ((iota s).1 i j) := by
  rw [iotaR_entry]; exact (eq_intCast Polynomial.C _).symm

open Polynomial in
lemma deg_step (u v : ℤ[X]) (k : ℕ) (hv : v.degree = (k : ℕ)) (hu : u.degree ≤ (k : ℕ))
    (c r p q s : ℤ) (hc : c ≠ 0) (hr : r ≠ 0) :
    (C r * (u + C c * X * v) + C s * v).degree = ((k + 1 : ℕ) : WithBot ℕ) ∧
    (C p * (u + C c * X * v) + C q * v).degree ≤ ((k + 1 : ℕ) : WithBot ℕ) := by
  have h1 : (C c * X * v).degree = ((k + 1 : ℕ) : WithBot ℕ) := by
    rw [degree_mul, degree_C_mul_X hc, hv]; push_cast; ring
  have hkk : ((k : ℕ) : WithBot ℕ) < ((k + 1 : ℕ) : WithBot ℕ) := by
    exact_mod_cast Nat.lt_succ_self k
  have hlt : u.degree < (C c * X * v).degree := by
    rw [h1]; exact lt_of_le_of_lt hu hkk
  have h2 : (u + C c * X * v).degree = ((k + 1 : ℕ) : WithBot ℕ) := by
    rw [degree_add_eq_right_of_degree_lt hlt, h1]
  have h4 : ∀ t : ℤ, (C t * v).degree ≤ (k : ℕ) := by
    intro t
    calc (C t * v).degree ≤ (C t).degree + v.degree := degree_mul_le _ _
      _ ≤ 0 + (k : ℕ) := add_le_add degree_C_le hv.le
      _ = (k : ℕ) := zero_add _
  have h5 : ∀ t : ℤ, (C t * (u + C c * X * v)).degree ≤ ((k + 1 : ℕ) : WithBot ℕ) := by
    intro t
    calc (C t * (u + C c * X * v)).degree
        ≤ (C t).degree + (u + C c * X * v).degree := degree_mul_le _ _
      _ ≤ 0 + ((k + 1 : ℕ) : WithBot ℕ) := add_le_add degree_C_le h2.le
      _ = ((k + 1 : ℕ) : WithBot ℕ) := zero_add _
  constructor
  · have h3 : (C r * (u + C c * X * v)).degree = ((k + 1 : ℕ) : WithBot ℕ) := by
      rw [degree_C_mul hr, h2]
    rw [degree_add_eq_left_of_degree_lt, h3]
    rw [h3]; exact lt_of_le_of_lt (h4 s) hkk
  · exact (degree_add_le _ _).trans (max_le (h5 p) ((h4 q).trans hkk.le))

lemma Ei_entries {R : Type} [CommRing R] (t : R) (i : Bool) :
    (Ei t i).1 0 0 = 1 ∧ (Ei t i).1 1 0 = 0 ∧ (Ei t i).1 1 1 = 1 := by
  cases i <;> simp [Ei, ER_val]

lemma Ei_inv_entries {R : Type} [CommRing R] (t : R) (i : Bool) :
    ((Ei t i)⁻¹).1 0 0 = 1 ∧ ((Ei t i)⁻¹).1 1 0 = 0 := by
  cases i
  · simp [Ei]
  · show ((ER t)⁻¹).1 0 0 = 1 ∧ ((ER t)⁻¹).1 1 0 = 0
    rw [ERinv_val]; simp

open Polynomial in
lemma Ei_trans (i i' : Bool) (h : i ≠ i') : ∃ c : ℤ, c ≠ 0 ∧
    ((Ei (X : ℤ[X]) i)⁻¹ * Ei X i').1 0 0 = 1 ∧ ((Ei (X : ℤ[X]) i)⁻¹ * Ei X i').1 0 1 = C c * X ∧
    ((Ei (X : ℤ[X]) i)⁻¹ * Ei X i').1 1 0 = 0 ∧ ((Ei (X : ℤ[X]) i)⁻¹ * Ei X i').1 1 1 = 1 := by
  cases i <;> cases i'
  · exact absurd rfl h
  · refine ⟨12, by norm_num, ?_⟩
    show ((1 : SLR ℤ[X])⁻¹ * ER X).1 0 0 = 1 ∧ ((1 : SLR ℤ[X])⁻¹ * ER X).1 0 1 = C 12 * X ∧
      ((1 : SLR ℤ[X])⁻¹ * ER X).1 1 0 = 0 ∧ ((1 : SLR ℤ[X])⁻¹ * ER X).1 1 1 = 1
    rw [inv_one, one_mul, ER_val]; simp
  · refine ⟨-12, by norm_num, ?_⟩
    show ((ER (X : ℤ[X]))⁻¹ * (1 : SLR ℤ[X])).1 0 0 = 1 ∧
      ((ER (X : ℤ[X]))⁻¹ * (1 : SLR ℤ[X])).1 0 1 = C (-12) * X ∧
      ((ER (X : ℤ[X]))⁻¹ * (1 : SLR ℤ[X])).1 1 0 = 0 ∧
      ((ER (X : ℤ[X]))⁻¹ * (1 : SLR ℤ[X])).1 1 1 = 1
    rw [mul_one, ERinv_val]; simp
  · exact absurd rfl h

lemma val_cons2 (i : Bool) (s : F2) (L : List (Bool × F2)) :
    val ((i, s) :: L) = al i s * val L := val_cons _ _

open Polynomial in
lemma deg_main : ∀ (L' : List (Bool × F2)) (i : Bool) (s : F2), NF ((i, s) :: L') →
    (((Ei (X : ℤ[X]) i)⁻¹ * Phi X (val ((i, s) :: L'))).1 1 0).degree = ((L'.length : ℕ) : WithBot ℕ) ∧
    (((Ei (X : ℤ[X]) i)⁻¹ * Phi X (val ((i, s) :: L'))).1 0 0).degree ≤ ((L'.length : ℕ) : WithBot ℕ) := by
  intro L'
  induction L' with
  | nil =>
    intro i s h
    have hr : (iota s).1 1 0 ≠ 0 := h.2 (i, s) (by simp)
    have e : (Ei (X : ℤ[X]) i)⁻¹ * Phi X (val [(i, s)]) = iotaR ℤ[X] s * (Ei X i)⁻¹ := by
      rw [val_cons2, show val [] = 1 from rfl, mul_one, Phi_al]; group
    rw [e, sl_mul_10, sl_mul_00]
    obtain ⟨h1, h2⟩ := Ei_inv_entries (X : ℤ[X]) i
    rw [h1, h2]
    simp only [mul_one, mul_zero, add_zero, iotaX_entry, List.length_nil]
    exact ⟨degree_C hr, degree_C_le⟩
  | cons y L'' ih =>
    intro i s h
    rcases y with ⟨i', s'⟩
    have hr : (iota s).1 1 0 ≠ 0 := h.2 (i, s) (by simp)
    have hii : i ≠ i' := (List.isChain_cons_cons.mp h.1).1
    obtain ⟨ih1, ih2⟩ := ih i' s' (NF_tail _ _ h)
    obtain ⟨c, hc, t00, t01, t10, t11⟩ := Ei_trans i i' hii
    have e : (Ei (X : ℤ[X]) i)⁻¹ * Phi X (val ((i, s) :: (i', s') :: L'')) =
        iotaR ℤ[X] s * (((Ei X i)⁻¹ * Ei X i') * ((Ei X i')⁻¹ * Phi X (val ((i', s') :: L'')))) := by
      rw [val_cons2, map_mul, Phi_al]; group
    rw [e]
    generalize (Ei (X : ℤ[X]) i')⁻¹ * Phi X (val ((i', s') :: L'')) = Q' at ih1 ih2 ⊢
    generalize (Ei (X : ℤ[X]) i)⁻¹ * Ei X i' = T at t00 t01 t10 t11 ⊢
    simp only [sl_mul_10, sl_mul_00, t00, t01, t10, t11, one_mul, zero_mul, zero_add, iotaX_entry]
    exact deg_step _ _ _ ih1 ih2 c _ _ _ _ hc hr

open Polynomial in
lemma S2_main (x : S2) (hx : x ≠ 1) :
    (Phi (X : ℤ[X]) x).1 1 0 ≠ 0 ∨ (Phi (X : ℤ[X]) x).1 0 1 ≠ 0 := by
  obtain ⟨h, L, hNF, rfl⟩ := N_all x
  obtain ⟨ε, hε, hk⟩ := iota_kap_zpow h
  have hε0 : ε ≠ 0 := by rcases hε with rfl | rfl <;> norm_num
  have hP : Phi (X : ℤ[X]) (al1 (kap ^ h)) = iotaR ℤ[X] (kap ^ h) := Phi_al1 _ _
  cases L with
  | nil =>
    right
    have hh : h ≠ 0 := by
      rintro rfl; apply hx; simp [val]
    rw [show val [] = 1 from rfl, mul_one, hP, iotaX_entry, hk]
    simp
    exact ⟨hε0, hh⟩
  | cons y L' =>
    left
    rcases y with ⟨i, s⟩
    obtain ⟨d1, -⟩ := deg_main L' i s hNF
    have e : Phi (X : ℤ[X]) (al1 (kap ^ h) * val ((i, s) :: L')) =
        iotaR ℤ[X] (kap ^ h) * (Ei X i * ((Ei X i)⁻¹ * Phi X (val ((i, s) :: L')))) := by
      rw [map_mul, hP]; group
    rw [e]
    generalize (Ei (X : ℤ[X]) i)⁻¹ * Phi X (val ((i, s) :: L')) = Q at d1 ⊢
    obtain ⟨e00, e10, e11⟩ := Ei_entries (X : ℤ[X]) i
    rw [sl_mul_10, sl_mul_10, e10, e11, iotaX_entry, iotaX_entry, hk]
    simp
    refine ⟨hε0, ?_⟩
    intro hz; rw [hz] at d1; simp at d1

def k2 : F2 := kap * kap

def fphi (n : ℕ) : Fin 2 ⊕ Fin 2 → F2
  | Sum.inl i => if i = 0 then ga else k2 ^ n * gb * (k2 ^ n)⁻¹
  | Sum.inr i => if i = 0 then gb else k2 ^ n * ga * (k2 ^ n)⁻¹

lemma fphi_rel (n : ℕ) : (List.ofFn fun i : Fin 2 =>
    fphi n (Sum.inl i) * fphi n (Sum.inr i) * (fphi n (Sum.inl i))⁻¹ *
      (fphi n (Sum.inr i))⁻¹).prod = 1 := by
  have hc : (ga * gb * ga⁻¹ * gb⁻¹) * k2 ^ n = k2 ^ n * (ga * gb * ga⁻¹ * gb⁻¹) := by
    have h1 : Commute kap (k2 ^ n) :=
      ((Commute.refl kap).mul_right (Commute.refl kap)).pow_right n
    exact h1.eq
  have := conj_rel ga gb (k2 ^ n) hc
  simpa [List.ofFn_succ, fphi] using this

def phi (n : ℕ) : S2 →* F2 := homOf 2 (fphi n) (fphi_rel n)

lemma phi_of (n : ℕ) (x : Fin 2 ⊕ Fin 2) : phi n (PresentedGroup.of x) = fphi n x :=
  homOf_of 2 _ _ x

lemma Phi_of {R : Type} [CommRing R] (t : R) (x : Fin 2 ⊕ Fin 2) :
    Phi t (PresentedGroup.of x) = fPhi t x :=
  homOf_of 2 _ _ x

lemma Phi_nat {R R' : Type} [CommRing R] [CommRing R'] (f : R →+* R') (t : R) :
    (Matrix.SpecialLinearGroup.map f).comp (Phi t) = Phi (f t) := by
  have h1 : ∀ w : F2, Matrix.SpecialLinearGroup.map f (iotaR R w) = iotaR R' w := by
    intro w
    apply Matrix.SpecialLinearGroup.ext
    intro i j
    show f ((((iota w).1 i j : ℤ) : R)) = (((iota w).1 i j : ℤ) : R')
    exact map_intCast f _
  have h2 : Matrix.SpecialLinearGroup.map f (ER t) = ER (f t) := by
    apply sl_ext2 <;> simp [ER_val, map_ofNat]
  apply PresentedGroup.ext
  intro x
  show Matrix.SpecialLinearGroup.map f (Phi t (PresentedGroup.of x)) =
    Phi (f t) (PresentedGroup.of x)
  rw [Phi_of, Phi_of]
  rcases x with j | j <;> fin_cases j <;> simp [fPhi, h1, h2]

lemma iota_k2_pow (n : ℕ) : ((iota k2) ^ n).1 = !![1, 12 * (n : ℤ); 0, 1] := by
  have hk : (iota k2).1 = !![1, 12; 0, 1] := by
    unfold k2
    rw [map_mul, Matrix.SpecialLinearGroup.coe_mul, iota_kap]
    simp
  induction n with
  | zero => simp [Matrix.one_fin_two]
  | succ n ih =>
    rw [pow_succ, Matrix.SpecialLinearGroup.coe_mul, ih, hk]
    simp
    ring

lemma Phi_int (n : ℕ) : Phi (R := ℤ) (n : ℤ) = iota.comp (phi n) := by
  have h1 : ∀ w : F2, iotaR ℤ w = iota w := by
    intro w
    apply Matrix.SpecialLinearGroup.ext
    intro i j
    exact Int.cast_id
  have h2 : ER (n : ℤ) = (iota k2) ^ n := by
    apply Matrix.SpecialLinearGroup.ext
    intro i j
    rw [iota_k2_pow, ER_val]
  apply PresentedGroup.ext
  intro x
  show Phi (n : ℤ) (PresentedGroup.of x) = iota (phi n (PresentedGroup.of x))
  rw [Phi_of, phi_of]
  rcases x with j | j <;> fin_cases j <;> simp [fPhi, fphi, h1, h2]

open Polynomial in
lemma ev_entry (n : ℕ) (x : S2) (i j : Fin 2) :
    (iota (phi n x)).1 i j = eval (n : ℤ) ((Phi (X : ℤ[X]) x).1 i j) := by
  have h : (Matrix.SpecialLinearGroup.map (evalRingHom (n : ℤ))) (Phi (X : ℤ[X]) x) =
      Phi (R := ℤ) (n : ℤ) x := by
    have := Phi_nat (evalRingHom (n : ℤ)) (X : ℤ[X])
    simp only [coe_evalRingHom, eval_X] at this
    exact congrArg (fun g => g x) this
  rw [Phi_int] at h
  have h3 := congrArg (fun M : SLZ => M.1 i j) h
  exact h3.symm

open Polynomial in
lemma S2_frf (X' : Finset S2) : ∃ n : ℕ, ∀ x ∈ X', x ≠ 1 → phi n x ≠ 1 := by
  classical
  let px : S2 → ℤ[X] := fun x =>
    if (Phi (X : ℤ[X]) x).1 1 0 ≠ 0 then (Phi (X : ℤ[X]) x).1 1 0 else (Phi (X : ℤ[X]) x).1 0 1
  have hpx : ∀ x, x ≠ 1 → px x ≠ 0 := by
    intro x hx
    by_cases h' : (Phi (X : ℤ[X]) x).1 1 0 ≠ 0
    · simp only [px, if_pos h']; exact h'
    · simp only [px, if_neg h']
      rcases S2_main x hx with h | h
      · exact absurd h h'
      · exact h
  let P : ℤ[X] := ∏ x ∈ X'.filter (· ≠ 1), px x
  have hP : P ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun x hx => hpx x (Finset.mem_filter.mp hx).2)
  have hex : ∃ n : ℕ, P.eval (n : ℤ) ≠ 0 := by
    by_contra hcon
    simp only [not_exists, not_not] at hcon
    apply hP
    apply Polynomial.eq_zero_of_infinite_isRoot
    apply Set.Infinite.mono (s := Set.range (fun n : ℕ => (n : ℤ)))
    · rintro _ ⟨n, rfl⟩; exact hcon n
    · exact Set.infinite_range_of_injective Nat.cast_injective
  obtain ⟨n, hn⟩ := hex
  refine ⟨n, fun x hxX hx1 hφ => ?_⟩
  have hfac : (px x).eval (n : ℤ) ≠ 0 := by
    intro h0
    apply hn
    rw [Polynomial.eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_filter.mpr ⟨hxX, hx1⟩) h0
  have hev := ev_entry n x
  rw [hφ, map_one] at hev
  apply hfac
  by_cases h' : (Phi (X : ℤ[X]) x).1 1 0 ≠ 0
  · simp only [px, if_pos h']; rw [← hev]; simp
  · simp only [px, if_neg h']; rw [← hev]; simp

lemma phi_surj (n : ℕ) (H : Subgroup S2) (ha : a1 ∈ H) (hb : b1 ∈ H) (w : F2) :
    ∃ x ∈ H, phi n x = w := by
  induction w using FreeGroup.induction_on with
  | C1 => exact ⟨1, H.one_mem, map_one _⟩
  | of t =>
    cases t
    · exact ⟨b1, hb, phi_of n (Sum.inr 0)⟩
    · exact ⟨a1, ha, phi_of n (Sum.inl 0)⟩
  | inv_of t ih =>
    obtain ⟨x, hx, e⟩ := ih
    exact ⟨x⁻¹, H.inv_mem hx, by rw [map_inv, e]⟩
  | mul x y hx hy =>
    obtain ⟨x', hx', ex⟩ := hx
    obtain ⟨y', hy', ey⟩ := hy
    exact ⟨x' * y', H.mul_mem hx' hy', by rw [map_mul, ex, ey]⟩

open OMA.S_mo_263382 in
def Yg (g : ℕ) (k : ℕ) : SurfaceGroup g :=
  if h : k < g then PresentedGroup.of (Sum.inl ⟨k, h⟩) else 1

open OMA.S_mo_263382 in
def Zg (g : ℕ) (k : ℕ) : SurfaceGroup g :=
  if h : k < g then PresentedGroup.of (Sum.inr ⟨k, h⟩) else 1

open OMA.S_mo_263382 in
def Cm (g : ℕ) (k : ℕ) : SurfaceGroup g := Yg g k * Zg g k * (Yg g k)⁻¹ * (Zg g k)⁻¹

def prodTo {G : Type} [Monoid G] (f : ℕ → G) : ℕ → G
  | 0 => 1
  | (k + 1) => prodTo f k * f k

lemma ofFn_prod {G : Type} [Monoid G] (f : ℕ → G) (n : ℕ) :
    (List.ofFn (fun i : Fin n => f i)).prod = prodTo f n := by
  induction n with
  | zero => simp [prodTo]
  | succ n ih =>
    rw [List.ofFn_succ', List.concat_eq_append, List.prod_append, prodTo]
    simp [ih]

lemma prodTo_succ' {G : Type} [Monoid G] (f : ℕ → G) (n : ℕ) :
    prodTo f (n + 1) = f 0 * prodTo (fun l => f (l + 1)) n := by
  induction n with
  | zero => simp [prodTo]
  | succ n ih =>
    show prodTo f (n + 1) * f (n + 1) = f 0 * (prodTo (fun l => f (l + 1)) n * f (n + 1))
    rw [ih, mul_assoc]

open OMA.S_mo_263382 in
lemma Yg_of (g : ℕ) (i : Fin g) : Yg g i = PresentedGroup.of (Sum.inl i) := by
  simp [Yg, i.2]

open OMA.S_mo_263382 in
lemma Zg_of (g : ℕ) (i : Fin g) : Zg g i = PresentedGroup.of (Sum.inr i) := by
  simp [Zg, i.2]

lemma surf_rel' (g : ℕ) : prodTo (Cm g) g = 1 := by
  rw [← ofFn_prod]
  have e : (fun i : Fin g => Cm g i) = fun i : Fin g =>
      (PresentedGroup.of (Sum.inl i) : OMA.S_mo_263382.SurfaceGroup g) * PresentedGroup.of (Sum.inr i) *
        (PresentedGroup.of (Sum.inl i))⁻¹ * (PresentedGroup.of (Sum.inr i))⁻¹ := by
    funext i
    simp only [Cm, Yg_of, Zg_of]
  rw [e]
  exact surf_rel g

def jY (m k : ℕ) : S2 := if k = 0 then a2 ^ (m + 1) else a2 ^ (k - 1) * a1 * (a2 ^ (k - 1))⁻¹
def jZ (_m k : ℕ) : S2 := if k = 0 then b2 else a2 ^ (k - 1) * b1 * (a2 ^ (k - 1))⁻¹

def fj (m : ℕ) : Fin (m + 2) ⊕ Fin (m + 2) → S2
  | Sum.inl i => jY m i
  | Sum.inr i => jZ m i

lemma tele {G : Type} [Group G] (u v : G) (k : ℕ) :
    prodTo (fun l => u ^ l * (v * u * v⁻¹ * u⁻¹) * (u ^ l)⁻¹) k = v * u ^ k * v⁻¹ * (u ^ k)⁻¹ := by
  induction k with
  | zero => simp [prodTo]
  | succ k ih => rw [prodTo, ih, pow_succ]; group

lemma fj_rel (m : ℕ) : (List.ofFn fun i : Fin (m + 2) =>
    fj m (Sum.inl i) * fj m (Sum.inr i) * (fj m (Sum.inl i))⁻¹ * (fj m (Sum.inr i))⁻¹).prod = 1 := by
  refine Eq.trans (ofFn_prod (fun k : ℕ => jY m k * jZ m k * (jY m k)⁻¹ * (jZ m k)⁻¹) (m + 2)) ?_
  rw [prodTo_succ']
  have hr : a1 * b1 * a1⁻¹ * b1⁻¹ = b2 * a2 * b2⁻¹ * a2⁻¹ := by
    have h := rel2
    rw [eq_inv_of_mul_eq_one_left h]; group
  have h1 : (fun l => jY m (l + 1) * jZ m (l + 1) * (jY m (l + 1))⁻¹ * (jZ m (l + 1))⁻¹) =
      fun l => a2 ^ l * (b2 * a2 * b2⁻¹ * a2⁻¹) * (a2 ^ l)⁻¹ := by
    funext l
    simp only [jY, jZ, Nat.succ_ne_zero, if_false, Nat.add_sub_cancel]
    rw [← hr]; group
  rw [h1, tele]
  simp only [jY, jZ, if_true]
  group

open OMA.S_mo_263382 in
def jhom (m : ℕ) : SurfaceGroup (m + 2) →* S2 := homOf (m + 2) (fj m) (fj_rel m)

def fiberMul {m : ℕ} {G : Type} [Group G] (u : Fin (m + 1) → G) : Equiv.Perm (Fin (m + 1) × G) where
  toFun p := (p.1, u p.1 * p.2)
  invFun p := (p.1, (u p.1)⁻¹ * p.2)
  left_inv := by intro p; simp
  right_inv := by intro p; simp

def rot {m : ℕ} {G : Type} [Group G] (y : G) : Equiv.Perm (Fin (m + 1) × G) where
  toFun p := (p.1 - 1, if p.1 = 0 then y * p.2 else p.2)
  invFun p := (p.1 + 1, if p.1 + 1 = 0 then y⁻¹ * p.2 else p.2)
  left_inv := by
    rintro ⟨i, s⟩
    show ((i - 1) + 1, if i - 1 + 1 = 0 then y⁻¹ * (if i = 0 then y * s else s)
      else (if i = 0 then y * s else s)) = (i, s)
    rw [sub_add_cancel]
    split_ifs <;> simp
  right_inv := by
    rintro ⟨i, s⟩
    show ((i + 1) - 1, if i + 1 = 0 then y * (if i + 1 = 0 then y⁻¹ * s else s)
      else (if i + 1 = 0 then y⁻¹ * s else s)) = (i, s)
    rw [add_sub_cancel_right]
    split_ifs <;> simp

lemma fiberMul_apply {m : ℕ} {G : Type} [Group G] (u : Fin (m + 1) → G) (i : Fin (m + 1)) (s : G) :
    fiberMul u (i, s) = (i, u i * s) := rfl
lemma fiberMul_inv_apply {m : ℕ} {G : Type} [Group G] (u : Fin (m + 1) → G) (i : Fin (m + 1))
    (s : G) : (fiberMul u)⁻¹ (i, s) = (i, (u i)⁻¹ * s) := rfl
lemma rot_apply {m : ℕ} {G : Type} [Group G] (y : G) (i : Fin (m + 1)) (s : G) :
    rot y (i, s) = (i - 1, if i = 0 then y * s else s) := rfl
lemma rot_inv_apply {m : ℕ} {G : Type} [Group G] (y : G) (i : Fin (m + 1)) (s : G) :
    (rot y)⁻¹ (i, s) = (i + 1, if i + 1 = 0 then y⁻¹ * s else s) := rfl

open OMA.S_mo_263382 in
def Bf (g : ℕ) : ℕ → SurfaceGroup g
  | 0 => Zg g 0
  | (k + 1) => (Cm g (k + 1))⁻¹ * Bf g k

lemma Bf_inv (g : ℕ) (k : ℕ) :
    (Bf g k)⁻¹ = (Zg g 0)⁻¹ * prodTo (fun l => Cm g (l + 1)) k := by
  induction k with
  | zero => simp [Bf, prodTo]
  | succ k ih => rw [Bf, mul_inv_rev, ih, prodTo, inv_inv, mul_assoc]

open OMA.S_mo_263382 in
def fpsi (m : ℕ) : Fin 2 ⊕ Fin 2 → Equiv.Perm (Fin (m + 1) × SurfaceGroup (m + 2))
  | Sum.inl i => if i = 0 then fiberMul (fun i => Yg (m + 2) (i.val + 1)) else rot (Yg (m + 2) 0)
  | Sum.inr i => if i = 0 then fiberMul (fun i => Zg (m + 2) (i.val + 1))
      else fiberMul (fun i => Bf (m + 2) i.val)

lemma psi_core (m : ℕ) :
    (fiberMul (fun i : Fin (m + 1) => Yg (m + 2) (i.val + 1))) *
      (fiberMul (fun i : Fin (m + 1) => Zg (m + 2) (i.val + 1))) *
      (fiberMul (fun i : Fin (m + 1) => Yg (m + 2) (i.val + 1)))⁻¹ *
      (fiberMul (fun i : Fin (m + 1) => Zg (m + 2) (i.val + 1)))⁻¹ *
      (rot (Yg (m + 2) 0) * fiberMul (fun i : Fin (m + 1) => Bf (m + 2) i.val) *
        (rot (Yg (m + 2) 0))⁻¹ * (fiberMul (fun i : Fin (m + 1) => Bf (m + 2) i.val))⁻¹) = 1 := by
  have key : Cm (m + 2) (m + 1) *
      (Cm (m + 2) 0 * prodTo (fun l => Cm (m + 2) (l + 1)) m) = 1 := by
    have h := surf_rel' (m + 2)
    rw [prodTo_succ'] at h
    have h' : (Cm (m + 2) 0 * prodTo (fun l => Cm (m + 2) (l + 1)) m) * Cm (m + 2) (m + 1) = 1 := by
      rw [mul_assoc]; exact h
    calc Cm (m + 2) (m + 1) * (Cm (m + 2) 0 * prodTo (fun l => Cm (m + 2) (l + 1)) m)
        = Cm (m + 2) (m + 1) * ((Cm (m + 2) 0 * prodTo (fun l => Cm (m + 2) (l + 1)) m) *
            Cm (m + 2) (m + 1)) * (Cm (m + 2) (m + 1))⁻¹ := by group
      _ = 1 := by rw [h']; group
  refine Equiv.ext (fun p => ?_)
  rcases p with ⟨i, s⟩
  simp only [Equiv.Perm.coe_mul, Function.comp_apply, Equiv.Perm.coe_one, id, fiberMul_apply,
    fiberMul_inv_apply, rot_apply, rot_inv_apply]
  rw [add_sub_cancel_right]
  by_cases hl : i = Fin.last m
  · subst hl
    simp only [Fin.last_add_one, if_true, Fin.val_last, Fin.val_zero]
    refine Prod.ext rfl ?_
    show Yg (m + 2) (m + 1) * (Zg (m + 2) (m + 1) * ((Yg (m + 2) (m + 1))⁻¹ *
      ((Zg (m + 2) (m + 1))⁻¹ * (Yg (m + 2) 0 * (Bf (m + 2) 0 * ((Yg (m + 2) 0)⁻¹ *
        ((Bf (m + 2) m)⁻¹ * s))))))) = s
    rw [Bf_inv, show Bf (m + 2) 0 = Zg (m + 2) 0 from rfl]
    calc Yg (m + 2) (m + 1) * (Zg (m + 2) (m + 1) * ((Yg (m + 2) (m + 1))⁻¹ *
      ((Zg (m + 2) (m + 1))⁻¹ * (Yg (m + 2) 0 * (Zg (m + 2) 0 * ((Yg (m + 2) 0)⁻¹ *
        ((Zg (m + 2) 0)⁻¹ * prodTo (fun l => Cm (m + 2) (l + 1)) m * s)))))))
        = (Cm (m + 2) (m + 1) *
            (Cm (m + 2) 0 * prodTo (fun l => Cm (m + 2) (l + 1)) m)) * s := by
          simp only [Cm]; group
      _ = s := by rw [key, one_mul]
  · have hv : (i + 1).val = i.val + 1 := by rw [Fin.val_add_one, if_neg hl]
    have hne : i + 1 ≠ 0 := by
      intro h0
      have := congrArg Fin.val h0
      rw [hv] at this
      simp at this
    simp only [if_neg hne, hv]
    refine Prod.ext rfl ?_
    show Yg (m + 2) (i.val + 1) * (Zg (m + 2) (i.val + 1) * ((Yg (m + 2) (i.val + 1))⁻¹ *
      ((Zg (m + 2) (i.val + 1))⁻¹ * (Bf (m + 2) (i.val + 1) * ((Bf (m + 2) i.val)⁻¹ * s))))) = s
    rw [show Bf (m + 2) (i.val + 1) = (Cm (m + 2) (i.val + 1))⁻¹ * Bf (m + 2) i.val from rfl]
    simp only [Cm]; group

lemma fpsi_rel (m : ℕ) : (List.ofFn fun i : Fin 2 =>
    fpsi m (Sum.inl i) * fpsi m (Sum.inr i) * (fpsi m (Sum.inl i))⁻¹ *
      (fpsi m (Sum.inr i))⁻¹).prod = 1 := by
  have := psi_core m
  simpa [List.ofFn_succ, fpsi] using this

open OMA.S_mo_263382 in
def psi (m : ℕ) : S2 →* Equiv.Perm (Fin (m + 1) × SurfaceGroup (m + 2)) :=
  homOf 2 (fpsi m) (fpsi_rel m)

lemma psi_a1 (m : ℕ) : psi m a1 = fiberMul (fun i : Fin (m + 1) => Yg (m + 2) (i.val + 1)) :=
  homOf_of 2 (fpsi m) _ (Sum.inl 0)
lemma psi_b1 (m : ℕ) : psi m b1 = fiberMul (fun i : Fin (m + 1) => Zg (m + 2) (i.val + 1)) :=
  homOf_of 2 (fpsi m) _ (Sum.inr 0)
lemma psi_a2 (m : ℕ) : psi m a2 = rot (Yg (m + 2) 0) :=
  homOf_of 2 (fpsi m) _ (Sum.inl 1)
lemma psi_b2 (m : ℕ) : psi m b2 = fiberMul (fun i : Fin (m + 1) => Bf (m + 2) i.val) :=
  homOf_of 2 (fpsi m) _ (Sum.inr 1)

lemma rot_pow {m : ℕ} {G : Type} [Group G] (y : G) : ∀ (l : ℕ) (hl : l < m + 1) (s : G),
    (rot y ^ l) ((⟨l, hl⟩ : Fin (m + 1)), s) = (0, s) := by
  intro l
  induction l with
  | zero => intro hl s; rfl
  | succ l ih =>
    intro hl s
    rw [pow_succ, Equiv.Perm.mul_apply, rot_apply]
    have hne : (⟨l + 1, hl⟩ : Fin (m + 1)) ≠ 0 := by
      intro h
      have := congrArg Fin.val h
      simp at this
    have hsub : (⟨l + 1, hl⟩ : Fin (m + 1)) - 1 = ⟨l, by omega⟩ := by
      apply Fin.ext
      rw [Fin.coe_sub_one, if_neg hne]
      simp
    rw [if_neg hne, hsub]
    exact ih _ s

lemma rot_pow_top {m : ℕ} {G : Type} [Group G] (y : G) (s : G) :
    (rot y ^ (m + 1)) ((0 : Fin (m + 1)), s) = (0, y * s) := by
  rw [pow_succ, Equiv.Perm.mul_apply, rot_apply, if_pos rfl]
  have hsub : (0 : Fin (m + 1)) - 1 = ⟨m, by omega⟩ := by
    apply Fin.ext
    rw [Fin.coe_sub_one, if_pos rfl]
  rw [hsub]
  exact rot_pow y m _ _

open OMA.S_mo_263382 in
lemma psi_j (m : ℕ) (x : SurfaceGroup (m + 2)) :
    ∀ s : SurfaceGroup (m + 2), psi m (jhom m x) ((0 : Fin (m + 1)), s) = (0, x * s) := by
  let H : Subgroup (SurfaceGroup (m + 2)) :=
    { carrier := {x | ∀ s, psi m (jhom m x) ((0 : Fin (m + 1)), s) = (0, x * s)}
      one_mem' := by intro s; simp
      mul_mem' := by
        intro a b ha hb s
        rw [map_mul, map_mul, Equiv.Perm.mul_apply, hb, ha, mul_assoc]
      inv_mem' := by
        intro a ha s
        rw [map_inv, map_inv, Equiv.Perm.inv_eq_iff_eq, ha]
        simp }
  have hgen : ∀ j, (PresentedGroup.of j : SurfaceGroup (m + 2)) ∈ H := by
    intro j s
    show psi m (jhom m (PresentedGroup.of j)) ((0 : Fin (m + 1)), s) = (0, PresentedGroup.of j * s)
    rw [jhom, homOf_of]
    rcases j with i | i
    · rw [← Yg_of]
      obtain ⟨k, hk⟩ := i
      cases k with
      | zero =>
        show psi m (a2 ^ (m + 1)) (0, s) = (0, Yg (m + 2) 0 * s)
        rw [map_pow, psi_a2]
        exact rot_pow_top _ _
      | succ l =>
        show psi m (a2 ^ l * a1 * (a2 ^ l)⁻¹) (0, s) = (0, Yg (m + 2) (l + 1) * s)
        rw [map_mul, map_mul, map_inv, map_pow, psi_a2, psi_a1, Equiv.Perm.mul_apply,
          Equiv.Perm.mul_apply]
        have h1 : (rot (Yg (m + 2) 0) ^ l)⁻¹ ((0 : Fin (m + 1)), s) =
            ((⟨l, by omega⟩ : Fin (m + 1)), s) := by
          rw [Equiv.Perm.inv_eq_iff_eq]
          exact (rot_pow _ l _ s).symm
        rw [h1, fiberMul_apply]
        exact rot_pow _ l _ _
    · rw [← Zg_of]
      obtain ⟨k, hk⟩ := i
      cases k with
      | zero =>
        show psi m b2 (0, s) = (0, Zg (m + 2) 0 * s)
        rw [psi_b2]
        rfl
      | succ l =>
        show psi m (a2 ^ l * b1 * (a2 ^ l)⁻¹) (0, s) = (0, Zg (m + 2) (l + 1) * s)
        rw [map_mul, map_mul, map_inv, map_pow, psi_a2, psi_b1, Equiv.Perm.mul_apply,
          Equiv.Perm.mul_apply]
        have h1 : (rot (Yg (m + 2) 0) ^ l)⁻¹ ((0 : Fin (m + 1)), s) =
            ((⟨l, by omega⟩ : Fin (m + 1)), s) := by
          rw [Equiv.Perm.inv_eq_iff_eq]
          exact (rot_pow _ l _ s).symm
        rw [h1, fiberMul_apply]
        exact rot_pow _ l _ _
  exact PresentedGroup.generated_by _ H hgen x

open OMA.S_mo_263382 in
lemma jhom_inj (m : ℕ) (x : SurfaceGroup (m + 2)) (h : jhom m x = 1) : x = 1 := by
  have := psi_j m x 1
  rw [h, map_one] at this
  simpa using this.symm

open OMA.S_mo_263382 in
theorem final : ∀ (g : ℕ), 1 < g → ∀ X : Finset (SurfaceGroup g),
      ∃ (n : ℕ) (_ : 1 < n) (φ : SurfaceGroup g →* FreeGroup (Fin n)),
        Function.Surjective φ ∧ ∀ x ∈ X, x ≠ 1 → φ x ≠ 1 := by
  intro g hg X
  obtain ⟨m, rfl⟩ : ∃ m, g = m + 2 := ⟨g - 2, by omega⟩
  classical
  obtain ⟨n, hn⟩ := S2_frf (X.image (jhom m))
  let e : F2 ≃* FreeGroup (Fin 2) := FreeGroup.freeGroupCongr finTwoEquiv.symm
  refine ⟨2, by norm_num, e.toMonoidHom.comp ((phi n).comp (jhom m)), ?_, ?_⟩
  · intro w
    have ha : a1 ∈ (jhom m).range :=
      ⟨PresentedGroup.of (Sum.inl ⟨1, by omega⟩), by rw [jhom, homOf_of]; simp [fj, jY]⟩
    have hb : b1 ∈ (jhom m).range :=
      ⟨PresentedGroup.of (Sum.inr ⟨1, by omega⟩), by rw [jhom, homOf_of]; simp [fj, jZ]⟩
    obtain ⟨x, ⟨y, rfl⟩, hx⟩ := phi_surj n (jhom m).range ha hb (e.symm w)
    exact ⟨y, by simp [hx]⟩
  · intro x hx hx1 h
    have h2 : phi n (jhom m x) = 1 := by simpa using h
    exact hn (jhom m x) (Finset.mem_image_of_mem _ hx) (fun h3 => hx1 (jhom_inj m x h3)) h2

end MO263382

theorem OMA.solution : type_of% @OMA.S_mo_263382.main := by
  exact MO263382.final
