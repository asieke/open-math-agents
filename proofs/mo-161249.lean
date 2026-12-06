import OMAStatements.S_mo_161249
import Mathlib

namespace MO161249

def hh : ℕ → ℕ
  | 0 => 1
  | k + 1 => 3 * hh k + 1

def blk : ℕ → ℕ → Bool
  | 0, _ => false
  | k + 1, i => if i < hh k then blk k i else if i < 2 * hh k then blk k (i - hh k)
      else if i = 2 * hh k then true else blk k (i - (2 * hh k + 1))

def SS : ℕ → ℕ
  | 0 => 0
  | k + 1 => SS k + hh k

def Sp : ℕ → ℕ → ℕ
  | _, 0 => 0
  | k, L + 1 => hh k + Sp (k + 1) L

def occ (k : ℕ) (x : ℤ → Bool) (p : ℤ) : Prop := ∀ i : ℕ, i < hh k → x (p + i) = blk k i

lemma hh_pos (k : ℕ) : 1 ≤ hh k := by
  cases k <;> simp [hh]

lemma SS_ge (k : ℕ) : k ≤ SS k := by
  induction k with
  | zero => simp [SS]
  | succ k ih => simp only [SS]; have := hh_pos k; omega

lemma q_ge (k : ℕ) : (k : ℤ) + 1 ≤ (hh k : ℤ) - SS k := by
  induction k with
  | zero => simp [hh, SS]
  | succ k ih => simp only [hh, SS]; have := hh_pos k; push_cast; omega

def xs (i : ℤ) : Bool := blk (i.natAbs + 1) (i + SS (i.natAbs + 1)).toNat

lemma step (m : ℕ) (i : ℤ) (h1 : -(SS m : ℤ) ≤ i) (h2 : i < -(SS m : ℤ) + hh m) :
    blk (m + 1) (i + SS (m + 1)).toNat = blk m (i + SS m).toNat := by
  have e : (i + SS (m + 1)).toNat = (i + SS m).toNat + hh m := by
    simp only [SS]; push_cast; omega
  rw [e, blk]
  rw [if_neg (by omega), if_pos (by omega)]
  congr 1; omega

lemma cons (k m : ℕ) (hkm : k ≤ m) (i : ℤ) (h1 : -(SS k : ℤ) ≤ i) (h2 : i < -(SS k : ℤ) + hh k) :
    blk m (i + SS m).toNat = blk k (i + SS k).toNat := by
  induction m, hkm using Nat.le_induction with
  | base => rfl
  | succ m hkm ih =>
    have r1 : -(SS m : ℤ) ≤ i ∧ i < -(SS m : ℤ) + hh m := by
      clear ih
      induction m, hkm using Nat.le_induction with
      | base => exact ⟨h1, h2⟩
      | succ m _ ih2 => simp only [SS, hh]; push_cast; omega
    rw [step m i r1.1 r1.2, ih]

lemma inrange (k : ℕ) (j : ℤ) (hk : j.natAbs + 1 ≤ k) :
    -(SS k : ℤ) ≤ j ∧ j < -(SS k : ℤ) + hh k := by
  have := SS_ge k; have := q_ge k; omega

lemma xs_occ (k : ℕ) : occ k xs (-(SS k : ℤ)) := by
  intro i hi
  have hr : -(SS k : ℤ) ≤ -(SS k : ℤ) + i ∧ -(SS k : ℤ) + i < -(SS k : ℤ) + hh k := by omega
  unfold xs
  set j : ℤ := -(SS k : ℤ) + i
  set K := j.natAbs + 1
  have hK := inrange K j le_rfl
  have : blk k i = blk k (j + SS k).toNat := by congr 1; omega
  rw [this]
  rcases le_total k K with h | h
  · exact cons k K h j hr.1 hr.2
  · exact (cons K k h j hK.1 hK.2).symm

lemma occ_split {k : ℕ} {x : ℤ → Bool} {p : ℤ} (h : occ (k + 1) x p) :
    occ k x p ∧ occ k x (p + hh k) ∧ x (p + 2 * hh k) = true ∧ occ k x (p + 2 * hh k + 1) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i hi
    have := h i (by simp only [hh]; omega)
    rw [this, blk, if_pos hi]
  · intro i hi
    have := h (hh k + i) (by simp only [hh]; omega)
    rw [show p + (hh k : ℤ) + i = p + ((hh k + i : ℕ) : ℤ) by push_cast; ring, this, blk,
      if_neg (by omega), if_pos (by omega)]
    congr 1; omega
  · have := h (2 * hh k) (by simp only [hh]; omega)
    rw [show p + 2 * (hh k : ℤ) = p + ((2 * hh k : ℕ) : ℤ) by push_cast; ring, this, blk,
      if_neg (by omega), if_neg (by omega), if_pos rfl]
  · intro i hi
    have := h (2 * hh k + 1 + i) (by simp only [hh]; omega)
    rw [show p + 2 * (hh k : ℤ) + 1 + i = p + ((2 * hh k + 1 + i : ℕ) : ℤ) by push_cast; ring,
      this, blk, if_neg (by omega), if_neg (by omega), if_neg (by omega)]
    congr 1; omega

lemma occ_suffix {x : ℤ → Bool} (k m : ℕ) (hkm : k ≤ m) :
    ∀ p, occ m x p → occ k x (p + hh m - hh k) := by
  induction m, hkm using Nat.le_induction with
  | base => intro p hp; simpa using hp
  | succ m hkm ih =>
    intro p hp
    have := ih _ (occ_split hp).2.2.2
    convert this using 1
    simp only [hh]; push_cast; ring

lemma occ_cover {x : ℤ → Bool} (k m : ℕ) (hkm : k ≤ m) :
    ∀ p, occ m x p → ∀ j, p ≤ j → j < p + hh m → ∃ s, occ k x s ∧ s ≤ j ∧ j ≤ s + hh k := by
  induction m, hkm using Nat.le_induction with
  | base => intro p hp j h1 h2; exact ⟨p, hp, h1, by omega⟩
  | succ m hkm ih =>
    intro p hp j h1 h2
    obtain ⟨o1, o2, _, o3⟩ := occ_split hp
    simp only [hh] at h2; push_cast at h2
    by_cases c1 : j < p + hh m
    · exact ih p o1 j h1 c1
    by_cases c2 : j < p + 2 * hh m
    · exact ih _ o2 j (by omega) (by omega)
    by_cases c3 : j = p + 2 * hh m
    · refine ⟨p + hh m + hh m - hh k, occ_suffix k m hkm _ o2, ?_, ?_⟩
      · have : hh k ≥ 1 := hh_pos k
        omega
      · omega
    · exact ih _ o3 j (by omega) (by omega)

lemma occ_pair {x : ℤ → Bool} (L : ℕ) : ∀ k p, occ (k + L) x p → ∀ l ≤ L,
    ∃ s, occ k x s ∧ occ k x (s + Sp k L + l) := by
  induction L with
  | zero => intro k p hp l hl; refine ⟨p, hp, ?_⟩; simp [Sp]; have : l = 0 := by omega
            subst this; simpa using hp
  | succ L ih =>
    intro k p hp l hl
    rw [show k + (L + 1) = (k + 1) + L by ring] at hp
    rcases Nat.lt_or_ge l (L + 1) with h | h
    · obtain ⟨s, hs1, hs2⟩ := ih (k + 1) p hp l (by omega)
      refine ⟨s, (occ_split hs1).1, ?_⟩
      have := (occ_split hs2).2.1
      convert this using 1
      simp only [Sp]; push_cast; ring
    · obtain ⟨s, hs1, hs2⟩ := ih (k + 1) p hp L le_rfl
      refine ⟨s + hh k, (occ_split hs1).2.1, ?_⟩
      have := (occ_split hs2).2.2.2
      convert this using 1
      have : l = L + 1 := by omega
      subst this
      simp only [Sp]; push_cast; ring

lemma occ_eq {k : ℕ} {x y : ℤ → Bool} {s q : ℤ} (hx : occ k x s) (hy : occ k y q) (j : ℤ)
    (h0 : 0 ≤ j) (h1 : j < hh k) : x (s + j) = y (q + j) := by
  have := hx j.toNat (by omega)
  have h2 := hy j.toNat (by omega)
  rw [show s + j = s + (j.toNat : ℤ) by omega, show q + j = q + (j.toNat : ℤ) by omega, this, h2]

lemma cover_all (k : ℕ) (j : ℤ) : ∃ s, occ k xs s ∧ s ≤ j ∧ j ≤ s + hh k := by
  set m := max k (j.natAbs + 1)
  have hr := inrange m j (le_max_right _ _)
  exact occ_cover k m (le_max_left _ _) _ (xs_occ m) j hr.1 hr.2

lemma win (a : ℤ) (r : ℕ) : ∃ k, -(SS k : ℤ) ≤ a - r ∧ a + r < -(SS k : ℤ) + hh k := by
  refine ⟨a.natAbs + r + 1, ?_⟩
  have := SS_ge (a.natAbs + r + 1); have := q_ge (a.natAbs + r + 1); omega

lemma win_mono (a : ℤ) (r : ℕ) (k m : ℕ) (hkm : k ≤ m)
    (h : -(SS k : ℤ) ≤ a - r ∧ a + r < -(SS k : ℤ) + hh k) :
    -(SS m : ℤ) ≤ a - r ∧ a + r < -(SS m : ℤ) + hh m := by
  induction m, hkm using Nat.le_induction with
  | base => exact h
  | succ m _ ih => simp only [SS, hh]; push_cast; omega

theorem recur (a : ℤ) (r : ℕ) : ∃ M : ℕ, ∀ t : ℤ, ∃ s, t ≤ s ∧ s ≤ t + M ∧
    ∀ i : ℤ, -(r : ℤ) ≤ i → i ≤ r → xs (s + i) = xs (a + i) := by
  obtain ⟨k, hk⟩ := win a r
  refine ⟨hh k, fun t => ?_⟩
  obtain ⟨s, hs, h1, h2⟩ := cover_all k (t + hh k - (a + SS k))
  refine ⟨s + (a + SS k), by omega, by omega, fun i hi1 hi2 => ?_⟩
  have := occ_eq hs (xs_occ k) (a + SS k + i) (by omega) (by omega)
  rw [show s + (a + SS k) + i = s + (a + SS k + i) by ring, this]; congr 1; ring

theorem thick (a b : ℤ) (r L : ℕ) : ∃ D : ℤ, ∀ l : ℕ, l ≤ L → ∃ c : ℤ,
    (∀ i : ℤ, -(r : ℤ) ≤ i → i ≤ r → xs (c + i) = xs (a + i)) ∧
    (∀ i : ℤ, -(r : ℤ) ≤ i → i ≤ r → xs (c + D + l + i) = xs (b + i)) := by
  obtain ⟨k1, hk1⟩ := win a r
  obtain ⟨k2, hk2⟩ := win b r
  set k := max k1 k2
  have ha := win_mono a r k1 k (le_max_left _ _) hk1
  have hb := win_mono b r k2 k (le_max_right _ _) hk2
  refine ⟨Sp k L + b - a, fun l hl => ?_⟩
  obtain ⟨s, hs1, hs2⟩ := occ_pair L k _ (xs_occ (k + L)) l hl
  refine ⟨s + (a + SS k), fun i hi1 hi2 => ?_, fun i hi1 hi2 => ?_⟩
  · have := occ_eq hs1 (xs_occ k) (a + SS k + i) (by omega) (by omega)
    rw [show s + (a + SS k) + i = s + (a + SS k + i) by ring, this]; congr 1; ring
  · have := occ_eq hs2 (xs_occ k) (b + SS k + i) (by omega) (by omega)
    rw [show s + (a + SS k) + (Sp k L + b - a) + l + i = s + Sp k L + l + (b + SS k + i) by ring,
      this]; congr 1; ring


open OMA.S_mo_161249

lemma iter_cont {X : Type} [TopologicalSpace X] (T : X ≃ₜ X) (n : ℤ) :
    Continuous (iterateZ T n) := by
  cases n with
  | ofNat k => exact T.continuous.iterate k
  | negSucc k => exact T.symm.continuous.iterate (k + 1)

theorem notPD {X : Type} [MetricSpace X] [CompactSpace X] (T : X ≃ₜ X)
    (h2 : ∀ x : X, ∃ y, y ≠ x)
    (H1 : ∀ x : X, ∀ W : Set X, IsOpen W → W.Nonempty → ∃ M : ℕ, ∀ t : ℤ, ∃ s : ℤ,
      t ≤ s ∧ s ≤ t + M ∧ iterateZ T s x ∈ W)
    (H2 : ∀ V W : Set X, IsOpen V → V.Nonempty → IsOpen W → W.Nonempty → ∀ M : ℕ, ∃ D : ℤ,
      ∀ l : ℕ, l ≤ M → ∃ y ∈ V, iterateZ T (D + l) y ∈ W) :
    ¬ IsPointDistal T := by
  rintro ⟨x, hd, -⟩
  let U : ℕ → Set X := fun m =>
    {y | ∃ n : ℤ, dist (iterateZ T n x) (iterateZ T n y) < 1 / ((m : ℝ) + 1)}
  have hUo : ∀ m, IsOpen (U m) := by
    intro m
    have : U m = ⋃ n : ℤ, iterateZ T n ⁻¹' Metric.ball (iterateZ T n x) (1 / ((m : ℝ) + 1)) := by
      ext y; simp [U, Metric.mem_ball, dist_comm]
    rw [this]
    exact isOpen_iUnion fun n => (iter_cont T n).isOpen_preimage _ Metric.isOpen_ball
  have hUd : ∀ m, Dense (U m) := by
    intro m
    rw [dense_iff_inter_open]
    intro V hV hVne
    set δ : ℝ := 1 / ((m : ℝ) + 1) / 2
    have hδ : 0 < δ := by positivity
    obtain ⟨M, hM⟩ := H1 x (Metric.ball x δ) Metric.isOpen_ball ⟨x, Metric.mem_ball_self hδ⟩
    obtain ⟨D, hD⟩ := H2 V (Metric.ball x δ) hV hVne Metric.isOpen_ball
      ⟨x, Metric.mem_ball_self hδ⟩ M
    obtain ⟨s, hs1, hs2, hs3⟩ := hM D
    obtain ⟨y, hyV, hy⟩ := hD (s - D).toNat (by omega)
    rw [show D + ((s - D).toNat : ℤ) = s by omega] at hy
    refine ⟨y, hyV, s, ?_⟩
    rw [Metric.mem_ball] at hs3 hy
    calc dist (iterateZ T s x) (iterateZ T s y)
        ≤ dist (iterateZ T s x) x + dist (iterateZ T s y) x := dist_triangle_right _ _ _
      _ < δ + δ := add_lt_add hs3 hy
      _ = 1 / ((m : ℝ) + 1) := by ring
  have hG : Dense (⋂ m, U m) := dense_iInter_of_isOpen hUo hUd
  obtain ⟨y0, hy0⟩ := h2 x
  obtain ⟨y, hy1, hy2⟩ := hG.inter_open_nonempty {x}ᶜ isOpen_compl_singleton ⟨y0, hy0⟩
  apply hy1
  apply hd y
  unfold IsProximal
  apply le_antisymm _ (Real.iInf_nonneg fun _ => dist_nonneg)
  by_contra hcon
  rw [not_le] at hcon
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt hcon
  obtain ⟨n, hn⟩ := Set.mem_iInter.mp hy2 m
  have := ciInf_le (f := fun n : ℤ => dist (iterateZ T n x) (iterateZ T n y))
    ⟨0, by rintro _ ⟨k, rfl⟩; exact dist_nonneg⟩ n
  linarith

def shiftBy (n : ℤ) (x : ℤ → Bool) : ℤ → Bool := fun i => x (i + n)

lemma shiftBy_cont (n : ℤ) : Continuous (shiftBy n) :=
  continuous_pi fun i => continuous_apply (i + n)

def Orb : Set (ℤ → Bool) := Set.range (fun n : ℤ => shiftBy n xs)

def Xs : Set (ℤ → Bool) := closure Orb

lemma shift_mem (n : ℤ) {x : ℤ → Bool} (hx : x ∈ Xs) : shiftBy n x ∈ Xs := by
  apply map_mem_closure (shiftBy_cont n) hx
  rintro _ ⟨m, rfl⟩
  exact ⟨m + n, by funext i; simp only [shiftBy]; congr 1; ring⟩

lemma orb_mem (n : ℤ) : shiftBy n xs ∈ Xs := subset_closure ⟨n, rfl⟩

lemma xs_mem : xs ∈ Xs := by
  convert orb_mem 0 using 1
  funext i; simp [shiftBy]

def TT : Xs ≃ₜ Xs where
  toFun x := ⟨shiftBy 1 x.1, shift_mem 1 x.2⟩
  invFun x := ⟨shiftBy (-1) x.1, shift_mem (-1) x.2⟩
  left_inv x := by ext1; funext i; simp [shiftBy]
  right_inv x := by ext1; funext i; simp [shiftBy]
  continuous_toFun := ((shiftBy_cont 1).comp continuous_subtype_val).subtype_mk _
  continuous_invFun := ((shiftBy_cont (-1)).comp continuous_subtype_val).subtype_mk _

lemma iterZ (n : ℤ) (x : Xs) : (iterateZ TT n x).1 = shiftBy n x.1 := by
  cases n with
  | ofNat k =>
    show (TT^[k] x).1 = _
    induction k with
    | zero => funext i; simp [shiftBy]
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      show shiftBy 1 (TT^[k] x).1 = _
      rw [ih]; funext i; simp [shiftBy]; ring_nf
  | negSucc k =>
    show (TT.symm^[k + 1] x).1 = _
    induction k with
    | zero => funext i; simp [shiftBy]; rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      show shiftBy (-1) (TT.symm^[k + 1] x).1 = _
      rw [ih]; funext i; simp [shiftBy, Int.negSucc_eq]; ring_nf

lemma cyl_open (f : ℤ → Bool) (lo hi : ℤ) :
    IsOpen {y : ℤ → Bool | ∀ i, lo ≤ i → i ≤ hi → y i = f i} := by
  have : {y : ℤ → Bool | ∀ i, lo ≤ i → i ≤ hi → y i = f i} =
      ⋂ i ∈ Finset.Icc lo hi, (fun y : ℤ → Bool => y i) ⁻¹' {f i} := by
    ext y; simp
  rw [this]
  exact isOpen_biInter_finset fun i _ => (isOpen_discrete _).preimage (continuous_apply i)

lemma cyl_in (W' : Set (ℤ → Bool)) (hW : IsOpen W') (f : ℤ → Bool) (hf : f ∈ W') :
    ∃ r : ℕ, ∀ y : ℤ → Bool, (∀ i : ℤ, -(r : ℤ) ≤ i → i ≤ r → y i = f i) → y ∈ W' := by
  obtain ⟨I, u, hu, hsub⟩ := isOpen_pi_iff.mp hW f hf
  refine ⟨I.sup Int.natAbs, fun y hy => hsub fun a ha => ?_⟩
  have h1 : a.natAbs ≤ I.sup Int.natAbs := Finset.le_sup (f := Int.natAbs) ha
  rw [hy a (by omega) (by omega)]
  exact (hu a ha).2

lemma open_orb (W : Set Xs) (hW : IsOpen W) (hne : W.Nonempty) :
    ∃ a : ℤ, ∃ r : ℕ, ∀ y : ℤ → Bool, ∀ hy : y ∈ Xs,
      (∀ i : ℤ, -(r : ℤ) ≤ i → i ≤ r → y i = xs (a + i)) → (⟨y, hy⟩ : Xs) ∈ W := by
  obtain ⟨W', hW', rfl⟩ := isOpen_induced_iff.mp hW
  obtain ⟨z, hz⟩ := hne
  obtain ⟨_, hw1, ⟨a, rfl⟩⟩ := mem_closure_iff.mp z.2 W' hW' hz
  obtain ⟨r, hr⟩ := cyl_in W' hW' _ hw1
  refine ⟨a, r, fun y hy hyc => hr y fun i h1 h2 => ?_⟩
  rw [hyc i h1 h2]; simp [shiftBy, add_comm]

theorem H1c (x : Xs) (W : Set Xs) (hW : IsOpen W) (hne : W.Nonempty) :
    ∃ M : ℕ, ∀ t : ℤ, ∃ s : ℤ, t ≤ s ∧ s ≤ t + M ∧ iterateZ TT s x ∈ W := by
  obtain ⟨a, r, har⟩ := open_orb W hW hne
  obtain ⟨M, hM⟩ := recur a r
  refine ⟨M, fun t => ?_⟩
  obtain ⟨_, hw1, ⟨c, rfl⟩⟩ := mem_closure_iff.mp x.2 _ (cyl_open x.1 (t - r) (t + M + r))
    (fun i _ _ => rfl)
  obtain ⟨s', hs1, hs2, hs3⟩ := hM (t + c)
  refine ⟨s' - c, by omega, by omega, ?_⟩
  have e := iterZ (s' - c) x
  have : iterateZ TT (s' - c) x = ⟨shiftBy (s' - c) x.1, shift_mem _ x.2⟩ := Subtype.ext e
  rw [this]
  apply har
  intro i h1 h2
  simp only [shiftBy]
  rw [← hw1 (i + (s' - c)) (by omega) (by omega)]
  simp only [shiftBy]
  rw [← hs3 i h1 h2]; congr 1; ring

theorem H2c (V W : Set Xs) (hV : IsOpen V) (hVne : V.Nonempty) (hW : IsOpen W)
    (hWne : W.Nonempty) (M : ℕ) : ∃ D : ℤ,
      ∀ l : ℕ, l ≤ M → ∃ y ∈ V, iterateZ TT (D + l) y ∈ W := by
  obtain ⟨a, r1, ha⟩ := open_orb V hV hVne
  obtain ⟨b, r2, hb⟩ := open_orb W hW hWne
  obtain ⟨D, hD⟩ := thick a b (max r1 r2) M
  refine ⟨D, fun l hl => ?_⟩
  obtain ⟨c, hc1, hc2⟩ := hD l hl
  refine ⟨⟨shiftBy c xs, orb_mem c⟩, ha _ _ fun i h1 h2 => ?_, ?_⟩
  · simp only [shiftBy]; rw [add_comm i c]
    exact hc1 i (by omega) (by omega)
  · have : iterateZ TT (D + l) ⟨shiftBy c xs, orb_mem c⟩ =
        ⟨shiftBy (D + l) (shiftBy c xs), shift_mem _ (orb_mem c)⟩ := Subtype.ext (iterZ _ _)
    rw [this]
    apply hb
    intro i h1 h2
    simp only [shiftBy]
    rw [← hc2 i (by omega) (by omega)]; congr 1; ring

lemma xs_ne : xs ≠ shiftBy 1 xs := by
  intro h
  have hc : ∀ i, xs i = xs (i + 1) := fun i => congrFun h i
  have o := xs_occ 1
  have h0 := (occ_split o).1 0 (by simp [hh])
  have h2 := (occ_split o).2.2.1
  simp [blk, hh] at h0 h2
  rw [hc, hc, show -(SS 1 : ℤ) + 1 + 1 = -(SS 1 : ℤ) + 2 by ring] at h0
  rw [h0] at h2
  exact Bool.false_ne_true h2

end MO161249

open MO161249

theorem OMA.solution : type_of% @OMA.S_mo_161249.main := by
  let _ : MetricSpace Xs := TopologicalSpace.metrizableSpaceMetric Xs
  have : CompactSpace Xs := isCompact_iff_compactSpace.mp isClosed_closure.isCompact
  refine ⟨Xs, inferInstance, inferInstance, ⟨⟨xs, xs_mem⟩⟩, inferInstance, TT, ?_, ?_⟩
  · intro x
    rw [dense_iff_inter_open]
    intro U hU hne
    obtain ⟨M, hM⟩ := H1c x U hU hne
    obtain ⟨s, -, -, hs⟩ := hM 0
    exact ⟨_, hs, s, rfl⟩
  · apply notPD TT _ H1c H2c
    intro x
    by_cases hx : x = ⟨xs, xs_mem⟩
    · refine ⟨⟨shiftBy 1 xs, orb_mem 1⟩, fun h => xs_ne ?_⟩
      rw [hx] at h
      exact (congrArg Subtype.val h).symm
    · exact ⟨_, fun h => hx h.symm⟩
