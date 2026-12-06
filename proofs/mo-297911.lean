import OMAStatements.S_mo_297911

namespace OMA.Proof297911
open OMA.S_mo_297911 OMA.S_mo_297911.CubeUpper OMA.S_mo_297911.CubeGeometry
open OMA.S_mo_297911.CubeDP

section geom
variable {d m : ℕ}

theorem point_apply (v : Vertex d) (i : Fin d) :
    (point v).ofLp i = if v i then (1:ℝ) else 0 := rfl

theorem point_inj {u v : Vertex d} (h : point u = point v) : u = v := by
  funext i
  have h1 := congrArg (fun z : EuclideanSpace ℝ (Fin d) => z.ofLp i) h
  simp only [point_apply] at h1
  cases hu : u i <;> cases hv : v i <;> simp [hu, hv] at h1 ⊢

theorem seg_coord {v w : Vertex d} {a b : ℝ} (i : Fin d) :
    (a • point v + b • point w).ofLp i
      = a * (if v i then (1:ℝ) else 0) + b * (if w i then (1:ℝ) else 0) := by
  simp [point_apply]

/-- a cube vertex on a nondegenerate diagonal is an endpoint -/
theorem vertex_on_seg {u v w : Vertex d} (hvw : v ≠ w) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : a + b = 1) (h : a • point v + b • point w = point u) : u = v ∨ u = w := by
  have hc : ∀ i, a * (if v i then (1:ℝ) else 0) + b * (if w i then (1:ℝ) else 0)
      = if u i then (1:ℝ) else 0 := by
    intro i
    rw [← seg_coord, h, point_apply]
  obtain ⟨i, hi⟩ : ∃ i, v i ≠ w i := by
    by_contra hne
    exact hvw (funext fun i => not_not.1 fun h => hne ⟨i, h⟩)
  have hi' := hc i
  have key : a = 0 ∨ b = 0 := by
    cases hv : v i <;> cases hw : w i <;> cases hu : u i <;>
      simp [hv, hw, hu] at hi' hi
    · right; exact hi'
    · left; linarith
    · left; exact hi'
    · right; linarith
  rcases key with h0 | h0
  · right
    have hb1 : b = 1 := by linarith
    apply point_inj
    rw [← h, h0, hb1]; simp
  · left
    have ha1 : a = 1 := by linarith
    apply point_inj
    rw [← h, h0, ha1]; simp

theorem face_eq_of_interior {v w v' w' : Vertex d} {a b a' b' : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hab : a + b = 1) (ha' : 0 < a') (hb' : 0 < b') (hab' : a' + b' = 1)
    (h : a • point v + b • point w = a' • point v' + b' • point w') : face v w = face v' w' := by
  funext i
  have h1 := congrArg (fun z : EuclideanSpace ℝ (Fin d) => z.ofLp i) h
  simp only [seg_coord] at h1
  cases hv : v i <;> cases hw : w i <;> cases hv' : v' i <;> cases hw' : w' i <;>
    simp [face, hv, hw, hv', hw'] at h1 ⊢ <;> linarith

theorem seg_dichotomy {v w v' w' : Vertex d} (hvw : v ≠ w) (hvw' : v' ≠ w')
    {z : EuclideanSpace ℝ (Fin d)} (hz : z ∈ segment ℝ (point v) (point w))
    (hz' : z ∈ segment ℝ (point v') (point w')) :
    face v w = face v' w' ∨ ∃ u, (u = v ∨ u = w) ∧ (u = v' ∨ u = w') ∧ z = point u := by
  obtain ⟨a, b, ha, hb, hab, rfl⟩ := hz
  obtain ⟨a', b', ha', hb', hab', h⟩ := hz'
  by_cases h0 : a = 0
  · right
    have hb1 : b = 1 := by linarith
    have hzw : a • point v + b • point w = point w := by rw [h0, hb1]; simp
    refine ⟨w, Or.inr rfl, ?_, hzw⟩
    exact vertex_on_seg hvw' ha' hb' hab' (h.trans hzw)
  by_cases h1 : b = 0
  · right
    have ha1 : a = 1 := by linarith
    have hzw : a • point v + b • point w = point v := by rw [h1, ha1]; simp
    refine ⟨v, Or.inl rfl, ?_, hzw⟩
    exact vertex_on_seg hvw' ha' hb' hab' (h.trans hzw)
  by_cases h0' : a' = 0
  · right
    have hb1 : b' = 1 := by linarith
    have hzw : a' • point v' + b' • point w' = point w' := by rw [h0', hb1]; simp
    refine ⟨w', ?_, Or.inr rfl, h ▸ hzw⟩
    exact vertex_on_seg hvw ha hb hab (h ▸ hzw)
  by_cases h1' : b' = 0
  · right
    have ha1 : a' = 1 := by linarith
    have hzw : a' • point v' + b' • point w' = point v' := by rw [h1', ha1]; simp
    refine ⟨v', ?_, Or.inl rfl, h ▸ hzw⟩
    exact vertex_on_seg hvw ha hb hab (h ▸ hzw)
  left
  exact face_eq_of_interior (lt_of_le_of_ne ha (Ne.symm h0)) (lt_of_le_of_ne hb (Ne.symm h1)) hab
    (lt_of_le_of_ne ha' (Ne.symm h0')) (lt_of_le_of_ne hb' (Ne.symm h1')) hab' h.symm

theorem mid_eq_of_face_eq {v w v' w' : Vertex d} (h : face v w = face v' w') :
    ((1/2:ℝ) • point v + (1/2:ℝ) • point w) = ((1/2:ℝ) • point v' + (1/2:ℝ) • point w') := by
  apply WithLp.ofLp_injective
  funext i
  rw [seg_coord, seg_coord]
  have h1 := congrFun h i
  cases hv : v i <;> cases hw : w i <;> cases hv' : v' i <;> cases hw' : w' i <;>
    simp [face, hv, hw, hv', hw'] at h1 ⊢

theorem mid_not_vertex {v w : Vertex d} (hvw : v ≠ w) (u : Vertex d) :
    ((1/2:ℝ) • point v + (1/2:ℝ) • point w) ≠ point u := by
  intro h
  obtain ⟨i, hi⟩ : ∃ i, v i ≠ w i := by
    by_contra hne
    exact hvw (funext fun i => not_not.1 fun h => hne ⟨i, h⟩)
  have h1 := congrArg (fun z : EuclideanSpace ℝ (Fin d) => z.ofLp i) h
  simp only [seg_coord, point_apply] at h1
  cases hv : v i <;> cases hw : w i <;> cases hu : u i <;>
    simp [hv, hw, hu] at h1 hi

theorem mid_mem (x y : EuclideanSpace ℝ (Fin d)) :
    ((1/2:ℝ) • x + (1/2:ℝ) • y) ∈ segment ℝ x y :=
  ⟨1/2, 1/2, by norm_num, by norm_num, by norm_num, rfl⟩

theorem simple_iff (p : Fin (m+1) → Vertex d) (hp : Function.Injective p) :
    Simple p ↔ Function.Injective (edgeFaces p) := by
  have hne : ∀ i : Fin m, p i.castSucc ≠ p i.succ := by
    intro i h
    have := hp h
    exact (Fin.castSucc_lt_succ (i := i)).ne this
  constructor
  · intro hs i j hij
    by_contra hne'
    obtain ⟨k, -, -, hk⟩ := hs i j hne' _ (mid_mem _ _)
      (by
        have := mid_eq_of_face_eq (v := p i.castSucc) (w := p i.succ)
          (v' := p j.castSucc) (w' := p j.succ) hij
        rw [this]; exact mid_mem _ _)
    exact mid_not_vertex (hne i) _ hk
  · intro hinj i j hij z hz hz'
    rcases seg_dichotomy (hne i) (hne j) hz hz' with hf | ⟨u, hu, hu', rfl⟩
    · exact absurd (hinj hf) hij
    · rcases hu with rfl | rfl
      · refine ⟨i.castSucc, Or.inl rfl, ?_, rfl⟩
        rcases hu' with h | h
        · exact Or.inl (hp h)
        · exact Or.inr (hp h)
      · refine ⟨i.succ, Or.inr rfl, ?_, rfl⟩
        rcases hu' with h | h
        · exact Or.inl (hp h)
        · exact Or.inr (hp h)

theorem free_face (v w : Vertex d) : free (face v w) = Finset.univ.filter (fun i => v i ≠ w i) := by
  ext i
  simp only [free, face, Finset.mem_filter, Finset.mem_univ, true_and]
  by_cases h : v i = w i <;> simp [h]

theorem dist_point (v w : Vertex d) : dist (point v) (point w) = Real.sqrt (dim (face v w)) := by
  rw [EuclideanSpace.dist_eq]
  congr 1
  rw [dim, free_face, Finset.card_filter]
  push_cast
  apply Finset.sum_congr rfl
  intro i _
  rw [point_apply, point_apply]
  cases v i <;> cases w i <;> simp

theorem length_eq (p : Fin (m+1) → Vertex d) :
    euclideanLength p = ∑ i : Fin m, Real.sqrt (dim (edgeFaces p i)) := by
  unfold euclideanLength
  apply Finset.sum_congr rfl
  intro i _
  rw [dist_point]; rfl

theorem dim_le (f : Face d) : dim f ≤ d := by
  unfold dim
  calc (free f).card ≤ (Finset.univ : Finset (Fin d)).card := Finset.card_le_card (Finset.subset_univ _)
    _ = d := by simp

theorem length_eq_counts (p : Fin (m+1) → Vertex d) :
    euclideanLength p = ∑ k ∈ Finset.range (d+1),
      ((Finset.univ.filter (fun i => dim (edgeFaces p i) = k)).card : ℝ) * Real.sqrt k := by
  rw [length_eq]
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun i => dim (edgeFaces p i))
    (t := Finset.range (d+1)) (fun i _ => Finset.mem_range.2 (Nat.lt_succ_of_le (dim_le _)))]
  apply Finset.sum_congr rfl
  intro k _
  rw [Finset.sum_congr rfl (g := fun _ => Real.sqrt k)]
  · simp
  · intro i hi
    rw [(Finset.mem_filter.1 hi).2]

end geom

section budgetsec
variable {d m : ℕ}

def trues (f : Face d) : Finset (Fin d) := Finset.univ.filter (fun i => f i = some true)

theorem card_faces_le (d k : ℕ) :
    (Finset.univ.filter (fun f : Face d => dim f = k)).card ≤ d.choose k * 2^(d-k) := by
  classical
  have key : (Finset.univ.filter (fun f : Face d => dim f = k)).card ≤
      ((Finset.powersetCard k (Finset.univ : Finset (Fin d))).sigma
        (fun s => (sᶜ).powerset)).card := by
    apply Finset.card_le_card_of_injOn (fun f => ⟨free f, trues f⟩)
    · intro f hf
      have hf' : dim f = k := by simpa using hf
      simp only [Finset.coe_sigma, Set.mem_sigma_iff, Finset.mem_coe, Finset.mem_powersetCard,
        Finset.subset_univ, true_and, Finset.mem_powerset]
      refine ⟨hf', ?_⟩
      intro i hi
      simp only [trues, Finset.mem_filter, Finset.mem_univ, true_and] at hi
      simp [free, hi]
    · intro f _ g _ hfg
      simp only [Sigma.mk.injEq, heq_eq_eq] at hfg
      obtain ⟨h1, h2⟩ := hfg
      funext i
      have a1 : i ∈ free f ↔ i ∈ free g := by rw [h1]
      have a2 : i ∈ trues f ↔ i ∈ trues g := by rw [h2]
      simp only [free, trues, Finset.mem_filter, Finset.mem_univ, true_and] at a1 a2
      rcases hf : f i with _ | _ | _ <;> rcases hg : g i with _ | _ | _ <;> simp_all
  refine key.trans (le_of_eq ?_)
  rw [Finset.card_sigma]
  rw [Finset.sum_congr rfl (g := fun _ => 2^(d-k))]
  · simp
  · intro s hs
    rw [Finset.card_powerset, Finset.card_compl, (Finset.mem_powersetCard.1 hs).2, Fintype.card_fin]

theorem extra_nonneg (t k : ℕ) : 0 ≤ extra t k := by
  unfold extra
  split_ifs with h
  · exact sub_nonneg.2 (Real.sqrt_le_sqrt (by exact_mod_cast h.le))
  · exact le_rfl

theorem sqrt_le_extra (t k : ℕ) : Real.sqrt k ≤ Real.sqrt t + extra t k := by
  unfold extra
  split_ifs with h
  · linarith
  · rw [add_zero]
    exact Real.sqrt_le_sqrt (by exact_mod_cast (not_lt.1 h))

theorem budget_bound (p : Fin (m+1) → Vertex d) (hp : Function.Injective p) (hs : Simple p)
    (t : ℕ) : euclideanLength p ≤ budget d t := by
  have hinj := (simple_iff p hp).1 hs
  have hm : m ≤ 2^d - 1 := by
    have := Fintype.card_le_of_injective p hp
    simp at this
    omega
  rw [length_eq]
  calc ∑ i : Fin m, Real.sqrt (dim (edgeFaces p i))
      ≤ ∑ i : Fin m, (Real.sqrt t + extra t (dim (edgeFaces p i))) :=
        Finset.sum_le_sum (fun i _ => sqrt_le_extra _ _)
    _ = m * Real.sqrt t + ∑ i : Fin m, extra t (dim (edgeFaces p i)) := by
        rw [Finset.sum_add_distrib]; simp
    _ ≤ budget d t := by
        unfold budget
        apply add_le_add
        · exact mul_le_mul_of_nonneg_right (by exact_mod_cast hm) (Real.sqrt_nonneg _)
        · calc ∑ i, extra t (dim (edgeFaces p i))
              = ∑ f ∈ Finset.univ.image (edgeFaces p), extra t (dim f) := by
                rw [Finset.sum_image (fun a _ b _ h => hinj h)]
            _ ≤ ∑ f : Face d, extra t (dim f) :=
                Finset.sum_le_univ_sum_of_nonneg (fun f => extra_nonneg _ _)
            _ = ∑ k ∈ Finset.range (d+1), ∑ f ∈ Finset.univ.filter (fun f : Face d => dim f = k),
                  extra t (dim f) :=
                (Finset.sum_fiberwise_of_maps_to
                  (fun f _ => Finset.mem_range.2 (Nat.lt_succ_of_le (dim_le f))) _).symm
            _ ≤ _ := Finset.sum_le_sum (fun k _ => by
                rw [Finset.sum_congr rfl (g := fun _ => extra t k)
                  (fun f hf => by rw [(Finset.mem_filter.1 hf).2])]
                rw [Finset.sum_const, nsmul_eq_mul]
                exact mul_le_mul_of_nonneg_right (by exact_mod_cast card_faces_le d k)
                  (extra_nonneg _ _))

end budgetsec

section dpsec
variable {V F : Type*} [DecidableEq V] [DecidableEq F]

def Legal (face : V → V → F) (n : ℕ) (x : V) (U : Finset V) (S : Finset F) (p : List V) : Prop :=
  p.length = n ∧ p.Nodup ∧ (∀ y ∈ p, y ∈ U) ∧ (faces face x p).Nodup ∧
    ∀ f ∈ faces face x p, f ∉ S

theorem legal_cons (face : V → V → F) (n : ℕ) (x : V) (U : Finset V) (S : Finset F) (y : V)
    (q : List V) :
    Legal face (n+1) x U S (y :: q) ↔
      y ∈ U ∧ face x y ∉ S ∧ Legal face n y (U.erase y) (insert (face x y) S) q := by
  unfold Legal
  simp only [List.length_cons, List.nodup_cons, List.mem_cons, faces, forall_eq_or_imp,
    Finset.mem_erase, Finset.mem_insert, not_or, add_left_inj]
  constructor
  · rintro ⟨h1, ⟨h2, h3⟩, ⟨h4, h5⟩, ⟨h6, h7⟩, h8, h9⟩
    exact ⟨h4, h8, h1, h3, fun z hz => ⟨fun h => h2 (h ▸ hz), h5 z hz⟩, h7,
      fun f hf => ⟨fun h => h6 (h ▸ hf), h9 f hf⟩⟩
  · rintro ⟨h4, h8, h1, h3, h5, h7, h9⟩
    exact ⟨h1, ⟨fun hy => (h5 y hy).1 rfl, h3⟩, ⟨h4, fun z hz => (h5 z hz).2⟩,
      ⟨fun hf => (h9 _ hf).1 rfl, h7⟩, h8, fun f hf => (h9 f hf).2⟩

theorem best_spec (face : V → V → F) (dist : V → V → ℝ) :
    ∀ (n : ℕ) (x : V) (U : Finset V) (S : Finset F),
    (∀ w, best face dist n x U S = some w → Legal face n x U S w ∧
      ∀ v, Legal face n x U S v → weight dist x v ≤ weight dist x w) ∧
    (best face dist n x U S = none ↔ ¬ ∃ v, Legal face n x U S v) := by
  intro n
  induction n with
  | zero =>
    intro x U S
    have h0 : Legal face 0 x U S [] :=
      ⟨rfl, List.nodup_nil, by simp, by simp [faces], by simp [faces]⟩
    refine ⟨?_, ?_⟩
    · intro w hw
      simp only [best, Option.some.injEq] at hw
      subst hw
      refine ⟨h0, ?_⟩
      intro v hv
      have : v = [] := List.length_eq_zero_iff.1 hv.1
      subst this; exact le_rfl
    · simp only [best]
      constructor
      · intro h; cases h
      · intro h; exact absurd ⟨[], h0⟩ h
  | succ n ih =>
    intro x U S
    have hbest : best face dist (n+1) x U S =
        (U.toList.filterMap (fun y => if face x y ∈ S then none else
          (best face dist n y (U.erase y) (insert (face x y) S)).map (y :: ·))).argmax
            (weight dist x) := rfl
    generalize hLc : U.toList.filterMap (fun y => if face x y ∈ S then none else
      (best face dist n y (U.erase y) (insert (face x y) S)).map (y :: ·)) = Lc at hbest
    have hmem : ∀ c, c ∈ Lc ↔ ∃ y q, y ∈ U ∧ face x y ∉ S ∧
        best face dist n y (U.erase y) (insert (face x y) S) = some q ∧ c = y :: q := by
      intro c
      rw [← hLc, List.mem_filterMap]
      constructor
      · rintro ⟨y, hy, hc⟩
        by_cases hS : face x y ∈ S
        · simp [hS] at hc
        · rw [if_neg hS] at hc
          rcases hq : best face dist n y (U.erase y) (insert (face x y) S) with _ | q
          · rw [hq] at hc; simp at hc
          · rw [hq] at hc
            simp only [Option.map_some, Option.some.injEq] at hc
            exact ⟨y, q, Finset.mem_toList.1 hy, hS, hq, hc.symm⟩
      · rintro ⟨y, q, hy, hS, hq, rfl⟩
        exact ⟨y, Finset.mem_toList.2 hy, by rw [if_neg hS, hq]; rfl⟩
    have hlegal_of_mem : ∀ c ∈ Lc, Legal face (n+1) x U S c := by
      intro c hc
      obtain ⟨y, q, hy, hS, hq, rfl⟩ := (hmem c).1 hc
      exact (legal_cons face n x U S y q).2 ⟨hy, hS, ((ih y _ _).1 q hq).1⟩
    have hdom : ∀ v, Legal face (n+1) x U S v →
        ∃ c ∈ Lc, weight dist x v ≤ weight dist x c := by
      intro v hv
      rcases v with _ | ⟨y, q'⟩
      · exact absurd hv.1 (by simp)
      · obtain ⟨hy, hS, hq'⟩ := (legal_cons face n x U S y q').1 hv
        rcases hq : best face dist n y (U.erase y) (insert (face x y) S) with _ | q
        · exact absurd ⟨q', hq'⟩ ((ih y _ _).2.1 hq)
        · refine ⟨y :: q, (hmem _).2 ⟨y, q, hy, hS, hq, rfl⟩, ?_⟩
          have := ((ih y _ _).1 q hq).2 q' hq'
          simp only [weight]; linarith
    refine ⟨?_, ?_⟩
    · intro w hw
      rw [hbest] at hw
      have hw' : w ∈ Lc.argmax (weight dist x) := hw
      refine ⟨hlegal_of_mem w (List.argmax_mem hw'), ?_⟩
      intro v hv
      obtain ⟨c, hc, hvc⟩ := hdom v hv
      exact hvc.trans (List.le_of_mem_argmax hc hw')
    · rw [hbest, List.argmax_eq_none]
      constructor
      · rintro h ⟨v, hv⟩
        obtain ⟨c, hc, -⟩ := hdom v hv
        rw [h] at hc; simp at hc
      · intro h
        by_contra hne
        obtain ⟨c, hc⟩ := List.exists_mem_of_ne_nil _ hne
        exact h ⟨c, hlegal_of_mem c hc⟩

end dpsec

theorem legalTail_iff {d : ℕ} (n : ℕ) (x : Vertex d) (p : List (Vertex d)) :
    legalTail n x p ↔ Legal face n x (Finset.univ.erase x) ∅ p := by
  unfold legalTail Legal
  simp only [List.nodup_cons, Finset.mem_erase, Finset.mem_univ, and_true, Finset.notMem_empty,
    not_false_eq_true, implies_true]
  constructor
  · rintro ⟨h1, ⟨h2, h3⟩, h4⟩
    exact ⟨h1, h3, fun y hy h => h2 (h ▸ hy), h4⟩
  · rintro ⟨h1, h3, h2, h4⟩
    exact ⟨h1, ⟨fun hx => h2 x hx rfl, h3⟩, h4⟩

theorem part3 (d n : ℕ) (x : Vertex d) :
    (∀ w, bestTail n x = some w → legalTail n x w ∧
      ∀ v, legalTail n x v → tailLength x v ≤ tailLength x w) ∧
    (bestTail n x = none ↔ ¬ ∃ v, legalTail n x v) := by
  have h := best_spec (face (d := d)) (fun a b => dist (point a) (point b)) n x
    (Finset.univ.erase x) ∅
  simp only [← legalTail_iff] at h
  exact h

section codes

def vtx (d : ℕ) (x : ℕ) : Vertex d := fun b => x.testBit b

def pathOf (d : ℕ) (L : List ℕ) (m : ℕ) : Fin (m+1) → Vertex d := fun i => vtx d (L.getD i 0)

def wt (d z : ℕ) : ℕ := ((List.range d).filter (fun b => z.testBit b)).length

def cnt (d : ℕ) (L : List ℕ) (m k : ℕ) : ℕ :=
  ((List.range m).filter (fun i => decide (wt d (L.getD i 0 ^^^ L.getD (i+1) 0) = k))).length

theorem testBit_high {d x i : ℕ} (hx : x < 2^d) (hi : ¬ i < d) : x.testBit i = false :=
  Nat.testBit_lt_two_pow (lt_of_lt_of_le hx (Nat.pow_le_pow_right (by norm_num) (not_lt.1 hi)))

theorem vtx_inj {d x y : ℕ} (hx : x < 2^d) (hy : y < 2^d) (h : vtx d x = vtx d y) : x = y := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < d
  · exact congrFun h ⟨i, hi⟩
  · rw [testBit_high hx hi, testBit_high hy hi]

theorem face_vtx_inj {d x y x' y' : ℕ} (hx : x < 2^d) (hy : y < 2^d) (hx' : x' < 2^d)
    (hy' : y' < 2^d) (h : face (vtx d x) (vtx d y) = face (vtx d x') (vtx d y')) :
    (x ^^^ y, x &&& y) = (x' ^^^ y', x' &&& y') := by
  have key : ∀ i, (x.testBit i ^^ y.testBit i) = (x'.testBit i ^^ y'.testBit i) ∧
      (x.testBit i && y.testBit i) = (x'.testBit i && y'.testBit i) := by
    intro i
    by_cases hi : i < d
    · have h1 := congrFun h ⟨i, hi⟩
      simp only [face, vtx] at h1
      cases ha : x.testBit i <;> cases hb : y.testBit i <;> cases ha' : x'.testBit i <;>
        cases hb' : y'.testBit i <;> simp [ha, hb, ha', hb'] at h1 ⊢
    · rw [testBit_high hx hi, testBit_high hy hi, testBit_high hx' hi, testBit_high hy' hi]
      simp
  refine Prod.ext ?_ ?_
  · apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_xor, Nat.testBit_xor]
    exact (key i).1
  · apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_and, Nat.testBit_and]
    exact (key i).2

theorem pathOf_inj {d m : ℕ} {L : List ℕ} (hlen : L.length = m+1) (hlt : ∀ x ∈ L, x < 2^d)
    (hnd : L.Nodup) : Function.Injective (pathOf d L m) := by
  intro i j h
  have hi : i.val < L.length := by rw [hlen]; exact i.isLt
  have hj : j.val < L.length := by rw [hlen]; exact j.isLt
  have h1 : L.getD i 0 = L.getD j 0 := by
    apply vtx_inj (d := d) _ _ h
    · rw [List.getD_eq_getElem _ _ hi]; exact hlt _ (List.getElem_mem hi)
    · rw [List.getD_eq_getElem _ _ hj]; exact hlt _ (List.getElem_mem hj)
  rw [List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ hj] at h1
  exact Fin.ext ((hnd.getElem_inj_iff).1 h1)

theorem pathOf_faces_inj {d m : ℕ} {L : List ℕ} (hlen : L.length = m+1)
    (hlt : ∀ x ∈ L, x < 2^d)
    (hnd : (List.zipWith (fun x y => (x ^^^ y, x &&& y)) L L.tail).Nodup) :
    Function.Injective (edgeFaces (pathOf d L m)) := by
  intro i j h
  have hi : i.val < L.length := by rw [hlen]; exact Nat.lt_succ_of_lt i.isLt
  have hj : j.val < L.length := by rw [hlen]; exact Nat.lt_succ_of_lt j.isLt
  have hi1 : i.val + 1 < L.length := by rw [hlen]; exact Nat.succ_lt_succ i.isLt
  have hj1 : j.val + 1 < L.length := by rw [hlen]; exact Nat.succ_lt_succ j.isLt
  have hlt' : ∀ n, n < L.length → L.getD n 0 < 2^d := by
    intro n hn
    rw [List.getD_eq_getElem _ _ hn]; exact hlt _ (List.getElem_mem hn)
  have h1 : (L.getD i 0 ^^^ L.getD (i+1) 0, L.getD i 0 &&& L.getD (i+1) 0)
      = (L.getD j 0 ^^^ L.getD (j+1) 0, L.getD j 0 &&& L.getD (j+1) 0) :=
    face_vtx_inj (hlt' _ hi) (hlt' _ hi1) (hlt' _ hj) (hlt' _ hj1) h
  have hZ : (List.zipWith (fun x y => (x ^^^ y, x &&& y)) L L.tail).length = m := by
    simp [hlen]
  have hiZ : i.val < (List.zipWith (fun x y => (x ^^^ y, x &&& y)) L L.tail).length := by
    rw [hZ]; exact i.isLt
  have hjZ : j.val < (List.zipWith (fun x y => (x ^^^ y, x &&& y)) L L.tail).length := by
    rw [hZ]; exact j.isLt
  have h2 : (List.zipWith (fun x y => (x ^^^ y, x &&& y)) L L.tail)[i.val]
      = (List.zipWith (fun x y => (x ^^^ y, x &&& y)) L L.tail)[j.val] := by
    rw [List.getElem_zipWith, List.getElem_zipWith, List.getElem_tail, List.getElem_tail]
    rw [List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ hj,
      List.getD_eq_getElem _ _ hi1, List.getD_eq_getElem _ _ hj1] at h1
    exact h1
  exact Fin.ext ((hnd.getElem_inj_iff).1 h2)

theorem card_filter_fin (n : ℕ) (f : ℕ → Bool) :
    (Finset.univ.filter (fun b : Fin n => f b = true)).card = ((List.range n).filter f).length := by
  rw [Finset.card_filter, Fin.sum_univ_eq_sum_range (fun b => if f b = true then 1 else 0) n]
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, List.range_succ, List.filter_append, List.length_append]
    cases h : f n <;> simp [h]

theorem dim_face_vtx (d x y : ℕ) : dim (face (vtx d x) (vtx d y)) = wt d (x ^^^ y) := by
  rw [dim, free_face, wt, ← card_filter_fin]
  congr 1
  apply Finset.filter_congr
  intro b _
  simp only [vtx, Nat.testBit_xor]
  cases x.testBit b <;> cases y.testBit b <;> simp

theorem pathOf_count (d m : ℕ) (L : List ℕ) (k : ℕ) :
    (Finset.univ.filter (fun i => dim (edgeFaces (pathOf d L m) i) = k)).card = cnt d L m k := by
  rw [cnt, ← card_filter_fin]
  congr 1
  apply Finset.filter_congr
  intro i _
  rw [decide_eq_true_eq]
  have : edgeFaces (pathOf d L m) i
      = face (vtx d (L.getD i 0)) (vtx d (L.getD (i+1) 0)) := rfl
  rw [this, dim_face_vtx]

theorem sqrt_four : Real.sqrt 4 = 2 := by
  rw [show (4:ℝ) = 2^2 by norm_num]
  exact Real.sqrt_sq (by norm_num)

theorem sqrt_nine : Real.sqrt 9 = 3 := by
  rw [show (9:ℝ) = 3^2 by norm_num]
  exact Real.sqrt_sq (by norm_num)

end codes


section general
variable {d : ℕ}

theorem zmod2_cases : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide

theorem zmod2_dec : ∀ a b : ZMod 2, decide (a = 1) = decide (b = 1) → a = b := by decide

theorem zmod2_supp : ∀ a b : ZMod 2, (a ≠ 0 ↔ b ≠ 0) → a = b := by decide

theorem zmod2_ne : ∀ a b : ZMod 2, (decide (a = 1) ≠ decide (b = 1)) ↔ b - a ≠ 0 := by decide

theorem zmod2_face : ∀ a b a' b' : ZMod 2,
    (if decide (a = 1) = decide (b = 1) then some (decide (a = 1)) else none) =
      (if decide (a' = 1) = decide (b' = 1) then some (decide (a' = 1)) else none) →
    (b - a = b' - a') ∧ (b - a = 0 → a = a') := by decide

def Vof {K : Type} [Field K] (φ : K ≃+ (Fin d → ZMod 2)) (x : K) : Vertex d :=
  fun j => decide (φ x j = 1)

def Wof {K : Type} [Field K] (φ : K ≃+ (Fin d → ZMod 2)) (x : K) : ℕ :=
  (Finset.univ.filter (fun j => φ x j ≠ 0)).card

def qseq {K : Type} [Field K] (g : K) : ℕ → K
  | 0 => 0
  | i+1 => g^i

theorem Vof_inj {K : Type} [Field K] (φ : K ≃+ (Fin d → ZMod 2)) :
    Function.Injective (Vof φ) := by
  intro x y h
  apply φ.injective
  funext j
  exact zmod2_dec _ _ (congrFun h j)

theorem dim_Vof {K : Type} [Field K] (φ : K ≃+ (Fin d → ZMod 2)) (x y : K) :
    dim (face (Vof φ x) (Vof φ y)) = Wof φ (y - x) := by
  rw [dim, free_face, Wof]
  congr 1
  apply Finset.filter_congr
  intro j _
  rw [map_sub]
  exact zmod2_ne _ _

theorem face_Vof {K : Type} [Field K] (φ : K ≃+ (Fin d → ZMod 2)) {x y x' y' : K}
    (h : face (Vof φ x) (Vof φ y) = face (Vof φ x') (Vof φ y')) :
    y - x = y' - x' ∧ ∀ j, φ (y - x) j = 0 → φ x j = φ x' j := by
  have key : ∀ j, (φ y j - φ x j = φ y' j - φ x' j) ∧ (φ y j - φ x j = 0 → φ x j = φ x' j) :=
    fun j => zmod2_face _ _ _ _ (congrFun h j)
  constructor
  · apply φ.injective
    funext j
    rw [map_sub, map_sub]
    exact (key j).1
  · intro j hj
    rw [map_sub] at hj
    exact (key j).2 hj

theorem Wof_single {K : Type} [Field K] (φ : K ≃+ (Fin d → ZMod 2)) (x : K) (l : Fin d)
    (h : ∀ j, φ x j = if l = j then 1 else 0) : Wof φ x = 1 := by
  unfold Wof
  have : Finset.univ.filter (fun j => φ x j ≠ 0) = {l} := by
    ext j
    simp [h j, eq_comm]
  rw [this, Finset.card_singleton]

theorem card_Wof {K : Type} [Field K] [Fintype K] (φ : K ≃+ (Fin d → ZMod 2)) (k : ℕ) :
    (Finset.univ.filter (fun x : K => Wof φ x = k)).card = d.choose k := by
  classical
  have hc : (Finset.powersetCard k (Finset.univ : Finset (Fin d))).card = d.choose k := by
    rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  rw [← hc]
  apply Finset.card_bij (fun x _ => Finset.univ.filter (fun j => φ x j ≠ 0))
  · intro x hx
    rw [Finset.mem_powersetCard]
    exact ⟨Finset.subset_univ _, (Finset.mem_filter.1 hx).2⟩
  · intro x _ y _ hxy
    apply φ.injective
    funext j
    have hj : (φ x j ≠ 0) ↔ (φ y j ≠ 0) := by
      have := Finset.ext_iff.1 hxy j
      simpa using this
    exact zmod2_supp _ _ hj
  · intro s hs
    refine ⟨φ.symm (fun j => if j ∈ s then 1 else 0), ?_, ?_⟩
    · rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      unfold Wof
      rw [AddEquiv.apply_symm_apply, ← (Finset.mem_powersetCard.1 hs).2]
      congr 1
      ext j
      simp
    · ext j
      simp

theorem general_construction {K : Type} [Field K] [Fintype K] (d : ℕ) (hd : 2 ≤ d)
    (hcard : Fintype.card K = 2^d) (g : K) (hg : orderOf g = 2^d - 1) (hg2 : g - 1 ≠ 1)
    (φ : K ≃+ (Fin d → ZMod 2)) (l₁ l₂ : Fin d)
    (h1 : ∀ j, φ 1 j = if l₁ = j then 1 else 0)
    (h2 : ∀ j, φ (g^(2^d-2) * (g - 1)) j = if l₂ = j then 1 else 0) :
    ∃ p : Fin ((2^d-1)+1) → Vertex d, Function.Injective p ∧
      Function.Injective (edgeFaces p) ∧
      (∀ k : ℕ, 0 < k →
        (Finset.univ.filter (fun i => dim (edgeFaces p i)=k)).card = d.choose k) := by
  classical
  have hN4 : 4 ≤ 2^d := by
    calc 4 = 2^2 := by norm_num
      _ ≤ 2^d := Nat.pow_le_pow_right (by norm_num) hd
  obtain ⟨N', hN'⟩ : ∃ N', 2^d - 1 = N' + 1 := ⟨2^d - 2, by omega⟩
  have hN'2 : 2^d - 2 = N' := by omega
  rw [hN'2] at h2
  rw [hN'] at hg
  rw [hN']
  have hgN : g^(N'+1) = 1 := by rw [← hg]; exact pow_orderOf_eq_one g
  have hg0 : g ≠ 0 := by
    intro h
    rw [h, zero_pow (Nat.succ_ne_zero _)] at hgN
    exact zero_ne_one hgN
  have hg1 : g - 1 ≠ 0 := by
    intro h
    have : g = 1 := sub_eq_zero.1 h
    rw [this, orderOf_one] at hg
    omega
  have hpow : ∀ i j, i < N'+1 → j < N'+1 → g^i = g^j → i = j := by
    intro i j hi hj h
    exact pow_injOn_Iio_orderOf (by rw [hg]; exact hi) (by rw [hg]; exact hj) h
  have hγinj : ∀ i j, i < N'+1 → j < N'+1 → g^i * (g-1) = g^j * (g-1) → i = j :=
    fun i j hi hj h => hpow i j hi hj (mul_right_cancel₀ hg1 h)
  have hδ0 : qseq g 1 - qseq g 0 = 1 := by simp [qseq]
  have hδs : ∀ n, qseq g (n+1+1) - qseq g (n+1) = g^n * (g - 1) := by
    intro n
    simp only [qseq]
    ring
  have hW1 : Wof φ 1 = 1 := Wof_single φ 1 l₁ h1
  have hW2 : Wof φ (g^N' * (g-1)) = 1 := Wof_single φ _ l₂ h2
  have hkey : ∀ j, j + 1 < N' + 1 → g^j * (g-1) = 1 →
      (∀ l, φ 1 l = 0 → φ (g^j) l = 0) → False := by
    intro j hj hγ hfix
    rcases zmod2_cases (φ (g^j) l₁) with hc | hc
    · have h0 : φ (g^j) = 0 := by
        funext l
        by_cases hl : l₁ = l
        · rw [← hl, hc]; rfl
        · exact hfix l (by rw [h1 l, if_neg hl])
      have : g^j = 0 := by
        apply φ.injective
        rw [h0, map_zero]
      exact pow_ne_zero j hg0 this
    · have h0 : φ (g^j) = φ 1 := by
        funext l
        by_cases hl : l₁ = l
        · rw [← hl, hc, h1 l₁, if_pos rfl]
        · rw [hfix l (by rw [h1 l, if_neg hl]), h1 l, if_neg hl]
      have hj1 : g^j = 1 := φ.injective h0
      have hj0 : j = 0 := hpow j 0 (by omega) (by omega) (by rw [hj1, pow_zero])
      rw [hj0, pow_zero, one_mul] at hγ
      exact hg2 hγ
  refine ⟨fun i => Vof φ (qseq g i), ?_, ?_, ?_⟩
  · intro i j h
    have hq : qseq g i = qseq g j := Vof_inj φ h
    obtain ⟨i, hi⟩ := i
    obtain ⟨j, hj⟩ := j
    apply Fin.ext
    change qseq g i = qseq g j at hq
    show i = j
    rcases i with _ | i <;> rcases j with _ | j
    · rfl
    · exact absurd hq.symm (pow_ne_zero j hg0)
    · exact absurd hq (pow_ne_zero i hg0)
    · exact congrArg (· + 1) (hpow i j (by omega) (by omega) hq)
  · intro i j h
    obtain ⟨i, hi⟩ := i
    obtain ⟨j, hj⟩ := j
    apply Fin.ext
    show i = j
    have h' : face (Vof φ (qseq g i)) (Vof φ (qseq g (i+1)))
        = face (Vof φ (qseq g j)) (Vof φ (qseq g (j+1))) := h
    obtain ⟨hδ, hfix⟩ := face_Vof φ h'
    rcases i with _ | i <;> rcases j with _ | j
    · rfl
    · exfalso
      rw [hδ0, hδs] at hδ
      refine hkey j hj hδ.symm ?_
      intro l hl
      have h3 := hfix l (by rw [hδ0]; exact hl)
      simp only [qseq, map_zero] at h3
      exact h3.symm
    · exfalso
      rw [hδ0, hδs] at hδ
      refine hkey i hi hδ ?_
      intro l hl
      have h3 := hfix l (by rw [hδs, hδ]; exact hl)
      simp only [qseq, map_zero] at h3
      exact h3
    · rw [hδs, hδs] at hδ
      exact congrArg (· + 1) (hγinj i j (by omega) (by omega) hδ)
  · intro k hk
    have hW0 : Wof φ 0 ≠ k := by
      have : Wof φ 0 = 0 := by simp [Wof]
      omega
    have e1 : (Finset.univ.filter (fun i : Fin (N'+1) =>
        dim (edgeFaces (fun i : Fin (N'+1+1) => Vof φ (qseq g i)) i) = k)).card
        = ∑ n ∈ Finset.range (N'+1),
            (if Wof φ (qseq g (n+1) - qseq g n) = k then 1 else 0) := by
      rw [Finset.card_filter, ← Fin.sum_univ_eq_sum_range
        (fun n => if Wof φ (qseq g (n+1) - qseq g n) = k then 1 else 0)]
      apply Finset.sum_congr rfl
      intro i _
      have : edgeFaces (fun i : Fin (N'+1+1) => Vof φ (qseq g i)) i
          = face (Vof φ (qseq g i)) (Vof φ (qseq g (i+1))) := rfl
      rw [this, dim_Vof]
    rw [e1, Finset.sum_range_succ', hδ0, hW1]
    simp only [hδs]
    have e2 : ∑ n ∈ Finset.range N', (if Wof φ (g^n * (g-1)) = k then 1 else 0)
          + (if 1 = k then 1 else 0)
        = ∑ n ∈ Finset.range (N'+1), (if Wof φ (g^n * (g-1)) = k then 1 else 0) := by
      rw [Finset.sum_range_succ, hW2]
    rw [e2]
    have hinjOn : ∀ a ∈ Finset.range (N'+1), ∀ b ∈ Finset.range (N'+1),
        g^a * (g-1) = g^b * (g-1) → a = b :=
      fun a ha b hb hab => hγinj a b (Finset.mem_range.1 ha) (Finset.mem_range.1 hb) hab
    have himg : (Finset.range (N'+1)).image (fun n => g^n * (g-1)) = Finset.univ.erase 0 := by
      apply Finset.eq_of_subset_of_card_le
      · intro x hx
        obtain ⟨n, -, rfl⟩ := Finset.mem_image.1 hx
        exact Finset.mem_erase.2 ⟨mul_ne_zero (pow_ne_zero n hg0) hg1, Finset.mem_univ _⟩
      · rw [Finset.card_image_of_injOn hinjOn, Finset.card_range,
          Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, hcard]
        omega
    rw [← Finset.sum_image (f := fun x => if Wof φ x = k then 1 else 0)
      (g := fun n => g^n * (g-1)) (s := Finset.range (N'+1)) hinjOn]
    rw [himg, Finset.sum_erase _ (by rw [if_neg hW0]), ← Finset.card_filter, card_Wof]

theorem galois_main (d : ℕ) (hd : 2 ≤ d) :
    ∃ p : Fin ((2^d-1)+1) → Vertex d, Function.Injective p ∧
      Function.Injective (edgeFaces p) ∧
      (∀ k : ℕ, 0 < k →
        (Finset.univ.filter (fun i => dim (edgeFaces p i)=k)).card = d.choose k) := by
  classical
  have hd0 : d ≠ 0 := by omega
  have : Fintype (GaloisField 2 d) := Fintype.ofFinite _
  have hcard : Fintype.card (GaloisField 2 d) = 2^d := by
    rw [← Nat.card_eq_fintype_card]; exact GaloisField.card 2 d hd0
  obtain ⟨gu, hgu⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := (GaloisField 2 d)ˣ)
  have hg : orderOf (gu : GaloisField 2 d) = 2^d - 1 := by
    rw [orderOf_units, hgu, Nat.card_units, GaloisField.card 2 d hd0]
  have h2 : (2 : GaloisField 2 d) = 0 := by
    have := CharP.cast_eq_zero (GaloisField 2 d) 2
    exact_mod_cast this
  have hg0 : (gu : GaloisField 2 d) ≠ 0 := gu.ne_zero
  have hg2 : (gu : GaloisField 2 d) - 1 ≠ 1 := by
    intro h
    apply hg0
    have : (gu : GaloisField 2 d) = 2 := by linear_combination h
    rw [this, h2]
  have hN4 : 4 ≤ 2^d := by
    calc 4 = 2^2 := by norm_num
      _ ≤ 2^d := Nat.pow_le_pow_right (by norm_num) hd
  have hgN : (gu : GaloisField 2 d)^(2^d - 1) = 1 := by
    rw [← hg]; exact pow_orderOf_eq_one _
  have hg1 : (gu : GaloisField 2 d) - 1 ≠ 0 := by
    intro h
    have : (gu : GaloisField 2 d) = 1 := sub_eq_zero.1 h
    rw [this, orderOf_one] at hg
    omega
  have hu0 : (gu : GaloisField 2 d)^(2^d-2) * ((gu : GaloisField 2 d) - 1) ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ hg0) hg1
  have hu1 : 1 + (gu : GaloisField 2 d)^(2^d-2) * ((gu : GaloisField 2 d) - 1) ≠ 0 := by
    intro h
    have e : (gu : GaloisField 2 d)^(2^d-2) * gu = 1 := by
      rw [← pow_succ, show 2^d - 2 + 1 = 2^d - 1 by omega]
      exact hgN
    have : (gu : GaloisField 2 d)^(2^d-2) = 0 := by
      linear_combination (-1 : GaloisField 2 d) * h + e + h2
    exact pow_ne_zero _ hg0 this
  have hli : LinearIndependent (ZMod 2)
      ![(1 : GaloisField 2 d), (gu : GaloisField 2 d)^(2^d-2) * ((gu : GaloisField 2 d) - 1)] := by
    rw [LinearIndependent.pair_iff]
    intro s t hst
    rcases zmod2_cases s with rfl | rfl <;> rcases zmod2_cases t with rfl | rfl
    · exact ⟨rfl, rfl⟩
    · exfalso
      rw [zero_smul, one_smul, zero_add] at hst
      exact hu0 hst
    · exfalso
      rw [zero_smul, one_smul, add_zero] at hst
      exact one_ne_zero hst
    · exfalso
      rw [one_smul, one_smul] at hst
      exact hu1 hst
  have m1 : (1 : GaloisField 2 d) ∈ hli.linearIndepOn_id.extend (Set.subset_univ _) :=
    Module.Basis.subset_extend _ ⟨0, rfl⟩
  have m2 : (gu : GaloisField 2 d)^(2^d-2) * ((gu : GaloisField 2 d) - 1)
      ∈ hli.linearIndepOn_id.extend (Set.subset_univ _) :=
    Module.Basis.subset_extend _ ⟨1, rfl⟩
  have : Fintype ↥(hli.linearIndepOn_id.extend (Set.subset_univ _)) := Fintype.ofFinite _
  have hcardι : Fintype.card ↥(hli.linearIndepOn_id.extend (Set.subset_univ _)) = d := by
    rw [← Module.finrank_eq_card_basis (Module.Basis.extend hli.linearIndepOn_id)]
    exact GaloisField.finrank 2 hd0
  have hB1 : ((Module.Basis.extend hli.linearIndepOn_id).reindex
      (Fintype.equivFinOfCardEq hcardι)) (Fintype.equivFinOfCardEq hcardι ⟨1, m1⟩) = 1 := by
    rw [Module.Basis.reindex_apply, Equiv.symm_apply_apply]
    exact Module.Basis.extend_apply_self _ _
  have hB2 : ((Module.Basis.extend hli.linearIndepOn_id).reindex
      (Fintype.equivFinOfCardEq hcardι)) (Fintype.equivFinOfCardEq hcardι ⟨_, m2⟩)
      = (gu : GaloisField 2 d)^(2^d-2) * ((gu : GaloisField 2 d) - 1) := by
    rw [Module.Basis.reindex_apply, Equiv.symm_apply_apply]
    exact Module.Basis.extend_apply_self _ _
  refine general_construction d hd hcard gu hg hg2
    ((Module.Basis.extend hli.linearIndepOn_id).reindex
      (Fintype.equivFinOfCardEq hcardι)).equivFun.toAddEquiv
    (Fintype.equivFinOfCardEq hcardι ⟨1, m1⟩) (Fintype.equivFinOfCardEq hcardι ⟨_, m2⟩) ?_ ?_
  · intro j
    have h3 := Module.Basis.equivFun_self ((Module.Basis.extend hli.linearIndepOn_id).reindex
      (Fintype.equivFinOfCardEq hcardι)) (Fintype.equivFinOfCardEq hcardι ⟨1, m1⟩) j
    rw [hB1] at h3
    exact h3
  · intro j
    have h3 := Module.Basis.equivFun_self ((Module.Basis.extend hli.linearIndepOn_id).reindex
      (Fintype.equivFinOfCardEq hcardι)) (Fintype.equivFinOfCardEq hcardι ⟨_, m2⟩) j
    rw [hB2] at h3
    exact h3

theorem part4 (d : ℕ) : ∃ p : Fin ((2^d-1)+1) → Vertex d, Function.Injective p ∧ Simple p ∧
    (∀ k : ℕ, 0 < k →
      (Finset.univ.filter (fun i => dim (edgeFaces p i)=k)).card = d.choose k) ∧
    euclideanLength p = ∑ k ∈ Finset.range (d+1), (d.choose k:ℝ)*Real.sqrt k := by
  have main : ∃ p : Fin ((2^d-1)+1) → Vertex d, Function.Injective p ∧
      Function.Injective (edgeFaces p) ∧
      (∀ k : ℕ, 0 < k →
        (Finset.univ.filter (fun i => dim (edgeFaces p i)=k)).card = d.choose k) := by
    rcases Nat.lt_or_ge d 2 with hd | hd
    · interval_cases d
      · refine ⟨pathOf 0 [0] 0, pathOf_inj rfl (by decide) (by decide),
          pathOf_faces_inj rfl (by decide) (by decide), ?_⟩
        intro k hk
        refine (pathOf_count 0 0 [0] k).trans ?_
        rw [Nat.choose_eq_zero_of_lt hk]
        rfl
      · refine ⟨pathOf 1 [0, 1] 1, pathOf_inj rfl (by decide) (by decide),
          pathOf_faces_inj rfl (by decide) (by decide), ?_⟩
        intro k hk
        refine (pathOf_count 1 1 [0, 1] k).trans ?_
        rcases Nat.lt_or_ge k 2 with hk2 | hk2
        · interval_cases k
          decide
        · rw [Nat.choose_eq_zero_of_lt hk2]
          have hw : wt 1 1 = 1 := by decide
          have hne : ¬ (1 = k) := by omega
          simp [cnt, hw, hne]
    · exact galois_main d hd
  obtain ⟨p, hinj, hfinj, hcount⟩ := main
  refine ⟨p, hinj, (simple_iff p hinj).2 hfinj, hcount, ?_⟩
  rw [length_eq_counts]
  apply Finset.sum_congr rfl
  intro k _
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  · rw [hcount k hk]

end general

theorem length_of_counts {d m : ℕ} {L : List ℕ} (c : List ℕ)
    (hc : ∀ k < d+1, cnt d L m k = c.getD k 0) :
    euclideanLength (pathOf d L m)
      = ∑ k ∈ Finset.range (d+1), ((c.getD k 0 : ℕ) : ℝ) * Real.sqrt k := by
  rw [length_eq_counts]
  apply Finset.sum_congr rfl
  intro k hk
  rw [pathOf_count, hc k (Finset.mem_range.1 hk)]

def L5 : List ℕ := [0,7,29,3,12,26,23,1,22,5,11,24,15,20,25,30,17,31,2,27,4,10,13,6,28,9,16,14,18,21,8,19]

set_option maxRecDepth 100000 in
theorem c5len : L5.length = 31 + 1 := by decide +kernel

set_option maxRecDepth 100000 in
theorem c5lt : ∀ x ∈ L5, x < 2^5 := by decide +kernel

set_option maxRecDepth 100000 in
theorem c5nd : L5.Nodup := by decide +kernel

set_option maxRecDepth 100000 in
theorem c5fn : (List.zipWith (fun x y => (x ^^^ y, x &&& y)) L5 L5.tail).Nodup := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem c5cnt : ∀ k < 6, cnt 5 L5 31 k = [0, 0, 0, 20, 10, 1].getD k 0 := by decide +kernel

theorem attained5 : attained 5 (Real.sqrt 5 + 20 + 20*Real.sqrt 3) := by
  have hinj := pathOf_inj c5len c5lt c5nd
  have hfinj := pathOf_faces_inj c5len c5lt c5fn
  have hsimple := (simple_iff _ hinj).2 hfinj
  have hlen := length_of_counts _ c5cnt
  have hbud : budget 5 3 = Real.sqrt 5 + 20 + 20*Real.sqrt 3 := by
    simp [budget, extra, Finset.sum_range_succ, Nat.choose, sqrt_four]
    ring
  refine ⟨31, pathOf 5 L5 31, by norm_num, hinj, hsimple, ?_, ?_⟩
  · rw [hlen]
    simp [Finset.sum_range_succ, sqrt_four]
    ring
  · intro j q hq hsq
    rw [← hbud]
    exact budget_bound q hq hsq 3

def L6 : List ℕ := [0,15,53,58,39,60,7,40,54,5,46,9,23,12,27,37,18,13,52,14,50,4,57,38,11,62,21,42,19,8,63,3,20,10,33,6,51,29,48,45,30,49,2,31,41,28,59,16,55,32,47,56,22,43,24,34,25,35,61,1,44,26,36,17]

set_option maxRecDepth 100000 in
theorem c6len : L6.length = 63 + 1 := by decide +kernel

set_option maxRecDepth 100000 in
theorem c6lt : ∀ x ∈ L6, x < 2^6 := by decide +kernel

set_option maxRecDepth 100000 in
theorem c6nd : L6.Nodup := by decide +kernel

set_option maxRecDepth 100000 in
theorem c6fn : (List.zipWith (fun x y => (x ^^^ y, x &&& y)) L6 L6.tail).Nodup := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem c6cnt : ∀ k < 7, cnt 6 L6 63 k = [0, 0, 0, 0, 50, 12, 1].getD k 0 := by decide +kernel

theorem attained6 : attained 6 (Real.sqrt 6 + 12*Real.sqrt 5 + 100) := by
  have hinj := pathOf_inj c6len c6lt c6nd
  have hfinj := pathOf_faces_inj c6len c6lt c6fn
  have hsimple := (simple_iff _ hinj).2 hfinj
  have hlen := length_of_counts _ c6cnt
  have hbud : budget 6 4 = Real.sqrt 6 + 12*Real.sqrt 5 + 100 := by
    simp [budget, extra, Finset.sum_range_succ, Nat.choose, sqrt_four]
    ring
  refine ⟨63, pathOf 6 L6 63, by norm_num, hinj, hsimple, ?_, ?_⟩
  · rw [hlen]
    simp [Finset.sum_range_succ, sqrt_four]
    ring
  · intro j q hq hsq
    rw [← hbud]
    exact budget_bound q hq hsq 4

def L7 : List ℕ := [0,31,36,74,33,22,72,37,80,42,5,56,65,38,57,100,43,16,46,112,12,103,48,70,53,110,20,73,39,94,34,127,44,90,52,77,82,9,62,75,4,83,104,15,88,111,2,13,126,64,49,66,109,24,117,78,21,58,96,59,8,55,10,121,54,81,108,18,93,14,97,28,50,95,40,119,25,101,92,115,45,91,41,23,123,7,113,26,35,79,114,29,122,3,125,102,19,105,87,32,124,98,85,11,118,69,47,120,27,68,63,84,107,116,99,6,17,106,86,60,67,30,51,89,71,61,1,76]

set_option maxRecDepth 100000 in
theorem c7len : L7.length = 127 + 1 := by decide +kernel

set_option maxRecDepth 100000 in
theorem c7lt : ∀ x ∈ L7, x < 2^7 := by decide +kernel

set_option maxRecDepth 100000 in
theorem c7nd : L7.Nodup := by decide +kernel

set_option maxRecDepth 100000 in
theorem c7fn : (List.zipWith (fun x y => (x ^^^ y, x &&& y)) L7 L7.tail).Nodup := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem c7cnt : ∀ k < 8, cnt 7 L7 127 k = [0, 0, 0, 0, 28, 84, 14, 1].getD k 0 := by decide +kernel

theorem attained7 : attained 7 (Real.sqrt 7 + 14*Real.sqrt 6 + 84*Real.sqrt 5 + 56) := by
  have hinj := pathOf_inj c7len c7lt c7nd
  have hfinj := pathOf_faces_inj c7len c7lt c7fn
  have hsimple := (simple_iff _ hinj).2 hfinj
  have hlen := length_of_counts _ c7cnt
  have hbud : budget 7 4 = Real.sqrt 7 + 14*Real.sqrt 6 + 84*Real.sqrt 5 + 56 := by
    simp [budget, extra, Finset.sum_range_succ, Nat.choose, sqrt_four]
    ring
  refine ⟨127, pathOf 7 L7 127, by norm_num, hinj, hsimple, ?_, ?_⟩
  · rw [hlen]
    simp [Finset.sum_range_succ, sqrt_four]
    ring
  · intro j q hq hsq
    rw [← hbud]
    exact budget_bound q hq hsq 4

def L8 : List ℕ := [0,183,192,43,181,11,196,49,14,161,10,177,42,204,34,206,163,60,75,179,104,51,74,33,90,39,213,35,76,186,7,234,19,40,207,58,68,235,2,241,47,197,187,102,57,202,54,41,211,106,220,98,173,26,224,55,212,169,244,59,236,91,170,148,46,229,218,103,221,96,190,17,107,21,123,135,110,81,38,152,199,27,245,66,205,3,246,141,208,79,16,203,37,156,65,166,201,48,247,4,99,174,53,122,209,45,198,62,149,115,200,182,109,151,78,117,146,71,252,147,254,83,52,143,124,133,232,159,88,191,84,131,188,85,248,167,94,180,217,175,28,194,237,24,253,195,157,105,215,9,87,140,112,189,80,63,176,13,114,134,251,72,158,77,160,61,130,95,164,121,132,223,8,228,18,93,6,233,150,239,25,238,69,154,113,230,136,243,30,242,129,70,249,86,138,119,185,226,125,82,165,118,172,155,116,171,12,145,101,22,139,20,127,225,56,5,120,214,36,222,193,184,31,144,73,240,15,128,126,227,89,44,153,162,255,1,219,32,111,168,231,137,108,23,64,250,97,210,29,100,216,50,142,67,92,178]

set_option maxRecDepth 100000 in
theorem c8len : L8.length = 255 + 1 := by decide +kernel

set_option maxRecDepth 100000 in
theorem c8lt : ∀ x ∈ L8, x < 2^8 := by decide +kernel

set_option maxRecDepth 100000 in
theorem c8nd : L8.Nodup := by decide +kernel

set_option maxRecDepth 100000 in
theorem c8fn : (List.zipWith (fun x y => (x ^^^ y, x &&& y)) L8 L8.tail).Nodup := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem c8cnt : ∀ k < 9, cnt 8 L8 255 k = [0, 0, 0, 0, 0, 126, 112, 16, 1].getD k 0 := by decide +kernel

theorem attained8 : attained 8 (Real.sqrt 8 + 16*Real.sqrt 7 + 112*Real.sqrt 6 + 126*Real.sqrt 5) := by
  have hinj := pathOf_inj c8len c8lt c8nd
  have hfinj := pathOf_faces_inj c8len c8lt c8fn
  have hsimple := (simple_iff _ hinj).2 hfinj
  have hlen := length_of_counts _ c8cnt
  have hbud : budget 8 5 = Real.sqrt 8 + 16*Real.sqrt 7 + 112*Real.sqrt 6 + 126*Real.sqrt 5 := by
    simp [budget, extra, Finset.sum_range_succ, Nat.choose]
    ring
  refine ⟨255, pathOf 8 L8 255, by norm_num, hinj, hsimple, ?_, ?_⟩
  · rw [hlen]
    simp [Finset.sum_range_succ, sqrt_four]
    ring
  · intro j q hq hsq
    rw [← hbud]
    exact budget_bound q hq hsq 5

def L9 : List ℕ := [0,63,64,55,264,23,473,3,486,1,493,7,477,4,494,2,373,6,241,38,508,39,152,37,402,5,509,322,45,194,21,505,35,511,13,98,407,8,381,70,281,34,397,51,333,130,93,32,506,269,118,384,87,429,102,29,66,191,68,426,71,185,22,482,69,438,17,507,388,67,443,77,258,127,401,101,504,151,353,510,20,441,76,496,262,221,326,489,15,377,10,249,12,250,285,134,25,488,261,440,14,437,198,9,497,135,345,36,463,19,445,11,470,47,502,259,472,293,217,103,313,133,358,121,404,73,230,41,327,169,263,57,78,498,173,454,58,390,27,166,283,167,409,422,376,139,294,476,171,484,153,46,413,490,309,136,500,59,466,317,138,433,271,216,307,248,31,436,105,158,425,343,408,43,465,79,312,141,480,89,492,211,61,483,280,143,371,168,499,157,100,137,368,223,370,237,442,86,189,378,393,354,411,229,24,374,385,28,435,95,450,159,456,187,132,361,155,342,131,310,225,444,219,165,410,481,154,33,380,386,251,300,474,149,346,145,372,201,356,150,424,279,120,147,359,177,266,209,30,360,214,352,215,56,475,364,199,184,231,297,182,109,394,197,338,365,148,457,181,324,188,369,392,295,140,467,104,479,228,83,260,183,464,366,403,126,256,379,44,491,85,175,432,383,232,406,40,278,200,382,391,362,180,270,244,26,421,458,60,227,328,52,233,18,108,459,252,257,54,449,350,176,478,164,274,161,314,192,427,53,455,296,468,301,114,405,334,245,347,417,125,129,119,412,96,395,94,179,452,267,242,399,246,344,142,116,330,247,396,503,268,49,254,265,501,110,448,115,292,235,414,329,243,284,451,117,428,97,415,88,471,416,218,289,286,213,122,196,186,453,48,363,222,298,210,303,469,226,389,178,462,315,485,123,308,495,128,253,290,351,112,207,160,340,107,208,398,81,419,276,74,487,273,106,439,124,331,84,431,304,195,348,291,90,305,92,311,80,163,277,72,387,255,323,144,111,282,423,332,418,212,42,193,302,220,375,206,299,400,203,50,460,434,367,82,174,349,430,337,318,325,240,447,204,288,238,306,172,75,190,335,113,461,99,272,170,275,156,320,287,65,420,91,446,224,62,321,162,339,234,341,239,146,316,355,236,319,202,357,16,205,336]

set_option maxRecDepth 100000 in
theorem c9len : L9.length = 511 + 1 := by decide +kernel

set_option maxRecDepth 100000 in
theorem c9lt : ∀ x ∈ L9, x < 2^9 := by decide +kernel

set_option maxRecDepth 100000 in
theorem c9nd : L9.Nodup := by decide +kernel

set_option maxRecDepth 100000 in
theorem c9fn : (List.zipWith (fun x y => (x ^^^ y, x &&& y)) L9 L9.tail).Nodup := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem c9cnt : ∀ k < 10, cnt 9 L9 511 k = [0, 0, 0, 0, 0, 0, 348, 144, 18, 1].getD k 0 := by decide +kernel

theorem attained9 : attained 9 (3 + 18*Real.sqrt 8 + 144*Real.sqrt 7 + 348*Real.sqrt 6) := by
  have hinj := pathOf_inj c9len c9lt c9nd
  have hfinj := pathOf_faces_inj c9len c9lt c9fn
  have hsimple := (simple_iff _ hinj).2 hfinj
  have hlen := length_of_counts _ c9cnt
  have hbud : budget 9 6 = 3 + 18*Real.sqrt 8 + 144*Real.sqrt 7 + 348*Real.sqrt 6 := by
    simp [budget, extra, Finset.sum_range_succ, Nat.choose, sqrt_nine]
    ring
  refine ⟨511, pathOf 9 L9 511, by norm_num, hinj, hsimple, ?_, ?_⟩
  · rw [hlen]
    simp [Finset.sum_range_succ, sqrt_four, sqrt_nine]
    ring
  · intro j q hq hsq
    rw [← hbud]
    exact budget_bound q hq hsq 6

end OMA.Proof297911

theorem OMA.solution : type_of% @OMA.S_mo_297911.main := by
  exact ⟨fun _ _ p hp => OMA.Proof297911.simple_iff p hp,
    fun _ _ p hp hs t => OMA.Proof297911.budget_bound p hp hs t,
    OMA.Proof297911.part3, OMA.Proof297911.part4,
    OMA.Proof297911.attained5, OMA.Proof297911.attained6, OMA.Proof297911.attained7,
    OMA.Proof297911.attained8, OMA.Proof297911.attained9⟩
