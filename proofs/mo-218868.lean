import OMAStatements.S_mo_218868

/-!
# Directions avoiding lattice supporting rays

Source https://mathoverflow.net/questions/218868 by Garabed Gulbenkian,
CC BY-SA. The discussion mentions using digits for known undecidable
questions. Here the extremum is specified instead by a lattice
construction and a quantitative separation condition.

At every depth the number of distinct plane sets is finite. Each
contributes an interval centered at a supporting slope. The chosen
margins leave at least three quarters of the unit interval untouched.
The least remaining point is well defined because the holes are open.

The arithmetic argument only enters the proof. Planes and quadrics,
Boolean operations and projection suffice to describe the graphs of
all partial recursive functions. The finite histories are encoded
using Gödel's beta function lemma. A moving line with computable
rational slopes tending to x sweeps out a definable region of lattice
points eventually below it. Its supporting slope is x, even with no
bound on how slowly the line converges. Thus x cannot survive.
-/

/-!
## Calculus of projected lattice regions
-/

open Set MeasureTheory OMA.S_mo_218868
open scoped ENNReal
noncomputable section
namespace Rays

variable {ι κ : Type}

lemma finite_regions (ι : Type) [Finite ι] (k : ℕ) : (regions ι k).Finite := by
  induction k generalizing ι with
  | zero =>
    simp only [regions,basic]
    repeat' first | apply Set.Finite.union | exact Set.finite_range _
  | succ k ih =>
    rw [regions]
    exact (((ih ι).union ((ih ι).image _)).union ((ih ι).image2 _ (ih ι))).union
      ((ih (Option ι)).image _)

lemma ascending (ι : Type) : Monotone (regions ι) := by
  apply monotone_nat_of_le_succ
  intro k P h
  rw [regions]
  exact Or.inl (Or.inl (Or.inl h))

def D (P : Locus ι) : Prop := ∃ k, P ∈ regions ι k

variable {P Q : Locus ι}

lemma D.congr (h : D P) (he : ∀ v, P v ↔ Q v) : D Q :=
  (funext (fun v => propext (he v)) : P = Q) ▸ h

lemma D.neg (h : D P) : D (fun v => ¬P v) := by
  obtain ⟨k,hk⟩ := h
  refine ⟨k+1,?_⟩
  rw [regions]
  exact Or.inl (Or.inl (Or.inr ⟨P,hk,rfl⟩))

lemma D.conj (h : D P) (g : D Q) : D (fun v => P v ∧ Q v) := by
  obtain ⟨k,hk⟩ := h
  obtain ⟨m,hm⟩ := g
  refine ⟨max k m+1,?_⟩
  rw [regions]
  exact Or.inl (Or.inr ⟨P,ascending ι (le_max_left _ _) hk,Q,ascending ι (le_max_right _ _) hm,rfl⟩)

lemma D.disj (h : D P) (g : D Q) : D (fun v => P v ∨ Q v) :=
  (h.neg.conj g.neg).neg.congr (by intro; tauto)

lemma D.imp (h : D P) (g : D Q) : D (fun v => P v → Q v) :=
  (h.conj g.neg).neg.congr (by intro; tauto)

lemma D.ex {R : (ι → ℕ) → ℕ → Prop}
    (h : D (fun v : Option ι → ℕ => R (v ∘ some) (v none))) :
    D (fun v => ∃ t, R v t) := by
  obtain ⟨k,hk⟩ := h
  refine ⟨k+1,?_⟩
  rw [regions]
  exact Or.inr ⟨_,hk,rfl⟩

lemma D.all {R : (ι → ℕ) → ℕ → Prop}
    (h : D (fun v : Option ι → ℕ => R (v ∘ some) (v none))) :
    D (fun v => ∀ t, R v t) :=
  (D.ex (R := fun v t => ¬R v t) h.neg).neg.congr (by simp)

abbrev Expr (ι : Type) := (ι → ℕ) → ℕ

def V (a : Expr ι) : Prop :=
  ∀ ⦃κ : Type⦄ (σ : ι → κ) (i : κ), D fun v => a (v ∘ σ) = v i

variable {a b c : Expr ι}

lemma V.rename (ha : V a) (σ : ι → κ) : V (fun v => a (v ∘ σ)) :=
  fun ⦃_⦄ τ i => ha (τ ∘ σ) i

lemma V.up (ha : V a) : V (fun v : Option ι → ℕ => a (v ∘ some)) :=
  ha.rename some

lemma var (i : ι) : V (fun v => v i) := by
  intro κ σ j
  exact ⟨0,Or.inl (Or.inl (Or.inl (Or.inr ⟨(σ i,j),rfl⟩)))⟩

lemma v0 : V (fun _ : ι → ℕ => 0) := by
  intro κ σ j
  have h : D (fun v : κ → ℕ => v j = 0) :=
    ⟨0,Or.inl (Or.inl (Or.inl (Or.inl (Or.inl ⟨j,rfl⟩))))⟩
  exact h.congr fun v => eq_comm

lemma v1 : V (fun _ : ι → ℕ => 1) := by
  intro κ σ j
  have h : D (fun v : κ → ℕ => v j = 1) :=
    ⟨0,Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨j,rfl⟩))))⟩
  exact h.congr fun v => eq_comm

lemma V.eq (ha : V a) (hb : V b) : D (fun v => a v = b v) := by
  have hh : D (fun v => ∃ t, a v = t ∧ b v = t) :=
    D.ex ((ha some none).conj (hb some none))
  exact hh.congr fun v => by simp [eq_comm]

lemma V.bin {f : ℕ → ℕ → ℕ}
    (h : ∀ {κ : Type} (i j k : κ), D (fun v => f (v i) (v j) = v k))
    (ha : V a) (hb : V b) : V (fun v => f (a v) (b v)) := by
  intro κ σ k
  have hh : D (fun v : κ → ℕ => ∃ x y,
      a (v ∘ σ) = x ∧ b (v ∘ σ) = y ∧ f x y = v k) := by
    apply D.ex
    apply D.ex
    exact ((ha.rename σ).up some (some none)).conj
      (((hb.rename σ).up some none).conj (h (some none) none (some (some k))))
  exact hh.congr fun v => by simp

lemma V.add (ha : V a) (hb : V b) : V (fun v => a v + b v) :=
  V.bin (f := Nat.add) (fun i j k => ⟨0,Or.inl (Or.inr ⟨(i,j,k),rfl⟩)⟩) ha hb

lemma V.mul (ha : V a) (hb : V b) : V (fun v => a v * b v) :=
  V.bin (f := Nat.mul) (fun i j k => ⟨0,Or.inr ⟨(i,j,k),rfl⟩⟩) ha hb

lemma V.lt (ha : V a) (hb : V b) : D (fun v => a v < b v) := by
  have hh : D (fun v => ∃ x y, a v = x ∧ b v = y ∧ x < y) := by
    apply D.ex
    apply D.ex
    exact (ha.up some (some none)).conj ((hb.up some none).conj
      ⟨0,Or.inl (Or.inl (Or.inr ⟨(some none,none),rfl⟩))⟩)
  exact hh.congr fun v => by simp

end Rays
end

noncomputable section
namespace Rays

variable {ι : Type} {a b : Expr ι}

lemma V.pair (ha : V a) (hb : V b) : V (fun v => Nat.pair (a v) (b v)) := by
  intro κ σ i
  have h := (ha.rename σ).lt (hb.rename σ)
  have h₁ := ((hb.mul hb).add ha) σ i
  have h₂ := (((ha.mul ha).add ha).add hb) σ i
  apply ((h.conj h₁).disj (h.neg.conj h₂)).congr
  intro v
  simp only [Nat.pair]
  split <;> tauto

lemma V.left (ha : V a) : V (fun v => (a v).unpair.1) := by
  intro κ σ i
  have h : D (fun v : κ → ℕ => ∃ y, Nat.pair (v i) y = a (v ∘ σ)) := by
    apply D.ex
    exact ((var (some i)).pair (var none)).eq (ha.rename σ).up
  apply h.congr
  intro v
  dsimp only
  constructor
  · rintro ⟨y,hy⟩
    rw [← hy,Nat.unpair_pair]
  intro he
  exact ⟨(a (v ∘ σ)).unpair.2,by rw [← he,Nat.pair_unpair]⟩

lemma V.right (ha : V a) : V (fun v => (a v).unpair.2) := by
  intro κ σ i
  have h : D (fun v : κ → ℕ => ∃ y, Nat.pair y (v i) = a (v ∘ σ)) := by
    apply D.ex
    exact ((var none).pair (var (some i))).eq (ha.rename σ).up
  apply h.congr
  intro v
  dsimp only
  constructor
  · rintro ⟨y,hy⟩
    rw [← hy,Nat.unpair_pair]
  intro he
  exact ⟨(a (v ∘ σ)).unpair.1,by rw [← he,Nat.pair_unpair]⟩

lemma V.rem (ha : V a) (hb : V b) (hp : ∀ v, 0 < b v) : V (fun v => a v % b v) := by
  intro κ σ i
  have h : D (fun v : κ → ℕ => ∃ q, v i < b (v ∘ σ) ∧
      v i + b (v ∘ σ)*q = a (v ∘ σ)) := by
    apply D.ex
    exact ((var (some i)).lt (hb.rename σ).up).conj
      (((var (some i)).add ((hb.rename σ).up.mul (var none))).eq (ha.rename σ).up)
  apply h.congr
  intro v
  dsimp only
  constructor
  · rintro ⟨q,hq,he⟩
    rw [← he,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hq]
  intro he
  rw [← he]
  exact ⟨_,Nat.mod_lt _ (hp _),Nat.mod_add_div _ _⟩

lemma V.beta (ha : V a) (hb : V b) : V (fun v => Nat.beta (a v) (b v)) :=
  ha.left.rem (((hb.add v1).mul ha.right).add v1) (fun _ => Nat.succ_pos _)

/-- Any finite list of intermediate values has a single lattice code. -/
lemma table (n : ℕ) (f : ℕ → ℕ) : ∃ c, ∀ j ≤ n, Nat.beta c j = f j := by
  let l := List.ofFn (fun i : Fin (n+1) => f i.val)
  refine ⟨Nat.unbeta l,?_⟩
  intro j hj
  have h : j < l.length := by simp [l]; omega
  exact (Nat.beta_unbeta_coe l ⟨j,h⟩).trans (show l[j] = f j by simp only [l,List.getElem_ofFn])

end Rays
end

/-!
## Arithmetic graphs

The key finite-history argument uses Gödel's beta function lemma
from Mathlib, which follows from the Chinese remainder theorem.
No Diophantine representation theorem is assumed.
-/

noncomputable section
namespace Rays

def iterate (f g : ℕ →. ℕ) (a n : ℕ) : Part ℕ :=
  n.rec (f a) (fun j r => r.bind fun i => g (Nat.pair a (Nat.pair j i)))

lemma iter_iff (f g : ℕ →. ℕ) (a n z : ℕ) :
    z ∈ iterate f g a n ↔
      ∃ c : ℕ, Nat.beta c 0 ∈ f a ∧ Nat.beta c n = z ∧
        ∀ j < n, Nat.beta c (j+1) ∈ g (Nat.pair a (Nat.pair j (Nat.beta c j))) := by
  have hs (m : ℕ) : iterate f g a (m+1) =
      (iterate f g a m).bind fun i => g (Nat.pair a (Nat.pair m i)) := rfl
  constructor
  · intro h
    have hex : ∀ j ≤ n, ∃ u, u ∈ iterate f g a j := by
      intro j hj
      induction hj generalizing z with
      | refl => exact ⟨z,h⟩
      | step hj ih =>
        rw [hs,Part.mem_bind_iff] at h
        exact ih _ h.choose_spec.1
    let w := fun j => if hj : j ≤ n then (hex j hj).choose else 0
    have hw (j : ℕ) (hj : j ≤ n) : w j ∈ iterate f g a j := by
      simpa [w,hj] using (hex j hj).choose_spec
    obtain ⟨c,hc⟩ := table n w
    refine ⟨c,?_,?_,?_⟩
    · rw [hc 0 (Nat.zero_le _)]
      exact hw 0 (Nat.zero_le _)
    · rw [hc n le_rfl]
      exact Part.mem_unique (hw n le_rfl) h
    intro j hj
    have hv := hw (j+1) hj
    rw [hs,Part.mem_bind_iff] at hv
    obtain ⟨b,hb,hb'⟩ := hv
    rw [hc _ hj,hc _ hj.le,Part.mem_unique (hw j hj.le) hb]
    exact hb'
  rintro ⟨c,hc,hz,he⟩
  suffices h : ∀ j ≤ n, Nat.beta c j ∈ iterate f g a j by
    rw [← hz]
    exact h n le_rfl
  intro j hj
  induction j with
  | zero => exact hc
  | succ j ih =>
    rw [hs,Part.mem_bind_iff]
    exact ⟨_,ih (by omega),he j hj⟩

lemma find_iff (f : ℕ →. ℕ) (a z : ℕ) :
    z ∈ Nat.rfind (fun n => (fun m => decide (m = 0)) <$> f (Nat.pair a n)) ↔
      0 ∈ f (Nat.pair a z) ∧
        ∀ i < z, ∃ t, t ∈ f (Nat.pair a i) ∧ t ≠ 0 := by
  refine (Nat.mem_rfind (n := z) (p := fun n => Part.map (fun m => decide (m = 0))
    (f (Nat.pair a n)))).trans ?_
  simp [Part.mem_map_iff]

lemma join_iff (f g : ℕ →. ℕ) (a z : ℕ) :
    z ∈ (Nat.pair <$> f a <*> g a) ↔
      z.unpair.1 ∈ f a ∧ z.unpair.2 ∈ g a := by
  simp only [Seq.seq,Functor.map,Part.mem_bind_iff,Part.mem_map_iff]
  constructor
  · rintro ⟨_,⟨x,hx,rfl⟩,y,hy,rfl⟩
    simp [hx,hy]
  rintro ⟨hx,hy⟩
  exact ⟨_,⟨_,hx,rfl⟩,_,hy,Nat.pair_unpair _⟩

end Rays
end

noncomputable section
namespace Rays

def Graph (f : ℕ →. ℕ) : Prop :=
  ∀ ⦃ι : Type⦄ ⦃a z : Expr ι⦄, V a → V z → D fun v => z v ∈ f (a v)

lemma graph_iter {f g : ℕ →. ℕ} (hf : Graph f) (hg : Graph g)
    {ι : Type} {a n z : Expr ι} (ha : V a) (hn : V n) (hz : V z) :
    D (fun v => z v ∈ iterate f g (a v) (n v)) := by
  have h : D (fun v => ∃ c : ℕ, Nat.beta c 0 ∈ f (a v) ∧ Nat.beta c (n v) = z v ∧
      ∀ j < n v, Nat.beta c (j+1) ∈ g (Nat.pair (a v) (Nat.pair j (Nat.beta c j)))) := by
    apply D.ex
    refine (hf ha.up ((var none).beta v0)).conj
      ((((var none).beta hn.up).eq hz.up).conj ?_)
    apply D.all
    exact ((var none).lt hn.up.up).imp (hg
      (ha.up.up.pair ((var none).pair ((var (some none)).beta (var none))))
      ((var (some none)).beta ((var none).add v1)))
  exact h.congr fun v => (iter_iff _ _ _ _ _).symm

lemma graph_find {f : ℕ →. ℕ} (hf : Graph f)
    {ι : Type} {a z : Expr ι} (ha : V a) (hz : V z) :
    D (fun v => z v ∈ Nat.rfind
      (fun n => (fun m => decide (m = 0)) <$> f (Nat.pair (a v) n))) := by
  have h : D (fun v => 0 ∈ f (Nat.pair (a v) (z v)) ∧
      ∀ i < z v, ∃ t, t ∈ f (Nat.pair (a v) i) ∧ t ≠ 0) := by
    refine (hf (ha.pair hz) v0).conj ?_
    apply D.all
    refine ((var none).lt hz.up).imp ?_
    apply D.ex
    exact (hf (ha.up.up.pair (var (some none))) (var none)).conj ((var none).eq v0).neg
  exact h.congr fun v => (find_iff _ _ _).symm

lemma graph_arith {f : ℕ →. ℕ} (hf : Nat.Partrec f) : Graph f := by
  induction hf with
  | zero =>
    intro ι a z ha hz
    exact (v0.eq hz).congr fun v => by
      change 0 = z v ↔ z v ∈ Part.some 0
      simp [eq_comm]
  | succ =>
    intro ι a z ha hz
    exact ((ha.add v1).eq hz).congr fun v => by simp [eq_comm]
  | left =>
    intro ι a z ha hz
    exact (ha.left.eq hz).congr fun v => by simp [eq_comm]
  | right =>
    intro ι a z ha hz
    exact (ha.right.eq hz).congr fun v => by simp [eq_comm]
  | pair _ _ hf hg =>
    intro ι a z ha hz
    exact ((hf ha hz.left).conj (hg ha hz.right)).congr fun v => (join_iff _ _ _ _).symm
  | @comp f g _ _ hf hg =>
    intro ι a z ha hz
    have h : D (fun v => ∃ i, i ∈ g (a v) ∧ z v ∈ f i) := by
      apply D.ex
      exact (hg ha.up (var none)).conj (hf (var none) hz.up)
    exact h.congr fun v => Part.mem_bind_iff.symm
  | prec _ _ hf hg =>
    intro ι a z ha hz
    exact graph_iter hf hg ha.left ha.right hz
  | rfind _ hf =>
    intro ι a z ha hz
    exact graph_find hf ha hz

lemma V.apply {f : ℕ → ℕ} (hf : Computable f)
    {ι : Type} {a : Expr ι} (ha : V a) : V (fun v => f (a v)) := by
  intro κ σ i
  have h := graph_arith (Partrec.nat_iff.mp hf) (ha.rename σ) (var i)
  exact h.congr fun v => by simp [eq_comm]

end Rays
end

/-!
## Extreme slopes

For a convergent sequence, keep lattice points whose slope is eventually
strictly below the moving slope. This recovers the limit as a supremum
even if the sequence has no effective convergence rate.
-/

open Filter Topology
noncomputable section
namespace Rays

def lowerRegion (a b d : ℕ → ℕ) (v : Bool → ℕ) : Prop :=
  ∃ N : ℕ, ∀ k > N, v true * d k + v false * b k < v false * a k

lemma lowerD {a b d : ℕ → ℕ} (ha : Computable a) (hb : Computable b) (hd : Computable d) :
    D (lowerRegion a b d) := by
  unfold lowerRegion
  apply D.ex
  apply D.all
  refine ((var (some none)).lt (var none)).imp ?_
  have hn := var (some (some false))
  have hm := var (some (some true))
  exact ((hm.mul (V.apply hd (var none))).add
    (hn.mul (V.apply hb (var none)))).lt (hn.mul (V.apply ha (var none)))

lemma lower_iff {a b d : ℕ → ℕ} (hd : ∀ k, 0 < d k) {v : Bool → ℕ} (hn : 0 < v false)
    {r : ℝ} (hr : r*v false = v true) :
    lowerRegion a b d v ↔ ∀ᶠ k in atTop, r < ((a k:ℝ)-b k)/d k := by
  have h (k : ℕ) : v true * d k + v false * b k < v false * a k ↔
      r < ((a k:ℝ)-b k)/d k := by
    rw [lt_div_iff₀ (by exact_mod_cast hd k : (0:ℝ) < d k)]
    rw [← mul_lt_mul_iff_right₀ (by exact_mod_cast hn : (0:ℝ) < v false)]
    rw [mul_sub,mul_left_comm,← mul_assoc,hr,lt_sub_iff_add_lt]
    norm_cast
  constructor
  · rintro ⟨N,hN⟩
    filter_upwards [eventually_gt_atTop N] with k hk
    exact (h k).mp (hN k hk)
  intro he
  obtain ⟨N,hN⟩ := eventually_atTop.1 he
  exact ⟨N,fun k hk => (h k).mpr (hN k hk.le)⟩

lemma supporting {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) (hl : LimitApproximable x) :
    ∃ S : Locus Bool, D S ∧ tangent S = x := by
  obtain ⟨a,b,d,ha,hb,hd,hp,ht⟩ := hl
  let S := lowerRegion a b d
  let T := {r : ℝ | r ∈ Icc (0:ℝ) 1 ∧ ∃ v : Bool → ℕ, S v ∧ 0 < v false ∧ r*v false = v true}
  refine ⟨S,lowerD ha hb hd,?_⟩
  change sSup T = x
  have upper (r : ℝ) (hr : r ∈ T) : r ≤ x := by
    obtain ⟨_,v,hv,hn,he⟩ := hr
    exact ge_of_tendsto ht (((lower_iff hp hn he).mp hv).mono fun _ h => h.le)
  have below (u : ℝ) (hu : u < x) (hu' : 0 ≤ u) : ∃ r ∈ T, u < r := by
    obtain ⟨q,hq,hq'⟩ := exists_rat_btwn hu
    have hz : (0:ℝ) < q := hu'.trans_lt hq
    have hp' : (0:ℝ) < q.den := by exact_mod_cast q.den_pos
    have he : (q:ℝ)*q.den = q.num := by
      rw [Rat.cast_def,div_mul_cancel₀ _ hp'.ne']
    have hn : 0 ≤ q.num := by
      exact_mod_cast (show (0:ℝ) ≤ q.num by rw [← he]; positivity)
    let v := fun t : Bool => if t then q.num.toNat else q.den
    have hv : (q:ℝ)*v false = v true := by
      simp [v,he]
      exact_mod_cast (Int.toNat_of_nonneg hn).symm
    refine ⟨q,⟨⟨hz.le,(hq'.trans_le hx.2).le⟩,v,?_,q.den_pos,hv⟩,hq⟩
    exact (lower_iff hp (show 0 < v false from q.den_pos) hv).mpr
      (ht.eventually (lt_mem_nhds hq'))
  by_cases hT : T.Nonempty
  · refine le_antisymm (csSup_le hT upper) ?_
    have hb : BddAbove T := ⟨x,fun r hr => upper r hr⟩
    by_contra! he
    obtain ⟨r,hr⟩ := hT
    obtain ⟨s,hs,hs'⟩ := below _ he (hr.1.1.trans (le_csSup hb hr))
    exact (le_csSup hb hs).not_gt hs'
  rw [Set.not_nonempty_iff_eq_empty.mp hT,Real.sSup_empty]
  refine le_antisymm hx.1 ?_
  by_contra! he
  obtain ⟨r,hr,_⟩ := below 0 he le_rfl
  exact hT ⟨r,hr⟩

lemma rat_limit {x : ℝ} (h : Approximable x) : LimitApproximable x := by
  obtain ⟨a,b,d,ha,hb,hd,h⟩ := h
  refine ⟨a,b,d,ha,hb,hd,fun k => (h k).1,?_⟩
  apply tendsto_iff_dist_tendsto_zero.mpr
  refine squeeze_zero (fun _ => dist_nonneg) ?_ tendsto_one_div_add_atTop_nhds_zero_nat
  intro k
  rw [dist_comm,Real.dist_eq]
  exact (h k).2

end Rays
end

/-!
## Total length and attainment
-/

noncomputable section
namespace Rays

lemma margin_pos (k : ℕ) : 0 < margin k := by unfold margin; positivity

def removed (k : ℕ) : Set ℝ :=
  ⋃ S ∈ regions Bool k, Ioo (tangent S - margin k) (tangent S + margin k)

lemma removed_bound (k : ℕ) :
    volume (removed k) ≤ ENNReal.ofReal ((1/8:ℝ)*(1/2)^k) := by
  classical
  have hf := finite_regions Bool k
  let A := hf.toFinset
  have hA : A.card = (regions Bool k).ncard := by simp [A,Set.ncard_eq_toFinset_card _ hf]
  have hU : removed k = ⋃ S ∈ A, Ioo (tangent S - margin k) (tangent S + margin k) := by
    simp [removed,A]
  rw [hU]
  apply (measure_biUnion_finset_le A _).trans
  apply (Finset.sum_le_sum (g := fun _ => ENNReal.ofReal (2*margin k)) ?_).trans
  · rw [← ENNReal.ofReal_sum_of_nonneg (by intros; exact mul_nonneg (by norm_num) (margin_pos k).le)]
    apply ENNReal.ofReal_le_ofReal
    rw [Finset.sum_const,nsmul_eq_mul,hA]
    let M : ℝ := (regions Bool k).ncard
    have hM : 0 < M+1 := by unfold M; positivity
    calc
      _ ≤ (M+1)*(2*margin k) := by
        apply mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
        exact mul_nonneg (by norm_num) (margin_pos _).le
      _ = (1/8:ℝ)*(1/2)^k := by
        change (M+1)*(2*((1/2:ℝ)^(k+4)/(M+1))) = _
        rw [pow_add]
        field_simp
        ring
  intro S _
  rw [Real.volume_Ioo]
  exact ENNReal.ofReal_le_ofReal (by linarith)

lemma total_bound : volume (⋃ k, removed k) ≤ 1/4 := by
  apply (measure_iUnion_le removed).trans
  apply (ENNReal.tsum_le_tsum removed_bound).trans
  have hs := summable_geometric_of_lt_one (show (0:ℝ) ≤ 1/2 by norm_num)
    (show (1:ℝ)/2 < 1 by norm_num)
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) (hs.mul_left (1/8:ℝ)),
    tsum_mul_left,tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
  rw [show (1/8:ℝ)*(1-1/2)⁻¹ = 1/4 by norm_num,ENNReal.ofReal_div_of_pos (by norm_num)]
  norm_num

lemma survivor_eq : surviving = Icc (0:ℝ) 1 \ ⋃ k, removed k := by
  ext x
  simp only [surviving,Set.mem_ofPred_eq,Set.mem_sdiff,removed,Set.mem_iUnion,mem_Ioo,not_exists]
  apply and_congr_right
  intro _
  apply forall_congr'
  intro k
  apply forall_congr'
  intro S
  apply forall_congr'
  intro _
  rw [← not_lt,abs_lt]
  constructor <;> intro h hc <;> exact h ⟨by linarith [hc.1,hc.2],by linarith [hc.1,hc.2]⟩

lemma positive : (3/4 : ℝ≥0∞) ≤ volume surviving := by
  have h : Icc (0:ℝ) 1 ⊆ surviving ∪ ⋃ k, removed k := by
    rw [survivor_eq]
    exact Set.subset_sdiff_union _ _
  have hm := ((measure_mono (μ := volume) h).trans (measure_union_le _ _)).trans
    (add_le_add_right total_bound (volume surviving))
  rw [Real.volume_Icc,sub_zero,ENNReal.ofReal_one] at hm
  apply ENNReal.le_of_add_le_add_right (a := (1:ℝ≥0∞)/4) (by finiteness)
  rw [← ENNReal.add_div,show (3:ℝ≥0∞)+1 = 4 by norm_num,
    ENNReal.div_self (by norm_num) (by finiteness)]
  exact hm

lemma least : IsLeast surviving firstSlope := by
  have hn : surviving.Nonempty := by
    by_contra he
    have hp := positive
    rw [Set.not_nonempty_iff_eq_empty.mp he,measure_empty] at hp
    exact (show (0:ℝ≥0∞) < 3/4 from ENNReal.div_pos (by norm_num) (by finiteness)).not_ge hp
  have hb : BddBelow surviving := ⟨0,fun _ hx => hx.1.1⟩
  have hc : IsClosed surviving := by
    rw [survivor_eq]
    exact isClosed_Icc.sdiff (isOpen_iUnion fun k =>
      isOpen_iUnion fun _ => isOpen_iUnion fun _ => isOpen_Ioo)
  exact ⟨hc.csInf_mem hn hb,fun _ h => csInf_le hb h⟩

lemma no_limit (x : ℝ) (hx : x ∈ surviving) : ¬LimitApproximable x := by
  intro h
  obtain ⟨S,⟨k,hk⟩,he⟩ := supporting hx.1 h
  have hh := hx.2 k S hk
  rw [he,sub_self,abs_zero] at hh
  exact (margin_pos k).not_ge hh

end Rays
end

open Rays

theorem OMA.solution : type_of% @OMA.S_mo_218868.main := by
  exact ⟨least,positive,no_limit,fun h => no_limit _ least.1 (rat_limit h)⟩
