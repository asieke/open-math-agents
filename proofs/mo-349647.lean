import OMAStatements.S_mo_349647
import Mathlib

open OMA.S_mo_349647
open scoped RealInnerProductSpace
open Finset
variable {n : ℕ} {ι : Type} [Fintype ι]

private lemma extend_equal_gram (x y : Fin n → E ι)
    (h : ∀ i j, ⟪x i, x j⟫ = ⟪y i, y j⟫) :
    ∃ e : E ι ≃ₗᵢ[ℝ] E ι, ∀ i, e (x i) = y i := by
  let F (v : Fin n → E ι) : (Fin n → ℝ) →ₗ[ℝ] E ι :=
    { toFun := fun c => ∑ i, c i • v i
      map_add' := by intros; simp [add_smul, sum_add_distrib]
      map_smul' := by intros; simp [Finset.smul_sum, mul_smul] }
  have hn (c : Fin n → ℝ) : ‖F y c‖ = ‖F x c‖ := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← real_inner_self_eq_norm_sq,
      ← real_inner_self_eq_norm_sq]
    change ⟪∑ i, c i • y i, ∑ i, c i • y i⟫ = ⟪∑ i, c i • x i, ∑ i, c i • x i⟫
    rw [← Matrix.star_dotProduct_gram_mulVec, ← Matrix.star_dotProduct_gram_mulVec,
      show Matrix.gram ℝ x = Matrix.gram ℝ y from Matrix.ext h]
  obtain ⟨R,hR⟩ := (F x).rangeRestrict.exists_rightInverse_of_surjective (F x).range_rangeRestrict
  have hr (v : (F x).range) : F x (R v) = v := by
    exact congrArg Subtype.val (LinearMap.congr_fun hR v)
  let L : (F x).range →ₗᵢ[ℝ] E ι :=
    { (F y).comp R with
      norm_map' := by
        intro v
        change ‖F y (R v)‖ = ‖v‖
        rw [hn, hr, Submodule.coe_norm] }
  refine ⟨L.extend.toLinearIsometryEquiv rfl, ?_⟩
  intro i
  let c := fun j : Fin n => if i = j then (1 : ℝ) else 0
  have hc (v : Fin n → E ι) : F v c = v i := by simp [F,c,ite_smul]
  let w := (F x).rangeRestrict c
  have hw : (w : E ι) = x i := hc x
  change L.extend (x i) = y i
  rw [← hw, L.extend_apply, ← hc y]
  change F y (R w) = F y c
  rw [← sub_eq_zero, ← map_sub, ← norm_eq_zero, hn, map_sub, hr, hc, hw, sub_self, norm_zero]

private lemma congr_iff {a b : ℝ} (ha : 0 < a) {x y : Fin n → E ι}
    {P Q : Pattern n} (hp : Valid P) (hq : Valid Q)
    (hx : Gram x P a b) (hy : Gram y Q a b) (g : Signed n) :
    Move P Q g ↔ Congruent x y g := by
  have h (i j : Fin n) :
      (Q (g.1 i) (g.1 j) = (P i j ^^ g.2 i ^^ g.2 j)) ↔
      ⟪x i, x j⟫ = ⟪sign (g.2 i) • y (g.1 i), sign (g.2 j) • y (g.1 j)⟫ := by
    rw [hx, real_inner_smul_left, real_inner_smul_right, hy]
    simp only [g.1.injective.eq_iff]
    by_cases hij : i = j
    · subst j
      rw [hp.1, hq.1]
      cases g.2 i <;> simp [sign]
    · rw [if_neg hij]
      cases P i j <;> cases Q (g.1 i) (g.1 j) <;> cases g.2 i <;> cases g.2 j <;>
        simp [sign, hij] <;> linarith
  constructor
  · intro hm
    exact extend_equal_gram x (fun i => sign (g.2 i) • y (g.1 i))
      fun i j => (h i j).mp (hm i j)
  · rintro ⟨e,he⟩ i j
    apply (h i j).mpr
    rw [← he, ← he, e.inner_map_map]

private noncomputable def coord (P : Pattern n) (i a b : Fin n) : ℝ :=
  if i = a ∧ a ≤ b then 1 else if i = b ∧ a < b then sign (P a b) else 0

private lemma realize (P : Pattern n) (hp : Valid P) :
    ∃ x : Fin n → E (Fin n × Fin n), Gram x P 1 n := by
  let x : Fin n → E (Fin n × Fin n) := fun i => WithLp.toLp 2 fun ab => coord P i ab.1 ab.2
  have inner_sum (i j : Fin n) :
      ⟪x i, x j⟫ = ∑ a, ∑ b, coord P j a b * coord P i a b := by
    rw [PiLp.inner_apply, Fintype.sum_prod_type]
    simp [x, RCLike.inner_apply]
  have cross (i j : Fin n) (h : i < j) : ⟪x i,x j⟫ = sign (P i j) := by
    rw [inner_sum, sum_eq_single i, sum_eq_single j]
    · simp [coord, h.le, h.ne', h]
    · intro b _ hb
      simp [coord, h.ne', Ne.symm hb]
    · simp
    · intro a _ ha
      apply sum_eq_zero
      intro b _
      unfold coord
      split_ifs <;> first | omega | simp
    · simp
  refine ⟨x, ?_⟩
  intro i j
  rcases lt_trichotomy i j with h|rfl|h
  · simp [h.ne, cross i j h]
  · rw [inner_sum, if_pos rfl]
    have hterm (a b : Fin n) : coord P i a b * coord P i a b =
        (if i = a then (if i ≤ b then (1 : ℝ) else 0) else 0) +
        (if i = b then (if a < i then (1 : ℝ) else 0) else 0) := by
      unfold coord
      split_ifs <;> try omega
      all_goals cases P a b <;> simp [sign]
    simp_rw [hterm, sum_add_distrib]
    rw [sum_comm (f := fun a b => if i = a then (if i ≤ b then (1 : ℝ) else 0) else 0)]
    simp only [sum_ite_eq, mem_univ, if_true, ← sum_add_distrib]
    calc
      _ = ∑ _ : Fin n, (1 : ℝ) := by
        apply sum_congr rfl
        intro b _
        by_cases hb : i ≤ b <;> simp [hb, not_lt.mpr, lt_of_not_ge]
      _ = _ := by simp
  · rw [real_inner_comm, cross j i h, hp.2, if_neg h.ne', mul_one]

private def joinMoves (f g : Signed n) : Signed n :=
  (f.1.trans g.1, fun i => f.2 i ^^ g.2 (f.1 i))

private def undoMove (f : Signed n) : Signed n :=
  (f.1.symm, fun i => f.2 (f.1.symm i))

private lemma combine {P : Pattern n} {f g : Signed n}
    (hf : Move P P f) (hg : Move P P g) : Move P P (joinMoves f g) := by
  intro i j
  simp only [joinMoves, Equiv.trans_apply]
  rw [hg _ _, hf _ _]
  generalize P i j = b
  generalize f.2 i = c
  generalize f.2 j = d
  generalize g.2 (f.1 i) = e
  generalize g.2 (f.1 j) = a
  cases b <;> cases c <;> cases d <;> cases e <;> cases a <;> rfl

private lemma undo_valid {P : Pattern n} {f : Signed n}
    (hf : Move P P f) : Move P P (undoMove f) := by
  intro i j
  have h := hf (f.1.symm i) (f.1.symm j)
  simp only [Equiv.apply_symm_apply] at h
  simp only [undoMove, h, Bool.xor_assoc, Bool.xor_comm, Bool.xor_left_comm,
    Bool.xor_self, Bool.false_xor]

private lemma undo_join (f g : Signed n) : joinMoves (undoMove f) (joinMoves f g) = g := by
  apply Prod.ext
  · ext i
    simp [joinMoves, undoMove]
  · funext i
    simp [joinMoves, undoMove]

private lemma join_undo (f g : Signed n) : joinMoves f (joinMoves (undoMove f) g) = g := by
  apply Prod.ext
  · ext i
    simp [joinMoves, undoMove]
  · funext i
    simp [joinMoves, undoMove]

private def transitiveP (P : Pattern n) : Prop :=
  ∀ i j, ∃ g : Signed n, g.1 i = j ∧ Move P P g

-- Average over all symmetries. Each input visits the target set equally often.
private lemma expand_set {P : Pattern n} (ht : transitiveP P) (s : Finset (Fin n)) (z : Fin n) :
    ∃ g : Signed n, Move P P g ∧
      n * (s ∩ s.image g.1).card ≤ s.card * s.card := by
  classical
  let G := univ.filter (Move P P)
  let f := fun (i : Fin n) (g : Signed n) => if g.1 i ∈ s then 1 else (0 : ℕ)
  have const (i j : Fin n) : ∑ g ∈ G, f j g = ∑ g ∈ G, f i g := by
    obtain ⟨a,ha,hm⟩ := ht i j
    refine sum_bij (fun g _ => joinMoves a g) ?_ ?_ ?_ ?_
    · intro g hg
      exact mem_filter.mpr ⟨mem_univ _, combine hm (mem_filter.mp hg).2⟩
    · intro g _ b _ h
      simpa only [undo_join] using congrArg (joinMoves (undoMove a)) h
    · intro g hg
      exact ⟨joinMoves (undoMove a) g, mem_filter.mpr ⟨mem_univ _,
        combine (undo_valid hm) (mem_filter.mp hg).2⟩, join_undo a g⟩
    · intro g _
      simp [f, joinMoves, ha]
  have total (i : Fin n) : n * (∑ g ∈ G, f i g) = G.card * s.card := by
    calc
      _ = ∑ j : Fin n, ∑ g ∈ G, f j g := by simp_rw [const i]; simp
      _ = ∑ g ∈ G, s.card := by
        rw [sum_comm]
        apply sum_congr rfl
        intro g _
        change (∑ j, if g.1 j ∈ s then 1 else (0 : ℕ)) = _
        rw [Equiv.sum_comp g.1 (fun j => if j ∈ s then 1 else (0 : ℕ))]
        simp
      _ = _ := by simp
  have card (g : Signed n) : (s ∩ s.image g.1).card = ∑ i ∈ s, f i g := by
    have h : s ∩ s.image g.1 = (s.filter (fun i => g.1 i ∈ s)).image g.1 := by
      ext i
      simp only [mem_inter, mem_image, mem_filter]
      constructor
      · rintro ⟨hi,j,hj,rfl⟩
        exact ⟨j,⟨hj,hi⟩,rfl⟩
      · rintro ⟨j,⟨hj,hi⟩,rfl⟩
        exact ⟨hi,j,hj,rfl⟩
    rw [h, card_image_of_injective _ g.1.injective]
    simp [f]
  obtain ⟨a,_,ha⟩ := ht z z
  have hG : G.Nonempty := ⟨a,mem_filter.mpr ⟨mem_univ _,ha⟩⟩
  have hsum : (∑ g ∈ G, n * (s ∩ s.image g.1).card) ≤ ∑ _g ∈ G, s.card * s.card := by
    simp_rw [card]
    rw [← mul_sum, sum_comm, mul_sum]
    simp_rw [total]
    simp [mul_left_comm]
  obtain ⟨g,hg,hle⟩ := exists_le_of_sum_le hG hsum
  exact ⟨g,(mem_filter.mp hg).2,hle⟩

private def goodList (P : Pattern n) (l : List (Signed n)) : Prop :=
  ∀ g ∈ l, Move P P g

private lemma grow {P : Pattern n} (ht : transitiveP P) (z : Fin n)
    {l : List (Signed n)} (hl : goodList P l) :
    ∃ r, goodList P r ∧ r.length = l.length + 1 ∧
      (hit z l).card ≤ (hit z r).card ∧
      (2 * (hit z l).card ≤ n → 3 * (hit z l).card ≤ 2 * (hit z r).card) ∧
      (n ≤ 2 * (hit z l).card → 2 * (n - (hit z r).card) ≤ n - (hit z l).card) := by
  let s := hit z l
  obtain ⟨g,hg,h⟩ := expand_set ht s z
  refine ⟨g :: l, ?_, rfl, ?_⟩
  · intro f hf
    rcases List.mem_cons.mp hf with rfl|hm
    · exact hg
    · exact hl f hm
  have hcard := card_union_add_card_inter s (s.image g.1)
  rw [card_image_of_injective _ g.1.injective] at hcard
  have hn : 0 < n := Nat.zero_lt_of_lt z.isLt
  have hs : s.card ≤ n := by simpa using card_le_univ s
  change s.card ≤ (s ∪ s.image g.1).card ∧
    (2 * s.card ≤ n → 3 * s.card ≤ 2 * (s ∪ s.image g.1).card) ∧
    (n ≤ 2 * s.card → 2 * (n - (s ∪ s.image g.1).card) ≤ n - s.card)
  refine ⟨card_le_card subset_union_left, ?_, ?_⟩
  · intro hm
    have h' : 2 * (s ∩ s.image g.1).card ≤ s.card := by
      apply le_of_mul_le_mul_left _ hn
      nlinarith [Nat.mul_le_mul_right s.card hm]
    omega
  · intro hm
    have h' : n + 2 * (s ∩ s.image g.1).card ≤ 3 * s.card := by
      apply le_of_mul_le_mul_left _ hn
      nlinarith [Nat.mul_le_mul_left (n - s.card) hm, Nat.sub_add_cancel hs,
        Nat.mul_le_mul_left n (Nat.sub_add_cancel hs).le,
        Nat.mul_le_mul_left s.card (Nat.sub_add_cancel hs).ge]
    omega

private lemma coverage {P : Pattern n} (ht : transitiveP P) (z : Fin n) (k : ℕ)
    (hk : n ≤ 2^k) : ∃ l, goodList P l ∧ l.length = 3*k ∧ hit z l = univ := by
  have first (m : ℕ) : ∃ l, goodList P l ∧ l.length = 2*m ∧
      (n ≤ 2 * (hit z l).card ∨ 2^m ≤ (hit z l).card) := by
    induction m with
    | zero => exact ⟨[],by simp [goodList],rfl,Or.inr (by simp [hit])⟩
    | succ m ih =>
      obtain ⟨l,hl,ll,h⟩ := ih
      obtain ⟨r,hr,lr,hrl,h1,_⟩ := grow ht z hl
      obtain ⟨t,ht',lt,htr,h2,_⟩ := grow ht z hr
      refine ⟨t,ht',by omega,?_⟩
      rw [pow_succ]
      omega
  obtain ⟨l,hl,ll,h⟩ := first k
  have second (m : ℕ) : ∃ r, goodList P r ∧ r.length = 2*k + m ∧
      n ≤ 2 * (hit z r).card ∧ 2^m * (n - (hit z r).card) < n := by
    induction m with
    | zero =>
      have hn := z.isLt
      exact ⟨l,hl,ll,by omega,by rw [pow_zero,one_mul]; omega⟩
    | succ m ih =>
      obtain ⟨r,hr,lr,h1,h2⟩ := ih
      obtain ⟨t,ht',lt,htr,_,h3⟩ := grow ht z hr
      refine ⟨t,ht',by omega,by omega,?_⟩
      rw [pow_succ, mul_assoc]
      exact lt_of_le_of_lt (Nat.mul_le_mul_left _ (h3 h1)) h2
  obtain ⟨r,hr,lr,_,h2⟩ := second k
  refine ⟨r,hr,by omega,eq_univ_of_card _ ?_⟩
  rw [Fintype.card_fin]
  have hle : (hit z r).card ≤ n := by simpa using card_le_univ (hit z r)
  by_contra hne
  have : 2^k ≤ 2^k * (n - (hit z r).card) := Nat.le_mul_of_pos_right _ (by omega)
  omega

private lemma hit_spec (P : Pattern n) (z : Fin n) (l : List (Signed n)) (hl : goodList P l) :
    ∀ i ∈ hit z l, (∃ g : Signed n, g.1 z = i ∧ Move P P g) ∧
    ∀ j, decode z (P z) l i j = P i j := by
  induction l with
  | nil =>
    intro i hi
    obtain rfl := mem_singleton.mp hi
    exact ⟨⟨(Equiv.refl _,fun _ => false),rfl,by intro i j; simp⟩, fun j => rfl⟩
  | cons g l ih =>
    have hg := hl g List.mem_cons_self
    specialize ih (fun f hf => hl f (List.mem_cons_of_mem _ hf))
    intro i hi
    by_cases h : i ∈ hit z l
    · refine ⟨(ih i h).1, ?_⟩
      intro j
      simpa only [decode, if_pos h] using (ih i h).2 j
    · obtain ⟨a,ha,rfl⟩ := mem_image.mp ((mem_union.mp hi).resolve_left h)
      obtain ⟨⟨f,hf,hm⟩,hrow⟩ := ih a ha
      refine ⟨⟨joinMoves f g, by simp [joinMoves,hf], combine hm hg⟩, ?_⟩
      intro j
      simp only [decode, if_neg h, Equiv.symm_apply_apply, hrow]
      simpa only [Equiv.apply_symm_apply] using (hg a (g.1.symm j)).symm

private lemma ofFn_exists {α : Type} {m : ℕ} (l : List α) (hl : l.length = m) :
    ∃ f : Fin m → α, List.ofFn f = l := by
  subst m
  exact ⟨l.get,List.ofFn_get _⟩

private lemma listed_iff (P : Pattern n) (hp : Valid P) (z : Fin n) (k : ℕ) (hk : n ≤ 2^k) :
    P ∈ listed z k ↔ transitiveP P := by
  classical
  constructor
  · intro h
    obtain ⟨c,hc,rfl⟩ := mem_image.mp h
    obtain ⟨hh,_,hm⟩ := (mem_filter.mp hc).2
    intro i j
    have toRow := hit_spec (output z c) z (List.ofFn c.2) hm
    rw [hh] at toRow
    obtain ⟨f,hf,hfm⟩ := (toRow i (mem_univ _)).1
    obtain ⟨g,hg,hgm⟩ := (toRow j (mem_univ _)).1
    exact ⟨joinMoves (undoMove f) g, by simpa [joinMoves,undoMove,← hf] using hg,
      combine (undo_valid hfm) hgm⟩
  · intro ht
    obtain ⟨l,hl,ll,hz⟩ := coverage ht z k hk
    obtain ⟨f,hf⟩ := ofFn_exists l ll
    let c : Code n k := (P z,f)
    have e : output z c = P := by
      funext i j
      change decode z (P z) (List.ofFn f) i j = _
      rw [hf]
      exact (hit_spec P z l hl i (by rw [hz]; exact mem_univ _)).2 j
    refine mem_image.mpr ⟨c,mem_filter.mpr ⟨mem_univ _,?_⟩,e⟩
    unfold Accept
    rw [e, show List.ofFn c.2 = l from hf]
    exact ⟨hz,hp,hl⟩

-- Each labelled symmetric zero-diagonal pattern is determined by the colours
-- of the two-element subsets. A representative and a signed permutation
-- determine at most one such colouring.
private lemma count_all (L : Finset (Pattern n))
    (hL : ∀ P : Pattern n, Valid P → ∃ Q ∈ L, ∃ g : Signed n, Move P Q g) :
    2 ^ (n.choose 2) ≤ L.card * (n.factorial * 2^n) := by
  classical
  let T := (univ : Finset (Fin n)).powersetCard 2
  let p (f : ↥T → Bool) : Pattern n := fun i j =>
    if h : ({i,j} : Finset (Fin n)) ∈ T then f ⟨_,h⟩ else false
  have valid (f : ↥T → Bool) : Valid (p f) := by
    refine ⟨fun i => by simp [p,T], ?_⟩
    intro i j
    unfold p
    simp only [show ({i,j} : Finset (Fin n)) = {j,i} by exact pair_comm i j]
  have repr (f : ↥T → Bool) : ∃ c : ↥L × Signed n, Move (p f) c.1.val c.2 := by
    obtain ⟨Q,hq,g,hg⟩ := hL (p f) (valid f)
    exact ⟨(⟨Q,hq⟩,g),hg⟩
  choose F hF using repr
  have inj : Function.Injective F := by
    intro f g e
    have h := hF f
    rw [e] at h
    funext t
    obtain ⟨s,hs⟩ := t
    obtain ⟨i,j,_,rfl⟩ := card_eq_two.mp (mem_powersetCard.mp hs).2
    have he := (h i j).symm.trans (hF g i j)
    simp only [p, dif_pos hs] at he
    exact Bool.xor_left_inj.mp (Bool.xor_left_inj.mp he)
  simpa [T,Fintype.card_fun,Fintype.card_perm, Signed] using Fintype.card_le_of_injective F inj

theorem OMA.solution : type_of% @OMA.S_mo_349647.main := by
  intro n k _ hk z
  classical
  refine ⟨?_, ?_, ?_⟩
  · unfold listed
    refine le_trans card_image_le (le_trans (card_filter_le _ _) ?_)
    simp [Code,Signed,Fintype.card_perm]
  · intro ι _ a b ha _ x y P Q hp hq hx hy
    refine ⟨?_, congr_iff ha hp hq hx hy⟩
    rw [listed_iff P hp z k hk]
    simp only [SymmetricLines, transitiveP, congr_iff ha hp hp hx hx]
  · intro L hL
    exact count_all L fun P hp => hL P hp (realize P hp)
