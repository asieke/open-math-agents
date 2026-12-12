import OMAStatements.S_mo_93135

/-!
# Uniform control of the two sampling laws

Source: https://mathoverflow.net/questions/93135
Credit: @asieke. Question by Henry Towsner. Related results include
Towsner, Discrete Analysis 2018:3, Section 6, and Spencer, Counting
extensions (1990).

Expose each edge at its last vertex. Different fresh vertices use
disjoint blocks of coins, giving a binomial law before testing the
validity of the old prefix. This permits a union bound over all
prefixes. Uniform multiplicative control then propagates through all
suffixes. The same generating function evaluates the chance that a
fixed prefix of a star cannot be extended at all.
-/

open Finset Filter Topology
open OMA.S_mo_93135

noncomputable section
namespace Sampling

variable {n m k r s t D : ℕ} {p δ η : ℝ} {H : Pattern m}
  {G : Draw n} {x y z : Tuple m n} {i : Fin m}

def coin (p : ℝ) (b : Bool) := if b then p else 1-p

def mass (p : ℝ) (G : Draw n) := ∏ e, coin p (G e)

def avg (p : ℝ) (f : Draw n → ℝ) := ∑ G, mass p G * f G

def flag (A : Prop) : ℝ := by classical exact if A then 1 else 0

lemma yes {A : Prop} (h : A) : flag A = 1 := by simp [flag,h]
lemma no {A : Prop} (h : ¬ A) : flag A = 0 := by simp [flag,h]
lemma nn (A : Prop) : 0 ≤ flag A := by unfold flag; split <;> simp

lemma pr_eq (p : ℝ) (A : Draw n → Prop) :
    prob p A = avg p (fun G => flag (A G)) := rfl

lemma avg_mono (hp : p ∈ Set.Ioc (0:ℝ) 1) {f g : Draw n → ℝ} (h : ∀ G, f G ≤ g G) :
    avg p f ≤ avg p g := by
  refine sum_le_sum fun G _ => mul_le_mul_of_nonneg_left (h G) (prod_nonneg fun e _ => ?_)
  unfold coin
  split
  · exact hp.1.le
  · exact sub_nonneg.2 hp.2

lemma avg_mul (p c : ℝ) (f : Draw n → ℝ) :
    avg p (fun G => c * f G) = c * avg p f := by
  simp only [avg, mul_sum]
  exact sum_congr rfl fun _ _ => mul_left_comm _ _ _

lemma avg_sum {ι : Type} (p : ℝ) (s : Finset ι) (f : ι → Draw n → ℝ) :
    avg p (fun G => ∑ i ∈ s, f i G) = ∑ i ∈ s, avg p (f i) := by
  simp only [avg,mul_sum]
  rw [sum_comm]

lemma all_flag {α : Type} (s : Finset α) (P : α → Prop) :
    flag (∀ a ∈ s, P a) = ∏ a ∈ s, flag (P a) := by
  by_cases h : ∀ a ∈ s, P a
  · rw [yes h]
    exact (prod_eq_one (fun a ha => yes (h a ha))).symm
  · rw [no h]
    push Not at h
    obtain ⟨a,ha,h⟩ := h
    exact (prod_eq_zero ha (no h)).symm

lemma hits (p : ℝ) (s : Finset (Finset (Host n))) :
    avg p (fun G : Draw n => flag (∀ e ∈ s, G e = true)) = p ^ s.card := by
  let f (e : Finset (Host n)) (b : Bool) :=
    coin p b * (if e ∈ s then flag (b = true) else 1)
  have he (G : Draw n) : mass p G * flag (∀ e ∈ s, G e = true) = ∏ e, f e (G e) := by
    simp only [f, prod_mul_distrib, all_flag, ← prod_filter, filter_mem_eq_inter, univ_inter,
      mass]
  unfold avg
  simp_rw [he]
  rw [← Fintype.prod_sum f]
  have hl (e) : ∑ b, f e b = if e ∈ s then p else 1 := by
    rw [Fintype.sum_bool]
    by_cases h : e ∈ s <;> simp [f,coin,flag,h]
  simp_rw [hl]
  rw [← prod_filter, filter_mem_eq_inter, univ_inter, prod_const]

lemma avg_one (p : ℝ) : avg p (fun _ : Draw n => 1) = 1 := by
  simpa [flag] using hits (n := n) p ∅

lemma complement (p : ℝ) (A : Draw n → Prop) :
    prob p (fun G => ¬ A G) = 1 - prob p A := by
  rw [pr_eq, pr_eq, ← avg_one (n := n) p]
  simp only [avg, ← sum_sub_distrib]
  refine sum_congr rfl fun G _ => ?_
  by_cases h : A G <;> simp [flag,h]

lemma prob_le_one (hp : p ∈ Set.Ioc (0:ℝ) 1) (A : Draw n → Prop) :
    prob p A ≤ 1 := by
  rw [pr_eq, ← avg_one (n := n) p]
  refine avg_mono hp fun G => ?_
  by_cases h : A G <;> simp [flag,h]

lemma pr_mono (hp : p ∈ Set.Ioc (0:ℝ) 1) {A B : Draw n → Prop} (h : ∀ G, A G → B G) :
    prob p A ≤ prob p B := by
  rw [pr_eq, pr_eq]
  refine avg_mono hp fun G => ?_
  by_cases ha : A G
  · rw [yes ha, yes (h G ha)]
  · rw [no ha]; exact nn _

lemma union_bound {ι : Type} [Fintype ι] (hp : p ∈ Set.Ioc (0:ℝ) 1)
    (A : Draw n → Prop) (B : ι → Draw n → Prop) (h : ∀ G, A G → ∃ i, B i G) :
    prob p A ≤ ∑ i, prob p (B i) := by
  simp only [pr_eq]
  rw [← avg_sum]
  refine avg_mono hp fun G => ?_
  by_cases ha : A G
  · obtain ⟨i,hi⟩ := h G ha
    rw [yes ha, ← yes hi]
    exact single_le_sum (f := fun j => flag (B j G)) (fun _ _ => nn _) (mem_univ i)
  · rw [no ha]; exact sum_nonneg fun _ _ => nn _

abbrev Block (n : ℕ) := Host n → Finset (Finset (Host n))

def wins (S : Finset (Host n)) (b : Block n) (G : Draw n) :=
  S.filter fun v => ∀ e ∈ b v, G e = true

structure Trials (S : Finset (Host n)) (b : Block n) (r : ℕ) : Prop where
  size : ∀ v ∈ S, (b v).card = r
  separate : (S : Set (Host n)).PairwiseDisjoint b

variable {S : Finset (Host n)} {b : Block n}

lemma all_hits (p : ℝ) (h : Trials S b r) {T : Finset (Host n)} (hT : T ⊆ S) :
    avg p (fun G : Draw n => ∏ v ∈ T, flag (∀ e ∈ b v, G e = true)) = (p ^ r)^T.card := by
  have he (G : Draw n) :
      (∏ v ∈ T, flag (∀ e ∈ b v, G e = true)) =
        flag (∀ e ∈ T.biUnion b, G e = true) := by
    rw [← all_flag]
    congr 1
    exact propext ⟨fun ha e he => by
      obtain ⟨v,hv,hb⟩ := mem_biUnion.1 he
      exact ha v hv e hb, fun ha v hv e he => ha e (mem_biUnion.2 ⟨v,hv,he⟩)⟩
  simp_rw [he]
  rw [hits, card_biUnion (s := T) (t := b) (fun _ hv _ hw hn => h.separate (hT hv) (hT hw) hn),
    sum_congr rfl (fun v hv => h.size v (hT hv)), sum_const, smul_eq_mul, mul_comm,
    pow_mul]

lemma generating (p z : ℝ) (h : Trials S b r) :
    avg p (fun G => z ^ (wins S b G).card) = (1 + (z-1) * p^r)^S.card := by
  let w (v : Host n) (G : Draw n) := flag (∀ e ∈ b v, G e = true)
  have he (G : Draw n) :
      z ^ (wins S b G).card = ∑ T ∈ S.powerset, (z-1)^T.card * ∏ v ∈ T, w v G := by
    have e : z ^ (wins S b G).card = ∏ v ∈ S, (1+(z-1)*w v G) := by
      rw [← prod_const, wins, prod_filter]
      refine prod_congr rfl fun v _ => ?_
      unfold w
      split
      next hv => rw [yes hv]; ring
      next hv => rw [no hv]; ring
    rw [e, prod_one_add]
    exact sum_congr rfl fun T _ => by rw [prod_mul_distrib,prod_const]
  simp_rw [he]
  rw [avg_sum, ← prod_const, prod_one_add]
  refine sum_congr rfl fun T hT => ?_
  rw [avg_mul, prod_const, mul_pow]
  exact congrArg ((z-1)^T.card * ·) (all_hits p h (mem_powerset.1 hT))

lemma empty_probability (p : ℝ) (h : Trials S b r) :
    prob p (fun G => ¬(wins S b G).Nonempty) = (1-p^r)^S.card := by
  have he (G : Draw n) : flag (¬(wins S b G).Nonempty) = (0:ℝ)^(wins S b G).card := by
    by_cases hw : (wins S b G).Nonempty
    · rw [no (not_not.mpr hw), zero_pow (card_pos.2 hw).ne']
    · rw [yes hw, not_nonempty_iff_eq_empty.1 hw, card_empty, pow_zero]
  rw [pr_eq]
  simp_rw [he]
  rw [generating p 0 h]
  simp [sub_eq_add_neg]

lemma mgf (hp : p ∈ Set.Ioc (0:ℝ) 1) (h : Trials S b r) (a : ℝ) (ha : 0 < a) :
    avg p (fun G => Real.exp (Real.log a * (wins S b G).card)) ≤
      Real.exp ((a-1) * ((S.card:ℝ)*p^r)) := by
  have he (G : Draw n) : Real.exp (Real.log a * (wins S b G).card) = a^(wins S b G).card :=
    by rw [mul_comm, Real.exp_nat_mul, Real.exp_log ha]
  simp_rw [he]
  rw [generating p a h, mul_left_comm, Real.exp_nat_mul]
  have hp' : 0 ≤ p^r := pow_nonneg hp.1.le _
  have hl := pow_le_one₀ hp.1.le hp.2 (n := r)
  exact pow_le_pow_left₀ (by nlinarith [mul_nonneg ha.le hp'])
    (by rw [add_comm]; exact Real.add_one_le_exp _) _

def rate (a : ℝ) := a * Real.log a - (a-1)

def decay (η : ℝ) := min (rate (1-η)) (rate (1+η))

lemma rate_pos {a : ℝ} (ha : 0 < a) (hne : a ≠ 1) : 0 < rate a := by
  have h := Real.log_lt_sub_one_of_pos (inv_pos.mpr ha) (by simpa)
  rw [Real.log_inv] at h
  have h' := mul_lt_mul_of_pos_left h ha
  rw [mul_sub, mul_inv_cancel₀ ha.ne'] at h'
  unfold rate
  linarith

lemma decay_pos (hη : η ∈ Set.Ioo (0:ℝ) 1) : 0 < decay η := by
  obtain ⟨h₀,h₁⟩ := hη
  exact lt_min (rate_pos (by linarith) (by linarith)) (rate_pos (by linarith) (by linarith))

variable {S : Finset (Host n)} {b : Block n}

lemma tail (hp : p ∈ Set.Ioc (0:ℝ) 1) (h : Trials S b r) {a : ℝ} (ha : 0 < a)
    (A : Draw n → Prop)
    (hA : ∀ G, A G → Real.log a * (a * (S.card * p^r)) ≤
      Real.log a * (wins S b G).card) :
    prob p A ≤ Real.exp (-rate a * (S.card * p^r)) := by
  let t := Real.log a * (a * (S.card * p^r))
  apply le_of_mul_le_mul_left _ (Real.exp_pos t)
  rw [pr_eq, ← avg_mul, ← Real.exp_add]
  have he : t + -rate a * (S.card * p^r) = (a-1)*(S.card * p^r) := by
    unfold t rate
    ring
  rw [he]
  refine le_trans (avg_mono hp ?_) (mgf hp h a ha)
  intro G
  by_cases h' : A G
  · rw [yes h', mul_one]
    exact Real.exp_le_exp.2 (hA G h')
  · rw [no h', mul_zero]; exact (Real.exp_pos _).le

def near (η μ : ℝ) (z : ℕ) : Prop :=
  (1-η)*μ ≤ z ∧ (z:ℝ) ≤ (1+η)*μ

lemma deviation (hp : p ∈ Set.Ioc (0:ℝ) 1) (hη : η ∈ Set.Ioo (0:ℝ) 1) (h : Trials S b r) :
    prob p (fun G => ¬near η (S.card * p^r) (wins S b G).card) ≤
      2 * Real.exp (-decay η * (S.card * p^r)) := by
  let μ := (S.card : ℝ) * p^r
  let A (G : Draw n) := ((wins S b G).card : ℝ) < (1-η)*μ
  let B (G : Draw n) := (1+η)*μ < ((wins S b G).card : ℝ)
  have h₀ := hη.1
  have h₁ := hη.2
  have ha := tail hp h (a := 1-η) (by linarith) A (fun _ hG =>
    mul_le_mul_of_nonpos_left hG.le (Real.log_neg (by linarith) (by linarith)).le)
  have hb := tail hp h (a := 1+η) (by linarith) B (fun _ hG =>
    mul_le_mul_of_nonneg_left hG.le (Real.log_pos (by linarith)).le)
  have hu : prob p (fun G => ¬near η μ (wins S b G).card) ≤ prob p A + prob p B := by
    have hbound := union_bound hp (fun G => ¬near η μ (wins S b G).card)
      (fun j : Bool => if j then A else B) (by
        intro G hG
        by_cases he : A G
        · exact ⟨true,he⟩
        · exact ⟨false,lt_of_not_ge fun h' => hG ⟨le_of_not_gt he,h'⟩⟩)
    simpa [Fintype.sum_bool] using hbound
  have hμ : 0 ≤ μ := mul_nonneg (by positivity) (pow_nonneg hp.1.le _)
  rw [two_mul]
  exact hu.trans (add_le_add
    (ha.trans (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right
      (neg_le_neg (min_le_left _ _)) hμ)))
    (hb.trans (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right
      (neg_le_neg (min_le_right _ _)) hμ))))

def distinct (r : ℕ) (x : Tuple m n) := Set.InjOn x {i | i.val < r}

lemma ext_iff :
    y ∈ extensions H G r s x ↔ valid H G s y ∧
        (∀ a, a.val < r → y a = x a) ∧ ∀ a, s ≤ a.val → y a = 0 := by
  classical
  simp [extensions]

lemma ending_iff {e : Finset (Fin m)} :
    e ∈ ending H i ↔ e ∈ H ∧ i ∈ e ∧ ∀ a ∈ e, a.val ≤ i.val := mem_filter

def trim (r : ℕ) (x : Tuple m n) : Tuple m n := fun a => if a.val < r then x a else 0

lemma project (h : valid H G s y) (hrs : r ≤ s) (he : ∀ a, a.val < r → x a = y a) :
    valid H G r x := by
  refine ⟨?_, fun e he' hsmall => ?_⟩
  · intro a ha b hb hab
    rw [he a ha, he b hb] at hab
    exact h.1 (lt_of_lt_of_le ha hrs) (lt_of_lt_of_le hb hrs) hab
  · rw [image_congr (g := y) (fun a ha => he a (hsmall a ha))]
    exact h.2 e he' (fun a ha => (hsmall a ha).trans_le hrs)

lemma trim_ext (h : valid H G t y) (hrs : r ≤ s) (hst : s ≤ t)
    (he : ∀ a, a.val < r → y a = x a) : trim s y ∈ extensions H G r s x := by
  refine ext_iff.2 ⟨project h hst (fun a ha => if_pos ha), fun a ha => ?_, fun a ha => ?_⟩
  · rw [trim, if_pos (ha.trans_le hrs), he a ha]
  · exact if_neg (not_lt.mpr ha)

lemma self_ext (h : valid H G r x) : extensions H G r r x = {trim r x} := by
  refine eq_singleton_iff_unique_mem.2
    ⟨trim_ext h le_rfl le_rfl (fun _ _ => rfl), fun y hy => ?_⟩
  obtain ⟨_,he,hz⟩ := ext_iff.1 hy
  funext a
  unfold trim
  split
  next ha => exact he a ha
  next ha => exact hz a (le_of_not_gt ha)

lemma ext_union (H : Pattern m) (G : Draw n) (x : Tuple m n) (hrs : r ≤ s) (hst : s ≤ t) :
    extensions H G r t x =
      (extensions H G r s x).biUnion (extensions H G s t) := by
  ext z
  rw [mem_biUnion]
  constructor
  · intro hz
    obtain ⟨hv,he,hz⟩ := ext_iff.1 hz
    exact ⟨trim s z,trim_ext hv hrs hst he,
      ext_iff.2 ⟨hv,fun a ha => (if_pos ha).symm,hz⟩⟩
  · rintro ⟨y,hy,hz⟩
    obtain ⟨_,he,_⟩ := ext_iff.1 hy
    obtain ⟨hv,he',hz⟩ := ext_iff.1 hz
    exact ext_iff.2 ⟨hv,fun a ha => (he' a (ha.trans_le hrs)).trans (he a ha), hz⟩

lemma ext_disjoint (H : Pattern m) (G : Draw n) (x : Tuple m n) (r s t : ℕ) :
    (extensions H G r s x : Set (Tuple m n)).PairwiseDisjoint (extensions H G s t) := by
  refine Finset.pairwiseDisjoint_iff.2 ?_
  rintro y hy z hz ⟨u,hu⟩
  obtain ⟨hy',hz'⟩ := mem_inter.1 hu
  funext a
  rcases lt_or_ge a.val s with ha | ha
  · exact ((ext_iff.1 hy').2.1 a ha).symm.trans ((ext_iff.1 hz').2.1 a ha)
  · exact ((ext_iff.1 hy).2.2 a ha).trans ((ext_iff.1 hz).2.2 a ha).symm

lemma ext_size (H : Pattern m) (G : Draw n) (x : Tuple m n) (hrs : r ≤ s) (hst : s ≤ t) :
    (extensions H G r t x).card =
      ∑ y ∈ extensions H G r s x, (extensions H G s t y).card := by
  rw [ext_union H G x hrs hst, card_biUnion (ext_disjoint H G x r s t)]

lemma ext_parts (H : Pattern m) (G : Draw n) (x : Tuple m n) (hrs : r ≤ s) (hst : s ≤ t)
    (A : Finset (Tuple m n)) :
    (A ∩ extensions H G r t x).card =
      ∑ y ∈ extensions H G r s x, (A ∩ extensions H G s t y).card := by
  have he : A ∩ extensions H G r t x =
      (extensions H G r s x).biUnion fun y => A ∩ extensions H G s t y := by
    rw [ext_union H G x hrs hst]
    ext u
    simp only [mem_inter, mem_biUnion]
    grind
  exact he ▸ card_biUnion ((ext_disjoint H G x r s t).mono
    (g := fun y => A ∩ extensions H G s t y) (fun _ => inter_subset_right))

def free (i : Fin m) (x : Tuple m n) := (univ : Finset (Host n)) \ (Iio i).image x

def put (i : Fin m) (x : Tuple m n) (v : Host n) : Tuple m n :=
  fun a => if a.val < i.val then x a else if a = i then v else 0

def requests (H : Pattern m) (i : Fin m) (x : Tuple m n) : Block n :=
  fun v => (ending H i).image (fun e => e.image (put i x v))

variable {v w : Host n}

lemma free_iff : v ∈ free i x ↔ ∀ a, a.val < i.val → x a ≠ v := by
  simp [free,mem_image]

lemma free_size (hx : distinct i.val x) : (free i x).card = n+1 - i.val := by
  unfold free
  rw [card_sdiff_of_subset (subset_univ _), card_image_of_injOn, card_univ,
    Fintype.card_fin,Fin.card_Iio]
  exact fun _ ha _ hb => hx (mem_Iio.1 ha) (mem_Iio.1 hb)

lemma put_old (x : Tuple m n) (v : Host n) {a : Fin m} (h : a.val < i.val) :
    put i x v a = x a := if_pos h

lemma put_new (i : Fin m) (x : Tuple m n) (v : Host n) : put i x v i = v := by simp [put]

lemma put_late (x : Tuple m n) (v : Host n) {a : Fin m} (h : i.val+1 ≤ a.val) :
    put i x v a = 0 := by
  simp [put,show ¬a.val < i.val by omega,show a ≠ i by omega]

lemma put_inj (hx : distinct i.val x) (hv : v ∈ free i x) :
    distinct (i.val+1) (put i x v) := by
  intro a ha b hb he
  change a.val < i.val+1 at ha
  change b.val < i.val+1 at hb
  rcases (Nat.lt_succ_iff.1 ha).eq_or_lt with h|h <;>
    rcases (Nat.lt_succ_iff.1 hb).eq_or_lt with j|j
  · exact Fin.val_inj.1 (h.trans j.symm)
  · rw [Fin.val_inj.1 h, put_new, put_old x v j] at he
    exact (free_iff.1 hv b j he.symm).elim
  · rw [Fin.val_inj.1 j, put_new, put_old x v h] at he
    exact (free_iff.1 hv a h he).elim
  · rw [put_old x v h,put_old x v j] at he
    exact hx h j he

lemma request_size (H : Pattern m) (hx : distinct i.val x) (hv : v ∈ free i x) :
    (requests H i x v).card = (ending H i).card := by
  refine card_image_of_injOn ?_
  intro e he f hf eq
  have ha := (ending_iff.1 he).2.2
  have hb := (ending_iff.1 hf).2.2
  apply coe_injective
  apply (show Set.InjOn (put i x v) {a | a.val < i.val+1} from put_inj hx hv).image_eq_image_iff
    (fun a h => Nat.lt_succ_of_le (ha a h)) (fun a h => Nat.lt_succ_of_le (hb a h)) |>.mp
  rw [← coe_image, ← coe_image]
  exact congrArg (fun t : Finset (Host n) => (t : Set (Host n))) eq

lemma request_disjoint (H : Pattern m) (i : Fin m) (x : Tuple m n) :
    (free i x : Set (Host n)).PairwiseDisjoint (requests H i x) := by
  refine Finset.pairwiseDisjoint_iff.2 ?_
  rintro v hv w hw ⟨t,ht⟩
  obtain ⟨ht₁,ht₂⟩ := mem_inter.1 ht
  obtain ⟨e,he,rfl⟩ := mem_image.1 ht₁
  obtain ⟨f,hf,h⟩ := mem_image.1 ht₂
  have hv' : v ∈ f.image (put i x w) := by
    rw [h]
    exact mem_image.2 ⟨i,(ending_iff.1 he).2.1,put_new i x v⟩
  obtain ⟨a,ha,hv'⟩ := mem_image.1 hv'
  rcases ((ending_iff.1 hf).2.2 a ha).eq_or_lt with heq|hlt
  · rw [Fin.val_inj.1 heq, put_new] at hv'
    exact hv'.symm
  · rw [put_old _ _ hlt] at hv'
    exact (free_iff.1 hv a hlt hv').elim

lemma requests_law (H : Pattern m) (hx : distinct i.val x) :
    Trials (free i x) (requests H i x) (ending H i).card :=
  ⟨fun _ hv => request_size H hx hv,request_disjoint _ _ _⟩

def added (H : Pattern m) (i : Fin m) (x : Tuple m n) (G : Draw n) :=
  wins (free i x) (requests H i x) G

lemma extension_eq (hx : valid H G i.val x) :
    extensions H G i.val (i.val+1) x = (added H i x G).image (put i x) := by
  ext y
  rw [mem_image,ext_iff]
  constructor
  · rintro ⟨hy,he,hz⟩
    have hput : put i x (y i) = y := by
      funext a
      rcases lt_trichotomy a.val i.val with ha|ha|ha
      · exact (put_old x _ ha).trans (he a ha).symm
      · rw [Fin.val_inj.1 ha, put_new]
      · exact (put_late x _ ha).trans (hz a ha).symm
    refine ⟨y i,mem_filter.2 ⟨free_iff.2 ?_,?_⟩,hput⟩
    · intro a ha eq
      have h := hy.1 (show a.val < i.val+1 by omega)
        (show i.val < i.val+1 by omega) ((he a ha).trans eq)
      exact (ne_of_lt (show a < i from ha)) h
    · intro e he'
      obtain ⟨f,hf,rfl⟩ := mem_image.1 he'
      rw [hput]
      exact hy.2 f (ending_iff.1 hf).1 fun a ha =>
        Nat.lt_succ_of_le ((ending_iff.1 hf).2.2 a ha)
  · rintro ⟨v,hv,rfl⟩
    obtain ⟨hfree,hcoins⟩ := mem_filter.1 hv
    refine ⟨⟨put_inj hx.1 hfree,?_⟩,fun _ => put_old x v,fun _ => put_late x v⟩
    intro e he hl
    by_cases hi : i ∈ e
    · exact hcoins _ (mem_image.2 ⟨e,ending_iff.2
        ⟨he,hi,fun a ha => Nat.lt_succ_iff.1 (hl a ha)⟩,rfl⟩)
    · have ha (a) (h : a ∈ e) : a.val < i.val :=
        lt_of_le_of_ne (Nat.lt_succ_iff.1 (hl a h))
          (fun hab => hi (Fin.val_inj.1 hab ▸ h))
      rw [image_congr (g := x) (fun a h => put_old x v (ha a h))]
      exact hx.2 e he ha

lemma extension_count (hx : valid H G i.val x) :
    (extensions H G i.val (i.val+1) x).card = (added H i x G).card := by
  rw [extension_eq hx]
  refine card_image_of_injective _ fun v w he => ?_
  simpa only [put_new] using congrFun he i

def level (n : ℕ) (H : Pattern m) (p : ℝ) (i : Fin m) : ℝ :=
  ((n+1-i.val : ℕ) : ℝ) * p^(ending H i).card

def regular (H : Pattern m) (p η : ℝ) (G : Draw n) : Prop :=
  ∀ (i : Fin m) (x : Tuple m n), distinct i.val x →
    near η (level n H p i) (added H i x G).card

lemma level_bound (hp : p ∈ Set.Ioc (0:ℝ) 1) (hD : ∀ i, (ending H i).card ≤ D)
    (hn : 2*m ≤ n+1) (i : Fin m) : (((n:ℝ)+1)/2) * p^D ≤ level n H p i := by
  refine mul_le_mul ?_ (pow_le_pow_of_le_one hp.1.le hp.2 (hD i))
    (pow_nonneg hp.1.le _) (by positivity)
  have h : n+1 ≤ 2*(n+1-i.val) := by omega
  rw [div_le_iff₀ (by norm_num : (0:ℝ) < 2),mul_comm]
  exact_mod_cast h

def factor (η : ℝ) := (1+η)/(1-η)

lemma factor_ge (hη : η ∈ Set.Ioo (0:ℝ) 1) : 1 ≤ factor η := by
  rw [factor,le_div_iff₀ (sub_pos.2 hη.2)]
  linarith [hη.1]

lemma small_factor (m : ℕ) (hδ : 0 < δ) :
    ∃ η ∈ Set.Ioo (0:ℝ) 1, factor η ^ m < 1 + δ := by
  have hc : ContinuousAt (fun y : ℝ => factor y ^ m) 0 :=
    (((continuousAt_const.add continuousAt_id).div
      (continuousAt_const.sub continuousAt_id) (by norm_num)).pow m)
  have h : ∀ᶠ y in 𝓝[>] (0:ℝ), factor y ^ m < 1 + δ :=
    (hc.eventually (gt_mem_nhds (by simpa [factor] using hδ))).filter_mono nhdsWithin_le_nhds
  have hu : ∀ᶠ y in 𝓝[>] (0:ℝ), y < 1 :=
    (gt_mem_nhds zero_lt_one : ∀ᶠ y in 𝓝 (0:ℝ), y < 1).filter_mono nhdsWithin_le_nhds
  obtain ⟨η,h₁,h₂,h₃⟩ := (h.and (hu.and self_mem_nhdsWithin)).exists
  exact ⟨η,⟨h₃,h₂⟩,h₁⟩

lemma ext_scale (h : regular H p η G) (hp : 0 < p) (hη : η ∈ Set.Ioo (0:ℝ) 1)
    (hn : m ≤ n+1) (hrs : r ≤ s) (hs : s ≤ m) :
    ∃ a : ℝ, 0 < a ∧ ∀ x, valid H G r x →
      a ≤ (extensions H G r s x).card ∧
      ((extensions H G r s x).card:ℝ) ≤ a * factor η ^ (s-r) := by
  induction hrs using Nat.decreasingInduction with
  | self =>
    refine ⟨1,zero_lt_one,fun x hx => ?_⟩
    simp [self_ext hx]
  | of_succ r hr ih =>
    let i : Fin m := ⟨r,hr.trans_le hs⟩
    let μ := level n H p i
    have hμ : 0 < μ := mul_pos (Nat.cast_pos.2 (show 0 < n+1-i.val by omega)) (pow_pos hp _)
    obtain ⟨a,ha,ha'⟩ := ih
    have he := sub_pos.2 hη.2
    have hf : 0 < factor η := lt_of_lt_of_le zero_lt_one (factor_ge hη)
    refine ⟨(1-η)*μ*a,by positivity,fun x hx => ?_⟩
    let T := extensions H G r (r+1) x
    let c (z : Tuple m n) := ((extensions H G (r+1) s z).card:ℝ)
    have hb : near η μ T.card := by
      change near η μ (extensions H G i.val (i.val+1) x).card
      rw [extension_count (i := i) hx]
      exact h i x hx.1
    rw [ext_size H G x (Nat.le_succ r) hr, Nat.cast_sum]
    constructor
    · refine (mul_le_mul_of_nonneg_right hb.1 ha.le).trans ?_
      rw [← nsmul_eq_mul]
      exact card_nsmul_le_sum T c a (fun z hz => (ha' z (ext_iff.1 hz).1).1)
    · have hh := sum_le_card_nsmul T c (a * factor η ^ (s-(r+1)))
        (fun z hz => (ha' z (ext_iff.1 hz).1).2)
      rw [nsmul_eq_mul] at hh
      refine hh.trans ((mul_le_mul_of_nonneg_right hb.2 (by positivity)).trans_eq ?_)
      rw [show s-r = s-(r+1)+1 by omega,pow_succ]
      have hu : (1-η)*factor η = 1+η := mul_div_cancel₀ _ he.ne'
      calc
        _ = ((1-η)*factor η) * μ * (a * factor η ^ (s-(r+1))) := by rw [hu]
        _ = _ := by ring

lemma all_nonempty (h : regular H p η G) (hp : 0 < p) (hη : η ∈ Set.Ioo (0:ℝ) 1)
    (hn : m ≤ n+1) (hrs : r ≤ s) (hs : s ≤ m) (hx : valid H G r x) :
    (extensions H G r s x).Nonempty := by
  obtain ⟨a,ha,ha'⟩ := ext_scale h hp hη hn hrs hs
  exact card_pos.1 (Nat.cast_pos (α := ℝ) |>.mp (ha.trans_le (ha' x hx).1))

lemma compare_weights {U V W a R N : ℝ} (hN : 0 < N) (ha : 0 < a) (hR : 1 ≤ R)
    (hV : 0 ≤ V) (hU : 0 ≤ U) (hVN : V ≤ W) (hUN : U ≤ N)
    (h₁ : a*N ≤ W) (h₂ : W ≤ a*R*N) (h₃ : a*U ≤ V) (h₄ : V ≤ a*R*U) :
    |V/W - U/N| ≤ R-1 := by
  have hw := (mul_pos ha hN).trans_le h₁
  have hr : 0 ≤ R := zero_le_one.trans hR
  have hu : V/W ≤ R*(U/N) := by
    calc
      _ ≤ (a*R*U)/(a*N) := div_le_div₀ (by positivity) h₄ (by positivity) h₁
      _ = _ := by field_simp
  have hv : U/N ≤ R*(V/W) := by
    calc
      _ = R*((a*U)/(a*R*N)) := by
        have : 0 < R := zero_lt_one.trans_le hR
        field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left (div_le_div₀ hV h₃ hw h₂) hr
  have ha₁ := mul_le_mul_of_nonneg_left (div_le_one_of_le₀ hUN hN.le) (sub_nonneg.2 hR)
  have ha₂ := mul_le_mul_of_nonneg_left (div_le_one_of_le₀ hVN hw.le) (sub_nonneg.2 hR)
  exact abs_le.2 ⟨by linarith,by linarith⟩

lemma fraction_le (A S : Finset (Tuple m n)) : fraction A S ≤ 1 := by
  apply div_le_one_of_le₀ _ (by positivity)
  exact_mod_cast card_le_card (inter_subset_right (s₁ := A) (s₂ := S))

lemma compare_fibers (h : regular H p η G) (hp : 0 < p) (hη : η ∈ Set.Ioo (0:ℝ) 1)
    (hn : m ≤ n+1) (hrs : r ≤ s) (hs : s ≤ m) (hx : valid H G r x)
    (A : Finset (Tuple m n)) :
    |fraction A (extensions H G r m x) -
        (∑ y ∈ extensions H G r s x, fraction A (extensions H G s m y)) /
          (extensions H G r s x).card| ≤ factor η ^ (m-s) - 1 := by
  let T := extensions H G r s x
  let F := extensions H G s m
  let w (y) := ((F y).card : ℝ)
  let u (y) := fraction A (F y)
  let v (y) := ((A ∩ F y).card : ℝ)
  let R := factor η ^ (m-s)
  obtain ⟨a,ha,ha'⟩ := ext_scale h hp hη hn hs le_rfl
  have hT : 0 < (T.card:ℝ) := Nat.cast_pos.2 (card_pos.2 (all_nonempty h hp hη hn hrs hs hx))
  have hb (y) (hy : y ∈ T) : a ≤ w y ∧ w y ≤ a*R := ha' y (ext_iff.1 hy).1
  have hu (y) : 0 ≤ u y := div_nonneg (by positivity) (by positivity)
  have hv (y) (hy : y ∈ T) : w y * u y = v y :=
    mul_div_cancel₀ _ (ha.trans_le (hb y hy).1).ne'
  unfold fraction
  rw [ext_parts H G x hrs hs A, ext_size H G x hrs hs, Nat.cast_sum, Nat.cast_sum]
  refine compare_weights (U := ∑ y ∈ T, u y) (V := ∑ y ∈ T, v y)
    (W := ∑ y ∈ T, w y) hT ha (one_le_pow₀ (factor_ge hη)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · exact sum_nonneg fun _ _ => Nat.cast_nonneg _
  · exact sum_nonneg fun y _ => hu y
  · exact sum_le_sum fun _ _ => Nat.cast_le.2 (card_le_card inter_subset_right)
  · simpa [nsmul_eq_mul] using sum_le_card_nsmul T u 1 (fun _ _ => fraction_le _ _)
  · rw [mul_comm, ← nsmul_eq_mul]
    exact card_nsmul_le_sum T w a (fun y hy => (hb y hy).1)
  · rw [mul_comm _ (T.card:ℝ), ← nsmul_eq_mul]
    exact sum_le_card_nsmul T w _ (fun y hy => (hb y hy).2)
  · rw [mul_sum]
    exact sum_le_sum fun y hy => (mul_le_mul_of_nonneg_right (hb y hy).1 (hu y)).trans_eq (hv y hy)
  · rw [mul_sum]
    exact sum_le_sum fun y hy => (hv y hy).symm.trans_le
      (mul_le_mul_of_nonneg_right (hb y hy).2 (hu y))

lemma good_of_regular (hk : 0 < k) (hH : ∀ e ∈ H, e.card = k)
    (h : regular H p η G) (hp : 0 < p) (hη : η ∈ Set.Ioo (0:ℝ) 1)
    (hn : m ≤ n+1) (hf : factor η ^ m < 1+δ) : good H δ G := by
  constructor
  · intro x
    refine ⟨fun _ ha => (Nat.not_lt_zero _ ha).elim,fun e he hz => ?_⟩
    have hn' := card_pos.1 (hk.trans_eq (hH e he).symm)
    obtain ⟨a,ha⟩ := hn'
    exact (Nat.not_lt_zero _ (hz a ha)).elim
  · intro r s hrs hs x hx
    refine ⟨all_nonempty h hp hη hn hrs hs hx,fun A => ?_⟩
    have hu := pow_le_pow_right₀ (factor_ge hη) (Nat.sub_le m s)
    exact (compare_fibers h hp hη hn hrs hs hx A).trans_lt (by linarith)

/-- A nonasymptotic estimate. All prefixes and both possible
directions of deviation have been included. -/
lemma loss_bound (hk : 0 < k) (hH : ∀ e ∈ H, e.card = k)
    (hD : ∀ i, (ending H i).card ≤ D) (hp : p ∈ Set.Ioc (0:ℝ) 1)
    (hη : η ∈ Set.Ioo (0:ℝ) 1) (hf : factor η ^ m < 1+δ)
    (hn : 2*m ≤ n+1) :
    1 - prob p (good (n := n) H δ) ≤
      ((m:ℝ)*((n:ℝ)+1)^m) * (2*Real.exp (-decay η * ((((n:ℝ)+1)/2) * p^D))) := by
  let bad (a : Fin m × Tuple m n) (G : Draw n) :=
    distinct a.1.val a.2 ∧ ¬near η (level n H p a.1) (added H a.1 a.2 G).card
  have hu : ∀ G : Draw n, ¬good H δ G → ∃ a, bad a G := by
    intro G hg
    have hr : ¬regular H p η G := fun h =>
      hg (good_of_regular hk hH h hp.1 hη (by omega) hf)
    unfold regular at hr
    push Not at hr
    obtain ⟨i,x,hx,he⟩ := hr
    exact ⟨(i,x),hx,he⟩
  rw [← complement]
  refine (union_bound hp _ bad hu).trans ?_
  let B := 2*Real.exp (-decay η * ((((n:ℝ)+1)/2) * p^D))
  have h (a : Fin m × Tuple m n) : prob p (bad a) ≤ B := by
    obtain ⟨i,x⟩ := a
    by_cases h : distinct i.val x
    · have hb := deviation hp hη (requests_law H h)
      rw [free_size h] at hb
      refine (pr_mono hp (B := fun G => ¬near η (level n H p i)
          (added H i x G).card) (fun G hG => hG.2)).trans (hb.trans ?_)
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2
        (mul_le_mul_of_nonpos_left (level_bound hp hD hn i)
          (neg_nonpos.2 (decay_pos hη).le))) (by norm_num)
    · have hz : prob p (bad (i,x)) = 0 := by simp [prob,bad,h]
      rw [hz]
      unfold B
      positivity
  refine (sum_le_card_nsmul univ _ B (fun a _ => h a)).trans_eq ?_
  simp [card_univ,Fintype.card_prod,Tuple,Host,nsmul_eq_mul,B]

lemma polynomial_exp {p : ℕ → ℝ}
    (ht : Tendsto (fun n : ℕ => ((n:ℝ)+1) * p n ^ D / Real.log (n+2:ℝ)) atTop atTop)
    (m : ℕ) (hη : η ∈ Set.Ioo (0:ℝ) 1) :
    ∀ᶠ n : ℕ in atTop,
      ((m:ℝ)*((n:ℝ)+1)^m) * (2*Real.exp (-decay η * ((((n:ℝ)+1)/2) * p n^D))) ≤
        (m:ℝ) * 2 * (1 / ((n:ℝ)+1)) := by
  have hd := decay_pos hη
  filter_upwards [tendsto_atTop.1 ht (2*((m:ℝ)+1)/decay η)] with n hn
  have hlog : 0 < Real.log ((n:ℝ)+2) := Real.log_pos (by linarith [(Nat.cast_nonneg n : (0:ℝ) ≤ n)])
  have he := (div_le_div_iff₀ hd hlog).1 hn
  have hl : (m:ℝ) * Real.log ((n:ℝ)+1) + Real.log ((n:ℝ)+1) ≤
      ((m:ℝ)+1)*Real.log ((n:ℝ)+2) := by
    rw [← add_one_mul]
    exact mul_le_mul_of_nonneg_left (Real.log_le_log (by positivity) (by linarith)) (by positivity)
  let z := -decay η * ((((n:ℝ)+1)/2) * p n^D)
  have hh : ((m:ℝ)*Real.log ((n:ℝ)+1) + z) ≤ -Real.log ((n:ℝ)+1) := by
    unfold z
    linarith
  have ha := Real.exp_le_exp.2 hh
  rw [Real.exp_add, Real.exp_nat_mul, Real.exp_neg,
    Real.exp_log (by positivity : 0 < (n:ℝ)+1), ← one_div] at ha
  change ((m:ℝ)*((n:ℝ)+1)^m)*(2*Real.exp z) ≤ _
  rw [mul_mul_mul_comm]
  exact mul_le_mul_of_nonneg_left ha (by positivity)

lemma uniform_success (hk : 0 < k) (hH : ∀ e ∈ H, e.card = k)
    (hδ : 0 < δ) {p : ℕ → ℝ} (hp : ∀ n, p n ∈ Set.Ioc (0:ℝ) 1)
    (hD : ∀ i, (ending H i).card ≤ D)
    (ht : Tendsto (fun n : ℕ => ((n:ℝ)+1) * p n ^ D / Real.log (n+2:ℝ)) atTop atTop) :
    Tendsto (fun n => prob (n := n) (p n) (good H δ)) atTop (𝓝 1) := by
  obtain ⟨η,hη,hf⟩ := small_factor m hδ
  have hl : Tendsto (fun n : ℕ => 1 - (m:ℝ) * 2 * (1/((n:ℝ)+1))) atTop (𝓝 1) := by
    simpa using ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul
      ((m:ℝ)*2)).const_sub 1
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hl tendsto_const_nhds ?_
    (Eventually.of_forall fun n => prob_le_one (hp n) _)
  filter_upwards [polynomial_exp ht m hη, eventually_ge_atTop (2*m)] with n hn hn'
  exact sub_le_comm.1 ((loss_bound hk hH hD (hp n) hη hf (by omega)).trans hn)

lemma star_failure (hi : ending H i = H) (hp : p ∈ Set.Ioc (0:ℝ) 1) (hn : m ≤ n+1) :
    (1 - p^H.card)^(n+1) ≤ 1 - prob p (good (n := n) H δ) := by
  let x : Tuple m n := Fin.castLE hn
  have hx : distinct i.val x := (Fin.castLE_injective hn).injOn
  have hv (G : Draw n) : valid H G i.val x := by
    refine ⟨hx,fun e he hs => ?_⟩
    have he' : e ∈ ending H i := by rw [hi]; exact he
    exact (lt_irrefl _ (hs i (ending_iff.1 he').2.1)).elim
  have hh : ∀ G : Draw n, ¬(added H i x G).Nonempty → ¬good H δ G := by
    intro G ha hg
    have h := (hg.2 i.val (i.val+1) (by omega) i.isLt x (hv G)).1
    rw [extension_eq (hv G),image_nonempty] at h
    exact ha h
  have he := empty_probability p (requests_law H hx)
  rw [hi] at he
  rw [← complement]
  refine le_trans ?_ (pr_mono hp hh)
  change _ ≤ prob p (fun G => ¬(wins (free i x) (requests H i x) G).Nonempty)
  rw [he]
  exact pow_le_pow_of_le_one (sub_nonneg.2 (pow_le_one₀ hp.1.le hp.2))
    (sub_le_self _ (pow_nonneg hp.1.le _)) (by rw [free_size hx]; omega)

lemma exp_missing {a : ℝ} (ha : 0 ≤ a) (hb : a ≤ 1/2) (n : ℕ) :
    Real.exp (-2 * (((n:ℝ)+1)*a)) ≤ (1-a)^(n+1) := by
  rw [show -2 * (((n:ℝ)+1)*a) = ((n+1:ℕ):ℝ) * (-(2*a)) by push_cast; ring,
    Real.exp_nat_mul,Real.exp_neg]
  refine pow_le_pow_left₀ (by positivity) ?_ _
  rw [inv_le_iff_one_le_mul₀ (Real.exp_pos _)]
  have h := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (2*a))
    (by linarith : 0 ≤ 1-a)
  nlinarith

lemma necessary (hi : ending H i = H) {p : ℕ → ℝ} (hp : ∀ n, p n ∈ Set.Ioc (0:ℝ) 1)
    (ht : Tendsto (fun n => prob (n := n) (p n) (good H δ)) atTop (𝓝 1)) :
    Tendsto (fun n : ℕ => ((n:ℝ)+1) * p n ^ H.card) atTop atTop := by
  refine tendsto_atTop.2 fun b => ?_
  have hl := ht.const_sub 1
  rw [sub_self] at hl
  filter_upwards [hl.eventually (gt_mem_nhds (Real.exp_pos (-2*b))),
    eventually_ge_atTop m,
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually (eventually_ge_atTop (2*b))]
    with n hn hm hnb
  by_contra! he
  have ha : 0 ≤ p n ^ H.card := pow_nonneg (hp n).1.le _
  have hb : p n ^ H.card ≤ 1/2 := by
    by_contra! h
    have h' := mul_lt_mul_of_pos_left h (by positivity : 0 < (n:ℝ)+1)
    change 2*b ≤ (n:ℝ) at hnb
    linarith
  exact (not_le.2 hn) ((Real.exp_le_exp.2 (by linarith :
    -2*b ≤ -2 * (((n:ℝ)+1) * p n ^ H.card))).trans
      ((exp_missing ha hb n).trans (star_failure hi (hp n) (by omega))))

end Sampling
end

open Sampling

theorem OMA.solution : type_of% @OMA.S_mo_93135.main := by
  intro m k H hk hH δ hδ p hp
  exact ⟨fun _ hD ht => uniform_success hk hH hδ hp hD ht,
    fun ⟨_,hi⟩ ht => necessary hi hp ht⟩
