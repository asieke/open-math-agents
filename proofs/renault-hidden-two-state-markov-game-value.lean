import OMAStatements.S_renault_hidden_two_state_markov_game_value

open OMA.S_renault_hidden_two_state_markov_game_value
open Filter Topology

namespace OMARen

noncomputable def tilt (u : Cost) (z : ℝ) : ℝ :=
  u.1 + u.2 + |z - (u.1 - u.2)|

noncomputable def high (u : Cost) : ℝ := max u.1 u.2

noncomputable def raiseBy (u : Cost) (a : ℝ) : Cost := (u.1 + a, u.2 + a)

noncomputable def worst (p : ℝ) (n : ℕ) : ℝ :=
  ⨅ σ : Policy, high (reply p n σ)

noncomputable def err (p : ℝ) (m n : ℕ) : ℝ :=
  (n : ℝ) * (2 * radius p + 2) / m

def joinMove (x : Coin) (next : Bool → Bool → Policy) : Policy
  | [] => x
  | (i,j) :: h => next i j h

theorem reply_join (p : ℝ) (n : ℕ) (x : Coin) (f : Bool → Bool → Policy) :
    reply p (n+1) (joinMove x f) =
      stage p x (mix x (reply p n (f true true)) (reply p n (f true false)))
        (mix x (reply p n (f false true)) (reply p n (f false false))) := by
  rfl

variable {p : ℝ} {m n : ℕ}

theorem radius_facts (h : 2/3 < p) (h' : p < 1) :
    0 < radius p ∧ 1 ≤ radius p ∧ 0 ≤ 2*p-1 ∧ 2*p-1 ≤ 1 ∧
    1 + (2*p-1) * radius p = radius p := by
  have hd : 0 < 2 * (1-p) := mul_pos zero_lt_two (sub_pos.mpr h')
  have hD : 1 ≤ radius p := (le_div_iff₀ hd).mpr (by linarith only [h])
  refine ⟨zero_lt_one.trans_le hD, hD, by linarith only [h], by linarith only [h'], ?_⟩
  have hid : 2 * (1-p) * radius p = 1 := by
    rw [radius, mul_one_div, div_self hd.ne']
  linarith only [hid]

private def boundsCost (N D : ℝ) (u : Cost) : Prop :=
  u.1 ∈ Set.Icc (0 : ℝ) N ∧ u.2 ∈ Set.Icc (0 : ℝ) N ∧ |u.1 - u.2| ≤ D

private theorem boundsWeighted {x a b l r : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1)
    (ha : a ∈ Set.Icc l r) (hb : b ∈ Set.Icc l r) :
    x * a + (1-x) * b ∈ Set.Icc l r :=
  convex_Icc (𝕜 := ℝ) l r ha hb hx.1 (sub_nonneg.mpr hx.2) (by ring)

private theorem boundsMix {x N D : ℝ} {u v : Cost} (hx : x ∈ Set.Icc (0 : ℝ) 1)
    (hu : boundsCost N D u) (hv : boundsCost N D v) :
    boundsCost N D (mix x u v) := by
  refine ⟨boundsWeighted hx hu.1 hv.1, boundsWeighted hx hu.2.1 hv.2.1, ?_⟩
  have he : (mix x u v).1 - (mix x u v).2 =
      x * (u.1 - u.2) + (1-x) * (v.1 - v.2) := by
    dsimp [mix]
    ring
  rw [he, abs_le]
  exact boundsWeighted hx (abs_le.mp hu.2.2) (abs_le.mp hv.2.2)

private theorem boundsForecast {N D : ℝ} {u : Cost} (hp : p ∈ Set.Icc (0 : ℝ) 1)
    (hρ : 0 ≤ 2*p-1) (hu : boundsCost N D u) :
    boundsCost N ((2*p-1) * D) (forecast p u) := by
  refine ⟨boundsWeighted hp hu.1 hu.2.1, ?_, ?_⟩
  · dsimp [forecast]
    rw [add_comm]
    exact boundsWeighted hp hu.2.1 hu.1
  · have he : (forecast p u).1 - (forecast p u).2 = (2*p-1) * (u.1 - u.2) := by
      dsimp [forecast]
      ring
    rw [he, abs_mul, abs_of_nonneg hρ]
    exact mul_le_mul_of_nonneg_left hu.2.2 hρ

private theorem boundsStage {x N d : ℝ} {t b : Cost} (hx : x ∈ Set.Icc (0 : ℝ) 1)
    (ht : boundsCost N d (forecast p t)) (hb : boundsCost N d (forecast p b)) :
    boundsCost (N + 1) (1 + d) (stage p x t b) := by
  have hy : 1-x ∈ Set.Icc (0 : ℝ) 1 := ⟨sub_nonneg.mpr hx.2, sub_le_self _ hx.1⟩
  have shift {z a c : ℝ} (hz : z ∈ Set.Icc (0 : ℝ) 1) (hac : |a - c| ≤ d) :
      |z + a - c| ≤ 1 + d := by
    rw [add_sub_assoc]
    exact (abs_add_le ..).trans (add_le_add ((abs_of_nonneg hz.1).le.trans hz.2) hac)
  have hN : N ≤ N + 1 := le_add_of_nonneg_right zero_le_one
  dsimp only [boundsCost, stage]
  refine ⟨⟨le_max_of_le_right hb.1.1, max_le ?_ (hb.1.2.trans hN)⟩,
    ⟨le_max_of_le_left ht.2.1.1, max_le (ht.2.1.2.trans hN) ?_⟩, ?_⟩
  · exact (add_le_add hx.2 ht.1.2).trans_eq (add_comm _ _)
  · exact (add_le_add hy.2 hb.2.1.2).trans_eq (add_comm _ _)
  · refine (abs_max_sub_max_le_max ..).trans (max_le (shift hx ht.2.2) ?_)
    rw [abs_sub_comm]
    apply shift hy
    rw [abs_sub_comm]
    exact hb.2.2

theorem reply_bounds (h : 2/3 < p) (h' : p < 1) (n : ℕ) (σ : Policy) :
    0 ≤ (reply p n σ).1 ∧ (reply p n σ).1 ≤ n ∧
    0 ≤ (reply p n σ).2 ∧ (reply p n σ).2 ≤ n ∧
    |(reply p n σ).1 - (reply p n σ).2| ≤ radius p := by
  obtain ⟨hD, _, hρ, _, hfix⟩ := radius_facts h h'
  have hp : p ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith only [h], h'.le⟩
  suffices hb : boundsCost n (radius p) (reply p n σ) from
    ⟨hb.1.1, hb.1.2, hb.2.1.1, hb.2.1.2, hb.2.2⟩
  induction n generalizing σ with
  | zero => simp [reply, boundsCost, hD.le]
  | succ n ih =>
    have cont (i : Bool) := boundsForecast hp hρ
      (boundsMix (σ []).property (ih (child σ i true)) (ih (child σ i false)))
    rw [reply, Nat.cast_succ]
    simpa only [hfix] using boundsStage (σ []).property (cont true) (cont false)

lemma affineMixLe (z : Coin) {a b c d : ℝ} (ha : a ≤ b) (hc : c ≤ d) :
    (z : ℝ) * a + (1-z) * c ≤ (z : ℝ) * b + (1-z) * d :=
  add_le_add (mul_le_mul_of_nonneg_left ha z.property.1)
    (mul_le_mul_of_nonneg_left hc (sub_nonneg.mpr z.property.2))

lemma affineForecastMono (h : 2/3 < p) (h' : p < 1) {u v : Cost} (hu : u ≤ v) :
    forecast p u ≤ forecast p v := by
  have hp : 0 ≤ p := by linarith only [h]
  have hq : 0 ≤ 1 - p := sub_nonneg.mpr h'.le
  exact ⟨add_le_add (mul_le_mul_of_nonneg_left hu.1 hp) (mul_le_mul_of_nonneg_left hu.2 hq),
    add_le_add (mul_le_mul_of_nonneg_left hu.1 hq) (mul_le_mul_of_nonneg_left hu.2 hp)⟩

theorem mix_mono_raise (x : Coin) {u v a b : Cost} {d : ℝ}
    (hu : u ≤ raiseBy a d) (hv : v ≤ raiseBy b d) :
    mix x u v ≤ raiseBy (mix x a b) d := by
  calc
    mix x u v ≤ mix x (raiseBy a d) (raiseBy b d) :=
      ⟨affineMixLe x hu.1 hv.1, affineMixLe x hu.2 hv.2⟩
    _ = raiseBy (mix x a b) d := by
      apply Prod.ext <;> dsimp only [mix, raiseBy] <;> ring

theorem stage_mono_raise (h : 2/3 < p) (h' : p < 1) (x : ℝ) {u v a b : Cost} {d : ℝ}
    (hu : u ≤ raiseBy a d) (hv : v ≤ raiseBy b d) :
    stage p x u v ≤ raiseBy (stage p x a b) d := by
  have hr (w : Cost) : forecast p (raiseBy w d) = raiseBy (forecast p w) d := by
    apply Prod.ext <;> dsimp only [forecast, raiseBy] <;> ring
  have ht := affineForecastMono h h' hu
  have hb := affineForecastMono h h' hv
  rw [hr] at ht hb
  constructor
  · dsimp only [stage, raiseBy]
    rw [← max_add_add_right, add_assoc]
    exact max_le_max (add_le_add le_rfl ht.1) hb.1
  · dsimp only [stage, raiseBy]
    rw [← max_add_add_right, add_assoc]
    exact max_le_max ht.2 (add_le_add le_rfl hb.2)

theorem stage_convex (h : 2/3 < p) (h' : p < 1) (z : Coin) (x y : ℝ)
    {t b t₁ b₁ t₂ b₂ : Cost}
    (ht : t ≤ mix z t₁ t₂) (hb : b ≤ mix z b₁ b₂) :
    stage p ((z : ℝ)*x + (1-z)*y) t b ≤
    mix z (stage p x t₁ b₁) (stage p y t₂ b₂) := by
  have hf {w w₁ w₂ : Cost} (hw : w ≤ mix z w₁ w₂) :
      forecast p w ≤ mix z (forecast p w₁) (forecast p w₂) := by
    calc
      _ ≤ forecast p (mix z w₁ w₂) := affineForecastMono h h' hw
      _ = _ := by apply Prod.ext <;> dsimp only [forecast, mix] <;> ring
  have ht' := hf ht
  have hb' := hf hb
  dsimp only [stage, mix]
  refine ⟨max_le ?_ ?_, max_le ?_ ?_⟩
  · calc
      _ ≤ ((z : ℝ)*x + (1-z)*y) + (mix z (forecast p t₁) (forecast p t₂)).1 :=
        add_le_add le_rfl ht'.1
      _ = (z : ℝ) * (x + (forecast p t₁).1) + (1-z) * (y + (forecast p t₂).1) := by
        dsimp only [mix]
        ring
      _ ≤ _ := affineMixLe z (le_max_left _ _) (le_max_left _ _)
  · exact hb'.1.trans (affineMixLe z (le_max_right _ _) (le_max_right _ _))
  · exact ht'.2.trans (affineMixLe z (le_max_left _ _) (le_max_left _ _))
  · calc
      _ ≤ 1 - ((z : ℝ)*x + (1-z)*y) + (mix z (forecast p b₁) (forecast p b₂)).2 :=
        add_le_add le_rfl hb'.2
      _ = (z : ℝ) * (1-x + (forecast p b₁).2) + (1-z) * (1-y + (forecast p b₂).2) := by
        dsimp only [mix]
        ring
      _ ≤ _ := affineMixLe z (le_max_right _ _) (le_max_right _ _)

lemma conditional_split {r s : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s) :
    ∃ a : Coin, ∀ u v : ℝ, (r + s) * (a * u + (1 - a) * v) = r * u + s * v := by
  obtain ⟨a, ha⟩ : ∃ a : Coin, (r + s) * a = r := by
    rcases (add_nonneg hr hs).lt_or_eq with h | h
    · exact ⟨⟨r / (r + s), div_nonneg hr h.le,
        (div_le_one h).2 (le_add_of_nonneg_right hs)⟩, mul_div_cancel₀ r h.ne'⟩
    · refine ⟨⟨0, le_rfl, zero_le_one⟩, ?_⟩
      change (r + s) * 0 = r
      rw [mul_zero]
      exact le_antisymm hr ((le_add_of_nonneg_right hs).trans h.symm.le)
  refine ⟨a, fun u v => ?_⟩
  rw [mul_add, ← mul_assoc, ← mul_assoc, ha, mul_sub, mul_one, ha, add_sub_cancel_left]

theorem condition_mix (x y z : Coin) :
    ∃ a b : Coin, ∀ u v s t : Cost,
      mix ((z : ℝ)*x + (1-z)*y) (mix a u s) (mix b v t) =
        mix z (mix x u v) (mix y s t) := by
  obtain ⟨a, ha⟩ := conditional_split (mul_nonneg z.2.1 x.2.1)
    (mul_nonneg (sub_nonneg.mpr z.2.2) y.2.1)
  obtain ⟨b, hb⟩ := conditional_split (mul_nonneg z.2.1 (sub_nonneg.mpr x.2.2))
    (mul_nonneg (sub_nonneg.mpr z.2.2) (sub_nonneg.mpr y.2.2))
  have hw : 1 - ((z : ℝ) * x + (1 - z) * y) =
      (z : ℝ) * (1 - x) + (1 - z) * (1 - y) := by ring
  refine ⟨a, b, fun u v s t => ?_⟩
  apply Prod.ext <;> simp only [mix, hw, ha, hb] <;> ring

theorem convexMixMono (x : Coin) {u v a b : Cost} (hu : u ≤ a) (hv : v ≤ b) :
    mix x u v ≤ mix x a b := by
  have hz (w : Cost) : raiseBy w 0 = w := by simp [raiseBy]
  rw [← hz (mix x a b)]
  apply mix_mono_raise x
  · rw [hz]
    exact hu
  · rw [hz]
    exact hv

theorem reply_convex (h : 2/3 < p) (h' : p < 1) (n : ℕ) (x : Coin) (σ τ : Policy) :
    ∃ υ : Policy, reply p n υ ≤ mix x (reply p n σ) (reply p n τ) := by
  induction n generalizing x σ τ with
  | zero =>
      exact ⟨σ, by simp [reply, mix]⟩
  | succ n ih =>
      let z : Coin := ⟨(x : ℝ) * σ [] + (1 - x) * τ [],
        convex_Icc (𝕜 := ℝ) (0 : ℝ) 1 (σ []).property (τ []).property
          x.property.1 (sub_nonneg.mpr x.property.2) (by rw [add_comm, sub_add_cancel])⟩
      obtain ⟨a, b, hab⟩ := condition_mix (σ []) (τ []) x
      have branch (i : Bool) : ∃ f : Bool → Policy,
          mix z (reply p n (f true)) (reply p n (f false)) ≤
            mix x
              (mix (σ []) (reply p n (child σ i true)) (reply p n (child σ i false)))
              (mix (τ []) (reply p n (child τ i true)) (reply p n (child τ i false))) := by
        obtain ⟨u, hu⟩ := ih a (child σ i true) (child τ i true)
        obtain ⟨v, hv⟩ := ih b (child σ i false) (child τ i false)
        refine ⟨fun j => if j then u else v, ?_⟩
        rw [← hab]
        exact convexMixMono z hu hv
      obtain ⟨t, ht⟩ := branch true
      obtain ⟨s, hs⟩ := branch false
      refine ⟨joinMove z (fun i => if i then t else s), ?_⟩
      rw [reply_join]
      exact stage_convex h h' x (σ []) (τ []) ht hs

lemma gridFloor {k : ℕ} {y : ℝ} (hy : 0 ≤ y) (hk : y ≤ k) :
    ∃ i : Fin (k+1), |(i.val : ℝ) - y| ≤ 1 := by
  have hf := Nat.floor_le hy
  have hi : ⌊y⌋₊ ≤ k := Nat.cast_le.mp (hf.trans hk)
  refine ⟨⟨⌊y⌋₊, Nat.lt_succ_of_le hi⟩, ?_⟩
  change |(⌊y⌋₊ : ℝ) - y| ≤ 1
  rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hf)]
  exact sub_le_iff_le_add'.mpr (Nat.lt_floor_add_one y).le

theorem approx_coin (hm : 0 < m) (x : Coin) :
    ∃ j : Fin (m+1), |(j.val : ℝ) / m - x| ≤ 1 / (m : ℝ) := by
  have hmR : 0 < (m : ℝ) := Nat.cast_pos.mpr hm
  obtain ⟨j, hj⟩ := gridFloor (mul_nonneg hmR.le x.property.1)
    (mul_le_of_le_one_right hmR.le x.property.2)
  refine ⟨j, ?_⟩
  rw [div_sub' hmR.ne', abs_div, abs_of_pos hmR]
  exact div_le_div_of_nonneg_right hj hmR.le

theorem approx_diff (h : 2/3 < p) (h' : p < 1) (hm : 0 < m) {u : ℝ}
    (hu : |u| ≤ radius p) :
    ∃ i : Index m, |point p m i - u| ≤ radius p / m := by
  have hmR : 0 < (m : ℝ) := Nat.cast_pos.mpr hm
  have hr := (radius_facts h h').1
  have hn : |u / radius p| ≤ 1 := by
    rw [abs_div, abs_of_pos hr, div_le_one hr]
    exact hu
  obtain ⟨hl, hh⟩ := abs_le.mp hn
  have h0 : 0 ≤ 1 + u / radius p := neg_le_iff_add_nonneg'.mp hl
  have h2 : 1 + u / radius p ≤ 2 := by
    simpa only [one_add_one_eq_two] using add_le_add (le_refl (1 : ℝ)) hh
  have hmax : (m : ℝ) * (1 + u / radius p) ≤ ((2*m : ℕ) : ℝ) := by
    rw [Nat.cast_mul, Nat.cast_ofNat, mul_comm (2 : ℝ)]
    exact mul_le_mul_of_nonneg_left h2 hmR.le
  obtain ⟨i, hi⟩ := gridFloor (mul_nonneg hmR.le h0) hmax
  refine ⟨i, ?_⟩
  have he : point p m i - u =
      radius p * ((i.val : ℝ) - m * (1 + u / radius p)) / m := by
    rw [point, div_sub' hmR.ne', mul_add, mul_one, ← sub_sub,
      mul_sub (radius p) ((i.val : ℝ) - m), mul_left_comm (radius p) (m : ℝ),
      mul_div_cancel₀ _ hr.ne']
  rw [he, abs_div, abs_mul, abs_of_pos hr, abs_of_pos hmR]
  exact div_le_div_of_nonneg_right (mul_le_of_le_one_right hr.le hi) hmR.le

theorem coin_of_fin (hm : 0 < m) (j : Fin (m+1)) :
    ((j.val : ℝ) / m) ∈ Set.Icc (0 : ℝ) 1 := by
  have hmR : 0 < (m : ℝ) := Nat.cast_pos.mpr hm
  exact ⟨div_nonneg (Nat.cast_nonneg _) hmR.le,
    (div_le_one hmR).mpr (Nat.cast_le.mpr (Nat.le_of_lt_succ j.isLt))⟩

lemma tilt_add_abs (s d : ℝ) : s + |d| = max (s - d) (s + d) := by
  rw [abs_eq_max_neg, add_max, max_comm, sub_eq_add_neg]

lemma tilt_eq_max (u : Cost) (z : ℝ) :
    tilt u z = max (2 * u.1 - z) (2 * u.2 + z) := by
  rw [tilt, tilt_add_abs]
  congr 1 <;> ring

theorem tilt_high (u : Cost) : tilt u 0 = 2 * high u := by
  rw [tilt_eq_max, sub_zero, add_zero, high, mul_max_of_nonneg _ _ zero_le_two]

theorem tilt_stage (p x z : ℝ) (u v : Cost) :
    tilt (stage p x u v) z =
      max (u.1 + u.2 + x + |z - x - (2*p-1)*(u.1-u.2)|)
        (v.1 + v.2 + (1-x) + |z + (1-x) - (2*p-1)*(v.1-v.2)|) := by
  rw [tilt_eq_max]
  dsimp only [stage, forecast]
  rw [mul_max_of_nonneg _ _ zero_le_two, mul_max_of_nonneg _ _ zero_le_two,
    ← max_sub_sub_right, ← max_add_add_right, max_max_max_comm,
    tilt_add_abs, tilt_add_abs]
  congr 2 <;> ring

theorem tilt_stage_mono (h : 2/3 < p) (h' : p < 1) (x z : ℝ)
    {u v a b : Cost} (hu : u ≤ a) (hv : v ≤ b) :
    tilt (stage p x u v) z ≤ tilt (stage p x a b) z := by
  have hp : 0 ≤ p := le_trans (by norm_num) h.le
  have hq : 0 ≤ 1 - p := sub_nonneg.mpr h'.le
  have hf : Monotone (forecast p) := by
    intro c d hc
    exact ⟨add_le_add (mul_le_mul_of_nonneg_left hc.1 hp) (mul_le_mul_of_nonneg_left hc.2 hq),
      add_le_add (mul_le_mul_of_nonneg_left hc.1 hq) (mul_le_mul_of_nonneg_left hc.2 hp)⟩
  have hs : stage p x u v ≤ stage p x a b :=
    ⟨max_le_max (add_le_add (le_refl x) (hf hu).1) (hf hv).1,
      max_le_max (hf hu).2 (add_le_add (le_refl (1 - x)) (hf hv).2)⟩
  rw [tilt_eq_max, tilt_eq_max]
  exact max_le_max (sub_le_sub (mul_le_mul_of_nonneg_left hs.1 zero_le_two) le_rfl)
    (add_le_add (mul_le_mul_of_nonneg_left hs.2 zero_le_two) le_rfl)

theorem reply_extend (h : 2/3 < p) (h' : p < 1) (n m : ℕ) (σ τ : Policy) :
    ∃ υ : Policy, reply p (n+m) υ ≤ raiseBy (reply p n σ) (high (reply p m τ)) := by
  induction n generalizing σ with
  | zero =>
    refine ⟨τ, ?_⟩
    simp only [reply, raiseBy, zero_add, high]
    exact ⟨le_max_left _ _, le_max_right _ _⟩
  | succ n ih =>
    choose f hf using fun i j => ih (child σ i j)
    refine ⟨joinMove (σ []) f, ?_⟩
    rw [Nat.succ_add, reply_join]
    simp only [reply]
    exact stage_mono_raise h h' (σ [])
      (mix_mono_raise (σ []) (hf true true) (hf true false))
      (mix_mono_raise (σ []) (hf false true) (hf false false))

theorem reply_lower (h : 2/3 < p) (h' : p < 1) (n m : ℕ) (a : ℝ)
    (ha : ∀ τ : Policy, a ≤ (reply p m τ).1 ∧ a ≤ (reply p m τ).2) (σ : Policy) :
    reply p n σ ≤ raiseBy (reply p (n+m) σ) (-a) := by
  induction n generalizing σ with
  | zero =>
    simpa only [Nat.zero_add, reply, raiseBy, Prod.le_def, ← sub_eq_add_neg, sub_nonneg]
      using ha σ
  | succ n ih =>
    simp only [Nat.succ_add, reply]
    exact stage_mono_raise h h' (σ [])
      (mix_mono_raise (σ []) (ih (child σ true true)) (ih (child σ true false)))
      (mix_mono_raise (σ []) (ih (child σ false true)) (ih (child σ false false)))

noncomputable def infZeroPolicy : Policy := fun _ => ⟨0, le_rfl, zero_le_one⟩

theorem worst_bounds (h : 2/3 < p) (h' : p < 1) (n : ℕ) :
    0 ≤ worst p n ∧ worst p n ≤ n ∧
    ∀ σ : Policy, worst p n ≤ high (reply p n σ) := by
  let : Nonempty Policy := ⟨infZeroPolicy⟩
  have lo : ∀ σ : Policy, 0 ≤ high (reply p n σ) :=
    fun σ => le_max_of_le_left (reply_bounds h h' n σ).1
  have hb : BddBelow (Set.range fun σ : Policy => high (reply p n σ)) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨σ, rfl⟩
    exact lo σ
  have hw : ∀ σ : Policy, worst p n ≤ high (reply p n σ) := ciInf_le hb
  obtain ⟨_, hu, _, hv, _⟩ := reply_bounds h h' n infZeroPolicy
  exact ⟨le_ciInf lo, (hw infZeroPolicy).trans (max_le hu hv), hw⟩

theorem infReplyLower (h : 2/3 < p) (h' : p < 1) (n : ℕ) (σ : Policy) :
    worst p n - radius p ≤ (reply p n σ).1 ∧
    worst p n - radius p ≤ (reply p n σ).2 := by
  have hw := (worst_bounds h h' n).2.2 σ
  have hr := (radius_facts h h').1.le
  obtain ⟨h₁, h₂⟩ := abs_sub_le_iff.mp (reply_bounds h h' n σ).2.2.2.2
  constructor
  · exact sub_le_iff_le_add.mpr (hw.trans
      (max_le (le_add_of_nonneg_right hr) (sub_le_iff_le_add'.mp h₂)))
  · exact sub_le_iff_le_add.mpr (hw.trans
      (max_le (sub_le_iff_le_add'.mp h₁) (le_add_of_nonneg_right hr)))

theorem game_bounds (h : 2/3 < p) (h' : p < 1) (n : ℕ) :
    (worst p n - radius p) / n ≤ game p n ∧ game p n ≤ worst p n / n := by
  let : Nonempty Policy := ⟨infZeroPolicy⟩
  have lo : ∀ σ : Policy, worst p n - radius p ≤
      ((reply p n σ).1 + (reply p n σ).2) / 2 := by
    intro σ
    obtain ⟨hu, hv⟩ := infReplyLower h h' n σ
    exact (add_self_div_two _).symm.le.trans
      (div_le_div_of_nonneg_right (add_le_add hu hv) zero_le_two)
  unfold game
  refine ⟨div_le_div_of_nonneg_right (le_ciInf lo) (Nat.cast_nonneg n), ?_⟩
  unfold worst
  refine div_le_div_of_nonneg_right (ciInf_mono ?_ ?_) (Nat.cast_nonneg n)
  · refine ⟨worst p n - radius p, ?_⟩
    rintro _ ⟨σ, rfl⟩
    exact lo σ
  · intro σ
    unfold high
    exact (div_le_div_of_nonneg_right
      (add_le_add (le_max_left _ _) (le_max_right _ _)) zero_le_two).trans
      (add_self_div_two _).le

theorem infHighRaise {u v : Cost} {a : ℝ} (hu : u ≤ raiseBy v a) :
    high u ≤ high v + a := by
  unfold high
  rw [← max_add_add_right]
  exact max_le_max hu.1 hu.2

theorem worst_add (h : 2/3 < p) (h' : p < 1) (n m : ℕ) :
    worst p (n+m) ≤ worst p n + worst p m ∧
    worst p n + worst p m - radius p ≤ worst p (n+m) := by
  let : Nonempty Policy := ⟨infZeroPolicy⟩
  unfold worst
  constructor
  · apply sub_le_iff_le_add.mp
    apply le_ciInf
    intro σ
    rw [sub_le_iff_le_add, ← sub_le_iff_le_add']
    apply le_ciInf
    intro τ
    obtain ⟨υ, hυ⟩ := reply_extend h h' n m σ τ
    exact sub_le_iff_le_add'.mpr
      (((worst_bounds h h' (n+m)).2.2 υ).trans (infHighRaise hυ))
  · rw [add_sub_assoc]
    apply le_ciInf
    intro σ
    have hσ := reply_lower h h' n m _ (infReplyLower h h' m) σ
    exact le_add_neg_iff_add_le.mp
      (((worst_bounds h h' n).2.2 σ).trans (infHighRaise hσ))

theorem game_limit (h : 2/3 < p) (h' : p < 1) :
    ∃ v : ℝ, Tendsto (game p) atTop (𝓝 v) ∧
      ∀ n : ℕ, 0 < n → (worst p n - radius p) / n ≤ v ∧ v ≤ worst p n / n := by
  have hw : Subadditive (worst p) := fun i j => (worst_add h h' i j).1
  have hd : Subadditive (fun n => radius p - worst p n) := by
    intro i j
    linarith only [(worst_add h h' i j).2]
  have bw : BddBelow (Set.range fun n : ℕ => worst p n / n) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨n, rfl⟩
    exact div_nonneg (worst_bounds h h' n).1 (Nat.cast_nonneg n)
  have bd : BddBelow (Set.range fun n : ℕ => (radius p - worst p n) / n) := by
    refine ⟨-1, ?_⟩
    rintro _ ⟨n, rfl⟩
    cases n with
    | zero => simp
    | succ n =>
      rw [le_div_iff₀ (by positivity)]
      linarith only [(radius_facts h h').1, (worst_bounds h h' (n+1)).2.1]
  have upper := hw.tendsto_lim bw
  have lower : Tendsto (fun n : ℕ => (worst p n - radius p) / n) atTop (𝓝 hw.lim) := by
    simpa only [sub_div, sub_zero] using
      upper.sub (tendsto_const_div_atTop_nhds_zero_nat (radius p))
  have heq : hd.lim = -hw.lim := by
    apply tendsto_nhds_unique (hd.tendsto_lim bd)
    simpa only [← neg_div, neg_sub] using lower.neg
  refine ⟨hw.lim, ?_, ?_⟩
  · exact tendsto_of_tendsto_of_tendsto_of_le_of_le lower upper
      (fun n => (game_bounds h h' n).1) (fun n => (game_bounds h h' n).2)
  · intro n hn
    refine ⟨?_, hw.lim_le_div bw hn.ne'⟩
    simpa only [heq, ← neg_div, neg_sub, neg_neg] using neg_le_neg (hd.lim_le_div bd hn.ne')

lemma realize_mix (x : ℝ) (u : Cost) : mix x u u = u := by
  apply Prod.ext <;> simp only [mix] <;> ring

lemma realize_branch {ρ : ℝ} (hρ : |ρ| ≤ 1) (w c : ℝ) {u : Cost} {t r : ℝ}
    (hu : tilt u t ≤ r) :
    u.1 + u.2 + c + |w - ρ * (u.1 - u.2)| ≤ r + c + |w - ρ * t| := by
  have hd := abs_sub_le w (ρ * t) (ρ * (u.1 - u.2))
  rw [← mul_sub, abs_mul] at hd
  have ht := mul_le_of_le_one_left (abs_nonneg (t - (u.1 - u.2))) hρ
  unfold tilt at hu
  linarith only [hu, hd, ht]

theorem row_policy (h : 2/3 < p) (h' : p < 1) (hm : 0 < m) (n : ℕ) (z : ℝ) :
    ∃ σ : Policy, tilt (reply p n σ) z ≤ row p m n z := by
  induction n generalizing z with
  | zero =>
    refine ⟨fun _ => ⟨0, le_rfl, zero_le_one⟩, ?_⟩
    simp [reply, tilt, row]
  | succ n ih =>
    obtain ⟨a, _, ha⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
      (entry p z m (row p m n))
    obtain ⟨σ, hσ⟩ := ih (point p m a.2.1)
    obtain ⟨τ, hτ⟩ := ih (point p m a.2.2)
    let x : Coin := ⟨(a.1.val : ℝ) / m, coin_of_fin hm a.1⟩
    refine ⟨joinMove x (fun i _ => if i then σ else τ), ?_⟩
    obtain ⟨_, _, hlo, hhi, _⟩ := radius_facts h h'
    have hρ : |2*p-1| ≤ 1 := by rwa [abs_of_nonneg hlo]
    rw [row, ha, reply_join]
    simp only [↓reduceIte, Bool.false_eq_true, realize_mix, tilt_stage, entry]
    exact max_le_max (realize_branch hρ (z - x) x hσ)
      (realize_branch hρ (z + (1 - x)) (1 - x) hτ)

theorem round_err_succ (p : ℝ) (m n : ℕ) :
    err p m (n+1) = err p m n + 2 * (radius p / m) + 2 * (1 / (m : ℝ)) := by
  unfold err
  rw [Nat.cast_succ]
  ring

theorem round_abs {q r s t d a b : ℝ} (hq : 0 ≤ q) (hq' : q ≤ 1)
    (hr : |r - s| ≤ a) (ht : |t - d| ≤ b) :
    |r - q*t| ≤ |s - q*d| + a + b := by
  have hmul : |q*d - q*t| ≤ b := by
    rw [← mul_sub, abs_mul, abs_of_nonneg hq, abs_sub_comm d t]
    exact (mul_le_of_le_one_left (abs_nonneg _) hq').trans ht
  calc
    |r - q*t| ≤ |r - s| + |s - q*t| := abs_sub_le _ _ _
    _ ≤ a + (|s - q*d| + b) :=
      add_le_add hr ((abs_sub_le _ _ _).trans (add_le_add le_rfl hmul))
    _ = _ := by rw [← add_assoc, add_comm a]

theorem round_branch (hq : 0 ≤ 2*p-1) (hq' : 2*p-1 ≤ 1)
    {u : Cost} {t a b r s : ℝ}
    (hu : row p m n t ≤ tilt u t + err p m n)
    (ht : |t - (u.1 - u.2)| ≤ radius p / m)
    (ha : |a - b| ≤ 1 / (m : ℝ)) (hr : |r - s| ≤ 1 / (m : ℝ)) :
    row p m n t + a + |r - (2*p-1)*t| ≤
      u.1 + u.2 + b + |s - (2*p-1)*(u.1-u.2)| + err p m (n+1) := by
  have hab := (le_abs_self _).trans ha
  have habs := round_abs hq hq' hr ht
  unfold tilt at hu
  rw [round_err_succ]
  linarith only [hu, ht, hab, habs]

theorem round_choices (h : 2/3 < p) (h' : p < 1) (hm : 0 < m) (n : ℕ)
    (z : ℝ) (x : Coin) (σ τ : Policy)
    (hs : ∀ d : ℝ, row p m n d ≤ tilt (reply p n σ) d + err p m n)
    (ht : ∀ d : ℝ, row p m n d ≤ tilt (reply p n τ) d + err p m n) :
    row p m (n+1) z ≤ tilt (stage p x (reply p n σ) (reply p n τ)) z +
      err p m (n+1) := by
  obtain ⟨_, _, hq, hq', _⟩ := radius_facts h h'
  obtain ⟨j, hj⟩ := approx_coin hm x
  obtain ⟨i, hi⟩ := approx_diff h h' hm (reply_bounds h h' n σ).2.2.2.2
  obtain ⟨k, hk⟩ := approx_diff h h' hm (reply_bounds h h' n τ).2.2.2.2
  let y := (j.val : ℝ) / m
  have hsub (w : ℝ) : |(w - y) - (w - (x : ℝ))| ≤ 1 / (m : ℝ) := by
    rw [sub_sub_sub_cancel_left, abs_sub_comm]
    exact hj
  rw [row, tilt_stage, ← max_add_add_right]
  refine le_trans (Finset.inf'_le _ (Finset.mem_univ (j, i, k))) ?_
  dsimp only [entry]
  apply max_le_max
  · exact round_branch hq hq' (hs _) hi hj (hsub z)
  · refine round_branch hq hq' (ht _) hk (hsub 1) ?_
    rw [add_sub_add_left_eq_sub]
    exact hsub 1

lemma table_row_le_tilt (h : 2/3 < p) (h' : p < 1) (hm : 0 < m) (n : ℕ)
    (σ : Policy) (z : ℝ) :
    row p m n z ≤ tilt (reply p n σ) z + err p m n := by
  induction n generalizing σ z with
  | zero => simp [row, reply, tilt, err]
  | succ n ih =>
    obtain ⟨t, ht⟩ := reply_convex h h' n (σ []) (child σ true true) (child σ true false)
    obtain ⟨b, hb⟩ := reply_convex h h' n (σ []) (child σ false true) (child σ false false)
    rw [reply]
    exact (round_choices h h' hm n z (σ []) t b (ih t) (ih b)).trans
      (add_le_add (tilt_stage_mono h h' (σ []) z ht hb) le_rfl)

theorem row_sandwich (h : 2/3 < p) (h' : p < 1) (hm : 0 < m) (n : ℕ) :
    2 * worst p n ≤ row p m n 0 ∧ row p m n 0 ≤ 2 * worst p n + err p m n := by
  obtain ⟨σ, hσ⟩ := row_policy h h' hm n 0
  have h2 : (0 : ℝ) < 2 := by norm_num
  constructor
  · rw [tilt_high] at hσ
    exact (mul_le_mul_of_nonneg_left ((worst_bounds h h' n).2.2 σ) h2.le).trans hσ
  · have : Nonempty Policy := ⟨σ⟩
    rw [← sub_le_iff_le_add, ← div_le_iff₀' h2, worst]
    refine le_ciInf fun τ => ?_
    rw [div_le_iff₀' h2, sub_le_iff_le_add, ← tilt_high]
    exact table_row_le_tilt h h' hm n τ 0

theorem approx_limit (h : 2/3 < p) (h' : p < 1) :
    ∃ v : ℝ, Tendsto (game p) atTop (𝓝 v) ∧
      ∀ m : ℕ, 0 < m → approx p m - (2 * radius p + 1) / m ≤ v ∧ v ≤ approx p m := by
  obtain ⟨v, hv, bounds⟩ := game_limit h h'
  refine ⟨v, hv, ?_⟩
  intro m hm
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  obtain ⟨hl, hu⟩ := bounds m hm
  obtain ⟨hlo, hhi⟩ := row_sandwich h h' hm m
  rw [err, mul_div_cancel_left₀ _ hm'.ne'] at hhi
  rw [approx, div_mul_eq_div_div, ← sub_div]
  constructor
  · apply le_trans _ hl
    apply div_le_div_of_nonneg_right _ hm'.le
    linarith only [hhi]
  · apply le_trans hu
    apply div_le_div_of_nonneg_right _ hm'.le
    linarith only [hlo]

theorem series_value (h : 2/3 < p) (h' : p < 1) :
    Summable (fun k => |increment p k|) ∧
    Tendsto (game p) atTop (𝓝 (answer p)) ∧
    ∀ m : ℕ, 0 < m → approx p m - (2 * radius p + 1) / m ≤ answer p ∧
      answer p ≤ approx p m := by
  obtain ⟨v, hgame, hv⟩ := approx_limit h h'
  let e (k : ℕ) := approx p (2 ^ k) - v
  have he : Summable e := by
    have hb (k : ℕ) := hv (2 ^ k) (by positivity)
    have hg := summable_geometric_of_lt_one (r := 1 / 2) (by norm_num) (by norm_num)
    refine Summable.of_nonneg_of_le (fun k => sub_nonneg.mpr (hb k).2) (fun k => ?_)
      (hg.mul_left (2 * radius p + 1))
    simpa only [e, Nat.cast_pow, Nat.cast_ofNat, div_pow, one_pow, ← mul_div_assoc, mul_one]
      using sub_le_comm.mp (hb k).1
  have ht : Summable (fun k => e (k + 1)) := (summable_nat_add_iff 1).mpr he
  have hi : increment p = fun k => e (k + 1) - e k := by
    funext k
    simp only [increment, e, sub_sub_sub_cancel_right]
  constructor
  · rw [hi]
    exact (ht.sub he).abs
  · have ha : answer p = v := by
      rw [answer, hi, ht.tsum_sub he, he.tsum_eq_zero_add]
      rw [show e 0 = approx p 1 - v by simp only [e, pow_zero]]
      abel
    rw [ha]
    exact ⟨hgame, hv⟩


/-!
Finite certificates for the numerical evaluation at 3/4. An upper point
is a pair of forecast costs. A lower point is a prior before transition
and a lower bound on the relative value. In either certificate we allow
linear interpolation between two points.
-/

def onEdge (P : Set Cost) (u : Cost) : Prop :=
  ∃ a ∈ P, ∃ b ∈ P, ∃ t : Coin, u = mix t a b

noncomputable def evalAt (r : ℝ) (u : Cost) : ℝ := r * u.1 + (1-r) * u.2

noncomputable def prior (r : ℝ) : ℝ := (1 + 2*r) / 4

def UpperCert (P : Set Cost) (u : ℝ) : Prop :=
  ∀ c ∈ P, 0 ≤ c.1 ∧ 0 ≤ c.2 ∧
    ∃ (x : Coin) (t b : Cost), onEdge P t ∧ onEdge P b ∧
      forecast (3/4) (stage 1 x t b) ≤ raiseBy c u

def LowerCert (P : Set Cost) (l : ℝ) : Prop :=
  ∀ c ∈ P, c.1 ∈ Set.Icc (0 : ℝ) 1 ∧ c.2 ≤ 1 ∧
    ∃ t b : Cost, onEdge P t ∧ onEdge P b ∧
      (1 - prior c.1) * t.1 + prior c.1 * b.1 = prior c.1 ∧
      c.2 + l ≤ (1 - prior c.1) * t.1 + (1 - prior c.1) * t.2 + prior c.1 * b.2

lemma ustep_forecast_mono {v w : Cost} (h : v ≤ w) :
    forecast (3/4) v ≤ forecast (3/4) w := by
  have hp : (0 : ℝ) ≤ 3/4 := by norm_num
  have hq : (0 : ℝ) ≤ 1 - 3/4 := by norm_num
  exact ⟨add_le_add (mul_le_mul_of_nonneg_left h.1 hp) (mul_le_mul_of_nonneg_left h.2 hq),
    add_le_add (mul_le_mul_of_nonneg_left h.1 hq) (mul_le_mul_of_nonneg_left h.2 hp)⟩

lemma ustep_forecast_mix (p x : ℝ) (v w : Cost) :
    forecast p (mix x v w) = mix x (forecast p v) (forecast p w) := by
  apply Prod.ext <;> simp only [forecast, mix] <;> ring

lemma ustep_forecast_raise (p : ℝ) (v : Cost) (d : ℝ) :
    forecast p (raiseBy v d) = raiseBy (forecast p v) d := by
  apply Prod.ext <;> simp only [forecast, raiseBy] <;> ring

lemma ustep_mix_self (x : ℝ) (v : Cost) : mix x v v = v := by
  apply Prod.ext <;> simp only [mix] <;> ring

lemma ustep_edge {P : Set Cost} {d : ℝ}
    (ih : ∀ a ∈ P, ∃ σ : Policy, forecast (3/4) (reply (3/4) n σ) ≤ raiseBy a d)
    {c : Cost} (hc : onEdge P c) :
    ∃ σ : Policy, forecast (3/4) (reply (3/4) n σ) ≤ raiseBy c d := by
  obtain ⟨a, ha, b, hb, x, rfl⟩ := hc
  obtain ⟨σ, hσ⟩ := ih a ha
  obtain ⟨τ, hτ⟩ := ih b hb
  obtain ⟨υ, hυ⟩ := reply_convex (p := 3/4) (by norm_num) (by norm_num) n x σ τ
  refine ⟨υ, (ustep_forecast_mono hυ).trans ?_⟩
  rw [ustep_forecast_mix]
  exact mix_mono_raise x hσ hτ

lemma ustep_stage_le (x : ℝ) {v w t b : Cost} {d : ℝ}
    (ht : forecast p v ≤ raiseBy t d) (hb : forecast p w ≤ raiseBy b d) :
    stage p x v w ≤ raiseBy (stage 1 x t b) d := by
  have h1 (a : Cost) : forecast 1 a = a := by simp [forecast]
  simp only [stage, h1, raiseBy, ← max_add_add_right, add_assoc]
  exact ⟨max_le_max (add_le_add le_rfl ht.1) hb.1,
    max_le_max ht.2 (add_le_add le_rfl hb.2)⟩

theorem upper_induction {P : Set Cost} {u : ℝ} (h : UpperCert P u) (n : ℕ) :
    ∀ c ∈ P, ∃ σ : Policy,
      forecast (3/4) (reply (3/4) n σ) ≤ raiseBy c (n * u) := by
  induction n with
  | zero =>
    intro c hc
    obtain ⟨h₁, h₂, x, _⟩ := h c hc
    refine ⟨fun _ => x, ?_⟩
    simp [reply, forecast, raiseBy]
    exact ⟨h₁, h₂⟩
  | succ n ih =>
    intro c hc
    obtain ⟨_, _, x, t, b, ht, hb, hstep⟩ := h c hc
    obtain ⟨σ, hσ⟩ := ustep_edge ih ht
    obtain ⟨τ, hτ⟩ := ustep_edge ih hb
    refine ⟨joinMove x (fun i _ => if i then σ else τ), ?_⟩
    rw [reply_join, ustep_mix_self, ustep_mix_self]
    refine (ustep_forecast_mono (ustep_stage_le x hσ hτ)).trans ?_
    rw [ustep_forecast_raise, Nat.cast_succ, add_comm (n : ℝ) 1, add_mul, one_mul]
    simp only [raiseBy, ← add_assoc]
    exact ⟨add_le_add hstep.1 le_rfl, add_le_add hstep.2 le_rfl⟩

theorem lower_stage {q a b : ℝ} (hq : q ∈ Set.Icc (0 : ℝ) 1)
    (ha : a ∈ Set.Icc (0 : ℝ) 1) (hb : b ∈ Set.Icc (0 : ℝ) 1)
    (h : (1-q)*a + q*b = q) (x : ℝ) (u v : Cost) :
    (1-q)*a + (1-q)*evalAt a (forecast (3/4) u) +
      q*evalAt b (forecast (3/4) v) ≤ evalAt q (stage (3/4) x u v) := by
  let t := forecast (3/4) u
  let d := forecast (3/4) v
  let s := stage (3/4) x u v
  have ht₁ : x + t.1 ≤ s.1 := le_max_left _ d.1
  have hd₁ : d.1 ≤ s.1 := le_max_right (x + t.1) _
  have ht₂ : t.2 ≤ s.2 := le_max_left _ (1 - x + d.2)
  have hd₂ : 1 - x + d.2 ≤ s.2 := le_max_right t.2 _
  have ht := add_le_add (mul_le_mul_of_nonneg_left ht₁ ha.1)
    (mul_le_mul_of_nonneg_left ht₂ (sub_nonneg.mpr ha.2))
  have hd := add_le_add (mul_le_mul_of_nonneg_left hd₁ hb.1)
    (mul_le_mul_of_nonneg_left hd₂ (sub_nonneg.mpr hb.2))
  change (1-q)*a + (1-q)*evalAt a t + q*evalAt b d ≤ evalAt q s
  unfold evalAt
  linear_combination mul_le_mul_of_nonneg_left ht (sub_nonneg.mpr hq.2) +
    mul_le_mul_of_nonneg_left hd hq.1 + (1 - x + s.1 - s.2) * h

lemma lstep_weighted (x : Coin) {a b c d : ℝ} (ha : a ≤ c) (hb : b ≤ d) :
    (x : ℝ) * a + (1 - x) * b ≤ (x : ℝ) * c + (1 - x) * d :=
  add_le_add (mul_le_mul_of_nonneg_left ha x.property.1)
    (mul_le_mul_of_nonneg_left hb (sub_nonneg.mpr x.property.2))

lemma lstep_edge {P : Set Cost} {l : ℝ} (h : LowerCert P l)
    {t : Cost} (ht : onEdge P t) :
    t.1 ∈ Set.Icc (0 : ℝ) 1 ∧
    ∀ (u : Cost) (d : ℝ), (∀ c ∈ P, c.2 + d - 1 ≤ evalAt c.1 u) →
      t.2 + d - 1 ≤ evalAt t.1 u := by
  obtain ⟨a, ha, b, hb, x, rfl⟩ := ht
  have ha' := (h a ha).1
  have hb' := (h b hb).1
  constructor
  · simp only [mix, Set.mem_Icc]
    constructor
    · simpa using lstep_weighted x ha'.1 hb'.1
    · exact (lstep_weighted x ha'.2 hb'.2).trans_eq (by ring)
  · intro u d hu
    have hx := lstep_weighted x (hu a ha) (hu b hb)
    simp only [mix, evalAt] at hx ⊢
    linear_combination hx

lemma lstep_forecast (r : ℝ) (u : Cost) :
    evalAt r (forecast (3/4) u) = evalAt (prior r) u := by
  simp only [evalAt, forecast, prior]
  ring

lemma lstep_mix (x : Coin) {r d : ℝ} {u v : Cost}
    (hu : d ≤ evalAt r (forecast (3/4) u)) (hv : d ≤ evalAt r (forecast (3/4) v)) :
    d ≤ evalAt r (forecast (3/4) (mix x u v)) := by
  rw [lstep_forecast] at hu hv ⊢
  have hx := lstep_weighted x hu hv
  simp only [mix, evalAt] at hx ⊢
  linear_combination hx

theorem lower_induction {P : Set Cost} {l : ℝ} (h : LowerCert P l) (n : ℕ) :
    ∀ c ∈ P, ∀ σ : Policy, c.2 + n * l - 1 ≤
      evalAt c.1 (forecast (3/4) (reply (3/4) n σ)) := by
  induction n with
  | zero =>
    intro c hc σ
    simpa [reply, forecast, evalAt] using sub_nonpos.mpr (h c hc).2.1
  | succ n ih =>
    intro c hc σ
    obtain ⟨hc', _, t, b, ht, hb, hprob, hl⟩ := h c hc
    have hq : prior c.1 ∈ Set.Icc (0 : ℝ) 1 := by
      unfold prior
      constructor <;> linarith only [hc'.1, hc'.2]
    let cont := fun i => mix (σ []) (reply (3/4) n (child σ i true))
      (reply (3/4) n (child σ i false))
    have hcont (a : Cost) (ha : onEdge P a) (i : Bool) :
        a.1 ∈ Set.Icc (0 : ℝ) 1 ∧
        a.2 + n * l - 1 ≤ evalAt a.1 (forecast (3/4) (cont i)) := by
      obtain ⟨ha', he⟩ := lstep_edge h ha
      refine ⟨ha', lstep_mix (σ []) ?_ ?_⟩
      · exact he _ _ (fun z hz => ih z hz (child σ i true))
      · exact he _ _ (fun z hz => ih z hz (child σ i false))
    obtain ⟨ht', htop⟩ := hcont t ht true
    obtain ⟨hb', hbot⟩ := hcont b hb false
    rw [lstep_forecast]
    refine le_trans ?_ (lower_stage hq ht' hb' hprob (σ []) (cont true) (cont false))
    rw [Nat.cast_succ]
    have hsum := lstep_weighted ⟨_, hq⟩ hbot htop
    linear_combination hl + hsum

lemma ubound_average {v c : Cost} {a : ℝ}
    (h : forecast (3/4) v ≤ raiseBy c a) :
    (v.1 + v.2) / 2 ≤ a + evalAt (1/2) c := by
  have hs := add_le_add h.1 h.2
  simp only [forecast, raiseBy] at hs
  unfold evalAt
  linarith only [hs]

theorem upper_value {P : Set Cost} {u : ℝ} (h : UpperCert P u) (hne : P.Nonempty) :
    answer (3/4) ≤ u := by
  obtain ⟨c, hc⟩ := hne
  have hp : (2 : ℝ) / 3 < 3 / 4 := by norm_num
  have hp' : (3 : ℝ) / 4 < 1 := by norm_num
  have hlim : Tendsto (fun n : ℕ => u + evalAt (1/2) c / n) atTop (𝓝 u) := by
    simpa only [add_zero] using (tendsto_const_nhds (x := u)).add
      (tendsto_const_div_atTop_nhds_zero_nat (evalAt (1/2) c))
  refine le_of_tendsto_of_tendsto (series_value hp hp').2.1 hlim ?_
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  obtain ⟨σ, hσ⟩ := upper_induction h n c hc
  unfold game
  apply (div_le_iff₀ hn').2
  rw [add_mul, div_mul_cancel₀ _ hn'.ne', mul_comm u]
  refine (ciInf_le ?_ σ).trans (ubound_average hσ)
  refine ⟨0, ?_⟩
  rintro _ ⟨τ, rfl⟩
  have hτ := reply_bounds hp hp' n τ
  exact div_nonneg (add_nonneg hτ.1 hτ.2.2.1) (by norm_num)

theorem lbound_eval_forecast {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1) (u : Cost) :
    evalAt r (forecast (3/4) u) ≤ high u := by
  have hp : (0 : ℝ) ≤ 3/4 := by norm_num
  have hq : (0 : ℝ) ≤ 1 - 3/4 := by norm_num
  have hsum (a : ℝ) : a + (1 - a) = 1 := by rw [add_comm, sub_add_cancel]
  have ht : (forecast (3/4) u).1 ≤ high u :=
    Convex.combo_le_max u.1 u.2 hp hq (hsum _)
  have hb : (forecast (3/4) u).2 ≤ high u :=
    Convex.combo_le_max u.1 u.2 hq hp (sub_add_cancel _ _)
  exact (Convex.combo_le_max (forecast (3/4) u).1 (forecast (3/4) u).2
    hr.1 (sub_nonneg.mpr hr.2) (hsum r)).trans (max_le ht hb)

theorem lower_value {P : Set Cost} {l : ℝ} (h : LowerCert P l) (hne : P.Nonempty) :
    l ≤ answer (3/4) := by
  obtain ⟨c, hc⟩ := hne
  have hp : (2/3 : ℝ) < 3/4 := by norm_num
  have hp' : (3/4 : ℝ) < 1 := by norm_num
  have hw (n : ℕ) : c.2 + n * l - 1 ≤ worst (3/4) n := by
    have : Nonempty Policy := ⟨fun _ => ⟨0, le_rfl, zero_le_one⟩⟩
    exact le_ciInf fun σ =>
      (lower_induction h n c hc σ).trans (lbound_eval_forecast (h c hc).1 _)
  have hlim : Tendsto (fun n : ℕ => l + (c.2 - 1 - radius (3/4)) / n) atTop (𝓝 l) := by
    simpa only [add_zero] using (tendsto_const_nhds (x := l)).add
      (tendsto_const_div_atTop_nhds_zero_nat (c.2 - 1 - radius (3/4)))
  refine le_of_tendsto_of_tendsto hlim (series_value hp hp').2.1 ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  calc
    l + (c.2 - 1 - radius (3/4)) / n =
        (c.2 + n * l - 1 - radius (3/4)) / n := by
      rw [eq_div_iff hn'.ne', add_mul, div_mul_cancel₀ _ hn'.ne']
      ring
    _ ≤ (worst (3/4) n - radius (3/4)) / n :=
      div_le_div_of_nonneg_right (sub_le_sub (hw n) le_rfl) hn'.le
    _ ≤ game (3/4) n := (game_bounds hp hp' n).1


/-- All entries use one positive integer scale, including both ends of
the certified interval. Every test uses arithmetic on natural numbers. -/
abbrev PointN := ℕ × ℕ
noncomputable def decodePt (S : ℕ) (a : PointN) : Cost :=
  ((a.1 : ℝ) / S, (a.2 : ℝ) / S)

def uMix (S w : ℕ) (a b : PointN) : PointN :=
  (w * a.1 + (S-w) * b.1, w * a.2 + (S-w) * b.2)

def upCheck (S U : ℕ) (c a b d e : PointN) (w y h : ℕ) : Bool :=
  let t := uMix S w a b
  let v := uMix S y d e
  let r := max (h*S + t.1) v.1
  let s := max t.2 ((S-h)*S + v.2)
  decide (w ≤ S ∧ y ≤ S ∧ h ≤ S ∧
    3*r + s ≤ 4*S*(c.1 + U) ∧ r + 3*s ≤ 4*S*(c.2 + U))

def bracketN (S t X : ℕ) (a b : PointN) : Bool :=
  decide (a.1 < b.1 ∧ t*a.1 ≤ S*X ∧ S*X ≤ t*b.1)

def floorN (S t X : ℕ) (a b : PointN) : ℕ :=
  ((t*b.1 - S*X)*a.2 + (S*X - t*a.1)*b.2) / ((b.1-a.1)*S)

def loCheck (S L : ℕ) (c a b d e : PointN) (X : ℕ) : Bool :=
  let s := S + 2*c.1
  let t := 4*S - s
  decide (c.1 ≤ S ∧ c.2 ≤ S ∧ X ≤ s ∧
    bracketN S t X a b = true ∧ bracketN S s (s-X) d e = true ∧
    4*(c.2 + L) ≤ X + floorN S t X a b + floorN S s (s-X) d e)

abbrev UpRow := PointN × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ
abbrev LoRow := PointN × ℕ × ℕ × ℕ × ℕ × ℕ

def rowPt {α : Type} (rows : List (PointN × α)) (i : ℕ) : PointN :=
  ((rows[i]?).map Prod.fst).getD (0,0)

def testUp (S U : ℕ) (rows : List UpRow) (r : UpRow) : Bool :=
  let (c,i,j,w,k,l,y,h) := r
  let pt := rowPt rows
  decide (i < rows.length ∧ j < rows.length ∧ k < rows.length ∧ l < rows.length) &&
    upCheck S U c (pt i) (pt j) (pt k) (pt l) w y h

def testLo (S L : ℕ) (rows : List LoRow) (r : LoRow) : Bool :=
  let (c,i,j,k,l,X) := r
  let pt := rowPt rows
  decide (i < rows.length ∧ j < rows.length ∧ k < rows.length ∧ l < rows.length) &&
    loCheck S L c (pt i) (pt j) (pt k) (pt l) X

def cloud {α : Type} (S : ℕ) (rows : List (PointN × α)) : Set Cost :=
  {c | ∃ r ∈ rows, c = decodePt S r.1}

theorem uMix_sound {S w : ℕ} (hS : 0 < S) (hw : w ≤ S)
    {P : Set Cost} {a b : PointN} (ha : decodePt S a ∈ P) (hb : decodePt S b ∈ P) :
    onEdge P (decodePt (S*S) (uMix S w a b)) := by
  have hS' : 0 < (S : ℝ) := Nat.cast_pos.mpr hS
  have hcoin : (w : ℝ) / S ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨div_nonneg (Nat.cast_nonneg _) hS'.le, (div_le_one hS').mpr (Nat.cast_le.mpr hw)⟩
  refine ⟨_, ha, _, hb, ⟨_, hcoin⟩, ?_⟩
  apply Prod.ext <;>
    simp only [decodePt, uMix, mix, Nat.cast_add, Nat.cast_mul, Nat.cast_sub hw] <;>
    field_simp

theorem usound_stage {S h : ℕ} (hS : 0 < S) (hh : h ≤ S) (t v : PointN) :
    stage 1 ((h : ℝ) / S) (decodePt (S*S) t) (decodePt (S*S) v) =
      decodePt (S*S) (max (h*S + t.1) v.1, max t.2 ((S-h)*S + v.2)) := by
  have hSr : 0 < (S : ℝ) := by exact_mod_cast hS
  have hSS : 0 ≤ (S : ℝ) * S := by positivity
  have ht : (h : ℝ) / S + t.1 / ((S : ℝ) * S) =
      ((h : ℝ) * S + t.1) / ((S : ℝ) * S) := by
    field_simp
  have hv : 1 - (h : ℝ) / S + v.2 / ((S : ℝ) * S) =
      (((S : ℝ) - h) * S + v.2) / ((S : ℝ) * S) := by
    field_simp
  simp only [stage, forecast, decodePt, one_mul, sub_self, zero_mul, add_zero, zero_add,
    Nat.cast_max, Nat.cast_add, Nat.cast_mul, Nat.cast_sub hh, ht, hv, max_div_div_right hSS]

theorem usound_forecast {S U r s : ℕ} {c : PointN} (hS : 0 < S)
    (hr : 3*r + s ≤ 4*S*(c.1 + U)) (hs : r + 3*s ≤ 4*S*(c.2 + U)) :
    forecast (3/4) (decodePt (S*S) (r,s)) ≤ raiseBy (decodePt S c) ((U : ℝ) / S) := by
  have hSr : 0 < (S : ℝ) := by exact_mod_cast hS
  have h₁ : 3 * (r : ℝ) + s ≤ 4 * S * ((c.1 : ℝ) + U) := by exact_mod_cast hr
  have h₂ : (r : ℝ) + 3 * s ≤ 4 * S * ((c.2 : ℝ) + U) := by exact_mod_cast hs
  constructor <;> simp only [forecast, decodePt, raiseBy, Nat.cast_mul] <;> field_simp
  · linarith only [h₁]
  · linarith only [h₂]

theorem upper_row {S U : ℕ} (hS : 0 < S)
    {P : Set Cost} {c a b d e : PointN} {w y h : ℕ}
    (ha : decodePt S a ∈ P) (hb : decodePt S b ∈ P)
    (hd : decodePt S d ∈ P) (he : decodePt S e ∈ P)
    (ok : upCheck S U c a b d e w y h = true) :
    0 ≤ (decodePt S c).1 ∧ 0 ≤ (decodePt S c).2 ∧
    ∃ (x : Coin) (t v : Cost), onEdge P t ∧ onEdge P v ∧
      forecast (3/4) (stage 1 x t v) ≤ raiseBy (decodePt S c) ((U : ℝ) / S) := by
  simp only [upCheck, decide_eq_true_eq] at ok
  obtain ⟨hw, hy, hh, hr, hs⟩ := ok
  have hSr : 0 < (S : ℝ) := by exact_mod_cast hS
  have hx : (h : ℝ) / S ≤ 1 := (div_le_one hSr).2 (by exact_mod_cast hh)
  refine ⟨?_, ?_, ⟨(h : ℝ) / S, by positivity, hx⟩, _, _,
    uMix_sound hS hw ha hb, uMix_sound hS hy hd he, ?_⟩
  · unfold decodePt
    positivity
  · unfold decodePt
    positivity
  · rw [usound_stage hS hh]
    exact usound_forecast hS hr hs

lemma lseg_floor (n d : ℕ) (hd : 0 < d) :
    ((n / d : ℕ) : ℝ) ≤ (n : ℝ) / d := by
  apply (le_div_iff₀ (show (0 : ℝ) < d by exact_mod_cast hd)).mpr
  exact_mod_cast Nat.div_mul_le_self n d

lemma lseg_coord {t d s : ℝ} (ht : 0 < t) (hd : 0 < d) (hs : 0 < s)
    (u v x y : ℝ) :
    t * (u / (t * d) * (x / s) + v / (t * d) * (y / s)) =
      (u * x + v * y) / (d * s) := by
  field_simp

theorem bracket_sound {S t X : ℕ} (hS : 0 < S) (ht : 0 < t)
    {P : Set Cost} {a b : PointN} (ha : decodePt S a ∈ P) (hb : decodePt S b ∈ P)
    (ok : bracketN S t X a b = true) :
    ∃ v : Cost, onEdge P v ∧ (t : ℝ) * v.1 = X ∧
      (floorN S t X a b : ℝ) ≤ (t : ℝ) * v.2 := by
  unfold bracketN at ok
  obtain ⟨hab, hlo, hhi⟩ := of_decide_eq_true ok
  have hs : (0 : ℝ) < S := by exact_mod_cast hS
  have ht' : (0 : ℝ) < t := by exact_mod_cast ht
  have hd : (0 : ℝ) < (b.1 : ℝ) - a.1 := sub_pos.mpr (by exact_mod_cast hab)
  have hl : (t : ℝ) * a.1 ≤ (S : ℝ) * X := by exact_mod_cast hlo
  have hh : (S : ℝ) * X ≤ (t : ℝ) * b.1 := by exact_mod_cast hhi
  have hden := mul_pos ht' hd
  let w := ((t : ℝ) * b.1 - (S : ℝ) * X) / (t * ((b.1 : ℝ) - a.1))
  have hw : w ∈ Set.Icc (0 : ℝ) 1 := by
    refine ⟨div_nonneg (sub_nonneg.mpr hh) hden.le, (div_le_one hden).mpr ?_⟩
    rw [mul_sub]
    exact sub_le_sub_left hl _
  have hw' : 1 - w = ((S : ℝ) * X - (t : ℝ) * a.1) / (t * ((b.1 : ℝ) - a.1)) := by
    unfold w
    rw [sub_eq_iff_eq_add, ← add_div, eq_div_iff hden.ne']
    ring
  refine ⟨mix w (decodePt S a) (decodePt S b),
    ⟨decodePt S a, ha, decodePt S b, hb, ⟨w, hw⟩, rfl⟩, ?_, ?_⟩
  · simp only [mix, decodePt, hw', w]
    rw [lseg_coord ht' hd hs, div_eq_iff (mul_pos hd hs).ne']
    ring
  · unfold floorN
    refine (lseg_floor _ _ (Nat.mul_pos (Nat.sub_pos_of_lt hab) hS)).trans_eq ?_
    simp only [mix, decodePt, hw', w, Nat.cast_add, Nat.cast_mul,
      Nat.cast_sub hhi, Nat.cast_sub hlo, Nat.cast_sub hab.le]
    exact (lseg_coord ht' hd hs _ _ _ _).symm

theorem lower_row {S L : ℕ} (hS : 0 < S)
    {P : Set Cost} {c a b d e : PointN} {X : ℕ}
    (ha : decodePt S a ∈ P) (hb : decodePt S b ∈ P)
    (hd : decodePt S d ∈ P) (he : decodePt S e ∈ P)
    (ok : loCheck S L c a b d e X = true) :
    (decodePt S c).1 ∈ Set.Icc (0 : ℝ) 1 ∧ (decodePt S c).2 ≤ 1 ∧
    ∃ v w : Cost, onEdge P v ∧ onEdge P w ∧
      (1 - prior (decodePt S c).1) * v.1 + prior (decodePt S c).1 * w.1 =
        prior (decodePt S c).1 ∧
      (decodePt S c).2 + (L : ℝ)/S ≤
        (1 - prior (decodePt S c).1) * v.1 + (1 - prior (decodePt S c).1) * v.2 +
          prior (decodePt S c).1 * w.2 := by
  let s := S + 2 * c.1
  let t := 4 * S - s
  unfold loCheck at ok
  obtain ⟨hc₁, hc₂, hX, hab, hde, hlo⟩ := of_decide_eq_true ok
  have hs : 0 < s := by omega
  have hlt : s < 4 * S := by omega
  have ht : 0 < t := Nat.sub_pos_of_lt hlt
  obtain ⟨v, hv, hv₁, hv₂⟩ := bracket_sound hS ht ha hb hab
  obtain ⟨w, hw, hw₁, hw₂⟩ := bracket_sound (X := s - X) hS hs hd he hde
  have hS' : 0 < (S : ℝ) := by exact_mod_cast hS
  have hp : prior (decodePt S c).1 = (s : ℝ) / (4 * S) := by
    simp only [prior, decodePt, s, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
    field_simp
  have hq : 1 - prior (decodePt S c).1 = (t : ℝ) / (4 * S) := by
    unfold t
    rw [hp, Nat.cast_sub hlt.le, Nat.cast_mul, Nat.cast_ofNat, sub_div,
      div_self (by positivity : (4 : ℝ) * S ≠ 0)]
  refine ⟨⟨?_, ?_⟩, ?_, v, w, hv, hw, ?_, ?_⟩
  · change 0 ≤ (c.1 : ℝ) / S
    positivity
  · exact (div_le_one hS').2 (by exact_mod_cast hc₁)
  · exact (div_le_one hS').2 (by exact_mod_cast hc₂)
  · rw [hq, hp, div_mul_eq_mul_div, div_mul_eq_mul_div, hv₁, hw₁,
      ← add_div, ← Nat.cast_add, Nat.add_sub_of_le hX]
  · have hbound : 4 * ((c.2 : ℝ) + L) ≤
        (X : ℝ) + floorN S t X a b + floorN S s (s - X) d e := by
      exact_mod_cast hlo
    rw [hq, hp]
    simp only [decodePt, div_mul_eq_mul_div, ← add_div, hv₁]
    field_simp
    rw [mul_comm 4] at hbound
    exact hbound.trans (add_le_add (add_le_add le_rfl hv₂) hw₂)

lemma checked_cloud_nonempty {α : Type} (S : ℕ) {rows : List (PointN × α)}
    (hne : rows ≠ []) : (cloud S rows).Nonempty :=
  ⟨decodePt S (rows.head hne).1, rows.head hne, List.head_mem hne, rfl⟩

lemma checked_row_mem {α : Type} (S : ℕ) {rows : List (PointN × α)}
    {i : ℕ} (hi : i < rows.length) : decodePt S (rowPt rows i) ∈ cloud S rows := by
  refine ⟨rows[i], List.getElem_mem hi, ?_⟩
  rw [rowPt, List.getElem?_eq_getElem hi]
  rfl

theorem checked_up {S U : ℕ} (hS : 0 < S) (rows : List UpRow)
    (hne : rows ≠ []) (hok : rows.all (testUp S U rows) = true) :
    (cloud S rows).Nonempty ∧ UpperCert (cloud S rows) ((U : ℝ) / S) := by
  refine ⟨checked_cloud_nonempty S hne, ?_⟩
  rintro z ⟨⟨c, i, j, w, k, l, y, h⟩, hr, rfl⟩
  have ht := List.all_eq_true.mp hok _ hr
  simp only [testUp, Bool.and_eq_true, decide_eq_true_eq] at ht
  obtain ⟨⟨hi, hj, hk, hl⟩, ok⟩ := ht
  exact upper_row hS (checked_row_mem S hi) (checked_row_mem S hj)
    (checked_row_mem S hk) (checked_row_mem S hl) ok

theorem checked_lo {S L : ℕ} (hS : 0 < S) (rows : List LoRow)
    (hne : rows ≠ []) (hok : rows.all (testLo S L rows) = true) :
    (cloud S rows).Nonempty ∧ LowerCert (cloud S rows) ((L : ℝ) / S) := by
  refine ⟨checked_cloud_nonempty S hne, ?_⟩
  rintro z ⟨⟨c, i, j, k, l, X⟩, hr, rfl⟩
  have ht := List.all_eq_true.mp hok _ hr
  simp only [testLo, Bool.and_eq_true, decide_eq_true_eq] at ht
  obtain ⟨⟨hi, hj, hk, hl⟩, ok⟩ := ht
  exact lower_row hS (checked_row_mem S hi) (checked_row_mem S hj)
    (checked_row_mem S hk) (checked_row_mem S hl) ok

def pointsLo : List LoRow :=
  [((0, 0), 81, 82, 0, 1, 1000000000000000),
   ((742059494719, 398824862776), 82, 83, 0, 1, 1001484118989438),
   ((2478703384616, 1330242180783), 82, 83, 0, 1, 1004957406769232),
   ((8512355221863, 4543776127289), 84, 85, 0, 1, 1017024710443726),
   ((10909537132130, 5810966745258), 84, 85, 0, 1, 1021819074264260),
   ((11952833775465, 6359608616232), 86, 87, 0, 1, 1023905667550930),
   ((15578705747729, 8261477542166), 87, 88, 0, 1, 1031157411495458),
   ((16237887064978, 8605231231296), 87, 88, 0, 1, 1032475774129956),
   ((19723067543591, 10417300872332), 89, 90, 0, 1, 1039446135087182),
   ((23535991481671, 12388859867188), 91, 92, 0, 1, 1047071982963342),
   ((26818664856616, 14078874249061), 92, 93, 0, 1, 1053637329713232),
   ((30216231808111, 15819930620060), 93, 94, 0, 1, 1060432463616222),
   ((31417307184404, 16432776068936), 94, 95, 0, 1, 1062834614368808),
   ((39224624241445, 20392325937890), 96, 97, 0, 1, 1078449248482890),
   ((40804412436825, 21188652222187), 96, 97, 0, 1, 1081608824873650),
   ((48733454983161, 25156091216287), 99, 100, 0, 1, 1097466909966322),
   ((49278039316071, 25426133045490), 100, 101, 0, 1, 1098556078632142),
   ((58068499590132, 29754441139240), 103, 104, 0, 1, 1116136999180264),
   ((59848369122138, 30625001964922), 104, 105, 0, 1, 1119696738244276),
   ((63429151616704, 32371928607993), 105, 106, 0, 1, 1126858303233408),
   ((67524383455679, 34359069047818), 108, 109, 0, 1, 1135048766911358),
   ((72024889515954, 36533503378064), 108, 109, 0, 1, 1144049779031908),
   ((73192916548204, 37096490079889), 109, 110, 0, 1, 1146385833096408),
   ((77840187496903, 39327424487373), 111, 112, 0, 1, 1155680374993806),
   ((78432179237521, 39610703980683), 111, 112, 0, 1, 1156864358475042),
   ((85152961041855, 42807252842457), 114, 115, 0, 1, 1170305922083710),
   ((86848244390716, 43609351926752), 115, 116, 0, 1, 1173696488781432),
   ((90820916407492, 45483522306944), 115, 116, 0, 1, 1181641832814984),
   ((100988501270894, 50237789301296), 119, 120, 0, 1, 1201977002541788),
   ((103525407031988, 51414219963900), 120, 121, 0, 1, 1207050814063976),
   ((105570161706908, 52357998270910), 121, 122, 0, 1, 1211140323413816),
   ((110018282948212, 54406882815498), 122, 123, 0, 1, 1220036565896424),
   ((111304267438751, 54996323123250), 124, 125, 0, 1, 1222608534877502),
   ((111688669624280, 55172123893823), 124, 125, 0, 1, 1223377339248560),
   ((111800938071802, 55223412397806), 126, 127, 0, 1, 1223601876143604),
   ((111932980814367, 55283665110797), 127, 128, 0, 1, 1223865961628734),
   ((112140618486356, 55378302315678), 129, 130, 0, 1, 1224281236972712),
   ((112850960859628, 55701542850300), 130, 131, 0, 1, 1225701921719256),
   ((115220622092902, 56776291336779), 130, 131, 0, 1, 1230441244185804),
   ((123338031217000, 60430836167211), 133, 134, 0, 1, 1246676062434000),
   ((127028900232936, 62087334487794), 134, 135, 0, 1, 1254057800465872),
   ((131573097748779, 64112138111760), 135, 136, 0, 1, 1263146195497558),
   ((137303720047610, 66650860784537), 137, 138, 0, 1, 1274607440095220),
   ((142285864132441, 68841797661104), 140, 141, 0, 1, 1284571728264882),
   ((145864101760728, 70408992390256), 141, 142, 0, 1, 1291728203521456),
   ((149405819671726, 71954854624986), 143, 144, 0, 1, 1298811639343452),
   ((156212725242812, 74905206449483), 145, 146, 0, 1, 1312425450485624),
   ((159090701510938, 76146578470549), 146, 147, 0, 1, 1318181403021876),
   ((166441283107186, 79296085135380), 149, 150, 0, 1, 1332882566214372),
   ((170345666841455, 80958233308027), 150, 151, 0, 1, 1340691333682910),
   ((171325393993020, 81372668755910), 152, 153, 0, 1, 1342650787986040),
   ((178952189762196, 84580699469754), 153, 154, 0, 1, 1357904379524392),
   ((180316359345624, 85151316634396), 154, 155, 0, 1, 1360632718691248),
   ((188103282942684, 88388839361846), 157, 158, 0, 1, 1376206565885368),
   ((191131589962417, 89641248074084), 159, 160, 0, 1, 1382263179924834),
   ((194613087254289, 91073977934655), 160, 161, 0, 1, 1389226174508578),
   ((195348837209303, 91376130441962), 161, 162, 0, 1, 1390697674418606),
   ((201231763904583, 93775975687849), 163, 164, 0, 1, 1402463527809166),
   ((203008888656555, 94496358580103), 164, 165, 0, 1, 1406017777313110),
   ((211292085740118, 97832358453930), 166, 167, 0, 1, 1422584171480236),
   ((213179459818027, 98586447554512), 167, 168, 0, 1, 1426358919636054),
   ((216477022955642, 99897558933393), 169, 170, 0, 1, 1432954045911284),
   ((217299437692670, 100222719444057), 172, 173, 0, 1, 1434598875385340),
   ((226410248476059, 103768127730534), 178, 179, 0, 1, 1452820496952118),
   ((229119714884827, 104809529023953), 180, 181, 0, 1, 1458239429769654),
   ((231440904913725, 105696089941635), 181, 182, 0, 1, 1462881809827450),
   ((233110450137016, 106331586124179), 182, 183, 0, 1, 1466220900274032),
   ((242751170682008, 109958277607069), 186, 187, 0, 1, 1485502341364016),
   ((244467736613403, 110596291172040), 186, 187, 0, 1, 1488935473226806),
   ((249290337404136, 112371032637889), 190, 191, 0, 1, 1498580674808272),
   ((254409098397270, 114234203155911), 192, 193, 0, 1, 1508818196794540),
   ((256410256410257, 114957122298590), 194, 195, 0, 1, 1512820512820514),
   ((259206670893533, 115960340177134), 195, 196, 0, 1, 1518413341787066),
   ((264001956392662, 117664222793049), 197, 198, 0, 1, 1528003912785324),
   ((264903436852884, 117982152194597), 197, 198, 0, 1, 1529806873705768),
   ((269831210101744, 119694408157074), 200, 201, 0, 1, 1539662420203488),
   ((271239504119044, 120180488235329), 200, 201, 0, 1, 1542479008238088),
   ((274459240402852, 121276579838032), 204, 205, 0, 1, 1548918480805704),
   ((282465290872834, 123946918003960), 207, 208, 0, 1, 1564930581745668),
   ((284744036603234, 124692149174574), 208, 209, 0, 1, 1569488073206468),
   ((285714285714286, 125007547213390), 209, 210, 0, 1, 1571428571428572),
   ((333333333333333, 136907277642559), 218, 219, 0, 1, 1666666666666666),
   ((333993268247062, 137012118558760), 219, 220, 0, 1, 1667986536494124),
   ((335540272128544, 137255275037052), 220, 221, 0, 1, 1671080544257088),
   ((340943055748548, 138074300660524), 221, 222, 0, 1, 1681886111497095),
   ((343101745577068, 138388713084189), 222, 223, 0, 1, 1686203491154136),
   ((344043418377919, 138522020403306), 223, 224, 0, 1, 1688086836755838),
   ((347326401031881, 138980198276098), 224, 225, 0, 1, 1694652802063762),
   ((347924968945198, 139061032804851), 226, 227, 0, 1, 1695849937890396),
   ((351098538488436, 139482313165744), 226, 227, 0, 1, 1702197076976872),
   ((352941176470588, 139721420733449), 228, 229, 0, 1, 1705882352941176),
   ((354256172987794, 139889194811750), 228, 229, 0, 1, 1708512345975585),
   ((357606122402671, 140308592821824), 229, 230, 0, 1, 1715212244805342),
   ((360744378379125, 140690454181727), 231, 232, 0, 1, 1721488756758250),
   ((361857258555567, 140822278805974), 232, 233, 0, 1, 1723714517111134),
   ((368067333266478, 141533306321094), 233, 234, 0, 1, 1736134666532956),
   ((369135893984682, 141651445891003), 233, 234, 0, 1, 1738271787969364),
   ((370618179664288, 141813619939026), 235, 236, 0, 1, 1741236359328576),
   ((372343506562598, 141998696572970), 235, 236, 0, 1, 1744687013125196),
   ((378106597211468, 142592444250722), 236, 237, 0, 1, 1756213194422935),
   ((378623922572399, 142642869444941), 238, 239, 0, 1, 1757247845144797),
   ((380693413230902, 142840478440498), 238, 239, 0, 1, 1761386826461804),
   ((381874461416724, 142951201720030), 239, 240, 0, 1, 1763748922833445),
   ((387028440277157, 143419641705173), 241, 242, 0, 1, 1774056880554314),
   ((388128020127042, 143516991707886), 241, 242, 0, 1, 1776256040254083),
   ((391752577319587, 143829510956282), 242, 243, 0, 1, 1783505154639174),
   ((392204221776310, 143867336787261), 243, 244, 0, 1, 1784408443552620),
   ((394336376874178, 144044263768727), 245, 246, 0, 1, 1788672753748355),
   ((396184323768641, 144194196898153), 245, 246, 0, 1, 1792368647537282),
   ((400907852707419, 144568039844036), 246, 247, 0, 1, 1801815705414836),
   ((401731196316681, 144631311737095), 247, 248, 0, 1, 1803462392633362),
   ((406311711536740, 144973564946121), 248, 249, 0, 1, 1812623423073480),
   ((406897350087223, 145016046492324), 249, 250, 0, 1, 1813794700174446),
   ((409225005136874, 145179137764624), 250, 251, 0, 1, 1818450010273746),
   ((413580369417704, 145473295302974), 251, 252, 0, 1, 1827160738835408),
   ((415276166951860, 145583356571585), 252, 253, 0, 1, 1830552333903720),
   ((419266027495438, 145834583455725), 253, 254, 0, 1, 1838532054990874),
   ((421330414939248, 145958768540777), 254, 255, 0, 1, 1842660829878496),
   ((423408095257889, 146080850431946), 255, 256, 0, 1, 1846816190515778),
   ((426287650045063, 146245292970355), 257, 258, 0, 1, 1852575300090126),
   ((429580816038214, 146423381067007), 257, 258, 0, 1, 1859161632076427),
   ((432177864223995, 146557588938777), 258, 259, 0, 1, 1864355728447988),
   ((434277971596033, 146659764215232), 259, 260, 0, 1, 1868555943192066),
   ((438867846580089, 146877039202822), 260, 261, 0, 1, 1877735693160176),
   ((440200292335664, 146935927350514), 262, 263, 0, 1, 1880400584671326),
   ((440599061781581, 146952985373958), 263, 264, 0, 1, 1881198123563162),
   ((440715567997874, 146957888664962), 263, 264, 0, 1, 1881431135995748),
   ((440789644309201, 146960969066852), 264, 265, 0, 1, 1881579288618401),
   ((440852619042403, 146963556551288), 265, 266, 0, 1, 1881705238084805),
   ((441068185033800, 146972312415667), 266, 267, 0, 1, 1882136370067600),
   ((441788705173386, 147000883310608), 268, 269, 0, 1, 1883577410346772),
   ((444273385283021, 147094100543545), 268, 269, 0, 1, 1888546770566041),
   ((445781725152465, 147148996959636), 269, 270, 1, 2, 1890159797686767),
   ((448057951790713, 147227735262685), 271, 272, 2, 3, 1891415994673594),
   ((456694900817152, 147495227860839), 271, 272, 3, 4, 1897102347964902),
   ((460079370271059, 147586843139326), 272, 273, 4, 5, 1899210697462589),
   ((461532213894486, 147623592174523), 273, 274, 5, 6, 1900078358344099),
   ((467023172905525, 147751633261208), 274, 275, 6, 7, 1903916406887189),
   ((467678476431943, 147765074982326), 276, 277, 7, 8, 1903930845232862),
   ((467887198445049, 147769050842656), 276, 277, 7, 8, 1904341510850120),
   ((471962510010788, 147846659882359), 277, 278, 7, 8, 1905584855552014),
   ((473064135641506, 147865181889208), 277, 278, 8, 9, 1905941844376205),
   ((476956635298215, 147928136122883), 279, 280, 9, 10, 1907925984503748),
   ((480829718601247, 147982872244796), 279, 280, 10, 11, 1909050350193342),
   ((484485267235499, 148025772517831), 280, 281, 10, 11, 1909475664378083),
   ((486050251549959, 148041671259380), 281, 282, 12, 13, 1910142415795510),
   ((491525192832656, 148081135776850), 282, 283, 12, 13, 1917558291940969),
   ((494740555017808, 148103124040292), 283, 284, 13, 14, 1911444461059016),
   ((495849673013080, 148107452687070), 283, 284, 14, 15, 1910429224460753),
   ((499746486348941, 148108816751327), 283, 284, 14, 15, 1903015408143592),
   ((500253513651059, 148108816751327), 284, 285, 15, 16, 1903015408143592),
   ((504150326986920, 148107452687070), 284, 285, 15, 16, 1910429224460753),
   ((505259444982192, 148103124040292), 285, 286, 15, 16, 1911444461059016),
   ((508474807167344, 148081135776850), 286, 287, 16, 17, 1917558291940969),
   ((513949748450041, 148041671259380), 286, 287, 17, 18, 1910142415795510),
   ((515514732764501, 148025772517831), 288, 289, 18, 19, 1909475664378083),
   ((519170281398753, 147982872244796), 288, 289, 19, 20, 1909050350193342),
   ((523043364701785, 147928136122883), 289, 290, 19, 20, 1907925984503748),
   ((526935864358494, 147865181889208), 290, 291, 21, 22, 1905941844376205),
   ((528037489989212, 147846659882359), 291, 292, 21, 22, 1905584855552014),
   ((532112801554951, 147769050842656), 291, 292, 22, 23, 1904341510850120),
   ((532321523568057, 147765074982326), 291, 292, 22, 23, 1903930845232862),
   ((532976827094475, 147751633261208), 292, 293, 24, 25, 1903916406887189),
   ((538467786105514, 147623592174523), 293, 294, 25, 26, 1900078358344099),
   ((539920629728941, 147586843139326), 294, 295, 26, 27, 1899210697462589),
   ((543305099182848, 147495227860839), 295, 296, 27, 28, 1897102347964902),
   ((551942048209287, 147227735262685), 296, 297, 27, 28, 1891415994673594),
   ((554218274847535, 147148996959636), 297, 298, 29, 30, 1890159797686767),
   ((555726614716979, 147094100543545), 298, 299, 30, 31, 1888546770566041),
   ((558211294826614, 147000883310608), 298, 299, 30, 31, 1883577410346772),
   ((558931814966200, 146972312415667), 298, 299, 32, 33, 1882136370067600),
   ((559147380957597, 146963556551288), 298, 299, 33, 34, 1881705238084805),
   ((559210355690799, 146960969066852), 298, 299, 34, 35, 1881579288618401),
   ((559284432002126, 146957888664962), 298, 299, 35, 36, 1881431135995748),
   ((559400938218419, 146952985373958), 298, 299, 35, 36, 1881198123563162),
   ((559799707664336, 146935927350514), 298, 299, 36, 37, 1880400584671326),
   ((561132153419911, 146877039202822), 298, 299, 38, 39, 1877735693160176),
   ((565722028403967, 146659764215232), 298, 299, 39, 40, 1868555943192066),
   ((567822135776005, 146557588938777), 298, 299, 40, 41, 1864355728447988),
   ((570419183961786, 146423381067007), 298, 299, 41, 42, 1859161632076427),
   ((573712349954937, 146245292970355), 298, 299, 41, 42, 1852575300090126),
   ((576591904742111, 146080850431946), 298, 299, 43, 44, 1846816190515778),
   ((578669585060752, 145958768540777), 298, 299, 44, 45, 1842660829878496),
   ((580733972504562, 145834583455725), 298, 299, 45, 46, 1838532054990874),
   ((584723833048140, 145583356571585), 298, 299, 46, 47, 1830552333903720),
   ((586419630582296, 145473295302974), 298, 299, 47, 48, 1827160738835408),
   ((590774994863126, 145179137764624), 298, 299, 48, 49, 1818450010273746),
   ((593102649912777, 145016046492324), 298, 299, 49, 50, 1813794700174446),
   ((593688288463260, 144973564946121), 298, 299, 50, 51, 1812623423073480),
   ((598268803683319, 144631311737095), 298, 299, 51, 52, 1803462392633362),
   ((599092147292581, 144568039844036), 298, 299, 52, 53, 1801815705414836),
   ((603815676231359, 144194196898153), 298, 299, 53, 54, 1792368647537282),
   ((605663623125822, 144044263768727), 298, 299, 53, 54, 1788672753748355),
   ((607795778223690, 143867336787261), 298, 299, 55, 56, 1784408443552620),
   ((608247422680413, 143829510956282), 298, 299, 56, 57, 1783505154639174),
   ((611871979872958, 143516991707886), 298, 299, 57, 58, 1776256040254083),
   ((612971559722843, 143419641705173), 298, 299, 57, 58, 1774056880554314),
   ((618125538583276, 142951201720030), 298, 299, 59, 60, 1763748922833445),
   ((619306586769098, 142840478440498), 298, 299, 60, 61, 1761386826461804),
   ((621376077427601, 142642869444941), 298, 299, 60, 61, 1757247845144797),
   ((621893402788532, 142592444250722), 298, 299, 62, 63, 1756213194422935),
   ((627656493437402, 141998696572970), 298, 299, 63, 64, 1744687013125196),
   ((629381820335712, 141813619939026), 298, 299, 63, 64, 1741236359328576),
   ((630864106015318, 141651445891003), 298, 299, 65, 66, 1738271787969364),
   ((631932666733522, 141533306321094), 298, 299, 65, 66, 1736134666532956),
   ((638142741444433, 140822278805974), 298, 299, 66, 67, 1723714517111134),
   ((639255621620875, 140690454181727), 298, 299, 67, 68, 1721488756758250),
   ((642393877597329, 140308592821824), 298, 299, 69, 70, 1715212244805342),
   ((645743827012206, 139889194811750), 298, 299, 70, 71, 1708512345975585),
   ((647058823529412, 139721420733449), 298, 299, 70, 71, 1705882352941176),
   ((648901461511564, 139482313165744), 298, 299, 72, 73, 1702197076976872),
   ((652075031054802, 139061032804851), 298, 299, 72, 73, 1695849937890396),
   ((652673598968119, 138980198276098), 298, 299, 74, 75, 1694652802063762),
   ((655956581622081, 138522020403306), 298, 299, 75, 76, 1688086836755838),
   ((656898254422932, 138388713084189), 298, 299, 76, 77, 1686203491154136),
   ((659056944251452, 138074300660524), 298, 299, 77, 78, 1681886111497095),
   ((664459727871456, 137255275037052), 298, 299, 78, 79, 1671080544257088),
   ((666006731752938, 137012118558760), 298, 299, 79, 80, 1667986536494124),
   ((666666666666667, 136907277642559), 298, 299, 80, 81, 1666666666666666),
   ((714285714285714, 125007547213390), 298, 299, 89, 90, 1571428571428572),
   ((715255963396766, 124692149174574), 298, 299, 90, 91, 1569488073206468),
   ((717534709127166, 123946918003960), 298, 299, 91, 92, 1564930581745668),
   ((725540759597148, 121276579838032), 298, 299, 94, 95, 1548918480805704),
   ((728760495880956, 120180488235329), 298, 299, 98, 99, 1542479008238088),
   ((730168789898256, 119694408157074), 298, 299, 98, 99, 1539662420203488),
   ((735096563147116, 117982152194597), 298, 299, 101, 102, 1529806873705768),
   ((735998043607338, 117664222793049), 298, 299, 101, 102, 1528003912785324),
   ((740793329106467, 115960340177134), 298, 299, 103, 104, 1518413341787066),
   ((743589743589743, 114957122298590), 298, 299, 104, 105, 1512820512820514),
   ((745590901602730, 114234203155911), 298, 299, 106, 107, 1508818196794540),
   ((750709662595864, 112371032637889), 298, 299, 108, 109, 1498580674808272),
   ((755532263386597, 110596291172040), 298, 299, 112, 113, 1488935473226806),
   ((757248829317992, 109958277607069), 298, 299, 112, 113, 1485502341364016),
   ((766889549862984, 106331586124179), 298, 299, 116, 117, 1466220900274032),
   ((768559095086275, 105696089941635), 298, 299, 117, 118, 1462881809827450),
   ((770880285115173, 104809529023953), 298, 299, 118, 119, 1458239429769654),
   ((773589751523941, 103768127730534), 298, 299, 120, 121, 1452820496952118),
   ((782700562307330, 100222719444057), 298, 299, 126, 127, 1434598875385340),
   ((783522977044358, 99897558933393), 298, 299, 129, 130, 1432954045911284),
   ((786820540181973, 98586447554512), 298, 299, 131, 132, 1426358919636054),
   ((788707914259882, 97832358453930), 298, 299, 132, 133, 1422584171480236),
   ((796991111343445, 94496358580103), 298, 299, 134, 135, 1406017777313110),
   ((798768236095417, 93775975687849), 298, 299, 135, 136, 1402463527809166),
   ((804651162790697, 91376130441962), 298, 299, 137, 138, 1390697674418606),
   ((805386912745711, 91073977934655), 298, 299, 138, 139, 1389226174508578),
   ((808868410037583, 89641248074084), 298, 299, 139, 140, 1382263179924834),
   ((811896717057316, 88388839361846), 298, 299, 141, 142, 1376206565885368),
   ((819683640654376, 85151316634396), 298, 299, 144, 145, 1360632718691248),
   ((821047810237804, 84580699469754), 298, 299, 145, 146, 1357904379524392),
   ((828674606006980, 81372668755910), 298, 299, 146, 147, 1342650787986040),
   ((829654333158545, 80958233308027), 298, 299, 148, 149, 1340691333682910),
   ((833558716892814, 79296085135380), 298, 299, 149, 150, 1332882566214372),
   ((840909298489062, 76146578470549), 298, 299, 152, 153, 1318181403021876),
   ((843787274757188, 74905206449483), 298, 299, 153, 154, 1312425450485624),
   ((850594180328274, 71954854624986), 298, 299, 155, 156, 1298811639343452),
   ((854135898239272, 70408992390256), 298, 299, 157, 158, 1291728203521456),
   ((857714135867559, 68841797661104), 298, 299, 158, 159, 1284571728264882),
   ((862696279952390, 66650860784537), 298, 299, 161, 162, 1274607440095220),
   ((868426902251221, 64112138111760), 298, 299, 163, 164, 1263146195497558),
   ((872971099767064, 62087334487794), 298, 299, 164, 165, 1254057800465872),
   ((876661968783000, 60430836167211), 298, 299, 165, 166, 1246676062434000),
   ((884779377907098, 56776291336779), 298, 299, 168, 169, 1230441244185804),
   ((887149039140372, 55701542850300), 298, 299, 168, 169, 1225701921719256),
   ((887859381513644, 55378302315678), 298, 299, 169, 170, 1224281236972712),
   ((888067019185633, 55283665110797), 298, 299, 171, 172, 1223865961628734),
   ((888199061928198, 55223412397806), 298, 299, 172, 173, 1223601876143604),
   ((888311330375720, 55172123893823), 298, 299, 174, 175, 1223377339248560),
   ((888695732561249, 54996323123250), 298, 299, 174, 175, 1222608534877502),
   ((889981717051788, 54406882815498), 298, 299, 176, 177, 1220036565896424),
   ((894429838293092, 52357998270910), 298, 299, 177, 178, 1211140323413816),
   ((896474592968012, 51414219963900), 298, 299, 178, 179, 1207050814063976),
   ((899011498729106, 50237789301296), 298, 299, 179, 180, 1201977002541788),
   ((909179083592508, 45483522306944), 298, 299, 183, 184, 1181641832814984),
   ((913151755609284, 43609351926752), 298, 299, 183, 184, 1173696488781432),
   ((914847038958145, 42807252842457), 298, 299, 184, 185, 1170305922083710),
   ((921567820762479, 39610703980683), 298, 299, 187, 188, 1156864358475042),
   ((922159812503097, 39327424487373), 298, 299, 187, 188, 1155680374993806),
   ((926807083451796, 37096490079889), 298, 299, 189, 190, 1146385833096408),
   ((927975110484046, 36533503378064), 298, 299, 190, 191, 1144049779031908),
   ((932475616544321, 34359069047818), 298, 299, 190, 191, 1135048766911358),
   ((936570848383296, 32371928607993), 298, 299, 193, 194, 1126858303233408),
   ((940151630877862, 30625001964922), 298, 299, 194, 195, 1119696738244276),
   ((941931500409868, 29754441139240), 298, 299, 195, 196, 1116136999180264),
   ((950721960683929, 25426133045490), 298, 299, 198, 199, 1098556078632142),
   ((951266545016839, 25156091216287), 298, 299, 199, 200, 1097466909966322),
   ((959195587563175, 21188652222187), 298, 299, 202, 203, 1081608824873650),
   ((960775375758555, 20392325937890), 298, 299, 202, 203, 1078449248482890),
   ((968582692815596, 16432776068936), 298, 299, 204, 205, 1062834614368808),
   ((969783768191889, 15819930620060), 298, 299, 205, 206, 1060432463616222),
   ((973181335143384, 14078874249061), 298, 299, 206, 207, 1053637329713232),
   ((976464008518329, 12388859867188), 298, 299, 207, 208, 1047071982963342),
   ((980276932456409, 10417300872332), 298, 299, 209, 210, 1039446135087182),
   ((983762112935022, 8605231231296), 298, 299, 211, 212, 1032475774129956),
   ((984421294252271, 8261477542166), 298, 299, 211, 212, 1031157411495458),
   ((988047166224535, 6359608616232), 298, 299, 212, 213, 1023905667550930),
   ((989090462867870, 5810966745258), 298, 299, 214, 215, 1021819074264260),
   ((991487644778137, 4543776127289), 298, 299, 214, 215, 1017024710443726),
   ((997521296615384, 1330242180783), 298, 299, 216, 217, 1004957406769232),
   ((999257940505281, 398824862776), 298, 299, 216, 217, 1001484118989438),
   ((1000000000000000, 0), 298, 299, 217, 218, 1000000000000000)]

def pointsUp : List UpRow :=
  [((0, 537806031471203), 0, 0, 1000000000000000, 80, 81, 0, 83777442504798),
   ((228566341, 537155551468383), 0, 0, 1000000000000000, 81, 82, 2264094243, 84103025354425),
   ((2631222980, 535736885921146), 0, 0, 1000000000000000, 82, 83, 85034619066, 84815962113003),
   ((34729160514, 529744943628934), 0, 0, 1000000000000000, 83, 84, 2280407533, 87860080165409),
   ((56456271390, 527607944041073), 0, 0, 1000000000000000, 84, 85, 239248701745, 88961170625655),
   ((66528432288, 526715443557197), 0, 0, 1000000000000000, 85, 86, 537970859455, 89422529108939),
   ((133234307108, 521886713250439), 0, 0, 1000000000000000, 86, 87, 53744418, 91936953074549),
   ((140287784034, 521451203087772), 0, 0, 1000000000000000, 87, 88, 34859787775, 92165288371271),
   ((185901637839, 518945912879776), 0, 0, 1000000000000000, 88, 89, 21009906077, 93486354255977),
   ((253835170846, 515890515592123), 0, 0, 1000000000000000, 91, 92, 1077849415935, 95115953199314),
   ((302837944174, 513979930262643), 0, 0, 1000000000000000, 92, 93, 18662953962, 96144750024046),
   ((370757964151, 511661163741996), 0, 0, 1000000000000000, 93, 94, 2190473446, 97406013314334),
   ((411372555639, 510385141790341), 0, 0, 1000000000000000, 94, 95, 76160684774, 98104946177395),
   ((605499925267, 505059731538682), 0, 0, 1000000000000000, 96, 97, 95778280211, 101058842357666),
   ((643751601501, 504140876259519), 0, 0, 1000000000000000, 97, 98, 1415031996, 101575647511597),
   ((794530461489, 500794530461489), 0, 0, 1000000000000000, 98, 99, 117756974373, 103474988700595),
   ((959790853231, 497462666195212), 0, 0, 1000000000000000, 99, 100, 14825436, 105388811421346),
   ((1006669613069, 496552437999655), 0, 0, 1000000000000000, 100, 101, 21522299185, 105914243658882),
   ((1299890915182, 491326121680480), 0, 0, 1000000000000000, 103, 104, 54022544366, 108967233771638),
   ((1378440643188, 490088034865343), 0, 0, 1000000000000000, 105, 106, 772057911500430, 109704101771216),
   ((1525091433934, 487847999115466), 0, 0, 1000000000000000, 106, 107, 288335515497, 111044095832274),
   ((1653719547181, 486017039125904), 0, 0, 1000000000000000, 108, 109, 432999764646, 112152517996924),
   ((1873278909069, 483113267667132), 0, 0, 1000000000000000, 110, 111, 57571498576, 113933742769143),
   ((2066210200030, 480755294896292), 0, 0, 1000000000000000, 111, 112, 5093556592, 115402126091005),
   ((2100787604088, 480347308660758), 0, 0, 1000000000000000, 112, 113, 410789526, 115657985314860),
   ((2502778858153, 475853863733244), 0, 0, 1000000000000000, 114, 115, 354946948297, 118507694659713),
   ((2580069608005, 475028581838322), 0, 0, 1000000000000000, 115, 116, 694127000381, 119036271731952),
   ((2771413243182, 473061198774762), 0, 0, 1000000000000000, 116, 117, 8284971092, 120306978716497),
   ((3352887037912, 467618632339745), 0, 0, 1000000000000000, 120, 121, 84147490353, 123900472626100),
   ((3498045993903, 466342723091861), 0, 0, 1000000000000000, 121, 122, 2976464358, 124756165684030),
   ((3643784786301, 465113656859159), 0, 0, 1000000000000000, 122, 123, 831169086955, 125589306988977),
   ((3936142038957, 462688785142025), 0, 0, 1000000000000000, 123, 124, 57145181946, 127240278726528),
   ((4078253256057, 461546262058969), 0, 0, 1000000000000000, 124, 125, 18219135259, 128024707093707),
   ((4141647126960, 461041049854216), 0, 0, 1000000000000000, 125, 126, 5559478728, 128372404002437),
   ((4171039023133, 460807410291280), 0, 0, 1000000000000000, 126, 127, 1608633776, 128533311628165),
   ((4233593734051, 460310744092434), 0, 0, 1000000000000000, 128, 129, 6479170597, 128875476793964),
   ((4276932705083, 459967267254803), 0, 0, 1000000000000000, 129, 130, 22246889341, 129112223669328),
   ((4371046089449, 459224874998553), 0, 0, 1000000000000000, 130, 131, 43555272647460, 129624589874002),
   ((4586974209563, 457548430172031), 0, 0, 1000000000000000, 131, 132, 227106390473, 130786704467434),
   ((5068093172589, 454008736820720), 0, 0, 1000000000000000, 134, 135, 492826749928498, 133278229587629),
   ((5318765811786, 452213876852045), 0, 0, 1000000000000000, 134, 135, 2769281709, 134551668530763),
   ((5593726957605, 450365581691441), 0, 0, 1000000000000000, 136, 137, 906804165499, 135888257829793),
   ((6093139375008, 447142718270807), 0, 0, 1000000000000000, 138, 139, 33329920686, 138248808166214),
   ((6394805683678, 445288865140584), 0, 0, 1000000000000000, 141, 142, 1600748020006, 139628234194330),
   ((6657398199729, 443723575342850), 0, 0, 1000000000000000, 142, 143, 160270387089, 140804767867273),
   ((6861414028044, 442544215494520), 0, 0, 1000000000000000, 143, 144, 35309530204, 141700471533911),
   ((7366405703628, 439751945596987), 0, 0, 1000000000000000, 146, 147, 828584319898866, 143854093996054),
   ((7585555115701, 438586407080200), 0, 0, 1000000000000000, 146, 147, 476442469809036, 144765587372557),
   ((8339988961902, 434678172051853), 0, 0, 1000000000000000, 148, 149, 158042942988141, 147851355656032),
   ((8827914425052, 432262930379002), 0, 0, 1000000000000000, 149, 150, 202528159, 149790864687182),
   ((8945456048043, 431692474763794), 0, 0, 1000000000000000, 150, 151, 51871902088, 150252404929273),
   ((9642099848992, 428407443187820), 0, 0, 1000000000000000, 151, 152, 24125382828, 152939886418683),
   ((9813492733518, 427626366416924), 0, 0, 1000000000000000, 152, 153, 295118671396, 153587514130920),
   ((10544839137189, 424394559038555), 0, 0, 1000000000000000, 155, 156, 571007557305782, 156300437425611),
   ((10820922913206, 423209158344973), 0, 0, 1000000000000000, 156, 157, 84159518247, 157307263436428),
   ((11138951534729, 421879879702174), 0, 0, 1000000000000000, 157, 158, 163029647777, 158448945690112),
   ((11243169044574, 421447616173042), 0, 0, 1000000000000000, 159, 160, 486160164, 158821403719445),
   ((12084031228283, 418048238396615), 0, 0, 1000000000000000, 161, 162, 628159055583, 161782385883223),
   ((12314957084613, 417138311117397), 0, 0, 1000000000000000, 162, 163, 278890501014962, 162583738307327),
   ((13324892509775, 413281973614362), 0, 0, 1000000000000000, 163, 164, 27066742354, 166026810196587),
   ((13546852683202, 412457703159422), 0, 0, 1000000000000000, 164, 165, 1986286329, 166771885684197),
   ((14195168017005, 410091870201023), 0, 0, 1000000000000000, 166, 167, 28584402527, 168927275164102),
   ((14533101384047, 408871988757754), 0, 0, 1000000000000000, 169, 170, 787903092, 170044115936299),
   ((15785544004664, 404419114096402), 0, 0, 1000000000000000, 175, 176, 970706964487974, 174149217197901),
   ((17082107189532, 399971161144223), 0, 0, 1000000000000000, 177, 178, 1383531276, 178318038451291),
   ((17445841053264, 398755865276591), 0, 0, 1000000000000000, 178, 179, 136712133062, 179471287180705),
   ((17756374681256, 397728361771189), 0, 0, 1000000000000000, 179, 180, 80141973603, 180450839375395),
   ((19623203766402, 391759440711748), 0, 0, 1000000000000000, 183, 184, 82234597969, 186235543532835),
   ((20159763225999, 390093073604360), 0, 0, 1000000000000000, 185, 186, 827118266151885, 187873566275926),
   ((21149317229876, 387075841811197), 0, 0, 1000000000000000, 187, 188, 147483707687, 190866513178321),
   ((22142208431341, 384126224219416), 0, 0, 1000000000000000, 189, 190, 10987739260, 193830658776409),
   ((22547132524022, 382946093093393), 0, 0, 1000000000000000, 191, 192, 138419476, 195028110478442),
   ((23339949749875, 380663770734579), 0, 0, 1000000000000000, 192, 193, 48777676044, 197358497496629),
   ((24478597063180, 377452229229804), 0, 0, 1000000000000000, 194, 195, 12282519218, 200672239218974),
   ((24678733325941, 376895456551889), 0, 0, 1000000000000000, 195, 196, 986033257, 201250829952074),
   ((26925844472243, 370744125322482), 0, 0, 1000000000000000, 199, 200, 766090491954843, 207697162286230),
   ((27346879779727, 369610955895879), 0, 0, 1000000000000000, 199, 200, 391197061211706, 208895299960758),
   ((28361571604248, 366900320881040), 0, 0, 1000000000000000, 201, 202, 39994725098, 211772655204958),
   ((31277183878138, 359354508943297), 0, 0, 1000000000000000, 205, 206, 852071233140393, 219918979584665),
   ((31980636768809, 357576651965103), 0, 0, 1000000000000000, 206, 207, 9104408980, 221863087409769),
   ((32305306927019, 356763148029139), 0, 0, 1000000000000000, 207, 208, 14050013, 222756844615066),
   ((83777442504798, 243166947946828), 0, 0, 1000000000000000, 217, 218, 54974, 356763148022894),
   ((84103026091577, 242516695040702), 0, 0, 1000000000000000, 218, 219, 2592459421, 357576649856127),
   ((84816022742401, 241100313180846), 0, 0, 1000000000000000, 219, 220, 97409977116, 359354335762289),
   ((87860087107117, 235140575677029), 0, 0, 1000000000000000, 220, 221, 2626591760, 366900301061273),
   ((88961434121498, 233024810596627), 0, 0, 1000000000000000, 221, 222, 277341961954, 369610204123046),
   ((89422777298124, 232142413763914), 0, 0, 1000000000000000, 222, 223, 624812251828, 370743417304341),
   ((91936953209672, 227380863779852), 0, 0, 1000000000000000, 223, 224, 63107408, 376895456163695),
   ((92165296331264, 226952392413598), 0, 0, 1000000000000000, 224, 225, 40771748308, 377452206529209),
   ((93486382011863, 224492679317486), 0, 0, 1000000000000000, 225, 226, 24641255551, 380663691598164),
   ((94429371427504, 222756844627623), 0, 0, 1000000000000000, 226, 227, 11759815, 382946093066553),
   ((94918203409788, 221863090671055), 0, 0, 1000000000000000, 227, 228, 5254627615, 384126218018266),
   ((95116166573795, 221504881145253), 0, 0, 1000000000000000, 228, 229, 838608466030393, 384602267527177),
   ((96144769220810, 219643649948956), 0, 0, 1000000000000000, 228, 229, 18549980851, 387075787095847),
   ((97406016077062, 217392833254005), 0, 0, 1000000000000000, 229, 230, 2610557992, 390093065727701),
   ((98104999412444, 216157336727932), 0, 0, 1000000000000000, 230, 231, 91047125955, 391759288993812),
   ((100622791522098, 211772685065365), 0, 0, 1000000000000000, 231, 232, 9847946047, 397728302989577),
   ((101058884125866, 211026076433270), 0, 0, 1000000000000000, 232, 233, 115878257782, 398755746211275),
   ((101575648242835, 210145543093249), 0, 0, 1000000000000000, 233, 234, 1717674347, 399971159056740),
   ((103475212387521, 206949601056726), 0, 0, 1000000000000000, 234, 235, 143392786893, 404418476292032),
   ((105388811449716, 203783373479713), 0, 0, 1000000000000000, 235, 236, 18847464, 408871988673828),
   ((105914254967635, 202920005509272), 0, 0, 1000000000000000, 236, 237, 26449369482, 410091837935928),
   ((106935106004408, 201250830522551), 0, 0, 1000000000000000, 237, 238, 496642823, 412457701984448),
   ((107291722190582, 200672272203535), 0, 0, 1000000000000000, 238, 239, 82729091005, 413281905423216),
   ((108967324291927, 197986783996967), 0, 0, 1000000000000000, 239, 240, 67016665056, 417138052678518),
   ((109364564304525, 197358611173035), 0, 0, 1000000000000000, 240, 241, 262974019118, 418047999109381),
   ((110854142069326, 195028110519163), 0, 0, 1000000000000000, 241, 242, 26334440, 421447616083521),
   ((111044150618486, 194733922202670), 0, 0, 1000000000000000, 242, 243, 362363822817, 421879723065509),
   ((111629343377971, 193830667559332), 0, 0, 1000000000000000, 243, 244, 14156977774, 423209139526405),
   ((112152744629543, 193031329037904), 0, 0, 1000000000000000, 244, 245, 546966171036, 424393910664477),
   ((113586024233512, 190866589745458), 0, 0, 1000000000000000, 245, 246, 51581129186, 427626199716650),
   ((113933762788973, 190347433165790), 0, 0, 1000000000000000, 246, 247, 73421906134, 428407385839675),
   ((115402133570234, 188182410546867), 0, 0, 1000000000000000, 247, 248, 6527414883, 431692453321030),
   ((115657985419961, 187809012589670), 0, 0, 1000000000000000, 248, 249, 534283420, 432262930074217),
   ((116743415820085, 186235750688839), 0, 0, 1000000000000000, 249, 250, 192704124444, 434677706624821),
   ((118508321107459, 183716664927805), 0, 0, 1000000000000000, 250, 251, 460474815118, 438584607436398),
   ((119036638451285, 182969048984126), 0, 0, 1000000000000000, 251, 252, 904451457955, 439750891423976),
   ((120306989241317, 181193513785896), 0, 0, 1000000000000000, 252, 253, 10846508445, 442544185208141),
   ((120845595476002, 180450917872294), 0, 0, 1000000000000000, 253, 254, 155021285745, 443723392516970),
   ((121562506373572, 179471444864981), 0, 0, 1000000000000000, 254, 255, 236233318635, 445288495366980),
   ((122414182755463, 178318041198670), 0, 0, 1000000000000000, 255, 256, 3505042144, 447142711772974),
   ((123900597704188, 176332268758100), 0, 0, 1000000000000000, 256, 257, 112097550881, 450365220416344),
   ((124756168230605, 175201682198824), 0, 0, 1000000000000000, 257, 258, 3985530908, 452213869485607),
   ((125590000044204, 174117456949159), 0, 0, 1000000000000000, 258, 259, 1118187444378, 454006729830838),
   ((127240373037393, 171985721840802), 0, 0, 1000000000000000, 259, 260, 77209295577, 457548156874801),
   ((128024721383855, 170985413568485), 0, 0, 1000000000000000, 260, 261, 24735618885, 459224833530652),
   ((128372405935382, 170543611003194), 0, 0, 1000000000000000, 261, 262, 7562331154, 459967261640587),
   ((128533311887003, 170339365464067), 0, 0, 1000000000000000, 262, 263, 2197674442, 460310743337584),
   ((128766006533759, 170044116045709), 0, 0, 1000000000000000, 263, 264, 552451494, 460807410016896),
   ((128875477503245, 169905253404981), 0, 0, 1000000000000000, 264, 265, 8828666705, 461041047791490),
   ((129112228936311, 169605109760834), 0, 0, 1000000000000000, 265, 266, 30276004113, 461546246763162),
   ((129647922137432, 168927316077537), 0, 0, 1000000000000000, 266, 267, 89044618100, 462688683406493),
   ((130786963150927, 167495995797822), 0, 0, 1000000000000000, 267, 268, 310033953863, 465112905066593),
   ((131365471124611, 166771887163965), 0, 1, 3004510750, 268, 269, 1422064115, 466342492778396),
   ((131967712662886, 166026895006017), 1, 2, 41232798755, 269, 270, 41232798755, 467615948606525),
   ((134551675686485, 162893550464929), 2, 3, 411274102, 270, 271, 411274102, 473026467389063),
   ((135492937553712, 161782676639988), 3, 4, 28255114064, 271, 272, 28255114064, 474972070592201),
   ((135888616633230, 161319805393682), 4, 5, 464376023472, 272, 273, 464376023472, 475786956737102),
   ((138051701599998, 158821403828655), 6, 7, 999999843072661, 274, 275, 999999843072661, 480214074416567),
   ((138248814735979, 158596766636887), 7, 8, 999999097382589, 275, 276, 999999097382589, 480615009199433),
   ((138379582827758, 158449131844906), 7, 8, 885506878898649, 275, 276, 885506878898649, 480879756301775),
   ((139390977736986, 157307285580436), 8, 9, 999995045324798, 276, 277, 999995045324798, 482927380079949),
   ((139628614591054, 157044166114508), 8, 9, 831932571747294, 276, 277, 831932571747294, 483403978016418),
   ((140804956400030, 155741681271038), 9, 10, 999992857442640, 277, 278, 999992857442640, 485763216682790),
   ((141700503155246, 154766511567991), 9, 10, 22899177671, 277, 278, 22899177671, 487545120365937),
   ((142800595664873, 153587705295232), 10, 11, 239182136030, 278, 279, 239182136030, 489716757369912),
   ((143410397068236, 152939951256189), 11, 12, 35108284034, 279, 280, 35108284034, 490914707083646),
   ((145998823795336, 150252428871467), 13, 14, 999954410629728, 281, 282, 999954410629728, 495946977827248),
   ((146451760945599, 149790865026780), 14, 15, 999999715201087, 282, 283, 999999715201087, 496818915499681),
   ((148114072222376, 148114072222376), 14, 15, 0, 282, 283, 0, 500000000000000),
   ((149790865026780, 146451760945599), 15, 16, 284798913, 283, 284, 284798913, 503181084500319),
   ((150252428871467, 145998823795336), 16, 17, 45589370272, 284, 285, 45589370272, 504053022172752),
   ((152939951256189, 143410397068236), 18, 19, 999964891715966, 286, 287, 999964891715966, 509085292916354),
   ((153587705295232, 142800595664873), 19, 20, 999760817863970, 287, 288, 999760817863970, 510283242630088),
   ((154766511567991, 141700503155246), 20, 21, 999977100822329, 288, 289, 999977100822329, 512454879634064),
   ((155741681271038, 140804956400030), 20, 21, 7142557360, 288, 289, 7142557360, 514236783317210),
   ((157044166114508, 139628614591054), 21, 22, 168067428252706, 289, 290, 168067428252706, 516596021983582),
   ((157307285580436, 139390977736986), 21, 22, 4954675202, 289, 290, 4954675202, 517072619920051),
   ((158449131844906, 138379582827758), 22, 23, 114493121101351, 290, 291, 114493121101351, 519120243698225),
   ((158596766636887, 138248814735979), 22, 23, 902617411, 290, 291, 902617411, 519384990800567),
   ((158821403828655, 138051701599998), 23, 24, 156927339, 291, 292, 156927339, 519785925583433),
   ((161319805393682, 135888616633230), 25, 26, 999535623976528, 293, 294, 999535623976528, 524213043262898),
   ((161782676639988, 135492937553712), 26, 27, 999971744885936, 294, 295, 999971744885936, 525027929407799),
   ((162893550464929, 134551675686485), 27, 28, 999999588725898, 295, 296, 999999588725898, 526973532610937),
   ((166026895006017, 131967712662886), 28, 29, 999958767201245, 296, 297, 999958767201245, 532384051393475),
   ((166771887163965, 131365471124611), 29, 30, 999998577935885, 297, 298, 999996995489250, 533657507221604),
   ((167495995797822, 130786963150927), 30, 31, 999689966046137, 298, 298, 1000000000000000, 534887094933407),
   ((168927316077537, 129647922137432), 31, 32, 999910955381900, 298, 298, 1000000000000000, 537311316593507),
   ((169605109760834, 129112228936311), 32, 33, 999969723995887, 298, 298, 1000000000000000, 538453753236838),
   ((169905253404981, 128875477503245), 33, 34, 999991171333295, 298, 298, 1000000000000000, 538958952208510),
   ((170044116045709, 128766006533759), 34, 35, 999999447548506, 298, 298, 1000000000000000, 539192589983104),
   ((170339365464067, 128533311887003), 35, 36, 999997802325558, 298, 298, 1000000000000000, 539689256662416),
   ((170543611003194, 128372405935382), 36, 37, 999992437668846, 298, 298, 1000000000000000, 540032738359413),
   ((170985413568485, 128024721383855), 37, 38, 999975264381115, 298, 298, 1000000000000000, 540775166469348),
   ((171985721840802, 127240373037393), 38, 39, 999922790704423, 298, 298, 1000000000000000, 542451843125199),
   ((174117456949159, 125590000044204), 39, 40, 998881812555622, 298, 298, 1000000000000000, 545993270169162),
   ((175201682198824, 124756168230605), 40, 41, 999996014469092, 298, 298, 1000000000000000, 547786130514393),
   ((176332268758100, 123900597704188), 41, 42, 999887902449119, 298, 298, 1000000000000000, 549634779583656),
   ((178318041198670, 122414182755463), 42, 43, 999996494957856, 298, 298, 1000000000000000, 552857288227026),
   ((179471444864981, 121562506373572), 43, 44, 999763766681365, 298, 298, 1000000000000000, 554711504633019),
   ((180450917872294, 120845595476002), 44, 45, 999844978714255, 298, 298, 1000000000000000, 556276607483030),
   ((181193513785896, 120306989241317), 45, 46, 999989153491556, 298, 298, 1000000000000000, 557455814791859),
   ((182969048984126, 119036638451285), 46, 47, 999095548542045, 298, 298, 1000000000000000, 560249108576024),
   ((183716664927805, 118508321107459), 47, 48, 999539525184882, 298, 298, 1000000000000000, 561415392563602),
   ((186235750688839, 116743415820085), 48, 49, 999807295875556, 298, 298, 1000000000000000, 565322293375179),
   ((187809012589670, 115657985419961), 49, 50, 999999465716580, 298, 298, 1000000000000000, 567737069925783),
   ((188182410546867, 115402133570234), 50, 51, 999993472585117, 298, 298, 1000000000000000, 568307546678970),
   ((190347433165790, 113933762788973), 51, 52, 999926578093866, 298, 298, 1000000000000000, 571592614160325),
   ((190866589745458, 113586024233512), 52, 53, 999948418870814, 298, 298, 1000000000000000, 572373800283350),
   ((193031329037904, 112152744629543), 53, 54, 999453033828964, 298, 298, 1000000000000000, 575606089335523),
   ((193830667559332, 111629343377971), 54, 55, 999985843022226, 298, 298, 1000000000000000, 576790860473595),
   ((194733922202670, 111044150618486), 55, 56, 999637636177182, 298, 298, 1000000000000000, 578120276934491),
   ((195028110519163, 110854142069326), 56, 57, 999999973665560, 298, 298, 1000000000000000, 578552383916479),
   ((197358611173035, 109364564304525), 57, 58, 999737025980882, 298, 298, 1000000000000000, 581952000890619),
   ((197986783996967, 108967324291927), 58, 59, 999932983334944, 298, 298, 1000000000000000, 582861947321482),
   ((200672272203535, 107291722190582), 59, 60, 999917270908994, 298, 298, 1000000000000000, 586718094576784),
   ((201250830522551, 106935106004408), 60, 61, 999999503357178, 298, 298, 1000000000000000, 587542298015552),
   ((202920005509272, 105914254967635), 61, 62, 999973550630518, 298, 298, 1000000000000000, 589908162064072),
   ((203783373479713, 105388811449716), 62, 63, 999999981152536, 298, 298, 1000000000000000, 591128011326172),
   ((206949601056726, 103475212387521), 63, 64, 999856607213107, 298, 298, 1000000000000000, 595581523707968),
   ((210145543093249, 101575648242835), 64, 65, 999998282325654, 298, 298, 1000000000000000, 600028840943260),
   ((211026076433270, 101058884125866), 65, 66, 999884121742218, 298, 298, 1000000000000000, 601244253788725),
   ((211772685065365, 100622791522098), 66, 67, 999990152053952, 298, 298, 1000000000000000, 602271697010423),
   ((216157336727932, 98104999412444), 67, 68, 999908952874045, 298, 298, 1000000000000000, 608240711006188),
   ((217392833254005, 97406016077062), 68, 69, 999997389442008, 298, 298, 1000000000000000, 609906934272299),
   ((219643649948956, 96144769220810), 69, 70, 999981450019149, 298, 298, 1000000000000000, 612924212904153),
   ((221504881145253, 95116166573795), 69, 70, 161391533969607, 298, 298, 1000000000000000, 615397732472823),
   ((221863090671055, 94918203409788), 70, 71, 999994745372385, 298, 298, 1000000000000000, 615873781981734),
   ((222756844627623, 94429371427504), 71, 72, 999999988240185, 298, 298, 1000000000000000, 617053906933447),
   ((224492679317486, 93486382011863), 72, 73, 999975358744449, 298, 298, 1000000000000000, 619336308401836),
   ((226952392413598, 92165296331264), 73, 74, 999959228251692, 298, 298, 1000000000000000, 622547793470791),
   ((227380863779852, 91936953209672), 74, 75, 999999936892592, 298, 298, 1000000000000000, 623104543836305),
   ((232142413763914, 89422777298124), 75, 76, 999375187748172, 298, 298, 1000000000000000, 629256582695659),
   ((233024810596627, 88961434121498), 76, 77, 999722658038046, 298, 298, 1000000000000000, 630389795876954),
   ((235140575677029, 87860087107117), 77, 78, 999997373408240, 298, 298, 1000000000000000, 633099698938727),
   ((241100313180846, 84816022742401), 78, 79, 999902590022884, 298, 298, 1000000000000000, 640645664237711),
   ((242516695040702, 84103026091577), 79, 80, 999997407540579, 298, 298, 1000000000000000, 642423350143873),
   ((243166947946828, 83777442504798), 80, 81, 999999999945026, 298, 298, 1000000000000000, 643236851977106),
   ((356763148029139, 32305306927019), 90, 91, 999999985949987, 298, 298, 1000000000000000, 777243155384934),
   ((357576651965103, 31980636768809), 91, 92, 999990895591020, 298, 298, 1000000000000000, 778136912590231),
   ((359354508943297, 31277183878138), 92, 93, 147928766859607, 298, 298, 1000000000000000, 780081020415335),
   ((366900320881040, 28361571604248), 96, 97, 999960005274902, 298, 298, 1000000000000000, 788227344795042),
   ((369610955895879, 27346879779727), 98, 99, 608802938788294, 298, 298, 1000000000000000, 791104700039242),
   ((370744125322482, 26925844472243), 98, 99, 233909508045157, 298, 298, 1000000000000000, 792302837713770),
   ((376895456551889, 24678733325941), 102, 103, 999999013966743, 298, 298, 1000000000000000, 798749170047926),
   ((377452229229804, 24478597063180), 103, 104, 999987717480782, 298, 298, 1000000000000000, 799327760781026),
   ((380663770734579, 23339949749875), 105, 106, 999951222323956, 298, 298, 1000000000000000, 802641502503371),
   ((382946093093393, 22547132524022), 106, 107, 999999861580524, 298, 298, 1000000000000000, 804971889521558),
   ((384126224219416, 22142208431341), 108, 109, 999989012260740, 298, 298, 1000000000000000, 806169341223591),
   ((387075841811197, 21149317229876), 110, 111, 999852516292313, 298, 298, 1000000000000000, 809133486821680),
   ((390093073604360, 20159763225999), 112, 113, 172881733848115, 298, 298, 1000000000000000, 812126433724074),
   ((391759440711748, 19623203766402), 114, 115, 999917765402031, 298, 298, 1000000000000000, 813764456467165),
   ((397728361771189, 17756374681256), 118, 119, 999919858026397, 298, 298, 1000000000000000, 819549160624605),
   ((398755865276591, 17445841053264), 119, 120, 999863287866938, 298, 298, 1000000000000000, 820528712819295),
   ((399971161144223, 17082107189532), 120, 121, 999998616468724, 298, 298, 1000000000000000, 821681961548709),
   ((404419114096402, 15785544004664), 122, 123, 29293035512026, 298, 298, 1000000000000000, 825850782802099),
   ((408871988757754, 14533101384047), 128, 129, 999999212096908, 298, 298, 1000000000000000, 829955884063701),
   ((410091870201023, 14195168017005), 131, 132, 999971415597472, 298, 298, 1000000000000000, 831072724835898),
   ((412457703159422, 13546852683202), 133, 134, 999998013713671, 298, 298, 1000000000000000, 833228114315803),
   ((413281973614362, 13324892509775), 134, 135, 999972933257646, 298, 298, 1000000000000000, 833973189803412),
   ((417138311117397, 12314957084613), 135, 136, 721109498985038, 298, 298, 1000000000000000, 837416261692673),
   ((418048238396615, 12084031228283), 136, 137, 999371840944417, 298, 298, 1000000000000000, 838217614116777),
   ((421447616173042, 11243169044574), 138, 139, 999999513839836, 298, 298, 1000000000000000, 841178596280555),
   ((421879879702174, 11138951534729), 140, 141, 999836970352224, 298, 298, 1000000000000000, 841551054309888),
   ((423209158344973, 10820922913206), 141, 142, 999915840481753, 298, 298, 1000000000000000, 842692736563572),
   ((424394559038555, 10544839137189), 142, 143, 428992442694218, 298, 298, 1000000000000000, 843699562574389),
   ((427626366416924, 9813492733518), 145, 146, 999704881328604, 298, 298, 1000000000000000, 846412485869080),
   ((428407443187820, 9642099848992), 146, 147, 999975874617172, 298, 298, 1000000000000000, 847060113581317),
   ((431692474763794, 8945456048043), 147, 148, 999948128097912, 298, 298, 1000000000000000, 849747595070727),
   ((432262930379002, 8827914425052), 148, 149, 999999797471841, 298, 298, 1000000000000000, 850209135312818),
   ((434678172051853, 8339988961902), 149, 150, 841957057011859, 298, 298, 1000000000000000, 852148644343968),
   ((438586407080200, 7585555115701), 151, 152, 523557530190964, 298, 298, 1000000000000000, 855234412627443),
   ((439751945596987, 7366405703628), 151, 152, 171415680101133, 298, 298, 1000000000000000, 856145906003946),
   ((442544215494520, 6861414028044), 154, 155, 999964690469796, 298, 298, 1000000000000000, 858299528466089),
   ((443723575342850, 6657398199729), 155, 156, 999839729612911, 298, 298, 1000000000000000, 859195232132727),
   ((445288865140584, 6394805683678), 156, 157, 998399251979994, 298, 298, 1000000000000000, 860371765805670),
   ((447142718270807, 6093139375008), 159, 160, 999966670079314, 298, 298, 1000000000000000, 861751191833786),
   ((450365581691441, 5593726957605), 161, 162, 999093195834501, 298, 298, 1000000000000000, 864111742170208),
   ((452213876852045, 5318765811786), 163, 164, 999997230718291, 298, 298, 1000000000000000, 865448331469237),
   ((454008736820720, 5068093172589), 163, 164, 507173250071502, 298, 298, 1000000000000000, 866721770412371),
   ((457548430172031, 4586974209563), 166, 167, 999772893609527, 298, 298, 1000000000000000, 869213295532566),
   ((459224874998553, 4371046089449), 167, 168, 956444727352540, 298, 298, 1000000000000000, 870375410125998),
   ((459967267254803, 4276932705083), 168, 169, 999977753110659, 298, 298, 1000000000000000, 870887776330672),
   ((460310744092434, 4233593734051), 169, 170, 999993520829403, 298, 298, 1000000000000000, 871124523206036),
   ((460807410291280, 4171039023133), 171, 172, 999998391366224, 298, 298, 1000000000000000, 871466688371835),
   ((461041049854216, 4141647126960), 172, 173, 999994440521272, 298, 298, 1000000000000000, 871627595997563),
   ((461546262058969, 4078253256057), 173, 174, 999981780864741, 298, 298, 1000000000000000, 871975292906293),
   ((462688785142025, 3936142038957), 174, 175, 999942854818054, 298, 298, 1000000000000000, 872759721273472),
   ((465113656859159, 3643784786301), 175, 176, 999168830913045, 298, 298, 1000000000000000, 874410693011023),
   ((466342723091861, 3498045993903), 176, 177, 999997023535642, 298, 298, 1000000000000000, 875243834315970),
   ((467618632339745, 3352887037912), 177, 178, 999915852509647, 298, 298, 1000000000000000, 876099527373900),
   ((473061198774762, 2771413243182), 181, 182, 999991715028908, 298, 298, 1000000000000000, 879693021283503),
   ((475028581838322, 2580069608005), 182, 183, 999305872999619, 298, 298, 1000000000000000, 880963728268048),
   ((475853863733244, 2502778858153), 183, 184, 999645053051703, 298, 298, 1000000000000000, 881492305340287),
   ((480347308660758, 2100787604088), 185, 186, 999999589210474, 298, 298, 1000000000000000, 884342014685140),
   ((480755294896292, 2066210200030), 186, 187, 999994906443408, 298, 298, 1000000000000000, 884597873908996),
   ((483113267667132, 1873278909069), 187, 188, 999942428501424, 298, 298, 1000000000000000, 886066257230857),
   ((486017039125904, 1653719547181), 189, 190, 999567000235354, 298, 298, 1000000000000000, 887847482003076),
   ((487847999115466, 1525091433934), 191, 192, 999711664484503, 298, 298, 1000000000000000, 888955904167726),
   ((490088034865343, 1378440643188), 192, 193, 227942088499570, 298, 298, 1000000000000000, 890295898228784),
   ((491326121680480, 1299890915182), 194, 195, 999945977455634, 298, 298, 1000000000000000, 891032766228362),
   ((496552437999655, 1006669613069), 197, 198, 999978477700815, 298, 298, 1000000000000000, 894085756341118),
   ((497462666195212, 959790853231), 198, 199, 999999985174564, 298, 298, 1000000000000000, 894611188578654),
   ((500794530461489, 794530461489), 199, 200, 999882243025627, 298, 298, 1000000000000000, 896525011299405),
   ((504140876259519, 643751601501), 200, 201, 999998584968004, 298, 298, 1000000000000000, 898424352488403),
   ((505059731538682, 605499925267), 201, 202, 999904221719789, 298, 298, 1000000000000000, 898941157642334),
   ((510385141790341, 411372555639), 203, 204, 999923839315226, 298, 298, 1000000000000000, 901895053822605),
   ((511661163741996, 370757964151), 204, 205, 999997809526554, 298, 298, 1000000000000000, 902593986685666),
   ((513979930262643, 302837944174), 205, 206, 999981337046038, 298, 298, 1000000000000000, 903855249975954),
   ((515890515592123, 253835170846), 206, 207, 998922150584065, 298, 298, 1000000000000000, 904884046800686),
   ((518945912879776, 185901637839), 209, 210, 999978990093923, 298, 298, 1000000000000000, 906513645744023),
   ((521451203087772, 140287784034), 210, 211, 999965140212225, 298, 298, 1000000000000000, 907834711628729),
   ((521886713250439, 133234307108), 211, 212, 999999946255582, 298, 298, 1000000000000000, 908063046925451),
   ((526715443557197, 66528432288), 212, 213, 999462029140545, 298, 298, 1000000000000000, 910577470891061),
   ((527607944041073, 56456271390), 213, 214, 999760751298255, 298, 298, 1000000000000000, 911038829374345),
   ((529744943628934, 34729160514), 214, 215, 999997719592467, 298, 298, 1000000000000000, 912139919834590),
   ((535736885921146, 2631222980), 215, 216, 999914965380934, 298, 298, 1000000000000000, 915184037886997),
   ((537155551468383, 228566341), 216, 217, 999997735905757, 298, 298, 1000000000000000, 915896974645575),
   ((537806031471203, 0), 216, 217, 0, 298, 298, 1000000000000000, 916222557495202)]


theorem check_pointsLo :
    pointsLo.all (testLo 1000000000000000 352680458230000 pointsLo) = true := by
  decide +kernel

theorem check_pointsUp :
    pointsUp.all (testUp 1000000000000000 352680458240000 pointsUp) = true := by
  decide +kernel

theorem numerical_bounds :
    35268045823 / 100000000000 ≤ answer (3/4) ∧
    answer (3/4) ≤ 35268045824 / 100000000000 := by
  obtain ⟨hl, l⟩ := checked_lo (by norm_num) pointsLo (by intro hh; cases hh) check_pointsLo
  obtain ⟨hu, u⟩ := checked_up (by norm_num) pointsUp (by intro hh; cases hh) check_pointsUp
  have hlo := lower_value l hl
  have hup := upper_value u hu
  exact ⟨le_trans (by norm_num) hlo, le_trans hup (by norm_num)⟩

end OMARen

open OMARen

theorem OMA.solution : type_of% @OMA.S_renault_hidden_two_state_markov_game_value.main := by
  have h := (series_value (p := 3/4) (by norm_num) (by norm_num)).2
  have hcoeff : 2 * radius (3/4) + 1 = 5 := by norm_num [radius]
  rw [hcoeff] at h
  exact ⟨numerical_bounds, h, fun _ hp hp' => series_value hp hp'⟩
