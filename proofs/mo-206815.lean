import OMAStatements.S_mo_206815

/-!
# A polynomial reduction for both prime shuffles

Source https://mathoverflow.net/questions/206815

We use the usual 3-SAT independent-set construction (one vertex per
literal occurrence), with the classical NP-completeness of 3-SAT as
background. We pad the conflict graph with looped dummy vertices, so
every slot occurs equally often as exponent. Two short intervals of
primes then separate every admissible selection from every selection
with a conflict. The choice of primes uses Chebyshev's lower bound.
Only integer powers enter the construction. Logarithms are used just
to prove separation.
-/

open OMA.S_mo_206815 Real Finset
namespace PrimeLabels
noncomputable section

theorem verify (J : Type) [Fintype J] (K U : ℕ) (f g : J → ℕ) (_hK : 0 < K)
    (h : ∀ i, 2 ≤ f i ∧ f i ≤ 2^U) :
    ((∏ i, f i ^ g i) < K ↔ clipped K f g < K) ∧
      clipped K f g ≤ 2 ^ (Fintype.card J * U * (Nat.log 2 K + 1)) := by
  let t := Nat.log 2 K + 1
  let c (i : J) := f i ^ min (g i) t
  have hf (i : J) : 0 < f i := lt_of_lt_of_le (by decide) (h i).1
  have hc (i : J) : 1 ≤ c i := Nat.pow_pos (hf i)
  constructor
  · constructor
    · exact fun he => lt_of_le_of_lt
        (prod_le_prod' (fun i _ => Nat.pow_le_pow_right (hf i) (min_le_left _ t))) he
    · intro he
      have hg (i : J) : g i ≤ t := by
        by_contra! hgt
        have hu : K < 2^t := Nat.lt_pow_succ_log_self (by decide) _
        have hi : c i ≤ clipped K f g :=
          single_le_prod' (f := c) (fun j _ => hc j) (mem_univ i)
        unfold c at hi
        rw [min_eq_right hgt.le] at hi
        exact (hu.trans_le ((Nat.pow_le_pow_left (h i).1 _).trans hi)).not_ge he.le
      simpa only [clipped,show Nat.log 2 K + 1 = t by rfl,min_eq_left (hg _)] using he
  · calc
      _ ≤ ∏ _ : J, (2^U)^t := by
        apply prod_le_prod'
        intro i _
        exact (Nat.pow_le_pow_left (h i).2 _).trans
          (Nat.pow_le_pow_right (by positivity) (min_le_right _ _))
      _ = _ := by rw [prod_const, card_univ, ← pow_mul, ← pow_mul]; unfold t; ring_nf

theorem log_size {x : ℝ} (hx : 1024 ≤ x) : log x ≤ x / 64 := by
  have hp : 0 < x := by linarith
  have h := log_le_sub_one_of_pos (show 0 < x/2^7 by positivity)
  rw [log_div hp.ne' (by positivity), log_pow] at h
  norm_num at h
  linarith [Real.log_two_lt_d9]

theorem enough_real {x : ℝ} (hx : 1024 ≤ x) :
    4*x^3 ≤ (x^4 * log 2 - log (x^4 + 1)) / log (x^4) := by
  have hx' : 1 < x := by linarith
  have hpow : 1 ≤ x^4 := one_le_pow₀ hx'.le
  have hmul : x^4 + 1 ≤ x^5 := by
    rw [pow_succ]
    nlinarith only [hpow,hx]
  have he := log_le_log (by positivity) hmul
  rw [log_pow] at he
  apply (le_div_iff₀ (log_pos (one_lt_pow₀ hx' (by decide)))).mpr
  rw [log_pow]
  have hb := log_size hx
  have h2 : (1 : ℝ)/2 ≤ log 2 := by linarith [Real.log_two_gt_d9]
  have hx4 : x ≤ x^4 := le_self_pow₀ hx'.le (by decide)
  norm_num at he ⊢
  linarith [mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ x^3),
    mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ x^4)]

theorem enough {t : ℕ} (ht : 1024 ≤ t) : 4*t^3 ≤ Nat.primeCounting (t^4) := by
  have h := Chebyshev.pi_ge (t^4)
  push_cast at h
  exact_mod_cast (enough_real (show 1024 ≤ (t : ℝ) by exact_mod_cast ht)).trans h

end

/-! ## Finding two bands of primes -/

noncomputable section

theorem find_band {t : ℕ} (ht : 1024 ≤ t) (V : Type) [Fintype V] (hn : Fintype.card V ≤ t) :
    Nonempty (Band V t) := by
  let S := Nat.primesLE (t^4) \ range (t^3)
  let D := range (t^2+1)
  let f (x : ℕ) := x / t^2
  have hp : 0 < t := by omega
  have h2 : 0 < t^2 := by positivity
  have hS : 3*t^3 ≤ S.card := by
    have he := le_card_sdiff (range (t^3)) (Nat.primesLE (t^4))
    rw [card_range, Nat.primesLE_card_eq_primeCounting] at he
    have hb := enough ht
    unfold S
    omega
  have hf (x) (hx : x ∈ S) : f x ∈ D := by
    have he := (Nat.mem_primesLE.mp (mem_sdiff.mp hx).1).1
    rw [show t^4 = t^2*t^2 by ring] at he
    apply mem_range.mpr
    exact Nat.lt_succ_of_le ((Nat.div_le_div_right he).trans_eq (Nat.mul_div_cancel _ h2))
  have hD : D.card * Fintype.card V < S.card := by
    unfold D
    rw [card_range]
    apply (Nat.mul_le_mul_left (t^2+1) hn).trans_lt
    have ht3 : t ≤ t^3 := le_self_pow₀ (by omega) (by decide)
    nlinarith
  obtain ⟨i,_,hi⟩ := exists_lt_card_fiber_of_mul_lt_card_of_maps_to hf hD
  let A := S.filter (fun x => f x = i)
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (α := V) (β := A) (by rw [Fintype.card_coe]; exact hi.le)
  let lo := max (t^3) (i*t^2)
  let up := min (t^4) (i*t^2+t^2)
  have good {x : ℕ} (hx : x ∈ A) : x.Prime ∧ lo ≤ x ∧ x ≤ up := by
    simp only [A,S,mem_filter,mem_sdiff, Nat.mem_primesLE, mem_range, not_lt] at hx
    obtain ⟨⟨⟨h1,hp'⟩,h3⟩,he⟩ := hx
    unfold lo up
    rw [← he]
    exact ⟨hp',max_le h3 (Nat.div_mul_le_self _ _),
      le_min h1 (Nat.lt_div_mul_add h2).le⟩
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < A.card from (Nat.zero_le _).trans_lt hi)
  have ho := (good hx).2.1.trans (good hx).2.2
  refine ⟨⟨lo,up,le_max_left _ _,ho,min_le_left _ _,?_,fun v => (e v).val,?_,
    fun v => (good (e v).property).1,fun v => (good (e v).property).2⟩⟩
  · exact (min_le_right _ _).trans (Nat.add_le_add_right (le_max_right _ _) _)
  · exact fun _ _ he => e.injective (Subtype.ext he)

variable {m : ℕ}
theorem big (m : ℕ) : 1024 ≤ scale m := by
  exact Nat.le_mul_of_pos_right _ (by positivity : 0 < (m + 1)^2)

theorem many (m : ℕ) : Fintype.card (Slot m) ≤ scale m := by
  simp [Slot,Occ,scale]
  nlinarith

theorem bands (m : ℕ) : Nonempty (Low m) ∧ Nonempty (High m) := by
  have hs : scale m ≤ scale m ^ 2 := le_self_pow₀ ((by decide : 1 ≤ 1024).trans (big m)) (by decide)
  exact ⟨find_band (big m) _ (many m),find_band ((big m).trans hs) _ ((many m).trans hs)⟩

theorem bounds (L : Low m) (H : High m) :
    2 ≤ L.lo ∧ L.hi < H.lo ∧ H.hi ≤ (scale m)^8 := by
  have ht := big m
  have h := H.lower
  have h' := H.upper
  rw [← pow_mul] at h h'
  exact ⟨le_trans (by omega : 2 ≤ scale m)
      ((le_self_pow₀ (by omega) (by decide : (3:ℕ) ≠ 0)).trans L.lower),
    L.upper.trans_lt ((pow_lt_pow_right₀ (by omega) (by decide : 4 < 2*3)).trans_le h),h'⟩

theorem price_ok (L : Low m) (H : High m) :
    Function.Injective (price L H) ∧ (∀ i, (price L H i).Prime ∧ price L H i ≤ scale m ^ 8) := by
  have hb := bounds L H
  have lt (i j) : L.val i < H.val j := (L.fits _).2.trans_lt (hb.2.1.trans_le (H.fits _).1)
  constructor
  · intro i j he
    unfold price at he
    split at he <;> split at he
    · exact H.inj he
    · exact ((lt j i).ne he.symm).elim
    · exact ((lt i j).ne he).elim
    · exact L.inj he
  · intro i
    unfold price
    split
    · exact ⟨H.prime _,(H.fits _).2.trans hb.2.2⟩
    · exact ⟨L.prime _,(lt i i).le.trans ((H.fits _).2.trans hb.2.2)⟩

end

/-! ## Encoding 3-SAT by conflict edges -/

noncomputable section
variable {m : ℕ} {F : Formula m} {σ : Equiv.Perm (Slot m)}

def index : Slot m → Occ m
  | .inl x => x
  | .inr x => x

theorem index_neighbor (F : Formula m) (v : Slot m) (j : Occ m) :
    index (neighbor F v j) = j := by
  cases v with
  | inl i => simp only [neighbor]; split <;> rfl
  | inr i => rfl

theorem distinct (F : Formula m) : Function.Injective (pairs F) ∧ Function.Injective (triples F) := by
  constructor
  · rintro ⟨v,i⟩ ⟨w,j⟩ h
    have he := congrArg (fun x => index x.1) h
    simp only [pairs,index_neighbor] at he
    exact Prod.ext (congrArg Prod.snd h) he
  · rintro ⟨v,i⟩ ⟨w,j⟩ h
    have he := congrArg (fun x => index x.1) h
    simp only [triples,index_neighbor] at he
    exact Prod.ext (congrArg (fun x => x.2.1) h) he

def Good (F : Formula m) (σ : Equiv.Perm (Slot m)) : Prop :=
  ∀ v j, marked (σ v) = true → marked (σ (neighbor F v j)) ≠ true

theorem actual (h : Good F σ) (v : Slot m) (hv : marked (σ v) = true) :
    v = .inl (index v) := by
  cases v with
  | inl i => rfl
  | inr i => exact (h _ i hv hv).elim

theorem separate (h : Good F σ) {i j : Occ m}
    (hi : marked (σ (.inl i)) = true) (hj : marked (σ (.inl j)) = true) :
    ¬ conflict F i j := by
  intro he
  apply h _ j hi
  simpa [neighbor,he] using hj

theorem recover (h : Good F σ) : sat F := by
  let u (i : Fin m) := σ.symm (.inl (i,0))
  let w (i : Fin m) := index (u i)
  have hu (i) : marked (σ (u i)) = true := by simp [u,marked]
  have he (i) : u i = .inl (w i) := actual h _ (hu i)
  have hw (i) : marked (σ (.inl (w i))) = true := by rw [← he]; exact hu i
  have hc (i j) : ¬ conflict F (w i) (w j) := separate h (hw i) (hw j)
  have hf : Function.Injective (fun i => (w i).1) := by
    intro i j hij
    have eq : w i = w j := by_contra fun hn => hc i j (.inl ⟨hij,hn⟩)
    have eq' : u i = u j := by rw [he,he,eq]
    exact congrArg Prod.fst (Sum.inl.inj (σ.symm.injective eq'))
  classical
  let x (r : ℕ) := decide (∃ i, F (w i) = (r,true))
  refine ⟨x,fun i => ?_⟩
  obtain ⟨k,hk⟩ := Finite.surjective_of_injective hf i
  change (w k).1 = i at hk
  refine ⟨(w k).2,?_⟩
  rw [← hk, Prod.mk.eta]
  cases hb : (F (w k)).2 with
  | true =>
    apply decide_eq_true
    exact ⟨k,Prod.ext rfl hb⟩
  | false =>
    apply decide_eq_false
    rintro ⟨j,hj⟩
    apply hc j k
    right
    rw [hj,hb]
    exact ⟨rfl,Ne.symm Bool.false_ne_true⟩

def switch (w : Fin m → Fin 3) : Slot m → Slot m
  | .inl (i,j) => .inl (i,Equiv.swap (w i) 0 j)
  | .inr x => .inr x

theorem switch_twice (w : Fin m → Fin 3) (v : Slot m) : switch w (switch w v) = v := by
  rcases v with ⟨i,j⟩|i
  · simp [switch]
  · rfl

theorem realize (h : sat F) : ∃ σ, Good F σ := by
  obtain ⟨x,hx⟩ := h
  choose w hw using hx
  let τ : Equiv.Perm (Slot m) := ⟨switch w,switch w,switch_twice w,switch_twice w⟩
  have hi (i : Fin m) (j : Fin 3) (he : marked (τ (.inl (i,j))) = true) : j = w i := by
    change marked (switch w (.inl (i,j))) = true at he
    simp [switch,marked] at he
    apply (Equiv.swap (w i) 0).injective
    rw [he,Equiv.swap_apply_left]
  refine ⟨τ,?_⟩
  rintro (⟨i,j⟩|v) ⟨k,l⟩ hv hn
  · have hij := hi i j hv
    simp only [neighbor] at hn
    split at hn
    next he =>
      have hkl := hi k l hn
      subst j l
      rcases he with ⟨he,hn⟩|⟨he,hn⟩
      · change i = k at he
        subst k
        exact hn rfl
      · apply hn
        rw [← hw,← hw,he]
    next => exact Bool.false_ne_true hn
  · exact Bool.false_ne_true hv

end

/-! ## Bounds for the two bands -/

noncomputable section

structure Tight (t a A b B : ℝ) : Prop where
  ht : 1024 ≤ t
  ha : t^3 ≤ a
  haA : a ≤ A
  hA : A ≤ t^4
  hAs : A ≤ a+t^2
  hb : t^6 ≤ b
  hbB : b ≤ B
  hB : B ≤ t^8
  hBs : B ≤ b+t^4

theorem tight {m : ℕ} (L : Low m) (H : High m) :
    Tight (scale m) L.lo L.hi H.lo H.hi := by
  have h1 := H.lower
  have h2 := H.upper
  have h3 := H.short
  rw [← pow_mul] at h1 h2 h3
  constructor
  · exact_mod_cast big m
  · exact_mod_cast L.lower
  · exact_mod_cast L.order
  · exact_mod_cast L.upper
  · exact_mod_cast L.short
  · exact_mod_cast h1
  · exact_mod_cast H.order
  · exact_mod_cast h2
  · exact_mod_cast h3

variable {a A b B t : ℝ} {e : ℕ}

theorem Tight.gt (h : Tight t a A b B) : 1 < t := by linarith [h.ht]
theorem Tight.pos (h : Tight t a A b B) : 0 < t := zero_lt_one.trans h.gt
theorem Tight.lo (h : Tight t a A b B) : 1 ≤ a :=
  (one_le_pow₀ h.gt.le).trans h.ha
theorem Tight.hi (h : Tight t a A b B) : 1 ≤ b :=
  (one_le_pow₀ h.gt.le).trans h.hb

theorem Tight.log_t (h : Tight t a A b B) : 1 ≤ log t := by
  have he := log_le_log (by norm_num : (0:ℝ) < 2^2)
    (by linarith [h.ht] : (2:ℝ)^2 ≤ t)
  rw [log_pow] at he
  norm_num at he
  linarith [Real.log_two_gt_d9]

theorem Tight.log_A (h : Tight t a A b B) : log A ≤ 4 * log t := by
  simpa only [log_pow,Nat.cast_ofNat] using log_le_log
    (zero_lt_one.trans_le (h.lo.trans h.haA)) h.hA

theorem Tight.log_B (h : Tight t a A b B) : log B ≤ 8 * log t := by
  simpa only [log_pow,Nat.cast_ofNat] using log_le_log
    (zero_lt_one.trans_le (h.hi.trans h.hbB)) h.hB

theorem Tight.log_gap (h : Tight t a A b B) : log a + 2 * log t ≤ log b := by
  have he := log_le_log (zero_lt_one.trans_le h.lo) (h.haA.trans h.hA)
  have ht := h.pos
  have hf := log_le_log (by positivity) h.hb
  rw [log_pow] at he hf
  norm_num at he hf
  linarith

theorem Tight.log_change (h : Tight t a A b B) : t * (log A - log a) ≤ log t := by
  have ha := zero_lt_one.trans_le h.lo
  have hA := ha.trans_le h.haA
  have e := log_le_sub_one_of_pos (div_pos hA ha)
  rw [log_div hA.ne' ha.ne'] at e
  apply (mul_le_mul_of_nonneg_left e h.pos.le).trans
  apply le_trans _ h.log_t
  rw [show A/a - 1 = (A-a)/a by rw [sub_div,div_self ha.ne']]
  rw [← mul_div_assoc, div_le_iff₀ ha]
  nlinarith only [mul_le_mul_of_nonneg_left h.hAs h.pos.le,h.ha]

theorem Tight.small (h : Tight t a A b B) (he : e = 1 ∨ e = 2) :
    t * A^e ≤ b^e := by
  have ht := h.pos
  have hA := zero_lt_one.trans_le (h.lo.trans h.haA)
  calc
    _ ≤ t * (t^4)^e := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hA.le h.hA _) ht.le
    _ ≤ (t^6)^e := by
      rw [← pow_mul, ← pow_mul, ← pow_succ']
      exact pow_le_pow_right₀ h.gt.le (by omega)
    _ ≤ _ := pow_le_pow_left₀ (by positivity) h.hb _

theorem Tight.spread (h : Tight t a A b B) (he : e = 1 ∨ e = 2) :
    t * (B^e - b^e) ≤ 3 * b^e := by
  have h1 : t * (B-b) ≤ b := by
    have he' : t^5 ≤ t^6 := pow_le_pow_right₀ h.gt.le (by decide)
    nlinarith only [h.hb,he',mul_le_mul_of_nonneg_left h.hBs h.pos.le]
  have h2 : B ≤ 2*b := by
    nlinarith only [h1,mul_nonneg (sub_nonneg.mpr h.hbB) (sub_nonneg.mpr h.gt.le)]
  rcases he with rfl|rfl
  · simp only [pow_one]
    linarith [h.hi]
  · have hp := zero_lt_one.trans_le h.hi
    have hq := hp.trans_le h.hbB
    have h3 := mul_le_mul_of_nonneg_right h1 (show 0 ≤ B+b by positivity)
    nlinarith only [h3,mul_le_mul_of_nonneg_left h2 hp.le]

end

/-! ## The strict gap and the binary output length -/

noncomputable section
variable {a A b B t x : ℝ} {e : ℕ} {m : ℕ}

theorem Tight.error_high (h : Tight t a A b B) (he : e = 1 ∨ e = 2) :
    t * (B^e * log A - b^e * log a) ≤ 13 * (b^e * log t) := by
  have hb := zero_lt_one.trans_le h.hi
  have h1 := mul_le_mul_of_nonneg_right (h.spread he) (log_nonneg (h.lo.trans h.haA))
  have h2 := mul_le_mul_of_nonneg_left h.log_A (pow_nonneg hb.le e)
  have h3 := mul_le_mul_of_nonneg_left h.log_change (pow_nonneg hb.le e)
  linarith only [h1,h2,h3]

theorem Tight.error_low (h : Tight t a A b B) (he : e = 1 ∨ e = 2) :
    t * (A^e * log B) ≤ 8 * (b^e * log t) := by
  have h1 := mul_le_mul_of_nonneg_right (h.small he) (log_nonneg (h.hi.trans h.hbB))
  have h2 := mul_le_mul_of_nonneg_left h.log_B (pow_nonneg (zero_le_one.trans h.hi) e)
  linarith only [h1,h2]

/-- Even the simultaneous error on all factors is smaller than the
additional log cost from just one conflict. -/
theorem Tight.gap (h : Tight t a A b B) (he : e = 1 ∨ e = 2) (hx : 183 * x^2 ≤ t) :
    3*x^2 * (B^e * log A) + 18*x^2 * (A^e * log B) <
      3*x^2 * (b^e * log a) + 2 * (b^e * log t) := by
  have hp := pow_pos (zero_lt_one.trans_le h.hi) e
  have hq := mul_pos hp (log_pos h.gt)
  have h1 := mul_le_mul_of_nonneg_left (h.error_high he) (sq_nonneg x)
  have h2 := mul_le_mul_of_nonneg_left (h.error_low he) (sq_nonneg x)
  have h3 := mul_le_mul_of_nonneg_right hx hq.le
  have h4 := mul_pos h.pos hq
  apply lt_of_mul_lt_mul_left _ h.pos.le
  linarith only [h1,h2,h3,h4]

theorem bit_bound (L : Low m) (H : High m) (e : ℕ) (he : e ∈ ({1,2} : Finset ℕ)) :
    threshold L H e ≤ 2 ^ (21*m^2 * (scale m)^24 + 1) := by
  have h := bounds L H
  let u := scale m ^ 8
  have hu : 0 < u := by unfold u; have := big m; positivity
  have hH : H.hi ≤ u := h.2.2
  have hL : L.hi ≤ u := h.2.1.le.trans (H.order.trans hH)
  have he' : e ≤ 2 := by simp at he; omega
  have hn (y z k : ℕ) (hy : y ≤ u) (hz : z ≤ u) :
      y^(k*z^e) ≤ 2^(k*(scale m)^24) := by
    have hb := hy.trans (Nat.lt_two_pow_self (n := u)).le
    have hw := (Nat.pow_le_pow_left hz e).trans (Nat.pow_le_pow_right hu he')
    calc
      _ ≤ (2^u)^(k*z^e) := Nat.pow_le_pow_left hb _
      _ ≤ (2^u)^(k*u^2) := Nat.pow_le_pow_right (by positivity) (Nat.mul_le_mul_left k hw)
      _ = _ := by
        have heq (v : ℕ) : v^8 * (k * (v^8)^2) = k * v^24 := by ring
        rw [← pow_mul,show u * (k*u^2) = k * scale m^24 from heq (scale m)]
  unfold threshold
  have hm := Nat.mul_le_mul (hn _ _ (3*m^2) hL hH) (hn _ _ (18*m^2) hH hL)
  rw [← pow_add,show 3*m^2*scale m^24 + 18*m^2*scale m^24 = 21*m^2*scale m^24 by ring] at hm
  rw [pow_succ 2 (21*m^2 * (scale m)^24)]
  have : 0 < 2^(21*m^2 * (scale m)^24) := by positivity
  omega

end

/-! ## Logarithms of the products -/

noncomputable section

abbrev Edge (m : ℕ) := Slot m × Occ m
variable {m : ℕ}

theorem mark_sum (σ : Equiv.Perm (Slot m)) (x : ℝ) :
    (∑ u : Edge m, if marked (σ u.1) then x else 0) = 3*(m:ℝ)^2*x := by
  rw [Fintype.sum_prod_type]
  rw [Equiv.sum_comp σ (fun v => ∑ _ : Occ m, if marked v then x else 0)]
  rw [Fintype.sum_sum_type]
  simp [Occ,Fintype.sum_prod_type,marked]
  ring

theorem edge_sum (m : ℕ) (x : ℝ) :
    (∑ _ : Edge m, x) = 18*(m:ℝ)^2*x := by
  simp [Edge,Slot,Occ]
  left
  ring

variable (L : Low m) (H : High m) (F : Formula m) (σ : Equiv.Perm (Slot m)) (e : ℕ)

def product : ℕ :=
  ∏ u : Edge m, price L H (σ (neighbor F u.1 u.2)) ^ (price L H (σ u.1) ^ e)

def term (u : Edge m) : ℝ :=
  (price L H (σ u.1) : ℝ)^e * log (price L H (σ (neighbor F u.1 u.2)))

def bound : ℕ :=
  L.hi ^ (3*m^2 * H.hi^e) * H.hi ^ (18*m^2 * L.hi^e)

theorem pos_price (i : Slot m) : (1:ℝ) ≤ price L H i := by
  exact_mod_cast ((price_ok L H).2 i).1.one_lt.le

theorem pos_product : (0:ℝ) < product L H F σ e := by
  apply Nat.cast_pos.mpr
  exact prod_pos fun i _ => pow_pos ((price_ok L H).2 _).1.pos _

theorem log_product : log (product L H F σ e) = ∑ u : Edge m, term L H F σ e u := by
  unfold product
  rw [Nat.cast_prod,Real.log_prod]
  · apply sum_congr rfl
    intro u _
    simp only [Nat.cast_pow, log_pow,term]
  · intro u _
    exact (Nat.cast_pos.mpr (pow_pos ((price_ok L H).2 _).1.pos _)).ne'

theorem pos_bound : (0:ℝ) < bound L H e := by
  have h := bounds L H
  have h1 := L.order
  have h2 := H.order
  unfold bound
  exact_mod_cast Nat.mul_pos (Nat.pow_pos (by omega)) (Nat.pow_pos (by omega))

theorem log_bound :
    log (bound L H e) = 3*(m:ℝ)^2 * ((H.hi:ℝ)^e * log L.hi) +
      18*(m:ℝ)^2 * ((L.hi:ℝ)^e * log H.hi) := by
  have h := bounds L H
  have h1 := L.order
  have h2 := H.order
  have hl : 0 < L.hi := by omega
  have hh : 0 < H.hi := by omega
  unfold bound
  rw [Nat.cast_mul,log_mul (by positivity) (by positivity),Nat.cast_pow,Nat.cast_pow,
    log_pow,log_pow]
  push_cast
  ring

end

/-! ## Cost of one conflict -/

noncomputable section
variable {m : ℕ} (L : Low m) (H : High m) {F : Formula m} {σ : Equiv.Perm (Slot m)} (e : ℕ)

theorem large_label {v : Slot m} (hv : marked v = true) :
    (H.lo : ℝ) ≤ price L H v ∧ (price L H v : ℝ) ≤ H.hi := by
  unfold price
  rw [if_pos hv]
  exact_mod_cast H.fits v

theorem small_label {v : Slot m} (hv : marked v ≠ true) :
    (L.lo : ℝ) ≤ price L H v ∧ (price L H v : ℝ) ≤ L.hi := by
  unfold price
  rw [if_neg hv]
  exact_mod_cast L.fits v

theorem labels (v : Slot m) :
    (L.lo : ℝ) ≤ price L H v ∧ (price L H v : ℝ) ≤ H.hi := by
  have he : (L.hi : ℝ) ≤ H.lo := by exact_mod_cast (bounds L H).2.1.le
  by_cases hv : marked v = true
  · obtain ⟨h1,h2⟩ := large_label L H hv
    exact ⟨(tight L H).haA.trans (he.trans h1),h2⟩
  · obtain ⟨h1,h2⟩ := small_label L H hv
    exact ⟨h1,h2.trans (he.trans (tight L H).hbB)⟩

theorem cost_upper (h : Good F σ) (u : Edge m) :
    term L H F σ e u ≤ (if marked (σ u.1) then (H.hi:ℝ)^e * log L.hi else 0) +
      (L.hi:ℝ)^e * log H.hi := by
  have hL := (tight L H).lo.trans (tight L H).haA
  have hH := (tight L H).hi.trans (tight L H).hbB
  have hp := log_nonneg (pos_price L H (σ (neighbor F u.1 u.2)))
  have hq := zero_lt_one.trans_le (pos_price L H (σ (neighbor F u.1 u.2)))
  unfold term
  split
  next he =>
    apply le_add_of_le_of_nonneg _ (mul_nonneg (by positivity) (log_nonneg hH))
    exact mul_le_mul (pow_le_pow_left₀ (by positivity) (labels L H _).2 _)
      (log_le_log hq (small_label L H (h u.1 u.2 he)).2) hp (by positivity)
  next he =>
    rw [zero_add]
    exact mul_le_mul (pow_le_pow_left₀ (by positivity) (small_label L H he).2 _)
      (log_le_log hq (labels L H _).2) hp (by positivity)

theorem good_le (h : Good F σ) : product L H F σ e ≤ bound L H e := by
  have he := sum_le_sum (s := univ) (fun u _ => cost_upper L H e h u)
  rw [sum_add_distrib,mark_sum,edge_sum,← log_product,← log_bound] at he
  exact_mod_cast (log_le_log_iff (pos_product L H F σ e) (pos_bound L H e)).mp he

def base (σ : Equiv.Perm (Slot m)) (u : Edge m) :=
  if marked (σ u.1) then (H.lo:ℝ)^e * log L.lo else 0

theorem floor_le (F : Formula m) (σ : Equiv.Perm (Slot m)) (u : Edge m) :
    base L H e σ u ≤ term L H F σ e u := by
  unfold base term
  have ha := (tight L H).lo
  split
  next he =>
    exact mul_le_mul (pow_le_pow_left₀ (by positivity) (large_label L H he).1 _)
      (log_le_log (zero_lt_one.trans_le ha) (labels L H _).1) (log_nonneg ha) (by positivity)
  next =>
    exact mul_nonneg (by positivity) (log_nonneg (pos_price L H _))

theorem conflict_extra (F : Formula m) (σ : Equiv.Perm (Slot m)) (u : Edge m)
    (h1 : marked (σ u.1) = true) (h2 : marked (σ (neighbor F u.1 u.2)) = true) :
    2 * ((H.lo:ℝ)^e * log (scale m)) ≤ term L H F σ e u - base L H e σ u := by
  have hb := (tight L H).hi
  have he := mul_le_mul (pow_le_pow_left₀ (by positivity) (large_label L H h1).1 e)
    (log_le_log (zero_lt_one.trans_le hb) (large_label L H h2).1)
    (log_nonneg hb) (by positivity)
  have hf := mul_le_mul_of_nonneg_left (tight L H).log_gap (by positivity : 0 ≤ (H.lo:ℝ)^e)
  unfold term base
  rw [if_pos h1]
  linarith only [he,hf]

end

/-! ## The two reductions -/

noncomputable section
variable {m : ℕ} (L : Low m) (H : High m) {F : Formula m} {σ : Equiv.Perm (Slot m)} {e : ℕ}

theorem too_large (he : e = 1 ∨ e = 2) (h : ¬ Good F σ) :
    bound L H e < product L H F σ e := by
  unfold Good at h
  push Not at h
  obtain ⟨v,j,hv,hj⟩ := h
  have ht : 183*(m:ℝ)^2 ≤ scale m := by
    unfold scale
    push_cast
    nlinarith [Nat.cast_nonneg (α := ℝ) m]
  have hl := (tight L H).gap he ht
  have hx := conflict_extra L H e F σ (v,j) hv hj
  have hy := hx.trans (single_le_sum
    (f := fun u => term L H F σ e u - base L H e σ u)
    (fun u _ => sub_nonneg.mpr (floor_le L H e F σ u)) (mem_univ (v,j)))
  rw [sum_sub_distrib,← log_product] at hy
  unfold base at hy
  rw [mark_sum] at hy
  have hlog : log (bound L H e) < log (product L H F σ e) := by
    rw [log_bound]
    linarith only [hl,hy]
  exact_mod_cast (log_lt_log_iff (pos_bound L H e) (pos_product L H F σ e)).mp hlog

theorem criterion (F : Formula m) (he : e = 1 ∨ e = 2) :
    (∃ τ, product L H F τ e < threshold L H e) ↔ sat F := by
  constructor
  · rintro ⟨τ,hτ⟩
    have hg : Good F τ := by_contra fun hn =>
      (too_large L H he hn).not_ge (Nat.le_of_lt_succ hτ)
    exact recover hg
  · intro h
    obtain ⟨τ,hτ⟩ := realize h
    exact ⟨τ,Nat.lt_succ_of_le (good_le L H e hτ)⟩

theorem pair_eq (F : Formula m) (τ : Equiv.Perm (Slot m)) :
    pairValue (price L H) (pairs F) τ = product L H F τ 1 := by
  simp only [pairValue,product,pairs,pow_one]

theorem triple_eq (F : Formula m) (τ : Equiv.Perm (Slot m)) :
    tripleValue (price L H) (triples F) τ = product L H F τ 2 := by
  simp only [tripleValue,product,triples,sq]

end
end PrimeLabels

open PrimeLabels

theorem OMA.solution : type_of% @OMA.S_mo_206815.main := by
  refine ⟨verify,fun m => ⟨(bands m).1,(bands m).2,?_⟩⟩
  intro L H
  refine ⟨(price_ok L H).1,(price_ok L H).2,bit_bound L H,fun F => ?_⟩
  refine ⟨(distinct F).1,(distinct F).2,?_,?_⟩
  · simpa only [pair_eq] using criterion L H F (.inl rfl : 1 = 1 ∨ 1 = 2)
  · simpa only [triple_eq] using criterion L H F (.inr rfl : 2 = 1 ∨ 2 = 2)
