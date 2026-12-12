import OMAStatements.S_mo_487134

namespace Chamber487
open OMA.S_mo_487134

/-! Rank one. The discrete Green identity gives uniqueness for all
three boundary conditions at once. -/

variable {n : ℤ} {p r : Coeff}

def flux (p : Coeff) (j : ℤ) := p j * lap p (j+1) - p (j+1) * lap p j

lemma green (h : ∀ j, p j = 0 ∨ lap (lap p) j = 0) (j : ℤ) :
    flux p j - flux p (j-1) = -(lap p j)^2 := by
  have hz : p j * lap (lap p) j = 0 := mul_eq_zero.mpr (h j)
  rw [lap] at hz
  unfold flux
  rw [sub_add_cancel]
  have defn : p (j-1) - 2 * p j + p (j+1) - lap p j = 0 := sub_self _
  linear_combination hz - lap p j * defn

lemma supported_zero (hp : ∀ j, j < 0 ∨ n < j → p j = 0)
    (h : ∀ j, p j = 0 ∨ lap (lap p) j = 0) : ∀ j, p j = 0 := by
  have anti : Antitone (flux p) := by
    intro i j hij
    induction j,hij using Int.leInduction with
    | base => exact le_rfl
    | succ j _ ih =>
      have e := green h (j+1)
      rw [add_sub_cancel_right] at e
      nlinarith [sq_nonneg (lap p (j+1))]
  have constant (j : ℤ) : flux p j = 0 := by
    let l := min j (-2)
    let u := max j (n+1)
    have el : flux p l = 0 := by
      rw [flux,hp l (by omega),hp (l+1) (by omega)]
      ring
    have eu : flux p u = 0 := by
      rw [flux,hp u (by omega),hp (u+1) (by omega)]
      ring
    exact le_antisymm ((anti (show l ≤ j by omega)).trans el.le)
      (eu.ge.trans (anti (show j ≤ u by omega)))
  have hh (j : ℤ) : lap p j = 0 := by
    have := green h j
    rw [constant,constant] at this
    nlinarith
  intro j
  by_cases hj : j < 0
  · exact hp j (Or.inl hj)
  have aux (i : ℤ) (hi : -1 ≤ i) : p (i-1) = 0 ∧ p i = 0 := by
    induction i,hi using Int.leInduction with
    | base => exact ⟨hp _ (by omega),hp _ (by omega)⟩
    | succ i _ ih =>
      have eq := hh i
      rw [lap] at eq
      rw [add_sub_cancel_right]
      exact ⟨ih.2,by linarith [ih.1,ih.2]⟩
  exact (aux j (by omega)).2

lemma uniqueness (hp : Tests n p) (hr : Tests n r) (en : p n = r n)
    (e : p 0 = r 0 ∨ lap (lap p) 0 = lap (lap r) 0) : p = r := by
  have sub (q s : Coeff) : lap (q-s) = lap q - lap s := by
    funext j
    simp only [lap,Pi.sub_apply]
    ring
  have vanish (j : ℤ) (h : j < 0 ∨ n < j) : (p-r) j = 0 := by
    simp [hp.1 j h,hr.1 j h]
  have vanishAll : ∀ j, (p-r) j = 0 ∨ lap (lap (p-r)) j = 0 := by
    intro j
    rw [sub,sub,Pi.sub_apply,Pi.sub_apply,sub_eq_zero,sub_eq_zero]
    rcases lt_trichotomy j 0 with h|rfl|h
    · exact Or.inl ((hp.1 _ (by omega)).trans (hr.1 _ (by omega)).symm)
    · exact e
    rcases lt_trichotomy j n with h'|rfl|h'
    · exact Or.inr ((hp.2 j h h').trans (hr.2 j h h').symm)
    · exact Or.inl en
    · exact Or.inl ((hp.1 _ (by omega)).trans (hr.1 _ (by omega)).symm)
  exact sub_eq_zero.mp (funext (supported_zero vanish vanishAll))

end Chamber487


namespace Chamber487
open OMA.S_mo_487134

variable {n j : ℤ}

lemma symmOpen (a : -1 ≤ j) (b : j ≤ n+1) :
    symmP n j = (j+1 : ℚ) * (n-j+1) / (n+1) := by
  unfold symmP trunc
  split
  · rfl
  · rcases (show j = -1 ∨ j = n+1 by omega) with rfl|rfl <;> push_cast <;> ring

lemma plusOpen (a : -1 ≤ j) (b : j ≤ n+1) :
    plusP n j = (j+1 : ℚ) * (n-j) * (n-j+1) / (n*(n+1)) := by
  unfold plusP trunc
  split
  · rfl
  · rcases (show j = -1 ∨ j = n+1 by omega) with rfl|rfl <;> push_cast <;> ring

lemma minusOpen (a : -2 ≤ j) (b : j ≤ n+1) :
    minusP n j = (j+1 : ℚ) * (j+2) * (n-j+1) / ((n+1)*(n+2)) := by
  unfold minusP trunc
  split
  · rfl
  · rcases (show j = -2 ∨ j = -1 ∨ j = n+1 by omega) with rfl|rfl|rfl <;> push_cast <;> ring

lemma symmNum (a : 0 ≤ j) (b : j ≤ n) :
    lap (symmP n) j = -2 / (n+1 : ℚ) := by
  rw [lap,symmOpen (by omega) (by omega),symmOpen (by omega) (by omega),
    symmOpen (by omega) (by omega)]
  push_cast
  ring

lemma plusNum (a : 0 ≤ j) (b : j ≤ n) :
    lap (plusP n) j = (6 * j - 4 * n : ℚ) / (n*(n+1)) := by
  rw [lap,plusOpen (by omega) (by omega),plusOpen (by omega) (by omega),
    plusOpen (by omega) (by omega)]
  push_cast
  ring

lemma minusNum (a : -1 ≤ j) (b : j ≤ n) :
    lap (minusP n) j = (-6 * j + 2 * n - 4 : ℚ) / ((n+1)*(n+2)) := by
  rw [lap,minusOpen (by omega) (by omega),minusOpen (by omega) (by omega),
    minusOpen (by omega) (by omega)]
  push_cast
  ring

lemma trunc_support (f : Coeff) (j : ℤ) (h : j < 0 ∨ n < j) : trunc n f j = 0 :=
  if_neg (by omega)

lemma symmJac (hn : 0 < n) : SymmJac n (symmP n) := by
  have hp : (0 : ℚ) < n := by exact_mod_cast hn
  refine ⟨⟨trunc_support _,?_⟩,?_,?_⟩
  · intro j hj hj'
    rw [lap,symmNum (by omega) (by omega),symmNum (by omega) (by omega),
      symmNum (by omega) (by omega)]
    ring
  · rw [symmOpen (by omega) (by omega)]
    push_cast
    field_simp
    ring
  · intro j
    by_cases h : 0 ≤ j ∧ j ≤ n
    · rw [symmOpen (by omega) (by omega),symmOpen (by omega) (by omega)]
      push_cast
      ring
    · unfold symmP
      rw [trunc_support _ _ (by omega),trunc_support _ _ (by omega)]

lemma plusJac (hn : 0 < n) : PositiveJac n (plusP n) := by
  have hp : (0 : ℚ) < n := by exact_mod_cast hn
  refine ⟨⟨trunc_support _,?_⟩,?_,?_⟩
  · intro j hj hj'
    rw [lap,plusNum (by omega) (by omega),plusNum (by omega) (by omega),
      plusNum (by omega) (by omega)]
    push_cast
    ring
  · rw [plusOpen (by omega) (by omega)]
    push_cast
    field_simp
    ring
  · rw [plusOpen (by omega) (by omega)]
    ring

lemma minusJac (hn : 0 < n) : NegativeJac n (minusP n) := by
  have hp : (0 : ℚ) < n := by exact_mod_cast hn
  have h (j : ℤ) (hj : 0 ≤ j) (hj' : j < n) : lap (lap (minusP n)) j = 0 := by
    rw [lap,minusNum (by omega) (by omega),minusNum (by omega) (by omega),
      minusNum (by omega) (by omega)]
    push_cast
    ring
  refine ⟨⟨trunc_support _,fun j hj => h j hj.le⟩,?_,h 0 le_rfl hn⟩
  rw [minusOpen (by omega) (by omega)]
  field_simp
  ring

lemma allThree (n : ℤ) (hn : 0 < n) (p : Coeff) :
    (SymmJac n p ↔ p = symmP n) ∧
    (PositiveJac n p ↔ p = plusP n) ∧
    (NegativeJac n p ↔ p = minusP n) := by
  have hs := symmJac hn
  have hp := plusJac hn
  have hm := minusJac hn
  refine ⟨⟨fun h => ?_,by rintro rfl; exact hs⟩,
    ⟨fun h => ?_,by rintro rfl; exact hp⟩,⟨fun h => ?_,by rintro rfl; exact hm⟩⟩
  · have e := h.2.1.trans hs.2.1.symm
    refine uniqueness h.1 hs.1 ?_ (.inl e)
    simpa using (h.2.2 0).trans (e.trans (hs.2.2 0).symm)
  · exact uniqueness h.1 hp.1 (h.2.2.trans hp.2.2.symm) (.inl (h.2.1.trans hp.2.1.symm))
  · exact uniqueness h.1 hm.1 (h.2.1.trans hm.2.1.symm) (.inr (h.2.2.trans hm.2.2.symm))

theorem long (N : ℕ) :
    ∃ n : ℤ, 0 < n ∧ ∀ j : ℤ, 0 ≤ j → j ≤ N →
      lap (symmP n) j ≠ 0 ∧ lap (plusP n) j ≠ 0 ∧ lap (minusP n) j ≠ 0 := by
  let n : ℤ := 3*N + 3
  refine ⟨n,by omega,fun j hj hn => ?_⟩
  have h : (0 : ℚ) < n := by exact_mod_cast (show 0 < n by omega)
  have h' : (j : ℚ) ≤ N := by exact_mod_cast hn
  have en : (n : ℚ) = 3*N+3 := by unfold n; push_cast; rfl
  rw [symmNum hj (by omega),plusNum hj (by omega),minusNum (by omega) (by omega)]
  exact ⟨div_ne_zero (by norm_num) (by positivity),
    div_ne_zero (by linarith) (by positivity),div_ne_zero (by linarith) (by positivity)⟩

end Chamber487


namespace Chamber487
open OMA.S_mo_487134 Finset
open scoped Classical

variable {L W I B : Type} [AddCommGroup L] [Fintype W] {d M : ℕ}
    (F : Frame L W I B d M)

/-! Every monomial of the weight is a sum of d Weyl translates
of ρ. Together with triangularity this gives the outer support bound. -/

lemma upperWeight {x : L} (hx : denom F.rho F.sign d x ≠ 0) (b : B) :
    F.fold x b ≤ d * (F.H b : ℤ) := by
  obtain ⟨f,_,hf⟩ := exists_ne_zero_of_sum_ne_zero hx
  have e : ∑ i, F.rho (f i) = x := by
    by_contra h
    exact hf (if_neg h)
  have bound (s : Finset (Fin d)) :
      F.fold (∑ i ∈ s, F.rho (f i)) b ≤ s.card * (F.H b : ℤ) := by
    induction s using Finset.induction_on with
    | empty => simp [F.zero]
    | insert i s h ih =>
      rw [sum_insert h,card_insert_of_notMem h]
      push_cast
      exact (F.tri _ _ b).trans (by linarith [F.top (f i) b])
  simpa [e] using bound univ

lemma upperRaw {i : I} {x : L} (hx : raw F i x ≠ 0) (b : B) :
    F.fold x b ≤ F.dom i b + d * (F.H b : ℤ) := by
  obtain ⟨u,hu,he⟩ := exists_ne_zero_of_sum_ne_zero hx
  have h := F.tri u (x-u) b
  rw [add_sub_cancel,F.constant i u hu] at h
  exact h.trans (add_le_add_right (upperWeight F he b) _)

lemma outer {i : I} {x : L} (hx : numerator F i x ≠ 0) (b : B) :
    F.fold x b ≤ F.dom i b + d * (F.H b : ℤ) := by
  by_cases h : raw F i x = 0
  · rw [numerator,h,zero_add] at hx
    obtain ⟨j,hj,he⟩ := exists_ne_zero_of_sum_ne_zero hx
    exact (upperRaw F (right_ne_zero_of_mul he) b).trans
      (add_le_add_left (F.le i j hj b) _)
  · exact upperRaw F h b

/-! In a block the individual coefficients agree, by transitivity. -/

lemma sumBlock (i j : I) {x : L} (hx : x ∈ F.block j) :
    batch F i j = (F.block j).card * numerator F i x := by
  have t (y : L) (hy : y ∈ F.block j) : numerator F i y = numerator F i x := by
    obtain ⟨σ,rfl,hσ,hD⟩ := F.symmetry j x y hx hy
    have hr (l : I) : raw F l (σ x) = raw F l x := by
      unfold raw
      symm
      apply sum_bij (fun z _ => σ z)
      · exact fun z hz => (hσ l z).mpr hz
      · exact fun _ _ _ _ h => σ.injective h
      · intro w hw
        exact ⟨σ.symm w,(hσ l _).mp (by simpa using hw),σ.apply_symm_apply _⟩
      · intro z _
        rw [← map_sub,hD]
    simp only [numerator,hr]
  unfold batch
  rw [sum_congr rfl t,sum_const,nsmul_eq_mul]

end Chamber487


namespace Chamber487
open OMA.S_mo_487134 Finset
open scoped Classical

variable {L W I B : Type} [AddCommGroup L] [Fintype W] {d M : ℕ}
    (F : Frame L W I B d M) (h : Orthogonal F) (i : I)

/-! Invert the other triangular expansion in the pairing.
Orthogonality eliminates all but the diagonal. -/

include h in
lemma recurrence (j : I) :
    batch F i j = gram F i i * (if i = j then 1 else 0) -
      ∑ s ∈ F.lower j, F.C j s * batch F i s := by
  rw [eq_sub_iff_add_eq]
  change gram F i j = _
  by_cases e : i = j
  · simp [e]
  · simp [e,h i j e]

include h in
lemma noBatch (j : I) (he : ¬ F.dom i ≤ F.dom j) : batch F i j = 0 := by
  have hij : i ≠ j := by rintro rfl; exact he le_rfl
  rw [recurrence F h i j,if_neg hij,mul_zero,zero_sub,neg_eq_zero]
  apply sum_eq_zero
  intro s hs
  have hs' : ¬ F.dom i ≤ F.dom s := fun e => he (e.trans (F.le j s hs))
  rw [noBatch s hs',mul_zero]
termination_by F.rank j
decreasing_by exact F.lt j s hs

include h in
lemma signed (t : ℕ) (j : I) (hj : F.rank j ≤ t) :
    batch F i j = gram F i i * chains F i t j := by
  induction t generalizing j with
  | zero =>
    have he : F.lower j = ∅ := by
      apply eq_empty_of_forall_notMem
      intro s hs
      have := F.lt j s hs
      omega
    rw [recurrence F h,he,sum_empty,sub_zero,chains]
  | succ t ih =>
    rw [recurrence F h,chains,mul_sub,Finset.mul_sum]
    congr 1
    rw [Finset.sum_filter]
    apply sum_congr rfl
    intro s hs
    by_cases e : F.dom i ≤ F.dom s
    · have := F.lt j s hs
      rw [if_pos e,ih s (by omega)]
      ring
    · rw [if_neg e,noBatch F h i s e,mul_zero]

include h in
lemma shell (x : L) (hx : numerator F i x ≠ 0) (b : B) :
    F.dom i b ≤ F.fold x b ∧ F.fold x b ≤ F.dom i b + d * (F.H b : ℤ) := by
  refine ⟨?_,outer F hx b⟩
  obtain ⟨j,hj⟩ := F.cover x
  rw [F.constant j x hj]
  have hp : (F.block j).card ≠ 0 := card_ne_zero.mpr ⟨x,hj⟩
  by_contra hne
  have e := noBatch F h i j (fun le => hne (le b))
  rw [sumBlock F i j hj] at e
  exact mul_ne_zero (by exact_mod_cast hp) hx e

include h in
lemma count [Fintype B] :
    {x | numerator F i x ≠ 0}.Finite ∧
    {x | numerator F i x ≠ 0}.ncard ≤ M * ∏ b, (d * F.H b + 1) := by
  let T : Set L := {x | numerator F i x ≠ 0}
  let f : T → Fin M × ((b : B) → Fin (d * F.H b + 1)) := fun x =>
    (F.tag x,fun b => ⟨(F.fold x b - F.dom i b).toNat,by
      have h' := (shell F h i x x.property b).2
      rw [← Nat.cast_mul] at h'
      omega⟩)
  have hi : Function.Injective f := by
    intro x y he
    apply Subtype.ext
    apply F.inj
    · funext b
      have e := congrArg (fun z => (z.2 b).val) he
      dsimp only [f] at e
      have hx := (shell F h i x x.property b).1
      have hy := (shell F h i y y.property b).1
      omega
    · exact congrArg Prod.fst he
  refine ⟨Set.finite_coe_iff.mp (Finite.of_injective f hi),?_⟩
  have c := Nat.card_le_card_of_injective f hi
  rw [Nat.card_coe_set_eq,Nat.card_eq_fintype_card,Fintype.card_prod,Fintype.card_pi] at c
  simpa only [Fintype.card_fin] using c

end Chamber487


open Chamber487 OMA.S_mo_487134

theorem OMA.solution : type_of% @OMA.S_mo_487134.main := by
  refine ⟨?_,allThree,long,?_⟩
  · intro f h
    simpa [delta,sub_eq_zero] using h 1
  intro L W I B _ _ _ d M F h i
  refine ⟨shell F h i,?_,count F h i⟩
  intro j x hx
  rw [← sumBlock F i j hx]
  exact signed F h i (F.rank j) j le_rfl
