import OMAStatements.S_mo_474143

open Finset FreeGroup

namespace OMA.S_mo_474143

section

variable {α H : Type} [Group H]

@[simp] lemma letter_word (a : Gen) (b : Bool) :
    (letter a b).toWord = [(a,b)] := by
  rw [letter, toWord_mk, IsReduced.singleton.reduce_eq]

@[simp] lemma letter_ne (a : Gen) (b : Bool) : letter a b ≠ 1 := by
  intro h
  have := congrArg toWord h
  simp at this

@[simp] lemma letter_eq (a c : Gen) (b d : Bool) :
    letter a b = letter c d ↔ a = c ∧ b = d := by
  rw [← toWord_inj]
  simp

lemma step_inj : Function.Injective (step (H := H)) := by
  rintro (⟨⟨a,b⟩,h⟩|⟨a,b⟩|h) (⟨⟨c,d⟩,k⟩|⟨c,d⟩|k) <;>
    simp [step, Ne.symm (letter_ne _ _)]
  exact Subtype.ext

lemma step_inv (d : D H) : step d ≠ 1 ∧ ∃ e, step e = (step d)⁻¹ := by
  rcases d with (⟨⟨a,b⟩,h⟩|⟨a,b⟩|h)
  · refine ⟨by simp [step, Prod.ext_iff], .inl ((a,!b),h⁻¹), ?_⟩
    simp [step, letter, inv_mk, invRev]
  · refine ⟨by simp [step, Prod.ext_iff], .inr (.inl (a,!b)), ?_⟩
    simp [step, letter, inv_mk, invRev]
  · refine ⟨by simp [step, Prod.ext_iff, h.property],
      .inr (.inr ⟨h.val⁻¹,inv_ne_one.mpr h.property⟩), ?_⟩
    simp [step]

def baseD (H : Type) [Group H] : Gen × Bool → D H
  | (.inl a,b) => .inl ((a,b),1)
  | (.inr a,b) => .inr (.inl (a,b))

@[simp] lemma finish_nil : finish ([] : List (D H)) = 1 := rfl

@[simp] lemma finish_cons (d : D H) (w) : finish (d::w) = step d * finish w := by
  simp [finish]

@[simp] lemma finish_base (L : List (Gen × Bool)) :
    finish (L.map (baseD H)) = (mk L,1) := by
  induction L with
  | nil => rfl
  | cons a L ih =>
    rcases a with ⟨a|a,b⟩ <;>
      simp [ih, baseD, step, letter, Prod.mk_mul_mk, mul_mk]

lemma step_gen (x : G H) : ∃ w, finish w = x := by
  rcases x with ⟨g,h⟩
  by_cases hh : h = 1
  · exact ⟨g.toWord.map (baseD H), by simp [hh, mk_toWord]⟩
  · exact ⟨.inr (.inr ⟨h,hh⟩) :: g.toWord.map (baseD H), by simp [step, mk_toWord]⟩

end

section

variable {α : Type} [DecidableEq α] {A : Finset α} {n : ℕ} {w : List α}

omit [DecidableEq α] in
lemma cons_inj : Function.Injective (fun p : α × List α => p.1 :: p.2) := by
  rintro ⟨a,v⟩ ⟨b,w⟩
  simp

lemma mem_words : w ∈ words A n ↔ w.length = n ∧ ∀ a ∈ w, a ∈ A := by
  induction n generalizing w with
  | zero => cases w <;> simp [words]
  | succ n ih =>
    cases w with
    | nil => simp [words]
    | cons a v => simp [words, ih, and_assoc, and_left_comm]

lemma sum_words (A : Finset α) (n : ℕ) (f : List α → ℝ) :
    ∑ w ∈ words A (n+1), f w = ∑ a ∈ A, ∑ w ∈ words A n, f (a::w) := by
  rw [words, sum_image cons_inj.injOn, sum_product]

lemma card_words (A : Finset α) (n : ℕ) : (words A n).card = A.card ^ n := by
  induction n with
  | zero => simp [words]
  | succ n ih => rw [words, card_image_of_injective _ cons_inj, card_product, ih, pow_succ']

lemma sum_words_weight (A : Finset α) (n : ℕ) (f : α → ℝ) :
    ∑ w ∈ words A n, (w.map f).prod = (∑ a ∈ A, f a)^n := by
  induction n with
  | zero => simp [words]
  | succ n ih =>
    rw [sum_words, pow_succ']
    simp_rw [List.map_cons, List.prod_cons, ← mul_sum, ih, ← sum_mul]

end

section

variable {H : Type} [Group H]
lemma radius_spec (x : G H) : ∃ w, finish w = x ∧ w.length = radius x := by
  obtain ⟨w,rfl⟩ := step_gen x
  exact Nat.sInf_mem (s := {n | ∃ v, finish v = finish w ∧ v.length = n})
    ⟨w.length,w,rfl,rfl⟩

lemma radius_le (w : List (D H)) : radius (finish w) ≤ w.length :=
  Nat.sInf_le (s := {n | ∃ v, finish v = finish w ∧ v.length = n}) ⟨w,rfl,rfl⟩

lemma step_len (d : D H) : FreeGroup.norm (step d).1 ≤ 1 := by
  rcases d with (⟨⟨a,b⟩,h⟩|⟨a,b⟩|h) <;> simp [step, FreeGroup.norm]

lemma proj_le (w : List (D H)) : FreeGroup.norm (finish w).1 ≤ w.length := by
  induction w with
  | nil => simp [FreeGroup.norm]
  | cons a w ih =>
    rw [finish_cons, Prod.fst_mul, List.length_cons]
    exact (FreeGroup.norm_mul_le _ _).trans (by have := step_len a; omega)

lemma norm_radius (x : G H) : FreeGroup.norm x.1 ≤ radius x := by
  obtain ⟨w,rfl,hw⟩ := radius_spec x
  rw [← hw]
  exact proj_le _

variable [Fintype H] [DecidableEq H]
@[simp] lemma mem_paths {w : List (D H)} {n : ℕ} :
    w ∈ paths H n ↔ w.length = n := by simp [paths, mem_words]

@[simp] lemma mem_shell {x : G H} {l : ℕ} : x ∈ shell H l ↔ radius x = l := by
  rw [shell, mem_filter, and_iff_right_of_imp]
  intro hl
  obtain ⟨w,hw,hr⟩ := radius_spec x
  exact mem_image.mpr ⟨w, mem_paths.mpr (hr.trans hl), hw⟩

end

section

def blue (a : Fin 1024) : Gen × Bool := (.inr a,true)

lemma blue_word (w : List (Fin 1024)) : (mk (w.map blue)).toWord = w.map blue := by
  rw [toWord_mk, isReduced_iff_reduce_eq.symm]
  induction w with
  | nil => exact IsReduced.nil
  | cons a w ih =>
    cases w with
    | nil => exact IsReduced.singleton
    | cons b v => exact isReduced_cons_cons.mpr ⟨fun _ => rfl,ih⟩

variable (H : Type) [Group H] [Fintype H] [DecidableEq H]
lemma shell_lower (l : ℕ) : 1024^l ≤ (shell H l).card := by
  let f (w : List (Fin 1024)) : G H := (mk (w.map blue),1)
  have hi : Function.Injective f := by
    intro w v h
    have h' := congrArg (fun x : G H => x.1.toWord) h
    simp only [f, blue_word] at h'
    exact List.map_injective_iff.mpr (show Function.Injective blue by
      intro a b; simp [blue]) h'
  have hc : (words (univ : Finset (Fin 1024)) l).card = 1024^l := by simp [card_words]
  rw [← hc]
  refine card_le_card_of_injOn f ?_ hi.injOn
  intro w hw
  have he := (mem_words.mp hw).1
  apply mem_shell.mpr
  apply le_antisymm
  · have h := radius_le ((w.map blue).map (baseD H))
    simpa only [finish_base, List.length_map, he] using h
  · have h := norm_radius (f w)
    simpa only [f, FreeGroup.norm, blue_word, List.length_map, he] using h

end

section

variable {H : Type} [Group H]

def rich : Gen := .inl 0
def padded : ℕ → List {h : H // h ≠ 1} → List (D H)
  | 0, w => w.map (fun h => .inr (.inr h))
  | _+1, [] => []
  | l+1, h::w => .inl ((0,true),h.val) :: padded l w

@[simp] lemma padded_len (l : ℕ) (w : List {h : H // h ≠ 1}) :
    (padded l w).length = w.length := by
  induction l generalizing w with
  | zero => simp [padded]
  | succ l ih => cases w <;> simp [padded, ih]

lemma padded_inj (l : ℕ) : Function.Injective (padded (H := H) l) := by
  induction l with
  | zero =>
    simp only [padded]
    exact List.map_injective_iff.mpr (by intro h k; simp)
  | succ l ih =>
    intro v w e
    cases v <;> cases w <;> simp [padded, ih.eq_iff, Subtype.ext_iff] at e ⊢
    exact e

lemma padded_proj (l : ℕ) (w : List {h : H // h ≠ 1}) (hl : l ≤ w.length) :
    (finish (padded l w)).1 = FreeGroup.of rich ^ l := by
  induction l generalizing w with
  | zero =>
    clear hl
    induction w with
    | nil => simp [padded]
    | cons h w ih =>
      simp [padded] at ih
      simp [padded, step, ih]
  | succ l ih =>
    cases w with
    | nil => simp at hl
    | cons h w =>
      rw [padded, finish_cons, Prod.fst_mul, ih w (by simpa using hl), pow_succ']
      rfl

lemma radius_rich (l : ℕ) (h : H) :
    radius (FreeGroup.of rich ^ (l+1),h) = l+1 := by
  apply le_antisymm
  · have hr := radius_le (.inl ((0,true),h) ::
      (FreeGroup.of rich ^ l).toWord.map (baseD H))
    rw [finish_cons, finish_base, mk_toWord, List.length_cons, List.length_map,
      toWord_of_pow, List.length_replicate] at hr
    rw [pow_succ']
    simpa only [step, Prod.mk_mul_mk, mul_one, letter, rich, FreeGroup.of] using hr
  · simpa only [FreeGroup.norm_of_pow] using norm_radius (FreeGroup.of rich ^ (l+1),h)

end

section

variable (H : Type) [Group H] [Fintype H] [DecidableEq H]

lemma vertical_card : Fintype.card {h : H // h ≠ 1} + 1 = Fintype.card H := by
  have := Fintype.card_subtype_compl (α := H) (fun h => h = 1)
  have hp := Fintype.card_pos (α := H)
  change Fintype.card {h : H // h ≠ 1} = Fintype.card H - Fintype.card {h : H // h = 1} at this
  have he : Fintype.card {h : H // h = 1} = 1 := by simp
  rw [he] at this
  omega

lemma d_card : Fintype.card (D H) = 5 * Fintype.card H + 2047 := by
  have hv := vertical_card H
  simp only [D, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
  omega

lemma hit_lower {n l : ℕ} (hl : 0 < l) (hn : l ≤ n) :
    Fintype.card {h : H // h ≠ 1} ^ n ≤ (hit H n l).card := by
  obtain _|l := l
  · omega
  rw [← card_univ, ← card_words]
  refine card_le_card_of_injOn (padded (l+1)) ?_ (padded_inj _).injOn
  intro w hw
  have he := (mem_words.mp hw).1
  apply mem_filter.mpr
  refine ⟨mem_paths.mpr (by simp [he]),?_⟩
  have hg := padded_proj (l+1) w (by omega)
  generalize finish (padded (l+1) w) = x at hg ⊢
  obtain ⟨g,h⟩ := x
  change g = _ at hg
  rw [hg]
  exact radius_rich l h

end

section

abbrev Letter := Gen × Bool

def light (a : Letter) : Bool := a.1.isRight

def countL (w : List Letter) : ℕ := (w.filter light).length

def upto : ℕ → Finset (List Letter)
  | 0 => {[]}
  | n+1 => insert [] (((univ : Finset Letter) ×ˢ upto n).image fun p => p.1 :: p.2)

lemma mem_upto {w : List Letter} {n : ℕ} : w ∈ upto n ↔ w.length ≤ n := by
  induction n generalizing w with
  | zero => cases w <;> simp [upto]
  | succ n ih => cases w <;> simp [upto, ih]

noncomputable def wt (a : Letter) : ℝ := if light a then 1/256 else 1

lemma sum_wt : ∑ a : Letter, wt a = (12:ℝ) := by
  rw [Fintype.sum_prod_type, Fintype.sum_sum_type]
  norm_num [wt, light]

lemma countL_cons (a : Letter) (w) :
    countL (a::w) = (if light a then 1 else 0) + countL w := by
  simp only [countL, List.filter_cons]
  split <;> simp [Nat.add_comm]

lemma upto_bound (n : ℕ) :
    ∑ w ∈ upto n, (1/256:ℝ)^countL w ≤ 13^n := by
  induction n with
  | zero => simp [upto, countL]
  | succ n ih =>
    have he (a : Letter) (w : List Letter) :
        (1/256:ℝ)^countL (a::w) = wt a * (1/256:ℝ)^countL w := by
      rw [countL_cons, pow_add, wt]
      split <;> simp
    rw [upto, sum_insert (by simp), sum_image cons_inj.injOn, sum_product]
    simp_rw [he, ← mul_sum, ← sum_mul, sum_wt]
    have hp : 1 ≤ (13:ℝ)^n := one_le_pow₀ (by norm_num)
    rw [pow_succ]
    have hv : countL [] = 0 := rfl
    rw [hv, pow_zero]
    linarith

end

section

def fewLight (l : ℕ) := (upto l).filter fun w => 2 * countL w ≤ l

lemma fewLight_bound (l : ℕ) : ((fewLight l).card : ℝ) ≤ 208^l := by
  calc
    _ = ∑ _w ∈ fewLight l, (1:ℝ) := by simp
    _ ≤ ∑ w ∈ upto l, (16:ℝ)^l * (1/256:ℝ)^countL w := by
      refine (sum_le_sum ?_).trans (sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
        (by intros; positivity))
      intro w hw
      have hi := (mem_filter.mp hw).2
      calc
        (1:ℝ) = 16^(2 * countL w) * (1/256:ℝ)^countL w := by
          rw [pow_mul, ← mul_pow]
          norm_num
        _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hi) (by positivity)
    _ ≤ (16:ℝ)^l * 13^l := by rw [← mul_sum]; gcongr; exact upto_bound l
    _ = _ := by rw [← mul_pow]; norm_num

variable (H : Type) [Group H] [Fintype H] [DecidableEq H]

noncomputable def good (l : ℕ) :=
  (shell H l).filter fun x => 2 * countL x.1.toWord ≤ l

lemma good_bound (l : ℕ) : ((good H l).card : ℝ) ≤ Fintype.card H * 208^l := by
  let f (x : G H) := (x.2,x.1.toWord)
  have hf : Function.Injective f := by
    rintro ⟨g,h⟩ ⟨g',h'⟩
    simp [f, toWord_inj, and_comm]
  have hc : (good H l).card ≤ ((univ : Finset H) ×ˢ fewLight l).card := by
    refine card_le_card_of_injOn f ?_ hf.injOn
    intro x hx
    obtain ⟨hx,he⟩ := mem_filter.mp hx
    refine mem_product.mpr ⟨mem_univ _, mem_filter.mpr ⟨mem_upto.mpr ?_,he⟩⟩
    exact (norm_radius x).trans (mem_shell.mp hx).le
  rw [card_product,card_univ] at hc
  exact (Nat.cast_le.mpr hc).trans (by rw [Nat.cast_mul]; gcongr; exact fewLight_bound l)

end

section

variable {H : Type} [Group H]

def cost (d : D H) := countL (step d).1.toWord

lemma path_cost (w : List (D H)) :
    countL (finish w).1.toWord ≤ (w.map cost).sum := by
  induction w with
  | nil => simp [countL]
  | cons a w ih =>
    rw [List.map_cons, List.sum_cons, finish_cons, Prod.fst_mul]
    apply le_trans _ (Nat.add_le_add_left ih (cost a))
    have he := (toWord_mul_sublist (step a).1 (finish w).1).filter light
    simpa only [countL, cost, List.filter_append, List.length_append] using he.length_le

lemma power_cost (w : List (D H)) :
    (2:ℝ)^(64*(w.map cost).sum) =
      (w.map fun d => (2:ℝ)^(64*cost d)).prod := by
  induction w with
  | nil => simp
  | cons a w ih => simp [mul_add, pow_add, ih]

variable [Fintype H] [DecidableEq H]
lemma cost_bound (hH : 2^80 ≤ Fintype.card H) :
    ∑ d : D H, (2:ℝ)^(64*cost d) ≤
      16 * (Fintype.card {h : H // h ≠ 1} : ℝ) := by
  rw [Fintype.sum_sum_type,Fintype.sum_sum_type]
  have hH' : (2:ℝ)^80 ≤ Fintype.card H := by exact_mod_cast hH
  simp only [Fintype.sum_prod_type]
  simp only [cost, step, letter_word, toWord_one, countL_cons,
    show countL [] = 0 from rfl]
  norm_num [light, Nat.cast_sub (Fintype.card_pos (α := H))]
  rw [show (2:ℝ)^80 = 1208925819614629174706176 by norm_num] at hH'
  linarith

end

section

variable {H : Type} [Group H] [Fintype H] [DecidableEq H]

lemma rare_hit (hH : 2^80 ≤ Fintype.card H)
    {n l : ℕ} (hl : 0 < l) (hn : n ≤ 4*l) (hl' : l ≤ n) :
    (((hit H n l).filter fun w => finish w ∉ good H l).card : ℝ) ≤
      (1/2:ℝ)^n * (hit H n l).card := by
  let E := (hit H n l).filter fun w => finish w ∉ good H l
  let f := fun d : D H => (2:ℝ)^(64*cost d)
  have hw : (32:ℝ)^n * (E.card:ℝ) ≤ ∑ w ∈ paths H n, (w.map f).prod := by
    have hs : E ⊆ paths H n := (filter_subset _ _).trans (filter_subset _ _)
    rw [mul_comm, ← nsmul_eq_mul, ← sum_const]
    refine (sum_le_sum ?_).trans (sum_le_sum_of_subset_of_nonneg hs ?_)
    · intro w he
      obtain ⟨hitw,hw⟩ := mem_filter.mp he
      have hh := (mem_filter.mp hitw).2
      simp only [good, mem_filter, mem_shell, hh, true_and, not_le] at hw
      rw [show (32:ℝ) = 2^5 by norm_num, ← pow_mul, ← power_cost]
      exact pow_le_pow_right₀ (by norm_num) (by have := path_cost w; omega)
    · intro w _ _
      rw [← power_cost]
      positivity
  change (32:ℝ)^n * (E.card:ℝ) ≤ ∑ w ∈ words univ n, (w.map f).prod at hw
  rw [sum_words_weight] at hw
  apply le_of_mul_le_mul_left _ (show 0 < (32:ℝ)^n by positivity)
  rw [← mul_assoc, ← mul_pow, show (32:ℝ)*(1/2)=16 by norm_num]
  have hv : (Fintype.card {h : H // h ≠ 1} : ℝ)^n ≤ (hit H n l).card := by
    exact_mod_cast hit_lower H hl hl'
  refine hw.trans ((pow_le_pow_left₀ ?_ (cost_bound hH) n).trans ?_)
  · exact sum_nonneg (by intros; positivity)
  · rw [mul_pow]
    gcongr

end

section

def gain (a : Gen) (g : FreeGroup Gen) : ℝ :=
  ((FreeGroup.norm (letter a true * g) : ℝ) - FreeGroup.norm g) +
  ((FreeGroup.norm (letter a false * g) : ℝ) - FreeGroup.norm g)

lemma gain_value (a : Gen) (g : FreeGroup Gen) :
    gain a g = if g.toWord.head?.map Prod.fst = some a then 0 else 2 := by
  simp only [gain, FreeGroup.norm, toWord_mul, letter_word, List.singleton_append,
    reduce.cons, reduce_toWord]
  cases g.toWord with
  | nil => norm_num; simp
  | cons p w =>
    rcases p with ⟨b,t⟩
    by_cases he : a = b
    · subst b
      cases t <;> simp
    · cases t <;> simp [he, Ne.symm he] <;> ring

lemma gain_nonneg (a : Gen) (g : FreeGroup Gen) : 0 ≤ gain a g := by
  rw [gain_value]
  split <;> norm_num

lemma gain_pair (g : FreeGroup Gen) :
    2 ≤ ∑ a : Fin 2, gain (.inl a) g := by
  rw [Fin.sum_univ_two,gain_value,gain_value]
  split_ifs with h k <;> try norm_num
  have he := h.symm.trans k
  simp at he

end

section

variable {H : Type} [Group H] [Fintype H] [DecidableEq H]
lemma gain_total (hH : 2^80 ≤ Fintype.card H) (g : FreeGroup Gen) :
    ∑ _d : D H, (1/3:ℝ) ≤ ∑ d : D H,
      ((FreeGroup.norm ((step d).1 * g) : ℝ) - FreeGroup.norm g) := by
  have he : (Fintype.card (D H) : ℝ) = 5 * Fintype.card H + 2047 := by
    exact_mod_cast d_card H
  have hm : (2047:ℝ) ≤ Fintype.card H := by
    exact_mod_cast le_trans (show 2047 ≤ (2:ℕ)^80 by norm_num) hH
  rw [sum_const,card_univ,nsmul_eq_mul,he,Fintype.sum_sum_type,Fintype.sum_sum_type]
  simp only [Fintype.sum_prod_type, step, one_mul, sub_self, sum_const_zero,
    add_zero, sum_const,card_univ,nsmul_eq_mul,Fintype.sum_bool]
  have hp := mul_le_mul_of_nonneg_left (gain_pair g)
    (Nat.cast_nonneg (α := ℝ) (Fintype.card H))
  have hq : 0 ≤ ∑ a : Fin 1024, gain (.inr a) g := sum_nonneg (by
    intro a _; exact gain_nonneg _ _)
  simp only [gain, mul_sum, mul_add] at hp hq
  linarith

end

section

variable {H : Type} [Group H] [Fintype H] [DecidableEq H]
lemma drift_total (hH : 2^80 ≤ Fintype.card H) (n : ℕ) :
    ∑ _w ∈ paths H n, (n:ℝ)/3 ≤
      ∑ w ∈ paths H n, (FreeGroup.norm (finish w).1 : ℝ) := by
  induction n with
  | zero => simp [paths, words, FreeGroup.norm]
  | succ n ih =>
    have hb : ∑ _d : D H, ∑ _w ∈ paths H n, (n:ℝ)/3 ≤
        ∑ _d : D H, ∑ w ∈ paths H n, (FreeGroup.norm (finish w).1 : ℝ) :=
      sum_le_sum (fun _ _ => ih)
    have hc := sum_le_sum (s := paths H n) (fun w _ => gain_total hH (finish w).1)
    rw [sum_comm, sum_comm (s := paths H n)] at hc
    simp only [sum_sub_distrib] at hc
    simp only [paths, sum_words, Nat.cast_succ, add_div, sum_add_distrib, finish_cons,
      Prod.fst_mul]
    unfold paths at hb hc
    linarith

lemma mean_bounds (hH : 2^80 ≤ Fintype.card H) (n : ℕ) :
    (n:ℝ)/3 ≤ mean H n ∧ mean H n ≤ n := by
  have hc : 0 < ((paths H n).card:ℝ) := by
    simp only [paths,card_words,card_univ,d_card]
    positivity
  rw [mean, le_div_iff₀ hc, div_le_iff₀ hc, mul_comm, mul_comm (n : ℝ)]
  simp only [← nsmul_eq_mul, ← sum_const]
  constructor
  · exact (drift_total hH n).trans (sum_le_sum fun w _ => Nat.cast_le.mpr (norm_radius _))
  · exact sum_le_sum fun w hw => Nat.cast_le.mpr ((radius_le w).trans (mem_paths.mp hw).le)

end

end OMA.S_mo_474143

open OMA.S_mo_474143

theorem OMA.solution : type_of% @OMA.S_mo_474143.main := by
  intro H _ _ _ hH
  refine ⟨step_inj, step_inv, step_gen, mean_bounds hH, ?_⟩
  intro n l hl hn hl'
  have hh : 0 < (hit H n l).card := by
    refine lt_of_lt_of_le (pow_pos ?_ n) (hit_lower H hl hl')
    have hv := vertical_card H
    omega
  have hs : 0 < (shell H l).card :=
    lt_of_lt_of_le (pow_pos (by decide) l) (shell_lower H l)
  refine ⟨hh, hs, good H l, filter_subset _ _, ?_, ?_⟩
  · rw [le_div_iff₀ (by exact_mod_cast hh)]
    have he : (((hit H n l).filter fun w => finish w ∈ good H l).card : ℝ) +
        (((hit H n l).filter fun w => finish w ∉ good H l).card : ℝ) = (hit H n l).card := by
      exact_mod_cast card_filter_add_card_filter_not (s := hit H n l)
        (fun w => finish w ∈ good H l)
    linarith [rare_hit hH hl hn hl']
  · rw [div_le_iff₀ (by exact_mod_cast hs), mul_assoc]
    have hb : (1024:ℝ)^l ≤ (shell H l).card := by exact_mod_cast shell_lower H l
    apply le_trans (good_bound H l)
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    calc
      (208:ℝ)^l ≤ ((1/2:ℝ) * 1024)^l := by gcongr; norm_num
      _ ≤ _ := by rw [mul_pow]; gcongr
