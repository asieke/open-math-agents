import OMAStatements.S_mo_475085

/-! ## Words in the negative simple root vectors -/

namespace Character475
open OMA.S_mo_475085 Finset Module Matrix MvPowerSeries
open scoped Classical
noncomputable section

variable {n : ℕ} {R : Roots n} {k : Fin n} {a : ℂ}

lemma ht_add (b c : Grade n) : ht (b+c) = ht b + ht c := by
  simp [ht,Finset.sum_add_distrib]

lemma ht_atom (i : Fin n) : ht (atom i) = 1 := by
  simp [ht,atom,Finsupp.single_apply]

lemma content_cons (i : Fin n) (w : List (Fin n)) :
    content (i::w) = atom i + content w := by simp [content]

lemma ht_content (w : List (Fin n)) : ht (content w) = w.length := by
  induction w with
  | nil => simp [content,ht]
  | cons i w h => rw [content_cons,ht_add,ht_atom,h,List.length_cons,Nat.add_comm]

lemma in_words {w : List (Fin n)} {b : Grade n} : w ∈ words b ↔ content w = b := by
  refine ⟨fun h => (mem_filter.mp h).2,?_⟩
  rintro rfl
  apply mem_filter.mpr
  refine ⟨?_,rfl⟩
  rw [ht_content]
  exact mem_image.mpr ⟨w.get,mem_univ _,List.ofFn_get w⟩

variable {V : Type} [AddCommGroup V] [Module ℂ V]
  {v : V} {F E : Fin n → End ℂ V} {π : V →ₗ[ℂ] ℂ}

lemma ket_cons (v : V) (F : Fin n → End ℂ V) (i : Fin n) (w : List (Fin n)) :
    ket v F (i::w) = F i (ket v F w) := by simp [ket]

def realize (v : V) (F : Fin n → End ℂ V) : FreeWords n →ₗ[ℂ] V :=
  Finsupp.linearCombination ℂ (ket v F)

lemma realize_one (w : List (Fin n)) (c : ℂ) :
    realize v F (Finsupp.single w c) = c • ket v F w :=
  Finsupp.linearCombination_single _ _ _

lemma on_word (h : SimpleHighest R k a v F E π) (i : Fin n) (w : List (Fin n)) :
    realize v F (removeLetter R k a i w) = E i (ket v F w) := by
  induction w with
  | nil => simp [removeLetter,ket,h.2.1]
  | cons j w ih =>
    rw [ket_cons,h.2.2.1,← ih]
    simp only [removeLetter,List.length_cons,sum_range_succ',map_add,map_sum]
    congr 1
    · refine Finset.sum_congr rfl fun t _ => ?_
      simp only [List.getElem?_cons_succ,List.take_succ_cons,List.drop_succ_cons,
        List.cons_append]
      split <;> simp [realize_one,ket_cons]
    · simp [apply_ite (realize v F),realize_one,sub_smul]

lemma intertwines (h : SimpleHighest R k a v F E π) (i : Fin n) (x : FreeWords n) :
    realize v F (deletion R k a i x) = E i (realize v F x) := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y f g => rw [map_add,map_add,map_add,map_add,f,g]
  | single w c =>
    simp [deletion,Finsupp.linearCombination_single,map_smul,realize_one,on_word h]

lemma read_empty (h : SimpleHighest R k a v F E π) (x : FreeWords n) :
    π (realize v F x) = x [] := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y f g => rw [map_add,map_add,f,g,Finsupp.add_apply]
  | single w c =>
    simp [realize_one,h.1,Finsupp.single_apply]

def raiseWord (E : Fin n → End ℂ V) (u : List (Fin n)) := (u.reverse.map E).prod

lemma raise_cons (E : Fin n → End ℂ V) (i : Fin n) (u : List (Fin n)) (x : V) :
    raiseWord E (i::u) x = raiseWord E u (E i x) := by simp [raiseWord]

lemma words_pair (h : SimpleHighest R k a v F E π) (u : List (Fin n)) (x : FreeWords n) :
    π (raiseWord E u (realize v F x)) = raiseWord (deletion R k a) u x [] := by
  induction u generalizing x with
  | nil => simpa [raiseWord] using read_empty h x
  | cons i u ih => rw [raise_cons,raise_cons,← intertwines h,ih]

end
end Character475

/-! ## Largest nonvanishing minor by two basis extractions -/

namespace Character475
open OMA.S_mo_475085 Finset Module Matrix MvPowerSeries
open scoped Classical
noncomputable section

variable {n : ℕ} {R : Roots n} {k : Fin n} {a : ℂ}

lemma basis_cols {X Y : Type} [Fintype X] (M : Matrix Y X ℂ) :
    ∃ g : Fin M.rank → X, (M.submatrix id g).rank = M.rank := by
  obtain ⟨ι,b,hb,span,lin⟩ := exists_linearIndependent' ℂ M.col
  let : Finite ι := Finite.of_injective b hb
  let := Fintype.ofFinite ι
  let e : Fin M.rank ≃ ι :=
    (Fintype.equivFinOfCardEq (by rw [rank_eq_finrank_span_cols,← span,finrank_span_eq_card lin])).symm
  have t : LinearIndependent ℂ (M.submatrix id (b ∘ e)).col := lin.comp e e.injective
  refine ⟨b ∘ e,?_⟩
  rw [rank_eq_finrank_span_cols,finrank_span_eq_card t,Fintype.card_fin]

lemma has_minor {X Y : Type} [Fintype X] [Fintype Y] (M : Matrix Y X ℂ) :
    ∃ (f : Fin M.rank → Y) (g : Fin M.rank → X), (M.submatrix f g).det ≠ 0 := by
  obtain ⟨g,hg⟩ := basis_cols M
  have rows : ∃ f : Fin ((M.submatrix id g)ᵀ).rank → Y,
      ((M.submatrix id g)ᵀ.submatrix id f).rank = ((M.submatrix id g)ᵀ).rank := basis_cols _
  rw [Matrix.rank_transpose,hg] at rows
  obtain ⟨f,hf⟩ := rows
  change (M.submatrix f g)ᵀ.rank = M.rank at hf
  rw [Matrix.rank_transpose] at hf
  refine ⟨f,g,isUnit_iff_ne_zero.mp ?_⟩
  rw [← isUnit_iff_isUnit_det,mulVec_surjective_iff_isUnit.symm]
  change Function.Surjective (M.submatrix f g).mulVecLin
  apply LinearMap.range_eq_top.mp
  apply Submodule.eq_top_of_finrank_eq
  rw [finrank_pi,Fintype.card_fin]
  exact hf

lemma rank_size (R : Roots n) (k : Fin n) (a : ℂ) (b : Grade n) :
    (pairing R k a b).rank = size R k a b := by
  let M := pairing R k a b
  apply le_antisymm
  · obtain ⟨f,g,h⟩ := has_minor M
    apply Finset.le_sup (f := id) (b := M.rank)
    apply mem_filter.mpr
    exact ⟨mem_range.mpr (Nat.lt_succ_of_le (by simpa using M.rank_le_card_width)),f,g,h⟩
  · refine Finset.sup_le fun i hi => ?_
    obtain ⟨f,g,h⟩ := (mem_filter.mp hi).2
    have t := Matrix.rank_submatrix_le M f g
    rw [rank_of_det_ne_zero h,Fintype.card_fin] at t
    exact t

end
end Character475

/-! ## Observation by raising sequences separates vectors in a simple module -/

namespace Character475
open OMA.S_mo_475085 Finset Module Matrix MvPowerSeries
open scoped Classical
noncomputable section

variable {n : ℕ} {R : Roots n} {k : Fin n} {a : ℂ}

variable {V : Type} [AddCommGroup V] [Module ℂ V]
  {v : V} {F E : Fin n → End ℂ V} {π : V →ₗ[ℂ] ℂ}

lemma projection (h : SimpleHighest R k a v F E π) (x : V) (hx : x ∈ piece v F 0) :
    π x • v = x := by
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨w,rfl⟩ := hy
    have empty : w.val = [] := by
      apply List.length_eq_zero_iff.mp
      rw [← ht_content,in_words.mp w.property]
      simp [ht]
    change π (ket v F w.val) • v = ket v F w.val
    rw [h.1,empty]
    simp [ket]
  | zero => simp
  | add x y _ _ a b => rw [map_add,add_smul,a,b]
  | smul c x _ a => rw [map_smul,smul_assoc,a]

lemma separates (h : SimpleHighest R k a v F E π) (b : Grade n) (x : V)
    (hx : x ∈ piece v F b)
    (obs : ∀ w, content w = b → π (raiseWord E w x) = 0) : x = 0 := by
  induction hb : ht b using Nat.strong_induction_on generalizing b x with
  | h m ih =>
    by_cases z : b = 0
    · subst b
      rw [← projection h x hx]
      have hx0 : π x = 0 := obs [] (by simp [content])
      rw [hx0,zero_smul]
    obtain ⟨-, -, -,up,missing,simple⟩ := h
    apply simple b z x hx
    intro i
    by_cases e : b i = 0
    · exact missing b i x hx e
    have le : atom i ≤ b := Finsupp.single_le_iff.mpr (Nat.pos_of_ne_zero e)
    have dec : atom i + (b - atom i) = b := add_tsub_cancel_of_le le
    have lower : ht (b - atom i) < m := by
      have d := congrArg ht dec
      rw [ht_add,ht_atom] at d
      omega
    refine ih _ lower _ _ (up b i x hx) ?_ rfl
    intro w hw
    rw [← raise_cons]
    exact obs (i::w) (by rw [content_cons,hw,dec])

def observe (π : V →ₗ[ℂ] ℂ) (E : Fin n → End ℂ V) (b : Grade n) :
    V →ₗ[ℂ] (↥(words b) → ℂ) :=
  LinearMap.pi fun w => π.comp (raiseWord E w.val)

lemma multiplicity (h : SimpleHighest R k a v F E π) (b : Grade n) :
    finrank ℂ (piece v F b) = size R k a b := by
  let T := observe π E b
  let P := piece v F b
  have inj : Function.Injective (T.comp P.subtype) := by
    refine (injective_iff_map_eq_zero _).mpr fun x hx => Subtype.ext ?_
    refine separates h b x.val x.property fun w hw => ?_
    exact congrFun hx (⟨w,in_words.mpr hw⟩ : ↥(words b))
  have same : T ∘ (fun w : ↥(words b) => ket v F w.val) = (pairing R k a b).col := by
    funext w u
    have eq := words_pair h u.val (Finsupp.single w.val 1)
    rw [realize_one,one_smul] at eq
    exact eq
  rw [← rank_size,rank_eq_finrank_span_cols,← LinearMap.finrank_range_of_inj inj,
    LinearMap.range_comp,Submodule.range_subtype]
  unfold P piece
  rw [Submodule.map_span,← Set.range_comp,same]

instance piece_finite (v : V) (F : Fin n → End ℂ V) (b : Grade n) :
    FiniteDimensional ℂ (piece v F b) :=
  FiniteDimensional.span_of_finite ℂ (Set.finite_range _)

end
end Character475

/-! ## Euler derivations on multivariate formal power series -/

namespace Character475
open OMA.S_mo_475085 Finset Module Matrix MvPowerSeries
open scoped Classical
noncomputable section

variable {n : ℕ} {R : Roots n} {k : Fin n} {a : ℂ}

def delta (i : Fin n) : Series n →ₗ[ℂ] Series n where
  toFun f b := (b i : ℂ) * coeff b f
  map_add' f g := by
    ext b
    change (b i : ℂ) * coeff b (f+g) = (b i : ℂ) * coeff b f + (b i : ℂ) * coeff b g
    rw [map_add,mul_add]
  map_smul' c f := by
    ext b
    change (b i : ℂ) * coeff b (c • f) = c * ((b i : ℂ) * coeff b f)
    rw [map_smul,smul_eq_mul,mul_left_comm]

lemma coeff_delta (i : Fin n) (b : Grade n) (f : Series n) :
    coeff b (delta i f) = (b i : ℂ) * coeff b f := rfl

lemma delta_mul (i : Fin n) (f g : Series n) :
    delta i (f*g) = delta i f * g + f * delta i g := by
  apply MvPowerSeries.ext
  intro b
  rw [coeff_delta,map_add,coeff_mul,coeff_mul,coeff_mul,mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun p hp => ?_
  obtain rfl : p.1 + p.2 = b := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
  rw [coeff_delta,coeff_delta,Finsupp.add_apply,Nat.cast_add]
  ring

lemma delta_one (i : Fin n) : delta i 1 = 0 := by
  simpa using (delta_mul i 1 1).symm

lemma delta_mon (i : Fin n) (r : Grade n) :
    delta i (mon r) = C (r i : ℂ) * mon r := by
  apply MvPowerSeries.ext
  intro b
  rw [coeff_delta,coeff_C_mul,mon,coeff_monomial]
  split
  · subst b; rfl
  · simp

lemma delta_prod (i : Fin n) (s : Finset (Grade n)) (f : Grade n → Series n) :
    delta i (∏ r ∈ s, f r) = ∑ r ∈ s, (∏ t ∈ s.erase r, f t) * delta i (f r) := by
  induction s using Finset.induction_on with
  | empty => simp [delta_one]
  | @insert r s hr ih =>
    rw [prod_insert hr,delta_mul,ih,sum_insert hr,erase_insert hr,mul_sum]
    congr 1
    · exact mul_comm _ _
    refine sum_congr rfl fun t ht => ?_
    have ne : t ≠ r := by rintro rfl; contradiction
    rw [erase_insert_of_ne ne.symm,prod_insert (mt (mem_of_mem_erase) hr),mul_assoc]

end
end Character475

/-! ## Conjugation of the Casimir differential operator -/

namespace Character475
open OMA.S_mo_475085 Finset Module Matrix MvPowerSeries
open scoped Classical
noncomputable section

variable {n : ℕ} {R : Roots n} {k : Fin n} {a : ℂ}

variable (R : Roots n) (L : Fin n → ℂ) (f g : Series n)

def linear := ∑ i, C (2 * (L i + rho R i)) * delta i f

def second := ∑ i, ∑ j, C (R.B i j) * delta i (delta j f)

def mixed := ∑ i, ∑ j, C (R.B i j) * (delta i f * delta j g)

def shift (i : Fin n) := C (L i) * f - ∑ j, C (R.B i j) * delta j f

def heat := linear R L f - second R f

def correction := ∑ i, delta i f * shift R L g i

lemma coeff_shift (b : Grade n) (i : Fin n) :
    coeff b (shift R L f i) = (L i - ∑ j, R.B i j * b j) * coeff b f := by
  simp only [shift,map_sub,map_sum,coeff_C_mul,coeff_delta,sub_mul,sum_mul,mul_assoc]

lemma coeff_heat (b : Grade n) :
    coeff b (heat R L f) = gap R L b * coeff b f := by
  simp only [heat,linear,second,gap,sqLen,map_sub,map_sum,coeff_C_mul,coeff_delta,
    sub_mul,sum_mul,mul_sum]
  congr 1
  · refine sum_congr rfl fun i _ => ?_; ring
  · refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_; ring

lemma mixed_sym : mixed R f g = mixed R g f := by
  unfold mixed
  rw [sum_comm]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [R.sym j i,mul_comm (delta j f)]

lemma second_mul : second R (f*g) =
    second R f * g + f * second R g + mixed R f g + mixed R g f := by
  simp only [second,mixed,delta_mul,map_add,sum_mul,mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  ring

lemma first_mul : linear R L (f*g) =
    linear R 0 f * g + f * linear R L g + 2 * ∑ i, delta i f * (C (L i) * g) := by
  simp only [linear,delta_mul,sum_mul,mul_sum,← sum_add_distrib,Pi.zero_apply,
    map_mul,map_add,map_ofNat,map_zero]
  refine sum_congr rfl fun i _ => ?_
  ring

lemma split_correction : correction R L f g =
    (∑ i, delta i f * (C (L i) * g)) - mixed R f g := by
  simp only [correction,mixed,shift,mul_sub,sum_sub_distrib,mul_sum]
  rw [sub_right_inj]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  ring

lemma heat_mul :
    heat R L (f*g) = heat R 0 f * g + f * heat R L g + 2 * correction R L f g := by
  unfold heat
  rw [first_mul,second_mul,mixed_sym R g,split_correction]
  ring

end
end Character475

/-! ## Taking traces on opposite ends of a root string -/

namespace Character475
open OMA.S_mo_475085 Finset Module Matrix MvPowerSeries
open scoped Classical
noncomputable section

variable {n : ℕ} {R : Roots n} {k : Fin n} {a : ℂ}

def along (R : Roots n) (L : Fin n → ℂ) (f : Series n) (r : Grade n) :=
  ∑ i, C (r i : ℂ) * shift R L f i

lemma coeff_along (L : Fin n → ℂ) (f : Series n) (b r : Grade n) :
    coeff b (along R L f r) = innerAt R L b r * coeff b f := by
  simp only [along,innerAt,map_sum,coeff_C_mul,coeff_shift,sum_mul,mul_assoc]

lemma clear_factors (L : Fin n → ℂ) (f : Series n) (T : Grade n → Series n)
    (cycle : ∀ r ∈ R.pos, (1 - mon r) * T r = mon r * along R L f r) :
    denominator R * (∑ r ∈ R.pos, T r) = -correction R L (denominator R) f := by
  unfold correction
  simp only [denominator,delta_prod,map_sub,delta_one,delta_mon,zero_sub,sum_mul,
    ← Finset.sum_neg_distrib]
  rw [Finset.sum_comm (s := univ) (t := R.pos),mul_sum]
  refine sum_congr rfl fun r hr => ?_
  rw [← prod_erase_mul _ _ hr,mul_assoc,cycle r hr]
  unfold along
  rw [mul_sum,mul_sum]
  refine sum_congr rfl fun i _ => ?_
  ring

variable {V : Type} [AddCommGroup V] [Module ℂ V]
  {v : V} {F : Fin n → End ℂ V}

def traces (J : Grade n → ∀ b, End ℂ (piece v F b)) (r : Grade n) : Series n :=
  fun b => LinearMap.trace ℂ _ (J r b)

lemma scalar_char (h : Casimir R k a v F) :
    denominator R * heat R (weight R k a) (character v F) =
      -2 * correction R (weight R k a) (denominator R) (character v F) := by
  obtain ⟨J,missing,root,scalar⟩ := h
  let T := traces J
  have cycle (r) (hr : r ∈ R.pos) :
      (1 - mon r) * T r = mon r * along R (weight R k a) (character v F) r := by
    apply MvPowerSeries.ext
    intro b
    rw [sub_mul,one_mul,map_sub,mon,coeff_monomial_mul,coeff_monomial_mul]
    by_cases le : r ≤ b
    · rw [if_pos le,if_pos le,one_mul,one_mul,coeff_along]
      obtain ⟨u,rfl⟩ := exists_add_of_le le
      rw [add_tsub_cancel_left]
      obtain ⟨e,f,hf,he⟩ := root r hr u
      change LinearMap.trace ℂ _ (J r (r+u)) - LinearMap.trace ℂ _ (J r u) =
        _ * (finrank ℂ (piece v F u) : ℂ)
      rw [hf,LinearMap.trace_comp_comm',he,map_add,map_smul,LinearMap.trace_id,smul_eq_mul]
      ring
    · rw [if_neg le,if_neg le,sub_zero]
      change LinearMap.trace ℂ _ (J r b) = 0
      rw [missing _ hr _ le,map_zero]
  have equation : heat R (weight R k a) (character v F) = C (2 : ℂ) * ∑ r ∈ R.pos, T r := by
    apply MvPowerSeries.ext
    intro b
    rw [coeff_heat,coeff_C_mul,map_sum]
    have eq := congrArg (LinearMap.trace ℂ _) (scalar b)
    rw [map_smul,map_sum,map_smul,LinearMap.trace_id,smul_eq_mul,smul_eq_mul] at eq
    exact eq.symm
  rw [equation,mul_left_comm,clear_factors _ _ _ cycle,map_ofNat]
  ring

end
end Character475

/-! ## Dot reflections on exterior subsets of positive roots -/

namespace Character475
open OMA.S_mo_475085 Finset Module Matrix MvPowerSeries
open scoped Classical
noncomputable section

variable {n : ℕ} {R : Roots n} {k : Fin n} {a : ℂ}

def reflects (R : Roots n) (i : Fin n) (b c : Grade n) :=
  ∀ j, (c j : ℤ) = (b j : ℤ) + if j = i then 1 - coroot R.A i b else 0

variable {i : Fin n} {b c : Grade n}

lemma flip_coroot (h : reflects R i b c) : coroot R.A i c = 2 - coroot R.A i b := by
  unfold reflects at h
  unfold coroot at *
  simp_rw [h,mul_add,mul_ite,mul_zero]
  rw [sum_add_distrib,sum_ite_eq' univ i,if_pos (mem_univ i),R.diag]
  ring

lemma flip_back (h : reflects R i b c) : reflects R i c b := by
  intro j
  rw [flip_coroot h,h j]
  split <;> ring

lemma flip_equal {d e : Grade n} (h : reflects R i b c) (h' : reflects R i d e) :
    b = d ↔ c = e := by
  constructor
  · rintro rfl
    ext j
    exact_mod_cast (h j).trans (h' j).symm
  · rintro rfl
    ext j
    exact_mod_cast (flip_back h j).trans (flip_back h' j).symm

def total (s : Finset (Grade n)) := ∑ r ∈ s, r

lemma total_coroot (A : Fin n → Fin n → ℤ) (i : Fin n) (s : Finset (Grade n)) :
    (∑ r ∈ s, coroot A i r) = coroot A i (total s) := by
  unfold coroot total
  rw [sum_comm]
  simp only [Finset.sum_apply',Nat.cast_sum,mul_sum]

lemma flip_part {σ : Equiv.Perm (Grade n)}
    (hw : ∀ b ∈ R.pos.erase (atom i), ∀ j,
      (σ b j : ℤ) = (b j : ℤ) - if j = i then coroot R.A i b else 0)
    {s : Finset (Grade n)} (h : s ∈ (R.pos.erase (atom i)).powerset) :
    reflects R i (total s) (atom i + total (s.map σ.toEmbedding)) ∧
    reflects R i (atom i + total s) (total (s.map σ.toEmbedding)) := by
  have t (j : Fin n) : (total (s.map σ.toEmbedding) j : ℤ) =
      (total s j : ℤ) - if j = i then coroot R.A i (total s) else 0 := by
    rw [← total_coroot]
    simp only [total,sum_map,Finset.sum_apply',Nat.cast_sum,Equiv.toEmbedding_apply]
    calc
      _ = ∑ b ∈ s, ((b j : ℤ) - if j = i then coroot R.A i b else 0) :=
        sum_congr rfl fun b hb => hw _ (mem_powerset.mp h hb) _
      _ = _ := by rw [sum_sub_distrib]; by_cases e : j = i <;> simp [e]
  have ca : coroot R.A i (atom i + total s) = 2 + coroot R.A i (total s) := by
    simp [coroot,atom,Finsupp.single_apply,mul_add,sum_add_distrib,R.diag]
  constructor
  · intro j
    rw [Finsupp.add_apply,Nat.cast_add,t]
    by_cases e : j = i
    · simp [e,atom]; ring
    · simp [e,atom]
  · intro j
    rw [ca,Finsupp.add_apply,Nat.cast_add,t]
    by_cases e : j = i
    · simp [e,atom]; ring
    · simp [e,atom]

lemma permute_subsets {s : Finset (Grade n)} {σ : Equiv.Perm (Grade n)}
    (hσ : s.map σ.toEmbedding = s) (g : Finset (Grade n) → ℂ) :
    (∑ t ∈ s.powerset, g (t.map σ.toEmbedding)) = ∑ t ∈ s.powerset, g t := by
  let e := (Finset.mapEmbedding σ.toEmbedding).toEmbedding
  have eq : s.powerset.map e = s.powerset := by
    refine eq_of_subset_of_card_le ?_ (by simp)
    intro t ht
    obtain ⟨u,hu,rfl⟩ := mem_map.mp ht
    apply mem_powerset.mpr
    change u.map σ.toEmbedding ⊆ s
    exact (Finset.map_subset_map.mpr (mem_powerset.mp hu)).trans hσ.le
  calc
    _ = ∑ t ∈ s.powerset.map e, g t := (sum_map _ e g).symm
    _ = _ := by rw [eq]

end
end Character475

/-! ## Denominator antisymmetry and existence of reflected grades -/

namespace Character475
open OMA.S_mo_475085 Finset Module Matrix MvPowerSeries
open scoped Classical
noncomputable section

variable {n : ℕ} {R : Roots n} {k : Fin n} {a : ℂ}

variable {i : Fin n} {b c : Grade n}

lemma prod_mon (s : Finset (Grade n)) : (∏ r ∈ s, mon r) = mon (total s) := by
  induction s using Finset.induction_on with
  | empty => simp [mon,total,monomial_zero_eq_C]
  | @insert r s hr ih =>
    rw [prod_insert hr,ih]
    simp only [mon,total,sum_insert hr,monomial_mul_monomial,one_mul]

def contribution (i : Fin n) (b : Grade n) (s : Finset (Grade n)) : ℂ :=
  (-1)^s.card * ((if b = total s then 1 else 0) -
    if b = atom i + total s then 1 else 0)

lemma signed_subsets (R : Roots n) (i : Fin n) (b : Grade n) :
    coeff b (denominator R) =
      ∑ s ∈ (R.pos.erase (atom i)).powerset, contribution i b s := by
  unfold denominator
  rw [← mul_prod_erase _ _ (R.simple i),prod_sub,mul_sum,map_sum]
  refine sum_congr rfl fun s _ => ?_
  rw [prod_const_one,mul_one,prod_mon,mul_left_comm]
  have h : (-1 : Series n)^s.card = C ((-1 : ℂ)^s.card) := by simp
  rw [h,coeff_C_mul,sub_mul,one_mul,map_sub]
  simp [mon,monomial_mul_monomial,coeff_monomial,contribution]

lemma anti (h : reflects R i b c) :
    coeff c (denominator R) = -coeff b (denominator R) := by
  obtain ⟨σ,hσ,hview⟩ := R.reflect i
  rw [signed_subsets R i c,signed_subsets R i b,← permute_subsets hσ (contribution i c),
    ← sum_neg_distrib]
  refine sum_congr rfl fun s hs => ?_
  obtain ⟨e,f⟩ := flip_part hview hs
  simp only [contribution,card_map,← flip_equal h f,← flip_equal h e]
  ring

lemma next_grade (i : Fin n) (nz : coeff b (denominator R) ≠ 0) :
    ∃ c, reflects R i b c := by
  rw [signed_subsets R i b] at nz
  obtain ⟨s,hs,he⟩ := exists_ne_zero_of_sum_ne_zero nz
  obtain ⟨σ,hσ,hview⟩ := R.reflect i
  obtain ⟨e,f⟩ := flip_part hview hs
  by_cases h : b = total s
  · subst b; exact ⟨_,e⟩
  by_cases d : b = atom i + total s
  · subst b; exact ⟨_,f⟩
  exact False.elim (he (by simp [contribution,h,d]))

end
end Character475

/-! ## Support of the Weyl denominator on the Weyl vector sphere -/

namespace Character475
open OMA.S_mo_475085 Finset Module Matrix MvPowerSeries
open scoped Classical
noncomputable section

variable {n : ℕ} {R : Roots n} {k : Fin n} {a : ℂ}

variable {i : Fin n} {b c : Grade n}

lemma row_coroot (R : Roots n) (i : Fin n) (b : Grade n) :
    (∑ j, R.B i j * b j) = rho R i * (coroot R.A i b : ℂ) := by
  simp only [coroot,Int.cast_sum,Int.cast_mul,Int.cast_natCast,mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [R.compat i j,rho,mul_assoc]

lemma gap_preserved (h : reflects R i b c) : gap R 0 c = gap R 0 b := by
  let d : ℂ := 1 - coroot R.A i b
  have q (j) : (c j : ℂ) = (b j : ℂ) + if j = i then d else 0 := by
    have r := congrArg (Int.cast : ℤ → ℂ) (h j)
    simpa [d,apply_ite (Int.cast : ℤ → ℂ)] using r
  have row (j) : (∑ t, R.B j t * c t) =
      (∑ t, R.B j t * b t) + R.B j i * d := by
    simp only [q,mul_add,sum_add_distrib,mul_ite,mul_zero,sum_ite_eq',mem_univ,if_true]
  have lin : (∑ j, 2 * rho R j * c j) = (∑ j, 2 * rho R j * b j) + 2 * rho R i * d := by
    simp only [q,mul_add,sum_add_distrib,mul_ite,mul_zero,sum_ite_eq',mem_univ,if_true]
  have quad : sqLen R.B c = sqLen R.B b +
      (rho R i * (coroot R.A i b : ℂ)) * d +
      d * (rho R i * (coroot R.A i b : ℂ) + R.B i i * d) := by
    rw [← row_coroot]
    unfold sqLen
    conv_lhs =>
      arg 2
      ext j
      rw [row,q,add_mul,mul_add]
    rw [sum_add_distrib,sum_add_distrib,Finset.sum_mul]
    simp only [ite_mul,zero_mul,sum_ite_eq',mem_univ,if_true]
    congr 2
    refine sum_congr rfl fun t _ => ?_
    rw [R.sym t i]
    ring
  simp only [gap,Pi.zero_apply,zero_add,quad,lin]
  unfold d rho
  ring

lemma smaller (h : reflects R i b c) (pos : 1 ≤ coroot R.A i b) (ne : b ≠ c) :
    ht c < ht b := by
  have high : 1 < coroot R.A i b := by
    by_contra! he
    apply ne
    ext j
    have e := h j
    split at e <;> omega
  apply Finset.sum_lt_sum
  · intro j _
    have e := h j
    split at e <;> omega
  · refine ⟨i,mem_univ _,?_⟩
    have e := h i
    rw [if_pos rfl] at e
    omega

lemma radius (nz : coeff b (denominator R) ≠ 0) : gap R 0 b = 0 := by
  induction hb : ht b using Nat.strong_induction_on generalizing b with
  | h m ih =>
    by_cases z : b = 0
    · subst b; simp [gap,sqLen]
    obtain ⟨i,pos⟩ := R.positive b z
    obtain ⟨c,hc⟩ := next_grade i nz
    have ne : b ≠ c := by
      rintro rfl
      have s := anti hc
      exact nz (by linear_combination s / 2)
    rw [← gap_preserved hc]
    refine ih _ (hb ▸ smaller hc pos ne) ?_ rfl
    rwa [anti hc,neg_ne_zero]

lemma den_annihilated (R : Roots n) : heat R 0 (denominator R) = 0 := by
  apply MvPowerSeries.ext
  intro b
  rw [coeff_heat,map_zero]
  by_cases h : coeff b (denominator R) = 0
  · rw [h,mul_zero]
  · rw [radius h,zero_mul]

end
end Character475

/-! ## The finite numerator and explicit coordinate cutoff -/

namespace Character475
open OMA.S_mo_475085 Finset Module Matrix MvPowerSeries
open scoped Classical
noncomputable section

variable {n : ℕ} {R : Roots n} {k : Fin n} {a : ℂ}

lemma in_shell {b : Grade n} (eq : gap R (weight R k a) b = 0) : b ∈ shell R k a := by
  apply mem_filter.mpr
  refine ⟨mem_Icc.mpr ⟨zero_le,?_⟩,eq⟩
  obtain ⟨m,-,hmax⟩ := exists_max_image univ (fun j => b j) ⟨k,mem_univ _⟩
  suffices b m ≤ cutoff R k a from fun j => (hmax j (mem_univ _)).trans this
  by_cases z : b m = 0
  · simp [z]
  let f := fun i => 2 * (weight R k a i + rho R i)
  have q : (∑ i, f i * b i) = sqLen R.B b := sub_eq_zero.mp eq
  have bound : (b m : ℝ)^2 ≤ (R.K * ∑ i, ‖f i‖) * b m := by
    calc
      _ ≤ R.K * ‖sqLen R.B b‖ := R.bound _ _
      _ = R.K * ‖∑ i, f i * b i‖ := by rw [q]
      _ ≤ R.K * ∑ i, ‖f i * b i‖ :=
        mul_le_mul_of_nonneg_left (norm_sum_le _ _) R.Kpos.le
      _ ≤ R.K * ∑ i, ‖f i‖ * (b m : ℝ) := by
        apply mul_le_mul_of_nonneg_left _ R.Kpos.le
        refine sum_le_sum fun i _ => ?_
        rw [norm_mul,Complex.norm_natCast]
        exact mul_le_mul_of_nonneg_left (by exact_mod_cast hmax i (mem_univ _)) (norm_nonneg _)
      _ = _ := by rw [← sum_mul,mul_assoc]
  rw [sq] at bound
  have pos : 0 < (b m : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero z
  have small := le_of_mul_le_mul_right bound pos
  exact_mod_cast small.trans (Nat.le_ceil _)

variable {V : Type} [AddCommGroup V] [Module ℂ V]
  {v : V} {F E : Fin n → End ℂ V} {π : V →ₗ[ℂ] ℂ}

lemma support (h : Casimir R k a v F) (b : Grade n)
    (nz : coeff b (denominator R * character v F) ≠ 0) : b ∈ shell R k a := by
  have eq : heat R (weight R k a) (denominator R * character v F) = 0 := by
    rw [heat_mul,scalar_char h,den_annihilated]
    ring
  have hq := congrArg (coeff b) eq
  rw [coeff_heat,map_zero] at hq
  exact in_shell ((mul_eq_zero.mp hq).resolve_right nz)

lemma formula (h : SimpleHighest R k a v F E π) (c : Casimir R k a v F) :
    denominator R * character v F = numerator R k a := by
  apply MvPowerSeries.ext
  intro b
  rw [numerator,map_sum]
  simp only [coeff_monomial]
  rw [sum_ite_eq]
  split
  · rw [coeff_mul]
    refine sum_congr rfl fun p _ => ?_
    rw [← multiplicity h]
    rfl
  · rename_i absent
    exact by_contradiction fun nz => absent (support c _ nz)

end
end Character475

open OMA.S_mo_475085 Character475

theorem OMA.solution : type_of% @OMA.S_mo_475085.main := by
  intro n R k a V _ _ v F E π h c
  exact ⟨multiplicity h,Character475.support c,formula h c⟩
