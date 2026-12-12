import FormalConjectures.ErdosProblems.«272»

/-!
# A finite sum formula for arithmetic-intersection families

The inner counts are products over points of the interval. A point contributes
the number of subsets of a label set allowed by certain local restrictions.
The outer signed sum runs over subsets of restrictions. A three-point
certificate theorem gives a polynomial cutoff for the number of labels.
-/

open Finset

namespace ReflectionCount

def Good (X : Finset ℕ) : Prop := ∃ l > 0, (X : Set ℕ).IsAPOfLength l

def Closed (X : Finset ℕ) : Prop :=
  ∀ x ∈ X, ∀ y ∈ X, ∀ z ∈ X, x < y → y < z → x + z - y ∈ X

variable {X Y : Finset ℕ} {a b z : ℕ}

lemma outward (h : Good X) : X.Nonempty ∧ Closed X := by
  obtain ⟨l, hl, a, d, -, he⟩ := h
  have mem (x : ℕ) : x ∈ X ↔ ∃ i : ℕ, (i : ℕ∞) < l ∧ a + i * d = x := by
    change x ∈ (X : Set ℕ) ↔ _
    rw [he]
    simp
  refine ⟨⟨a, (mem a).2 ⟨0, by simpa using hl, by simp⟩⟩, ?_⟩
  intro x hx y hy z hz hxy hyz
  obtain ⟨i, _, rfl⟩ := (mem x).1 hx
  obtain ⟨j, _, rfl⟩ := (mem y).1 hy
  obtain ⟨k, hk, rfl⟩ := (mem z).1 hz
  have ij : i < j := by
    by_contra! hji
    exact hxy.not_ge (Nat.add_le_add_left (Nat.mul_le_mul_right d hji) a)
  have jk : j < k := by
    by_contra! hkj
    exact hyz.not_ge (Nat.add_le_add_left (Nat.mul_le_mul_right d hkj) a)
  refine (mem _).2 ⟨i + k - j, lt_of_le_of_lt (by exact_mod_cast (show i+k-j ≤ k by omega)) hk, ?_⟩
  rw [Nat.sub_mul, Nat.add_mul]
  omega

def FirstTwo (X : Finset ℕ) (a b : ℕ) : Prop :=
  a ∈ X ∧ b ∈ X ∧ a < b ∧ ∀ u ∈ X, u ≠ a → b ≤ u

lemma firstTwo (h : 1 < #X) : ∃ a b, FirstTwo X a b := by
  obtain ⟨a, ha, hmin⟩ := exists_min_image X id (card_pos.mp (by omega))
  have hne : (X.erase a).Nonempty := card_pos.mp (by rw [card_erase_of_mem ha]; omega)
  obtain ⟨b, hb, hbmin⟩ := exists_min_image (X.erase a) id hne
  obtain ⟨hne, hb⟩ := mem_erase.mp hb
  exact ⟨a, b, ha, hb, lt_of_le_of_ne (hmin b hb) hne.symm,
    fun u hu hn => hbmin u (mem_erase.mpr ⟨hn, hu⟩)⟩

/-- Reflection in the outer pair descends by exactly the first gap. -/
lemma descend (hc : Closed X) (h : FirstTwo X a b) (hz : z ∈ X) :
    ∃ r : ℕ, a + r * (b-a) = z ∧ ∀ j ≤ r, a + j * (b-a) ∈ X := by
  induction z using Nat.strong_induction_on with
  | h z ih =>
    obtain ⟨ha, hb, hab, hmin⟩ := h
    by_cases hza : z = a
    · exact ⟨0, by simp [hza], by simpa using ha⟩
    have hbz := hmin z hz hza
    have hw : a + z - b ∈ X := by
      rcases hbz.eq_or_lt with e|e
      · simpa [e] using ha
      · exact hc a ha b hb z hz hab e
    obtain ⟨r, hr, hm⟩ := ih _ (by show a + z - b < z; omega) hw
    have hs : a + (r + 1) * (b-a) = z := by rw [Nat.succ_mul]; omega
    refine ⟨r+1, hs, fun j hj => ?_⟩
    rcases hj.eq_or_lt with e|e
    · rwa [e, hs]
    · exact hm j (by omega)

lemma towards (hne : X.Nonempty) (hc : Closed X) : Good X := by
  by_cases hs : #X ≤ 1
  · obtain ⟨a, ha⟩ := hne
    have he : X = {a} := by
      ext u
      rw [mem_singleton]
      exact ⟨fun hu => card_le_one.mp hs u hu a ha, fun e => e.symm ▸ ha⟩
    exact ⟨1, by simp, a, 0, Set.IsAPOfLengthWith.one.mpr (by simp [he])⟩
  obtain ⟨a,b,h⟩ := firstTwo (lt_of_not_ge hs)
  let z := X.max' hne
  obtain ⟨r, hr, hm⟩ := descend hc h (show z ∈ X from X.max'_mem hne)
  have hd : 0 < b-a := Nat.sub_pos_of_lt h.2.2.1
  have mem (x : ℕ) : x ∈ X ↔ ∃ i < r+1, a+i*(b-a) = x := by
    constructor
    · intro hx
      obtain ⟨i, hi, -⟩ := descend hc h hx
      have le : i ≤ r := by
        have hle : x ≤ z := X.le_max' x hx
        rw [← hi, ← hr] at hle
        exact Nat.le_of_mul_le_mul_right (Nat.le_of_add_le_add_left hle) hd
      exact ⟨i, by omega, hi⟩
    · rintro ⟨i, hi, rfl⟩
      exact hm i (by omega)
  have he : X = (range (r+1)).image (fun i => a+i*(b-a)) := by
    ext x
    simp [mem x]
  have hcX : #X = r+1 := by
    rw [he, card_image_of_injective, card_range]
    intro i j e
    exact Nat.eq_of_mul_eq_mul_right hd (Nat.add_left_cancel e)
  refine ⟨↑(r+1), by positivity, a, b-a, by simp [hcX], ?_⟩
  ext x
  simp only [Set.mem_ofPred_eq, mem_coe, mem x, Nat.cast_lt, exists_prop,
    nsmul_eq_mul, Nat.cast_id]

lemma triple_card (x y z : ℕ) : #({x,y,z} : Finset ℕ) ≤ 3 := by
  have h := card_insert_le x ({y,z} : Finset ℕ)
  have h' := card_insert_le y ({z} : Finset ℕ)
  rw [card_singleton] at h'
  omega

/-- In a closed set the endpoints and second point force the whole set.
In a nonclosed set one obstruction excludes all closed subsets containing it. -/
lemma certificate (X : Finset ℕ) :
    ∃ U ⊆ X, #U ≤ 3 ∧ ∀ Y ⊆ X, U ⊆ Y → Closed Y → X ⊆ Y := by
  by_cases hs : #X ≤ 1
  · exact ⟨X, Subset.rfl, by omega, fun _ _ h _ => h⟩
  by_cases hc : Closed X
  · obtain ⟨a, b, h⟩ := firstTwo (lt_of_not_ge hs)
    have hne : X.Nonempty := ⟨a, h.1⟩
    let z := X.max' hne
    have hz : z ∈ X := X.max'_mem hne
    refine ⟨{a,b,z}, by simp [insert_subset_iff, h.1, h.2.1, hz], triple_card _ _ _, ?_⟩
    intro Y hY hu hcY x hx
    have hy : FirstTwo Y a b := ⟨hu (by simp), hu (by simp), h.2.2.1,
      fun u hmem he => h.2.2.2 u (hY hmem) he⟩
    obtain ⟨r, hr, hm⟩ := descend hcY hy (show z ∈ Y from hu (by simp))
    obtain ⟨i, hi, -⟩ := descend hc h hx
    have hle : x ≤ z := X.le_max' x hx
    rw [← hi, ← hr] at hle
    rw [← hi]
    exact hm _ (Nat.le_of_mul_le_mul_right (Nat.le_of_add_le_add_left hle)
      (Nat.sub_pos_of_lt h.2.2.1))
  · unfold Closed at hc
    push Not at hc
    obtain ⟨x, hx, y, hy, z, hz, hxy, hyz, hw⟩ := hc
    refine ⟨{x,y,z}, by simp [insert_subset_iff, hx,hy,hz], triple_card _ _ _, ?_⟩
    intro Y hY hu hcY
    exact (hw (hY (hcY x (hu (by simp)) y (hu (by simp)) z (hu (by simp)) hxy hyz))).elim

abbrev ground (n : ℕ) := Icc 1 n

def cutoff (n : ℕ) := ∑ i ∈ range 4, n.choose i

lemma size_bound {n : ℕ} {F : Finset (Finset ℕ)} (hf : Erdos272.IsArithInterSet n F) :
    #F ≤ cutoff n := by
  choose code hsub hcard hforce using certificate
  have hinj : Set.InjOn code (F : Set (Finset ℕ)) := by
    intro X hX Y hY he
    by_contra ne
    have hc := (outward (hf.2 hX hY ne)).2
    have hu : code X ⊆ X ∩ Y := subset_inter (hsub X) (he.symm ▸ hsub Y)
    have hx := hforce X _ inter_subset_left hu hc
    have hy := hforce Y _ inter_subset_right (he ▸ hu) hc
    exact ne (Subset.antisymm (Subset.trans hx inter_subset_right) (Subset.trans hy inter_subset_left))
  have hs : F.image code ⊆ (range 4).biUnion (fun i => powersetCard i (ground n)) := by
    intro u hu
    obtain ⟨X, hX, rfl⟩ := mem_image.mp hu
    exact mem_biUnion.mpr ⟨#(code X), mem_range.mpr (Nat.lt_succ_of_le (hcard X)),
      mem_powersetCard.mpr ⟨Subset.trans (hsub X) (mem_powerset.mp (hf.1 hX)), rfl⟩⟩
  calc
    #F = #(F.image code) := (card_image_of_injOn hinj).symm
    _ ≤ _ := card_le_card hs
    _ ≤ _ := card_biUnion_le
    _ = cutoff n := by simp [cutoff, ground]

/- ## Event types and one-point factors -/

abbrev Point (n : ℕ) := ↥(ground n)
abbrev Mask (t : ℕ) := Finset (Fin t)
abbrev Kind (n : ℕ) := Bool ⊕ (Point n × Point n × Point n)
abbrev Event (n t : ℕ) := Fin t × Fin t × Kind n

variable {n t : ℕ}

def ordered : Kind n → Prop
  | .inl _ => True
  | .inr (x,y,z) => x.val < y.val ∧ y.val < z.val

instance (k : Kind n) : Decidable (ordered k) := by
  rcases k with b|⟨x,y,z⟩ <;> simp only [ordered] <;> infer_instance

def events (n t : ℕ) : Finset (Event n t) :=
  univ.filter fun e => e.1 ≠ e.2.1 ∧ ordered e.2.2

def localTest (i j : Fin t) (p : Point n) (S : Mask t) : Kind n → Prop
  | .inl false => (i ∈ S ↔ j ∈ S)
  | .inl true => ¬(i ∈ S ∧ j ∈ S)
  | .inr (x,y,z) =>
    ((p = x ∨ p = y ∨ p = z) → i ∈ S ∧ j ∈ S) ∧
    (p.val = x.val + z.val - y.val → ¬(i ∈ S ∧ j ∈ S))

instance (i j : Fin t) (p : Point n) (S : Mask t) (k : Kind n) :
    Decidable (localTest i j p S k) := by
  rcases k with (_|_)|⟨x,y,z⟩ <;> simp only [localTest] <;> infer_instance

def choices (J : Finset (Event n t)) (p : Point n) : Finset (Mask t) :=
  univ.filter fun S => ∀ e ∈ J, localTest e.1 e.2.1 p S e.2.2

def signedCount (n t : ℕ) : ℤ :=
  ∑ J ∈ (events n t).powerset, (-1 : ℤ)^#J * ∏ p : Point n, (#(choices J p) : ℤ)

abbrev Table (n t : ℕ) := Point n → Mask t

open scoped Classical in
noncomputable def hits (f : Table n t) : Finset (Event n t) :=
  (events n t).filter fun e => ∀ p, localTest e.1 e.2.1 p (f p) e.2.2

lemma mem_hits (f : Table n t) (i j : Fin t) (k : Kind n) :
    (i,j,k) ∈ hits f ↔ i ≠ j ∧ ordered k ∧ ∀ p, localTest i j p (f p) k := by
  simp [hits, events, and_assoc]

open scoped Classical

lemma joint (J : Finset (Event n t)) (hj : J ⊆ events n t) :
    (univ.filter fun f : Table n t => J ⊆ hits f) = Fintype.piFinset (choices J) := by
  classical
  ext f
  simp only [mem_filter, mem_univ, true_and, Fintype.mem_piFinset, choices]
  constructor
  · intro h p e he
    exact (mem_filter.mp (h he)).2 p
  · intro h e he
    exact mem_filter.mpr ⟨hj he, fun p => h p e he⟩

lemma signed_eq (n t : ℕ) :
    signedCount n t = #({f : Table n t | hits f = ∅} : Finset _) := by
  classical
  have hmul (J : Finset (Event n t)) (hj : J ∈ (events n t).powerset) :
      (-1 : ℤ)^#J * ∏ p : Point n, (#(choices J p) : ℤ) =
      ∑ f : Table n t, if J ⊆ hits f then (-1 : ℤ)^#J else 0 := by
    rw [← sum_filter, joint J (mem_powerset.mp hj), sum_const, Fintype.card_piFinset,
      nsmul_eq_mul, Nat.cast_prod, mul_comm]
  unfold signedCount
  rw [sum_congr rfl hmul, sum_comm, card_filter, Nat.cast_sum]
  refine sum_congr rfl fun f _ => ?_
  have hs : ((events n t).powerset.filter fun J => J ⊆ hits f) = (hits f).powerset := by
    ext J
    simp only [mem_filter, mem_powerset, and_iff_right_iff_imp]
    exact fun h => Subset.trans h (filter_subset _ _)
  rw [← sum_filter, hs, sum_powerset_neg_one_pow_card]
  simp

def row (f : Table n t) (i : Fin t) : Finset ℕ :=
  (univ.filter fun p : Point n => i ∈ f p).image Subtype.val

lemma row_sub (f : Table n t) (i : Fin t) : row f i ⊆ ground n := by
  intro x hx
  obtain ⟨p, _, rfl⟩ := mem_image.mp hx
  exact p.property

@[simp]
lemma mem_row (f : Table n t) (i : Fin t) (p : Point n) :
    p.val ∈ row f i ↔ i ∈ f p := by
  constructor
  · intro h
    obtain ⟨q, hq, e⟩ := mem_image.mp h
    have he : q = p := Subtype.ext e
    exact he ▸ (mem_filter.mp hq).2
  · intro h
    exact mem_image.mpr ⟨p, mem_filter.mpr ⟨mem_univ _, h⟩, rfl⟩

lemma reflect_mem {x y z : Point n} (hxy : x.val < y.val) (hyz : y.val < z.val) :
    x.val + z.val - y.val ∈ ground n := by
  have hx := mem_Icc.mp x.property
  have hz := mem_Icc.mp z.property
  apply mem_Icc.mpr
  omega

lemma on_pair (f : Table n t) (i j : Fin t) (hne : i ≠ j) :
    (∀ k, (i,j,k) ∉ hits f) ↔ row f i ≠ row f j ∧ Good (row f i ∩ row f j) := by
  constructor
  · intro h
    have diff : row f i ≠ row f j := by
      intro e
      apply h (.inl false)
      refine (mem_hits _ _ _ _).2 ⟨hne, trivial, fun p => ?_⟩
      change i ∈ f p ↔ j ∈ f p
      rw [← mem_row, ← mem_row, e]
    have overlap : (row f i ∩ row f j).Nonempty := by
      by_contra hdis
      apply h (.inl true)
      refine (mem_hits _ _ _ _).2 ⟨hne, trivial, fun p hp => hdis ⟨p.val, ?_⟩⟩
      simpa using (show i ∈ f p ∧ j ∈ f p from hp)
    refine ⟨diff, towards overlap ?_⟩
    intro x hx y hy z hz hxy hyz
    by_contra hw
    have m {u : ℕ} (hu : u ∈ row f i ∩ row f j) := row_sub f i (mem_inter.mp hu).1
    let X : Point n := ⟨x, m hx⟩
    let Y : Point n := ⟨y, m hy⟩
    let Z : Point n := ⟨z, m hz⟩
    apply h (.inr (X,Y,Z))
    refine (mem_hits _ _ _ _).2 ⟨hne, ⟨hxy, hyz⟩, fun p => ⟨?_, ?_⟩⟩
    · rw [← mem_row, ← mem_row, ← mem_inter]
      rintro (rfl|rfl|rfl)
      · exact hx
      · exact hy
      · exact hz
    · intro he
      rw [← mem_row, ← mem_row, ← mem_inter, he]
      exact hw
  · rintro ⟨hd,hg⟩ k hk
    obtain ⟨-, hord, hall⟩ := (mem_hits _ _ _ _).mp hk
    obtain ⟨ho, hc⟩ := outward hg
    match k with
    | .inl false =>
      apply hd
      have eq (p : Point n) : p.val ∈ row f i ↔ p.val ∈ row f j := by
        rw [mem_row, mem_row]
        exact hall p
      exact Subset.antisymm (fun u hu => (eq ⟨u,row_sub f i hu⟩).1 hu)
        (fun u hu => (eq ⟨u,row_sub f j hu⟩).2 hu)
    | .inl true =>
      obtain ⟨u,hu⟩ := ho
      let p : Point n := ⟨u,row_sub f i (mem_inter.mp hu).1⟩
      apply hall p
      simpa using (show p.val ∈ row f i ∩ row f j from hu)
    | .inr (x,y,z) =>
      have mem (p : Point n) (hp : p = x ∨ p = y ∨ p = z) :
          p.val ∈ row f i ∩ row f j := by simpa using (hall p).1 hp
      let w : Point n := ⟨x.val + z.val - y.val, reflect_mem hord.1 hord.2⟩
      have hw : w.val ∈ row f i ∩ row f j :=
        hc _ (mem x (by simp)) _ (mem y (by simp)) _ (mem z (by simp)) hord.1 hord.2
      exact (hall w).2 rfl (by simpa using hw)

lemma avoids (f : Table n t) :
    hits f = ∅ ↔ ∀ i j, i ≠ j → row f i ≠ row f j ∧ Good (row f i ∩ row f j) := by
  constructor
  · intro h i j hij
    exact (on_pair f i j hij).mp (by simp [h])
  · intro h
    apply eq_empty_iff_forall_notMem.mpr
    rintro ⟨i,j,k⟩ he
    have hij := ((mem_hits _ _ _ _).mp he).1
    exact (on_pair f i j hij).mpr (h i j hij) k he

lemma count_pos (n t : ℕ) : 0 < signedCount n t ↔
    ∃ F, Erdos272.IsArithInterSet n F ∧ #F = t := by
  rw [signed_eq, Nat.cast_pos, card_pos]
  constructor
  · rintro ⟨f, hf⟩
    have h := (avoids f).mp (mem_filter.mp hf).2
    refine ⟨univ.image (row f), ⟨?_, ?_⟩, ?_⟩
    · intro X hx
      obtain ⟨i, -, rfl⟩ := mem_image.mp hx
      exact mem_powerset.mpr (row_sub _ _)
    · intro X hx Y hy hxy
      obtain ⟨i, -, rfl⟩ := mem_image.mp hx
      obtain ⟨j, -, rfl⟩ := mem_image.mp hy
      exact (h i j (fun e => hxy (congrArg (row f) e))).2
    · have hi : Function.Injective (row f) := by
        intro i j e
        exact by_contra fun hij => (h i j hij).1 e
      rw [card_image_of_injective _ hi]
      simp
  · rintro ⟨F, hf, hc⟩
    let g : Fin t ≃ ↥F := (Fintype.equivFinOfCardEq (by simpa using hc)).symm
    let f : Table n t := fun p => univ.filter fun i => p.val ∈ (g i).val
    have eq (i : Fin t) : row f i = (g i).val := by
      have hp (p : Point n) : p.val ∈ row f i ↔ p.val ∈ (g i).val := by simp [f]
      have hsub := mem_powerset.mp (hf.1 (g i).property)
      exact Subset.antisymm (fun u hu => (hp ⟨u,row_sub f i hu⟩).1 hu)
        (fun u hu => (hp ⟨u,hsub hu⟩).2 hu)
    refine ⟨f, mem_filter.mpr ⟨mem_univ _, (avoids f).mpr ?_⟩⟩
    intro i j hij
    rw [eq, eq]
    have hg : (g i).val ≠ (g j).val := fun h => hij (g.injective (Subtype.ext h))
    exact ⟨hg, hf.2 (g i).property (g j).property hg⟩

lemma threshold (n : ℕ) :
    Erdos272.maxArithInterCard n ≤ cutoff n ∧
    ∀ t, 0 < signedCount n t ↔ t ≤ Erdos272.maxArithInterCard n := by
  let S := {t | ∃ F, Erdos272.IsArithInterSet n F ∧ #F = t}
  have hne : S.Nonempty := ⟨0, ∅, ⟨empty_subset _, by simp⟩, rfl⟩
  have hub : ∀ t ∈ S, t ≤ cutoff n := by
    rintro t ⟨F, hf, rfl⟩
    exact size_bound hf
  have hb : BddAbove S := ⟨cutoff n, fun t ht => hub t ht⟩
  have hm : sSup S ∈ S := Nat.sSup_mem hne hb
  have eq : Erdos272.maxArithInterCard n = sSup S := by
    unfold Erdos272.maxArithInterCard
    congr 1
    ext t
    simp [S]
  rw [eq]
  refine ⟨hub _ hm, fun t => (count_pos n t).trans ⟨fun h => le_csSup hb h, ?_⟩⟩
  intro ht
  obtain ⟨F, hf, he⟩ := hm
  obtain ⟨A, ha, hcard⟩ := exists_subset_card_eq (show t ≤ #F by omega)
  exact ⟨A, ⟨Subset.trans ha hf.1, hf.2.mono ha⟩, hcard⟩

end ReflectionCount

open ReflectionCount

/-- The number of positive signed counts within the three-point bound. -/
def OMA.answer : ℕ → ℕ := fun n =>
  ∑ t ∈ Icc 1 (cutoff n), if 0 < signedCount n t then 1 else 0

theorem OMA.solution :
    Erdos272.erdos_272.answer = OMA.answer → type_of% @Erdos272.erdos_272 := by
  intro he n _
  rw [he]
  obtain ⟨hb, hp⟩ := threshold n
  have hs : ((Icc 1 (cutoff n)).filter fun t => 0 < signedCount n t) =
      Icc 1 (Erdos272.maxArithInterCard n) := by
    ext t
    simp only [mem_filter, mem_Icc, hp]
    omega
  unfold OMA.answer
  rw [← sum_filter, hs]
  simp
