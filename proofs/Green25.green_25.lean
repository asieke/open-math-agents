import FormalConjectures.GreensOpenProblems.«25»

/-!
# A simultaneous arithmetic cutoff for monochromatic restricted sums

For S = [1,N] and h = floor((N−1)/10), take every h-element subset T of
{0,...,2N−1}. On S join distinct x,y when x+y belongs to T. Write a(T,U)
for the number of cliques, including the empty clique, induced on U ⊆ S.

For each k = 1,...,N compute the signed power sum

  W(T,k) = ∑_{R ⊆ S} (−1)^|R| a(T,S∖R)^k.

The cutoff L(N) is the number of k for which W(T,k) vanishes for all T.
The answer consists of precisely the sequences with 1 ≤ k(N) ≤ L(N)
eventually. The equivalence holds pointwise for every N and k.

The sieve counts ordered clique covers, allowing overlaps and empty
cliques. From a cover assign one color to each vertex. Recolor a repeated
vertex with a fresh color until every label is used, preserving the allowed
sums. This proves the equivalence for exactly k nonempty disjoint classes
and gives the monotonicity needed for a single cutoff.

For each T the clique table can be shared across all powers. The number
of subset tests to tabulate all a(T,S∖R) is exactly binom(2N,h) 3^N.
No partitions need be enumerated. The formula also gives L(N)=N−1 for
1 ≤ N ≤ 10 and L(N)=floor((N−1)/2) for 11 ≤ N ≤ 30, proved below.
This exact finite test leaves the simpler asymptotic growth of L open.
-/

namespace SumThreshold
open Finset

abbrev Block := Finset ℕ
variable {S T R : Block} {k : ℕ}

def Allowed (T A : Block) : Prop := ∀ x ∈ A, ∀ y ∈ A, x ≠ y → x+y ∈ T

instance (T A : Block) : Decidable (Allowed T A) := by unfold Allowed; infer_instance

def cliques (S T : Block) : Finset Block := S.powerset.filter (Allowed T)

def sieve (S T : Block) (k : ℕ) : ℤ :=
  ∑ R ∈ S.powerset, (-1 : ℤ)^R.card * ((cliques (S \ R) T).card : ℤ)^k

def words (S T : Block) (k : ℕ) : Finset (Fin k → Block) :=
  Fintype.piFinset fun _ => cliques S T

def missing (S : Block) (w : Fin k → Block) : Block := S \ univ.biUnion w

lemma mem_words (w : Fin k → Block) :
    w ∈ words S T k ↔ ∀ i, w i ⊆ S ∧ Allowed T (w i) := by
  simp [words, Fintype.mem_piFinset, cliques]

lemma missing_eq (w : Fin k → Block) :
    missing S w = ∅ ↔ ∀ x ∈ S, ∃ i, x ∈ w i := by
  simp [missing, sdiff_eq_empty_iff_subset, subset_iff]

lemma restrict_words (hR : R ⊆ S) (T : Block) (k : ℕ) :
    words (S \ R) T k = (words S T k).filter (fun w => R ⊆ missing S w) := by
  ext w
  simp only [mem_words,mem_filter,missing,subset_iff,mem_sdiff,mem_biUnion,mem_univ,true_and]
  rw [subset_iff] at hR
  grind

lemma row_sum (hR : R ⊆ S) (T : Block) (k : ℕ) :
    (-1 : ℤ)^R.card * ((cliques (S \ R) T).card : ℤ)^k =
      ∑ w ∈ words S T k, if R ⊆ missing S w then (-1 : ℤ)^R.card else 0 := by
  rw [← sum_filter, ← restrict_words hR, sum_const, nsmul_eq_mul, mul_comm]
  simp [words, Fintype.card_piFinset]

lemma col_sum (S : Block) (w : Fin k → Block) :
    (∑ R ∈ S.powerset, if R ⊆ missing S w then (-1 : ℤ)^R.card else 0) =
      if missing S w = ∅ then 1 else 0 := by
  have he : (S.powerset.filter fun R => R ⊆ missing S w) = (missing S w).powerset := by
    ext R
    rw [mem_filter, mem_powerset, mem_powerset]
    exact and_iff_right_of_imp fun h => h.trans sdiff_subset
  rw [← sum_filter, he, sum_powerset_neg_one_pow_card]

theorem sieve_count (S T : Block) (k : ℕ) :
    sieve S T k = ((words S T k).filter fun w => missing S w = ∅).card := by
  calc
    _ = ∑ R ∈ S.powerset, ∑ w ∈ words S T k,
        if R ⊆ missing S w then (-1 : ℤ)^R.card else 0 :=
      sum_congr rfl fun _ hR => row_sum (mem_powerset.mp hR) T k
    _ = _ := by
      rw [sum_comm]
      simp_rw [col_sum]
      rw [← sum_filter]
      simp

lemma sieve_zero_iff (S T : Block) (k : ℕ) : sieve S T k = 0 ↔
    ¬∃ w ∈ words S T k, ∀ x ∈ S, ∃ i, x ∈ w i := by
  rw [sieve_count, Int.natCast_eq_zero, ← not_iff_not]
  simp [missing_eq]

lemma subset_work (S : Block) :
    ∑ R ∈ S.powerset, (S \ R).powerset.card = 3^S.card := by
  calc
    _ = ∑ R ∈ S.powerset, 2^(S.card - R.card) := by
      apply sum_congr rfl
      intro R hR
      rw [card_powerset,card_sdiff_of_subset (mem_powerset.mp hR)]
    _ = _ := by
      rw [sum_powerset_apply_card (fun i => 2^(S.card-i)), show (3:ℕ) = 1+2 from rfl, add_pow]
      simp [mul_comm]

end SumThreshold

/- Full colorings by splitting monochromatic pairs, preserving allowed sums. -/

namespace SumThreshold
open Finset
variable {S T : Block} {k : ℕ}

def Safe (S T : Block) (f : ℕ → Fin k) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, f x = f y → x ≠ y → x+y ∈ T

lemma color_iff (hk : 1 ≤ k) :
    sieve S T k = 0 ↔ ¬∃ f : ℕ → Fin k, Safe S T f := by
  rw [sieve_zero_iff]
  apply not_congr
  constructor
  · rintro ⟨w,hw,h⟩
    have hex (x : ℕ) : ∃ i, x ∉ S ∨ x ∈ w i := by
      by_cases hx : x ∈ S
      · obtain ⟨i,hi⟩ := h x hx
        exact ⟨i,Or.inr hi⟩
      exact ⟨⟨0,hk⟩,Or.inl hx⟩
    choose f hf using hex
    refine ⟨f,fun x hx y hy he hne => ?_⟩
    exact ((mem_words _).mp hw (f y)).2 x (he ▸ (hf x).resolve_left (not_not.mpr hx)) y ((hf y).resolve_left (not_not.mpr hy)) hne
  · rintro ⟨f,hf⟩
    let w (i) := S.filter fun x => f x = i
    refine ⟨w,(mem_words _).mpr ?_,fun x hx => ⟨f x,mem_filter.mpr ⟨hx,rfl⟩⟩⟩
    intro i
    refine ⟨filter_subset _ _,fun x hx y hy => ?_⟩
    obtain ⟨hx,hfx⟩ := mem_filter.mp hx
    obtain ⟨hy,hfy⟩ := mem_filter.mp hy
    exact hf x hx y hy (hfx.trans hfy.symm)

lemma split_color {f : ℕ → Fin k} (h : Safe S T f) (hk : k ≤ S.card)
    (hlt : (S.image f).card < k) :
    ∃ g : ℕ → Fin k, Safe S T g ∧ (S.image g).card = (S.image f).card + 1 := by
  have hne : ¬ Set.InjOn f S := fun hi => by
    rw [card_image_of_injOn hi] at hlt
    omega
  unfold Set.InjOn at hne
  push Not at hne
  obtain ⟨x,hx,y,hy,hxy,hne⟩ := hne
  obtain ⟨c,_,hc⟩ := exists_mem_notMem_of_card_lt_card
    (show (S.image f).card < (univ : Finset (Fin k)).card by simpa using hlt)
  let g := Function.update f x c
  have hg : g x = c := Function.update_self _ _ _
  have he (z) (hz : z ≠ x) : g z = f z := Function.update_of_ne hz _ _
  refine ⟨g,?_,?_⟩
  · intro a ha b hb hab hn
    by_cases hax : a = x
    · subst a
      rw [hg, he b hn.symm] at hab
      exact False.elim (hc (mem_image.mpr ⟨b,hb,hab.symm⟩))
    by_cases hbx : b = x
    · subst b
      rw [hg, he a hax] at hab
      exact False.elim (hc (mem_image.mpr ⟨a,ha,hab⟩))
    rw [he a hax,he b hbx] at hab
    exact h a ha b hb hab hn
  · have him : S.image g = insert c (S.image f) := by
      ext t
      constructor
      · intro ht
        obtain ⟨z,hz,rfl⟩ := mem_image.mp ht
        by_cases hzx : z = x
        · subst z; simp [hg]
        rw [he z hzx]
        exact mem_insert_of_mem (mem_image_of_mem f hz)
      · intro ht
        rcases mem_insert.mp ht with htc|ht
        · exact mem_image.mpr ⟨x,hx,hg.trans htc.symm⟩
        obtain ⟨z,hz,rfl⟩ := mem_image.mp ht
        by_cases hzx : z = x
        · subst z
          exact mem_image.mpr ⟨y,hy,(he y hne.symm).trans hxy.symm⟩
        exact mem_image.mpr ⟨z,hz,he z hzx⟩
    rw [him,card_insert_of_notMem hc]

lemma full_color (hk : k ≤ S.card) (l : ℕ) (f : ℕ → Fin k) (h : Safe S T f)
    (hl : k ≤ (S.image f).card + l) :
    ∃ g : ℕ → Fin k, Safe S T g ∧ S.image g = univ := by
  induction l generalizing f with
  | zero =>
    refine ⟨f,h,eq_of_subset_of_card_le (subset_univ _) ?_⟩
    simpa using hl
  | succ l ih =>
    by_cases hlt : (S.image f).card < k
    · obtain ⟨g,hg,hsize⟩ := split_color h hk hlt
      exact ih g hg (by omega)
    exact ih f h (by omega)

lemma partition_of_color {f : ℕ → Fin k} (h : Safe S T f) (hk : k ≤ S.card) :
    ∃ P : Finpartition S, P.parts.card = k ∧ P.parts.biUnion restrictedSumset ⊆ T := by
  obtain ⟨g,hg,he⟩ := full_color hk k f h (by omega)
  let B (i) := S.filter fun x => g x = i
  let F := univ.image B
  have mem (i) (x) : x ∈ B i ↔ x ∈ S ∧ g x = i := mem_filter
  have hne (i) : (B i).Nonempty := by
    obtain ⟨x,hx,hxi⟩ := mem_image.mp (show i ∈ S.image g by rw [he]; exact mem_univ i)
    exact ⟨x,(mem i x).mpr ⟨hx,hxi⟩⟩
  have hsub : ∀ A ∈ F, A ⊆ S := by
    intro A hA
    obtain ⟨i,_,rfl⟩ := mem_image.mp hA
    exact filter_subset _ _
  have hu (x) (hx : x ∈ S) : ∃! A, A ∈ F ∧ x ∈ A := by
    refine ⟨B (g x),⟨mem_image_of_mem _ (mem_univ _),(mem _ x).mpr ⟨hx,rfl⟩⟩,?_⟩
    rintro A ⟨hA,ha⟩
    obtain ⟨i,_,rfl⟩ := mem_image.mp hA
    rw [((mem i x).mp ha).2]
  have hz : ∅ ∉ F := by
    intro h0
    obtain ⟨i,_,hi⟩ := mem_image.mp h0
    exact (hne i).ne_empty hi
  refine ⟨Finpartition.ofExistsUnique F hsub hu hz, ?_, ?_⟩
  · have hi : Function.Injective B := by
      intro i j hij
      obtain ⟨x,hx⟩ := hne i
      exact ((mem i x).mp hx).2.symm.trans ((mem j x).mp (hij ▸ hx)).2
    rw [Finpartition.ofExistsUnique_parts]
    exact (card_image_of_injective _ hi).trans (by simp)
  · intro t ht
    rw [Finpartition.ofExistsUnique_parts] at ht
    obtain ⟨A,hA,ht⟩ := mem_biUnion.mp ht
    obtain ⟨i,_,rfl⟩ := mem_image.mp hA
    obtain ⟨⟨x,y⟩,hxy,rfl⟩ := mem_image.mp ht
    obtain ⟨hx,hy,hn⟩ := mem_offDiag.mp hxy
    obtain ⟨hx,hgx⟩ := (mem i x).mp hx
    obtain ⟨hy,hgy⟩ := (mem i y).mp hy
    exact hg x hx y hy (hgx.trans hgy.symm) hn

lemma color_of_partition (P : Finpartition S) (hk : P.parts.card = k)
    (h : P.parts.biUnion restrictedSumset ⊆ T) (hk' : 1 ≤ k) :
    ∃ f : ℕ → Fin k, Safe S T f := by
  let e := P.parts.equivFinOfCardEq hk
  let f (x : ℕ) := if hx : x ∈ S then e ⟨P.part x,P.part_mem.mpr hx⟩ else ⟨0,hk'⟩
  refine ⟨f,fun x hx y hy he hn => ?_⟩
  simp only [f, dif_pos hx,dif_pos hy] at he
  have he' : P.part x = P.part y := congrArg Subtype.val (e.injective he)
  exact h (mem_biUnion.mpr ⟨P.part y,P.part_mem.mpr hy,
    mem_image.mpr ⟨(x,y),mem_offDiag.mpr ⟨he' ▸ P.mem_part hx,P.mem_part hy,hn⟩,rfl⟩⟩)

end SumThreshold

/- The simultaneous pointwise cutoff and its eventual classification. -/

namespace SumThreshold
open Finset

variable {N k j : ℕ}

def masks (N : ℕ) : Finset Block := (range (2*N)).powersetCard ((N-1)/10)

def Pass (N k : ℕ) : Prop := ∀ T ∈ masks N, sieve (Icc 1 N) T k = 0

instance (N k : ℕ) : Decidable (Pass N k) := by unfold Pass; infer_instance

def cutoff (N : ℕ) : ℕ := ((Icc 1 N).filter (Pass N)).card

lemma interval_size (N : ℕ) : (Icc 1 N).card = N := by simp [Nat.card_Icc]

lemma sums_range (P : Finpartition (Icc 1 N)) :
    P.parts.biUnion restrictedSumset ⊆ range (2*N) := by
  intro t ht
  obtain ⟨A,hA,ht⟩ := mem_biUnion.mp ht
  obtain ⟨⟨x,y⟩,hxy,rfl⟩ := mem_image.mp ht
  obtain ⟨hx,hy,hn⟩ := mem_offDiag.mp hxy
  have hx' : x ≤ N := (mem_Icc.mp (P.subset hA hx)).2
  have hy' : y ≤ N := (mem_Icc.mp (P.subset hA hy)).2
  change x ≠ y at hn
  exact mem_range.mpr (by change x+y < 2*N; omega)

lemma property_iff :
    Green25.Property25 k N ↔ 1 ≤ k ∧ k ≤ N ∧ Pass N k := by
  constructor
  · rintro ⟨hk,hkN,h⟩
    refine ⟨hk,hkN,fun T hT => (color_iff hk).mpr ?_⟩
    rintro ⟨f,hf⟩
    obtain ⟨P,hP,hs⟩ := partition_of_color hf (by rwa [interval_size])
    have := h P hP
    have hc : T.card = (N-1)/10 := (mem_powersetCard.mp hT).2
    have := card_le_card hs
    omega
  · rintro ⟨hk,hkN,h⟩
    refine ⟨hk,hkN,fun P hP => ?_⟩
    by_contra! hh
    obtain ⟨T,hs,hT,hc⟩ := exists_subsuperset_card_eq (sums_range P)
      (n := (N-1)/10) (by omega) (by rw [card_range]; omega)
    exact (color_iff hk).mp (h T (mem_powersetCard.mpr ⟨hT,hc⟩)) (color_of_partition P hP hs hk)

lemma pass_mono (hj : 1 ≤ j) (hjk : j ≤ k) (h : Pass N k) : Pass N j := by
  intro T hT
  apply (color_iff hj).mpr
  rintro ⟨f,hf⟩
  apply (color_iff (hj.trans hjk)).mp (h T hT)
  exact ⟨fun x => Fin.castLE hjk (f x),
    fun x hx y hy he => hf x hx y hy (Fin.castLE_injective hjk he)⟩

theorem threshold (k N : ℕ) :
    Green25.Property25 k N ↔ 1 ≤ k ∧ k ≤ cutoff N := by
  rw [property_iff]
  refine and_congr_right fun hk => ?_
  constructor
  · rintro ⟨hkN,h⟩
    rw [← interval_size k]
    apply card_le_card
    intro j hj
    obtain ⟨hj,hjk⟩ := mem_Icc.mp hj
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hj,hjk.trans hkN⟩,pass_mono hj hjk h⟩
  · intro h
    let F := (Icc 1 N).filter (Pass N)
    have hs : F ⊆ Icc 1 N := filter_subset _ _
    have hkN := h.trans ((card_le_card hs).trans_eq (interval_size N))
    refine ⟨hkN,?_⟩
    by_contra hh
    have hf : F ⊆ Icc 1 (k-1) := by
      intro j hj
      obtain ⟨hj,hj'⟩ := mem_filter.mp hj
      apply mem_Icc.mpr
      refine ⟨(mem_Icc.mp hj).1,?_⟩
      by_contra! hbad
      exact hh (pass_mono hk (by omega) hj')
    have := h.trans ((card_le_card hf).trans_eq (interval_size _))
    omega

theorem checks (N : ℕ) :
    ∑ _T ∈ masks N, ∑ R ∈ (Icc 1 N).powerset, (Icc 1 N \ R).powerset.card =
      (2*N).choose ((N-1)/10) * 3^N := by
  simp only [subset_work, interval_size, sum_const, Nat.nsmul_eq_mul, masks,
    card_powersetCard, card_range]

end SumThreshold


/- The first two ranges of the cutoff admit elementary evaluation. -/

namespace SumThreshold
open Finset

theorem first_range {N : ℕ} (hN : N ≤ 10) : cutoff N = N-1 := by
  by_cases hn : N ≤ 1
  · interval_cases N <;> decide
  have hgood : Green25.Property25 (N-1) N := by
    refine ⟨by omega,by omega,fun P hP => ?_⟩
    by_contra! hsmall
    have hz : P.parts.biUnion restrictedSumset = ∅ := card_eq_zero.mp (by omega)
    have hsize (A) (hA : A ∈ P.parts) : A.card ≤ 1 := by
      by_contra! h
      obtain ⟨a,ha,b,hb,hne⟩ := one_lt_card.mp h
      have : a+b ∈ P.parts.biUnion restrictedSumset :=
        mem_biUnion.mpr ⟨A,hA,mem_image.mpr ⟨(a,b),mem_offDiag.mpr ⟨ha,hb,hne⟩,rfl⟩⟩
      simp [hz] at this
    have hc := sum_le_card_nsmul P.parts card 1 hsize
    rw [P.sum_card_parts,interval_size,hP,Nat.nsmul_eq_mul] at hc
    omega
  have hbad : ¬Green25.Property25 N N := by
    intro h
    let P := (⊥ : Finpartition (Icc 1 N))
    have hc := h.2.2 P (by simp [P])
    have hz : P.parts.biUnion restrictedSumset = ∅ := by
      apply eq_empty_of_forall_notMem
      intro t ht
      obtain ⟨A,hA,ht⟩ := mem_biUnion.mp ht
      obtain ⟨a,_,rfl⟩ := Finpartition.mem_bot_iff.mp hA
      obtain ⟨⟨x,y⟩,hxy,rfl⟩ := mem_image.mp ht
      simp at hxy
    rw [hz,card_empty] at hc
    omega
  rw [threshold] at hgood hbad
  omega

theorem reflection {N k : ℕ} (hN : 11 ≤ N) (hk : N ≤ 2*k) : ¬Green25.Property25 k N := by
  intro h
  have hk' := h.1
  let f (x : ℕ) : Fin k := ⟨min (x-1) (N-x), by omega⟩
  let T : Block := {N+1}
  have hs : Safe (Icc 1 N) T f := by
    intro x hx y hy he hn
    obtain ⟨hx,hx'⟩ := mem_Icc.mp hx
    obtain ⟨hy,hy'⟩ := mem_Icc.mp hy
    have hv : min (x-1) (N-x) = min (y-1) (N-y) := congrArg Fin.val he
    exact mem_singleton.mpr (by omega)
  obtain ⟨P,hP,hs'⟩ := partition_of_color hs (by rw [interval_size]; exact h.2.1)
  have h' := h.2.2 P hP
  have hc := (card_le_card hs').trans_eq (card_singleton _)
  omega

theorem second_range {N : ℕ} (hl : 11 ≤ N) (hu : N ≤ 30) : cutoff N = (N-1)/2 := by
  have hgood : Green25.Property25 ((N-1)/2) N := by
    refine ⟨by omega,by omega,fun P hP => ?_⟩
    by_contra! hsmall
    let T := P.parts.biUnion restrictedSumset
    have hsize (A) (hA : A ∈ P.parts) : A.card ≤ 2 := by
      by_contra! h
      obtain ⟨a,ha,b,hb,c,hc,hab,hac,hbc⟩ := two_lt_card.mp h
      have hsum (x y) (hx : x ∈ A) (hy : y ∈ A) (hne : x ≠ y) : x+y ∈ T :=
        mem_biUnion.mpr ⟨A,hA,mem_image.mpr ⟨(x,y),mem_offDiag.mpr ⟨hx,hy,hne⟩,rfl⟩⟩
      have ht : 2 < T.card := two_lt_card.mpr
        ⟨_,hsum a b ha hb hab,_,hsum a c ha hc hac,_,hsum b c hb hc hbc,by omega,by omega,by omega⟩
      unfold T at ht
      omega
    have hc := sum_le_card_nsmul P.parts card 2 hsize
    rw [P.sum_card_parts,interval_size,hP,Nat.nsmul_eq_mul] at hc
    omega
  have hbad := reflection (k := (N-1)/2+1) hl (by omega)
  rw [threshold] at hgood hbad
  omega

end SumThreshold

open Filter

def OMA.answer : Set (ℕ → ℕ) :=
  {f | ∀ᶠ N in atTop, 1 ≤ f N ∧ f N ≤ SumThreshold.cutoff N}

theorem OMA.solution : Green25.green_25.answer = OMA.answer → type_of% @Green25.green_25 := by
  intro h
  rw [h]
  simp only [OMA.answer, SumThreshold.threshold]
