import FormalConjectures.Paper.LatinSquare

/-!
# An arithmetic test for complete MOLS by sparse row samples

The set below has a finite membership test for each order. The two
fast filters are the finite-field construction and the Bruck–Ryser
obstruction in the sum-of-two-squares form. Remaining orders use
a compressed enumeration. It is still extremely expensive. There is
no claim of a simple prime-power necessity theorem or a new numerical
decision for an unresolved order such as 12.

Start with the rook graph of the n by n board. At stage i (starting
with zero) use k = i+2. Read w = min(n−k+1, (⌊n/k⌋+1)·(⌊log₂(n³)⌋+1))
records, each specifying a row r and an n-tuple of column numbers cₐ.
A symbol a is allowed at x if none of that stage's stored cells (r,cₐ)
is adjacent to x. Reject if some cell has no symbol or two adjacent cells
share an allowed symbol. Join distinct cells sharing an allowed symbol
and proceed. The count in the test is the number of accepted seeds.

For completeness, fix an actual solution and a false label a at x.
Each old direction gives a **different** point of the a-class sharing
that old coordinate with x. Thus at least k of the n possible sample
rows disqualify this label. The same sample works simultaneously for all
n³ cell-label pairs, by a word count for the second budget, or by taking
any n−k+1 distinct rows for the first. This gives exact reconstruction
of every labelled solution, proved in encode. No randomness is required
in the enumeration.

The number of records across all stages is at most n(n−1)/2, and also
at most n·(⌊log₂ n⌋+3)·(⌊log₂(n³)⌋+1) by dyadic blocks. Hence the number
of seeds is exp(O(n² log³ n)). Each can be decoded by polynomially many
operations with the adjacency matrix stored per stage. The size bound
and the bound on the number of labelled families are formalized below.
For context on entropy bounds and defining sets, see Boyadzhiyska,
Das and Szabó, arXiv:1910.02753. The argument here gives a direct
enumeration using conflict tests. No improvement of the best count
bound is claimed.

The Bruck–Ryser part adapts the quaternion proof by @vick33 in
proofs/Erdos723.erdos_723.variants.bruck_ryser.lean of this repository.
The incidence identity is proved directly from the rows, columns and
symbol classes, including points at infinity.
-/

namespace PrefixNet
open Finset

def layers (n : ℕ) : ℕ := Nat.log 2 (n^3) + 1
def budget (n k : ℕ) : ℕ := (n/k+1)*layers n
def width (n k : ℕ) : ℕ := min (n-k+1) (budget n k)

variable {n k : ℕ}

lemma half (hk : 0 < k) (hkn : k ≤ n) :
    2*(n-k)^(n/k+1) ≤ n^(n/k+1) := by
  rcases hkn.eq_or_lt with h|h
  · subst n; simp
  let t := n/k+1
  let m := n-k
  have hm : m ≠ 0 := by unfold m; omega
  have hm' : 0 < (m:ℝ) := by positivity
  have h1 : (m:ℝ) + (k:ℝ) = n := by exact_mod_cast Nat.sub_add_cancel hkn
  have h2 : (m:ℝ) ≤ k * (t:ℝ) := by
    exact_mod_cast (show m ≤ k*t by exact (Nat.sub_le _ _).trans (Nat.lt_mul_div_succ n hk).le)
  have h3 : (2:ℝ) ≤ ((n:ℝ)/m)^t := calc
    (2:ℝ) ≤ 1+(t:ℝ)*((k:ℝ)/m) := by field_simp; linarith
    _ ≤ (1+(k:ℝ)/m)^t := one_add_mul_le_pow
      (by
        have : 0 ≤ (k:ℝ)/m := by positivity
        linarith) _
    _ = ((n:ℝ)/m)^t := by congr 1; field_simp; linarith
  rw [div_pow,le_div_iff₀ (by positivity)] at h3
  exact_mod_cast h3

lemma few_misses (hk : 0 < k) (hkn : k ≤ n) :
    n^3*(n-k)^budget n k < n^budget n k := by
  have h := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (n^3)
  by_cases h0 : n-k = 0
  · have hn : 0 < n := by omega
    have hl : budget n k ≠ 0 := by unfold budget layers; positivity
    rw [h0,zero_pow hl,mul_zero]; positivity
  unfold budget
  rw [pow_mul,pow_mul]
  refine lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right h (by positivity)) ?_
  rw [show (Nat.log 2 (n^3)).succ = layers n from rfl,← mul_pow]
  exact Nat.pow_le_pow_left (half hk hkn) _

lemma avoid_card {t : ℕ} (f : Finset (Fin n)) :
    (univ.filter fun w : Fin t → Fin n => ∀ j, w j ∈ f).card ≤ f.card ^ t := by
  let s := univ.filter fun w : Fin t → Fin n => ∀ j, w j ∈ f
  let e : ↥s → (Fin t → ↥f) := fun w j => ⟨w.val j,(mem_filter.mp w.prop).2 j⟩
  have h : Function.Injective e := by
    intro w v h
    exact Subtype.ext (funext fun j => congrArg Subtype.val (congrFun h j))
  have hc := Fintype.card_le_of_injective e h
  erw [Fintype.card_coe,Fintype.card_fun,Fintype.card_coe,Fintype.card_fin] at hc
  exact hc

lemma hit_all {β : Type} [Fintype β] (hb : Fintype.card β ≤ n^3)
    (hk : 0 < k) (hkn : k ≤ n) (f : β → Finset (Fin n)) (hf : ∀ x, (f x).card ≤ n-k) :
    ∃ w : Fin (width n k) → Fin n, ∀ x, ∃ j, w j ∉ f x := by
  classical
  unfold width
  rcases le_total (n-k+1) (budget n k) with hh|hh
  · rw [min_eq_left hh]
    let e : Fin (n-k+1) ↪ Fin n := Fin.castLEEmb (by omega)
    refine ⟨e,fun x => ?_⟩
    by_contra! h
    have hs : univ.map e ⊆ f x := by
      intro a ha
      obtain ⟨j,_,rfl⟩ := mem_map.mp ha
      exact h j
    have he := (card_le_card hs).trans (hf x)
    simp only [card_map,card_univ,Fintype.card_fin] at he
    omega
  rw [min_eq_right hh]
  let S (x : β) := univ.filter fun w : Fin (budget n k) → Fin n => ∀ j, w j ∈ f x
  have hc : (univ.biUnion S).card < (univ : Finset (Fin (budget n k) → Fin n)).card := calc
    _ ≤ ∑ x, (S x).card := card_biUnion_le
    _ ≤ ∑ _ : β, (n-k)^budget n k := sum_le_sum fun x _ =>
      (avoid_card (f x)).trans (Nat.pow_le_pow_left (hf x) _)
    _ ≤ n^3 * (n-k)^budget n k := by rw [sum_const,card_univ,smul_eq_mul]; gcongr
    _ < n ^ budget n k := few_misses hk hkn
    _ = _ := by rw [card_univ]; erw [Fintype.card_fun,Fintype.card_fin,Fintype.card_fin]
  obtain ⟨w,_,hw⟩ := exists_mem_notMem_of_card_lt_card hc
  refine ⟨w,fun x => ?_⟩
  by_contra! h
  exact hw (mem_biUnion.mpr ⟨x,mem_univ _,mem_filter.mpr ⟨mem_univ _,h⟩⟩)

end PrefixNet

/- A finite decoder. A line label survives at a cell iff none of its
sampled points is a known neighbor of the cell. -/

namespace PrefixNet
open Finset
abbrev Cell (n : ℕ) := Fin n × Fin n
abbrev Stage (n : ℕ) := Fin (n-1)
abbrev Chart (n : ℕ) := Fin n × (Fin n → Fin n)
abbrev Slots (n : ℕ) := Σ i : Stage n, Fin (width n (i.val+2))
abbrev Seed (n : ℕ) := Slots n → Chart n
abbrev Graph (n : ℕ) := Cell n → Cell n → Bool
variable {n : ℕ}

def initial (x y : Cell n) : Bool :=
  decide (x ≠ y ∧ (x.1 = y.1 ∨ x.2 = y.2))

def Fits (g : Graph n) {t : ℕ} (w : Fin t → Chart n) (x : Cell n) (a : Fin n) : Prop :=
  ∀ j, g x ((w j).1,(w j).2 a) = false

instance (g : Graph n) {t : ℕ} (w : Fin t → Chart n) (x : Cell n) (a : Fin n) :
    Decidable (Fits g w x a) := by unfold Fits; infer_instance

def append (g : Graph n) {t : ℕ} (w : Fin t → Chart n) (x y : Cell n) : Bool :=
  decide (g x y = true ∨ (x ≠ y ∧ ∃ a, Fits g w x a ∧ Fits g w y a))

def sample (s : Seed n) (i : Stage n) : Fin (width n (i.val+2)) → Chart n :=
  fun j => s ⟨i,j⟩

def graph (s : Seed n) : ℕ → Graph n
  | 0 => initial
  | t+1 => if h : t < n-1 then append (graph s t) (sample s ⟨t,h⟩) else graph s t

def Hit (s : Seed n) (i : Stage n) (x : Cell n) (a : Fin n) :=
  Fits (graph s i.val) (sample s i) x a
instance (s : Seed n) (i : Stage n) (x : Cell n) (a : Fin n) :
    Decidable (Hit s i x a) := by unfold Hit; infer_instance

def Valid (s : Seed n) : Prop :=
  (∀ i x, ∃ a, Hit s i x a) ∧
  ∀ i x y a, Hit s i x a → Hit s i y a → graph s i.val x y = false
instance (s : Seed n) : Decidable (Valid s) := by unfold Valid; infer_instance

def count (n : ℕ) : ℕ := (univ.filter (@Valid n)).card

lemma edge_step (s : Seed n) (i : Stage n) (x y : Cell n) :
    graph s (i.val+1) x y = true ↔ graph s i.val x y = true ∨
      (x ≠ y ∧ ∃ a, Hit s i x a ∧ Hit s i y a) := by
  rw [graph,dif_pos i.isLt,append,decide_eq_true_iff]
  rfl

lemma edge_mono (s : Seed n) (x y : Cell n) {i j : ℕ} (hij : i ≤ j)
    (h : graph s i x y = true) : graph s j x y = true := by
  induction hij with
  | refl => exact h
  | @step t _ ih =>
    by_cases ht : t < n-1
    · exact (edge_step s ⟨t,ht⟩ _ _).mpr (Or.inl ih)
    · rw [graph,dif_neg ht]; exact ih

lemma sound {s : Seed n} (hn : 0 < n) (hs : Valid s) : LatinSquare.HasCompleteMOLS n := by
  choose A hA using hs.1
  have old (i : Stage n) (x y : Cell n) (he : A i x = A i y) :
      graph s i.val x y = false := by
    exact hs.2 _ _ _ _ (hA i x) (he.symm ▸ hA i y)
  have hv (i : Stage n) (x y : Cell n) (he : A i x = A i y)
      (h : x.1 = y.1 ∨ x.2 = y.2) : x = y := by
    by_contra hxy
    have hb : graph s 0 x y = true := by rw [graph,initial,decide_eq_true_iff];exact ⟨hxy,h⟩
    have hh := edge_mono s x y (Nat.zero_le i.val) hb
    rw [old i x y he] at hh; contradiction
  let L : Stage n → LatinSquare n := fun i => {
    mat := Matrix.of fun x y => A i (x,y)
    row_injective := by
      intro x a b h
      exact congrArg Prod.snd (hv i (x,a) (x,b) h (Or.inl rfl))
    col_injective := by
      intro y a b h
      exact congrArg Prod.fst (hv i (a,y) (b,y) h (Or.inr rfl)) }
  have hor (i j : Stage n) (hij : i < j) (x y : Cell n) (hi : A i x = A i y)
      (hj : A j x = A j y) : x = y := by
    by_contra hxy
    have hh := (edge_step s i x y).mpr (Or.inr ⟨hxy,_,hA i x,hi.symm ▸ hA i y⟩)
    have he := edge_mono s x y (j:=j.val) hij hh
    rw [old j x y hj] at he
    contradiction
  refine ⟨hn,L,?_⟩
  intro i j hij x y h
  rcases lt_or_gt_of_ne hij with h'|h'
  · exact hor i j h' x y (congrArg Prod.fst h) (congrArg Prod.snd h)
  · exact hor j i h' x y (congrArg Prod.snd h) (congrArg Prod.fst h)

end PrefixNet

/- Each previous coordinate blocks a different point on a target line. -/

namespace PrefixNet
open Finset
abbrev Family (n : ℕ) := Stage n → LatinSquare n
abbrev Coord (n : ℕ) := Bool ⊕ Stage n
variable {n : ℕ}

def mark (L : Family n) : Coord n → Cell n → Fin n
  | .inl false => Prod.fst
  | .inl true => Prod.snd
  | .inr i => fun x => (L i).mat x.1 x.2

def before (t : ℕ) : Coord n → Bool
  | .inl _ => true
  | .inr i => decide (i.val < t)

lemma mark_pair {L : Family n} (h : LatinSquare.MutuallyOrthogonal L)
    {a b : Coord n} (hab : a ≠ b) {x y : Cell n}
    (h1 : mark L a x = mark L a y) (h2 : mark L b x = mark L b y) : x = y := by
  obtain ⟨r,c⟩ := x
  obtain ⟨s,d⟩ := y
  rcases a with (_|_)|i <;> rcases b with (_|_)|j <;> simp [mark] at h1 h2 hab
  · exact Prod.ext h1 h2
  · subst s; exact Prod.ext rfl ((L j).row_injective r h2)
  · exact Prod.ext h2 h1
  · subst d; exact Prod.ext ((L j).col_injective c h2) rfl
  · subst s; exact Prod.ext rfl ((L i).row_injective r h1)
  · subst d; exact Prod.ext ((L i).col_injective c h1) rfl
  · exact h hab (show ((L i).mat r c,(L j).mat r c) =
        ((L i).mat s d,(L j).mat s d) from Prod.ext h1 h2)

def occupied (L : Family n) (t : ℕ) (x y : Cell n) : Bool :=
  decide (x ≠ y ∧ ∃ d, before t d = true ∧ mark L d x = mark L d y)

lemma occupied_zero (L : Family n) : occupied L 0 = initial := by
  funext x y
  apply Bool.eq_iff_iff.mpr
  rw [occupied,initial,decide_eq_true_iff,decide_eq_true_iff]
  refine and_congr_right fun _ => ⟨?_,?_⟩
  · rintro ⟨(_|_)|i,h1,h2⟩
    · exact Or.inl h2
    · exact Or.inr h2
    · simp [before] at h1
  · rintro (h|h)
    · exact ⟨.inl false,rfl,h⟩
    · exact ⟨.inl true,rfl,h⟩

lemma occupied_succ (L : Family n) (i : Stage n) (x y : Cell n) :
    occupied L (i.val+1) x y = true ↔ occupied L i.val x y = true ∨
      (x ≠ y ∧ mark L (.inr i) x = mark L (.inr i) y) := by
  simp only [occupied,decide_eq_true_iff]
  constructor
  · rintro ⟨h,d,hd,hm⟩
    by_cases he : d = .inr i
    · subst d; exact Or.inr ⟨h,hm⟩
    refine Or.inl ⟨h,d,?_,hm⟩
    rcases d with b|j
    · rfl
    simp only [before,decide_eq_true_iff] at hd ⊢
    have : j ≠ i := fun hh => he (congrArg Sum.inr hh)
    exact lt_of_le_of_ne (Nat.le_of_lt_succ hd) (fun hh => this (Fin.ext hh))
  · rintro (⟨h,d,hd,hm⟩|⟨h,hm⟩)
    · refine ⟨h,d,?_,hm⟩
      rcases d with b|j
      · rfl
      simp only [before,decide_eq_true_iff] at hd ⊢
      omega
    · exact ⟨h,.inr i,by simp [before],hm⟩

lemma clear {L : Family n} (h : LatinSquare.MutuallyOrthogonal L)
    (i : Stage n) (x y : Cell n) (he : mark L (.inr i) x = mark L (.inr i) y) :
    occupied L i.val x y = false := by
  by_contra! hh
  have ho : occupied L i.val x y = true := by simpa using hh
  rw [occupied,decide_eq_true_iff] at ho
  obtain ⟨hxy,d,hd,hm⟩ := ho
  have hn : Sum.inr i ≠ d := by rintro rfl; simp [before] at hd
  exact hxy (mark_pair h hn he hm)

def prefixMap (i : Stage n) : Bool ⊕ Fin i.val ↪ Coord n where
  toFun
    | .inl b => .inl b
    | .inr j => .inr (j.castLE i.isLt.le)
  inj' := by
    rintro (a|a) (b|b) h <;> simp at h ⊢
    · exact h
    · exact h

lemma prefix_before (i : Stage n) (b : Bool ⊕ Fin i.val) :
    before i.val (prefixMap i b) = true := by
  rcases b with b|j
  · rfl
  · exact decide_eq_true j.isLt

lemma fill_row (L : Family n) (i : Stage n) (r a : Fin n) :
    ∃ c, mark L (.inr i) (r,c) = a :=
  (L i).row_injective r |>.bijective_of_finite |>.2 a

lemma blockers {L : Family n} (h : LatinSquare.MutuallyOrthogonal L)
    (i : Stage n) (x : Cell n) (a : Fin n) (hx : mark L (.inr i) x ≠ a)
    (C : Fin n → Fin n) (hc : ∀ r, mark L (.inr i) (r,C r) = a) :
    i.val+2 ≤ (univ.filter fun r => occupied L i.val x (r,C r) = true).card := by
  have hex (b : Bool ⊕ Fin i.val) : ∃ y : Cell n,
      mark L (.inr i) y = a ∧ mark L (prefixMap i b) y = mark L (prefixMap i b) x := by
    have hne : Sum.inr i ≠ prefixMap i b := by
      intro he
      have hh := prefix_before i b
      rw [← he] at hh
      simp [before] at hh
    let f : Cell n → Cell n := fun y => (mark L (.inr i) y, mark L (prefixMap i b) y)
    have hfi : Function.Injective f := fun _ _ h' =>
      mark_pair h hne (congrArg Prod.fst h') (congrArg Prod.snd h')
    obtain ⟨y,hy⟩ := hfi.bijective_of_finite.2 (a,mark L (prefixMap i b) x)
    exact ⟨y,congrArg Prod.fst hy,congrArg Prod.snd hy⟩
  choose y hy hy' using hex
  have hxy (b) : x ≠ y b := fun he => hx (he.symm ▸ hy b)
  have hyc (b) : ((y b).1, C (y b).1) = y b :=
    mark_pair h (show Sum.inr i ≠ (.inl false : Coord n) by simp)
      ((hc _).trans (hy b).symm) rfl
  have hinj : Function.Injective (fun b => (y b).1) := by
    intro b d hbd
    have he : y b = y d := by rw [← hyc b,← hyc d]; congr
    by_contra hne
    have hm : mark L (prefixMap i d) (y b) = mark L (prefixMap i d) x := by
      rw [he]; exact hy' d
    exact hxy b (mark_pair h ((prefixMap i).injective.ne hne) (hy' b) hm).symm
  let e : Bool ⊕ Fin i.val ↪ Fin n := ⟨_,hinj⟩
  have hsub : univ.map e ⊆ univ.filter fun r => occupied L i.val x (r,C r) = true := by
    intro r hr
    obtain ⟨b,_,rfl⟩ := mem_map.mp hr
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    change occupied L _ x ((y b).1,C (y b).1) = true
    rw [hyc,occupied,decide_eq_true_iff]
    exact ⟨hxy b,prefixMap i b,prefix_before i b,(hy' b).symm⟩
  simpa [add_comm] using card_le_card hsub

end PrefixNet

/- Recover every symbol-class from a shared sample of rows at each stage. -/

namespace PrefixNet
open Finset
variable {n : ℕ} {L : Family n}

lemma witness (h : LatinSquare.MutuallyOrthogonal L) (i : Stage n) :
    ∃ w : Fin (width n (i.val+2)) → Chart n, ∀ x a,
      Fits (occupied L i.val) w x a ↔ mark L (.inr i) x = a := by
  classical
  choose C hc using fill_row L i
  let bad (p : Cell n × Fin n) : Finset (Fin n) :=
    if mark L (.inr i) p.1 = p.2 then ∅ else
      univ.filter fun r => ¬occupied L i.val p.1 (r,C r p.2) = true
  have hb (p) : (bad p).card ≤ n-(i.val+2) := by
    obtain ⟨x,a⟩ := p
    by_cases hx : mark L (.inr i) x = a
    · simp [bad,hx]
    simp only [bad,if_neg hx]
    have hh := blockers h i x a hx (fun r => C r a) (fun r => hc r a)
    have he := card_filter_add_card_filter_not
      (s:=univ) (fun r => occupied L i.val x (r,C r a) = true)
    simp only [card_univ,Fintype.card_fin] at he
    omega
  have hcard : Fintype.card (Cell n × Fin n) ≤ n^3 := by simp [Cell,pow_succ]
  obtain ⟨r,hr⟩ := hit_all hcard (by omega : 0 < i.val+2) (by omega) bad hb
  refine ⟨fun j => (r j,C (r j)),fun x a => ⟨?_,?_⟩⟩
  · intro hh
    by_contra hx
    obtain ⟨j,hj⟩ := hr (x,a)
    exact hj (by simp [bad,hx, show occupied L i.val x (r j,C (r j) a) = false from hh j])
  · intro hx j
    exact clear h i x _ (hx.trans (hc (r j) a).symm)

lemma encode (h : LatinSquare.MutuallyOrthogonal L) :
    ∃ s : Seed n, Valid s ∧ ∀ i x a, Hit s i x a ↔ mark L (.inr i) x = a := by
  choose w hw using witness h
  let s : Seed n := fun p => w p.1 p.2
  have he (t : ℕ) (ht : t ≤ n-1) : graph s t = occupied L t := by
    induction t with
    | zero => exact (occupied_zero L).symm
    | succ t ih =>
      let i : Stage n := ⟨t,ht⟩
      funext x y
      apply Bool.eq_iff_iff.mpr
      rw [edge_step s i,occupied_succ L i]
      change (graph s t x y = true ∨ (x ≠ y ∧ ∃ a,
        Fits (graph s t) (w i) x a ∧ Fits (graph s t) (w i) y a)) ↔ _
      rw [ih (Nat.le_of_succ_le ht)]
      change (occupied L i.val x y = true ∨ (x ≠ y ∧ ∃ a,
        Fits (occupied L i.val) (w i) x a ∧ Fits (occupied L i.val) (w i) y a)) ↔ _
      simp only [hw i]
      simp
      exact or_congr_right (and_congr_right fun _ => eq_comm)
  have hh (i x a) : Hit s i x a ↔ mark L (.inr i) x = a := by
    unfold Hit
    rw [he i.val i.isLt.le]
    exact hw i x a
  refine ⟨s,⟨fun i x => ⟨_,(hh i x _).mpr rfl⟩,?_⟩,hh⟩
  intro i x y a hx hy
  rw [he i.val i.isLt.le]
  exact clear h i x y (((hh i x a).mp hx).trans ((hh i y a).mp hy).symm)

theorem complete (h : LatinSquare.MutuallyOrthogonal L) : 0 < count n := by
  obtain ⟨s,hs,_⟩ := encode h
  exact card_pos.mpr ⟨s,mem_filter.mpr ⟨mem_univ _,hs⟩⟩

theorem list_size (n : ℕ) :
    Nat.card {L : Family n // LatinSquare.MutuallyOrthogonal L} ≤ count n := by
  classical
  let F := {L : Family n // LatinSquare.MutuallyOrthogonal L}
  choose s hs hh using (fun L : F => encode L.prop)
  let e : F → ↥(univ.filter (@Valid n)) :=
    fun L => ⟨s L,mem_filter.mpr ⟨mem_univ _,hs L⟩⟩
  have hinj : Function.Injective e := by
    intro A B h
    have he : s A = s B := congrArg Subtype.val h
    apply Subtype.ext
    funext i
    have hm : (A.val i).mat = (B.val i).mat := by
      apply Matrix.ext; intro r c
      have h0 := (hh B i (r,c) _).mpr rfl
      rw [← he] at h0
      exact (hh A i (r,c) _).mp h0
    exact (by
      generalize A.val i = X, B.val i = Y at hm ⊢
      cases X; cases Y
      simp_all only)
  have ht := Nat.card_le_card_of_injective e hinj
  rw [@Nat.card_eq_fintype_card (↥(univ.filter (@Valid n))) _,Fintype.card_coe] at ht
  exact ht

end PrefixNet

/- Explicit enumeration bounds. -/

namespace PrefixNet
open Finset

lemma harmonic_blocks (n r : ℕ) :
    ∑ i ∈ range (2^r), n/(i+1) ≤ (r+1)*n := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [pow_succ,mul_two,sum_range_add]
    have hh : ∑ i ∈ range (2^r), n/(2^r+i+1) ≤ n := calc
      _ ≤ ∑ _ ∈ range (2^r), n/2^r := by
        refine sum_le_sum fun i _ => ?_
        exact Nat.div_le_div_left (by omega) (by positivity)
      _ ≤ n := by rw [sum_const,card_range,smul_eq_mul]; exact Nat.mul_div_le _ _
    exact (add_le_add ih hh).trans (by nlinarith)

lemma harmonic (n : ℕ) :
    ∑ i ∈ range (n-1), n/(i+2) ≤ (Nat.log 2 n + 2)*n := by
  have h : n-1 ≤ 2^(Nat.log 2 n + 1) := by
    have hh := Nat.lt_pow_succ_log_self (by decide : 1 < 2) n
    omega
  refine (sum_le_sum (g:=fun i => n/(i+1)) fun i _ => ?_).trans ?_
  · exact Nat.div_le_div_left (by omega) (by omega)
  exact (sum_le_sum_of_subset_of_nonneg (range_mono h) (fun _ _ _ => Nat.zero_le _)).trans
    (harmonic_blocks n (Nat.log 2 n + 1))

lemma slots_sum (n : ℕ) :
    Fintype.card (Slots n) = ∑ i ∈ range (n-1), width n (i+2) := by
  unfold Slots Stage
  rw [Fintype.card_sigma]
  simp only [Fintype.card_fin]
  exact Fin.sum_univ_eq_sum_range (fun i => width n (i+2)) (n-1)

lemma slots_log (n : ℕ) :
    Fintype.card (Slots n) ≤ (Nat.log 2 n + 3)*n*layers n := by
  rw [slots_sum]
  refine (sum_le_sum (g:=fun i => budget n (i+2)) (fun i _ => min_le_right _ _)).trans ?_
  unfold budget
  rw [← sum_mul,sum_add_distrib,sum_const,card_range,smul_eq_mul,mul_one]
  exact Nat.mul_le_mul_right _ ((add_le_add (harmonic n) (Nat.sub_le n 1)).trans
    (by nlinarith))

lemma slots_triangle (n : ℕ) : 2 * Fintype.card (Slots n) ≤ n*(n-1) := by
  rw [slots_sum]
  have hs : ∑ i ∈ range (n-1), width n (i+2) ≤ ∑ i ∈ range (n-1), (n-1-i) := by
    refine sum_le_sum fun i hi => (min_le_left _ _).trans ?_
    have := mem_range.mp hi
    omega
  refine (Nat.mul_le_mul_left 2 hs).trans ?_
  cases n with
  | zero => simp
  | succ n =>
    simp only [Nat.add_sub_cancel]
    have h (k : ℕ) : 2 * (∑ i ∈ range k, (k-i)) = (k+1)*k := by
      induction k with
      | zero => simp
      | succ k ih =>
        rw [sum_range_succ, sum_congr (s₂:=range k) (g:=fun i => k-i+1) rfl
          (fun i hi => by have := mem_range.mp hi; omega),sum_add_distrib,
          sum_const,card_range,smul_eq_mul,mul_one]
        rw [show k+1-k=1 by omega]
        nlinarith
    exact (h n).le

theorem seed_count (n : ℕ) : Fintype.card (Seed n) = n^((n+1)*Fintype.card (Slots n)) := by
  unfold Seed Chart
  erw [Fintype.card_fun,Fintype.card_prod,Fintype.card_fun,Fintype.card_fin]
  rw [pow_mul,pow_succ,mul_comm]

theorem complexity (n : ℕ) (hn : 0 < n) :
    Fintype.card (Seed n) ≤ n^((n+1)*((Nat.log 2 n + 3)*n*(Nat.log 2 (n^3)+1))) := by
  rw [seed_count]
  exact Nat.pow_le_pow_right hn (Nat.mul_le_mul_left _ (slots_log _))

theorem upper (n : ℕ) : count n ≤ Fintype.card (Seed n) :=
  (card_filter_le _ _).trans_eq (card_univ)

end PrefixNet

/- The following four auxiliary quaternion and descent lemmas are from
@vick33, proofs/Erdos723.erdos_723.variants.bruck_ryser.lean in this
repository, commit e77c1b1e0c1924528d9d8c9e46e9364a36d2918d.
We adapt the incidence calculation and the final elimination below. -/

namespace PrefixNet
open scoped Classical
open scoped Quaternion

/-- Four squares supply a quaternion whose norm square is `n`. -/
theorem fourBlocks {ι : Type} [Fintype ι] (n : ℕ) (hn : 0 < n)
    (h : 4 ∣ Fintype.card ι) :
    ∃ B : (ι → ℚ) ≃ₗ[ℚ] (ι → ℚ), ∀ x,
      (∑ i, (B x i) ^ 2) = (n : ℚ) * ∑ i, (x i) ^ 2 := by
  obtain ⟨a, b, c, d, habcd⟩ := Nat.sum_four_squares n
  let q : ℍ[ℚ] := ⟨a, b, c, d⟩
  have hq : Quaternion.normSq q = n := by
    rw [Quaternion.normSq_def']
    dsimp [q]
    exact_mod_cast habcd
  let u := Units.mk0 q (Quaternion.normSq_ne_zero.mp (hq ▸ by positivity))
  let T : ℍ[ℚ] ≃ₗ[ℚ] (Fin 4 → ℚ) := QuaternionAlgebra.linearEquivTuple (-1) 0 (-1)
  have norm (z : ℍ[ℚ]) : (∑ j, (T z j) ^ 2) = Quaternion.normSq z := by
    rw [Fin.sum_univ_four, Quaternion.normSq_def']
    rfl
  obtain ⟨k, hk⟩ := h
  let e : (Fin k × Fin 4) ≃ ι := Fintype.equivOfCardEq (by simpa [mul_comm] using hk.symm)
  let B := (LinearEquiv.funCongrLeft ℚ ℚ e).trans (LinearEquiv.curry ℚ ℚ (Fin k) (Fin 4))
  let P := LinearEquiv.piCongrRight (fun _ : Fin k =>
    T.symm.trans ((u.mulLeftLinearEquiv ℚ ℍ[ℚ]).trans T))
  have blocks (x : ι → ℚ) : (∑ i, ∑ j, (B x i j) ^ 2) = ∑ i, (x i) ^ 2 := by
    exact (Fintype.sum_prod_type' (fun i j => (B x i j) ^ 2)).symm.trans (e.sum_comp fun i => (x i) ^ 2)
  refine ⟨B.trans (P.trans B.symm), fun x => ?_⟩
  rw [← blocks, ← blocks x, Finset.mul_sum]
  simp only [LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  change (∑ j, (T (q * T.symm (B x i)) j) ^ 2) = _
  rw [norm, map_mul, hq, ← norm, T.apply_symm_apply]

/-- Choose a sign at each pivot, preserving the extra coordinate throughout. -/
theorem eliminate {ι : Type} [Fintype ι]
    (f : (Option ι → ℚ) →ₗ[ℚ] (ι → ℚ)) :
    ∃ z : Option ι → ℚ, z none = 1 ∧ ∀ i, (f z i) ^ 2 = (z (some i)) ^ 2 := by
  suffices h : ∀ s : Finset ι, ∀ g : (Option ι → ℚ) →ₗ[ℚ] (ι → ℚ),
      ∃ z, z none = 1 ∧ ∀ i ∈ s, (g z i) ^ 2 = (z (some i)) ^ 2 by
    simpa using h Finset.univ f
  intro s
  induction s using Finset.induction_on with
  | empty => exact fun _ ↦ ⟨fun _ ↦ 1, rfl, by simp⟩
  | @insert i s hi ih =>
    intro g
    let u : Option ι → ℚ := Pi.single (some i) 1
    let l : (Option ι → ℚ) →ₗ[ℚ] ℚ := (LinearMap.proj i).comp g
    obtain ⟨e, he, hd⟩ : ∃ e : ℚ, e ^ 2 = 1 ∧ e - l u ≠ 0 := by
      by_cases h : l u = 1
      · exact ⟨-1, by norm_num, by rw [h]; norm_num⟩
      · exact ⟨1, by norm_num, sub_ne_zero.mpr (Ne.symm h)⟩
    -- Correct only coordinate i so that the two linear forms agree up to sign.
    let k := (e - l u)⁻¹ • (l - e • LinearMap.proj (some i))
    let C := LinearMap.id (R := ℚ) (M := Option ι → ℚ) + k.smulRight u
    have hfix (x) (j) (hj : j ≠ some i) : C x j = x j := by
      simp [C, u, Pi.single_eq_of_ne hj]
    have hpivot (x) : l (C x) = e * C x (some i) := by
      change l (x + k x • u) = e * (x (some i) + k x * u (some i))
      rw [map_add, map_smul, show u (some i) = 1 from Pi.single_eq_same ..]
      simp only [smul_eq_mul, mul_one, k, LinearMap.smul_apply, LinearMap.sub_apply,
        LinearMap.proj_apply]
      field_simp
      ring
    obtain ⟨x, hx, hs⟩ := ih (g.comp C)
    refine ⟨C x, (hfix x none (by simp)).trans hx, ?_⟩
    intro j hj
    rcases Finset.mem_insert.mp hj with rfl | hj
    · change (l (C x)) ^ 2 = _
      rw [hpivot, mul_pow, he, one_mul]
    · rw [hfix x _ (by simpa using ne_of_mem_of_not_mem hj hi)]
      exact hs j hj

/-- Removing a nonzero square factor preserves parity at every prime congruent to 3 mod 4. -/
theorem cancelSquare {n w d u : ℕ} (hn : n ≠ 0) (hw : w ≠ 0)
    (h : n * w ^ 2 = d ^ 2 + u ^ 2) : ∃ a b, n = a ^ 2 + b ^ 2 := by
  apply Nat.eq_sq_add_sq_iff.mpr
  intro p hp h₄
  have : Fact p.Prime := ⟨Nat.prime_of_mem_primeFactors hp⟩
  have hm := Nat.primeFactors_mono (dvd_mul_right n (w ^ 2)) (mul_ne_zero hn (pow_ne_zero 2 hw)) hp
  have hv := Nat.eq_sq_add_sq_iff.mp ⟨d, u, h⟩ p hm h₄
  rw [padicValNat.mul hn (pow_ne_zero 2 hw), padicValNat.pow] at hv
  exact (Nat.even_add.mp hv).mpr (even_two_mul _)

theorem descend {n : ℕ} (hn : 0 < n) (s t : ℚ) (h : 1 + s ^ 2 = n * t ^ 2) :
    ∃ a b, n = a ^ 2 + b ^ 2 := by
  have ht : t ≠ 0 := by rintro rfl; nlinarith [sq_nonneg s]
  apply cancelSquare hn.ne' (w := t.num.natAbs * s.den) (d := s.den * t.den)
    (u := s.num.natAbs * t.den)
  · exact mul_ne_zero (Int.natAbs_ne_zero.mpr (Rat.num_ne_zero.mpr ht)) s.den_ne_zero
  · rw [← s.num_div_den, ← t.num_div_den] at h
    field_simp at h
    zify
    simp only [mul_pow, sq_abs]
    qify
    linear_combination -h


end PrefixNet

/- For the obstruction we use the dual incidence matrix of the completed
plane. Orthogonality gives each off-diagonal inner product directly. -/

namespace PrefixNet
open Finset
abbrev Point (n : ℕ) := Cell n ⊕ Coord n
abbrev Line (n : ℕ) := Option (Coord n × Fin n)
variable {n : ℕ} {L : Family n}

def on (L : Family n) : Line n → Point n → Bool
  | none, .inl _ => false
  | none, .inr _ => true
  | some (d,a), .inl x => decide (mark L d x = a)
  | some (d,_), .inr e => decide (e = d)

lemma coord_card (hn : 0 < n) : Fintype.card (Coord n) = n+1 := by
  simp [Coord,Stage]; omega

lemma line_card (hn : 0 < n) : Fintype.card (Line n) = n^2+n+1 := by
  rw [Fintype.card_option,Fintype.card_prod,coord_card hn,Fintype.card_fin]; ring

lemma point_card (hn : 0 < n) : Fintype.card (Point n) = n^2+n+1 := by
  rw [Fintype.card_sum,Fintype.card_prod,coord_card hn,Fintype.card_fin]; ring

lemma full_pair (h : LatinSquare.MutuallyOrthogonal L) {d e : Coord n} (hd : d ≠ e) :
    Function.Bijective (fun x : Cell n => (mark L d x,mark L e x)) :=
  Function.Injective.bijective_of_finite fun _ _ hh =>
    mark_pair h hd (congrArg Prod.fst hh) (congrArg Prod.snd hh)

lemma fiber (h : LatinSquare.MutuallyOrthogonal L) (d : Coord n) (a : Fin n) :
    ∑ x : Cell n, (if mark L d x = a then (1:ℚ) else 0) = n := by
  obtain ⟨e,he⟩ : ∃ e : Coord n, d ≠ e := by
    by_cases h0 : d = .inl false
    · exact ⟨.inl true,by simp [h0]⟩
    · exact ⟨.inl false,h0⟩
  let b : Cell n ≃ Cell n := Equiv.ofBijective _ (full_pair h he)
  refine (b.sum_comp fun x => if x.1 = a then (1:ℚ) else 0).trans ?_
  rw [Fintype.sum_prod_type]
  rw [sum_eq_single_of_mem a (mem_univ _)]
  · simp
  · exact fun i _ hi => by simp [hi]

lemma line_diag (h : LatinSquare.MutuallyOrthogonal L) (hn : 0 < n) (l : Line n) :
    ∑ p : Point n, (if on L l p then (1:ℚ) else 0) = n+1 := by
  rcases l with _|⟨d,a⟩
  · rw [Fintype.sum_sum_type]
    simp [on,coord_card hn]
  · rw [Fintype.sum_sum_type]
    simp only [on,decide_eq_true_iff]
    rw [fiber h];simp

lemma line_cross (h : LatinSquare.MutuallyOrthogonal L) (l r : Line n) (hl : l ≠ r) :
    ∃! p : Point n, on L l p = true ∧ on L r p = true := by
  rcases l with _|⟨d,a⟩ <;> rcases r with _|⟨e,b⟩
  · contradiction
  · exact ⟨.inr e,by simp [on],by rintro (x|x) <;> simp [on]⟩
  · exact ⟨.inr d,by simp [on],by rintro (x|x) <;> simp [on]⟩
  · by_cases hd : d = e
    · subst e
      have hne : a ≠ b := by rintro rfl; contradiction
      refine ⟨.inr d,by simp [on],?_⟩
      rintro (x|x) hx <;> simp [on] at hx ⊢
      · exact hne (hx.1.symm.trans hx.2)
      · exact hx
    obtain ⟨p,hp⟩ := (full_pair h hd).2 (a,b)
    refine ⟨.inl p,?_,?_⟩
    · simpa only [on,decide_eq_true_iff] using
        And.intro (congrArg Prod.fst hp) (congrArg Prod.snd hp)
    · rintro (x|x) hx <;> simp [on] at hx ⊢
      · exact (full_pair h hd).1 ((Prod.ext hx.1 hx.2).trans hp.symm)
      · exact hd (hx.1.symm.trans hx.2)

lemma line_dot (h : LatinSquare.MutuallyOrthogonal L) (hn : 0 < n) (l r : Line n) :
    ∑ p : Point n, (if on L l p = true ∧ on L r p = true then (1:ℚ) else 0) =
      if l = r then (n:ℚ)+1 else (1:ℚ) := by
  by_cases hl : l = r
  · subst r; simp only [and_self,if_true,line_diag h hn]
  obtain ⟨p,hp,hu⟩ := line_cross h l r hl
  rw [if_neg hl,sum_eq_single_of_mem p (mem_univ _),if_pos hp]
  exact fun x _ hx => if_neg (fun hh => hx (hu _ hh))

end PrefixNet

/- Integer shortcut on the negative side. The elimination and the
sum manipulation follow @vick33 as noted above. -/

namespace PrefixNet

variable {n : ℕ} {L : Family n}

lemma incidence (h : LatinSquare.MutuallyOrthogonal L) (hn : 0 < n) (x : Line n → ℚ) :
    ∑ p : Point n, (∑ l : Line n, if on L l p then x l else 0) ^ 2 =
      (n : ℚ) * (∑ l, x l ^ 2) + (∑ l, x l) ^ 2 := by
  have splitWeight (l r : Line n) :
      (if l = r then (n : ℚ) + 1 else 1) * (x l * x r) =
        (if l = r then (n : ℚ) * x l * x r else 0) + x l * x r := by
    split_ifs <;> ring
  calc
    _ = ∑ l : Line n, ∑ r : Line n,
        (∑ p : Point n, if on L l p = true ∧ on L r p = true then (1 : ℚ) else 0) *
          (x l * x r) := by
      simp_rw [pow_two, Finset.sum_mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro p _
      rw [Finset.sum_comm]
      simp_rw [Finset.sum_mul]
      simp [ite_mul, mul_ite, ← ite_and, and_comm]
    _ = _ := by
      rw [pow_two (∑ l, x l), Finset.sum_mul_sum]
      simp_rw [line_dot h hn, splitWeight]
      simp [-Fintype.sum_option, Finset.sum_add_distrib, Finset.mul_sum, pow_two, mul_assoc]

theorem obstruction (h : LatinSquare.MutuallyOrthogonal L) (hn : 0 < n)
    (h₄ : n ≡ 1 [MOD 4] ∨ n ≡ 2 [MOD 4]) : ∃ a b : ℕ, n = a^2 + b^2 := by
  have hd : 4 ∣ Fintype.card (Option (Line n)) := by
    rw [Fintype.card_option,line_card hn]
    apply Nat.modEq_zero_iff_dvd.mp
    rcases h₄ with h | h <;>
      exact ((((h.pow 2).add h).add_right 1).add_right 1).trans (by decide)
  obtain ⟨B, hB⟩ := fourBlocks n hn hd
  let e : Line n ≃ Point n := Fintype.equivOfCardEq ((line_card hn).trans (point_card hn).symm)
  let Y : (Option (Line n) → ℚ) →ₗ[ℚ] (Line n → ℚ) :=
    { toFun x p := ∑ q : Line n, if on L q (e p) then x (some q) else 0
      map_add' x y := by ext p; simp [ite_add_zero, Finset.sum_add_distrib]
      map_smul' c x := by ext p; simp [-Fintype.sum_option, Finset.mul_sum, mul_ite] }
  obtain ⟨z, hz, he⟩ := eliminate (Y.comp B.symm.toLinearMap)
  let x := B.symm z
  have hnorm := hB x
  rw [show B x = z from B.apply_symm_apply z, Fintype.sum_option (fun j => z j ^ 2), Fintype.sum_option (fun j => x j ^ 2), hz] at hnorm
  have hinc := incidence h hn (fun p => x (some p))
  rw [← e.sum_comp] at hinc
  change (∑ p, (Y x p) ^ 2) = _ at hinc
  simp only [show ∀ p, (Y x p) ^ 2 = (z (some p)) ^ 2 from he] at hinc
  exact descend hn (∑ p, x (some p)) (x none) (by linear_combination hnorm - hinc)

end PrefixNet

/- Positive shortcut by finite fields. -/

namespace PrefixNet
open Finset

variable {n : ℕ}

lemma field_family {K : Type} [Field K] (e : Fin n ≃ K) (u : Stage n ↪ Kˣ) :
    ∃ L : Family n, LatinSquare.MutuallyOrthogonal L := by
  let A : Stage n → LatinSquare n := fun i => {
    mat := Matrix.of fun x y => e.symm ((u i:K) * e x + e y)
    row_injective := fun _ _ _ h => e.injective (add_left_cancel (e.symm.injective h))
    col_injective := fun _ _ _ h =>
      e.injective (mul_left_cancel₀ (u i).ne_zero (add_right_cancel (e.symm.injective h))) }
  refine ⟨A,?_⟩
  intro i j hij x y h
  have h1 : (u i:K)*e x.1+e x.2 = (u i:K)*e y.1+e y.2 :=
    e.symm.injective (congrArg Prod.fst h)
  have h2 : (u j:K)*e x.1+e x.2 = (u j:K)*e y.1+e y.2 :=
    e.symm.injective (congrArg Prod.snd h)
  have hn : (u i:K)-(u j:K) ≠ 0 := sub_ne_zero.mpr fun hh => hij (u.injective (Units.ext hh))
  have he : e x.1 = e y.1 := by
    apply mul_left_cancel₀ hn
    linear_combination h1 - h2
  rw [he] at h1
  exact Prod.ext (e.injective he) (e.injective (add_left_cancel h1))

theorem quick_yes (h : IsPrimePow n) : LatinSquare.HasCompleteMOLS n := by
  classical
  obtain ⟨p,k,hp,hk,rfl⟩ := (isPrimePow_nat_iff n).mp h
  have : Fact (Nat.Prime p) := ⟨hp⟩
  let := Fintype.ofFinite (GaloisField p k)
  have hcard : Fintype.card (GaloisField p k) = p^k := by
    rw [← Nat.card_eq_fintype_card,GaloisField.card p k hk.ne']
  let e : Fin (p^k) ≃ GaloisField p k := Fintype.equivOfCardEq (by simp [hcard])
  let u : Stage (p^k) ≃ (GaloisField p k)ˣ := Fintype.equivOfCardEq (by
    rw [Fintype.card_units,hcard,Fintype.card_fin])
  exact ⟨pow_pos hp.pos _,field_family e u.toEmbedding⟩

def survives (n : ℕ) : Prop :=
  (n % 4 = 1 ∨ n % 4 = 2) → ∃ a ∈ range (n+1), ∃ b ∈ range (n+1), n = a^2 + b^2

instance (n : ℕ) : Decidable (survives n) := by unfold survives; infer_instance

theorem quick_filter (h : LatinSquare.HasCompleteMOLS n) : survives n := by
  obtain ⟨hn,L,hL⟩ := h
  intro hh
  obtain ⟨a,b,he⟩ := obstruction hL hn hh
  exact ⟨a,mem_range.mpr (by nlinarith),b,mem_range.mpr (by nlinarith),he⟩

def passes (n : ℕ) : Prop := 0 < n ∧ (IsPrimePow n ∨ (survives n ∧ 0 < count n))
instance (n : ℕ) : Decidable (passes n) := by unfold passes; infer_instance

theorem passes_iff (n : ℕ) : passes n ↔ LatinSquare.HasCompleteMOLS n := by
  constructor
  · rintro ⟨hn,h|⟨_,h⟩⟩
    · exact quick_yes h
    obtain ⟨s,hs⟩ := card_pos.mp h
    exact sound hn (mem_filter.mp hs).2
  · intro h
    refine ⟨h.1,Or.inr ⟨quick_filter h,?_⟩⟩
    obtain ⟨L,hL⟩ := h.2
    exact complete hL

end PrefixNet

def OMA.answer : Set ℕ := {n | PrefixNet.passes n}

theorem OMA.solution : LatinSquare.molsExistenceProblem.answer = OMA.answer →
    type_of% @LatinSquare.molsExistenceProblem := by
  intro h
  rw [h]
  exact Set.ext PrefixNet.passes_iff
