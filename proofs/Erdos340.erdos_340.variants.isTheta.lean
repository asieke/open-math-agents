import FormalConjectures.ErdosProblems.«340»
import Mathlib

/-!
# A uniform cubic gap and a collision scale for the greedy Sidon set

Write m for the number of terms through N. We prove m³ ≥ (6+δ)N for
all sufficiently large N, with an explicit absolute δ > 0. The basic
constant 6 is due to Jia. For related work at a pair of scales see
Yi Yu (doi:10.5281/zenodo.24720993). The improvement here is uniform.

Sort each of the m³ triples as u ≤ v ≤ w and send it to w+v−u.
Near equality would force this statistic to be close to uniform on
[1,N], since each rejected integer has an earlier certificate. First
truncate above N/2 with a small margin, using overflow. The bottom,
middle and top windows bound the numbers of points near zero and
near N/2 on each of two scales. But those bounds leave too few triples
to cover the top window when at most one of the three coordinates may
lie in the outer half of its band.

For the growth scale take the cube root of the number of disjoint
pairs of representations a+b−c = d+e−f, with the two positive
summands increasing on each side, and the common value outside A.
The statistic ignores all unique values, and also drops one leftover
representation at values of odd multiplicity. There are 3N possible
signed values and about m³/2 representations, so the lower comparison
uses the strict gap. It does not settle the conjectured
growth exponent of the Mian–Chowla sequence.
-/

open Finset Filter
open scoped Asymptotics Topology

namespace CubicWindows

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/b96f94bd0a7765677920e086281d37b42df8102d/proofs/Erdos340.erdos_340.R1.H2.R1.H1.lean#L12-L69 (via LTS Wiki)
-- The greedy invariant also goes back to the proof by @NoahPuckett-IO in PR 380.
private lemma greedy_rejection (x : ℕ) (hx : 1 ≤ x) (notmem : x ∉ Set.range greedySidon) :
    ∃ c ∈ Set.range greedySidon, ∃ a ∈ Set.range greedySidon, ∃ b ∈ Set.range greedySidon,
      1 ≤ c ∧ c<a ∧ a≤b ∧ b<x ∧ x+c=a+b := by
  let A (k : ℕ) := (greedySidon.aux k).1.1
  let g := greedySidon
  have inv (k : ℕ) : g k ∈ A k ∧ (∀ a ∈ A k, 1 ≤ a ∧ a ≤ g k) ∧
      (A k : Set ℕ) ⊆ Set.range g ∧ k+1 ≤ g k ∧
      (∀ y : ℕ, 1 ≤ y → y < g k → y ∉ A k →
        ∃ c ∈ A k, ∃ a ∈ A k, ∃ b ∈ A k, c<a ∧ a≤b ∧ b<y ∧ y+c=a+b) := by
    induction k with
    | zero =>
      simp [A,g,greedySidon,greedySidon.aux]
      exact ⟨⟨0,rfl⟩,fun _ _ _ => by omega⟩
    | succ k ih =>
      obtain ⟨hm,bound,sub,growth,reject⟩ := ih
      have ne : (A k).Nonempty := ⟨g k,hm⟩
      have max : (A k).max' ne = g k := le_antisymm (max'_le _ _ _ fun a ha => (bound a ha).2) (le_max' _ _ hm)
      have next : A (k+1)=A k ∪ {g (k+1)} := rfl
      let s := greedySidon.go (A k) (greedySidon.aux k).1.2 (g k+1)
      have gs : g (k+1)=s.val := by
        change (greedySidon.go _ _ (if h : (A k).Nonempty then (A k).max' h + 1 else g k)).1 = _
        rw [dif_pos ne,max]
      have go := s.property
      rw [←gs] at go
      have incl {d : ℕ} (h : d ∈ A k) : d ∈ A (k+1) := by rw [next]; exact mem_union_left _ h
      refine ⟨by rw [next]; simp,?_,?_,by omega,?_⟩
      · intro a ha
        rw [next,mem_union,mem_singleton] at ha
        rcases ha with ha|rfl
        · have := bound a ha; omega
        · omega
      · intro a ha
        change a ∈ A (k+1) at ha
        rw [next,mem_union,mem_singleton] at ha
        exact ha.elim (fun h => sub h) (fun h => ⟨k+1,h.symm⟩)
      · intro y hy low miss
        have miss0 : y ∉ A k := fun h => miss (incl h)
        rcases lt_or_ge y (g k) with earlier|later
        · obtain ⟨c,hc,a,ha,b,hb,order⟩ := reject y hy earlier miss0
          exact ⟨c,incl hc,a,incl ha,b,incl hb,order⟩
        · have later' : g k+1 ≤ y := lt_of_le_of_ne later (fun h => miss0 (h ▸ hm))
          have invalid : ¬ IsSidon ((A k : Set ℕ) ∪ {y}) := by
            intro ok
            simp only [gs,s,greedySidon.go,dif_pos ne] at low
            exact Nat.find_min _ low ⟨later',miss0,by simpa using ok⟩
          rw [Set.IsSidon.insert (greedySidon.aux k).1.2] at invalid
          push Not at invalid
          obtain ⟨_,c,hc,a,ha,h⟩ := invalid
          have cl := bound c hc
          have al := bound a ha
          obtain ⟨b,hb,eq⟩ := h (by omega)
          have bl := bound b hb
          rcases le_total a b with hab|hba
          · exact ⟨c,incl hc,a,incl ha,b,incl hb,by omega,hab,by omega,eq⟩
          · exact ⟨c,incl hc,b,incl hb,a,incl ha,by omega,hba,by omega,by omega⟩
  obtain ⟨_,bound,sub,large,reject⟩ := inv x
  obtain ⟨c,hc,a,ha,b,hb,ord⟩ := reject x hx (by omega) (fun h => notmem (sub h))
  exact ⟨c,sub hc,a,sub ha,b,sub hb,(bound c hc).1,ord⟩

abbrev Bag := Finset ℕ
abbrev Cell := ℕ × ℕ × ℕ
def box (A B C : Bag) := A ×ˢ B ×ˢ C

@[simp] lemma box_mem {x y z : ℕ} {A B C : Bag} :
    (x,y,z) ∈ box A B C ↔ x ∈ A ∧ y ∈ B ∧ z ∈ C := by simp [box]

@[simp] lemma box_size (A B C : Bag) :
    #(box A B C) = #A * #B * #C := by simp [box,mul_assoc]

lemma volume (A : Bag) : #(box A A A) = #A^3 := by rw [box_size]; ring

def score (p : Cell) :=
  p.1 + p.2.1 + p.2.2 - 2*min p.1 (min p.2.1 p.2.2)

def marks (A I : Bag) := (box A A A).filter fun p ↦ score p ∈ I

lemma marks_mem {x y z : ℕ} {A I : Bag} :
    (x,y,z) ∈ marks A I ↔ (x ∈ A ∧ y ∈ A ∧ z ∈ A) ∧ score (x,y,z) ∈ I := by
  simp [marks]

lemma six {a b c x : ℕ} {A : Bag} (ha : a ∈ A) (hb : b ∈ A) (hc : c ∈ A)
    (h1 : c < a) (h2 : a < b) (he : x+c = a+b) :
    6 ≤ #((box A A A).filter fun p ↦ score p = x) := by
  let S : Finset Cell := {(a,b,c),(a,c,b),(b,a,c),(b,c,a),(c,a,b),(c,b,a)}
  have hh : #S = 6 := by
    have h3 := h1.trans h2
    simp [S,h1.ne,h1.ne',h2.ne,h2.ne',h3.ne,h3.ne']
  rw [← hh]
  apply card_le_card
  intro p hp
  simp only [S,mem_insert,mem_singleton] at hp
  apply Finset.mem_filter.mpr
  rcases hp with rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp only [box_mem,ha,hb,hc,true_and,and_self,score] <;> omega

def Covers (A : Bag) (N : ℕ) :=
  ∀ x ∈ Ioc 0 N, x ∈ A ∨ ∃ c ∈ A, ∃ a ∈ A, ∃ b ∈ A, c<a ∧ a≤b ∧ b<x ∧ x+c=a+b

lemma cover_mass {A I : Bag} {N : ℕ} (hc : Covers A N) (hi : I ⊆ Ioc 0 N) :
    6*#I ≤ #(marks A I) + 6*#A^2 := by
  let skip := (A ×ˢ A).image (fun p ↦ 2*p.1-p.2)
  have hs : #skip ≤ #A^2 := card_image_le.trans (by rw [card_product,pow_two])
  have hs' (a b : ℕ) (ha : a ∈ A) (hb : b ∈ A) : 2*a-b ∈ skip :=
    mem_image.mpr ⟨(a,b),mem_product.mpr ⟨ha,hb⟩,rfl⟩
  have hk (x : ℕ) (hx : x ∈ I \ skip) : 6 ≤ #((box A A A).filter fun p ↦ score p = x) := by
    obtain ⟨hx,hno⟩ := mem_sdiff.mp hx
    rcases hc x (hi hx) with h|⟨c,hc,a,ha,b,hb,hca,hab,_,he⟩
    · exact (hno (by simpa only [show 2*x-x=x by omega] using hs' x x h h)).elim
    · rcases hab.eq_or_lt with rfl | h
      · exact (hno (by simpa only [show 2*a-c=x by omega] using hs' a c ha hc)).elim
      · exact six ha hb hc hca h he
  have hsum := sum_le_sum hk
  rw [sum_const,smul_eq_mul,sum_card_fiberwise_eq_card_filter] at hsum
  have hb : #(marks A (I \ skip)) ≤ #(marks A I) :=
    card_le_card (fun p h ↦ mem_filter.mpr ⟨(mem_filter.mp h).1,
      (Finset.mem_sdiff.mp (mem_filter.mp h).2).1⟩)
  change #(I \ skip)*6 ≤ #(marks A (I \ skip)) at hsum
  have hm := (card_le_card (show I ⊆ (I \ skip) ∪ skip by
    intro x hx
    by_cases h : x ∈ skip
    · exact mem_union_right _ h
    · exact mem_union_left _ (mem_sdiff.mpr ⟨hx,h⟩)))
  have hun := card_union_le (I \ skip) skip
  omega

noncomputable def terms (N : ℕ) : Bag := by
  classical
  exact (Ioc 0 N).filter fun x ↦ x ∈ Set.range greedySidon

lemma terms_mem {a n : ℕ} :
    a ∈ terms n ↔ (0<a ∧ a≤n) ∧ a ∈ Set.range greedySidon := by
  classical
  simp [terms]

theorem covered (n : ℕ) : Covers (terms n) n := by
  intro x hx
  obtain ⟨hl,hu⟩ := mem_Ioc.mp hx
  by_cases h : x ∈ Set.range greedySidon
  · exact Or.inl (terms_mem.mpr ⟨⟨hl,hu⟩,h⟩)
  obtain ⟨c,hc,a,ha,b,hb,hp,h1,h2,h3,he⟩ := greedy_rejection x hl h
  exact Or.inr ⟨c,terms_mem.mpr ⟨by omega,hc⟩,a,terms_mem.mpr ⟨by omega,ha⟩,b,
    terms_mem.mpr ⟨by omega,hb⟩,h1,h2,h3,he⟩

def Law (A : Bag) (N e : ℕ) :=
  ∀ I ⊆ Ioc 0 N, 6*#I ≤ #(marks A I) + e

lemma ceiling {A I : Bag} {N e : ℕ} (h : Law A N e) (hi : I ⊆ Ioc 0 N) :
    #(marks A I) + 6*N ≤ #A^3 + e + 6*#I := by
  have hl := h (Ioc 0 N \ I) sdiff_subset
  rw [card_sdiff_of_subset hi,Nat.card_Ioc,Nat.sub_zero] at hl
  have hd : Disjoint (marks A I) (marks A (Ioc 0 N \ I)) := by
    rw [disjoint_left]
    intro p hp hq
    exact (mem_sdiff.mp (mem_filter.mp hq).2).2 (mem_filter.mp hp).2
  have hs : marks A I ∪ marks A (Ioc 0 N \ I) ⊆ box A A A :=
    union_subset (filter_subset _ _) (filter_subset _ _)
  have hc := card_le_card hs
  rw [card_union_of_disjoint hd,volume] at hc
  omega

def low (A : Bag) (s : ℕ) := A.filter (· ≤ s)
def high (A : Bag) (s : ℕ) := A.filter (s < ·)

@[simp] lemma low_mem {x s : ℕ} {A : Bag} : x ∈ low A s ↔ x ∈ A ∧ x ≤ s := mem_filter
@[simp] lemma high_mem {x s : ℕ} {A : Bag} : x ∈ high A s ↔ x ∈ A ∧ s < x := mem_filter

lemma split_card (A : Bag) (s : ℕ) : #(low A s) + #(high A s) = #A := by
  simpa only [low,high,not_le] using card_filter_add_card_filter_not (s:=A) (· ≤ s)

lemma bottom {A : Bag} {s N e : ℕ} (h : Law A N e) (hs : s ≤ N) :
    6*s ≤ #(low A s)^3 + e := by
  have hl := h (Ioc 0 s) (Ioc_subset_Ioc le_rfl hs)
  have hsub : marks A (Ioc 0 s) ⊆ box (low A s) (low A s) (low A s) := by
    rintro ⟨x,y,z⟩ hv
    obtain ⟨⟨hx,hy,hz⟩,ht⟩ := marks_mem.mp hv
    have hb := (mem_Ioc.mp ht).2
    simp only [score] at hb
    simp only [box_mem,low_mem,hx,hy,hz,true_and]
    omega
  rw [Nat.card_Ioc,Nat.sub_zero] at hl
  exact hl.trans (Nat.add_le_add (by rw [← volume]; exact card_le_card hsub) le_rfl)

lemma overflow {A : Bag} {D E e : ℕ} (h : Law A (6*D) e) (hE : E ≤ 3*D) :
    #(low A E) * #(high A (3*D+E))^2 + 6*(6*D) ≤ #A^3 + e := by
  let T := high A (3*D+E)
  let S := box (low A E) T T
  have hd : Disjoint S (marks A (Ioc 0 (6*D))) := by
    rw [disjoint_left]
    rintro ⟨x,y,z⟩ hs ht
    simp only [S,T,box_mem,low_mem,high_mem] at hs
    have hb := (mem_Ioc.mp (marks_mem.mp ht).2).2
    simp only [score] at hb
    omega
  have hs : S ∪ marks A (Ioc 0 (6*D)) ⊆ box A A A := by
    apply union_subset _ (filter_subset _ _)
    rintro ⟨x,y,z⟩ hs
    simp only [S,T,box_mem,low_mem,high_mem] at hs
    exact box_mem.mpr ⟨hs.1.1,hs.2.1.1,hs.2.2.1⟩
  have hc := card_le_card hs
  rw [card_union_of_disjoint hd,volume] at hc
  have hl := h (Ioc 0 (6*D)) (by rfl)
  rw [Nat.card_Ioc,Nat.sub_zero] at hl
  have he : #S = #(low A E)*#(high A (3*D+E))^2 := by
    dsimp only [S,T]
    rw [box_size,pow_two,mul_assoc]
  omega

lemma restrict_law {A B : Bag} {N e : ℕ} (h : Law A N e) (hB : B ⊆ A) :
    Law B N (e + 3*#A^2*(#A-#B)) := by
  intro I hi
  have hd : marks A I \ marks B I ⊆ box A A A \ box B B B := by
    intro p hp
    obtain ⟨hp,hq⟩ := Finset.mem_sdiff.mp hp
    obtain ⟨hs,ht⟩ := mem_filter.mp hp
    exact Finset.mem_sdiff.mpr ⟨hs,fun hb ↦ hq (mem_filter.mpr ⟨hb,ht⟩)⟩
  have hb : box B B B ⊆ box A A A := by
    rintro ⟨x,y,z⟩ hx
    obtain ⟨hu,hv,hw⟩ := box_mem.mp hx
    exact box_mem.mpr ⟨hB hu,hB hv,hB hw⟩
  have hb' : marks B I ⊆ marks A I := filter_subset_filter _ hb
  have ht := card_le_card hd
  rw [card_sdiff_of_subset hb',card_sdiff_of_subset hb,volume,volume] at ht
  have hm : #A^3 - #B^3 ≤ 3*#A^2*(#A-#B) := by
    have hle := card_le_card hB
    apply Nat.sub_le_iff_le_add.mpr
    rw [Nat.mul_sub]
    have he : #A^3 = (#A^2+#A*#B+#B^2)*#A + #B^3 - (#A^2+#A*#B+#B^2)*#B := by
      symm
      apply Nat.sub_eq_of_eq_add
      ring
    have hbound : #A^2+#A*#B+#B^2 ≤ 3*#A^2 := by
      nlinarith [Nat.mul_le_mul_left (#A) hle,Nat.pow_le_pow_left hle 2]
    have ht := Nat.mul_le_mul_right (#A-#B) hbound
    rw [Nat.mul_sub,Nat.mul_sub] at ht
    have hd := Nat.mul_le_mul_left (#A^2+#A*#B+#B^2) hle
    omega
  have := h I hi
  omega

/- Count near the far endpoint by distinguishing a smallest coordinate. -/
lemma by_smallest {A I : Bag} {S : Finset Cell}
    (h : ∀ x y z : ℕ, x ∈ A → y ∈ A → z ∈ A → x ≤ y → x ≤ z →
      y+z-x ∈ I → (x,y,z) ∈ S) :
    #(marks A I) ≤ 3*#S := by
  let f : Cell → Cell := fun p ↦ (p.2.1,p.1,p.2.2)
  let g : Cell → Cell := fun p ↦ (p.2.1,p.2.2,p.1)
  have hs : marks A I ⊆ S ∪ S.image f ∪ S.image g := by
    rintro ⟨x,y,z⟩ hp
    obtain ⟨⟨hx,hy,hz⟩,ht⟩ := marks_mem.mp hp
    simp only [score] at ht
    rcases (show x≤y ∧ x≤z ∨ y≤x ∧ y≤z ∨ z≤x ∧ z≤y by omega) with ⟨h1,h2⟩ | ⟨h1,h2⟩ | ⟨h1,h2⟩
    · apply mem_union_left
      apply mem_union_left
      apply h x y z hx hy hz h1 h2
      convert ht using 1
      omega
    · apply mem_union_left
      apply mem_union_right
      refine mem_image.mpr ⟨(y,x,z),h y x z hy hx hz h1 h2 ?_,rfl⟩
      convert ht using 1
      omega
    · apply mem_union_right
      refine mem_image.mpr ⟨(z,x,y),h z x y hz hx hy h1 h2 ?_,rfl⟩
      convert ht using 1
      omega
  have h1 : #(S.image f) ≤ #S := card_image_le
  have h2 : #(S.image g) ≤ #S := card_image_le
  have h3 := card_union_le S (S.image f)
  have h4 := (card_le_card hs).trans (card_union_le _ _)
  omega

def TopWindow (D s E : ℕ) := Ioc (6*D-s+2*E) (6*D)

lemma top_basic {A : Bag} {D s E : ℕ} (h : ∀ x ∈ A, x ≤ 3*D+E) (hs : s ≤ D) :
    #(marks A (TopWindow D s E)) ≤ 3*#(low A s)*#(high A (3*D-s))^2 := by
  let H := high A (3*D-s)
  have he : 3*#(low A s)*#(high A (3*D-s))^2 = 3 * #(box (low A s) H H) := by
    rw [box_size]
    dsimp [H]
    ring
  rw [he]
  apply by_smallest
  intro x y z hx hy hz _ _ ht
  have h1 := h y hy
  have h2 := h z hz
  have h3 := (mem_Ioc.mp ht).1
  simp only [H,box_mem,low_mem,high_mem,hx,hy,hz,true_and]
  omega

lemma top_sharp {A : Bag} {D r E : ℕ} (h : ∀ x ∈ A, x ≤ 3*D+E) (hs : 2*r ≤ D) :
    let p := #(low A (2*r))
    let q := #(high A (3*D-2*r))
    let u := #(low A r)
    let v := #(high A (3*D-r));
    #(marks A (TopWindow D (2*r) E)) ≤ 3*(p*v^2 + 2*u*v*(q-v)) := by
  let P := low A (2*r)
  let Q := high A (3*D-2*r)
  let U := low A r
  let V := high A (3*D-r)
  let X := box P V V
  let Y := box U (Q \ V) V
  let Z := box U V (Q \ V)
  have hsub : V ⊆ Q := by
    intro x hx
    simp only [V,Q,high_mem] at hx ⊢
    exact ⟨hx.1,by omega⟩
  have ht : #(marks A (TopWindow D (2*r) E)) ≤ 3*#(X ∪ Y ∪ Z) := by
    apply by_smallest
    intro x y z hx hy hz _ _ ht
    have h1 := h y hy
    have h2 := h z hz
    have h3 := (mem_Ioc.mp ht).1
    simp only [X,Y,Z,P,Q,U,V,mem_union,box_mem,low_mem,high_mem,Finset.mem_sdiff,
      hx,hy,hz,true_and]
    omega
  apply ht.trans
  have hn : #(X ∪ Y ∪ Z) ≤ #X + #Y + #Z :=
    (card_union_le _ _).trans (Nat.add_le_add (card_union_le _ _) le_rfl)
  apply Nat.mul_le_mul_left
  apply hn.trans
  simp only [X,Y,Z,box_size,card_sdiff_of_subset hsub]
  change #P*#V*#V + #U*(#Q-#V)*#V + #U*#V*(#Q-#V) ≤ #P*#V^2 + 2*#U*#V*(#Q-#V)
  exact le_of_eq (by ring)

/- The all-high box and three low-low-high boxes are disjoint and
land in the same central window. -/
lemma middle {A : Bag} {D s E : ℕ} (h : ∀ x ∈ A, x ≤ 3*D+E) (hs : s ≤ D) :
    let P := low A s
    let Q := high A (3*D-s)
    3*#P^2*#Q + #Q^3 ≤ #(marks A (Ioc (3*D-s) (3*D+s+2*E))) := by
  let P := low A s
  let Q := high A (3*D-s)
  let X := box P P Q
  let Y := box P Q P
  let Z := box Q P P
  let W := box Q Q Q
  have hd : Disjoint (X ∪ Y ∪ Z) W := by
    rw [disjoint_left]
    rintro ⟨x,y,z⟩ h1 h2
    simp only [X,Y,Z,W,P,Q,mem_union,box_mem,low_mem,high_mem] at h1 h2
    rcases h1 with (h|h)|h <;> omega
  have hd' : Disjoint (X ∪ Y) Z := by
    rw [disjoint_left]
    rintro ⟨x,y,z⟩ h1 h2
    simp only [X,Y,Z,P,Q,mem_union,box_mem,low_mem,high_mem] at h1 h2
    rcases h1 with h|h <;> omega
  have hd'' : Disjoint X Y := by
    rw [disjoint_left]
    rintro ⟨x,y,z⟩ h1 h2
    simp only [X,Y,P,Q,box_mem,low_mem,high_mem] at h1 h2
    omega
  have hb : X ∪ Y ∪ Z ∪ W ⊆ marks A (Ioc (3*D-s) (3*D+s+2*E)) := by
    rintro ⟨x,y,z⟩ hp
    simp only [X,Y,Z,W,P,Q,mem_union,box_mem,low_mem,high_mem] at hp
    rw [marks_mem,mem_Ioc]
    simp only [score]
    rcases hp with ((h1|h1)|h1)|h1 <;>
      obtain ⟨⟨hx,hx'⟩,⟨hy,hy'⟩,hz,hz'⟩ := h1 <;>
      refine ⟨⟨hx,hy,hz⟩,?_⟩ <;>
      have h1 := h x hx <;> have h2 := h y hy <;> have h3 := h z hz <;> omega
  have hk := card_le_card hb
  rw [card_union_of_disjoint hd,card_union_of_disjoint hd',card_union_of_disjoint hd''] at hk
  apply le_trans _ hk
  simp only [X,Y,Z,W,box_size]
  change 3*#P^2*#Q + #Q^3 ≤ #P*#P*#Q + #P*#Q*#P + #Q*#P*#P + #Q*#Q*#Q
  exact le_of_eq (by ring)

/-- A cloud near saturation after clipping a thin upper tail. -/
structure Near (A : Bag) (D E e : ℕ) : Prop where
  pos : 0 < D
  narrow : 10000*E ≤ D
  small : 10000*e ≤ 6*D
  excess : 10000*(#A^3+e) ≤ 10000*(36*D)+6*D
  clipped : ∀ x ∈ A, x ≤ 3*D+E
  density : Law A (6*D) e

structure Bounds (p q V : ℕ) : Prop where
  first : 999*V ≤ 1000*p^3
  last : 999*V ≤ 1000*(3*p*q^2)
  central : 1000*(3*p^2*q+q^3) ≤ 2001*V

lemma Near.top {A : Bag} {D E e s : ℕ} (h : Near A D E e) (hs : s ≤ D) (ht : D ≤ 2*s) :
    999*(6*s) ≤ 1000*#(marks A (TopWindow D s E)) := by
  have hl := h.density (TopWindow D s E) (Ioc_subset_Ioc (Nat.zero_le _) le_rfl)
  have hc : #(TopWindow D s E) = s-2*E := by
    unfold TopWindow
    rw [Nat.card_Ioc]
    omega
  rw [hc] at hl
  have h1 := h.narrow
  have h2 := h.small
  omega

lemma Near.bounds {A : Bag} {D E e s : ℕ} (h : Near A D E e) (hs : s ≤ D) (ht : D ≤ 2*s) :
    Bounds #(low A s) #(high A (3*D-s)) (6*s) := by
  have h1 := h.narrow
  have h2 := h.small
  constructor
  · have := bottom h.density (s:=s) (by omega)
    omega
  · exact (h.top hs ht).trans (Nat.mul_le_mul_left _ (top_basic h.clipped hs))
  · have hm := middle h.clipped hs
    have he := h.excess
    have hu := ceiling (I:=Ioc (3*D-s) (3*D+s+2*E)) h.density
      (Ioc_subset_Ioc (Nat.zero_le _) (by omega))
    rw [Nat.card_Ioc] at hu
    omega

/-- The numerical part. Squaring the central estimate gives the
additional mixed term 6p²q⁴, which controls the low count tightly. -/
lemma normalized {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q)
    (h1 : 0.999 ≤ p^3) (h2 : 0.999 ≤ 3*p*q^2) (h3 : 3*p^2*q+q^3 ≤ 2.001) :
    p ≤ 1.04 ∧ q ≤ 0.598 := by
  have hp0 : 0.999 ≤ p := by
    apply (pow_le_pow_iff_left₀ (by norm_num) hp (by decide : 3 ≠ 0)).mp
    linarith only [h1]
  constructor
  · by_contra! h
    have hb := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1.04) h.le 3
    have hc := pow_le_pow_left₀ (by positivity) h3 2
    have ha := mul_le_mul hb h2 (by norm_num) (by positivity)
    have hd := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 0.999) h2 2
    linarith only [hc,ha,hd,sq_nonneg (q^3)]
  · by_contra! h
    have hb := mul_le_mul (pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 0.999) hp0 2)
      h.le (by norm_num) (by positivity)
    have ht := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 0.598) h.le 3
    linarith only [h3,hb,ht]

noncomputable def scale (V : ℕ) := (V:ℝ)^(1/3:ℝ)

lemma scale_pos {V : ℕ} (h : 0<V) : 0 < scale V :=
  Real.rpow_pos_of_pos (by positivity) _

lemma scale_cube (V : ℕ) : scale V ^3 = V := by
  unfold scale
  rw [← Real.rpow_mul_natCast (by positivity)]
  norm_num

lemma Bounds.control {p q V : ℕ} (h : Bounds p q V) (hv : 0 < V) :
    (p:ℝ) ≤ 1.04*scale V ∧ (q:ℝ) ≤ 0.598*scale V := by
  have h1 : (999:ℝ)*V ≤ 1000*(p:ℝ)^3 := by exact_mod_cast h.first
  have h2 : (999:ℝ)*V ≤ 1000*(3*(p:ℝ)*q^2) := by exact_mod_cast h.last
  have h3 : (1000:ℝ)*(3*(p:ℝ)^2*q+(q:ℝ)^3) ≤ 2001*V := by exact_mod_cast h.central
  have hz := scale_pos hv
  have hl := normalized (p:=(p:ℝ)/scale V) (q:=(q:ℝ)/scale V)
    (by positivity) (by positivity)
  rw [← div_le_iff₀ hz,← div_le_iff₀ hz]
  apply hl
  all_goals
    field_simp
    rw [scale_cube]
    linarith

lemma numerical {p q u v : ℝ} (hv : 0 ≤ v)
    (h : v ≤ q) (hb : p ≤ 1.04) (hc : q ≤ 0.598)
    (hd : u ≤ 0.826) (he : v ≤ 0.475) :
    3*(p*v^2 + 2*u*v*(q-v)) < 0.999 := by
  have h₁ := mul_le_mul_of_nonneg_right hb (sq_nonneg v)
  have h₂ := mul_le_mul_of_nonneg_right hd (mul_nonneg hv (sub_nonneg.mpr h))
  have h₃ := mul_le_mul_of_nonneg_left hc hv
  have h₄ := mul_nonneg (sub_nonneg.mpr he)
    (show 0 ≤ 2*0.826*0.598 - (2*0.826-1.04)*(0.475+v) by linarith)
  linarith only [h₁,h₂,h₃,h₄]

theorem impossible {A : Bag} {D E e r : ℕ} (h : Near A D E e) (hr : D = 2*r) : False := by
  let p := #(low A D)
  let q := #(high A (3*D-D))
  let u := #(low A r)
  let v := #(high A (3*D-r))
  have hp := h.pos
  have hq : v ≤ q := by
    apply card_le_card
    intro x hx
    obtain ⟨h1,h2⟩ := high_mem.mp hx
    exact high_mem.mpr ⟨h1,by omega⟩
  have ht := top_sharp (r:=r) h.clipped (by omega)
  have hw : 999*(6*D) ≤ 1000*(3*(p*v^2 + 2*u*v*(q-v))) := by
    dsimp only at ht
    rw [← hr] at ht
    exact (h.top (s:=D) le_rfl (by omega)).trans (Nat.mul_le_mul_left _ ht)
  have hbig : (999:ℝ)*(6*D) ≤ 1000*(3*((p:ℝ)*v^2 + 2*(u:ℝ)*v*((q:ℝ)-v))) := by
    rw [← Nat.cast_sub hq]
    exact_mod_cast hw
  let z := scale (6*D)
  have hz : 0 < z := scale_pos (by omega)
  have hz' : 0 < scale (6*r) := scale_pos (by omega)
  have hscale : scale (6*r) ≤ 0.794*z := by
    apply (pow_le_pow_iff_left₀ hz'.le (by positivity) (by decide : 3 ≠ 0)).mp
    rw [mul_pow,scale_cube,show z^3 = ((6*D:ℕ):ℝ) from scale_cube _]
    push_cast
    rw [hr]
    push_cast
    linarith [Nat.cast_nonneg (α:=ℝ) r]
  obtain ⟨hp',hq'⟩ := (h.bounds (s:=D) le_rfl (by omega)).control (by omega)
  obtain ⟨hu',hv'⟩ := (h.bounds (s:=r) (by omega) hr.le).control (by omega)
  have hh := numerical (p:=(p:ℝ)/z) (q:=(q:ℝ)/z) (u:=(u:ℝ)/z) (v:=(v:ℝ)/z)
    (by positivity)
    (div_le_div_of_nonneg_right (Nat.cast_le.mpr hq) hz.le)
    ((div_le_iff₀ hz).mpr hp') ((div_le_iff₀ hz).mpr hq')
    ((div_le_iff₀ hz).mpr (by dsimp only [u]; linarith only [hu',hscale,hz]))
    ((div_le_iff₀ hz).mpr (by dsimp only [v]; linarith only [hv',hscale,hz]))
  field_simp at hh
  rw [show z^3 = ((6*D:ℕ):ℝ) from scale_cube _] at hh
  push_cast at hh
  linarith only [hh,hbig]

/-- The slack of the cubic inequality controls the cost of discarding
a high tail. Indeed each two tail points together with a very low
point give overflow, independently of the order of the tail pair. -/
lemma loss_bound {m l t D : ℕ}
    (hm : m^3 ≤ 37*D) (hl : D ≤ 2000*l^3)
    (ht : 100000000000*(l*t^2) ≤ 2*D) :
    1800*(3*m^2*t) ≤ D := by
  have hml : m ≤ 42*l := by
    apply (Nat.pow_le_pow_iff_left (by decide : 3 ≠ 0)).mp
    rw [mul_pow]
    omega
  have hmt : 100000000000*(m*t^2) ≤ 84*D := by
    have hle := Nat.mul_le_mul_right (t^2) hml
    rw [mul_assoc] at hle
    omega
  apply (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
  have hh := Nat.mul_le_mul hm hmt
  linarith only [hh,sq_nonneg D]

lemma strict_multiple {A : Bag} {D E : ℕ} (hc : Covers A (6*D))
    (hD : 10^42 ≤ D) (hE : D = 10000*E) :
    (36*100000000000+1)*D < 100000000000*#A^3 := by
  by_contra! h
  have hm : #A^3 ≤ 37*D := by omega
  have he : 100000000000*(6*#A^2) ≤ D := by
    rcases le_total #A (10^14) with hsmall | hlarge
    · have := Nat.pow_le_pow_left hsmall 2
      omega
    · have ht := Nat.mul_le_mul_right (#A^2) hlarge
      rw [← pow_succ'] at ht
      change 10^14*#A^2 ≤ #A^3 at ht
      omega
  have hl : Law A (6*D) (6*#A^2) := fun _ hi ↦ cover_mass hc hi
  have hb := bottom hl (s:=E) (by omega)
  have ho := overflow hl (E:=E) (by omega)
  have hcost := loss_bound hm (show D ≤ 2000*#(low A E)^3 by omega)
    (t:=#(high A (3*D+E))) (by omega)
  let B := low A (3*D+E)
  have hs : B ⊆ A := filter_subset _ _
  have ht : #B^3 ≤ #A^3 := Nat.pow_le_pow_left (card_le_card hs) _
  have hc' : #A - #B = #(high A (3*D+E)) := by
    have hh : #B + #(high A (3*D+E)) = #A := split_card _ _
    omega
  rw [← hc'] at hcost
  have near : Near B D E (6*#A^2 + 3*#A^2*(#A-#B)) :=
    ⟨by omega,by omega,by omega,by omega,fun _ hx ↦ (low_mem.mp hx).2,restrict_law hl hs⟩
  exact impossible near (r:=5000*E) (by omega)

lemma terms_mono {m n : ℕ} (h : m ≤ n) : terms m ⊆ terms n := by
  intro x hx
  obtain ⟨⟨hl,hu⟩,ha⟩ := terms_mem.mp hx
  exact terms_mem.mpr ⟨⟨hl,hu.trans h⟩,ha⟩

/-- All sufficiently large endpoints admit a strict improvement on
the elementary bound, without passing to a subsequence of scales. -/
theorem strict_gap (n : ℕ) (hn : 60000*10^42 ≤ n) :
    (6*1000000000000+1)*n ≤ 1000000000000*#(terms n)^3 := by
  let E := n/60000
  let D := 10000*E
  have hd : 10^42 ≤ D := by dsimp [D,E]; omega
  have hf : 6*D ≤ n := by dsimp [D,E]; omega
  have hr : n ≤ 6*D + 60000 := by dsimp [D,E]; omega
  have hm := Nat.pow_le_pow_left (card_le_card (terms_mono hf)) 3
  have hu := strict_multiple (covered _) hd (E:=E) rfl
  omega

lemma terms_card (n : ℕ) :
    #(terms n) = (Set.range greedySidon ∩ Set.Icc 1 n).ncard := by
  have he : (↑(terms n) : Set ℕ) = Set.range greedySidon ∩ Set.Icc 1 n := by
    ext x
    simp only [Finset.mem_coe,terms_mem,Set.mem_inter_iff,Set.mem_Icc]
    tauto
  rw [← he,Set.ncard_coe_finset]

theorem strict_cubic :
    ∀ᶠ n : ℕ in atTop, ((6:ℝ)+1/1000000000000)*n ≤
      ((Set.range greedySidon ∩ Set.Icc 1 n).ncard:ℝ)^3 := by
  filter_upwards [eventually_ge_atTop (60000*10^42)] with n hn
  rw [← terms_card]
  have hh : (6*1000000000000+1:ℝ)*n ≤ 1000000000000*(#(terms n):ℝ)^3 :=
    by exact_mod_cast strict_gap n hn
  linarith

/- An arithmetic sieve. The first three registers store reversed
monomials, positive differences and sorted certificates. The last two
store the forward monomials and sums of distinct unordered pairs. These are
unsigned integers, no search for a Sidon set is involved. The radix is
a power of two so all shifts below can use binary shifts. -/

def radix (n : ℕ) := 2^(Nat.log 2 (n^3) + 1)

def readSlot (B i u : ℕ) := u / B^i % B

structure Registers where
  rev : ℕ
  gaps : ℕ
  signal : ℕ
  pos : ℕ
  sums : ℕ

def sweep (n : ℕ) : ℕ → Registers
  | 0 => ⟨0,0,0,0,0⟩
  | i+1 =>
    let u := sweep n i
    let B := radix n
    if readSlot B (i+1) u.signal = 0 then
      let s := B^(n-(i+1))
      let v := u.gaps + u.rev / s
      ⟨u.rev+s,v,u.signal+B^(i+1)*v,u.pos+B^(i+1),u.sums+B^(i+1)*u.pos⟩
    else u

/-- Pack pairs of different representations of the same signed integer.
Zero out the translates of the accepted elements before pairing. -/
def pairs (n : ℕ) : ℕ :=
  let u := sweep n n
  let B := radix n
  let p := B^n * u.pos
  let t := u.rev * u.sums
  ∑ i ∈ range (3*n+1), if readSlot B i p = 0 then readSlot B i t / 2 else 0

lemma read_slot_sum {ι : Type} [DecidableEq ι] (S : Finset ι) (f : ι → ℕ) {B : ℕ} (hs : #S < B)
    (i : ℕ) :
    readSlot B i (∑ x ∈ S, B^(f x)) = #(S.filter fun x ↦ f x = i) := by
  have hb : 0 < B := by omega
  let L := S.filter fun x ↦ f x < i
  let M := S.filter fun x ↦ f x = i
  let H := S.filter fun x ↦ i < f x
  have hml : #M < B := (card_filter_le ..).trans_lt hs
  have hlow : ∑ x ∈ L, B^(f x) < B^i := by
    cases i with
    | zero => simp [L]
    | succ j =>
      have hle : #L < B := (card_filter_le ..).trans_lt hs
      have hu := L.sum_le_card_nsmul (fun x ↦ B^(f x)) (B^j)
        (fun x hx ↦ Nat.pow_le_pow_right hb (Nat.le_of_lt_succ (mem_filter.mp hx).2))
      rw [smul_eq_mul] at hu
      rw [pow_succ']
      exact hu.trans_lt (Nat.mul_lt_mul_of_pos_right hle (by positivity))
  obtain ⟨k,hk⟩ : B^(i+1) ∣ ∑ x ∈ H, B^(f x) :=
    Finset.dvd_sum (fun x hx ↦ pow_dvd_pow _ (mem_filter.mp hx).2)
  have hsplit : ∑ x ∈ S, B^(f x) = (∑ x ∈ L, B^(f x)) + B^i * (#M+B*k) := by
    have hL : S = L ∪ (M ∪ H) := by
      ext x
      simp only [L,M,H,mem_union,mem_filter,← and_or_left]
      exact (and_iff_left (lt_trichotomy (f x) i)).symm
    have h1 : Disjoint L (M ∪ H) := by
      rw [disjoint_left]
      intro x hx hy
      simp only [L,M,H,mem_union,mem_filter] at hx hy
      omega
    have h2 : Disjoint M H := by
      rw [disjoint_left]
      intro x hx hy
      exact (mem_filter.mp hy).2.ne (mem_filter.mp hx).2.symm
    have hm : ∑ x ∈ M, B^(f x) = #M * B^i :=
      sum_const_nat (fun x hx ↦ by rw [(mem_filter.mp hx).2])
    rw [hL,sum_union h1,sum_union h2,hm,hk,pow_succ]
    ring
  rw [readSlot,hsplit,Nat.add_mul_div_left _ _ (by positivity),Nat.div_eq_of_lt hlow,
    zero_add,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hml]

def arcs (A : Bag) := (A ×ˢ A).filter fun z ↦ z.1 < z.2
def tickets (A : Bag) := (box A A A).filter fun z ↦ z.1 < z.2.1 ∧ z.2.1 ≤ z.2.2
def slot (z : Cell) := z.2.2 + (z.2.1 - z.1)
def joinPair (u : ℕ) (v : ℕ) := (v,u)
def joinTriple (u : ℕ) (p : ℕ × ℕ) := (p.1,p.2,u)

@[simp] lemma arc_mem {A : Bag} {x y : ℕ} :
    (x,y) ∈ arcs A ↔ (x ∈ A ∧ y ∈ A) ∧ x < y := by simp [arcs]
@[simp] lemma ticket_mem {A : Bag} {x y z : ℕ} :
    (x,y,z) ∈ tickets A ↔ (x ∈ A ∧ y ∈ A ∧ z ∈ A) ∧ x<y ∧ y≤z := by
  simp [tickets]

lemma joinPair_inj (u : ℕ) : Function.Injective (joinPair u) := by
  intro x y h
  exact congrArg Prod.fst h

lemma joinTriple_inj (u : ℕ) : Function.Injective (joinTriple u) := by
  intro x y h
  exact congrArg (fun z : Cell ↦ (z.1,z.2.1)) h

lemma arc_step {A : Bag} {u : ℕ} (h : ∀ x ∈ A, x < u) :
    arcs (insert u A) = arcs A ∪ A.image (joinPair u) ∧
    Disjoint (arcs A) (A.image (joinPair u)) := by
  have hn : u ∉ A := fun hh ↦ (h _ hh).false
  constructor
  · ext ⟨x,y⟩
    simp only [arc_mem,mem_insert,mem_union,mem_image,joinPair,Prod.mk.injEq]
    constructor
    · rintro ⟨⟨hx,hy⟩,hl⟩
      rcases hx with rfl | hx
      · rcases hy with rfl | hy
        · omega
        · exact (hl.not_ge (h _ hy).le).elim
      · rcases hy with rfl | hy
        · exact Or.inr ⟨_,hx,rfl,rfl⟩
        · exact Or.inl ⟨⟨hx,hy⟩,hl⟩
    · rintro (⟨⟨hx,hy⟩,hl⟩|⟨z,hz,rfl,rfl⟩)
      · exact ⟨⟨Or.inr hx,Or.inr hy⟩,hl⟩
      · exact ⟨⟨Or.inr hz,Or.inl rfl⟩,h _ hz⟩
  · rw [disjoint_left]
    rintro p hp ht
    obtain ⟨x,hx,rfl⟩ := mem_image.mp ht
    exact hn (arc_mem.mp hp).1.2

lemma ticket_step {A : Bag} {u : ℕ} (h : ∀ x ∈ A, x < u) :
    tickets (insert u A) = tickets A ∪ (arcs (insert u A)).image (joinTriple u) ∧
    Disjoint (tickets A) ((arcs (insert u A)).image (joinTriple u)) := by
  have hn : u ∉ A := fun hh ↦ (h _ hh).false
  constructor
  · ext ⟨x,y,z⟩
    rw [ticket_mem,mem_union,ticket_mem]
    constructor
    · rintro ⟨⟨hx,hy,hz⟩,hl,ht⟩
      rcases mem_insert.mp hz with rfl|hz
      · exact Or.inr (mem_image.mpr ⟨(x,y),arc_mem.mpr ⟨⟨hx,hy⟩,hl⟩,rfl⟩)
      · have hh := h _ hz
        exact Or.inl ⟨⟨(mem_insert.mp hx).resolve_left (by omega),
          (mem_insert.mp hy).resolve_left (by omega),hz⟩,hl,ht⟩
    · rintro (⟨⟨hx,hy,hz⟩,hl,ht⟩|he)
      · exact ⟨⟨mem_insert_of_mem hx,mem_insert_of_mem hy,mem_insert_of_mem hz⟩,hl,ht⟩
      · obtain ⟨⟨x',y'⟩,hp,he⟩ := mem_image.mp he
        simp only [joinTriple,Prod.mk.injEq] at he
        obtain ⟨rfl,rfl,rfl⟩ := he
        obtain ⟨⟨hx,hy⟩,hl⟩ := arc_mem.mp hp
        refine ⟨⟨hx,hy,mem_insert_self ..⟩,hl,?_⟩
        exact (mem_insert.mp hy).elim Eq.le (fun h' ↦ (h _ h').le)
  · rw [disjoint_left]
    intro p hp ht
    obtain ⟨⟨x,y⟩,hx,rfl⟩ := mem_image.mp ht
    exact hn (ticket_mem.mp hp).1.2.2

lemma sizes (A : Bag) :
    2*#(arcs A)+#A = #A^2 ∧ 6*#(tickets A)+#A = #A^3 := by
  induction A using Finset.induction_on_max with
  | empty => simp [arcs,tickets,box]
  | insert u A hu ih =>
    obtain ⟨h₁,h₂⟩ := arc_step hu
    obtain ⟨h₃,h₄⟩ := ticket_step hu
    have hn : u ∉ A := fun hh ↦ (hu _ hh).false
    have ha : #(arcs (insert u A)) = #(arcs A)+#A := by
      rw [h₁,card_union_of_disjoint h₂,card_image_of_injective _ (joinPair_inj _)]
    rw [h₃,card_union_of_disjoint h₄,card_image_of_injective _ (joinTriple_inj _),ha,
      card_insert_of_notMem hn]
    constructor <;> linarith [ih.1,ih.2]

lemma stage_member (k : ℕ) :
    greedySidon k ∈ (greedySidon.aux k).1.1 := by
  cases k with
  | zero => exact mem_singleton_self _
  | succ k => exact mem_union_right _ (mem_singleton_self _)

lemma stage_later {i k : ℕ} (hi : i ≤ k) :
    greedySidon i ∈ (greedySidon.aux k).1.1 := by
  induction k,hi using Nat.le_induction with
  | base => exact stage_member _
  | succ k _ ih => exact mem_union_left _ ih

theorem range_sidon : IsSidon (Set.range greedySidon) := by
  rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩ _ ⟨k,rfl⟩ _ ⟨l,rfl⟩ h
  exact (greedySidon.aux (i+j+k+l)).1.2 _ (stage_later (by omega)) _
    (stage_later (by omega)) _ (stage_later (by omega)) _ (stage_later (by omega)) h

def encode (n : ℕ) (A : Bag) : Registers :=
  let B := radix n
  ⟨∑ a ∈ A, B^(n-a),
   ∑ z ∈ arcs A, B^(z.2-z.1),
   ∑ z ∈ tickets A, B^(slot z),
   ∑ a ∈ A, B^a,
   ∑ z ∈ arcs A, B^(z.1+z.2)⟩

lemma extend_registers {n u : ℕ} {A : Bag} (h : ∀ x ∈ A, x < u) (hn : u ≤ n) :
    let v := encode n A
    let s := (radix n)^(n-u)
    let w := v.gaps + v.rev/s
    encode n (insert u A) = ⟨v.rev+s,w,v.signal+(radix n)^u*w,
      v.pos+(radix n)^u,v.sums+(radix n)^u*v.pos⟩ := by
  let B := radix n
  have hB : 0 < B := by dsimp [B,radix]; positivity
  have hn' : u ∉ A := fun hu ↦ (h _ hu).false
  have hr : (∑ a ∈ A, B^(n-a)) / B^(n-u) = ∑ a ∈ A, B^(u-a) := by
    have hm : ∑ a ∈ A, B^(n-a) = B^(n-u) * ∑ a ∈ A, B^(u-a) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro a ha
      rw [← pow_add,show n-u+(u-a) = n-a by have := h a ha; omega]
    rw [hm,Nat.mul_div_cancel_left _ (by positivity)]
  have ha : (∑ z ∈ arcs (insert u A), B^(z.2-z.1)) =
      (∑ z ∈ arcs A, B^(z.2-z.1)) + (∑ a ∈ A, B^(n-a))/B^(n-u) := by
    obtain ⟨he,hd⟩ := arc_step h
    rw [he,sum_union hd,sum_image (joinPair_inj _).injOn,hr]
    rfl
  have ht : (∑ z ∈ tickets (insert u A), B^(slot z)) =
      (∑ z ∈ tickets A, B^(slot z)) + B^u * ∑ z ∈ arcs (insert u A), B^(z.2-z.1) := by
    obtain ⟨he,hd⟩ := ticket_step h
    rw [he,sum_union hd,sum_image (joinTriple_inj _).injOn,Finset.mul_sum]
    simp only [joinTriple,slot,pow_add]
  have hp : (∑ z ∈ arcs (insert u A), B^(z.1+z.2)) =
      (∑ z ∈ arcs A, B^(z.1+z.2)) + B^u * ∑ a ∈ A, B^a := by
    obtain ⟨he,hd⟩ := arc_step h
    rw [he,sum_union hd,sum_image (joinPair_inj _).injOn,Finset.mul_sum]
    simp only [joinPair,pow_add,mul_comm]
  rw [ha] at ht
  dsimp only [encode]
  rw [sum_insert hn',Nat.add_comm (radix n ^ (n-u)),ht,ha,sum_insert hn',
    Nat.add_comm (radix n ^ u),hp]

lemma ticket_cap {n i : ℕ} (hi : i ≤ n) : #(tickets (terms i)) < radix n := by
  have h : #(terms i) ≤ i := by
    have hi := card_le_card (show terms i ⊆ Ioc 0 i by
      intro x hx
      exact mem_Ioc.mpr (terms_mem.mp hx).1)
    simpa using hi
  have ht := Nat.pow_le_pow_left (h.trans hi) 3
  have hc := (sizes (terms i)).2
  exact lt_of_le_of_lt (by omega : #(tickets (terms i)) ≤ n^3)
    (Nat.lt_pow_succ_log_self (by decide) _)

lemma read_correct {n i : ℕ} (hi : i ≤ n) (x : ℕ) :
    readSlot (radix n) x (encode n (terms i)).signal =
      #((tickets (terms i)).filter fun z ↦ slot z = x) :=
  read_slot_sum _ _ (ticket_cap hi) x

lemma zero_iff {n i : ℕ} (hi : i ≤ n) :
    readSlot (radix n) (i+1) (encode n (terms i)).signal = 0 ↔
      i+1 ∈ Set.range greedySidon := by
  rw [read_correct hi,card_eq_zero]
  let S := (tickets (terms i)).filter fun z ↦ slot z = i+1
  constructor
  · intro h
    by_contra hn
    obtain ⟨c,hc,a,ha,b,hb,hp,h1,h2,h3,he⟩ := greedy_rejection _ (Nat.succ_pos i) hn
    have hm : (c,a,b) ∈ S := by
      refine mem_filter.mpr ⟨ticket_mem.mpr ⟨⟨terms_mem.mpr ⟨by omega,hc⟩,
        terms_mem.mpr ⟨by omega,ha⟩,terms_mem.mpr ⟨by omega,hb⟩⟩,h1,h2⟩,?_⟩
      simp only [slot]
      omega
    exact (show S.Nonempty from ⟨_,hm⟩).ne_empty h
  · intro hx
    apply eq_empty_iff_forall_notMem.mpr
    rintro ⟨c,a,b⟩ h
    obtain ⟨ht,he⟩ := mem_filter.mp h
    obtain ⟨⟨hc,ha,hb⟩,hca,hab⟩ := ticket_mem.mp ht
    obtain ⟨⟨_,hl⟩,hb'⟩ := terms_mem.mp hb
    simp only [slot] at he
    have hsid := range_sidon (i+1) hx a (terms_mem.mp ha).2 c (terms_mem.mp hc).2 b hb'
      (by omega)
    rcases hsid with h|h <;> omega

theorem sweep_spec {n i : ℕ} (hi : i ≤ n) : sweep n i = encode n (terms i) := by
  induction i with
  | zero =>
    have he : terms 0 = ∅ := by ext x; simp [terms_mem]; omega
    simp [he,sweep,encode,tickets,arcs,box]
  | succ i ih =>
    have hu : i ≤ n := by omega
    rw [sweep,ih hu]
    dsimp only
    split
    · rename_i htest
      have hin := (zero_iff hu).mp htest
      have he : terms (i+1) = insert (i+1) (terms i) := by
        ext x
        simp only [terms_mem,mem_insert]
        constructor
        · rintro ⟨⟨h1,h2⟩,h3⟩
          exact (eq_or_ne x (i+1)).imp_right (fun h ↦ ⟨by omega,h3⟩)
        · rintro (rfl|⟨⟨h1,h2⟩,h3⟩)
          · exact ⟨by omega,hin⟩
          · exact ⟨by omega,h3⟩
      rw [he]
      exact (extend_registers (fun _ hx ↦ Nat.lt_succ_iff.mpr (terms_mem.mp hx).1.2) hi).symm
    · rename_i htest
      have hout := mt (zero_iff hu).mpr htest
      congr 1
      apply Subset.antisymm (terms_mono (by omega))
      intro x hx
      obtain ⟨⟨hl,hr⟩,ha⟩ := terms_mem.mp hx
      have : x ≠ i+1 := fun e ↦ hout (e ▸ ha)
      exact terms_mem.mpr ⟨by omega,ha⟩

/-- The first coordinate is subtracted. We shift all indices by n. -/
def signed (A : Bag) := A ×ˢ arcs A
def index (n : ℕ) (v : Cell) := n-v.1+(v.2.1+v.2.2)
noncomputable def allowed (n : ℕ) := (range (3*n+1)).filter fun i ↦ i ∉ (terms n).image (n+·)
noncomputable def packing (n : ℕ) (S : Finset Cell) :=
  ∑ i ∈ allowed n, #({v ∈ S | index n v = i}) / 2

@[simp] lemma signed_mem {x y z : ℕ} {A : Bag} :
    (x,y,z) ∈ signed A ↔ x ∈ A ∧ (y ∈ A ∧ z ∈ A) ∧ y<z := by simp [signed]

lemma count_signed (A : Bag) :
    2*#(signed A)+#A^2 = #A^3 := by
  rw [signed,card_product]
  linarith only [congrArg (fun t ↦ #A*t) (sizes A).1]

lemma terms_small (n : ℕ) : #(terms n) ≤ n := by
  have hi := card_le_card (show terms n ⊆ Ioc 0 n by
    intro x hx
    exact mem_Ioc.mpr (terms_mem.mp hx).1)
  simpa using hi

lemma small (n : ℕ) :
    #(terms n) < radix n ∧ #(signed (terms n)) < radix n := by
  have ht := Nat.pow_le_pow_left (terms_small n) 3
  have hc := count_signed (terms n)
  have hb : n^3 < radix n := Nat.lt_pow_succ_log_self (by decide) _
  have hh : #(terms n) ≤ #(terms n)^3 := Nat.le_self_pow (by decide) _
  omega

theorem pairs_eq (n : ℕ) : pairs n = packing n (signed (terms n)) := by
  let B := radix n
  let A := terms n
  have hp (i : ℕ) :
      readSlot B i (B^n * ∑ a ∈ A, B^a) = 0 ↔ i ∉ A.image (n+·) := by
    have h := read_slot_sum A (n+·) (small n).1 i
    simp only [pow_add,← Finset.mul_sum] at h
    rw [h,card_eq_zero,eq_empty_iff_forall_notMem]
    simp [mem_image]
  have ht (i : ℕ) :
      readSlot B i ((∑ a ∈ A, B^(n-a)) * (∑ z ∈ arcs A, B^(z.1+z.2))) =
        #({v ∈ signed A | index n v = i}) := by
    have h := read_slot_sum (signed A) (index n) (small n).2 i
    simp only [signed,sum_product,index,pow_add] at h
    rw [Finset.sum_mul]
    simpa only [B,signed,index,Finset.mul_sum,pow_add] using h
  unfold pairs packing allowed
  rw [sweep_spec le_rfl,sum_filter]
  dsimp only [encode]
  apply sum_congr rfl
  intro i hi
  rw [ht]
  exact if_congr (hp i) rfl rfl

lemma allowed_size (n : ℕ) : #(allowed n) ≤ 3*n+1 :=
  (card_filter_le ..).trans (card_range _).le

lemma count_covered (n : ℕ) (S : Finset Cell) :
    2*packing n S ≤ #({v ∈ S | index n v ∈ allowed n}) ∧
    #({v ∈ S | index n v ∈ allowed n}) ≤ 2*packing n S + (3*n+1) := by
  let f (i : ℕ) := #({v ∈ S | index n v = i})
  have hl : ∑ i ∈ allowed n, 2*(f i/2) ≤ ∑ i ∈ allowed n, f i :=
    sum_le_sum fun i _ ↦ by omega
  have hr : ∑ i ∈ allowed n, f i ≤ ∑ i ∈ allowed n, (2*(f i/2)+1) :=
    sum_le_sum fun i _ ↦ by omega
  unfold f at hl hr
  rw [← Finset.mul_sum,sum_card_fiberwise_eq_card_filter] at hl
  rw [sum_card_fiberwise_eq_card_filter,sum_add_distrib,← Finset.mul_sum,sum_const,
    smul_eq_mul,mul_one] at hr
  exact ⟨hl,hr.trans (Nat.add_le_add_left (allowed_size n) _)⟩

lemma lost (n : ℕ) {S : Finset Cell} (hs : S ⊆ signed (terms n)) :
    #S ≤ #({v ∈ S | index n v ∈ allowed n}) + #(terms n)^2 := by
  let A := terms n
  let diag := (arcs A).image (fun p ↦ (p.1,p)) ∪ (arcs A).image (fun p ↦ (p.2,p))
  have hb : #diag ≤ #A^2 := by
    have hd : #diag ≤ #(arcs A)+#(arcs A) :=
      (card_union_le ..).trans (Nat.add_le_add card_image_le card_image_le)
    have := (sizes A).1
    omega
  suffices S ⊆ {v ∈ S | index n v ∈ allowed n} ∪ diag from
    (card_le_card this).trans ((card_union_le ..).trans (Nat.add_le_add_left hb _))
  rintro ⟨x,y,z⟩ h
  have hh := hs h
  obtain ⟨hx,⟨hy,hz⟩,h₁⟩ := signed_mem.mp hh
  obtain ⟨⟨_,hx'⟩,hxr⟩ := terms_mem.mp hx
  obtain ⟨⟨_,hy'⟩,hyr⟩ := terms_mem.mp hy
  obtain ⟨⟨_,hz'⟩,hzr⟩ := terms_mem.mp hz
  have ha : (y,z) ∈ arcs A := (mem_product.mp hh).2
  by_cases he : index n (x,y,z) ∈ A.image (n+·)
  · obtain ⟨u,hu,hue⟩ := mem_image.mp he
    dsimp only [index] at hue
    have hsid := range_sidon u (terms_mem.mp hu).2 y hyr x hxr z hzr (by omega)
    apply mem_union_right
    apply mem_union.mpr
    rcases hsid with ⟨_,rfl⟩ | ⟨_,rfl⟩
    · exact Or.inr (mem_image.mpr ⟨(y,x),ha,rfl⟩)
    · exact Or.inl (mem_image.mpr ⟨(x,z),ha,rfl⟩)
  · exact mem_union_left _ (mem_filter.mpr ⟨h,mem_filter.mpr
      ⟨mem_range.mpr (by dsimp [index]; omega),he⟩⟩)

/-- Even erasing an arbitrary small positive fraction of all representations
cannot remove the collision scale. -/
theorem robust {n : ℕ} (hn : 60000*10^42 ≤ n) {S : Finset Cell}
    (hs : S ⊆ signed (terms n))
    (hd : 10^14 * #(signed (terms n) \ S) ≤ #(terms n)^3) :
    #(terms n)^3 ≤ 10^15 * packing n S ∧ 4*packing n S ≤ #(terms n)^3 := by
  obtain ⟨h₁,h₂⟩ := count_covered n S
  have h₃ := lost n hs
  have h₄ := card_filter_le S (fun v ↦ index n v ∈ allowed n)
  have h₅ := card_sdiff_add_card_eq_card hs
  have h₆ := count_signed (terms n)
  have hg := strict_gap n hn
  have hm : 10^15 ≤ #(terms n) := by
    by_contra! h
    have := Nat.pow_le_pow_left h.le 3
    omega
  have hc := Nat.mul_le_mul_right (#(terms n)^2) hm
  rw [← pow_succ'] at hc
  change 10^15 * #(terms n)^2 ≤ #(terms n)^3 at hc
  omega

lemma reduced {n i x y z : ℕ} (hi : i ∈ allowed n)
    (h : (x,y,z) ∈ signed (terms n)) (he : index n (x,y,z) = i) :
    x ≠ y ∧ x ≠ z := by
  obtain ⟨hx,⟨hy,hz⟩,_⟩ := signed_mem.mp h
  have hu := (terms_mem.mp hx).1.2
  dsimp only [index] at he
  constructor <;> intro heq <;> apply (mem_filter.mp hi).2
  · exact mem_image.mpr ⟨z,hz,by omega⟩
  · exact mem_image.mpr ⟨y,hy,by omega⟩

lemma separate {n i x y z a b c : ℕ} (hi : i ∈ allowed n)
    (hl : (x,y,z) ∈ signed (terms n)) (hr : (a,b,c) ∈ signed (terms n))
    (he : index n (x,y,z) = i) (hf : index n (a,b,c) = i)
    (hne : (x,y,z) ≠ (a,b,c)) :
    y+z+a = b+c+x ∧ Disjoint ({y,z,a} : Bag) {b,c,x} := by
  obtain ⟨hxy,hxz⟩ := reduced hi hl he
  obtain ⟨hab,hac⟩ := reduced hi hr hf
  dsimp only [index] at he hf
  obtain ⟨hx,⟨hy,hz⟩,hyz⟩ := signed_mem.mp hl
  obtain ⟨ha,⟨hb,hc⟩,hbc⟩ := signed_mem.mp hr
  have hu := (terms_mem.mp hx).1.2
  have hv := (terms_mem.mp ha).1.2
  have eq : y+z+a = b+c+x := by omega
  have hs (p : ℕ) (hp : p ∈ terms n) := (terms_mem.mp hp).2
  have hxa : x ≠ a := by
    intro E
    obtain h|h := range_sidon y (hs y hy) b (hs b hb) z (hs z hz) c (hs c hc) (by omega)
    · exact hne (by rw [E,h.1,h.2])
    · omega
  have step (p q : ℕ) (hp : p ∈ terms n) (hq : q ∈ terms n) (hpx : x ≠ p) :
      p+a ≠ x+q := by
    intro e
    obtain h|h := range_sidon p (hs p hp) x (hs x hx) a (hs a ha) q (hs q hq) e <;> omega
  have h₁ := step z c hz hc hxz
  have h₂ := step z b hz hb hxz
  have h₃ := step y c hy hc hxy
  have h₄ := step y b hy hb hxy
  refine ⟨eq,disjoint_left.mpr ?_⟩
  intro p h₅ h₆
  simp only [mem_insert,mem_singleton] at h₅ h₆
  omega

/-- No subset obtained by deleting at most a 10⁻¹⁵ fraction is a B₃ set.
The two triples have disjoint supports. Repetitions *within* a triple
are allowed. -/
theorem persistent_collision {n : ℕ} (hn : 60000*10^42 ≤ n) {B : Bag}
    (hb : B ⊆ terms n) (hd : 10^15 * #(terms n \ B) ≤ #(terms n)) :
    ∃ y ∈ B, ∃ z ∈ B, ∃ a ∈ B, ∃ b ∈ B, ∃ c ∈ B, ∃ x ∈ B,
      y+z+a = b+c+x ∧ Disjoint ({y,z,a} : Bag) {b,c,x} := by
  have hs : signed B ⊆ signed (terms n) := by
    rintro ⟨x,y,z⟩ h
    obtain ⟨hx,⟨hy,hz⟩,he⟩ := signed_mem.mp h
    exact signed_mem.mpr ⟨hb hx,⟨hb hy,hb hz⟩,he⟩
  have hl : 10^14 * #(signed (terms n) \ signed B) ≤ #(terms n)^3 := by
    let m := #(terms n)
    let k := #B
    let d := #(terms n \ B)
    have hk : k ≤ m := card_le_card hb
    have he : d+k=m := card_sdiff_add_card_eq_card hb
    have ht : m^3 ≤ k^3 + d*(3*m^2) := by
      have h1 : m^3 = k^3+d*(m^2+m*k+k^2) := by rw [← he]; ring
      rw [h1]
      apply Nat.add_le_add_left
      apply Nat.mul_le_mul_left
      linarith only [Nat.pow_le_pow_left hk 2,Nat.mul_le_mul_left m hk]
    have h2 : 10^15*d*m^2 ≤ m^3 := by rw [pow_succ' m 2]; exact Nat.mul_le_mul_right _ hd
    have h3 := Nat.pow_le_pow_left hk 2
    dsimp only [m,k,d] at ht h2 h3
    have h4 := count_signed B
    have h5 := count_signed (terms n)
    have h6 := card_sdiff_add_card_eq_card hs
    rw [show #(terms n \ B) * (3 * #(terms n) ^ 2) =
      3 * (#(terms n \ B) * #(terms n)^2) by ring] at ht
    rw [mul_assoc] at h2
    omega
  have hpos : packing n (signed B) ≠ 0 := by
    have h1 := (robust hn hs hl).1
    have h2 := strict_gap n hn
    omega
  obtain ⟨i,hi,hi'⟩ := exists_ne_zero_of_sum_ne_zero hpos
  have hh : 1 < #({v ∈ signed B | index n v = i}) := by omega
  obtain ⟨⟨x,y,z⟩,h₁,⟨a,b,c⟩,h₂,hne⟩ := one_lt_card.mp hh
  obtain ⟨hx,he⟩ := mem_filter.mp h₁
  obtain ⟨ha,hf⟩ := mem_filter.mp h₂
  have ht := separate hi (hs hx) (hs ha) he hf hne
  obtain ⟨hx,⟨hy,hz⟩,_⟩ := signed_mem.mp hx
  obtain ⟨ha,⟨hb,hc⟩,_⟩ := signed_mem.mp ha
  exact ⟨y,hy,z,hz,a,ha,b,hb,c,hc,x,hx,ht⟩

theorem comparison {n : ℕ} (hn : 60000*10^42 ≤ n) :
    scale (pairs n) ≤ ((Set.range greedySidon ∩ Set.Icc 1 n).ncard:ℝ) ∧
    ((Set.range greedySidon ∩ Set.Icc 1 n).ncard:ℝ) ≤ 100000 * scale (pairs n) := by
  rw [← terms_card]
  have hr : #(terms n)^3 ≤ 10^15 * pairs n ∧ 4 * pairs n ≤ #(terms n)^3 := by
    rw [pairs_eq]
    exact robust hn (Subset.refl _) (by simp)
  have hp : 0 ≤ scale (pairs n) := by unfold scale; positivity
  constructor
  · apply (pow_le_pow_iff_left₀ hp (by positivity) (by decide : 3 ≠ 0)).mp
    rw [scale_cube]
    exact_mod_cast (show pairs n ≤ #(terms n)^3 by omega)
  · apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by decide : 3 ≠ 0)).mp
    rw [mul_pow,scale_cube]
    exact_mod_cast (show #(terms n)^3 ≤ 100000^3 * pairs n from hr.1)

end CubicWindows

noncomputable def OMA.answer : ℕ → ℝ :=
  fun n ↦ CubicWindows.scale (CubicWindows.pairs n)

theorem OMA.solution :
    Erdos340.erdos_340.variants.isTheta.answer = OMA.answer →
    type_of% @Erdos340.erdos_340.variants.isTheta := by
  intro h
  rw [h]
  intro ε hε
  constructor
  · refine Asymptotics.isBigO_iff.mpr ⟨100000,?_⟩
    filter_upwards [eventually_ge_atTop (60000*10^42)] with n hn
    have h0 : 0 ≤ OMA.answer n := by unfold OMA.answer CubicWindows.scale; positivity
    simp only [Real.norm_eq_abs,Nat.abs_cast,abs_of_nonneg h0]
    exact (CubicWindows.comparison hn).2
  · refine Asymptotics.isBigO_iff.mpr ⟨1,?_⟩
    filter_upwards [eventually_ge_atTop (60000*10^42)] with n hn
    have h0 : 0 ≤ OMA.answer n := by unfold OMA.answer CubicWindows.scale; positivity
    simp only [Real.norm_eq_abs,Nat.abs_cast,abs_of_nonneg h0,one_mul]
    exact (CubicWindows.comparison hn).1
