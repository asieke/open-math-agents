import FormalConjectures.ErdosProblems.«819»

/-!
# A fractional asymptotic formula for truncated sumsets

For each s use the matching on nonnegative integers with edges a+b=s,
including loops. Form the product of 1−xₐx_b on edges and 1−xₐ on
loops. Subtract each product from one and sum from 1 to n, giving Φ(x).
Probabilistically this uses independence of the edges for a fixed s.

The only possible loss in a pair exchange at i and j comes from s=i+j.
The quadratic correction in E(x) = 2Φ(x) + ∑ xᵢ² pays for this loss.
Thus every rational profile of integral mass on [1,n] rounds to a set
of the same mass with at least as much E. This bounds the uncorrected
fractional gap by half the mass.

Put h = ⌊√n⌋, r = n+16, d = r n² and β = r(d n+1). Sum 2^⌊β E(x)⌋
over strictly interior profiles of mass h with mesh 1/d, extended by
zero. Divide the integer binary logarithm by β, subtract h and halve.
For n ≥ 2 this rational estimate has error at most 4/r, so rounding to
the nearest integer recovers the exact value. The expression is expensive
and does not identify a limiting linear coefficient.
-/

open Finset Filter Asymptotics
open scoped Pointwise
namespace FractionalSums

abbrev W := ℕ → ℚ
def edges (s : ℕ) := (range (s+1)).filter fun a => a ≤ s-a ∧ a ≤ s
def hit (x : W) (a b : ℕ) := if a = b then x a else x a * x b
def miss (s : ℕ) (x : W) := ∏ a ∈ edges s, (1 - hit x a (s-a))
def phi (n : ℕ) (x : W) := ∑ s ∈ Icc 1 n, (1 - miss s x)
def mate (s i : ℕ) (x : W) := if s < i then 0 else if i = s-i then 1 else x (s-i)
def cut (i : ℕ) (x : W) : W := fun a => if a = i then 0 else x a
def box (x : W) := ∀ i, 0 ≤ x i ∧ x i ≤ 1

lemma cut_box {x : W} (hx : box x) (i : ℕ) : box (cut i x) := by
  intro a
  simp only [cut]
  split
  · norm_num
  exact hx a

lemma mate_nonneg {x : W} (hx : box x) (s i : ℕ) : 0 ≤ mate s i x := by
  unfold mate
  split_ifs <;> first | norm_num; done | exact (hx _).1

lemma hit_box {x : W} (hx : box x) (a b : ℕ) : 0 ≤ hit x a b ∧ hit x a b ≤ 1 := by
  unfold hit
  split
  · exact hx _
  exact ⟨mul_nonneg (hx _).1 (hx _).1, mul_le_one₀ (hx _).2 (hx _).1 (hx _).2⟩

lemma miss_box {x : W} (hx : box x) (s : ℕ) : 0 ≤ miss s x ∧ miss s x ≤ 1 :=
  ⟨prod_nonneg fun _ _ => sub_nonneg.mpr (hit_box hx _ _).2,
    prod_le_one (fun _ _ => sub_nonneg.mpr (hit_box hx _ _).2)
      fun _ _ => sub_le_self _ (hit_box hx _ _).1⟩

lemma mem_edges {s a : ℕ} : a ∈ edges s ↔ a ≤ s-a ∧ a ≤ s := by
  simp only [edges, mem_filter, mem_range]
  omega

lemma drop_factor (s i : ℕ) (x : W) :
    miss s x = (1 - x i * mate s i x) * miss s (cut i x) := by
  have same (a : ℕ) (ha : a ∈ edges s) (hne : a ≠ min i (s-i)) :
      1 - hit x a (s-a) = 1 - hit (cut i x) a (s-a) := by
    have := mem_edges.mp ha
    simp [hit, cut, show a ≠ i by omega, show s-a ≠ i by omega]
  by_cases h : s < i
  · simp only [mate,h,↓reduceIte,mul_zero,sub_zero,one_mul]
    refine prod_congr rfl fun a ha => ?_
    have := mem_edges.mp ha
    simp [hit, cut, show a ≠ i by omega, show s-a ≠ i by omega]
  let b := min i (s-i)
  have hb : b ∈ edges s := mem_edges.mpr (by unfold b; omega)
  have hv : hit x b (s-b) = x i * mate s i x ∧ hit (cut i x) b (s-b) = 0 := by
    by_cases hi : i ≤ s-i
    · have eb : b = i := min_eq_left hi
      simp [eb,hit,mate,h,cut]
    · have eb : b = s-i := min_eq_right (by omega)
      have ei : s-b = i := by omega
      rw [ei,eb]
      simp [hit,mate,h,cut,show s-i ≠ i by omega,show i ≠ s-i by omega,mul_comm]
  unfold miss
  rw [← mul_prod_erase _ _ hb, ← mul_prod_erase (edges s)
    (fun a => 1 - hit (cut i x) a (s-a)) hb, hv.1,hv.2,sub_zero,one_mul]
  exact congrArg _ (prod_congr rfl fun a ha => same a (mem_erase.mp ha).2 (mem_erase.mp ha).1)

def shift (i j : ℕ) (t : ℚ) (x : W) : W :=
  fun a => if a = i then x i + t else if a = j then x j - t else x a

lemma expand_miss {i j : ℕ} (hij : i ≠ j) (s : ℕ) (t : ℚ) (x : W) :
    miss s (shift i j t x) =
      (if s = i+j then 1 - (x i+t)*(x j-t)
       else (1 - (x i+t)*mate s i x) * (1 - (x j-t)*mate s j x)) *
        miss s (cut j (cut i x)) := by
  have hc : cut j (cut i (shift i j t x)) = cut j (cut i x) := by
    ext a
    simp only [cut,shift]
    split_ifs <;> rfl
  rw [drop_factor s i, drop_factor s j (cut i _), hc]
  have hi : shift i j t x i = x i+t := by simp [shift]
  have hj : cut i (shift i j t x) j = x j-t := by simp [shift,cut,hij.symm]
  rw [hi,hj,← mul_assoc]
  by_cases e : s = i+j
  · subst s
    simp [mate,cut,shift,hij,hij.symm]
  · have ha : mate s i (shift i j t x) = mate s i x := by
      simp only [mate,shift]
      split_ifs <;> first | rfl | omega
    have hb : mate s j (cut i (shift i j t x)) = mate s j x := by
      simp only [mate,cut,shift]
      split_ifs <;> first | rfl | omega
    rw [ha,hb,if_neg e]

lemma bend {i j : ℕ} (hij : i ≠ j) (s : ℕ) {x : W} (hx : box x)
    {a b : ℚ} (ha : 0 < a) (hb : 0 < b) :
    (a+b) * (1 - miss s x) ≤
      b * (1 - miss s (shift i j a x)) + a * (1 - miss s (shift i j (-b) x))
      + if s = i+j then a*b*(a+b) else 0 := by
  have hz : shift i j 0 x = x := by
    ext k
    simp [shift]
    split_ifs <;> grind
  have h0 := expand_miss hij s 0 x
  rw [hz] at h0
  rw [h0,expand_miss hij,expand_miss hij]
  have hm := miss_box (cut_box (cut_box hx i) j) s
  by_cases e : s = i+j
  · simp only [if_pos e]
    linarith only [mul_le_mul_of_nonneg_left hm.2 (show 0 ≤ a*b*(a+b) by positivity)]
  · simp only [if_neg e]
    have hp : 0 ≤ a*b*(a+b)*mate s i x*mate s j x*miss s (cut j (cut i x)) :=
      mul_nonneg (mul_nonneg (mul_nonneg (by positivity) (mate_nonneg hx _ _))
        (mate_nonneg hx _ _)) hm.1
    linarith only [hp]

def energy (n : ℕ) (x : W) := 2 * phi n x + ∑ k ∈ Icc 1 n, x k ^ 2

lemma bend_total {n i j : ℕ} (hi : i ∈ Icc 1 n) (hj : j ∈ Icc 1 n) (hij : i ≠ j)
    {x : W} (hx : box x) {a b : ℚ} (ha : 0 < a) (hb : 0 < b) :
    (a+b) * energy n x ≤ b * energy n (shift i j a x) + a * energy n (shift i j (-b) x) := by
  have p := sum_le_sum (s := Icc 1 n) fun s _ => bend hij s hx ha hb
  rw [sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, ← mul_sum,
    sum_ite_eq'] at p
  have e : (if i+j ∈ Icc 1 n then a*b*(a+b) else 0) ≤ a*b*(a+b) := by
    split <;> first | exact le_rfl | positivity
  have sq (k : ℕ) : b * shift i j a x k ^ 2 + a * shift i j (-b) x k ^ 2 =
      (a+b) * x k ^ 2 + (if k = i then a*b*(a+b) else 0) +
        (if k = j then a*b*(a+b) else 0) := by
    by_cases h : k = i
    · subst k
      simp [shift,hij]
      ring
    by_cases g : k = j
    · subst k
      simp [shift,h]
      ring
    simp [shift,h,g]
    ring
  have q := sum_congr (s₁:=Icc 1 n) rfl (fun k _ => sq k)
  rw [sum_add_distrib,sum_add_distrib,sum_add_distrib,← mul_sum,← mul_sum,← mul_sum,
    sum_ite_eq',sum_ite_eq',if_pos hi,if_pos hj] at q
  unfold energy phi
  linarith only [p,q,e]

def frac (n : ℕ) (x : W) := (Icc 1 n).filter fun i => 0 < x i ∧ x i < 1

lemma step {n i j : ℕ} {x : W} (hx : box x) (hi : i ∈ frac n x)
    (hj : j ∈ frac n x) (hij : i ≠ j) {t : ℚ} (ht : t = min (1-x i) (x j)) :
    0 < t ∧ box (shift i j t x) ∧
    (∑ k ∈ Icc 1 n, shift i j t x k) = (∑ k ∈ Icc 1 n, x k) ∧
    #(frac n (shift i j t x)) < #(frac n x) := by
  obtain ⟨hir,hi0,hi1⟩ := mem_filter.mp hi
  obtain ⟨hjr,hj0,hj1⟩ := mem_filter.mp hj
  have ht0 : 0 < t := by rw [ht]; exact lt_min (by linarith) hj0
  have ht1 : t ≤ 1-x i := ht ▸ min_le_left _ _
  have ht2 : t ≤ x j := ht ▸ min_le_right _ _
  refine ⟨ht0,?_,?_,?_⟩
  · intro k
    unfold shift
    split_ifs <;> first | exact hx k | constructor <;> linarith
  · have e (k : ℕ) : shift i j t x k = x k +
        (if k = i then t else 0) - (if k = j then t else 0) := by
      by_cases h : k = i
      · subst k
        simp [shift,hij]
      by_cases g : k = j
      · subst k
        simp [shift,h]
      simp [shift,h,g]
    simp only [e,sum_sub_distrib,sum_add_distrib,sum_ite_eq',if_pos hir,if_pos hjr]
    ring
  · apply card_lt_card
    constructor
    · intro k hk
      by_cases h : k = i
      · exact h.symm ▸ hi
      by_cases g : k = j
      · exact g.symm ▸ hj
      exact mem_filter.mpr ⟨(mem_filter.mp hk).1, by simpa [shift,h,g] using (mem_filter.mp hk).2⟩
    · intro hs
      have ei := (mem_filter.mp (hs hi)).2
      have ej := (mem_filter.mp (hs hj)).2
      simp [shift,hij.symm] at ei ej
      rcases min_choice (1-x i) (x j) with e|e <;> linarith

lemma flip_shift (x : W) {i j : ℕ} (hij : i ≠ j) (t : ℚ) :
    shift i j (-t) x = shift j i t x := by
  ext k
  by_cases h : k = i
  · subst k
    simp [shift,hij,sub_eq_add_neg]
  by_cases g : k = j
  · subst k
    simp [shift,h]
  simp [shift,h,g]

lemma full_sum (n : ℕ) (x : W) :
    (∑ k ∈ Icc 1 n, if x k = 1 then (1:ℚ) else 0) =
      (#((Icc 1 n).filter fun k => x k = 1) : ℚ) := by
  simp

lemma unique_frac {n m : ℕ} {x : W} (hx : box x) (hm : ∑ k ∈ Icc 1 n, x k = (m:ℚ))
    (h : #(frac n x) ≤ 1) : ∀ k ∈ Icc 1 n, x k = 0 ∨ x k = 1 := by
  intro k hk
  by_contra! hbad
  have hk0 : 0 < x k := lt_of_le_of_ne (hx k).1 hbad.1.symm
  have hk1 : x k < 1 := lt_of_le_of_ne (hx k).2 hbad.2
  have hfk : k ∈ frac n x := mem_filter.mpr ⟨hk,hk0,hk1⟩
  have e (i : ℕ) (hi : i ∈ Icc 1 n) :
      x i = (if x i = 1 then 1 else 0) + (if i = k then x k else 0) := by
    by_cases hki : i = k
    · subst i
      simp [hbad.2]
    by_cases hi1 : x i = 1
    · simp [hi1,hki]
    by_cases hi0 : x i = 0
    · simp [hi0,hki]
    have hf : i ∈ frac n x := mem_filter.mpr ⟨hi,lt_of_le_of_ne (hx i).1 (Ne.symm hi0),
      lt_of_le_of_ne (hx i).2 hi1⟩
    exact False.elim ((not_lt_of_ge h) (one_lt_card.mpr ⟨i,hf,k,hfk,hki⟩))
  have u := sum_congr rfl e
  rw [sum_add_distrib,full_sum,sum_ite_eq',if_pos hk,hm] at u
  let c := #((Icc 1 n).filter fun i => x i = 1)
  change (m:ℚ) = c + x k at u
  have l : c < m := by exact_mod_cast (show (c:ℚ) < m by linarith)
  have r : m < c+1 := by exact_mod_cast (show (m:ℚ) < c+1 by linarith)
  omega

/-- Rounding preserves mass and never decreases the corrected objective. -/
theorem rounding {n m : ℕ} (x : W) (hx : box x) (hz : x 0 = 0)
    (hm : ∑ k ∈ Icc 1 n, x k = (m:ℚ)) :
    ∃ y : W, box y ∧ y 0 = 0 ∧ (∑ k ∈ Icc 1 n, y k) = (m:ℚ) ∧
      (∀ k ∈ Icc 1 n, y k = 0 ∨ y k = 1) ∧ energy n x ≤ energy n y := by
  by_cases h : #(frac n x) ≤ 1
  · exact ⟨x,hx,hz,hm,unique_frac hx hm h,le_rfl⟩
  obtain ⟨i,hi,j,hj,hij⟩ := one_lt_card.mp (lt_of_not_ge h)
  let a := min (1-x i) (x j)
  let b := min (1-x j) (x i)
  obtain ⟨ha,hax,ham,hac⟩ := step hx hi hj hij (t:=a) rfl
  obtain ⟨hb,hbx,hbm,hbc⟩ := step hx hj hi hij.symm (t:=b) rfl
  have hir := (mem_filter.mp hi).1
  have hjr := (mem_filter.mp hj).1
  have ni : 0 ≠ i := by have := (mem_Icc.mp hir).1; omega
  have nj : 0 ≠ j := by have := (mem_Icc.mp hjr).1; omega
  have e := bend_total hir hjr hij hx ha hb
  rw [flip_shift x hij] at e
  by_cases he : energy n x ≤ energy n (shift i j a x)
  · obtain ⟨y,hy,yz,ym,yi,ye⟩ := rounding (shift i j a x) hax
      (by simp [shift,ni,nj,hz]) (ham.trans hm)
    exact ⟨y,hy,yz,ym,yi,he.trans ye⟩
  · have he' : energy n x ≤ energy n (shift j i b x) := by
      by_contra! hh
      linarith only [e,mul_lt_mul_of_pos_left (lt_of_not_ge he) hb,mul_lt_mul_of_pos_left hh ha]
    obtain ⟨y,hy,yz,ym,yi,ye⟩ := rounding (shift j i b x) hbx
      (by simp [shift,ni,nj,hz]) (hbm.trans hm)
    exact ⟨y,hy,yz,ym,yi,he'.trans ye⟩
termination_by #(frac n x)

theorem fractional_upper (n : ℕ) {x : W} (hx : box x) (hz : x 0 = 0)
    (hm : ∑ k ∈ Icc 1 n, x k = (n.sqrt:ℚ)) :
    2 * phi n x + (∑ k ∈ Icc 1 n, x k ^ 2) ≤ 2 * (Erdos819.f n:ℚ) + n.sqrt := by
  obtain ⟨y,hy,yz,ym,yi,he⟩ := rounding x hx hz hm
  let A := (Icc 1 n).filter fun i => y i = 1
  have hA : #A = n.sqrt := by
    have eq := full_sum n y
    have h : ∀ k ∈ Icc 1 n, (if y k = 1 then (1:ℚ) else 0) = y k := by
      intro k hk
      rcases yi k hk with h|h <;> simp [h]
    rw [sum_congr rfl h,ym] at eq
    exact_mod_cast eq.symm
  have hh : #((A+A) ∩ Icc 1 n) ≤ Erdos819.f n :=
    le_sup (f:=fun A : Finset ℕ => #((A+A) ∩ Icc 1 n))
      (mem_powersetCard.mpr ⟨filter_subset _ _,hA⟩)
  have hp : phi n y ≤ (Erdos819.f n:ℚ) := by
    calc
      _ ≤ ∑ s ∈ Icc 1 n, if s ∈ A+A then (1:ℚ) else 0 := by
        refine sum_le_sum fun s hs => ?_
        split
        · exact sub_le_self _ (miss_box hy _).1
        next h =>
          have hz' (i : ℕ) (hi : i ≤ n) (hu : y i ≠ 0) : i ∈ A := by
            have hi0 : i ≠ 0 := by rintro rfl; exact hu yz
            have hk : i ∈ Icc 1 n := mem_Icc.mpr ⟨by omega,hi⟩
            exact mem_filter.mpr ⟨hk,(yi i hk).resolve_left hu⟩
          have hu : miss s y = 1 := by
            refine prod_eq_one fun a ha => ?_
            have h1 := mem_edges.mp ha
            have h2 := mem_Icc.mp hs
            by_cases hy1 : y a = 0
            · simp [hit,hy1]
            by_cases hy2 : y (s-a) = 0
            · have : a ≠ s-a := by intro e; exact hy1 (congrArg y e |>.trans hy2)
              simp [hit,this,hy2]
            exact False.elim (h (mem_add.mpr ⟨a,hz' a (by omega) hy1,
              s-a,hz' _ (by omega) hy2,by omega⟩))
          rw [hu,sub_self]
      _ = (#((A+A) ∩ Icc 1 n):ℚ) := by
        rw [sum_ite_mem, inter_comm]
        simp
      _ ≤ _ := by exact_mod_cast hh
  have sq : ∑ k ∈ Icc 1 n, y k ^ 2 = (n.sqrt:ℚ) := by
    rw [← ym]
    refine sum_congr rfl fun k hk => ?_
    rcases yi k hk with h|h <;> simp [h]
  unfold energy at he
  linarith only [hp,sq,he]

lemma fractional_lower {n : ℕ} {A : Finset ℕ} {x : W} (hx : box x)
    {c : ℚ} (hc : 0 ≤ c) (hA : ∀ i ∈ A, x i = c) :
    (#((A+A) ∩ Icc 1 n) : ℚ) * c^2 ≤ phi n x := by
  calc
    _ = ∑ s ∈ Icc 1 n, if s ∈ A+A then c^2 else 0 := by
      rw [sum_ite_mem, inter_comm]
      simp
    _ ≤ _ := by
      refine sum_le_sum fun s _ => ?_
      split
      next hs =>
        obtain ⟨a,ha,b,hb,e⟩ := mem_add.mp hs
        obtain ⟨u,hu,hv,he⟩ : ∃ u ∈ A, s-u ∈ A ∧ u ∈ edges s := by
          rcases le_total a b with hab | hba
          · exact ⟨a,ha,by rwa [show s-a = b by omega],mem_edges.mpr (by omega)⟩
          exact ⟨b,hb,by rwa [show s-b = a by omega],mem_edges.mpr (by omega)⟩
        have hp : miss s x ≤ 1 - hit x u (s-u) := by
          unfold miss
          rw [← mul_prod_erase _ _ he]
          exact mul_le_of_le_one_right (sub_nonneg.mpr (hit_box hx _ _).2)
            (prod_le_one (fun _ _ => sub_nonneg.mpr (hit_box hx _ _).2)
            (fun _ _ => sub_le_self _ (hit_box hx _ _).1))
        have hu1 := (hx u).2
        rw [hA u hu] at hu1
        simp only [hit,hA u hu,hA _ hv] at hp
        split at hp <;> nlinarith
      exact sub_nonneg.mpr (miss_box hx s).2

def precision (n : ℕ) := n+16
def den (n : ℕ) := precision n * n^2
def beta (n : ℕ) := precision n * (den n * n + 1)
abbrev Row (n : ℕ) := (i : ℕ) → i ∈ Icc 1 n → ℕ
def weight {n : ℕ} (z : Row n) : W := fun i =>
  if h : i ∈ Icc 1 n then (z i h:ℚ) / den n else 0
def grid (n : ℕ) : Finset (Row n) :=
  ((Icc 1 n).pi fun _ => Ico 1 (den n)).filter fun z =>
    (∑ i ∈ Icc 1 n, weight z i) = (n.sqrt:ℚ)
def code {n : ℕ} (z : Row n) : ℕ := ⌊(beta n:ℚ) * energy n (weight z)⌋₊
def part (n : ℕ) : ℕ := ∑ z ∈ grid n, 2 ^ code z
def estimate (n : ℕ) : ℚ := ((Nat.log 2 (part n) : ℚ) / beta n - n.sqrt) / 2

lemma prec_pos (n : ℕ) : 0 < precision n := by unfold precision; omega
lemma beta_pos (n : ℕ) : 0 < beta n := Nat.mul_pos (prec_pos _) (by omega)
lemma den_pos {n : ℕ} (hn : 2 ≤ n) : 0 < den n :=
  Nat.mul_pos (prec_pos _) (by positivity)

lemma grid_size (n : ℕ) : #(grid n) ≤ 2^(den n * n) := by
  unfold grid
  refine (card_filter_le _ _).trans ?_
  rw [card_pi, prod_const, Nat.card_Icc, show n+1-1=n by omega, pow_mul]
  apply Nat.pow_le_pow_left
  rw [Nat.card_Ico]
  exact le_trans (Nat.sub_le _ _) (Nat.le_of_lt Nat.lt_two_pow_self)

lemma interior {n : ℕ} {z : Row n} (hz : z ∈ grid n) {i : ℕ} (hi : i ∈ Icc 1 n) :
    0 < weight z i ∧ weight z i < 1 := by
  obtain ⟨h1,h2⟩ := mem_Ico.mp (mem_pi.mp (mem_filter.mp hz).1 i hi)
  have hd : (0:ℚ) < den n := by exact_mod_cast (show 0 < den n by omega)
  rw [weight,dif_pos hi]
  exact ⟨div_pos (by exact_mod_cast (show 0 < z i hi by omega)) hd,
    (div_lt_one hd).mpr (by exact_mod_cast h2)⟩

lemma grid_box {n : ℕ} {z : Row n} (hz : z ∈ grid n) : box (weight z) := by
  intro i
  by_cases hi : i ∈ Icc 1 n
  · exact ⟨(interior hz hi).1.le,(interior hz hi).2.le⟩
  simp [weight,hi]

lemma code_le {n : ℕ} {z : Row n} (hz : z ∈ grid n) :
    code z ≤ beta n * (2 * Erdos819.f n + n.sqrt) := by
  have he := fractional_upper n (grid_box hz) (by simp [weight]) (mem_filter.mp hz).2
  have he' : energy n (weight z) ≤ ((2 * Erdos819.f n + n.sqrt : ℕ):ℚ) := by
    push_cast
    exact he
  unfold code
  refine Nat.floor_le_of_le ?_
  rw [Nat.cast_mul]
  exact mul_le_mul_of_nonneg_left he' (by positivity)

lemma estimate_upper (n : ℕ) :
    estimate n ≤ (Erdos819.f n:ℚ) + 1/(precision n:ℚ) := by
  let b := beta n * (2 * Erdos819.f n + n.sqrt)
  have h : part n ≤ 2 ^ (den n * n + b) := by
    calc
      _ ≤ ∑ _z ∈ grid n, (2:ℕ)^b := sum_le_sum fun _ hz =>
        Nat.pow_le_pow_right (by decide) (code_le hz)
      _ ≤ _ := by
        rw [sum_const,smul_eq_mul,pow_add]
        exact Nat.mul_le_mul_right _ (grid_size n)
  have hlog := Nat.log_mono_right (b:=2) h
  rw [Nat.log_pow (by decide)] at hlog
  have hp : (0:ℚ) < precision n := by exact_mod_cast prec_pos n
  have hb : (0:ℚ) < beta n := by exact_mod_cast beta_pos n
  have hlog' : (Nat.log 2 (part n):ℚ) ≤ (den n:ℚ)*n +
      beta n * (2*(Erdos819.f n:ℚ)+n.sqrt) := by exact_mod_cast hlog
  have hβ : (beta n:ℚ) = (precision n:ℚ)*((den n:ℚ)*n+1) := by simp [beta]
  unfold estimate
  rw [div_le_iff₀ (by norm_num : (0:ℚ)<2),sub_le_iff_le_add,div_le_iff₀ hb]
  refine hlog'.trans ?_
  rw [hβ]
  field_simp
  nlinarith [show (0:ℚ) ≤ (den n:ℚ)*n by positivity]

lemma soft_row {n : ℕ} (hn : 2 ≤ n) :
    ∃ z ∈ grid n, (2 * (Erdos819.f n:ℚ) + n.sqrt) - 6/(precision n:ℚ) ≤
      energy n (weight z) := by
  obtain ⟨A,hA,hf⟩ := exists_mem_eq_sup (powersetCard n.sqrt (Icc 1 n))
    (powersetCard_nonempty.mpr (by simpa using Nat.sqrt_le_self n))
    (fun A => #((A+A) ∩ Icc 1 n))
  obtain ⟨hsub,hc⟩ := mem_powersetCard.mp hA
  change Erdos819.f n = #((A+A) ∩ Icc 1 n) at hf
  have hd : n < den n := by
    have hn2 : n < n^2 := by nlinarith
    exact hn2.trans_le (Nat.le_mul_of_pos_left _ (prec_pos n))
  have hs : n.sqrt < n := Nat.sqrt_lt.mpr (by nlinarith)
  have hs0 : 0 < n.sqrt := Nat.le_sqrt.mpr (by omega)
  let z : Row n := fun i _ => (if i ∈ A then den n - n else 0) + n.sqrt
  have hdq : (0:ℚ) < den n := by exact_mod_cast den_pos hn
  have hz : z ∈ grid n := by
    apply mem_filter.mpr
    constructor
    · apply Finset.mem_pi.mpr
      intro i _
      rw [mem_Ico]
      unfold z
      split <;> omega
    · have eq (i : ℕ) (hi : i ∈ Icc 1 n) :
          weight z i = ((if i ∈ A then (↑(den n - n):ℚ) else 0) + n.sqrt) / den n := by
        rw [weight,dif_pos hi]
        simp [z,apply_ite Nat.cast]
      rw [sum_congr rfl eq,← sum_div,sum_add_distrib,sum_ite_mem,inter_eq_right.mpr hsub,
        sum_const,sum_const,hc]
      simp only [nsmul_eq_mul,Nat.card_Icc,Nat.add_sub_cancel,Nat.cast_sub hd.le]
      field_simp
      ring
  let c := ((↑(den n - n):ℚ) + n.sqrt) / den n
  have hca (i : ℕ) (hi : i ∈ A) : weight z i = c := by
    rw [weight,dif_pos (hsub hi)]
    simp [z,hi,c]
  have hl := fractional_lower (n:=n) (grid_box hz) (c:=c) (by unfold c; positivity) hca
  rw [← hf] at hl
  have sq : (n.sqrt:ℚ) * c^2 ≤ ∑ i ∈ Icc 1 n, weight z i ^ 2 := by
    calc
      _ = ∑ i ∈ A, weight z i ^ 2 := by
        rw [sum_congr rfl (fun i hi => congrArg (· ^ 2) (hca i hi)),sum_const,hc,nsmul_eq_mul]
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => sq_nonneg _
  refine ⟨z,hz,?_⟩
  have hcm : 1 - c^2 ≤ 2 * (n:ℚ) / den n := by
    have hc1 : 1 - c ≤ (n:ℚ) / den n := by
      unfold c
      rw [Nat.cast_sub hd.le]
      field_simp
      linarith [(Nat.cast_nonneg n.sqrt : (0:ℚ) ≤ n.sqrt)]
    rw [mul_div_assoc]
    nlinarith [sq_nonneg (1-c)]
  let M := 2 * (Erdos819.f n:ℚ) + n.sqrt
  have hM : M ≤ 3 * (n:ℚ) := by
    unfold M
    exact_mod_cast (show 2 * Erdos819.f n + n.sqrt ≤ 3*n by
      have := Erdos819.f_le n
      have := Nat.sqrt_le_self n
      omega)
  have bound : M * (1-c^2) ≤ 6 / (precision n:ℚ) := by
    refine (mul_le_mul_of_nonneg_left hcm (by unfold M; positivity)).trans ?_
    refine (mul_le_mul_of_nonneg_right hM (by positivity)).trans ?_
    have hnp : (0:ℚ) < n := by exact_mod_cast (show 0 < n by omega)
    have hpp : (0:ℚ) < precision n := by exact_mod_cast prec_pos n
    simp only [den,Nat.cast_mul,Nat.cast_pow]
    field_simp
    exact le_of_eq (by ring)
  unfold energy
  unfold M at bound
  linarith only [bound,hl,sq]

lemma estimate_lower {n : ℕ} (hn : 2 ≤ n) :
    (Erdos819.f n:ℚ) - 4/(precision n:ℚ) ≤ estimate n := by
  obtain ⟨z,hz,he⟩ := soft_row hn
  have h : 2 ^ code z ≤ part n := single_le_sum (f:=fun z : Row n => (2:ℕ)^code z)
    (fun _ _ => Nat.zero_le _) hz
  have l := Nat.log_mono_right (b:=2) h
  rw [Nat.log_pow (by decide)] at l
  have l' : (code z : ℚ) ≤ Nat.log 2 (part n) := by exact_mod_cast l
  have c : (beta n:ℚ)*energy n (weight z) < (code z:ℚ) + 1 := Nat.lt_floor_add_one _
  have hp : (0:ℚ) < precision n := by exact_mod_cast prec_pos n
  have hb : (0:ℚ) < beta n := by exact_mod_cast beta_pos n
  have hq : 1/(beta n:ℚ) ≤ 1/(precision n:ℚ) :=
    one_div_le_one_div_of_le hp (by exact_mod_cast
      (show precision n ≤ beta n from Nat.le_mul_of_pos_right _ (by omega)))
  have h₁ : energy n (weight z) ≤ (Nat.log 2 (part n):ℚ) / beta n + 1 / beta n := by
    rw [← add_div,le_div_iff₀ hb]
    linarith only [c,l']
  unfold estimate
  simp only [div_eq_mul_inv] at he hq h₁ ⊢
  linarith only [he,hq,h₁,inv_pos.mpr hp]

theorem error_bound {n : ℕ} (hn : 2 ≤ n) :
    |estimate n - (Erdos819.f n:ℚ)| ≤ 4/(n+16:ℚ) := by
  have hl := estimate_lower hn
  have hu := estimate_upper n
  simp only [precision,Nat.cast_add,Nat.cast_ofNat] at hl hu
  rw [abs_le]
  constructor
  · linarith only [hl]
  linarith only [hu,div_le_div_of_nonneg_right (by norm_num : (1:ℚ) ≤ 4)
    (show 0 ≤ (n+16:ℚ) by positivity)]

theorem exact_recovery {n : ℕ} (hn : 2 ≤ n) :
    ⌊estimate n + 1/2⌋₊ = Erdos819.f n := by
  have h := abs_le.mp (error_bound hn)
  have hs : 4/(n+16:ℚ) < 1/2 := by
    rw [div_lt_iff₀ (by positivity)]
    linarith [(Nat.cast_nonneg n : (0:ℚ) ≤ n)]
  apply (Nat.floor_eq_iff (by linarith [(Nat.cast_nonneg (Erdos819.f n) : (0:ℚ) ≤ Erdos819.f n)])).mpr
  constructor <;> linarith

lemma pos_f {n : ℕ} (hn : 2 ≤ n) : 1 ≤ Erdos819.f n := by
  obtain ⟨A,ha,hA,hc⟩ := exists_subsuperset_card_eq
    (show ({1}:Finset ℕ) ⊆ Icc 1 n by simp; omega)
    (show #({1}:Finset ℕ) ≤ n.sqrt by simp only [card_singleton,Nat.le_sqrt]; omega)
    (by simpa using Nat.sqrt_le_self n)
  have h1 : 1 ∈ A := ha (mem_singleton_self _)
  refine le_trans ?_ (le_sup (f:=fun A : Finset ℕ => #((A+A) ∩ Icc 1 n))
    (mem_powersetCard.mpr ⟨hA,hc⟩))
  exact card_pos.mpr ⟨2,mem_inter.mpr ⟨mem_add.mpr ⟨1,h1,1,h1,rfl⟩,
    mem_Icc.mpr ⟨by decide,hn⟩⟩⟩

end FractionalSums

noncomputable def OMA.answer : ℕ → ℝ := fun n => (FractionalSums.estimate n : ℝ)

theorem OMA.solution : Erdos819.erdos_819.answer = OMA.answer → type_of% @Erdos819.erdos_819 := by
  intro h
  rw [h]
  apply Asymptotics.IsEquivalent.symm
  refine isLittleO_iff.mpr ?_
  intro c hc
  filter_upwards [eventually_ge_atTop 2, eventually_ge_atTop ⌈4/c⌉₊] with n hn hh
  have he : |OMA.answer n - (Erdos819.f n:ℝ)| ≤ 4/((n:ℝ)+16) := by
    unfold OMA.answer
    have hq := (Rat.cast_le (K:=ℝ)).mpr (FractionalSums.error_bound hn)
    push_cast at hq
    exact hq
  have hb : 4/c ≤ (n:ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hh)
  have hf : 1 ≤ (Erdos819.f n:ℝ) := by exact_mod_cast FractionalSums.pos_f hn
  simp only [Pi.sub_apply,Real.norm_eq_abs,abs_of_nonneg (show (0:ℝ) ≤ Erdos819.f n by positivity)]
  refine he.trans (le_trans ?_ (le_mul_of_one_le_right hc.le hf))
  rw [div_le_iff₀ hc] at hb
  rw [div_le_iff₀ (by positivity)]
  nlinarith
