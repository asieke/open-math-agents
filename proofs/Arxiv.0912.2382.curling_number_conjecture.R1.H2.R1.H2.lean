import OMAReductions.R_Arxiv_0912_2382_curling_number_conjecture_R1_H2_R1

/-!
# Bounded lookback at powers of exponent at least four

We separate two arguments. The one for the initial occurrence of 2 is a
descent on minimal witnessing periods. The one controlling a return to 2
uses unboundedness of the promoted curling sequences, a theorem of van de
Bult, Gijswijt, Linderman, Sloane and Wilks, *A Slow-Growing Sequence
Defined by an Unusual Recurrence*, JIS 10 (2007), Article 07.1.2.
https://cs.uwaterloo.ca/journals/JIS/VOL10/Sloane/sloane55.pdf

We prove the latter here by passing to every (m+1)-st gap between m's.
-/

namespace CurlingGaps

/-- Period h throughout the gaps (a, b]. -/
def Pattern (g : ℕ → ℕ) (a b h : ℕ) : Prop :=
  ∀ i, a < i → i + h ≤ b → g i = g (i+h)

/-- Two rules characterizing the lengths between consecutive minima.
The first forbids complete powers. The second records a forced extension
at the length of a shorter gap. Gap indices start at one. -/
structure Rules (b : ℕ) (g : ℕ → ℕ) : Prop where
  forbid : ∀ a h : ℕ, 0 < h → ¬Pattern g a (a+b*h) h
  force : ∀ i j : ℕ, 0 < i → 0 < j → g j < g i →
    ∃ a h : ℕ, 0 < h ∧ i = a+b*h ∧ Pattern g a (i-1) h ∧ g j ≤ g (i-h)

section Abstract
variable {g : ℕ → ℕ} {b : ℕ} (hb : 3 ≤ b) (R : Rules b g)
include hb R

lemma minimum (i : ℕ) (hi : 0 < i) : g 1 ≤ g i := by
  by_contra! hh
  obtain ⟨a,h,hh',he,_⟩ := R.force 1 i (by omega) hi hh
  nlinarith

lemma stagger (i : ℕ) (hi : 0 < i) : g 1 < g i ↔ b ∣ i := by
  induction i using Nat.strong_induction_on with
  | h i ih =>
  have low (j : ℕ) (p : 0 < j) (l : j < i) (nd : ¬ b ∣ j) : g j = g 1 :=
    le_antisymm (not_lt.mp fun h => nd ((ih j l p).mp h)) (minimum hb R j p)
  constructor
  · intro high
    obtain ⟨a,h,hp,eq,pat,_⟩ := R.force i 1 hi (by omega) high
    have room : 3*h ≤ b*h := Nat.mul_le_mul_right _ hb
    have step (j : ℕ) (p : a < j) (l : j+h < i) : b ∣ j ↔ b ∣ j+h := by
      rw [← ih j (by omega) (by omega), ← ih (j+h) l (by omega), pat j p (by omega)]
    by_contra hn
    have na : ¬ b ∣ a := by
      intro ha
      exact hn (eq.symm ▸ dvd_add ha (dvd_mul_right b h))
    have ha : 0 < a := Nat.pos_of_ne_zero fun he => na (he.symm ▸ dvd_zero _)
    have dh : b ∣ h := by
      -- A multiple in the first b−1 positions after a has a partner at distance h.
      have div := Nat.mod_add_div a b
      have rem := Nat.mod_lt a (show 0 < b by omega)
      have pos : 0 < a % b := Nat.pos_of_ne_zero fun he => na (Nat.dvd_of_mod_eq_zero he)
      let j := b * (a / b + 1)
      have je : j = b * (a/b) + b := by simp [j, mul_add]
      have jd : b ∣ j := dvd_mul_right _ _
      rcases lt_or_ge (j+h) i with l|l
      · have hd := (step j (by omega) l).mp jd
        exact (Nat.dvd_add_iff_right jd).mpr hd
      have left : a < j-h := by omega
      have hj : j-h+h = j := by omega
      have cap := Nat.le_mul_of_pos_right b hp
      have dj := (step (j-h) left (by omega)).mpr (by rwa [hj])
      exact (Nat.dvd_add_iff_right dj).mpr (by rwa [hj])
    have na' : ¬ b ∣ a+h := fun he => na ((Nat.dvd_add_iff_left dh).mpr he)
    apply R.forbid (a-1) h hp
    intro j pj lj
    by_cases ej : a = j
    · subst j
      exact (low a ha (by omega) na).trans (low _ (by omega) (by omega) na').symm
    exact pat j (by omega) (by omega)
  · intro dv
    by_contra! hl
    have le : b ≤ i := Nat.le_of_dvd hi dv
    apply R.forbid (i-b) 1 (by omega)
    intro j pj lj
    have between (u : ℕ) (cu : i-b < u) (du : u ≤ i) : g u = g 1 := by
      rcases du.eq_or_lt with rfl|lt
      · exact le_antisymm hl (minimum hb R _ hi)
      refine low u (by omega) lt fun d => ?_
      have dl := Nat.le_of_dvd (Nat.sub_pos_of_lt lt) (Nat.dvd_sub dv d)
      omega
    rw [between j pj (by omega), between (j+1) (by omega) (by omega)]

lemma decimate : Rules b (fun i => g (b*i)) := by
  constructor
  · intro a h hp p
    apply R.forbid (b*a) (b*h) (by positivity)
    intro j pj lj
    by_cases jd : b ∣ j
    · obtain ⟨u,rfl⟩ := jd
      have up := (Nat.mul_lt_mul_left (by omega : 0 < b)).mp pj
      have ux : u+h ≤ a+b*h := by
        refine Nat.le_of_mul_le_mul_left ?_ (by omega : 0 < b)
        simpa only [Nat.mul_add] using lj
      simpa only [Nat.mul_add] using p u up ux
    have jd' : ¬b ∣ j+b*h := fun he => jd ((Nat.dvd_add_iff_left (dvd_mul_right b h)).mpr he)
    have val (i : ℕ) (pp : 0 < i) (nd : ¬b ∣ i) : g i = g 1 :=
      le_antisymm (not_lt.mp (fun l => nd ((stagger hb R i pp).mp l))) (minimum hb R i pp)
    rw [val j (by omega) jd, val (j+b*h) (by omega) jd']
  · intro i j pi pj lt
    obtain ⟨a,h,hp,eq,p,ge⟩ := R.force (b*i) (b*j) (by positivity) (by positivity) lt
    have room : 3*h ≤ b*h := Nat.mul_le_mul_right _ hb
    have d := (stagger hb R (b*i-h) (by omega)).mp
      (lt_of_lt_of_le ((stagger hb R _ (by positivity)).mpr (dvd_mul_right b j)) ge)
    have dh : b ∣ h := by
      have e : b*i = b*i-h+h := by omega
      exact (Nat.dvd_add_iff_right d).mpr (e ▸ dvd_mul_right b i)
    obtain ⟨t,rfl⟩ := dh
    have da : b ∣ a := (Nat.dvd_add_iff_left (dvd_mul_right b (b*t))).mpr (eq ▸ dvd_mul_right b i)
    obtain ⟨s,rfl⟩ := da
    refine ⟨s,t,Nat.pos_of_mul_pos_left hp,?_,?_,?_⟩
    · apply Nat.eq_of_mul_eq_mul_left (by omega : 0 < b)
      rwa [Nat.mul_add]
    · intro u pu lu
      have x := Nat.mul_lt_mul_of_pos_left (by omega : u+t < i) (by omega : 0 < b)
      simp only [Nat.mul_add] at x ⊢
      exact p (b*u) (Nat.mul_lt_mul_of_pos_left pu (by omega)) (by omega)
    · simpa only [Nat.mul_sub] using ge

lemma arbitrarily_long (n : ℕ) : ∃ i, 0 < i ∧ g 1 + n ≤ g i := by
  induction n generalizing g with
  | zero => exact ⟨1, by omega, by omega⟩
  | succ n ih =>
    obtain ⟨i,hi,hg⟩ := ih (decimate hb R)
    have h := (stagger hb R b (by omega)).mpr (dvd_refl b)
    simp only [mul_one] at hg
    exact ⟨b*i,by positivity,by omega⟩

end Abstract

end CurlingGaps

/- # Periods, shifts, and uniqueness of promoted prefixes -/

namespace CurlingGaps

def shift (w : ℕ → ℤ) (a i : ℕ) : ℤ := w (a+i)

/-- The segment of length rp ending just before n has period p. -/
structure Rep (w : ℕ → ℤ) (n r p : ℕ) : Prop where
  pos : 0 < p
  room : r*p ≤ n
  step : ∀ i, n-r*p ≤ i → i+p < n → w i = w (i+p)

def Sound (w : ℕ → ℤ) (n : ℕ) : Prop := ∀ r p, Rep w n r p → (r : ℤ) ≤ w n

/-- At this position, promotion to m is allowed, and there is a uniform
upper bound M. All larger outputs require actual witnesses. -/
structure At (w : ℕ → ℤ) (m M n : ℕ) : Prop where
  lo : (m : ℤ) ≤ w n
  hi : w n ≤ (M : ℤ)
  sound : Sound w n
  witness : (m : ℤ) < w n → ∃ r p : ℕ, w n = (r : ℤ) ∧ Rep w n r p

variable {u w : ℕ → ℤ} {m M n r p a b : ℕ}

lemma Rep.weaken (h : Rep w n r p) (hb : b ≤ r) : Rep w n b p := by
  have le := Nat.mul_le_mul_right p hb
  exact ⟨h.pos, le.trans h.room, fun i il ir => h.step i (by omega) ir⟩

lemma Rep.transmit (h : Rep w n r p) (eq : ∀ i, n-r*p ≤ i → i < n → w i = u i) :
    Rep u n r p := by
  refine ⟨h.pos,h.room,?_⟩
  intro i il ir
  rw [← eq i il (by omega), ← eq (i+p) (by omega) ir, h.step i il ir]

lemma Rep.unshift (h : Rep (shift w a) n r p) : Rep w (a+n) r p := by
  have size := h.room
  refine ⟨h.pos,by omega,?_⟩
  intro i il ir
  have hh := h.step (i-a) (by omega) (by omega)
  unfold shift at hh
  rwa [show a+(i-a)=i by omega,show a+(i-a+p)=i+p by omega] at hh

lemma Rep.shift' (h : Rep w (a+n) r p) (hn : r*p ≤ n) : Rep (shift w a) n r p := by
  refine ⟨h.pos,hn,?_⟩
  intro i il ir
  unfold shift
  rw [← Nat.add_assoc]
  exact h.step _ (by omega) (by omega)

lemma Sound.shift' (h : Sound w (a+n)) : Sound (shift w a) n :=
  fun _ _ hh => h _ _ hh.unshift

/-- Every generated symbol in a power is at least its exponent minus one,
by periodicity and the previous copies at a phase of the last block. -/
lemma Rep.inside (h : Rep w n (r+1) p) (i : ℕ) (il : n-(r+1)*p ≤ i) (ir : i < n)
    (snd : ∀ j, i ≤ j → j < n → Sound w j) : (r : ℤ) ≤ w i := by
  have hp := h.pos
  have room := h.room
  rw [Nat.succ_mul] at room il
  by_cases stop : n ≤ i+p
  · apply snd i le_rfl ir r p
    refine ⟨hp, by omega,?_⟩
    intro j jl jr
    apply h.step j _ (by omega)
    rw [Nat.succ_mul]
    omega
  rw [h.step i (by rw [Nat.succ_mul]; omega) (by omega)]
  exact Rep.inside h (i+p) (by rw [Nat.succ_mul]; omega) (by omega)
    fun j jl jr => snd _ (by omega) jr
termination_by n-i
decreasing_by omega

/-- No large witness can straddle a previously generated minimum. -/
lemma Rep.after_low (h : Rep w n r p) (hi : a < n) (low : w a ≤ (m : ℤ))
    (big : m+2 ≤ r) (snd : ∀ j, a ≤ j → j < n → Sound w j) : a+r*p < n := by
  have room := h.room
  by_contra! bad
  obtain _|r := r
  · omega
  have := h.inside a (by omega) hi snd
  omega

lemma At.after_low (h : At w m M (a+1+n)) (low : w a ≤ (m : ℤ))
    (gt : (m : ℤ) < w (a+1+n)) (snd : ∀ j, a ≤ j → j < a+1+n → Sound w j) :
    At (shift w (a+1)) (m+1) M n := by
  refine ⟨by unfold shift; omega,h.hi,h.sound.shift',?_⟩
  intro high
  unfold shift at high
  obtain ⟨r,p,eq,hh⟩ := h.witness gt
  have bd := hh.after_low (by omega : a < a+1+n) low (by omega) snd
  exact ⟨r,p,eq,hh.shift' (by omega)⟩

lemma At.transport (h : At w m M n) (e : ∀ i, i ≤ n → w i = u i) : At u m M n := by
  have en := e n le_rfl
  refine ⟨en ▸ h.lo,en ▸ h.hi,?_,?_⟩
  · intro r p hr
    rw [← en]
    exact h.sound _ _ (hr.transmit fun i _ il => (e i il.le).symm)
  · intro high
    obtain ⟨r,p,eq,hr⟩ := h.witness (by omega)
    exact ⟨r,p,en.symm.trans eq,hr.transmit fun i _ il => e i il.le⟩

lemma At.compare (h : At w m M n) (h' : At u m M n)
    (e : ∀ i < n, w i = u i) : w n ≤ u n := by
  rcases le_or_gt (w n) m with l|l
  · exact l.trans h'.lo
  obtain ⟨r,p,eq,hr⟩ := h.witness l
  exact eq.trans_le (h'.sound _ _ (hr.transmit fun i _ il => e i il))

lemma agree (hw : ∀ i ≤ n, At w m M i) (hu : ∀ i ≤ n, At u m M i) : w n = u n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have eq (i : ℕ) (il : i < n) := ih i il (fun j l => hw j (by omega))
      (fun j l => hu j (by omega))
    exact le_antisymm ((hw n le_rfl).compare (hu n le_rfl) eq)
      ((hu n le_rfl).compare (hw n le_rfl) fun i il => (eq i il).symm)

/-- Arbitrarily long bounded promoted prefixes give a single infinite one. -/
lemma compact (h : ∀ n, ∃ w, ∀ i ≤ n, At w m M i) : ∃ w, ∀ i, At w m M i := by
  choose W hw using h
  refine ⟨fun i => W i i, fun n => (hw n n le_rfl).transport ?_⟩
  intro i il
  exact agree (fun j l => hw n j (by omega)) (hw i)

end CurlingGaps

/- # Numbering the gaps in a promoted sequence -/

namespace CurlingGaps

variable {w : ℕ → ℤ} {m M : ℕ}

structure Marks (w : ℕ → ℤ) (m M : ℕ) where
  run : ∀ i, At w m M i
  t : ℕ → ℕ
  zero : t 0 = 0
  mono : StrictMono t
  val : ∀ i, w (t i) = (m : ℤ)
  skip : ∀ i x, t i < x → x < t (i+1) → (m : ℤ) < w x

lemma first (h : At w m M 0) : w 0 = (m : ℤ) := by
  apply le_antisymm _ h.lo
  by_contra! l
  obtain ⟨r,p,e,hr⟩ := h.witness l
  have := Nat.mul_pos (show 0 < r by omega) hr.pos
  have := hr.room
  omega

lemma marks_of_return (h : ∀ i, At w m M i) (ret : ∀ a, ∃ j, a < j ∧ w j = m) :
    Nonempty (Marks w m M) := by
  let nxt (a : ℕ) := Nat.find (ret a)
  let t (i : ℕ) := nxt^[i] 0
  have adv (i : ℕ) : t (i+1) = nxt (t i) := Function.iterate_succ_apply' nxt i 0
  have spec (i : ℕ) : t i < t (i+1) ∧ w (t (i+1)) = m := by
    rw [adv]
    exact Nat.find_spec (ret (t i))
  refine ⟨⟨h,t,rfl,strictMono_nat_of_lt_succ fun i => (spec i).1,?_,?_⟩⟩
  · rintro (_|i)
    · exact first (h 0)
    · exact (spec i).2
  · intro i x lo hi
    rw [adv] at hi
    by_contra! bad
    exact Nat.find_min (ret (t i)) hi ⟨lo,le_antisymm bad (h x).lo⟩

namespace Marks

variable (P : Marks w m M)

def gap (i : ℕ) := P.t i - (P.t (i-1)+1)

lemma ends (i : ℕ) (hi : 0 < i) : P.t i = P.t (i-1)+1+P.gap i := by
  have h := P.mono (show i-1 < i by omega)
  unfold gap
  omega

lemma ends_succ (i : ℕ) : P.t (i+1) = P.t i+1+P.gap (i+1) :=
  P.ends (i+1) (by omega)

lemma within {i x : ℕ} (hi : 0 < i) (hx : x < P.gap i) :
    At (shift w (P.t (i-1)+1)) (m+1) M x := by
  refine (P.run _).after_low (P.val _).le (P.skip (i-1) _ (by omega) ?_)
    fun j _ _ => (P.run j).sound
  rw [Nat.sub_add_cancel hi]
  have := P.ends i hi
  omega

lemma same {i j x : ℕ} (hi : 0 < i) (hj : 0 < j) (hx : x < P.gap i)
    (hy : x < P.gap j) :
    w (P.t (i-1)+1+x) = w (P.t (j-1)+1+x) :=
  agree (w:=shift w (P.t (i-1)+1)) (u:=shift w (P.t (j-1)+1))
    (fun _ l => P.within hi (l.trans_lt hx)) (fun _ l => P.within hj (l.trans_lt hy))

lemma index_exists (x : ℕ) : ∃ i, x ≤ P.t i := ⟨x,P.mono.id_le x⟩

/-- The number of minimum symbols strictly before x. -/
noncomputable def c (x : ℕ) := Nat.find (P.index_exists x)

lemma ct (x : ℕ) : x ≤ P.t (P.c x) := Nat.find_spec (P.index_exists x)

lemma c_le (x i : ℕ) : P.c x ≤ i ↔ x ≤ P.t i :=
  ⟨fun h => (P.ct x).trans (P.mono.monotone h), Nat.find_min' (P.index_exists x)⟩

lemma c_mono : Monotone P.c := fun _ _ xy => (P.c_le _ _).mpr (xy.trans (P.ct _))

lemma c_t (i : ℕ) : P.c (P.t i) = i :=
  le_antisymm ((P.c_le _ _).mpr le_rfl) (P.mono.le_iff_le.mp (P.ct _))

lemma prev (x : ℕ) (hx : 0 < P.c x) : P.t (P.c x - 1) < x :=
  lt_of_not_ge fun l => (by have := (P.c_le _ _).mpr l; omega)

lemma at_of_val {x : ℕ} (e : w x = (m : ℤ)) : P.t (P.c x) = x := by
  have h := P.ct x
  by_contra bad
  have hp : 0 < P.c x := by
    by_contra! z
    rw [Nat.eq_zero_of_le_zero z,P.zero] at h bad
    omega
  have := P.skip _ x (P.prev x hp) (by rw [Nat.sub_add_cancel hp]; omega)
  omega

lemma c_step (x : ℕ) : P.c (x+1) = P.c x + if w x = m then 1 else 0 := by
  have a := P.ct x
  have b := P.c_mono (show x ≤ x+1 by omega)
  by_cases e : w x = m
  · rw [if_pos e]
    have lo := P.ct (x+1)
    have lt : P.c x < P.c (x+1) := P.mono.lt_iff_lt.mp (by rw [P.at_of_val e]; omega)
    have tl := P.mono (show P.c x < P.c x+1 by omega)
    exact le_antisymm ((P.c_le _ _).mpr (by omega)) lt
  · rw [if_neg e,add_zero]
    have ne : P.t (P.c x) ≠ x := fun he => e (he ▸ P.val (P.c x))
    exact le_antisymm ((P.c_le _ _).mpr (by omega)) b

lemma in_gap {i x : ℕ} (p : 0 < i) (l : P.t (i-1) < x) (r : x ≤ P.t i) :
    P.c x = i := by
  have := (P.c_le x i).mpr r
  have := mt (P.c_le x (i-1)).mp (not_le.mpr l)
  omega

end Marks

end CurlingGaps

/- # Projecting a repeated suffix to the gaps and back -/

namespace CurlingGaps.Marks

variable {w : ℕ → ℤ} {m M b n d : ℕ} (P : Marks w m M)

lemma count_shift (hh : Rep w n b d) :
    ∃ h, P.c n = P.c (n-b*d) + b*h ∧
      ∀ x, n-b*d ≤ x → x+d ≤ n → P.c (x+d) = P.c x + h := by
  let a := n-b*d
  let h := P.c (a+d)-P.c a
  have eq (x : ℕ) (xl : a ≤ x) (xr : x+d ≤ n) : P.c (x+d) = P.c x + h := by
    induction x, xl using Nat.le_induction with
    | base =>
      have := P.c_mono (show a ≤ a+d by omega)
      unfold h
      omega
    | succ x xl ih =>
      have old := ih (by omega)
      rw [show x+1+d=x+d+1 by omega,P.c_step (x+d),P.c_step x,hh.step x xl (by omega),old]
      omega
  refine ⟨h,?_,eq⟩
  have bd : a+b*d = n := Nat.sub_add_cancel hh.room
  have all (q : ℕ) (ql : q ≤ b) : P.c (a+q*d) = P.c a + q*h := by
    induction q with
    | zero => simp
    | succ q ih =>
      have z := Nat.mul_le_mul_right d ql
      rw [Nat.succ_mul] at z
      rw [Nat.succ_mul, ← Nat.add_assoc, eq _ (by omega) (by omega),ih (by omega),
        Nat.succ_mul, Nat.add_assoc]
  simpa only [bd] using all b le_rfl

lemma project {i L : ℕ} (hb : 2 ≤ b) (hi : 0 < i)
    (el : n = P.t (i-1)+1+L) (hl : L < P.gap i)
    (hh : Rep w n b d) (cross : L < b*d) :
    ∃ a h : ℕ, 0 < h ∧ i = a+b*h ∧ Pattern P.gap a (i-1) h ∧ L ≤ P.gap (i-h) := by
  obtain ⟨h,eq,add⟩ := P.count_shift hh
  have ends := P.ends i hi
  have cn := P.in_gap hi (by omega : P.t (i-1) < n) (by omega)
  rw [cn] at eq
  have room := hh.room
  have base := (P.c_le (n-b*d) (i-1)).mpr (by omega)
  have hp : 0 < h := by
    by_contra! he
    rw [Nat.eq_zero_of_le_zero he, Nat.mul_zero] at eq
    omega
  have space : 2*h ≤ b*h := Nat.mul_le_mul_right h hb
  have big : d ≤ b*d := Nat.le_mul_of_pos_left _ (by omega)
  have endEq := add (n-d) (by omega) (by omega)
  rw [Nat.sub_add_cancel (by omega : d ≤ n),cn] at endEq
  have step (k : ℕ) (kl : P.c (n-b*d) ≤ k) (kr : k+h < i) :
      P.t (k+h) = P.t k + d := by
    have left := (P.c_le _ _).mp kl
    have right := lt_of_not_ge (mt (P.c_le (n-d) k).mpr (by omega))
    have z := add (P.t k) left (by omega)
    rw [P.c_t] at z
    have e : w (P.t k + d) = m := (hh.step _ left (by omega)).symm.trans (P.val _)
    rw [← z]
    exact P.at_of_val e
  refine ⟨_,h,hp,eq,?_,?_⟩
  · intro j jl jr
    have s := step (j-1) (by omega) (by omega)
    have t := step j jl.le (by omega)
    unfold gap
    rw [show j+h-1=j-1+h by omega,s,t]
    omega
  · have s := step (i-h-1) (by omega) (by omega)
    rw [show i-h-1+h=i-1 by omega] at s
    have l := P.ct (n-d)
    rw [show P.c (n-d) = i-h by omega] at l
    unfold gap
    omega

lemma force (hm : 2 ≤ m) {i j : ℕ} (hi : 0 < i) (hj : 0 < j) (lt : P.gap j < P.gap i) :
    ∃ a h : ℕ, 0 < h ∧ i = a+(m+1)*h ∧ Pattern P.gap a (i-1) h ∧ P.gap j ≤ P.gap (i-h) := by
  let L := P.gap j
  let u := P.t (i-1)+1
  let v := P.t (j-1)+1
  have gt : (m : ℤ) < w (u+L) := by
    have := (P.within hi lt).lo
    change ((m+1 : ℕ) : ℤ) ≤ w (u+L) at this
    omega
  obtain ⟨r,d,er,hr⟩ := (P.run (u+L)).witness gt
  have hb : m+1 ≤ r := by omega
  have pow := hr.weaken hb
  refine P.project (by omega) hi rfl lt pow ?_
  by_contra! bad
  have opp : Rep (shift w v) L (m+1) d := by
    apply (pow.shift' bad).transmit
    intro x _ xl
    exact P.same hi hj (xl.trans lt) xl
  have ext := (P.run (v+L)).sound _ _ opp.unshift
  have e : v+L = P.t j := (P.ends j hj).symm
  rw [e,P.val] at ext
  omega

lemma lift_pattern {a h : ℕ} (hp : 0 < h) (hb : 2 ≤ b) (pat : Pattern P.gap a (a+b*h) h) :
    ∃ d, Rep w (P.t (a+b*h)) b d := by
  let d := P.t (a+h) - P.t a
  have big := P.mono (show a < a+h by omega)
  have dp : 0 < d := by unfold d; omega
  have step (i : ℕ) (il : a ≤ i) (ir : i+h ≤ a+b*h) : P.t (i+h) = P.t i+d := by
    induction i,il using Nat.le_induction with
    | base => unfold d; omega
    | succ i ii ih =>
      have e := pat (i+1) (by omega) ir
      rw [show i+1+h=i+h+1 by omega] at e ⊢
      rw [P.ends_succ (i+h),P.ends_succ i,ih (by omega),e]
      omega
  have mult (q : ℕ) (l : q ≤ b) : P.t (a+q*h) = P.t a+q*d := by
    induction q with
    | zero => simp
    | succ q ih =>
      have le := Nat.mul_le_mul_right h l
      rw [Nat.succ_mul] at le
      rw [Nat.succ_mul,← Nat.add_assoc,step _ (by omega) (by omega),ih (by omega),
        Nat.succ_mul, Nat.add_assoc]
  have fin := mult b le_rfl
  refine ⟨d,dp,by omega,?_⟩
  intro x xl xr
  have endLe := Nat.le_mul_of_pos_left h (show 0 < b by omega)
  have last := step (a+b*h-h) (by omega) (by omega)
  rw [Nat.sub_add_cancel (by omega : h ≤ a+b*h)] at last
  let k := P.c x
  have kh : k ≤ a+b*h-h := (P.c_le x _).mpr (by omega)
  have ka : a ≤ k := P.mono.le_iff_le.mp ((show P.t a ≤ x by omega).trans (P.ct x))
  have eq := step k ka (by omega)
  rcases (show x ≤ P.t k from P.ct x).eq_or_lt with ex|ex
  · rw [ex,← eq,P.val,P.val]
  have ak : a < k := by
    by_contra! bad
    have := P.mono.monotone bad
    omega
  have pk : 0 < k := by omega
  have prev : P.t (k-1) < x := P.prev x pk
  have sh := step (k-1) (by omega) (by omega)
  have e := pat k ak (by omega)
  let l := x-(P.t (k-1)+1)
  have small : l < P.gap k := by have := P.ends k pk; unfold l; omega
  have z := P.same pk (show 0 < k+h by omega) small (small.trans_eq e)
  rw [show k+h-1=k-1+h by omega,sh] at z
  unfold l at z
  convert z using 2 <;> omega

lemma rules (hm : 2 ≤ m) : Rules (m+1) P.gap := by
  refine ⟨?_,fun _ _ hi hj l => P.force hm hi hj l⟩
  intro a h hp pat
  obtain ⟨d,rep⟩ := P.lift_pattern hp (by omega) pat
  have := (P.run _).sound _ _ rep
  rw [P.val] at this
  omega

end CurlingGaps.Marks

/- # No promoted curling sequence is bounded -/

namespace CurlingGaps

variable {w : ℕ → ℤ} {m M : ℕ}

lemma promote_up (hm : 2 ≤ m) (h : ∀ i, At w m M i) :
    ∃ v, ∀ i, At v (m+1) M i := by
  by_cases returns : ∀ a, ∃ j, a < j ∧ w j = m
  · obtain ⟨P⟩ := marks_of_return h returns
    apply compact
    intro n
    obtain ⟨i,hi,sz⟩ := arbitrarily_long (by omega) (P.rules hm) (n+1)
    exact ⟨_,fun j jl => P.within hi (by omega)⟩
  push Not at returns
  obtain ⟨a,ha⟩ := returns
  let p := fun j => w j = (m : ℤ)
  let k := Nat.findGreatest p a
  have pk : p k := Nat.findGreatest_spec (Nat.zero_le a) (show p 0 from first (h 0))
  refine ⟨shift w (k+1),fun j => (h _).after_low (le_of_eq pk) ?_
    (fun x _ _ => (h x).sound)⟩
  by_contra! bad
  have z : p (k+1+j) := le_antisymm bad (h _).lo
  rcases le_or_gt (k+1+j) a with l|l
  · exact Nat.findGreatest_is_greatest (P:=p) (n:=a) (by change k < _; omega) l z
  exact ha _ l z

lemma unbounded (hm : 2 ≤ m) (h : ∀ i, At w m M i) : False := by
  suffices ∀ n : ℕ, ∃ v, ∀ i, At v (m+n) M i by
    obtain ⟨v,hv⟩ := this (M+1)
    have := (hv 0).lo
    have := (hv 0).hi
    omega
  intro n
  induction n with
  | zero => exact ⟨w,h⟩
  | succ n ih =>
    obtain ⟨v,hv⟩ := ih
    exact promote_up (m:=m+n) (by omega) hv

lemma width (m M : ℕ) (hm : 2 ≤ m) : ∃ n, ∀ w, ¬∀ i ≤ n, At w m M i := by
  by_contra! bad
  obtain ⟨v,hv⟩ := compact bad
  exact unbounded hm hv

end CurlingGaps

/- # Comparing two periods near the end of a repeated word -/

namespace CurlingGaps

variable {w : ℕ → ℤ} {n s r p t i : ℕ}

/-- To extend a second period t to the whole word, it suffices to check
the t-comparison on a single window of p consecutive starting positions. -/
lemma Rep.spread (a : Rep w n r p) (ht : 0 < t) (tp : t ≤ p)
    (left : n-r*p ≤ s) (right : s+p+t ≤ n)
    (test : ∀ x, s ≤ x → x < s+p → w x = w (x+t)) : Rep w n r t := by
  have pp := a.pos
  have small := Nat.mul_le_mul_left r tp
  have bound := a.room
  let rec early (x : ℕ) (xl : n-r*p ≤ x) (xr : x < s+p) : w x = w (x+t) := by
    by_cases l : s ≤ x
    · exact test _ l xr
    rw [a.step x xl (by omega),a.step (x+t) (by omega) (by omega),
      show x+t+p=x+p+t by omega]
    exact early (x+p) (by omega) (by omega)
  termination_by s+p-x
  decreasing_by omega
  refine ⟨ht,small.trans bound,?_⟩
  suffices ∀ y, n-r*p ≤ y → y+t < n → w y = w (y+t) from
    fun x xl xr => this x (by omega) xr
  intro y l r'
  induction y using Nat.strong_induction_on with
  | h y previous =>
    rcases lt_or_ge y (s+p) with l'|l'
    · exact early y l l'
    have e := a.step (y-p) (by omega) (by omega)
    have f := a.step (y-p+t) (by omega) (by omega)
    rw [show y-p+p=y by omega] at e
    rw [show y-p+t+p=y+t by omega] at f
    exact e.symm.trans ((previous _ (by omega) (by omega) (by omega)).trans f)

lemma Rep.short (a : Rep w n r p) (least : ∀ t, Rep w n r t → p ≤ t)
    (b : Rep w i s t) (tp : t < p) (left : n-r*p + 2*p ≤ i) (right : i ≤ n) :
    s*t < p+t := by
  by_contra! bad
  have he : Rep w n r t :=
    a.spread (s:=i-(p+t)) b.pos tp.le (by omega) (by omega)
      (fun x l r' => b.step x (by omega) (by omega))
  exact not_le.mpr tp (least t he)

/-- Slide a short suffix forward by one copy. -/
lemma Rep.forward (a : Rep w n r p) (b : Rep w i s t)
    (left : n-r*p+s*t ≤ i) (right : i+p ≤ n) : Rep w (i+p) s t := by
  have size := b.room
  refine ⟨b.pos, by omega,?_⟩
  intro x l h
  have u := a.step (x-p) (by omega) (by omega)
  have v := a.step (x-p+t) (by omega) (by omega)
  rw [show x-p+p=x by omega] at u
  rw [show x-p+t+p=x+t by omega] at v
  exact u.symm.trans ((b.step (x-p) (by omega) (by omega)).trans v)

/-- Slide a short suffix backward by one copy. -/
lemma Rep.backward (a : Rep w n r p) (b : Rep w (i+p) s t)
    (left : n-r*p+s*t ≤ i) (right : i+p ≤ n) : Rep w i s t := by
  refine ⟨b.pos, by omega,?_⟩
  intro x l h
  have u := a.step x (by omega) (by omega)
  have v := a.step (x+t) (by omega) (by omega)
  rw [show x+t+p=x+p+t by omega] at v
  exact u.trans ((b.step (x+p) (by omega) (by omega)).trans v.symm)

/-- An equally long witness in the penultimate block would extend to one
more copy at the corresponding position in the last block. -/
lemma Rep.grow (a : Rep w n r p) (b : Rep w i s p)
    (left : n-r*p+p ≤ i) (right : i+p ≤ n) : Rep w (i+p) (s+1) p := by
  have size := b.room
  refine ⟨b.pos,by rw [Nat.succ_mul]; omega,?_⟩
  intro x l h
  rw [Nat.succ_mul] at l
  rcases lt_or_ge (x+p) i with c|c
  · exact b.step _ (by omega) c
  exact a.step _ (by omega) (h.trans_le right)

end CurlingGaps

/- # Descent on periods when all values are at least three -/

namespace CurlingGaps

/-- The trajectory starts being generated at s. At each later position,
q is its output and g the shortest period attaining q. -/
structure Track (w : ℕ → ℤ) (q g : ℕ → ℕ) (s : ℕ) : Prop where
  out : ∀ i, s ≤ i → w i = (q i : ℤ)
  upper : ∀ i, s ≤ i → ∀ r p, Rep w i r p → r ≤ q i
  witness : ∀ i, s ≤ i → Rep w i (q i) (g i)
  least : ∀ i, s ≤ i → ∀ p, Rep w i (q i) p → g i ≤ p

namespace Track

variable {w : ℕ → ℤ} {q g : ℕ → ℕ} {s n p : ℕ} (T : Track w q g s)
include T

lemma sound {i : ℕ} (l : s ≤ i) : Sound w i := by
  intro r d e
  rw [T.out _ l]
  exact_mod_cast T.upper i l r d e

lemma before {i : ℕ} (il : s ≤ i) (hp : g (i+p) = p)
    (big : 3 ≤ q (i+p)) (le : g i ≤ p) : q i < q (i+p) := by
  have hr : s ≤ i+p := by omega
  have a := T.witness _ hr
  rw [hp] at a
  have least := T.least _ hr
  rw [hp] at least
  have room := a.room
  have triple := Nat.mul_le_mul_right p big
  have b := T.witness _ il
  rcases le.eq_or_lt with eq|lt
  · rw [eq] at b
    exact T.upper _ hr _ _ (a.grow b (by omega) le_rfl)
  have small := a.short least b lt (by omega) (by omega)
  have next := a.forward b (by omega) le_rfl
  have ub := T.upper _ hr _ _ next
  refine lt_of_le_of_ne ub ?_
  intro e
  rw [e] at next
  exact not_le.mpr lt (least _ next)

/-- Compare minimal periods at matching positions of the last two blocks.
A full-sized period in the penultimate block would force an increase. The
shorter ones transfer both ways because the common context has length 2p. -/
lemma pair {i : ℕ} (hn : s ≤ n) (hp : g n = p) (big : 4 ≤ q n)
    (il : s ≤ i) (left : n ≤ i+2*p) (right : i+p < n)
    (le : g i ≤ p) : g (i+p) = g i ∧ q i * g i < p+g i := by
  have a := T.witness n hn
  have least := T.least n hn
  rw [hp] at a least
  have room := a.room
  have quad := Nat.mul_le_mul_right p big
  have eq : q i = q (i+p) := by
    have z := a.step i (by omega) right
    rw [T.out i il,T.out (i+p) (by omega)] at z
    exact_mod_cast z
  have b := T.witness i il
  have ir : s ≤ i+p := by omega
  have lt : g i < p := by
    refine lt_of_le_of_ne le fun e => ?_
    rw [e] at b
    have h := T.upper _ ir _ _ (a.grow b (by omega) right.le)
    omega
  have small := a.short least b lt (by omega) (by omega)
  have next := a.forward b (by omega) right.le
  rw [eq] at next
  have l := T.least _ ir _ next
  have b' := T.witness _ ir
  have small' := a.short least b' (by omega) (by omega) right.le
  have prev := a.backward b' (by omega) right.le
  rw [← eq] at prev
  exact ⟨le_antisymm l (T.least _ il _ prev),small⟩

/-- If all outputs are at least three, the last two copies of a power
cannot lie in the generated region with every minimal period bounded by
that of the power. Choose a largest one in the last block and repeat. -/
lemma descent (lo : ∀ i, s ≤ i → 3 ≤ q i) (n : ℕ)
    (room : s+2*g n ≤ n) (cap : ∀ i, n ≤ i+2*g n → i < n → g i ≤ g n) : False := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    let p := g n
    change s+2*p ≤ n at room
    change ∀ i, n ≤ i+2*p → i < n → g i ≤ p at cap
    have hn : s ≤ n := by omega
    have pp : 0 < p := (T.witness n hn).pos
    have large : 4 ≤ q n := by
      have eq : n-p+p = n := by omega
      have strict := T.before (i:=n-p) (by omega) (p:=p) (by rw [eq])
        (by rw [eq]; exact lo _ hn) (cap _ (by omega) (by omega))
      rw [eq] at strict
      have := lo (n-p) (by omega)
      omega
    let A := Finset.Ico (n-p) n
    have mem : n-p ∈ A := Finset.mem_Ico.mpr ⟨le_rfl,by omega⟩
    obtain ⟨j,hj,maxj⟩ := Finset.exists_max_image A g ⟨_,mem⟩
    obtain ⟨jl,jr⟩ := Finset.mem_Ico.mp hj
    have paired (i : ℕ) (il : n ≤ i+2*p) (ir : i+p < n) :=
      T.pair hn (p:=p) rfl large (by omega : s ≤ i) il ir (cap _ il (by omega))
    have small : 2*g j < p := by
      obtain ⟨e,l⟩ := paired (j-p) (by omega) (by omega)
      rw [show j-p+p=j by omega] at e
      have h := Nat.mul_le_mul_right (g (j-p)) (lo (j-p) (by omega))
      omega
    apply ih j jr (by omega)
    intro i il ir
    rcases le_or_gt (n-p) i with ge|lt
    · exact maxj i (Finset.mem_Ico.mpr ⟨ge,by omega⟩)
    have e := (paired i (by omega) (by omega)).1
    exact e ▸ maxj (i+p) (Finset.mem_Ico.mpr ⟨by omega,by omega⟩)

lemma bounded (lo : ∀ i, s ≤ i → 3 ≤ q i) (n : ℕ) (hn : s ≤ n) : g n ≤ s := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_contra! big
    have z := Nat.mul_le_mul_right (g n) (lo n hn)
    have size := (T.witness n hn).room
    apply T.descent lo n (by omega)
    intro i il ir
    exact (ih i ir (by omega)).trans big.le

end Track

end CurlingGaps

/- # Bridge to the list definition of the curling number -/

namespace CurlingGaps

open Arxiv.«0912.2382»

def piece (w : ℕ → ℤ) (a l : ℕ) := (List.range l).map (fun i => w (a+i))

variable {w : ℕ → ℤ} {a l n r p : ℕ}

@[simp] lemma length_piece : (piece w a l).length = l := by simp [piece]

lemma piece_add (w : ℕ → ℤ) (a d e : ℕ) :
    piece w a (d+e) = piece w a d ++ piece w (a+d) e := by
  simp only [piece,List.range_add,List.map_append,List.map_map,Function.comp_def,Nat.add_assoc]

lemma repeated (w : ℕ → ℤ) (a r p : ℕ)
    (step : ∀ i, a ≤ i → i+p < a+r*p → w i = w (i+p)) :
    piece w a (r*p) = (List.replicate r (piece w a p)).flatten := by
  induction r generalizing a with
  | zero => simp [piece]
  | succ r ih =>
    rw [Nat.succ_mul] at step ⊢
    rw [Nat.add_comm (r*p) p,piece_add,List.replicate_succ,List.flatten_cons]
    have z := ih (a+p) (fun i il ir => step i (by omega) (by omega))
    rw [z]
    by_cases zr : r = 0
    · simp [zr]
    have size := Nat.le_mul_of_pos_left p (show 0 < r by omega)
    have eq : piece w a p = piece w (a+p) p := by
      apply List.ext_getElem (by simp)
      intro i hi hj
      rw [length_piece] at hi
      simp only [piece,List.getElem_map,List.getElem_range]
      rw [step (a+i) (by omega) (by omega),show a+i+p=a+p+i by omega]
    rw [eq]

lemma Rep.suffix (h : Rep w n r p) :
    ∃ Y : List ℤ, Y ≠ [] ∧ Y.length = p ∧
      (List.replicate r Y).flatten <:+ piece w 0 n := by
  let a := n-r*p
  have e : a+r*p = n := Nat.sub_add_cancel h.room
  refine ⟨piece w a p,List.length_pos_iff.mp (by simpa using h.pos),length_piece,
    piece w 0 a,?_⟩
  have z := repeated w a r p (fun i l u => h.step i l (u.trans_eq e))
  rw [← z, ← show piece w 0 (a+r*p) = piece w 0 a ++ piece w a (r*p) by
    simpa only [zero_add] using piece_add w 0 a (r*p), e]

lemma Rep.lower (h : Rep w n r p) : r ≤ k (piece w 0 n) := by
  obtain ⟨Y,ne,_,X,e⟩ := h.suffix
  exact le_csSup (bddAbove_exponents _) ⟨X,Y,ne,e.symm⟩

lemma rep_of_list {X Y : List ℤ} (ne : Y ≠ [])
    (e : piece w 0 n = X ++ (List.replicate r Y).flatten) :
    Rep w n r Y.length := by
  have len := congrArg List.length e
  simp at len
  refine ⟨List.length_pos_iff.mpr ne,by omega,?_⟩
  intro i l u
  cases r with
  | zero => simp only [zero_mul] at l; omega
  | succ r =>
    rw [Nat.succ_mul] at len l
    let Z := (List.replicate r Y).flatten
    have leng : Z.length = r*Y.length := by simp [Z]
    have read (j : ℕ) (hj : j < n) (jl : X.length ≤ j)
        (U : List ℤ) (eq : piece w 0 n = X ++ U) :
        w j = U[j-X.length]'(by
          have := congrArg List.length eq
          simp only [length_piece,List.length_append] at this
          omega) := by
      have look : w j = (piece w 0 n)[j]'(by simp [hj]) := by simp [piece]
      rw [look]
      simp only [eq,List.getElem_append_right jl]
    have e₁ : piece w 0 n = X ++ (Z ++ Y) := by
      simpa only [List.replicate_succ',List.flatten_append,List.flatten_singleton] using e
    have e₂ : piece w 0 n = X ++ (Y ++ Z) := by
      simpa only [List.replicate_succ,List.flatten_cons] using e
    rw [read i (by omega) (by omega) _ e₁, read (i+Y.length) u (by omega) _ e₂,
      List.getElem_append_left (by omega : i-X.length < Z.length),
      List.getElem_append_right (by omega : Y.length ≤ i+Y.length-X.length)]
    congr 1
    omega

noncomputable def outputs (L : List ℤ) (i : ℕ) := k (S L (i-L.length))

noncomputable def word (L : List ℤ) (i : ℕ) : ℤ :=
  if hi : i < L.length then L[i] else outputs L i

lemma word_eq (L : List ℤ) (j : ℕ) : piece (word L) 0 (L.length+j) = S L j := by
  induction j with
  | zero =>
    rw [Nat.add_zero,S]
    apply List.ext_getElem length_piece
    intro i _ hi
    simp [piece,word,hi]
  | succ j ih =>
    rw [← Nat.add_assoc,piece_add,ih,S]
    simp [piece,word,outputs]

lemma output_eq (L : List ℤ) {i : ℕ} (il : L.length ≤ i) :
    outputs L i = k (piece (word L) 0 i) := by
  unfold outputs
  rw [← word_eq,Nat.add_sub_of_le il]

lemma tracked (L : List ℤ) (hne : L ≠ []) :
    ∃ g, Track (word L) (outputs L) g L.length := by
  classical
  have ex (i : ℕ) : ∃ p, i < L.length ∨ Rep (word L) i (outputs L i) p := by
    by_cases il : L.length ≤ i
    · have ne : piece (word L) 0 i ≠ [] := List.length_pos_iff.mp (by
        rw [length_piece]
        exact (List.length_pos_iff.mpr hne).trans_le il)
      obtain ⟨X,Y,ny,eq⟩ := k_attained ne
      rw [output_eq L il]
      exact ⟨Y.length,Or.inr (rep_of_list ny eq)⟩
    exact ⟨1,Or.inl (lt_of_not_ge il)⟩
  refine ⟨fun i => Nat.find (ex i),?_,?_,?_,?_⟩
  · intro i il
    exact dif_neg (not_lt.mpr il)
  · intro i il r p e
    rw [output_eq L il]
    exact e.lower
  · intro i il
    exact (Nat.find_spec (ex i)).resolve_left (not_lt.mpr il)
  · intro i _ p e
    exact Nat.find_min' (ex i) (Or.inr e)

end CurlingGaps

/- # Bounded lookback for powers of exponent at least four -/

namespace CurlingGaps

open Arxiv.«0912.2382» OMA.R_Arxiv_0912_2382_curling_number_conjecture_R1_H2_R1

variable {L : List ℤ} {g : ℕ → ℕ}

lemma as_list (T : Track (word L) (outputs L) g L.length) (j : ℕ) :
    ∃ Y : List ℤ, Y ≠ [] ∧ Y.length = g (L.length+j) ∧
      (List.replicate (k (S L j)) Y).flatten <:+ S L j := by
  have a := (T.witness (L.length+j) (by omega)).suffix
  simpa only [outputs, Nat.add_sub_cancel_left,word_eq] using a

/-- A first 2 exists. Without one, descent bounds all witnessing
periods and the finite-window lemma of the parent reduction applies. -/
lemma exists_two (T : Track (word L) (outputs L) g L.length)
    (seed : ∀ j, (k (S L j) : ℤ) ∈ S L j)
    (lo : ∀ i, L.length ≤ i → 2 ≤ outputs L i)
    (M : ℕ) (hi : ∀ i, L.length ≤ i → outputs L i ≤ M) :
    ∃ i, L.length ≤ i ∧ outputs L i = 2 := by
  by_contra! bad
  have high (i : ℕ) (il : L.length ≤ i) : 3 ≤ outputs L i := by
    have := lo i il
    have := bad i il
    omega
  let W := M*L.length
  have comp (i j : ℕ) (same : (S L i).reverse.take W = (S L j).reverse.take W) :
      k (S L i) ≤ k (S L j) := by
    obtain ⟨Y,hY,size,occ⟩ := as_list T i
    have h := hi (L.length+i) (by omega)
    simp only [outputs,Nat.add_sub_cancel_left] at h
    have limit : k (S L i) * Y.length ≤ W := by
      rw [size]
      exact Nat.mul_le_mul h (T.bounded high _ (by omega))
    obtain ⟨X,hX⟩ := transfer_suffix same occ (by simpa using limit)
    exact le_csSup (bddAbove_exponents _) ⟨X,Y,hY,hX.symm⟩
  exact pump L W seed (fun i j e => le_antisymm (comp i j e) (comp j i e.symm))

/-- After a 2 the gap is a prefix of the promoted sequence. A witness
of exponent at least four must lie in the current gap in its entirety. -/
lemma span {w : ℕ → ℤ} {q : ℕ → ℕ} {s M a B n : ℕ} (T : Track w q g s)
    (lo : ∀ i, s ≤ i → 2 ≤ q i) (hi : ∀ i, s ≤ i → q i ≤ M)
    (al : s ≤ a) (low : q a = 2) (bd : ∀ v, ¬∀ i ≤ B, At v 3 M i)
    (nl : s ≤ n) (large : 4 ≤ q n) : q n*g n ≤ max a B := by
  have pow := T.witness n nl
  have room := pow.room
  rcases le_or_gt n a with l|l
  · omega
  let p := fun i => s ≤ i ∧ q i = 2
  let j := Nat.findGreatest p n
  have v : s ≤ j ∧ q j = 2 :=
    Nat.findGreatest_spec l.le (show p a from ⟨al,low⟩)
  have jn : j ≤ n := Nat.findGreatest_le _
  have e : w j = (2 : ℤ) := by rw [T.out j v.1,v.2]; norm_num
  have jlt : j < n := lt_of_le_of_ne jn fun e => by rw [← e, v.2] at large; omega
  have after := pow.after_low jlt (m:=2) (by omega) large
    (fun i il _ => T.sound (by omega))
  by_contra! bad
  apply bd (shift w (j+1))
  intro i il
  have sl : s ≤ j+1+i := by omega
  have fails : ¬p (j+1+i) :=
    Nat.findGreatest_is_greatest (P:=p) (n:=n) (by change j < _; omega) (by omega)
  have gt : 2 < q (j+1+i) := by
    have := lo _ sl
    exact lt_of_le_of_ne this fun eq => fails ⟨sl,eq.symm⟩
  have out := T.out _ sl
  have upper := hi _ sl
  have here : At w 2 M (j+1+i) := by
    refine ⟨by omega,by omega,T.sound sl,fun _ => ⟨_,_,out,T.witness _ sl⟩⟩
  exact here.after_low (by omega) (by omega) fun _ l' _ => T.sound (by omega)

end CurlingGaps

open Arxiv.«0912.2382» CurlingGaps

theorem OMA.solution :
    OMA.R_Arxiv_0912_2382_curling_number_conjecture_R1_H2_R1.H2 := by
  intro L ne seed htwo
  obtain ⟨g,T⟩ := tracked L ne
  let M := (L.map Int.natAbs).sum
  have lo (i : ℕ) (_ : L.length ≤ i) : 2 ≤ outputs L i := htwo _
  have hi (i : ℕ) (_ : L.length ≤ i) : outputs L i ≤ M := by
    have h := OMA.R_Arxiv_0912_2382_curling_number_conjecture_R1_H2_R1.in_seed
      L seed (i-L.length) _ (seed _)
    have z := List.single_le_sum (fun x (_ : x ∈ L.map Int.natAbs) => Nat.zero_le x) _
      (List.mem_map_of_mem (f:=Int.natAbs) h)
    simpa [outputs,M] using z
  obtain ⟨a,al,low⟩ := exists_two T seed lo M hi
  obtain ⟨B,bd⟩ := width 3 M (by omega)
  refine ⟨max a B,?_⟩
  intro j big
  obtain ⟨Y,ny,sy,occ⟩ := as_list T j
  refine ⟨Y,ny,?_,occ⟩
  rw [sy]
  have eq : outputs L (L.length+j) = k (S L j) := by simp [outputs]
  rw [← eq]
  exact span T lo hi al low bd (by omega) (eq.symm ▸ big)
