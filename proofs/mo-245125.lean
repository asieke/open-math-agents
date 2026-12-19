import OMAStatements.S_mo_245125

/-!
# Cubic deletion tolerance on the three-dimensional grid

Source https://mathoverflow.net/questions/245125

The multiscale approach and the idea of clear lines are inspired by
M. Kutz, *Conway's Angel in three dimensions* (2005),
https://doi.org/10.1016/j.tcs.2005.08.034. For biased and fractional
variants see Cranston, Kinnersley, Milans, Puleo and West,
*Chain-making games in grid-like posets*, section 6.

We use three clean lines and control all three plane slices at the
entrance to a cube. A common pair of transverse coordinates allows a
five-segment route to the next entrance. The mass thresholds protect
the entire planned route against simultaneous batches of deletions.
At the finest scale we only need a spare point in a small physical cube.
-/

open Set Filter Function OMA.S_mo_245125
namespace BiasedGame
section
variable {k b n m : ℕ} {x y : Site} {B C D : Board} {G H : Site → Board → Prop}

def force (k b : ℕ) : ℕ → (Site → Board → Prop) → Site → Board → Prop
  | 0, G, x, B => G x B
  | n+1, G, x, B => ∃ y, jump k x y ∧ y ∉ B ∧
      ∀ D : Board, D.card ≤ b → y ∉ D → force k b n G y (B ∪ D)

theorem force_add (k b n m : ℕ) (G : Site → Board → Prop) (x : Site) (B : Board) :
    force k b (n+m) G x B ↔ force k b n (force k b m G) x B := by
  induction n generalizing x B with
  | zero => simp [force]
  | succ n ih => simp only [Nat.succ_add, force, ih]

theorem growth (B C D : Board) : (C \ B).card ≤ (C \ (B ∪ D)).card + D.card := by
  have h : C \ B ⊆ (C \ (B ∪ D)) ∪ D := by
    intro z hz
    simp only [Finset.mem_sdiff, Finset.mem_union] at *
    tauto
  exact (Finset.card_le_card h).trans (Finset.card_union_le _ _)

theorem weaken (h : force k b n G x B)
    (f : ∀ y C, G y C → (C \ B).card ≤ b*n → H y C) : force k b n H x B := by
  induction n generalizing x B with
  | zero => exact f x B h (by simp)
  | succ n ih =>
    obtain ⟨y,hy,hu,he⟩ := h
    refine ⟨y,hy,hu,fun D hd hn => ih (he D hd hn) ?_⟩
    intro z C hc hh
    apply f z C hc
    rw [Nat.mul_succ]
    exact (growth _ _ _).trans (Nat.add_le_add hh hd)

def live (k b n : ℕ) := force k b n (fun _ _ => True)

theorem shorter (h : live k b n x B) (hle : m ≤ n) : live k b m x B := by
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le hle
  exact weaken ((force_add k b m r _ x B).mp h) (fun _ _ _ _ => trivial)

noncomputable def vicinity (k : ℕ) (x : Site) : Board :=
  Fintype.piFinset fun d => Finset.Icc (x d - k) (x d + k)

theorem near_jump (h : jump k x y) : y ∈ vicinity k x := by
  apply Fintype.mem_piFinset.mpr
  intro d
  have hd := abs_le.mp (h.2 d)
  exact Finset.mem_Icc.mpr (by constructor <;> omega)

/-- Finite branching on the angel's side makes arbitrary finite
survival equivalent to a single invariant strategy. -/
theorem win_of_live (h : ∀ n, live k b n 0 ∅) : wins k b := by
  refine ⟨fun x B => ∀ n, live k b n x B, h, ?_⟩
  intro x B hx
  let P (y : ↥(vicinity k x)) (n : ℕ) := jump k x y.val ∧ y.val ∉ B ∧
    ∀ D : Board, D.card ≤ b → y.val ∉ D → live k b n y.val (B ∪ D)
  have hp : ∃ᶠ n in atTop, ∃ y, P y n := by
    apply Frequently.of_forall
    intro n
    obtain ⟨y,hy,hu,he⟩ := hx (n+1)
    exact ⟨⟨y,near_jump hy⟩,hy,hu,he⟩
  obtain ⟨y,hy⟩ := frequently_exists.mp hp
  obtain ⟨_,hs,hu,_⟩ := hy.exists
  refine ⟨y.val,hs,hu,fun D hd hn n => ?_⟩
  obtain ⟨m,hm,hle⟩ := (hy.and_eventually (eventually_ge_atTop n)).exists
  exact shorter (hm.2.2 D hd hn) hle

theorem lose_one (hb : 26 ≤ b) : ¬ wins 1 b := by
  rintro ⟨W,hw,h⟩
  obtain ⟨y,_,_,hy⟩ := h _ _ hw
  let D := (vicinity 1 y).erase y
  have hm : y ∈ vicinity 1 y := by
    apply Fintype.mem_piFinset.mpr
    intro d
    exact Finset.mem_Icc.mpr (by constructor <;> omega)
  have hc : (vicinity 1 y).card = 27 := by
    rw [vicinity,Fintype.card_piFinset]
    have he (d : Axis) : (Finset.Icc (y d - (↑(1:ℕ):ℤ)) (y d + 1)).card = 3 := by
      rw [Int.card_Icc]
      omega
    calc
      _ = ∏ _d : Axis, (3:ℕ) := Finset.prod_congr rfl (fun d _ => he d)
      _ = 27 := by norm_num [Axis]
  have hd : D.card ≤ b := by rw [show D = _ from rfl,Finset.card_erase_of_mem hm,hc]; omega
  obtain ⟨z,hz,hu,_⟩ := h _ _ (hy D hd (Finset.notMem_erase _ _))
  exact hu (Finset.mem_union.mpr (.inr (Finset.mem_erase.mpr ⟨hz.1,near_jump hz⟩)))


end

/-! ## Clear entrances -/

section
abbrev Digit := Fin 256
abbrev Idx := Axis → Digit
abbrev Block := Finset Idx

def off {α : Type} (d : Axis) (x y : Axis → α) : Prop := ∀ i, i ≠ d → y i = x i
instance {α : Type} [DecidableEq α] (d : Axis) (x y : Axis → α) :
    Decidable (off d x y) := by unfold off; infer_instance

def plane (F : Block) (a : Idx) (d : Axis) := F.filter fun c => c d = a d
def line (F : Block) (a : Idx) (d : Axis) := F.filter fun c => off d a c

structure Clear (F : Block) (a : Idx) : Prop where
  rows : ∀ d c, off d a c → c ∉ F
  planes : ∀ d, (plane F a d).card ≤ 96

theorem Clear.mono {F G : Block} {a : Idx} (h : Clear F a) (hs : G ⊆ F) : Clear G a :=
  ⟨fun d c ho hm => h.rows d c ho (hs hm), fun d => le_trans
    (Finset.card_le_card (Finset.filter_subset_filter _ hs)) (h.planes d)⟩

theorem other_axes (d : Axis) :
    ∃ e f : Axis, d ≠ e ∧ d ≠ f ∧ e ≠ f ∧ ∀ i : Axis, i = d ∨ i = e ∨ i = f := by
  fin_cases d
  · exact ⟨1,2,by decide⟩
  · exact ⟨0,2,by decide⟩
  · exact ⟨0,1,by decide⟩

theorem project_card {α β : Type} [Fintype α] [Fintype β] (p : α → Prop)
    [DecidablePred p] (f : α → β) (h : ∀ a, p a → ∀ b, p b → f a = f b → a = b) :
    (Finset.univ.filter p).card ≤ Fintype.card β := by
  rw [← Finset.card_univ]
  apply Finset.card_le_card_of_injOn f
  · exact fun _ _ => Finset.mem_coe.mpr (Finset.mem_univ _)
  · exact fun a ha b hb => h a (Finset.mem_filter.mp (Finset.mem_coe.mp ha)).2 b
      (Finset.mem_filter.mp (Finset.mem_coe.mp hb)).2

theorem line_fiber (d : Axis) (c : Idx) :
    (Finset.univ.filter fun a : Idx => off d a c).card ≤ 256 := by
  refine le_trans (project_card _ (fun a : Idx => a d) ?_) (by simp [Digit])
  intro a ha b hb he
  funext i
  by_cases hi : i = d
  · exact hi.symm ▸ he
  · exact (ha i hi).symm.trans (hb i hi)

theorem plane_fiber (d : Axis) (c : Idx) :
    (Finset.univ.filter fun a : Idx => c d = a d).card ≤ 65536 := by
  obtain ⟨e,f,_,_,_,hall⟩ := other_axes d
  refine le_trans (project_card _ (fun a : Idx => (a e,a f)) ?_) (by simp [Digit])
  intro a ha b hb he
  funext i
  rcases hall i with rfl | rfl | rfl
  · exact ha.symm.trans hb
  · exact congrArg Prod.fst he
  · exact congrArg Prod.snd he

theorem incidence (F : Block) (p : Idx → Idx → Prop) [DecidableRel p] (m : ℕ)
    (h : ∀ c, (Finset.univ.filter fun a => p a c).card ≤ m) :
    (∑ a : Idx, (F.filter (p a)).card) ≤ F.card * m := by
  simp only [Finset.card_filter]
  rw [Finset.sum_comm]
  have he := Finset.sum_le_card_nsmul F
    (fun c => (Finset.univ.filter fun a => p a c).card) m (fun c _ => h c)
  simpa only [Finset.card_filter,smul_eq_mul] using he

def penalty (F : Block) (a : Idx) (d : Axis) :=
  96 * (line F a d).card + (plane F a d).card

theorem penalty_bound (F : Block) (d : Axis) :
    ∑ a, penalty F a d ≤ 90112 * F.card := by
  unfold penalty
  rw [Finset.sum_add_distrib, ← Finset.mul_sum]
  have hl : ∑ a, (line F a d).card ≤ F.card * 256 := incidence F (off d) _ (line_fiber d)
  have hp : ∑ a, (plane F a d).card ≤ F.card * 65536 :=
    incidence F (fun a c => c d = a d) _ (plane_fiber d)
  omega

/-- Double counting picks an entrance without singling out any axis. -/
theorem clear_exists {F : Block} (h : F.card ≤ 4608) : ∃ a, Clear F a := by
  have he : (∑ a : Idx, ∑ d, penalty F a d) < ∑ _a : Idx, (96:ℕ) := by
    rw [Finset.sum_comm]
    have hsum := Finset.sum_le_card_nsmul Finset.univ (fun d : Axis => ∑ a, penalty F a d)
      (90112 * F.card) (fun d _ => penalty_bound F d)
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fun,Fintype.card_fin,
      Idx, Axis, Digit,smul_eq_mul] at hsum ⊢
    omega
  obtain ⟨a,_,ha⟩ := Finset.exists_lt_of_sum_lt he
  have hd (d : Axis) : penalty F a d < 96 :=
    lt_of_le_of_lt (Finset.single_le_sum (f := penalty F a) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ d)) ha
  refine ⟨a,fun d c ho hm => ?_,fun d => ?_⟩
  · have hl : 0 < (line F a d).card :=
      Finset.card_pos.mpr ⟨c,Finset.mem_filter.mpr ⟨hm,ho⟩⟩
    have hh := hd d
    unfold penalty at hh
    omega
  · have hh := hd d
    unfold penalty at hh
    omega

end

/-! ## Two-dimensional offsets -/

section
variable {F G : Block} {a b : Idx} {d e f : Axis}

def obstruct (F : Block) (a : Idx) (d e f : Axis) : Finset (Digit × Digit) :=
  (((plane F a d).image fun c => c e) ×ˢ Finset.univ) ∪
    (F.image fun c => (c e,c f))

theorem obstruct_card (h : F.card ≤ 4608) (ha : Clear F a) (d e f : Axis) :
    (obstruct F a d e f).card ≤ 29184 := by
  apply le_trans (Finset.card_union_le _ _)
  rw [Finset.card_product, Finset.card_univ, Fintype.card_fin]
  exact Nat.add_le_add (Nat.mul_le_mul_right 256 (Finset.card_image_le.trans (ha.planes d)))
    (Finset.card_image_le.trans h)

structure Lane (F : Block) (a : Idx) (d e f : Axis) (i j : Digit) : Prop where
  turn : ∀ c : Idx, c d = a d → c e = i → c ∉ F
  cross : ∀ c : Idx, c e = i → c f = j → c ∉ F

theorem lane_of_avoid {p : Digit × Digit} (h : p ∉ obstruct F a d e f) :
    Lane F a d e f p.1 p.2 := by
  constructor
  · intro c hd he hm
    exact h (Finset.mem_union.mpr (.inl (Finset.mem_product.mpr
      ⟨Finset.mem_image.mpr ⟨c,Finset.mem_filter.mpr ⟨hm,hd⟩,he⟩,Finset.mem_univ _⟩)))
  · intro c he hf hm
    exact h (Finset.mem_union.mpr (.inr (Finset.mem_image.mpr ⟨c,hm,Prod.ext he hf⟩)))

/-- Two sparse cubes admit a common transverse position. -/
theorem lanes (hF : F.card ≤ 4608) (hG : G.card ≤ 4608)
    (ha : Clear F a) (hb : Clear G b) (d e f : Axis) :
    ∃ i j, Lane F a d e f i j ∧ Lane G b d e f i j := by
  have h : (obstruct F a d e f ∪ obstruct G b d e f).card <
      (Finset.univ : Finset (Digit × Digit)).card := by
    apply lt_of_le_of_lt ((Finset.card_union_le _ _).trans (Nat.add_le_add
      (obstruct_card hF ha d e f) (obstruct_card hG hb d e f)))
    norm_num [Digit]
  obtain ⟨p,_,hp⟩ := Finset.exists_mem_notMem_of_card_lt_card h
  rw [Finset.mem_union, not_or] at hp
  exact ⟨p.1,p.2,lane_of_avoid hp.1,lane_of_avoid hp.2⟩

end

/-! ## Paths in the coarse grid -/

section

/-- A coarse step may wait. Even a wait at level zero requires a genuine
jump to a different physical site. -/
def adjacent (x y : Site) : Prop := ∃ d, off d x y ∧ |y d - x d| ≤ 1

inductive Walk (ok : Site → Prop) : ℕ → Site → Site → Prop
  | nil (x) : Walk ok 0 x x
  | snoc {n x y z} : Walk ok n x y → adjacent y z → ok z → Walk ok (n+1) x z

variable {ok : Site → Prop} {x y z : Site} {m n : ℕ} {d : Axis}

theorem Walk.append (h : Walk ok m x y) (h' : Walk ok n y z) : Walk ok (m+n) x z := by
  induction h' with
  | nil => exact h
  | snoc _ he ho ih => exact .snoc (ih h) he ho

def segment (d : Axis) (x y z : Site) := off d x z ∧
  ((x d ≤ z d ∧ z d ≤ y d) ∨ (y d ≤ z d ∧ z d ≤ x d))

theorem walk_span (h : off d x y) (hl : |y d - x d| ≤ (n : ℤ))
    (ho : ∀ z, segment d x y z → ok z) : Walk ok n x y := by
  induction n generalizing y with
  | zero =>
    have he : y = x := by
      funext i
      by_cases hi : i = d
      · rw [hi]
        rw [abs_le] at hl
        omega
      · exact h i hi
    exact he.symm ▸ (Walk.nil x : Walk ok 0 x x)
  | succ n ih =>
    let v := if x d < y d then y d - 1 else if y d < x d then y d + 1 else y d
    let c := update y d v
    have hd : c d = v := update_self _ _ _
    have hc : off d x c := fun i hi => (update_of_ne hi _ _).trans (h i hi)
    have he : adjacent c y := by
      refine ⟨d,fun i hi => (update_of_ne hi _ _).symm,?_⟩
      rw [hd,abs_le]
      unfold v
      split_ifs <;> omega
    have hlen : |c d - x d| ≤ (n:ℤ) := by
      rw [hd,abs_le]
      rw [abs_le] at hl
      unfold v
      split_ifs <;> omega
    refine .snoc (ih hc hlen ?_) he (ho y ⟨h,by omega⟩)
    rintro z ⟨hz,hz'⟩
    apply ho z
    refine ⟨hz,?_⟩
    rw [hd] at hz'
    unfold v at hz'
    split_ifs at hz' <;> omega

def child (x : Site) (a : Idx) : Site := fun i => 256*x i + a i

theorem child_injective (x : Site) : Injective (child x) := by
  intro a b h
  funext i
  have he := congrFun h i
  simp [child] at he
  apply Fin.ext
  exact_mod_cast he

theorem off_child {a b : Idx} (h : off d x y) (ha : off d a b) :
    off d (child x a) (child y b) := by
  intro i hi
  simp only [child,h i hi,ha i hi]

theorem off_self {α : Type} (x : Axis → α) (d : Axis) : off d x x :=
  fun _ _ => rfl

theorem off_rev {α : Type} {a b : Axis → α} (h : off d a b) : off d b a :=
  fun i hi => (h i hi).symm

theorem off_update (a : Idx) (d : Axis) (j : Digit) : off d a (update a d j) :=
  fun _ hi => update_of_ne hi _ _

theorem recover_child {a : Idx} (h : off d (child x a) z)
    (hl : 256*x d ≤ z d) (hu : z d < 256*x d + 256) :
    ∃ c : Idx, off d a c ∧ z = child x c := by
  let j : Digit := ⟨(z d - 256*x d).toNat, by omega⟩
  refine ⟨update a d j, off_update a d j, ?_⟩
  funext i
  by_cases hi : i = d
  · rw [hi,child,update_self]
    dsimp only [j]
    omega
  · rw [h i hi]
    simp only [child,update_of_ne hi]

theorem inner_span {a b : Idx} (h : off d a b)
    (ho : ∀ c, off d a c → ok (child x c)) : Walk ok 256 (child x a) (child x b) := by
  refine walk_span (off_child (off_self x d) h) ?_ ?_
  · simp only [child,abs_le]
    omega
  · rintro z ⟨hz,hh⟩
    simp only [child] at hh
    obtain ⟨c,hc,rfl⟩ := recover_child hz (by omega) (by omega)
    exact ho c hc

end

/-! ## The five-segment route -/

section
variable {ok : Site → Prop} {x y : Site} {a b : Idx} {d e f : Axis} {i j : Digit}
  {F G : Block}

theorem across (h : off d x y) (hw : |y d - x d| ≤ 1) (ha : off d a b)
    (hx : ∀ c, off d a c → ok (child x c)) (hy : ∀ c, off d b c → ok (child y c)) :
    Walk ok 512 (child x a) (child y b) := by
  have hch := off_child h ha
  rw [abs_le] at hw
  refine walk_span hch ?_ ?_
  · simp only [child,abs_le]
    omega
  · rintro z ⟨hz,hh⟩
    simp only [child] at hh
    by_cases he : 256*x d ≤ z d ∧ z d < 256*x d + 256
    · obtain ⟨c,hc,rfl⟩ := recover_child hz he.1 he.2
      exact hx c hc
    · have hz' : off d (child y b) z := fun l hl => (hz l hl).trans (hch l hl).symm
      obtain ⟨c,hc,rfl⟩ := recover_child hz' (by omega) (by omega)
      exact hy c hc

def turn (a : Idx) (e f : Axis) (i j : Digit) := update (update a e i) f j

theorem turn_f (a : Idx) (e f : Axis) (i j : Digit) : turn a e f i j f = j := by
  rw [turn,update_self]

theorem turn_e (a : Idx) (hef : e ≠ f) (i j : Digit) : turn a e f i j e = i := by
  rw [turn,update_of_ne hef,update_self]

theorem lane_across (hel : d ≠ e) (hfl : d ≠ f) (hef : e ≠ f)
    (h : Lane F a d e f i j) (ho : ∀ c ∉ F, ok (child x c))
    (c : Idx) (hc : off d (turn a e f i j) c) : ok (child x c) :=
  ho c (h.cross c ((hc e hel.symm).trans (turn_e a hef i j))
    ((hc f hfl.symm).trans (turn_f a e f i j)))

theorem lane_turn (hel : d ≠ e) (hfl : d ≠ f) (hef : e ≠ f)
    (h : Lane F a d e f i j) (ho : ∀ c ∉ F, ok (child x c))
    (c : Idx) (hc : off f (update a e i) c) : ok (child x c) := by
  refine ho c (h.turn c ?_ ?_)
  · exact (hc d hfl).trans (update_of_ne hel _ _)
  · exact (hc e hef).trans (update_self _ _ _)

theorem lane_start (hel : d ≠ e) (hfl : d ≠ f) (hef : e ≠ f) (ha : Clear F a)
    (h : Lane F a d e f i j) (ho : ∀ c ∉ F, ok (child x c)) :
    Walk ok 512 (child x a) (child x (turn a e f i j)) := by
  have h1 := inner_span (x := x) (off_update a e i) (ok := ok)
    (fun c hc => ho c (ha.rows e c hc))
  have h2 := inner_span (off_update (update a e i) f j) (lane_turn hel hfl hef h ho)
  exact h1.append h2

theorem lane_end (hel : d ≠ e) (hfl : d ≠ f) (hef : e ≠ f) (ha : Clear F a)
    (h : Lane F a d e f i j) (ho : ∀ c ∉ F, ok (child x c)) :
    Walk ok 512 (child x (turn a e f i j)) (child x a) := by
  have h1 : Walk ok 256 (child x (turn a e f i j)) (child x (update a e i)) := by
    refine inner_span (off_rev (off_update _ f j)) fun c hc => ?_
    apply lane_turn hel hfl hef h ho
    exact fun l hl => (hc l hl).trans (update_of_ne hl _ _)
  have h2 : Walk ok 256 (child x (update a e i)) (child x a) := by
    refine inner_span (off_rev (off_update _ e i)) fun c hc => ?_
    exact ho c (ha.rows e c fun l hl => (hc l hl).trans (update_of_ne hl _ _))
  exact h1.append h2

theorem route (h : adjacent x y) (hF : F.card ≤ 4608) (hG : G.card ≤ 4608)
    (ha : Clear F a) (hb : Clear G b) (hx : ∀ c ∉ F, ok (child x c))
    (hy : ∀ c ∉ G, ok (child y c)) : Walk ok 1536 (child x a) (child y b) := by
  obtain ⟨d,hd,hw⟩ := h
  obtain ⟨e,f,he,hf,hef,hall⟩ := other_axes d
  obtain ⟨i,j,hi,hj⟩ := lanes hF hG ha hb d e f
  have ho : off d (turn a e f i j) (turn b e f i j) := by
    intro l hl
    rcases hall l with h | h | h
    · exact (hl h).elim
    · rw [h,turn_e b hef,turn_e a hef]
    · rw [h,turn_f,turn_f]
  have hc := across hd hw ho (lane_across he hf hef hi hx) (lane_across he hf hef hj hy)
  exact ((lane_start he hf hef ha hi hx).append hc).append (lane_end he hf hef hb hj hy)

end

/-! ## Mass accounting -/

section
variable {s l b t : ℕ} {x y p : Site} {B C : Board}

def cell (s : ℕ) : ℕ → Site → Site
  | 0, p => fun d => p d / (s:ℤ)
  | l+1, p => fun d => cell s l p d / 256

theorem parent_cell {a : Idx} (h : cell s l p = child x a) :
    cell s (l+1) p = x := by
  funext d
  simp only [cell,h,child]
  omega

def fiber (s l : ℕ) (x : Site) (B : Board) := B.filter fun p => cell s l p = x

def mass (s l : ℕ) (x : Site) (B : Board) : ℕ := (fiber s l x B).card

theorem mass_grows (s l : ℕ) (x : Site) (B C : Board) :
    mass s l x C ≤ mass s l x B + (C \ B).card := by
  have h : fiber s l x C ⊆ fiber s l x B ∪ (C \ B) := by
    intro p hp
    obtain ⟨hc,he⟩ := Finset.mem_filter.mp hp
    by_cases hb : p ∈ B
    · exact Finset.mem_union.mpr (.inl (Finset.mem_filter.mpr ⟨hb,he⟩))
    · exact Finset.mem_union.mpr (.inr (Finset.mem_sdiff.mpr ⟨hc,hb⟩))
  exact (Finset.card_le_card h).trans (Finset.card_union_le _ _)

theorem child_count (s l : ℕ) (x : Site) (B : Board) (F : Block) :
    ∑ a ∈ F, mass s l (child x a) B ≤ mass s (l+1) x B := by
  let f := fun a => fiber s l (child x a) B
  have hd : (F : Set Idx).PairwiseDisjoint f := by
    intro a _ c _ hac
    apply Finset.disjoint_left.mpr
    intro p hp hp'
    exact hac (child_injective x
      ((Finset.mem_filter.mp hp).2.symm.trans (Finset.mem_filter.mp hp').2))
  have hs : F.biUnion f ⊆ fiber s (l+1) x B := by
    intro p hp
    obtain ⟨a,_,ha⟩ := Finset.mem_biUnion.mp hp
    obtain ⟨hm,he⟩ := Finset.mem_filter.mp ha
    exact Finset.mem_filter.mpr ⟨hm,parent_cell he⟩
  exact (Finset.card_biUnion hd).symm.le.trans (Finset.card_le_card hs)

def digitOf (z : Site) : Idx := fun d => ⟨(z d % 256).toNat, by omega⟩

theorem digit_child (x : Site) (a : Idx) : digitOf (child x a) = a := by
  funext d
  apply Fin.ext
  simp only [digitOf,child]
  omega

def bad (s l : ℕ) (x : Site) (B : Board) (t : ℕ) : Block :=
  (B.image (fun p => digitOf (cell s l p))).filter fun a => t < mass s l (child x a) B

theorem bad_iff (a : Idx) : a ∈ bad s l x B t ↔ t < mass s l (child x a) B := by
  refine ⟨fun h => (Finset.mem_filter.mp h).2,fun h => Finset.mem_filter.mpr ⟨?_,h⟩⟩
  obtain ⟨p,hp⟩ := Finset.card_pos.mp (Nat.zero_lt_of_lt h)
  obtain ⟨hm,he⟩ := Finset.mem_filter.mp hp
  exact Finset.mem_image.mpr ⟨p,hm,by rw [he,digit_child]⟩

theorem bad_count (ht : 0 < t) (h : mass s (l+1) x B ≤ 4608*t) :
    (bad s l x B t).card ≤ 4608 := by
  apply Nat.le_of_mul_le_mul_right _ ht
  calc
    _ = ∑ _a ∈ bad s l x B t, t := by rw [Finset.sum_const,smul_eq_mul]
    _ ≤ ∑ a ∈ bad s l x B t, mass s l (child x a) B :=
      Finset.sum_le_sum (fun a ha => ((bad_iff a).mp ha).le)
    _ ≤ _ := (child_count _ _ _ _ _).trans h

/-- Budget for one level-l transfer. -/
def budget (b l : ℕ) := b * 1536^l

theorem budget_succ (b l : ℕ) : budget b (l+1) = 1536 * budget b l := by
  unfold budget
  rw [pow_succ]
  ring

theorem budget_pos (hb : 0 < b) (l : ℕ) : 0 < budget b l := by
  unfold budget
  positivity

def ready (s b l : ℕ) (x : Site) (B : Board) :=
  mass s l x B ≤ 3 * budget b (l+1)

/-- In a current cube the relevant child lines and planes are clear
at twice the threshold used when choosing a fresh destination entrance. -/
def stationed (s b : ℕ) : ℕ → Site → Site → Board → Prop
  | 0, x, p, _ => cell s 0 p = x
  | l+1, x, p, B => mass s (l+1) x B ≤ 4 * budget b (l+2) ∧
      ∃ a, Clear (bad s l x B (2 * budget b (l+1))) a ∧ stationed s b l (child x a) p B

theorem clear_after {a : Idx} (h : Clear (bad s l y B (budget b (l+1))) a)
    (hc : (C \ B).card ≤ budget b (l+1)) :
    Clear (bad s l y C (2 * budget b (l+1))) a := by
  apply h.mono
  intro c hm
  rw [bad_iff] at hm ⊢
  have hh := mass_grows s l (child y c) B C
  omega

theorem station_after {a : Idx} (hr : ready s b (l+1) y B)
    (h : Clear (bad s l y B (budget b (l+1))) a) (hc : (C \ B).card ≤ budget b (l+1))
    (hp : stationed s b l (child y a) p C) : stationed s b (l+1) y p C := by
  rw [stationed]
  refine ⟨?_,a,clear_after h hc,hp⟩
  have hh := mass_grows s (l+1) y B C
  unfold ready at hr
  rw [budget_succ b (l+1)] at hr ⊢
  omega

end

/-! ## Physical sites -/

section
variable {s l b k : ℕ} {x y p q : Site} {B C : Board}

def smallPoint (s : ℕ) (y : Site) (a : Axis → Fin s) : Site :=
  fun d => (s : ℤ)*y d + a d

theorem small_injective (s : ℕ) (y : Site) : Injective (smallPoint s y) := by
  intro a c h
  funext d
  have he := congrFun h d
  simp [smallPoint] at he
  apply Fin.ext
  exact_mod_cast he

theorem small_cell (hs : 0 < s) (y : Site) (a : Axis → Fin s) :
    cell s 0 (smallPoint s y a) = y := by
  funext d
  have ha : (↑(a d) : ℤ) < s := by exact_mod_cast (a d).isLt
  simp only [cell, smallPoint, Int.mul_add_ediv_left _ _ (by positivity : (s:ℤ) ≠ 0),
    Int.ediv_eq_zero_of_lt (by positivity) ha,add_zero]

theorem spare (hs : 0 < s) (hb : 4608*b+1 < s^3) (hr : ready s b 0 y B) (p : Site) :
    ∃ q : Site, cell s 0 q = y ∧ q ∉ B ∧ q ≠ p := by
  let A := Finset.univ.image (smallPoint s y)
  have hn : A.card = s^3 := by
    rw [show A = _ from rfl,Finset.card_image_of_injective _ (small_injective s y)]
    simp [Axis]
  have hh : (insert p (fiber s 0 y B)).card < A.card := by
    apply lt_of_le_of_lt (Finset.card_insert_le _ _)
    rw [hn]
    change mass s 0 y B + 1 < s^3
    have hm : mass s 0 y B ≤ 4608*b := by
      unfold ready budget at hr
      norm_num at hr
      linarith
    omega
  obtain ⟨q,hq,hq'⟩ := Finset.exists_mem_notMem_of_card_lt_card hh
  obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp hq
  have he := small_cell hs y a
  rw [Finset.mem_insert,not_or] at hq'
  exact ⟨_,he,fun h => hq'.2 (Finset.mem_filter.mpr ⟨h,he⟩),hq'.1⟩

theorem small_bounds (hs : 0 < s) (hp : cell s 0 p = x) (d : Axis) :
    x d * s ≤ p d ∧ p d < x d * s + s := by
  have he := congrFun hp d
  simp only [cell] at he
  have hs' : (0:ℤ) < s := by exact_mod_cast hs
  exact ⟨(Int.le_ediv_iff_mul_le hs').mp he.ge, (Int.ediv_le_iff_le_mul hs').mp he.le⟩

theorem small_step (hs : 0 < s) (hk : 2*s ≤ k) (h : adjacent x y)
    (hp : cell s 0 p = x) (hq : cell s 0 q = y) (hne : q ≠ p) : jump k p q := by
  refine ⟨hne,fun d => ?_⟩
  have hd : |y d - x d| ≤ 1 := by
    obtain ⟨i,hi,he⟩ := h
    by_cases hh : d = i
    · rwa [hh]
    · rw [hi d hh,sub_self,abs_zero]
      norm_num
  have h1 := small_bounds hs hp d
  have h2 := small_bounds hs hq d
  have h3 := mul_le_mul_of_nonneg_right (abs_le.mp hd).1 (Int.natCast_nonneg s)
  have h4 := mul_le_mul_of_nonneg_right (abs_le.mp hd).2 (Int.natCast_nonneg s)
  have hk' : (2:ℤ)*s ≤ k := by exact_mod_cast hk
  rw [abs_le]
  constructor <;> linarith

def transfer (s k b l : ℕ) := ∀ x y p B, adjacent x y → stationed s b l x p B →
  ready s b l y B → force k b (1536^l) (stationed s b l y) p B

theorem first_transfer (hs : 0 < s) (hk : 2*s ≤ k) (hb : 4608*b + 1 < s^3) :
    transfer s k b 0 := by
  intro x y p B h hp hr
  obtain ⟨q,hq,hu,hn⟩ := spare hs hb hr p
  rw [pow_zero]
  exact ⟨q,small_step hs hk h hp hq hn,hu,fun _ _ _ => hq⟩

end

/-! ## Protecting the route -/

section
variable {s l b k n : ℕ} {x y p q : Site} {B : Board}

theorem time_bound (b l : ℕ) (h : n ≤ 1536) :
    b * (1536^l * n) ≤ budget b (l+1) := by
  rw [budget, pow_succ]
  exact Nat.mul_le_mul_left b (Nat.mul_le_mul_left _ h)

/-- During any prefix the extra mass fits within the reserved budget, so
each planned landing cube is still available when its turn comes. -/
theorem follow (hl : transfer s k b l) (hp : stationed s b l x p B)
    (hw : Walk (fun z => mass s l z B ≤ 2 * budget b (l+1)) n x y) (hn : n ≤ 1536) :
    force k b (1536^l * n) (stationed s b l y) p B := by
  induction hw with
  | nil => rw [Nat.mul_zero,force]; exact hp
  | @snoc n x y z _ he ho ih =>
    rw [Nat.mul_succ, force_add]
    refine weaken (ih hp (by omega)) ?_
    intro q C hq hC
    apply hl _ _ _ _ he hq
    have hg := mass_grows s l z B C
    have hh := hC.trans (time_bound b l (by omega))
    unfold ready
    omega

theorem next_transfer (hb : 0 < b) (hl : transfer s k b l) :
    transfer s k b (l+1) := by
  intro x y p B h hp hr
  rw [stationed] at hp
  obtain ⟨hm,a,ha,hp⟩ := hp
  have ht := budget_pos hb (l+1)
  have hF : (bad s l x B (2 * budget b (l+1))).card ≤ 4608 := by
    apply bad_count (by positivity)
    rw [budget_succ b (l+1)] at hm
    omega
  have hG : (bad s l y B (budget b (l+1))).card ≤ 4608 := by
    apply bad_count ht
    have he := hr
    unfold ready at he
    rw [budget_succ b (l+1)] at he
    omega
  obtain ⟨c,hc⟩ := clear_exists hG
  have hw : Walk (fun z => mass s l z B ≤ 2 * budget b (l+1))
      1536 (child x a) (child y c) := by
    refine route h hF hG ha hc ?_ ?_
    · exact fun u hu => le_of_not_gt (mt (bad_iff u).mpr hu)
    · intro u hu
      rw [bad_iff] at hu
      omega
  rw [pow_succ]
  refine weaken (follow hl hp hw le_rfl) fun q C hq hC => ?_
  exact station_after hr hc (hC.trans (time_bound b l le_rfl)) hq

theorem transfers (hb : 0 < b) (hs : 0 < s) (hk : 2*s ≤ k) (h : 4608*b + 1 < s^3)
    (l : ℕ) : transfer s k b l := by
  induction l with
  | zero => exact first_transfer hs hk h
  | succ _ ih => exact next_transfer hb ih

end

/-! ## Infinite survival and equal ratios -/

section
variable {s k b : ℕ}

theorem clear_empty (a : Idx) : Clear ∅ a :=
  ⟨fun _ _ _ => Finset.notMem_empty _,fun _ => by simp [plane]⟩

theorem at_start (s b l : ℕ) : stationed s b l 0 0 ∅ := by
  induction l with
  | zero =>
    rw [stationed]
    funext d
    simp [cell]
  | succ l ih =>
    rw [stationed]
    refine ⟨by simp [mass,fiber],0,?_,?_⟩
    · simpa only [bad,Finset.image_empty,Finset.filter_empty] using clear_empty 0
    · have hz : child 0 0 = 0 := by funext d; simp [child]
      rwa [hz]

theorem cubic_win (hb : 0 < b) (hs : 0 < s) (hk : 2*s ≤ k) (h : 4608*b + 1 < s^3) :
    wins k b := by
  apply win_of_live
  intro n
  have h0 : adjacent 0 0 := ⟨0,off_self _ _,by simp⟩
  have hr : ready s b n 0 ∅ := by simp [ready, mass, fiber]
  have hw := transfers hb hs hk h n 0 0 0 ∅ h0 (at_start s b n) hr
  have he : live k b (1536^n) 0 ∅ := weaken hw (fun _ _ _ _ => trivial)
  exact shorter he (Nat.lt_pow_self (by norm_num : 1 < 1536)).le

theorem scaled_win (hb : 26 ≤ b) : wins (256*b) ((256*b)*b) := by
  have hb' : 0 < b := by omega
  apply cubic_win (s := 128*b) (by positivity) (by positivity) (by omega)
  have hh : b^2 ≤ b^3 := Nat.pow_le_pow_right hb' (by omega)
  nlinarith [show 1 ≤ b^2 by exact Nat.one_le_pow _ _ hb']

end

end BiasedGame

open BiasedGame

theorem OMA.solution : type_of% @OMA.S_mo_245125.main := by
  exact ⟨fun _ _ _ hb hs hk h => cubic_win hb hs hk h,
    fun _ hb => ⟨lose_one hb,scaled_win hb⟩⟩
