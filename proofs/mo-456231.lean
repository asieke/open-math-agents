import Mathlib

/-!
# The common theory of graph categories in a descending ultrapower tower

Source: https://mathoverflow.net/questions/456231/a-system-with-distinct-infinite-cardinalities-but-no-best-version-of-mathbb
Credit: @Cameron-Lyons

An infinitary axiomatization, with one kind of countably branching
rule and finitary local checks. Equivalently one can use well-founded
proof search trees. No recursively enumerable claim is intended.

Use the arrows-only language of categories, with composition as a
ternary relation. Identity arrows represent the objects. We give the
stage diagram in ordinary relational first-order logic. A single type
is to be omitted: every arrow in the limit has to occur at some stage
-n. The corresponding origin queries below have answers in ℕ.

The proof system uses a list of questions with numeric answers.
Truth is coded by a nonzero number. A witness answer names a possible
witness if an existential holds. A stage answer supplies an origin for
an element. Test lists the local constraints, each looking at at most
three answers. To refute, exhibit a local contradiction or ask any
question and refute every possible answer. As an inductive definition
this uses only well-founded derivations. The leaves involve finite
syntax and arithmetic, with no oracle for truth, models or consistency.
-/

namespace OMA.S_mo_456231

open Set Function
open scoped Classical

noncomputable section

inductive Tag
  | stage (z : ℤ)
  | mem (z : ℤ)
  | ultra (z : ℤ)
  | projection (z : ℤ)
  | image (z : ℤ)
  | limit
  | comp
  deriving Countable

/-- Ternary relations suffice, with repeated arguments for smaller arity. -/
inductive F
  | atom (r : Tag) (i j k : ℕ)
  | eq (i j : ℕ)
  | neg (a : F)
  | conj (a b : F)
  | ex (i : ℕ) (a : F)
  deriving Countable

abbrev Structure (D : Type) := Tag → D → D → D → Prop

def eval {D : Type} (M : Structure D) : F → (ℕ → D) → Prop
  | .atom r i j k, v => M r (v i) (v j) (v k)
  | .eq i j, v => v i = v j
  | .neg a, v => ¬eval M a v
  | .conj a b, v => eval M a v ∧ eval M b v
  | .ex i a, v => ∃ x, eval M a (update v i x)

abbrev Env := List (ℕ × ℕ)

def look : Env → ℕ → ℕ
  | [], _ => 0
  | (i,x) :: l, j => if j = i then x else look l j

inductive Ask
  | truth (a : F) (e : Env)
  | witness (i : ℕ) (a : F) (e : Env)
  | origin (x : ℕ)
  deriving Countable

open Ask

/-- An atom is looked up with its arguments in the first three slots. -/
def relKey (r : Tag) (x y z : ℕ) :=
  truth (.atom r 0 1 2) [(0,x),(1,y),(2,z)]

inductive Test (T : Set F) (cover : ℕ → F) :
    Ask → Ask → Ask → (ℕ → ℕ → ℕ → Prop) → Prop
  | base (f : F) (h : f ∈ T) :
    Test T cover (truth f []) (truth f []) (truth f []) (fun a _ _ => a ≠ 0)
  | atom (r : Tag) (i j k : ℕ) (e : Env) :
    Test T cover (truth (.atom r i j k) e) (relKey r (look e i) (look e j) (look e k))
      (truth (.atom r i j k) e) (fun a b _ => (a ≠ 0 ↔ b ≠ 0))
  | eq (i j : ℕ) (e : Env) :
    Test T cover (truth (.eq i j) e) (truth (.eq i j) e) (truth (.eq i j) e)
      (fun a _ _ => (a ≠ 0 ↔ look e i = look e j))
  | neg (f : F) (e : Env) :
    Test T cover (truth (.neg f) e) (truth f e) (truth f e)
      (fun a b _ => (a ≠ 0 ↔ ¬b ≠ 0))
  | conj (f g : F) (e : Env) :
    Test T cover (truth (.conj f g) e) (truth f e) (truth g e)
      (fun a b c => (a ≠ 0 ↔ b ≠ 0 ∧ c ≠ 0))
  | give (i : ℕ) (f : F) (e : Env) (x : ℕ) :
    Test T cover (truth (.ex i f) e) (witness i f e) (truth f ((i,x)::e))
      (fun a b c => a ≠ 0 → b = x → c ≠ 0)
  | take (i : ℕ) (f : F) (e : Env) (x : ℕ) :
    Test T cover (truth (.ex i f) e) (truth f ((i,x)::e)) (truth f ((i,x)::e))
      (fun a b _ => b ≠ 0 → a ≠ 0)
  | belongs (x n : ℕ) :
    Test T cover (origin x) (truth (cover n) [(0,x)]) (origin x)
      (fun a b _ => a = n → b ≠ 0)

abbrev Sheet := List (Ask × ℕ)

inductive Refuted (T : Set F) (cover : ℕ → F) : Sheet → Prop
  | clash {s : Sheet} {q : Ask} {i j : ℕ} :
      (q,i) ∈ s → (q,j) ∈ s → i ≠ j → Refuted T cover s
  | fail {s : Sheet} {q r t : Ask} {i j k : ℕ} {p : ℕ → ℕ → ℕ → Prop} :
      Test T cover q r t p → (q,i) ∈ s → (r,j) ∈ s → (t,k) ∈ s →
        ¬p i j k → Refuted T cover s
  | ask {s : Sheet} (q : Ask) :
      (∀ n : ℕ, Refuted T cover ((q,n)::s)) → Refuted T cover s

/-- The distinguished point supplies the default value for free variables.
The closed sentences do not use it. The covering formulas use slot zero. -/
def meets {D : Type} (M : Structure D) (d : D) (T : Set F) (cover : ℕ → F) :=
  (∀ f ∈ T, eval M f (fun _ => d)) ∧
  ∀ x, ∃ n, eval M (cover n) (update (fun _ => d) 0 x)

def calculus : Prop :=
  ∀ (T : Set F) (cover : ℕ → F),
    (Refuted T cover [] ↔ ∀ (D : Type) [Infinite D] (M : Structure D) (d : D),
      ¬meets M d T cover) ∧
    (¬Refuted T cover [] ↔ ∃ M : Structure ℕ, meets M 0 T cover)

/-! ## A first-order presentation of the tower

Expression builders take the next fresh variable as an argument. There
are no function symbols and equality is actual equality. Sorts are
unary predicates, so variables of different sorts need not be disjoint. -/

abbrev E := ℕ → F
def rel (r : Tag) (x y z : ℕ) : E := fun _ => .atom r x y z
def same (x y : ℕ) : E := fun _ => .eq x y
def no (f : E) : E := fun n => .neg (f n)
def both (f g : E) : E := fun n => .conj (f n) (g n)
def implies (f g : E) := no (both f (no g))
def iffE (f g : E) := both (implies f g) (implies g f)
def either (f g : E) := implies (no f) g
def someE (f : ℕ → E) : E := fun n => .ex n (f n (n+1))
def eachE (f : ℕ → E) := no (someE fun x => no (f x))

def region (z : ℤ) (x : ℕ) := rel (.stage z) x x x
def member (z : ℤ) (x a : ℕ) := rel (.mem z) x a a
def flagged (z : ℤ) (x : ℕ) := rel (.ultra z) x x x
def projects (z : ℤ) (f y : ℕ) := rel (.projection z) f y y
def shownAt (z : ℤ) (a x : ℕ) := rel (.image z) a x x
def arrowIn (x : ℕ) := rel .limit x x x
def compose (x y z : ℕ) := rel .comp x y z

def someM (z : ℤ) (f : ℕ → E) := someE fun x => both (region z x) (f x)
def eachM (z : ℤ) (f : ℕ → E) := eachE fun x => implies (region z x) (f x)
def uniqueM (z : ℤ) (f : ℕ → E) :=
  someM z fun x => both (f x) (eachM z fun y => implies (f y) (same x y))
def someIn (z : ℤ) (a : ℕ) (f : ℕ → E) := someM z fun x => both (member z x a) (f x)
def eachIn (z : ℤ) (a : ℕ) (f : ℕ → E) := eachM z fun x => implies (member z x a) (f x)

def specifies (z : ℤ) (b : ℕ) (f : ℕ → E) :=
  eachM z fun x => iffE (member z x b) (f x)
def sub (z : ℤ) (a b : ℕ) := eachIn z a fun x => member z x b
def inhabitedM (z : ℤ) (a : ℕ) := someIn z a fun x => same x x
def emptyM (z : ℤ) (a : ℕ) := no (inhabitedM z a)
def unordered (z : ℤ) (p x y : ℕ) :=
  specifies z p fun t => either (same t x) (same t y)
def pair (z : ℤ) (p x y : ℕ) :=
  someM z fun u => someM z fun v =>
    both (unordered z u x x) (both (unordered z v x y) (unordered z p u v))
def entry (z : ℤ) (f x y : ℕ) := someIn z f fun p => pair z p x y
def mapFrom (z : ℤ) (f a : ℕ) :=
  both (eachIn z a fun x => uniqueM z fun y => entry z f x y)
    (eachIn z f fun p => someIn z a fun x => someM z fun y => pair z p x y)
def inductiveM (z : ℤ) (a : ℕ) :=
  both (someIn z a (emptyM z))
    (eachIn z a fun x => someIn z a fun y =>
      specifies z y fun t => either (member z t x) (same t x))
def omegaM (z : ℤ) (a : ℕ) :=
  both (inductiveM z a) (eachM z fun b => implies (inductiveM z b) (sub z a b))

/-- In the two schemes the atomic predicate denotes membership.
Slots 0,1 are respectively argument and value in replacement. -/
def setPart (z : ℤ) : F → (ℕ → ℕ) → E
  | .atom _ i j _, v => member z (v i) (v j)
  | .eq i j, v => same (v i) (v j)
  | .neg f, v => no (setPart z f v)
  | .conj f g, v => both (setPart z f v) (setPart z g v)
  | .ex i f, v => someM z fun x => setPart z f (update v i x)

def parameters (z : ℤ) : ℕ → (List ℕ → E) → E
  | 0, f => f []
  | n+1, f => eachM z fun a => parameters z n fun l => f (a :: l)

def separateE (z : ℤ) (n : ℕ) (f : F) :=
  parameters z n fun l => eachM z fun a => someM z fun b =>
    specifies z b fun x => both (member z x a) (setPart z f fun i => (x::l).getD i x)

def replaceE (z : ℤ) (n : ℕ) (f : F) :=
  parameters z n fun l =>
    let r (x y : ℕ) := setPart z f fun i => (x::y::l).getD i x
    eachM z fun a => implies (eachIn z a fun x => uniqueM z (r x))
      (someM z fun b => specifies z b fun y => someIn z a fun x => r x y)

def setTheory (z : ℤ) : List E :=
  [eachM z fun a => eachM z fun b => implies (specifies z a fun t => member z t b) (same a b),
   eachM z fun x => eachM z fun y => someM z fun p => unordered z p x y,
   eachM z fun a => someM z fun b => specifies z b fun x =>
     someIn z a fun t => member z x t,
   eachM z fun a => someM z fun b => specifies z b fun x => sub z x a,
   someM z (inductiveM z),
   eachM z fun a => implies (inhabitedM z a)
     (someIn z a fun x => eachIn z x fun y => no (member z y a)),
   eachM z fun a => implies (eachIn z a (inhabitedM z))
     (someM z fun f => both (mapFrom z f a)
       (eachIn z a fun x => someIn z x fun y => entry z f x y))]

/-- The ultrafilter is a set in its stage. All functions used to
form a successor model are internal functions on internal ω. -/
def ultraLaws (z : ℤ) (w u : ℕ) : List E :=
  [eachIn z u fun a => both (sub z a w) (inhabitedM z a),
   eachIn z u fun a => eachIn z a fun x => someIn z a fun y => no (same x y),
   eachIn z u fun a => eachIn z u fun b =>
     someIn z u fun s => both (sub z s a) (sub z s b),
   eachIn z u fun a => eachM z fun b =>
     implies (both (sub z a b) (sub z b w)) (member z b u),
   eachM z fun a => implies (sub z a w)
     (either (member z a u) (someIn z u fun b => eachIn z b fun x => no (member z x a)))]

def almost (z : ℤ) (u : ℕ) (f : ℕ → E) :=
  someIn z u fun a => eachIn z a f

def liftPair (z : ℤ) (u f g : ℕ) (p : ℕ → ℕ → E) :=
  almost z u fun i => someM z fun x => someM z fun y =>
    both (entry z f i x) (both (entry z g i y) (p x y))

def quotientLaws (z : ℤ) (w u : ℕ) : List E :=
  [eachM z fun f => iffE (mapFrom z f w) (someM (z+1) fun y => projects z f y),
   eachM (z+1) fun x => someM z fun f => projects z f x,
   eachM z fun f => eachM z fun g => eachM (z+1) fun x => eachM (z+1) fun y =>
     implies (both (projects z f x) (projects z g y))
       (both (iffE (same x y) (liftPair z u f g same))
         (iffE (member (z+1) x y) (liftPair z u f g (member z)))),
   eachM z fun f => eachM (z+1) fun x =>
     implies (projects z f x) (iffE (flagged (z+1) x) (almost z u fun i => entry z f i u))]

def atLevel (z : ℤ) : E :=
  both (uniqueM z (flagged z)) (someM z (omegaM z))

def towerLaws (z : ℤ) : List E :=
  let wrap (i : ℕ) := eachM z fun w => eachM z fun u =>
    implies (both (omegaM z w) (flagged z u))
      ((ultraLaws z w u ++ quotientLaws z w u).getD i (same u u))
  setTheory z ++ [atLevel z] ++ (List.range 9).map wrap

/-- A rank comparison via a rank function on a transitive set.
This allows Scott representatives for arbitrary internal ultrapower
elements, even when the entire equivalence class is proper. -/
def rankLE (z : ℤ) (x y : ℕ) :=
  someM z fun t => someM z fun r =>
    let trans := eachIn z t fun a => sub z a t
    let ranks := eachIn z t fun a => eachM z fun b => implies (entry z r a b)
      (specifies z b fun s => someIn z a fun c => someM z fun d =>
        both (entry z r c d) (either (same s d) (member z s d)))
    let cmp := someM z fun i => someM z fun j =>
      both (entry z r x i) (both (entry z r y j) (sub z i j))
    both (both (member z x t) (member z y t))
      (both trans (both (mapFrom z r t) (both ranks cmp)))

def scott (z : ℤ) (x b : ℕ) :=
  specifies z b fun f => both (projects z f x)
    (eachM z fun g => implies (projects z g x) (rankLE z f g))

/-- Objects are nonempty loopless directed graphs. A weak morphism
is a triple (source,target,function) preserving edges up to contraction. -/
def graph (z : ℤ) (g : ℕ) :=
  someM z fun v => someM z fun e =>
    both (pair z g v e) (both (inhabitedM z v)
      (eachIn z e fun p => someIn z v fun x => someIn z v fun y =>
        both (no (same x y)) (pair z p x y)))

def node (z : ℤ) (g x : ℕ) :=
  someM z fun v => someM z fun e => both (pair z g v e) (member z x v)

def edge (z : ℤ) (g x y : ℕ) :=
  someM z fun v => someM z fun e => both (pair z g v e) (entry z e x y)

def triple (z : ℤ) (a x y f : ℕ) :=
  someM z fun t => both (pair z a x t) (pair z t y f)

def weak (z : ℤ) (x y f : ℕ) :=
  let dom := someM z fun s => someM z fun t => both (pair z x s t) (mapFrom z f s)
  let ran := eachM z fun i => eachM z fun j => implies (entry z f i j) (node z y j)
  let hom := eachM z fun i => eachM z fun j => eachM z fun u => eachM z fun v =>
    implies (both (edge z x i j) (both (entry z f i u) (entry z f j v)))
      (either (same u v) (edge z y u v))
  both dom (both ran hom)

def arrow (z : ℤ) (a : ℕ) :=
  someM z fun x => someM z fun y => someM z fun f =>
    both (triple z a x y f) (both (graph z x) (both (graph z y) (weak z x y f)))

def localComp (z : ℤ) (a b c : ℕ) :=
  eachM z fun x => eachM z fun y => eachM z fun f =>
    implies (triple z a x y f) (someM z fun t => someM z fun g => someM z fun h =>
      both (triple z b y t g) (both (triple z c x t h)
        (eachM z fun i => eachM z fun j =>
          iffE (entry z h i j) (someM z fun k => both (entry z f i k) (entry z g k j)))))

/-- Transport vertices using Scott representatives. For arrows use
the same relabeling at both endpoints and on the graph of the map. -/
def downGraph (z : ℤ) (x a : ℕ) :=
  let total := eachM (z+1) fun i => implies (node (z+1) x i)
    (someM z fun u => both (node z a u) (scott z i u))
  let onto := eachM z fun u => implies (node z a u)
    (someM (z+1) fun i => both (node (z+1) x i) (scott z i u))
  let edges := eachM (z+1) fun i => eachM (z+1) fun j => eachM z fun u => eachM z fun v =>
    implies (both (scott z i u) (scott z j v)) (iffE (edge (z+1) x i j) (edge z a u v))
  both total (both onto edges)

def downArrow (z : ℤ) (b a : ℕ) :=
  someM (z+1) fun x => someM (z+1) fun y => someM (z+1) fun f =>
    someM z fun s => someM z fun t => someM z fun g =>
      let maps := eachM (z+1) fun i => eachM (z+1) fun j => eachM z fun u => eachM z fun v =>
        implies (both (scott z i u) (scott z j v)) (iffE (entry (z+1) f i j) (entry z g u v))
      both (both (triple (z+1) b x y f) (triple z a s t g))
        (both (downGraph z x s) (both (downGraph z y t) maps))

def anyArrow (z : ℤ) (f : ℕ → E) := eachM z fun a => implies (arrow z a) (f a)
def eachImage (z : ℤ) (a : ℕ) (f : ℕ → E) :=
  eachE fun x => implies (shownAt z a x) (f x)

def unionLaws (z : ℤ) : List E :=
  [anyArrow z fun a => someE fun x => shownAt z a x,
   anyArrow z fun a => eachImage z a arrowIn,
   anyArrow z fun a => anyArrow z fun b =>
     eachImage z a fun x => eachImage z b fun y => iffE (same a b) (same x y),
   anyArrow z fun a => anyArrow z fun b => anyArrow z fun c =>
     eachImage z a fun x => eachImage z b fun y => eachImage z c fun t =>
       iffE (localComp z a b c) (compose x y t),
   anyArrow (z+1) fun b => someM z fun a =>
     both (arrow z a) (both (downArrow z b a)
       (eachImage (z+1) b fun x => shownAt z a x))]

def originAt (n : ℕ) : F :=
  (implies (arrowIn 0)
    (someM (-(n:ℤ)) fun a => both (arrow (-(n:ℤ)) a) (shownAt (-(n:ℤ)) a 0))) 1

/-- Interpret a formula of the category of arrows. The sole relation
symbol is composition. For sentences the initial environment is unused. -/
def catPart : F → (ℕ → ℕ) → E
  | .atom _ i j k, v => compose (v i) (v j) (v k)
  | .eq i j, v => same (v i) (v j)
  | .neg f, v => no (catPart f v)
  | .conj f g, v => both (catPart f v) (catPart g v)
  | .ex i f, v => someE fun x => both (arrowIn x) (catPart f (update v i x))

def sentence (f : F) : F :=
  (eachE fun d => implies (arrowIn d) (catPart f fun _ => d)) 0

inductive Diagram : F → Prop
  | atStage (z : ℤ) (e : E) : e ∈ towerLaws z ++ unionLaws z → Diagram (e 0)
  | sep (z : ℤ) (n : ℕ) (f : F) : Diagram (separateE z n f 0)
  | repl (z : ℤ) (n : ℕ) (f : F) : Diagram (replaceE z n f 0)

def tower (D : Type) (M : Structure D) (d : D) :=
  meets M d {a | Diagram a} originAt

def search (f : F) := Refuted (insert (.neg (sentence f)) {a | Diagram a}) originAt []

/-- The same calculus with a predetermined order of questions. A
branch is discarded on the first finite inconsistency. -/
def conflict (T : Set F) (cover : ℕ → F) (s : Sheet) :=
  (∃ q i j, (q,i) ∈ s ∧ (q,j) ∈ s ∧ i ≠ j) ∨
  ∃ q r t i j k p, Test T cover q r t p ∧ (q,i) ∈ s ∧ (r,j) ∈ s ∧ (t,k) ∈ s ∧ ¬p i j k

def record (e : ℕ → Ask) (a : ℕ → ℕ) : ℕ → Sheet
  | 0 => []
  | n+1 => (e n,a n) :: record e a n

def barred (T : Set F) (cover : ℕ → F) (e : ℕ → Ask) :=
  ∀ a : ℕ → ℕ, ∃ n, conflict T cover (record e a n)

/-! ### Answer functions satisfying every local test -/

def Good (T : Set F) (C : ℕ → F) (A : Ask → ℕ) : Prop :=
  ∀ q r t p, Test T C q r t p → p (A q) (A r) (A t)

theorem not_refuted_of_good {T : Set F} {C : ℕ → F} {A : Ask → ℕ} (hA : Good T C A) :
    ∀ s : Sheet, Refuted T C s → ¬ (∀ x ∈ s, x.2 = A x.1) := by
  intro s h
  induction h with
  | clash h1 h2 hne =>
    intro hs
    exact hne ((hs _ h1).trans (hs _ h2).symm)
  | fail ht h1 h2 h3 hp =>
    intro hs
    apply hp
    have e1 := hs _ h1
    have e2 := hs _ h2
    have e3 := hs _ h3
    simp only at e1 e2 e3
    rw [e1, e2, e3]
    exact hA _ _ _ _ ht
  | ask q _ ih =>
    intro hs
    apply ih (A q)
    intro x hx
    rcases List.mem_cons.1 hx with rfl | hx
    · rfl
    · exact hs x hx

theorem not_refuted_nil_of_good {T : Set F} {C : ℕ → F} {A : Ask → ℕ} (hA : Good T C A) :
    ¬ Refuted T C [] :=
  fun h => not_refuted_of_good hA [] h (by simp)

theorem look_cons (i x : ℕ) (e : Env) : look ((i, x) :: e) = update (look e) i x := by
  funext j
  simp only [look, Function.update_apply]

theorem ite_ne (P : Prop) [Decidable P] : ((if P then 1 else 0 : ℕ) ≠ 0) ↔ P := by
  split_ifs with h <;> simp [h]

/-! ### Branches along an enumeration -/

theorem exists_step {T : Set F} {C : ℕ → F} {s : Sheet} (h : ¬ Refuted T C s) (q : Ask) :
    ∃ n, ¬ Refuted T C ((q, n) :: s) := by
  by_contra hc
  push Not at hc
  exact h (Refuted.ask q hc)

def seqS (T : Set F) (C : ℕ → F) (e : ℕ → Ask) (h0 : ¬ Refuted T C []) :
    ℕ → {s : Sheet // ¬ Refuted T C s}
  | 0 => ⟨[], h0⟩
  | n + 1 =>
    ⟨(e n, Classical.choose (exists_step (seqS T C e h0 n).2 (e n))) :: (seqS T C e h0 n).1,
      Classical.choose_spec (exists_step (seqS T C e h0 n).2 (e n))⟩

def seqA (T : Set F) (C : ℕ → F) (e : ℕ → Ask) (h0 : ¬ Refuted T C []) (n : ℕ) : ℕ :=
  Classical.choose (exists_step (seqS T C e h0 n).2 (e n))

theorem record_seqA (T : Set F) (C : ℕ → F) (e : ℕ → Ask) (h0 : ¬ Refuted T C []) :
    ∀ n, record e (seqA T C e h0) n = (seqS T C e h0 n).1
  | 0 => rfl
  | n + 1 => by
    simp only [record, record_seqA T C e h0 n, seqS, seqA]

theorem refuted_of_conflict {T : Set F} {C : ℕ → F} {s : Sheet} (h : conflict T C s) :
    Refuted T C s := by
  rcases h with ⟨q, i, j, h1, h2, hne⟩ | ⟨q, r, t, i, j, k, p, ht, h1, h2, h3, hp⟩
  · exact Refuted.clash h1 h2 hne
  · exact Refuted.fail ht h1 h2 h3 hp

theorem mem_record (e : ℕ → Ask) (a : ℕ → ℕ) {m n : ℕ} (h : m < n) :
    (e m, a m) ∈ record e a n := by
  induction n with
  | zero => omega
  | succ n ih =>
    simp only [record, List.mem_cons]
    rcases Nat.lt_succ_iff_lt_or_eq.1 h with h | h
    · exact Or.inr (ih h)
    · subst h; exact Or.inl rfl

theorem good_of_unbarred {T : Set F} {C : ℕ → F} {e : ℕ → Ask} (he : Surjective e)
    {a : ℕ → ℕ} (ha : ∀ n, ¬ conflict T C (record e a n)) :
    Good T C (fun q => a (Classical.choose (he q))) := by
  intro q r t p ht
  by_contra hp
  let m1 := Classical.choose (he q)
  let m2 := Classical.choose (he r)
  let m3 := Classical.choose (he t)
  have h1 : e m1 = q := Classical.choose_spec (he q)
  have h2 : e m2 = r := Classical.choose_spec (he r)
  have h3 : e m3 = t := Classical.choose_spec (he t)
  apply ha (m1 + m2 + m3 + 1)
  right
  refine ⟨q, r, t, a m1, a m2, a m3, p, ht, ?_, ?_, ?_, hp⟩
  · rw [← h1]; exact mem_record e a (by omega)
  · rw [← h2]; exact mem_record e a (by omega)
  · rw [← h3]; exact mem_record e a (by omega)

theorem good_of_not_refuted {T : Set F} {C : ℕ → F} (h0 : ¬ Refuted T C []) :
    ∃ A, Good T C A := by
  haveI : Nonempty Ask := ⟨.origin 0⟩
  obtain ⟨e, he⟩ := exists_surjective_nat Ask
  refine ⟨_, good_of_unbarred he (a := seqA T C e h0) fun n hc => ?_⟩
  have := refuted_of_conflict hc
  rw [record_seqA] at this
  exact (seqS T C e h0 n).2 this

theorem refuted_iff_barred {T : Set F} {C : ℕ → F} {e : ℕ → Ask} (he : Surjective e) :
    Refuted T C [] ↔ barred T C e := by
  constructor
  · intro hr
    by_contra hb
    unfold barred at hb
    push Not at hb
    obtain ⟨a, ha⟩ := hb
    exact not_refuted_nil_of_good (good_of_unbarred he ha) hr
  · intro hb
    by_contra h0
    obtain ⟨n, hn⟩ := hb (seqA T C e h0)
    have := refuted_of_conflict hn
    rw [record_seqA] at this
    exact (seqS T C e h0 n).2 this

/-! ### The term model of a good answer function -/

def MA (A : Ask → ℕ) : Structure ℕ := fun r x y z => A (relKey r x y z) ≠ 0

theorem truth_good {T : Set F} {C : ℕ → F} {A : Ask → ℕ} (hA : Good T C A) (f : F) :
    ∀ e : Env, A (.truth f e) ≠ 0 ↔ eval (MA A) f (look e) := by
  induction f with
  | atom r i j k =>
    intro e
    exact hA _ _ _ _ (Test.atom r i j k e)
  | eq i j =>
    intro e
    exact hA _ _ _ _ (Test.eq i j e)
  | neg f ih =>
    intro e
    have := hA _ _ _ _ (Test.neg f e)
    rw [this, ih e]
    rfl
  | conj f g ihf ihg =>
    intro e
    have := hA _ _ _ _ (Test.conj f g e)
    rw [this, ihf e, ihg e]
    rfl
  | ex i f ih =>
    intro e
    show _ ↔ ∃ x, eval (MA A) f (update (look e) i x)
    constructor
    · intro h
      have g := hA _ _ _ _ (Test.give i f e (A (.witness i f e)))
      refine ⟨A (.witness i f e), ?_⟩
      rw [← look_cons]
      exact (ih _).1 (g h rfl)
    · rintro ⟨x, hx⟩
      have g := hA _ _ _ _ (Test.take i f e x)
      apply g
      rw [ih, look_cons]
      exact hx

theorem meets_of_good {T : Set F} {C : ℕ → F} {A : Ask → ℕ} (hA : Good T C A) :
    meets (MA A) 0 T C := by
  constructor
  · intro f hf
    have h := (truth_good hA f []).1 (hA _ _ _ _ (Test.base f hf))
    have : look [] = fun _ => 0 := funext fun _ => rfl
    rwa [this] at h
  · intro x
    refine ⟨A (.origin x), ?_⟩
    have g := hA _ _ _ _ (Test.belongs (T := T) (cover := C) x (A (.origin x)))
    have h := (truth_good hA _ _).1 (g rfl)
    have : look [(0, x)] = update (fun _ => 0) 0 x := by
      funext j
      simp only [look, Function.update_apply]
    rwa [this] at h

/-! ### Soundness: answers read off a countable witness-closed set -/

section Hull

variable {D : Type} (M : Structure D) (d : D)

def ansOf (ι : ℕ → D) (wit : ℕ → F → Env → ℕ) (orig : ℕ → ℕ) : Ask → ℕ
  | .truth f e => if eval M f (ι ∘ look e) then 1 else 0
  | .witness i f e => wit i f e
  | .origin x => orig x

theorem good_ansOf {T : Set F} {C : ℕ → F} (ι : ℕ → D) (wit : ℕ → F → Env → ℕ)
    (orig : ℕ → ℕ) (hinj : Injective ι) (h0 : ι 0 = d)
    (hT : ∀ f ∈ T, eval M f (fun _ => d))
    (hwit : ∀ i f e, (∃ y, eval M f (update (ι ∘ look e) i y)) →
      eval M f (update (ι ∘ look e) i (ι (wit i f e))))
    (horig : ∀ x, eval M (C (orig x)) (update (fun _ => d) 0 (ι x))) :
    Good T C (ansOf M ι wit orig) := by
  intro q r t p h
  cases h with
  | base f hf =>
    show (if eval M f (ι ∘ look []) then 1 else 0) ≠ 0
    have : ι ∘ look [] = fun _ => d := funext fun _ => h0
    rw [ite_ne, this]
    exact hT f hf
  | atom r i j k e =>
    show ((if eval M (.atom r i j k) (ι ∘ look e) then 1 else 0) ≠ 0 ↔
      (if eval M (.atom r 0 1 2) (ι ∘ look [(0, look e i), (1, look e j), (2, look e k)])
        then 1 else 0) ≠ 0)
    rw [ite_ne, ite_ne]
    simp [eval, look]
  | eq i j e =>
    show ((if eval M (.eq i j) (ι ∘ look e) then 1 else 0) ≠ 0 ↔ look e i = look e j)
    rw [ite_ne]
    simp [eval, hinj.eq_iff]
  | neg f e =>
    show ((if eval M (.neg f) (ι ∘ look e) then 1 else 0) ≠ 0 ↔
      ¬ (if eval M f (ι ∘ look e) then 1 else 0) ≠ 0)
    rw [ite_ne, ite_ne]
    rfl
  | conj f g e =>
    show ((if eval M (.conj f g) (ι ∘ look e) then 1 else 0) ≠ 0 ↔
      (if eval M f (ι ∘ look e) then 1 else 0) ≠ 0 ∧
        (if eval M g (ι ∘ look e) then 1 else 0) ≠ 0)
    rw [ite_ne, ite_ne, ite_ne]
    rfl
  | give i f e x =>
    show ((if eval M (.ex i f) (ι ∘ look e) then 1 else 0) ≠ 0 → wit i f e = x →
      (if eval M f (ι ∘ look ((i, x) :: e)) then 1 else 0) ≠ 0)
    rw [ite_ne, ite_ne]
    intro ha hb
    subst hb
    rw [look_cons, Function.comp_update]
    exact hwit i f e ha
  | take i f e x =>
    show ((if eval M f (ι ∘ look ((i, x) :: e)) then 1 else 0) ≠ 0 →
      (if eval M (.ex i f) (ι ∘ look e) then 1 else 0) ≠ 0)
    rw [ite_ne, ite_ne, look_cons, Function.comp_update]
    intro hb
    exact ⟨ι x, hb⟩
  | belongs x n =>
    show (orig x = n → (if eval M (C n) (ι ∘ look [(0, x)]) then 1 else 0) ≠ 0)
    intro hx
    subst hx
    rw [ite_ne]
    have : ι ∘ look [(0, x)] = update (fun _ => d) 0 (ι x) := by
      funext j
      by_cases hj : j = 0
      · subst hj; simp [look]
      · simp [look, hj, h0, Function.update_apply]
    rw [this]
    exact horig x

def lookD : List (ℕ × D) → ℕ → D
  | [], _ => d
  | (i, x) :: l, j => if j = i then x else lookD l j

def W (f : F) (i : ℕ) (v : ℕ → D) : D :=
  if h : ∃ x, eval M f (update v i x) then h.choose else d

theorem W_spec {f : F} {i : ℕ} {v : ℕ → D} (h : ∃ x, eval M f (update v i x)) :
    eval M f (update v i (W M d f i v)) := by
  unfold W
  rw [dif_pos h]
  exact h.choose_spec

variable [Infinite D]

def stage : ℕ → Set D
  | 0 => insert d (range (Infinite.natEmbedding D))
  | k + 1 => stage k ∪ range (fun x : F × ℕ × List (ℕ × stage k) =>
      W M d x.1 x.2.1 (lookD d (x.2.2.map fun p => (p.1, p.2.val))))

theorem stage_countable : ∀ k, (stage M d k).Countable
  | 0 => (countable_range _).insert d
  | k + 1 => by
    haveI := (stage_countable k).to_subtype
    exact (stage_countable k).union (countable_range _)

theorem stage_mono : Monotone (stage M d) :=
  monotone_nat_of_le_succ fun _ => subset_union_left

def hull : Set D := ⋃ k, stage M d k

theorem lift_list (s : Set D) : ∀ l : List (ℕ × D), (∀ p ∈ l, p.2 ∈ s) →
    ∃ l' : List (ℕ × s), l'.map (fun p => (p.1, p.2.val)) = l
  | [], _ => ⟨[], rfl⟩
  | p :: l, h => by
    obtain ⟨l', hl'⟩ := lift_list s l (fun q hq => h q (List.mem_cons_of_mem _ hq))
    exact ⟨(p.1, ⟨p.2, h p (by simp)⟩) :: l', by simp [hl']⟩

theorem list_in_stage : ∀ l : List (ℕ × D), (∀ p ∈ l, p.2 ∈ hull M d) →
    ∃ k, ∀ p ∈ l, p.2 ∈ stage M d k
  | [], _ => ⟨0, by simp⟩
  | p :: l, h => by
    obtain ⟨k1, hk1⟩ := mem_iUnion.1 (h p (by simp))
    obtain ⟨k2, hk2⟩ := list_in_stage l (fun q hq => h q (List.mem_cons_of_mem _ hq))
    refine ⟨max k1 k2, fun q hq => ?_⟩
    rcases List.mem_cons.1 hq with rfl | hq
    · exact stage_mono M d (le_max_left _ _) hk1
    · exact stage_mono M d (le_max_right _ _) (hk2 q hq)

theorem W_mem (l : List (ℕ × D)) (h : ∀ p ∈ l, p.2 ∈ hull M d) (f : F) (i : ℕ) :
    W M d f i (lookD d l) ∈ hull M d := by
  obtain ⟨k, hk⟩ := list_in_stage M d l h
  obtain ⟨l', hl'⟩ := lift_list (stage M d k) l hk
  refine mem_iUnion.2 ⟨k + 1, ?_⟩
  simp only [stage]
  right
  exact ⟨(f, i, l'), by simp only [hl']⟩

theorem hull_countable : (hull M d).Countable := countable_iUnion (stage_countable M d)

theorem d_mem_hull : d ∈ hull M d := mem_iUnion.2 ⟨0, by simp [stage]⟩

theorem hull_infinite : (hull M d).Infinite :=
  (Set.infinite_range_of_injective (Infinite.natEmbedding D).injective).mono
    (fun _ hx => mem_iUnion.2 ⟨0, by simp only [stage]; exact Or.inr hx⟩)

theorem good_of_meets {T : Set F} {C : ℕ → F} (hm : meets M d T C) : ∃ A, Good T C A := by
  haveI : Countable (hull M d) := (hull_countable M d).to_subtype
  haveI : Infinite (hull M d) := (hull_infinite M d).to_subtype
  letI : Encodable (hull M d) := Encodable.ofCountable _
  letI : Denumerable (hull M d) := Denumerable.ofEncodableOfInfinite _
  let φ : hull M d ≃ ℕ := Denumerable.eqv _
  let ψ : hull M d ≃ ℕ := φ.trans (Equiv.swap (φ ⟨d, d_mem_hull M d⟩) 0)
  have hψ : ψ ⟨d, d_mem_hull M d⟩ = 0 := by simp [ψ]
  let ι : ℕ → D := fun n => (ψ.symm n).val
  have h0 : ι 0 = d := by
    simp only [ι]
    rw [← hψ, Equiv.symm_apply_apply]
  have hinj : Injective ι := fun a b h => ψ.symm.injective (Subtype.ext h)
  have hlook : ∀ e : Env, ι ∘ look e = lookD d (e.map fun p => (p.1, ι p.2)) := by
    intro e
    induction e with
    | nil => funext j; simp [look, lookD, h0]
    | cons p e ih =>
      obtain ⟨i, x⟩ := p
      funext j
      show ι (look ((i, x) :: e) j) = lookD d ((i, ι x) :: e.map fun p => (p.1, ι p.2)) j
      simp only [look, lookD]
      split_ifs
      · rfl
      · exact congrFun ih j
  have hW : ∀ i f (e : Env), W M d f i (ι ∘ look e) ∈ hull M d := by
    intro i f e
    rw [hlook]
    refine W_mem M d _ ?_ f i
    intro p hp
    obtain ⟨q, _, rfl⟩ := List.mem_map.1 hp
    exact (ψ.symm q.2).2
  let wit : ℕ → F → Env → ℕ := fun i f e => ψ ⟨W M d f i (ι ∘ look e), hW i f e⟩
  let orig : ℕ → ℕ := fun x => Classical.choose (hm.2 (ι x))
  refine ⟨ansOf M ι wit orig, good_ansOf M d ι wit orig hinj h0 hm.1 ?_ ?_⟩
  · intro i f e hex
    have : ι (wit i f e) = W M d f i (ι ∘ look e) := by
      simp only [ι, wit, Equiv.symm_apply_apply]
    rw [this]
    exact W_spec M d hex
  · intro x
    exact Classical.choose_spec (hm.2 (ι x))

end Hull

theorem calculus_holds : calculus := by
  intro T C
  constructor
  · constructor
    · intro hr D _ M d hm
      obtain ⟨A, hA⟩ := good_of_meets M d hm
      exact not_refuted_nil_of_good hA hr
    · intro h
      by_contra hr
      obtain ⟨A, hA⟩ := good_of_not_refuted hr
      exact h ℕ (MA A) 0 (meets_of_good hA)
  · constructor
    · intro hr
      obtain ⟨A, hA⟩ := good_of_not_refuted hr
      exact ⟨MA A, meets_of_good hA⟩
    · rintro ⟨M, hm⟩
      obtain ⟨A, hA⟩ := good_of_meets M 0 hm
      exact not_refuted_nil_of_good hA

theorem meets_insert {D : Type} (M : Structure D) (d : D) (g : F) (T : Set F) (C : ℕ → F) :
    meets M d (insert g T) C ↔ eval M g (fun _ => d) ∧ meets M d T C := by
  unfold meets
  simp only [Set.mem_insert_iff, forall_eq_or_imp]
  tauto

theorem main' :
    calculus ∧
    (∀ (T : Set F) (C : ℕ → F) (e : ℕ → Ask), Surjective e →
      (Refuted T C [] ↔ barred T C e)) ∧ ∀ f : F,
      (search f ↔ ∀ (D : Type) [Infinite D] (M : Structure D) (d : D),
        tower D M d → eval M (sentence f) (fun _ => d)) ∧
      (¬search f ↔ ∃ M : Structure ℕ, tower ℕ M 0 ∧ ¬eval M (sentence f) (fun _ => 0)) := by
  refine ⟨calculus_holds, fun T C e he => refuted_iff_barred he, fun f => ?_⟩
  obtain ⟨h1, h2⟩ := calculus_holds (insert (.neg (sentence f)) {a | Diagram a}) originAt
  constructor
  · unfold search
    rw [h1]
    constructor
    · intro h D _ M d ht
      by_contra hn
      exact h D M d ((meets_insert M d _ _ _).2 ⟨hn, ht⟩)
    · intro h D _ M d hm
      rw [meets_insert] at hm
      exact hm.1 (h D M d hm.2)
  · unfold search
    rw [h2]
    constructor
    · rintro ⟨M, hm⟩
      rw [meets_insert] at hm
      exact ⟨M, hm.2, hm.1⟩
    · rintro ⟨M, ht, hn⟩
      exact ⟨M, (meets_insert M 0 _ _ _).2 ⟨hn, ht⟩⟩

theorem main :
    calculus ∧
    (∀ (T : Set F) (C : ℕ → F) (e : ℕ → Ask), Surjective e →
      (Refuted T C [] ↔ barred T C e)) ∧ ∀ f : F,
      (search f ↔ ∀ (D : Type) [Infinite D] (M : Structure D) (d : D),
        tower D M d → eval M (sentence f) (fun _ => d)) ∧
      (¬search f ↔ ∃ M : Structure ℕ, tower ℕ M 0 ∧ ¬eval M (sentence f) (fun _ => 0)) := by
  exact main'

end

end OMA.S_mo_456231
