import Mathlib

/-!
# Renault's two-state hidden Markov game

Source: https://doi.org/10.1287/opre.1100.0829
Credit: @asieke

Compute the value at p = 3/4 and throughout (2/3,1).
Use the limit of the N-stage values, as in section 3 of the paper.
For each behavioral strategy of the uninformed player, evaluate the
informed player's best reply by backward induction. Each coordinate
is a conditional total starting in one of the two states. The player
observes that state before acting, and may select a best continuation
separately after each public move and each next state. A randomized
reply cannot improve on the better of the two actions. The Markov
transition makes older private states irrelevant to this maximization.

The proposed answer is a series of finite arithmetic expressions. Its
tables have one spatial coordinate, a signed difference in costs. The
resolution and horizon both double at each term. No game values or
optimizations over real strategies occur in the series. A separate pair
of finite certificates encloses the value at 3/4 to width 10^(-11).
-/

namespace OMA.S_renault_hidden_two_state_markov_game_value

open Filter Topology

abbrev Cost := ℝ × ℝ
abbrev Coin := Set.Icc (0 : ℝ) 1
/-- The probability of L at each public history, with the earliest action
pair first. True means T in the first slot and L in the second. -/
abbrev Policy := List (Bool × Bool) → Coin

def child (σ : Policy) (i j : Bool) : Policy := fun h => σ ((i,j) :: h)

noncomputable def mix (x : ℝ) (u v : Cost) : Cost :=
  (x * u.1 + (1-x) * v.1, x * u.2 + (1-x) * v.2)

noncomputable def forecast (p : ℝ) (u : Cost) : Cost :=
  (p * u.1 + (1-p) * u.2, (1-p) * u.1 + p * u.2)

/-- The two maxima are taken in states s and s-bar respectively.
Only (s,T,L) and (s-bar,B,R) score one. -/
noncomputable def stage (p x : ℝ) (t b : Cost) : Cost :=
  (max (x + (forecast p t).1) (forecast p b).1,
   max (forecast p t).2 (1-x + (forecast p b).2))

noncomputable def reply (p : ℝ) : ℕ → Policy → Cost
  | 0, _ => (0,0)
  | n+1, σ =>
    let x : ℝ := σ []
    let cont := fun i => mix x (reply p n (child σ i true)) (reply p n (child σ i false))
    stage p x (cont true) (cont false)

/-- The N-stage upper value with the stationary initial law, normalized per stage. -/
noncomputable def game (p : ℝ) (n : ℕ) : ℝ :=
  (⨅ σ : Policy, ((reply p n σ).1 + (reply p n σ).2) / 2) / (n : ℝ)

noncomputable def radius (p : ℝ) : ℝ := 1 / (2 * (1-p))

abbrev Index (m : ℕ) := Fin (2*m+1)
abbrev Choice (m : ℕ) := Fin (m+1) × Index m × Index m

noncomputable def point (p : ℝ) (m : ℕ) (i : Index m) : ℝ :=
  radius p * ((i.val : ℝ) - m) / m

noncomputable def entry (p z : ℝ) (m : ℕ) (f : ℝ → ℝ) (a : Choice m) : ℝ :=
  let x := (a.1.val : ℝ) / m
  let t := point p m a.2.1
  let b := point p m a.2.2
  max (f t + x + |z - x - (2*p-1)*t|)
      (f b + (1-x) + |z + (1-x) - (2*p-1)*b|)

/-- On each row only the grid entries of the preceding row are needed. -/
noncomputable def row (p : ℝ) (m : ℕ) : ℕ → ℝ → ℝ
  | 0, z => |z|
  | n+1, z => Finset.univ.inf' Finset.univ_nonempty (entry p z m (row p m n))

noncomputable def approx (p : ℝ) (m : ℕ) : ℝ := row p m m 0 / (2 * (m : ℝ))

noncomputable def increment (p : ℝ) (k : ℕ) : ℝ :=
  approx p (2^(k+1)) - approx p (2^k)

noncomputable def answer (p : ℝ) : ℝ := approx p 1 + ∑' k : ℕ, increment p k

theorem main :
    (35268045823 / 100000000000 ≤ answer (3/4) ∧
      answer (3/4) ≤ 35268045824 / 100000000000) ∧
    (Tendsto (game (3/4)) atTop (𝓝 (answer (3/4))) ∧
      ∀ m : ℕ, 0 < m → approx (3/4) m - 5 / m ≤ answer (3/4) ∧
        answer (3/4) ≤ approx (3/4) m) ∧
    ∀ p : ℝ, 2/3 < p → p < 1 →
      Summable (fun k => |increment p k|) ∧
      Tendsto (game p) atTop (𝓝 (answer p)) ∧
      ∀ m : ℕ, 0 < m → approx p m - (2 * radius p + 1) / m ≤ answer p ∧
        answer p ≤ approx p m := by
  sorry

end OMA.S_renault_hidden_two_state_markov_game_value
