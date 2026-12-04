import OMAStatements.S_arxiv_1807_02627

namespace OMA.S_arxiv_1807_02627

variable {A : Type*} [AddCommGroup A]

def boundaryComposition (G : Globular A) : Composition G :=
  fun i p => p.1.1 + p.1.2 - G.boundary true i p.1.1

theorem boundaryComposition_iff (G : Globular A) {i : ℕ} {x y z : A} :
    Composes G (boundaryComposition G) i x y z ↔
      Matching G i x y ∧ x + y - G.boundary true i x = z := by
  constructor <;> rintro ⟨h, e⟩ <;> exact ⟨h, e⟩

theorem boundaryComposition_source (G : Globular A) {i : ℕ} {x y : A}
    (hxy : Matching G i x y) :
    G.boundary false i (x + y - G.boundary true i x) = G.boundary false i x := by
  change G.boundary true i x = G.boundary false i y at hxy
  rw [map_sub, map_add, G.above false true le_rfl, hxy]
  abel

theorem boundaryComposition_target (G : Globular A) (i : ℕ) (x y : A) :
    G.boundary true i (x + y - G.boundary true i x) = G.boundary true i y := by
  rw [map_sub, map_add, G.above true true le_rfl]
  abel

theorem matching_boundary_below (G : Globular A) {i j : ℕ} {x y : A}
    (hij : i < j) (hxy : Matching G j x y) (ε : Bool) :
    G.boundary ε i x = G.boundary ε i y := by
  change G.boundary true j x = G.boundary false j y at hxy
  simpa only [G.below ε true hij, G.below ε false hij] using
    congrArg (G.boundary ε i) hxy

theorem boundaryComposition_below (G : Globular A) {i j : ℕ} {x y : A}
    (hij : i < j) (hxy : Matching G j x y) (ε : Bool) :
    G.boundary ε i (x + y - G.boundary true j x) = G.boundary ε i x := by
  rw [map_sub, map_add, G.below ε true hij, ← matching_boundary_below G hij hxy ε]
  abel

theorem boundaryComposition_strict (G : Globular A) : Strict G (boundaryComposition G) where
  leftUnit i x := by
    apply (boundaryComposition_iff G).2
    change (G.boundary true i (G.boundary false i x) = G.boundary false i x) ∧ _
    rw [G.above true false le_rfl]
    exact ⟨rfl, by abel⟩
  rightUnit i x := by
    refine (boundaryComposition_iff G).2 ⟨?_, by abel⟩
    exact (G.above false true le_rfl x).symm
  source i x y z h := by
    obtain ⟨hxy, rfl⟩ := (boundaryComposition_iff G).1 h
    exact boundaryComposition_source G hxy
  target i x y z h := by
    obtain ⟨_, rfl⟩ := (boundaryComposition_iff G).1 h
    exact boundaryComposition_target G i x y
  higher ε i j x y z hij h := by
    obtain ⟨hxy, rfl⟩ := (boundaryComposition_iff G).1 h
    refine (boundaryComposition_iff G).2 ⟨?_, ?_⟩
    · change G.boundary true i (G.boundary ε j x) = G.boundary false i (G.boundary ε j y)
      rwa [G.below true ε hij, G.below false ε hij]
    · rw [map_sub, map_add, G.below true ε hij, G.above ε true hij.le]
  assoc i x y z u v hyz hxu := by
    obtain ⟨hyzMatch, rfl⟩ := (boundaryComposition_iff G).1 hyz
    obtain ⟨hxuMatch, rfl⟩ := (boundaryComposition_iff G).1 hxu
    have hxy : Matching G i x y := by
      change G.boundary true i x = G.boundary false i y
      exact Eq.trans hxuMatch (boundaryComposition_source G hyzMatch)
    refine ⟨x + y - G.boundary true i x, (boundaryComposition_iff G).2 ⟨hxy, rfl⟩,
      (boundaryComposition_iff G).2 ⟨?_, ?_⟩⟩
    · change G.boundary true i (x + y - G.boundary true i x) = G.boundary false i z
      rw [boundaryComposition_target]
      exact hyzMatch
    · rw [boundaryComposition_target]
      abel
  interchange i j x y z w a b d hij ha hb hd := by
    obtain ⟨hxy, rfl⟩ := (boundaryComposition_iff G).1 ha
    obtain ⟨hzw, rfl⟩ := (boundaryComposition_iff G).1 hb
    obtain ⟨hab, rfl⟩ := (boundaryComposition_iff G).1 hd
    change G.boundary true i (x + y - G.boundary true j x) =
      G.boundary false i (z + w - G.boundary true j z) at hab
    rw [boundaryComposition_below G hij hxy, boundaryComposition_below G hij hzw] at hab
    have hyw : Matching G i y w :=
      (matching_boundary_below G hij hxy true).symm.trans
        (hab.trans (matching_boundary_below G hij hzw false))
    refine ⟨x + z - G.boundary true i x, y + w - G.boundary true i y,
      (boundaryComposition_iff G).2 ⟨hab, rfl⟩, (boundaryComposition_iff G).2 ⟨hyw, rfl⟩,
      (boundaryComposition_iff G).2 ⟨?_, ?_⟩⟩
    · change G.boundary true j (x + z - G.boundary true i x) =
        G.boundary false j (y + w - G.boundary true i y)
      change G.boundary true j x = G.boundary false j y at hxy
      change G.boundary true j z = G.boundary false j w at hzw
      simp only [map_sub, map_add, G.above true true hij.le, G.above false true hij.le,
        hxy, hzw, matching_boundary_below G hij hxy true]
    · rw [map_sub, map_add, G.above true true hij.le, boundaryComposition_below G hij hxy,
        matching_boundary_below G hij hxy true]
      abel
  add i x y z x' y' z' h h' := by
    obtain ⟨hxy, rfl⟩ := (boundaryComposition_iff G).1 h
    obtain ⟨hxy', rfl⟩ := (boundaryComposition_iff G).1 h'
    refine (boundaryComposition_iff G).2 ⟨?_, ?_⟩
    · change G.boundary true i (x + x') = G.boundary false i (y + y')
      exact (map_add (G.boundary true i) x x').trans
        ((congrArg₂ (· + ·) hxy hxy').trans (map_add (G.boundary false i) y y').symm)
    · rw [map_add]
      abel

theorem strict_eq_boundaryComposition (G : Globular A) {c : Composition G}
    (hc : Strict G c) : c = boundaryComposition G := by
  funext i p
  rcases p with ⟨⟨x, y⟩, hxy⟩
  have hzero : G.boundary false i (y - G.boundary true i x) = 0 := by
    change G.boundary true i x = G.boundary false i y at hxy
    rw [map_sub, G.above false true le_rfl, hxy, sub_self]
  have hleft := hc.leftUnit i (y - G.boundary true i x)
  rw [hzero] at hleft
  have hsum := hc.add i x (G.boundary true i x) x 0
    (y - G.boundary true i x) (y - G.boundary true i x) (hc.rightUnit i x) hleft
  have hy : G.boundary true i x + (y - G.boundary true i x) = y := by abel
  rw [add_zero, hy] at hsum
  obtain ⟨_, he⟩ := hsum
  calc
    c i ⟨(x, y), hxy⟩ = x + (y - G.boundary true i x) := he
    _ = boundaryComposition G i ⟨(x, y), hxy⟩ := by
      change x + (y - G.boundary true i x) = x + y - G.boundary true i x
      abel

end OMA.S_arxiv_1807_02627

open OMA.S_arxiv_1807_02627 in
theorem OMA.solution : type_of% @OMA.S_arxiv_1807_02627.main := by
  intro A B instA instB G H
  refine ⟨⟨boundaryComposition G, boundaryComposition_strict G, ?_⟩, ?_, ?_⟩
  · intro c hc
    exact strict_eq_boundaryComposition G hc
  · intro c hc i p
    rw [strict_eq_boundaryComposition G hc]
    rfl
  · intro c d hc hd f hf i x y z h
    rw [strict_eq_boundaryComposition G hc] at h
    rw [strict_eq_boundaryComposition H hd]
    obtain ⟨hxy, rfl⟩ := (boundaryComposition_iff G).1 h
    refine (boundaryComposition_iff H).2 ⟨?_, ?_⟩
    · change H.boundary true i (f x) = H.boundary false i (f y)
      rw [← hf true i x, ← hf false i y]
      exact congrArg f hxy
    · rw [map_sub, map_add, hf true i x]
