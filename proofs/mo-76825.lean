import OMAStatements.S_mo_76825

open SimpleGraph OMA.S_mo_76825

private theorem shortcutWalkBound {V : Type*} (G : SimpleGraph V) (u v : V)
    (hG : G.Connected) {x y : V} (p : (G ⊔ edge u v).Walk x y) :
    shortcutDistance G.dist (u, v) x y ≤ p.length := by
  have step (a b z : V) (hab : (G ⊔ edge u v).Adj a b) :
      shortcutDistance G.dist (u, v) a z ≤ shortcutDistance G.dist (u, v) b z + 1 := by
    rcases (sup_adj _ _ _ _).mp hab with hab | hab
    · have oldStep (w : V) : G.dist a w ≤ 1 + G.dist b w := by
        simpa only [dist_eq_one_iff_adj.mpr hab] using
          (hG.dist_triangle (u := a) (v := b) (w := w))
      have hz := oldStep z
      have hu := oldStep u
      have hv := oldStep v
      simp only [shortcutDistance]
      omega
    · rcases ((edge_adj u v a b).mp hab).1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        simp only [shortcutDistance, dist_self, Nat.zero_add] <;> omega
  induction p with
  | nil => simp [shortcutDistance]
  | @cons a b c hab p ih =>
      exact (step a b c hab).trans (Nat.add_le_add_right ih 1)

private theorem shortcutDist_eq {V : Type*} (G : SimpleGraph V) (hG : G.Connected)
    (uv : V × V) (hne : uv.1 ≠ uv.2) :
    (addShortcut G uv).dist = shortcutDistance G.dist uv := by
  rcases uv with ⟨u, v⟩
  let H := G ⊔ edge u v
  have hle : G ≤ H := le_sup_left
  have hH : H.Connected := hG.mono hle
  have huv : H.Adj u v := (sup_adj _ _ _ _).mpr
    (Or.inr ((edge_adj u v u v).mpr ⟨Or.inl ⟨rfl, rfl⟩, hne⟩))
  funext x y
  change H.dist x y = shortcutDistance G.dist (u, v) x y
  have oldBound (a b : V) : H.dist a b ≤ G.dist a b := (hG a b).dist_anti hle
  have through (a b : V) (hab : H.Adj a b) : H.dist x y ≤ G.dist x a + 1 + G.dist b y := by
    calc
      H.dist x y ≤ H.dist x a + H.dist a y := hH.dist_triangle
      _ ≤ H.dist x a + (H.dist a b + H.dist b y) :=
        Nat.add_le_add_left hH.dist_triangle _
      _ ≤ G.dist x a + 1 + G.dist b y := by
        rw [dist_eq_one_iff_adj.mpr hab]
        have ha := oldBound x a
        have hb := oldBound b y
        omega
  apply le_antisymm
  · exact le_min (oldBound x y) (le_min (through u v huv) (through v u huv.symm))
  · obtain ⟨p, hp⟩ := hH.exists_walk_length_eq_dist x y
    rw [← hp]
    exact shortcutWalkBound G u v hG p

theorem OMA.solution : type_of% @OMA.S_mo_76825.main := by
  intro V G hG shortcuts hne
  induction shortcuts generalizing G with
  | nil => rfl
  | cons uv rest ih =>
      have huv := hne uv (List.mem_cons_self ..)
      have hle : G ≤ addShortcut G uv := le_sup_left
      rw [List.foldl_cons, List.foldl_cons, ← shortcutDist_eq G hG uv huv]
      exact ih (addShortcut G uv) (hG.mono hle) (fun e he => hne e (List.mem_cons_of_mem uv he))
