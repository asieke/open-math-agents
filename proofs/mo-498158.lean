import OMAStatements.S_mo_498158
open Matrix
namespace OMA.S_mo_498158

theorem charpolyG0 {a b a' b' : Type} [Fintype a] [DecidableEq a] [Fintype b] [Fintype a'] [DecidableEq a']
    [Fintype b']
    (D : Matrix a b ℤ) (ea : a' ≃ a) (eb : b' ≃ b) :
    (D * Dᵀ).charpoly = ((D.submatrix ea eb) * (D.submatrix ea eb)ᵀ).charpoly := by
  have h := Matrix.charpoly_reindex ea.symm (D * Dᵀ)
  rw [← h]
  congr 1
  simp only [Matrix.reindex_apply, Equiv.symm_symm]
  rw [Matrix.transpose_submatrix]
  exact (Matrix.submatrix_mul_equiv _ _ _ eb _).symm

theorem charpolyG {a b c a' b' c' : Type} [Fintype a] [Fintype b] [DecidableEq b] [Fintype c]
    [Fintype b'] [DecidableEq b'] [Fintype a'] [Fintype c']
    (D1 : Matrix a b ℤ) (D2 : Matrix b c ℤ) (ea : a' ≃ a) (eb : b' ≃ b) (ec : c' ≃ c) :
    (D1ᵀ * D1 + D2 * D2ᵀ).charpoly =
      ((D1.submatrix ea eb)ᵀ * D1.submatrix ea eb + D2.submatrix eb ec * (D2.submatrix eb ec)ᵀ).charpoly := by
  have h := Matrix.charpoly_reindex eb.symm (D1ᵀ * D1 + D2 * D2ᵀ)
  rw [← h]
  congr 1
  simp only [Matrix.reindex_apply, Equiv.symm_symm]
  have h1 : (D1ᵀ * D1).submatrix eb eb = (D1.submatrix ea eb)ᵀ * D1.submatrix ea eb := by
    rw [Matrix.transpose_submatrix]
    exact (Matrix.submatrix_mul_equiv _ _ _ ea _).symm
  have h2 : (D2 * D2ᵀ).submatrix eb eb = D2.submatrix eb ec * (D2.submatrix eb ec)ᵀ := by
    rw [Matrix.transpose_submatrix]
    exact (Matrix.submatrix_mul_equiv _ _ _ ec _).symm
  show (D1ᵀ * D1).submatrix eb eb + (D2 * D2ᵀ).submatrix eb eb = _
  rw [h1, h2]

def bdry (s t : Finset Vertex) : ℤ :=
  ∑ v ∈ t, if t.erase v = s then (-1 : ℤ) ^ (t.filter (fun w => w < v)).card else 0

def Dm (n : ℕ → ℕ) (f : ∀ k, Fin (n k) → Finset Vertex) (k : ℕ) :
    Matrix (Fin (n k)) (Fin (n (k + 1))) ℤ :=
  fun i j => bdry (f k i) (f (k + 1) j)

def Lm (n : ℕ → ℕ) (f : ∀ k, Fin (n k) → Finset Vertex) : (k : ℕ) → Matrix (Fin (n k)) (Fin (n k)) ℤ
  | 0 => Dm n f 0 * (Dm n f 0)ᵀ
  | k + 1 => (Dm n f k)ᵀ * Dm n f k + Dm n f (k + 1) * (Dm n f (k + 1))ᵀ

theorem lapReduce (X : Complex) (n : ℕ → ℕ) (f : ∀ k, Fin (n k) → Finset Vertex)
    (hf : ∀ k, Function.Injective (f k))
    (hs : ∀ k s, (X s ∧ s.card = k + 1) ↔ ∃ i, f k i = s) (k : ℕ) :
    letI : Fintype (Face X k) := Fintype.ofFinite _
    letI : DecidableEq (Face X k) := Classical.decEq _
    (laplacian X k).charpoly = (Lm n f k).charpoly := by
  letI : ∀ k, Fintype (Face X k) := fun k => Fintype.ofFinite _
  letI : ∀ k, DecidableEq (Face X k) := fun k => Classical.decEq _
  let e : ∀ k, Fin (n k) ≃ Face X k := fun k => Equiv.ofBijective
    (fun i => ⟨f k i, (hs k (f k i)).2 ⟨i, rfl⟩⟩)
    ⟨fun i j h => hf k (congrArg Subtype.val h), fun s => by
      obtain ⟨i, hi⟩ := (hs k s.val).1 s.property
      exact ⟨i, Subtype.ext hi⟩⟩
  have hD : ∀ k, (boundary X k).submatrix (e k) (e (k + 1)) = Dm n f k := fun k => rfl
  cases k with
  | zero =>
    show ((boundary X 0) * (boundary X 0)ᵀ).charpoly = _
    rw [charpolyG0 _ (e 0) (e 1), hD]
    rfl
  | succ k =>
    show ((boundary X k)ᵀ * boundary X k + boundary X (k + 1) * (boundary X (k + 1))ᵀ).charpoly = _
    rw [charpolyG _ _ (e k) (e (k + 1)) (e (k + 2)), hD, hD]
    rfl

def mk (m : ℕ) (l : List (List ℤ)) : Matrix (Fin m) (Fin m) ℤ :=
  fun i j => (l.getD i.val []).getD j.val 0

theorem cert {m : ℕ} (LA LB P Q : Matrix (Fin m) (Fin m) ℤ) (d : ℤ) (hd : d ≠ 0)
    (h1 : LA * P = P * LB) (h2 : P * Q = d • (1 : Matrix (Fin m) (Fin m) ℤ)) :
    LA.charpoly = LB.charpoly := by
  have hd' : (d : ℚ) ≠ 0 := by exact_mod_cast hd
  let φ := Int.castRingHom ℚ
  let P' : Matrix (Fin m) (Fin m) ℚ := P.map φ
  let Q' : Matrix (Fin m) (Fin m) ℚ := ((d : ℚ)⁻¹) • Q.map φ
  have e1 : LA.map φ * P' = P' * LB.map φ := by
    simp only [P']
    rw [← Matrix.map_mul, ← Matrix.map_mul, h1]
  have hm : (d • (1 : Matrix (Fin m) (Fin m) ℤ)).map φ = (d : ℚ) • (1 : Matrix (Fin m) (Fin m) ℚ) := by
    ext i j
    by_cases hij : i = j
    · subst hij
      rw [Matrix.map_apply, Matrix.smul_apply, Matrix.smul_apply, Matrix.one_apply_eq, Matrix.one_apply_eq]
      simp [φ]
    · rw [Matrix.map_apply, Matrix.smul_apply, Matrix.smul_apply, Matrix.one_apply_ne hij, Matrix.one_apply_ne hij]
      simp [φ]
  have e2 : P' * Q' = 1 := by
    simp only [P', Q']
    rw [Matrix.mul_smul, ← Matrix.map_mul, h2, hm, smul_smul, inv_mul_cancel₀ hd', one_smul]
  have e3 : Q' * P' = 1 := mul_eq_one_comm.mp e2
  have key : LA.map φ = P' * (LB.map φ * Q') := by
    calc LA.map φ = LA.map φ * (P' * Q') := by rw [e2, mul_one]
      _ = (LA.map φ * P') * Q' := by rw [mul_assoc]
      _ = P' * (LB.map φ * Q') := by rw [e1, mul_assoc]
  have h3 : (LA.map φ).charpoly = (LB.map φ).charpoly := by
    rw [key, Matrix.charpoly_mul_comm, mul_assoc, e3, mul_one]
  rw [Matrix.charpoly_map, Matrix.charpoly_map] at h3
  exact Polynomial.map_injective φ (fun a b h => by simpa [φ] using h) h3

def nn : ℕ → ℕ
  | 0 => 8
  | 1 => 20
  | 2 => 20
  | 3 => 7
  | _ => 0

def lA : ℕ → List (Finset Vertex)
  | 0 => [({0} : Finset Vertex), ({1} : Finset Vertex), ({2} : Finset Vertex), ({3} : Finset Vertex), ({4} : Finset Vertex), ({5} : Finset Vertex), ({6} : Finset Vertex), ({7} : Finset Vertex)]
  | 1 => [({0, 2} : Finset Vertex), ({0, 3} : Finset Vertex), ({0, 4} : Finset Vertex), ({0, 5} : Finset Vertex), ({0, 6} : Finset Vertex), ({0, 7} : Finset Vertex), ({1, 4} : Finset Vertex), ({1, 5} : Finset Vertex), ({1, 6} : Finset Vertex), ({1, 7} : Finset Vertex), ({2, 3} : Finset Vertex), ({2, 6} : Finset Vertex), ({2, 7} : Finset Vertex), ({3, 6} : Finset Vertex), ({3, 7} : Finset Vertex), ({4, 6} : Finset Vertex), ({4, 7} : Finset Vertex), ({5, 6} : Finset Vertex), ({5, 7} : Finset Vertex), ({6, 7} : Finset Vertex)]
  | 2 => [({0, 2, 6} : Finset Vertex), ({0, 2, 7} : Finset Vertex), ({0, 3, 6} : Finset Vertex), ({0, 3, 7} : Finset Vertex), ({0, 4, 6} : Finset Vertex), ({0, 4, 7} : Finset Vertex), ({0, 5, 6} : Finset Vertex), ({0, 5, 7} : Finset Vertex), ({0, 6, 7} : Finset Vertex), ({1, 4, 6} : Finset Vertex), ({1, 4, 7} : Finset Vertex), ({1, 5, 6} : Finset Vertex), ({1, 5, 7} : Finset Vertex), ({1, 6, 7} : Finset Vertex), ({2, 3, 6} : Finset Vertex), ({2, 3, 7} : Finset Vertex), ({2, 6, 7} : Finset Vertex), ({3, 6, 7} : Finset Vertex), ({4, 6, 7} : Finset Vertex), ({5, 6, 7} : Finset Vertex)]
  | 3 => [({0, 2, 6, 7} : Finset Vertex), ({0, 3, 6, 7} : Finset Vertex), ({0, 4, 6, 7} : Finset Vertex), ({0, 5, 6, 7} : Finset Vertex), ({1, 4, 6, 7} : Finset Vertex), ({1, 5, 6, 7} : Finset Vertex), ({2, 3, 6, 7} : Finset Vertex)]
  | _ => []

def fA (k : ℕ) (i : Fin (nn k)) : Finset Vertex := (lA k).getD i.val ∅

def lB : ℕ → List (Finset Vertex)
  | 0 => [({0} : Finset Vertex), ({1} : Finset Vertex), ({2} : Finset Vertex), ({3} : Finset Vertex), ({4} : Finset Vertex), ({5} : Finset Vertex), ({6} : Finset Vertex), ({7} : Finset Vertex)]
  | 1 => [({0, 2} : Finset Vertex), ({0, 4} : Finset Vertex), ({0, 5} : Finset Vertex), ({0, 6} : Finset Vertex), ({0, 7} : Finset Vertex), ({1, 2} : Finset Vertex), ({1, 4} : Finset Vertex), ({1, 5} : Finset Vertex), ({1, 6} : Finset Vertex), ({1, 7} : Finset Vertex), ({2, 3} : Finset Vertex), ({2, 6} : Finset Vertex), ({2, 7} : Finset Vertex), ({3, 6} : Finset Vertex), ({3, 7} : Finset Vertex), ({4, 6} : Finset Vertex), ({4, 7} : Finset Vertex), ({5, 6} : Finset Vertex), ({5, 7} : Finset Vertex), ({6, 7} : Finset Vertex)]
  | 2 => [({0, 2, 6} : Finset Vertex), ({0, 2, 7} : Finset Vertex), ({0, 4, 6} : Finset Vertex), ({0, 4, 7} : Finset Vertex), ({0, 5, 6} : Finset Vertex), ({0, 5, 7} : Finset Vertex), ({0, 6, 7} : Finset Vertex), ({1, 2, 6} : Finset Vertex), ({1, 2, 7} : Finset Vertex), ({1, 4, 6} : Finset Vertex), ({1, 4, 7} : Finset Vertex), ({1, 5, 6} : Finset Vertex), ({1, 5, 7} : Finset Vertex), ({1, 6, 7} : Finset Vertex), ({2, 3, 6} : Finset Vertex), ({2, 3, 7} : Finset Vertex), ({2, 6, 7} : Finset Vertex), ({3, 6, 7} : Finset Vertex), ({4, 6, 7} : Finset Vertex), ({5, 6, 7} : Finset Vertex)]
  | 3 => [({0, 2, 6, 7} : Finset Vertex), ({0, 4, 6, 7} : Finset Vertex), ({0, 5, 6, 7} : Finset Vertex), ({1, 2, 6, 7} : Finset Vertex), ({1, 4, 6, 7} : Finset Vertex), ({1, 5, 6, 7} : Finset Vertex), ({2, 3, 6, 7} : Finset Vertex)]
  | _ => []

def fB (k : ℕ) (i : Fin (nn k)) : Finset Vertex := (lB k).getD i.val ∅

theorem LA0 : Lm nn fA 0 = mk (nn 0) [[6, 0, -1, -1, -1, -1, -1, -1], [0, 4, 0, 0, -1, -1, -1, -1], [-1, 0, 4, -1, 0, 0, -1, -1], [-1, 0, -1, 4, 0, 0, -1, -1], [-1, -1, 0, 0, 4, 0, -1, -1], [-1, -1, 0, 0, 0, 4, -1, -1], [-1, -1, -1, -1, -1, -1, 7, -1], [-1, -1, -1, -1, -1, -1, -1, 7]] := by decide +kernel

theorem LB0 : Lm nn fB 0 = mk (nn 0) [[5, 0, -1, 0, -1, -1, -1, -1], [0, 5, -1, 0, -1, -1, -1, -1], [-1, -1, 5, -1, 0, 0, -1, -1], [0, 0, -1, 3, 0, 0, -1, -1], [-1, -1, 0, 0, 4, 0, -1, -1], [-1, -1, 0, 0, 0, 4, -1, -1], [-1, -1, -1, -1, -1, -1, 7, -1], [-1, -1, -1, -1, -1, -1, -1, 7]] := by decide +kernel

theorem cert0 : (Lm nn fA 0).charpoly = (Lm nn fB 0).charpoly := by
  rw [LA0, LB0]
  refine cert _ _ (mk (nn 0) [[-7, -7, 5, -1, 3, 3, -1, -1], [-1, -1, 1, -5, 1, 1, -1, -1], [5, 2, 13, -4, -10, -10, -1, -1], [-5, -2, -15, 10, 4, 4, -1, -1], [2, 2, -4, -2, 2, -4, -1, -1], [2, 2, -4, -2, -4, 2, -1, -1], [0, 0, 0, 0, 0, 0, -2, -4], [-2, -2, -2, -2, -2, -2, 2, 4]]) (mk (nn 0) [[383, -787, -141, -257, 401, 401, -29, -29], [-429, 837, 149, 265, -411, -411, -29, -29], [-35, 91, 25, 25, -53, -53, -29, -29], [25, -65, 7, 7, 13, 13, -29, -29], [28, -38, -20, -20, 54, -4, -29, -29], [28, -38, -20, -20, -4, 54, -29, -29], [-116, -116, -116, -116, -116, -116, 406, 232], [58, 58, 58, 58, 58, 58, -290, -116]]) 348 (by norm_num) ?_ ?_
  · decide +kernel
  · decide +kernel

theorem LA1 : Lm nn fA 1 = mk (nn 1) [[4, 1, 1, 1, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0], [1, 4, 1, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0], [1, 1, 4, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [1, 1, 1, 4, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 7, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 7, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 1, 0, 0, 0, 4, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 1, 0, 0, 1, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 1, 0, 0, 0, 5, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 1, 0, 0, 0, 5, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0], [-1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 5, 0, 0, 0, 1, 0, 1, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 5, 0, 0, 0, 1, 0, 1, 0], [0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 5, 0, 1, 0, 1, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 5, 0, 1, 0, 1, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 5, 0, 1, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 5, 0, 1, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 1, 0, 5, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 1, 0, 5, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8]] := by decide +kernel

theorem LB1 : Lm nn fB 1 = mk (nn 1) [[4, 1, 1, 0, 0, 1, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0], [1, 4, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [1, 1, 4, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 6, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 6, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0], [1, 0, 0, 0, 0, 4, 1, 1, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 1, 0, 0, 0, 1, 4, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 1, 0, 0, 1, 1, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 1, 0, 0, 0, 0, 6, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 1, 0, 0, 0, 0, 6, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0], [-1, 0, 0, 0, 0, -1, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 0, 0, 0, 1, 0, 1, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 0, 0, 0, 1, 0, 1, 0], [0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 4, 0, 1, 0, 1, 0, 0], [0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 4, 0, 1, 0, 1, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 5, 0, 1, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 5, 0, 1, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 1, 0, 5, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 1, 0, 5, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8]] := by decide +kernel

theorem cert1 : (Lm nn fA 1).charpoly = (Lm nn fB 1).charpoly := by
  rw [LA1, LB1]
  refine cert _ _ (mk (nn 1) [[8, -19, -7, 12, -33, 4, 13, 1, 6, -36, 12, -12, 30, 6, 21, -6, 9, -6, 9, 0], [2, 5, -7, 12, -15, 16, -17, -5, 6, -48, 6, -12, 42, 6, 15, -6, 3, -6, 3, 0], [-8, -8, 10, 12, -24, -10, -4, 8, 12, -24, -12, -12, 24, 0, -36, 0, 30, -12, 30, 0], [-10, 11, -7, 12, -24, -8, 7, -5, 12, -24, -12, -12, 24, 0, -36, -12, 30, 0, 30, 0], [0, 9, 9, -12, -3, -6, 3, 3, -6, -9, 6, 18, 27, 0, -9, 9, 0, 9, 0, 6], [0, 0, 0, -6, -3, 6, 6, 6, -24, -9, 6, 6, 9, 0, 9, 3, 6, 3, 6, 12], [4, 1, 13, 0, -36, -4, -13, 5, 12, 0, 12, 0, 12, 0, 12, 0, 6, -12, 6, 0], [6, 12, 0, 0, -36, -6, 6, -12, 12, 0, 12, 0, 12, 0, 12, -12, 6, 0, 6, 0], [6, -15, -15, 6, -15, 18, -3, -3, -6, -3, -12, 0, -27, 0, 15, 9, 18, 9, 18, 6], [0, 6, 6, -18, 3, -12, -6, -6, 18, 15, -24, 0, 3, -24, -27, 3, 12, 3, 12, 12], [18, -6, 6, 0, 18, -12, 0, -12, 0, -12, -6, 0, 12, 0, -6, 0, -6, 0, -6, 0], [-3, -12, -12, 9, 0, 9, 0, 0, 6, 6, -18, 12, -3, 3, 3, -6, 0, -6, 0, 6], [6, 6, 6, -9, -12, 0, 0, 0, 0, 6, 30, 0, 3, 15, 33, -12, -6, -12, -6, 12], [-3, 6, 6, 3, 0, -9, 0, 0, 0, 0, 0, -12, -15, 15, 9, 6, 6, 6, 6, 6], [18, -12, -12, -9, 6, 18, -12, -12, 0, -6, 0, 0, 15, 15, 27, -12, -12, -12, -12, 12], [0, 6, 6, 6, 12, -6, 0, 0, 12, 6, 12, 0, 12, 0, -6, 0, -12, 0, -6, 6], [-12, 0, 0, 12, 12, -6, 6, 6, -6, 6, -6, -12, -6, -12, -12, 12, 6, -12, 12, 12], [0, 6, 6, 6, 12, -6, 0, 0, 12, 6, 12, 0, 12, 0, -6, 0, -6, 0, -12, 6], [-12, 0, 0, 12, 12, -6, 6, 6, -6, 6, -6, -12, -6, -12, -12, -12, 12, 12, 6, 12], [0, 0, 0, 6, 0, 0, 0, 0, 6, 0, 0, 6, 0, 6, 0, 6, 0, 6, 0, 12]]) (mk (nn 1) [[43464198, -63890166, -188015040, 220184280, -343879668, 426340644, 225442368, -182756952, -41465664, 82560192, 96745296, 43669764, -110170218, 54690264, -73317666, 143492652, -162706476, 143492652, -162706476, 0], [-9249018, 18463866, -118209456, 126710136, -268533312, 340701656, 92759976, -70519752, -71232036, 80740988, 27712884, 71966736, -62731042, 75640236, -104873434, 75669222, -106509118, 116489154, -147329050, 0], [-77282238, 86497086, 330809796, -322309116, -268533312, 340701656, -274619412, 296859636, -71232036, 80740988, -40320336, 71966736, -62731042, 75640236, -104873434, 116489154, -147329050, 75669222, -106509118, 0], [-25847674, 9878338, 41670, 41670, -69506226, 95338578, 38179446, 38179446, 8988162, -33798866, 35726012, 56889938, -59699056, 23436598, -28606552, 58128984, -9294792, 58128984, -9294792, -22677740], [-4163427, 24181299, 1875150, 1875150, 46535262, 68014, -41061222, -41061222, 76776396, 17948752, 28344726, 80963694, 55254307, 53265504, -44988161, 75329232, -14141456, 75329232, -14141456, -204099660], [-50283522, 58070034, 220184280, -188015040, -339765348, 421442644, -210969432, 197229888, -49694304, 92356192, -95746104, 48959604, -110366138, 45286104, -68223746, 147606972, -167604476, 147606972, -167604476, 0], [33069702, 4357626, 85890204, -77389524, -264418992, 335803656, -139552164, 105367428, -79460676, 90536988, -28712076, 77256576, -62926962, 66236076, -99779514, 79783542, -111407118, 120603474, -152227050, 0], [101102922, -63675594, -281489184, 289989864, -264418992, 335803656, 309467088, -343651824, -79460676, 90536988, 39321144, 77256576, -62926962, 66236076, -99779514, 120603474, -152227050, 79783542, -111407118, 0], [33949559, 23962537, 41670, 41670, -70637664, 42258952, -35701986, -35701986, 11251038, 72360386, -9987022, 55435232, 39002991, 26022742, -74228973, 56997546, -62374418, 56997546, -62374418, -22677740], [-10738992, -52998936, 1875150, 1875150, 59833332, 23113104, 42694578, 42694578, 50180256, -28141428, -42259944, 39747024, -88734648, 81184104, 75955704, 88627302, 8903634, 88627302, 8903634, -204099660], [-8348556, -9347748, 7583940, 7583940, 196272696, -258736168, -22056876, -22056876, 94826928, -71574784, -999192, -96296328, 117194756, -103643328, 38199812, -45579984, 87458192, -45579984, 87458192, 0], [-28216450, 23261530, -41670, -41670, 105006930, -90949970, -17255190, -17255190, 56076870, -20333830, 51477980, 72985430, 101420220, -52746230, -62858700, -22628280, 13683400, -22628280, 13683400, -22677740], [12281862, -15548574, -1875150, -1875150, 100478208, -141484, 24310062, 24310062, 37395984, -17801812, -27830436, 49739436, -69544222, 77217216, 59351546, 71684238, 14067986, 71684238, 14067986, -204099660], [-8018545, -33757535, 22126770, 22126770, 10119600, 19280760, -2435790, -2435790, -9418890, -31528550, -25738990, 12920960, -31692385, 75786790, 50447075, 23328990, -25931190, 23328990, -25931190, -22677740], [18652719, 32567937, -24793650, -24793650, 63478326, -5096338, 241794, 241794, 53807808, 20526836, 13915218, 106724142, 23146181, 92985252, -41301703, 45601896, 1362512, 45601896, 1362512, -204099660], [14066555, -11672435, -11084220, -11084220, 80541900, -55641900, 8606760, 8606760, 34584630, -16027310, -25738990, -31082560, -47193625, 31783270, 34945835, -40905315, 70305675, 61144515, -31744155, -22677740], [-8016081, 5899137, 11459250, 11459250, 68937096, -8971648, -13092606, -13092606, 95019438, 3733826, 13915218, 65512512, 39939191, 51773622, -24508693, -140621334, -5096338, 267577986, -5096338, -204099660], [14066555, -11672435, -11084220, -11084220, 80541900, -55641900, 8606760, 8606760, 34584630, -16027310, -25738990, -31082560, -47193625, 31783270, 34945835, 61144515, -31744155, -40905315, 70305675, -22677740], [-8016081, 5899137, 11459250, 11459250, 68937096, -8971648, -13092606, -13092606, 95019438, 3733826, 13915218, 65512512, 39939191, 51773622, -24508693, 267577986, -5096338, -140621334, -5096338, -204099660], [0, 0, 0, 0, -68033220, 22677740, 0, 0, -68033220, 22677740, 0, -68033220, 22677740, -68033220, 22677740, -68033220, 22677740, -68033220, 22677740, 272132880]]) 2449195920 (by norm_num) ?_ ?_
  · decide +kernel
  · decide +kernel

theorem LA2 : Lm nn fA 2 = mk (nn 2) [[4, 0, 1, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0], [0, 4, 0, 1, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0], [1, 0, 4, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0], [0, 1, 0, 4, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0], [1, 0, 1, 0, 4, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 1, 0, 1, 0, 4, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0], [1, 0, 1, 0, 1, 0, 4, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0], [0, 1, 0, 1, 0, 1, 0, 4, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 1, 0, 0, 0, 0, 4, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 4, 0, 1, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 4, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 5, 0, 0, 1, 1, 0, 0], [-1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0], [0, -1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 5, 0, 1, 1], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 5, 1, 1], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 5, 1], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 5]] := by decide +kernel

theorem LB2 : Lm nn fB 2 = mk (nn 2) [[4, 0, 1, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0], [0, 4, 0, 1, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0], [1, 0, 4, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 1, 0, 4, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0], [1, 0, 1, 0, 4, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0], [0, 1, 0, 1, 0, 4, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 6, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0], [1, 0, 0, 0, 0, 0, 0, 4, 0, 1, 0, 1, 0, 0, -1, 0, 0, 0, 0, 0], [0, 1, 0, 0, 0, 0, 0, 0, 4, 0, 1, 0, 1, 0, 0, -1, 0, 0, 0, 0], [0, 0, 1, 0, 0, 0, 0, 1, 0, 4, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 4, 0, 1, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 1, 0, 0, 1, 0, 1, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 1, 0, 4, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 6, 0, 0, 0, 1, 0, 0], [-1, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0], [0, -1, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 0, 1, 1], [0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 4, 1, 1], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 5, 1], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 5]] := by decide +kernel

theorem cert2 : (Lm nn fA 2).charpoly = (Lm nn fB 2).charpoly := by
  rw [LA2, LB2]
  refine cert _ _ (mk (nn 2) [[-30, -5, -9, 7, 3, -5, 12, -6, 5, 3, 5, -9, 17, 21, -12, -12, -6, -21, -3, -3], [9, -9, -3, -18, -21, -6, 18, 18, -12, -18, 3, 0, -9, 18, 21, 21, -24, -24, 6, 6], [-12, 1, 3, 1, -9, 13, 6, -30, -1, -3, 11, 9, -1, 15, -6, -12, -30, -9, 9, 9], [9, -9, -15, -6, 3, -18, 24, 6, 0, 6, -21, -12, -9, 18, 33, 9, -12, -30, 0, 0], [6, 20, -18, 8, -6, -10, 6, 0, 4, -12, 10, -6, 4, 6, 24, 6, -6, 24, -12, -18], [-18, -12, 0, -12, 0, -12, 6, -24, -24, -6, -6, 12, -6, 6, -24, 0, -6, 36, -12, -30], [0, 4, -3, -2, -15, 16, 6, 6, 20, -9, -4, -15, 2, 6, 24, 6, -6, 24, -18, -12], [-24, -24, 3, -6, 3, -6, 6, -18, -12, 9, -12, -9, -12, 6, -24, 0, -6, 36, -30, -12], [12, 6, 9, 9, 9, 9, 0, 30, 18, 27, 21, 27, 21, -12, -18, -6, 0, 0, 0, 0], [-6, -4, -3, 14, 3, 8, 18, -6, 4, -15, 4, -3, -14, 0, -12, -6, 0, -12, 0, -6], [6, -6, -9, 0, 9, 0, 6, 6, 0, -9, -12, -9, -12, 12, 12, 6, -12, -12, 12, -6], [0, 12, 0, 0, -6, 6, 18, -12, -12, 0, -6, -12, 12, 0, -12, -6, 0, -12, -6, 0], [12, 6, 6, -6, -12, -6, 6, 0, -12, -6, -6, -6, -6, 12, 12, 6, -12, -12, -6, 12], [30, 24, 21, 9, 21, 9, -12, -6, 0, -15, -15, -15, -15, 12, 12, -6, 0, -12, 0, 0], [-6, 6, 6, 12, 18, 0, -6, 0, -6, 0, -12, -12, 0, -6, 6, 0, -24, 12, 12, 12], [-6, 12, 18, -12, 0, 0, 6, -6, 0, -6, 0, 12, -12, 0, 12, -12, 12, -6, -6, -6], [3, 9, 18, 0, 18, 0, -6, -33, -9, -18, -18, -18, -18, 12, -6, -18, 24, -6, -18, -18], [-21, -15, -12, 0, -12, 0, -6, -3, -9, 6, 6, 6, 6, -12, -12, 6, -24, 18, 6, 6], [-12, -12, -12, 0, -24, -18, 6, 6, 0, 6, 12, -6, -6, -6, 12, 12, -6, -6, -6, 6], [-12, -12, -24, -18, -12, 0, 6, 6, 0, -6, -6, 6, 12, -6, 12, 12, -6, -6, 6, -6]]) (mk (nn 2) [[-42355468, -27594724, 35917012, -46153220, 5164938, -4672498, 5164938, -13839458, 58455036, -11715534, 97205134, -11715534, 106372094, -119194236, 50771600, -46059376, 88284060, -82680228, 27567684, 27567684], [14558928, -45238856, 5963088, -45149800, 5602452, 11765528, -21898428, 30099448, -11956536, -4612416, 44156116, 22888464, 25822196, 62505216, -8595840, 27589936, -75852000, -59264352, 42283836, 42283836], [7366894, 30410478, -5623666, 24904494, -29373099, 32655401, 22878573, -23263055, -7772130, 1549491, -68583389, -1200597, -51166165, 29845854, 14510320, -5505984, -8170398, -643230, 9870480, -23130576], [50027578, 64779670, -76567462, 147957974, -11122515, 22550911, 21878541, -39784417, -86123898, 48520701, -228839485, -980883, -172004333, 164423682, -99094160, 28176544, -89918658, 222458814, -97169706, -113670234], [-1800066, 39577438, 3543294, 15737534, 22878573, -27846535, -29373099, 37238881, -7772130, -1200597, -46582685, 1549491, -73166869, 29845854, 5343360, 3660976, -8170398, -643230, -23130576, 9870480], [31693658, 92280550, -58233542, 120457094, 8128101, -30617457, 2627925, 13383951, -86123898, 12769557, -181171293, 34770261, -219672525, 164423682, -117428080, 55677424, -89918658, 222458814, -113670234, -97169706], [-15277782, 2044902, 13413738, -5040858, 1150605, 3451815, 1150605, 3451815, 6026598, 10685349, 8834211, 10685349, 8834211, -41968926, 28691520, -7085760, 2677806, -54472914, 2617398, 2617398], [4472500, -11851172, -19204780, -24679108, 5164938, -13839458, 5164938, -4672498, 22073724, -3421710, 69154430, -3421710, 59987470, -46431612, 3823600, 14672944, 24756156, 17228988, -8813628, -8813628], [-30104592, -109514056, 78156528, -137690600, -21898428, 30099448, 5602452, 11765528, 78299784, -4641456, 182638196, -32142336, 200972116, -118007424, 108261120, -55677424, 43502400, -268875072, 132540156, 132540156], [17527022, 27820110, -24077618, 64712526, -1872219, -4012439, -4622307, 13404785, -44153442, -17657565, -69133213, 34594107, -125051669, 102608478, -69105520, 36892416, -71698302, 99265986, -26510832, -59511888], [-12969862, 55506230, 13959898, 415414, 30128805, -37034329, -19372779, 19800823, 4132422, -20260539, -12438245, 12740517, -74773573, -16088958, -571120, -89056, 29435742, 12848094, -6913386, -23413914], [26693982, 18653150, -33244578, 73879486, -4622307, 17988265, -1872219, -8595919, -44153442, 34594107, -129635149, -17657565, -64549733, 102608478, -59938560, 27725456, -71698302, 99265986, -59511888, -26510832], [5364058, 28005350, -4374022, 27916294, -5622339, 10633863, 16378365, -27867369, 4132422, -1009923, -65606613, -6510099, -21605205, -16088958, 17762800, -27589936, 29435742, 12848094, -23413914, -6913386], [34078602, 22558758, -23536758, 40795878, 1150605, 3451815, 1150605, 3451815, -47709018, -1720539, -57516381, -1720539, -57516381, 65502306, -57615360, 18237120, -61756146, 63696654, -51118218, -51118218], [14564040, 76742544, -40031160, 108128976, 11659464, -18648324, 11659464, -18648324, -49641408, 3477780, -147711240, 3477780, -147711240, 68395464, -54595200, 31386432, -15809832, 162681624, -82812924, -82812924], [53353692, 78420924, -46311588, 106508412, -18904014, 38165994, -18904014, 38165994, -120583620, 28157886, -264960306, 28157886, -264960306, 295407612, -99665280, 28087488, -207555804, 88234020, -27751104, -27751104], [19959030, 37530810, -37888650, 59833530, -1150605, -3451815, -1150605, -3451815, -60267510, 9108315, -103202595, 9108315, -103202595, 67948110, -57847680, 22302720, -56535390, 80068770, -56858310, -56858310], [-16499610, -17700030, 12424230, -28851390, 6520095, -1065375, 6520095, -1065375, 11766690, -7814205, 52133985, -7814205, 52133985, -69301890, 28923840, -11151360, 22344210, -45957870, -676890, -676890], [-11130120, -22217220, 17793720, -33368580, -16210746, 22182528, 8540046, -24568968, 3840300, -17504856, 73251138, 7245936, 26499642, -52341120, 28923840, -11151360, 5383440, -62918640, 28267218, -4733838], [-11130120, -22217220, 17793720, -33368580, 8540046, -24568968, -16210746, 22182528, 3840300, 7245936, 26499642, -17504856, 73251138, -52341120, 28923840, -11151360, 5383440, -62918640, -4733838, 28267218]]) 990031680 (by norm_num) ?_ ?_
  · decide +kernel
  · decide +kernel

theorem LA3 : Lm nn fA 3 = mk (nn 3) [[4, 1, 1, 1, 0, 0, -1], [1, 4, 1, 1, 0, 0, 1], [1, 1, 4, 1, 1, 0, 0], [1, 1, 1, 4, 0, 1, 0], [0, 0, 1, 0, 4, 1, 0], [0, 0, 0, 1, 1, 4, 0], [-1, 1, 0, 0, 0, 0, 4]] := by decide +kernel

theorem LB3 : Lm nn fB 3 = mk (nn 3) [[4, 1, 1, 1, 0, 0, -1], [1, 4, 1, 0, 1, 0, 0], [1, 1, 4, 0, 0, 1, 0], [1, 0, 0, 4, 1, 1, -1], [0, 1, 0, 1, 4, 1, 0], [0, 0, 1, 1, 1, 4, 0], [-1, 0, 0, -1, 0, 0, 4]] := by decide +kernel

theorem cert3 : (Lm nn fA 3).charpoly = (Lm nn fB 3).charpoly := by
  rw [LA3, LB3]
  refine cert _ _ (mk (nn 3) [[2, -7, 5, 13, 4, -8, 9], [14, 5, -7, 1, -8, 4, 9], [-2, -2, 4, -10, 2, 8, -12], [-10, 8, 2, -2, 4, -2, -12], [-2, -2, 4, 8, -4, 2, 6], [6, 0, -6, 0, 6, 0, 6], [0, 0, 12, 0, 0, -12, 0]]) (mk (nn 3) [[12, 12, 9, 3, -9, -3, 0], [-6, 6, 0, 12, 12, 12, 6], [-2, 2, 9, 3, 15, 9, 10], [16, 8, 3, 9, -3, -9, -8], [2, -2, 6, 6, 6, 18, 2], [-2, 2, 9, 3, 15, 9, -2], [-16, -8, -6, -6, 18, 18, 8]]) 144 (by norm_num) ?_ ?_
  · decide +kernel
  · decide +kernel

theorem eCard (edges : Finset (Finset Vertex)) (hc : ∀ e ∈ edges, e.card = 2) (s : Finset Vertex)
    (h : joinEdge edges s) : s.card ≤ 4 := by
  obtain ⟨e, he, hs⟩ := h
  have h1 : s.card ≤ (insert 6 (insert 7 e)).card := Finset.card_le_card hs
  have h2 : (insert 6 (insert 7 e)).card ≤ (insert 7 e).card + 1 := Finset.card_insert_le _ _
  have h3 : (insert 7 e).card ≤ e.card + 1 := Finset.card_insert_le _ _
  have h4 := hc e he
  omega

theorem edgesA_card : ∀ e ∈ edgesA, e.card = 2 := by decide +kernel

theorem edgesB_card : ∀ e ∈ edgesB, e.card = 2 := by decide +kernel

theorem hsA0 : ∀ s : Finset Vertex, ((∃ e ∈ edgesA, s ⊆ insert 6 (insert 7 e)) ∧ s.card = 0 + 1) ↔ ∃ i : Fin (nn 0), fA 0 i = s := by decide +kernel

theorem hiA0 : ∀ i j : Fin (nn 0), fA 0 i = fA 0 j → i = j := by decide +kernel

theorem hsA1 : ∀ s : Finset Vertex, ((∃ e ∈ edgesA, s ⊆ insert 6 (insert 7 e)) ∧ s.card = 1 + 1) ↔ ∃ i : Fin (nn 1), fA 1 i = s := by decide +kernel

theorem hiA1 : ∀ i j : Fin (nn 1), fA 1 i = fA 1 j → i = j := by decide +kernel

theorem hsA2 : ∀ s : Finset Vertex, ((∃ e ∈ edgesA, s ⊆ insert 6 (insert 7 e)) ∧ s.card = 2 + 1) ↔ ∃ i : Fin (nn 2), fA 2 i = s := by decide +kernel

theorem hiA2 : ∀ i j : Fin (nn 2), fA 2 i = fA 2 j → i = j := by decide +kernel

theorem hsA3 : ∀ s : Finset Vertex, ((∃ e ∈ edgesA, s ⊆ insert 6 (insert 7 e)) ∧ s.card = 3 + 1) ↔ ∃ i : Fin (nn 3), fA 3 i = s := by decide +kernel

theorem hiA3 : ∀ i j : Fin (nn 3), fA 3 i = fA 3 j → i = j := by decide +kernel

theorem hfA (k : ℕ) : Function.Injective (fA k) := by
  rcases k with _ | _ | _ | _ | k
  · exact fun i j h => hiA0 i j h
  · exact fun i j h => hiA1 i j h
  · exact fun i j h => hiA2 i j h
  · exact fun i j h => hiA3 i j h
  · intro i
    have : nn (k + 1 + 1 + 1 + 1) = 0 := rfl
    exact absurd i.2 (by omega)

theorem hsA (k : ℕ) (s : Finset Vertex) :
    (joinEdge edgesA s ∧ s.card = k + 1) ↔ ∃ i, fA k i = s := by
  rcases k with _ | _ | _ | _ | k
  · exact hsA0 s
  · exact hsA1 s
  · exact hsA2 s
  · exact hsA3 s
  · constructor
    · rintro ⟨h, hc⟩
      have := eCard edgesA edgesA_card s h
      omega
    · rintro ⟨i, _⟩
      have : nn (k + 1 + 1 + 1 + 1) = 0 := rfl
      exact absurd i.2 (by omega)

theorem hsB0 : ∀ s : Finset Vertex, ((∃ e ∈ edgesB, s ⊆ insert 6 (insert 7 e)) ∧ s.card = 0 + 1) ↔ ∃ i : Fin (nn 0), fB 0 i = s := by decide +kernel

theorem hiB0 : ∀ i j : Fin (nn 0), fB 0 i = fB 0 j → i = j := by decide +kernel

theorem hsB1 : ∀ s : Finset Vertex, ((∃ e ∈ edgesB, s ⊆ insert 6 (insert 7 e)) ∧ s.card = 1 + 1) ↔ ∃ i : Fin (nn 1), fB 1 i = s := by decide +kernel

theorem hiB1 : ∀ i j : Fin (nn 1), fB 1 i = fB 1 j → i = j := by decide +kernel

theorem hsB2 : ∀ s : Finset Vertex, ((∃ e ∈ edgesB, s ⊆ insert 6 (insert 7 e)) ∧ s.card = 2 + 1) ↔ ∃ i : Fin (nn 2), fB 2 i = s := by decide +kernel

theorem hiB2 : ∀ i j : Fin (nn 2), fB 2 i = fB 2 j → i = j := by decide +kernel

theorem hsB3 : ∀ s : Finset Vertex, ((∃ e ∈ edgesB, s ⊆ insert 6 (insert 7 e)) ∧ s.card = 3 + 1) ↔ ∃ i : Fin (nn 3), fB 3 i = s := by decide +kernel

theorem hiB3 : ∀ i j : Fin (nn 3), fB 3 i = fB 3 j → i = j := by decide +kernel

theorem hfB (k : ℕ) : Function.Injective (fB k) := by
  rcases k with _ | _ | _ | _ | k
  · exact fun i j h => hiB0 i j h
  · exact fun i j h => hiB1 i j h
  · exact fun i j h => hiB2 i j h
  · exact fun i j h => hiB3 i j h
  · intro i
    have : nn (k + 1 + 1 + 1 + 1) = 0 := rfl
    exact absurd i.2 (by omega)

theorem hsB (k : ℕ) (s : Finset Vertex) :
    (joinEdge edgesB s ∧ s.card = k + 1) ↔ ∃ i, fB k i = s := by
  rcases k with _ | _ | _ | _ | k
  · exact hsB0 s
  · exact hsB1 s
  · exact hsB2 s
  · exact hsB3 s
  · constructor
    · rintro ⟨h, hc⟩
      have := eCard edgesB edgesB_card s h
      omega
    · rintro ⟨i, _⟩
      have : nn (k + 1 + 1 + 1 + 1) = 0 := rfl
      exact absurd i.2 (by omega)

theorem charAll (k : ℕ) : (Lm nn fA k).charpoly = (Lm nn fB k).charpoly := by
  rcases k with _ | _ | _ | _ | k
  · exact cert0
  · exact cert1
  · exact cert2
  · exact cert3
  · have h : nn (k + 1 + 1 + 1 + 1) = 0 := rfl
    have : Lm nn fA (k + 1 + 1 + 1 + 1) = Lm nn fB (k + 1 + 1 + 1 + 1) := by
      funext i
      exact absurd i.2 (by omega)
    rw [this]

theorem charFinal (k : ℕ) :
    letI : Fintype (Face (joinEdge edgesA) k) := Fintype.ofFinite _
    letI : DecidableEq (Face (joinEdge edgesA) k) := Classical.decEq _
    letI : Fintype (Face (joinEdge edgesB) k) := Fintype.ofFinite _
    letI : DecidableEq (Face (joinEdge edgesB) k) := Classical.decEq _
    (laplacian (joinEdge edgesA) k).charpoly = (laplacian (joinEdge edgesB) k).charpoly := by
  have h1 := lapReduce (joinEdge edgesA) nn fA hfA hsA k
  have h2 := lapReduce (joinEdge edgesB) nn fB hfB hsB k
  exact h1.trans ((charAll k).trans h2.symm)


theorem simplyConn (edges : Finset (Finset Vertex)) (hne : edges.Nonempty) :
    SimplyConnectedSpace ↥(realization (joinEdge edges)) := by
  classical
  obtain ⟨e0, he0⟩ := hne
  let x0 : Vertex → ℝ := fun v => if v = 6 then 1 else 0
  have hx0 : x0 ∈ realization (joinEdge edges) := by
    simp only [realization, Set.mem_setOf_eq]
    refine ⟨fun v => by simp only [x0]; split_ifs <;> norm_num, ?_, ?_⟩
    · simp [x0]
    · refine ⟨e0, he0, fun v hv => ?_⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, x0] at hv
      have : v = 6 := by
        by_contra h
        simp [h] at hv
      subst this
      simp
  have hsc : StarConvex ℝ x0 (realization (joinEdge edges)) := by
    intro y hy a b ha hb hab
    simp only [realization, Set.mem_setOf_eq] at hy ⊢
    obtain ⟨hy1, hy2, e, he, hsub⟩ := hy
    refine ⟨fun v => ?_, ?_, e, he, fun v hv => ?_⟩
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, x0]
      have := hy1 v
      split_ifs <;> positivity
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum, hy2]
      simp [x0, hab]
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Pi.add_apply, Pi.smul_apply,
        smul_eq_mul, x0] at hv
      by_cases h6 : v = 6
      · subst h6
        simp
      · have hyv : y v ≠ 0 := by
          intro h
          apply hv
          simp [h6, h]
        exact hsub (by simpa using hyv)
  haveI : ContractibleSpace ↥(realization (joinEdge edges)) :=
    hsc.contractibleSpace ⟨x0, hx0⟩
  infer_instance


def Rel (X : Complex) (a b : Finset Vertex) : Prop :=
  X a ∧ a.card = 4 ∧ X b ∧ b.card = 4 ∧ (a ∩ b).card = 3

theorem Rel_symm (X : Complex) (a b : Finset Vertex) (h : Rel X a b) : Rel X b a := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  exact ⟨h3, h4, h1, h2, by rw [Finset.inter_comm]; exact h5⟩

theorem rtg_symm (X : Complex) {a b : Finset Vertex} (h : Relation.ReflTransGen (Rel X) a b) :
    Relation.ReflTransGen (Rel X) b a := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hbc ih => exact (Relation.ReflTransGen.single (Rel_symm X _ _ hbc)).trans ih

theorem pureThree (edges : Finset (Finset Vertex)) (hne : edges.Nonempty)
    (h4 : ∀ e ∈ edges, (insert 6 (insert 7 e)).card = 4) : PureThree (joinEdge edges) := by
  obtain ⟨e0, he0⟩ := hne
  refine ⟨⟨insert 6 (insert 7 e0), ⟨e0, he0, Finset.Subset.refl _⟩, h4 e0 he0⟩, ?_⟩
  intro s hs
  obtain ⟨e, he, hsub⟩ := hs
  exact ⟨insert 6 (insert 7 e), ⟨e, he, Finset.Subset.refl _⟩, h4 e he, hsub⟩

theorem h4A : ∀ e ∈ edgesA, (insert 6 (insert 7 e)).card = 4 := by decide +kernel

def tetsA : List (Finset Vertex) := [({0, 2, 6, 7} : Finset Vertex), ({0, 3, 6, 7} : Finset Vertex), ({0, 4, 6, 7} : Finset Vertex), ({0, 5, 6, 7} : Finset Vertex), ({1, 4, 6, 7} : Finset Vertex), ({1, 5, 6, 7} : Finset Vertex), ({2, 3, 6, 7} : Finset Vertex)]

theorem mem_tetsA : ∀ s : Finset Vertex, ((∃ e ∈ edgesA, s ⊆ insert 6 (insert 7 e)) ∧ s.card = 4) → s ∈ tetsA := by decide +kernel

theorem cA0 : Relation.ReflTransGen (Rel (joinEdge edgesA)) ({0, 2, 6, 7} : Finset Vertex) ({0, 2, 6, 7} : Finset Vertex) := Relation.ReflTransGen.refl

theorem cA1 : Relation.ReflTransGen (Rel (joinEdge edgesA)) ({0, 3, 6, 7} : Finset Vertex) ({0, 2, 6, 7} : Finset Vertex) :=
  (Relation.ReflTransGen.single (by unfold Rel joinEdge; decide +kernel)).trans cA0

theorem cA2 : Relation.ReflTransGen (Rel (joinEdge edgesA)) ({0, 4, 6, 7} : Finset Vertex) ({0, 2, 6, 7} : Finset Vertex) :=
  (Relation.ReflTransGen.single (by unfold Rel joinEdge; decide +kernel)).trans cA0

theorem cA3 : Relation.ReflTransGen (Rel (joinEdge edgesA)) ({0, 5, 6, 7} : Finset Vertex) ({0, 2, 6, 7} : Finset Vertex) :=
  (Relation.ReflTransGen.single (by unfold Rel joinEdge; decide +kernel)).trans cA0

theorem cA6 : Relation.ReflTransGen (Rel (joinEdge edgesA)) ({2, 3, 6, 7} : Finset Vertex) ({0, 2, 6, 7} : Finset Vertex) :=
  (Relation.ReflTransGen.single (by unfold Rel joinEdge; decide +kernel)).trans cA0

theorem cA4 : Relation.ReflTransGen (Rel (joinEdge edgesA)) ({1, 4, 6, 7} : Finset Vertex) ({0, 2, 6, 7} : Finset Vertex) :=
  (Relation.ReflTransGen.single (by unfold Rel joinEdge; decide +kernel)).trans cA2

theorem cA5 : Relation.ReflTransGen (Rel (joinEdge edgesA)) ({1, 5, 6, 7} : Finset Vertex) ({0, 2, 6, 7} : Finset Vertex) :=
  (Relation.ReflTransGen.single (by unfold Rel joinEdge; decide +kernel)).trans cA3

theorem connA (s : Finset Vertex) (h1 : joinEdge edgesA s) (h2 : s.card = 4) :
    Relation.ReflTransGen (Rel (joinEdge edgesA)) s ({0, 2, 6, 7} : Finset Vertex) := by
  have hm := mem_tetsA s ⟨h1, h2⟩
  simp only [tetsA, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with h | h | h | h | h | h | h
  · subst h; exact cA0
  · subst h; exact cA1
  · subst h; exact cA2
  · subst h; exact cA3
  · subst h; exact cA4
  · subst h; exact cA5
  · subst h; exact cA6
theorem faceConnA : FaceConnected (joinEdge edgesA) := by
  intro s t hs hs4 ht ht4
  exact (connA s hs hs4).trans (rtg_symm _ (connA t ht ht4))

theorem h4B : ∀ e ∈ edgesB, (insert 6 (insert 7 e)).card = 4 := by decide +kernel

def tetsB : List (Finset Vertex) := [({0, 2, 6, 7} : Finset Vertex), ({0, 4, 6, 7} : Finset Vertex), ({0, 5, 6, 7} : Finset Vertex), ({1, 2, 6, 7} : Finset Vertex), ({1, 4, 6, 7} : Finset Vertex), ({1, 5, 6, 7} : Finset Vertex), ({2, 3, 6, 7} : Finset Vertex)]

theorem mem_tetsB : ∀ s : Finset Vertex, ((∃ e ∈ edgesB, s ⊆ insert 6 (insert 7 e)) ∧ s.card = 4) → s ∈ tetsB := by decide +kernel

theorem cB0 : Relation.ReflTransGen (Rel (joinEdge edgesB)) ({0, 2, 6, 7} : Finset Vertex) ({0, 2, 6, 7} : Finset Vertex) := Relation.ReflTransGen.refl

theorem cB1 : Relation.ReflTransGen (Rel (joinEdge edgesB)) ({0, 4, 6, 7} : Finset Vertex) ({0, 2, 6, 7} : Finset Vertex) :=
  (Relation.ReflTransGen.single (by unfold Rel joinEdge; decide +kernel)).trans cB0

theorem cB2 : Relation.ReflTransGen (Rel (joinEdge edgesB)) ({0, 5, 6, 7} : Finset Vertex) ({0, 2, 6, 7} : Finset Vertex) :=
  (Relation.ReflTransGen.single (by unfold Rel joinEdge; decide +kernel)).trans cB0

theorem cB3 : Relation.ReflTransGen (Rel (joinEdge edgesB)) ({1, 2, 6, 7} : Finset Vertex) ({0, 2, 6, 7} : Finset Vertex) :=
  (Relation.ReflTransGen.single (by unfold Rel joinEdge; decide +kernel)).trans cB0

theorem cB6 : Relation.ReflTransGen (Rel (joinEdge edgesB)) ({2, 3, 6, 7} : Finset Vertex) ({0, 2, 6, 7} : Finset Vertex) :=
  (Relation.ReflTransGen.single (by unfold Rel joinEdge; decide +kernel)).trans cB0

theorem cB4 : Relation.ReflTransGen (Rel (joinEdge edgesB)) ({1, 4, 6, 7} : Finset Vertex) ({0, 2, 6, 7} : Finset Vertex) :=
  (Relation.ReflTransGen.single (by unfold Rel joinEdge; decide +kernel)).trans cB1

theorem cB5 : Relation.ReflTransGen (Rel (joinEdge edgesB)) ({1, 5, 6, 7} : Finset Vertex) ({0, 2, 6, 7} : Finset Vertex) :=
  (Relation.ReflTransGen.single (by unfold Rel joinEdge; decide +kernel)).trans cB2

theorem connB (s : Finset Vertex) (h1 : joinEdge edgesB s) (h2 : s.card = 4) :
    Relation.ReflTransGen (Rel (joinEdge edgesB)) s ({0, 2, 6, 7} : Finset Vertex) := by
  have hm := mem_tetsB s ⟨h1, h2⟩
  simp only [tetsB, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with h | h | h | h | h | h | h
  · subst h; exact cB0
  · subst h; exact cB1
  · subst h; exact cB2
  · subst h; exact cB3
  · subst h; exact cB4
  · subst h; exact cB5
  · subst h; exact cB6
theorem faceConnB : FaceConnected (joinEdge edgesB) := by
  intro s t hs hs4 ht ht4
  exact (connB s hs hs4).trans (rtg_symm _ (connB t ht ht4))

theorem degCount (X : Complex) (e : Equiv.Perm Vertex) (v : Vertex)
    (Y : Complex) (hiso : ∀ s, X s ↔ Y (s.map e.toEmbedding)) [DecidablePred X] [DecidablePred Y] :
    (Finset.univ.filter (fun s : Finset Vertex => X s ∧ s.card = 4 ∧ v ∈ s)).card =
      (Finset.univ.filter (fun s : Finset Vertex => Y s ∧ s.card = 4 ∧ e v ∈ s)).card := by
  apply Finset.card_bij (fun s _ => s.map e.toEmbedding)
  · intro s hs
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs ⊢
    refine ⟨(hiso s).1 hs.1, by simpa using hs.2.1, ?_⟩
    simp only [Finset.mem_map_equiv]
    simpa using hs.2.2
  · intro a _ b _ h
    exact Finset.map_injective _ h
  · intro t ht
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht
    refine ⟨t.map e.symm.toEmbedding, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have hmap : (t.map e.symm.toEmbedding).map e.toEmbedding = t := by
        rw [Finset.map_map]
        ext x
        simp
      refine ⟨(hiso _).2 (by rw [hmap]; exact ht.1), by simpa using ht.2.1, ?_⟩
      simp only [Finset.mem_map_equiv]
      simpa using ht.2.2
    · ext x
      simp

theorem notIso : ¬ Isomorphic (joinEdge edgesA) (joinEdge edgesB) := by
  rintro ⟨e, he⟩
  have h := @degCount (joinEdge edgesA) e 0 (joinEdge edgesB) he
    (inferInstanceAs (DecidablePred fun s => ∃ e ∈ edgesA, s ⊆ insert 6 (insert 7 e)))
    (inferInstanceAs (DecidablePred fun s => ∃ e ∈ edgesB, s ⊆ insert 6 (insert 7 e)))
  have hA : (Finset.univ.filter (fun s : Finset Vertex => (∃ e ∈ edgesA, s ⊆ insert 6 (insert 7 e)) ∧ s.card = 4 ∧ (0 : Vertex) ∈ s)).card = 4 := by decide +kernel
  have hB : ∀ w : Vertex, (Finset.univ.filter (fun s : Finset Vertex => (∃ e ∈ edgesB, s ⊆ insert 6 (insert 7 e)) ∧ s.card = 4 ∧ w ∈ s)).card ≠ 4 := by decide +kernel
  exact hB (e 0) (h.symm.trans hA)

theorem neA : edgesA.Nonempty := ⟨{0, 2}, by decide +kernel⟩

theorem neB : edgesB.Nonempty := ⟨{0, 2}, by decide +kernel⟩

end OMA.S_mo_498158

theorem OMA.solution : type_of% @OMA.S_mo_498158.main := by
  intro A B
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · exact OMA.S_mo_498158.pureThree _ OMA.S_mo_498158.neA OMA.S_mo_498158.h4A
  · exact OMA.S_mo_498158.faceConnA
  · exact OMA.S_mo_498158.simplyConn _ OMA.S_mo_498158.neA
  · exact OMA.S_mo_498158.pureThree _ OMA.S_mo_498158.neB OMA.S_mo_498158.h4B
  · exact OMA.S_mo_498158.faceConnB
  · exact OMA.S_mo_498158.simplyConn _ OMA.S_mo_498158.neB
  · exact OMA.S_mo_498158.notIso
  · exact OMA.S_mo_498158.charFinal
