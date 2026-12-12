import OMAStatements.S_mo_375807

/-! ## Exactness of the incidence and face-gradient operators on the sphere -/

namespace Road375
open Finset Module Matrix OMA.S_mo_375807
open scoped Classical
noncomputable section

variable {E V F : Type} {n : ℕ} (G : Roads E V F n)

def primal : Matrix V E ℚ := Matrix.of fun v e =>
  (if G.black e = v then 1 else 0) - (if G.white e = v then 1 else 0)

def gradient : Matrix E F ℚ := Matrix.of fun e f =>
  (if G.plus e = f then 1 else 0) - (if G.minus e = f then 1 else 0)

lemma primal_eval [Fintype V] (x : V → ℚ) (e : E) :
    (primal G)ᵀ.mulVecLin x e = x (G.black e) - x (G.white e) := by
  change (∑ v, primal G v e * x v) = _
  simp [primal,sub_mul,ite_mul,sum_sub_distrib]

lemma grad_eval [Fintype F] (x : F → ℚ) (e : E) :
    (gradient G).mulVecLin x e = x (G.plus e) - x (G.minus e) := by
  simp [gradient,mulVec,dotProduct,sub_mul,ite_mul,sum_sub_distrib]

variable [Fintype E] [Fintype V] [Fintype F] {G}

lemma telescope (s : Sphere G) (x : F → ℚ) :
    (primal G).mulVecLin ((gradient G).mulVecLin x) = 0 := by
  funext v
  have a := Equiv.sum_comp G.turnB (fun e => if G.black e = v then x (G.minus e) else 0)
  have b := Equiv.sum_comp G.turnW (fun e => if G.white e = v then x (G.minus e) else 0)
  simp only [(s.turnsB _).1,(s.turnsB _).2] at a
  simp only [(s.turnsW _).1,(s.turnsW _).2] at b
  change ∑ e, primal G v e * (gradient G).mulVecLin x e = 0
  simp only [primal,of_apply,grad_eval,sub_mul,mul_sub,ite_mul,one_mul,zero_mul,sum_sub_distrib]
  rw [a,b]
  ring

lemma primal_ker (s : Sphere G) :
    finrank ℚ (LinearMap.ker (primal G)ᵀ.mulVecLin) ≤ G.roots.card := by
  let r : LinearMap.ker (primal G)ᵀ.mulVecLin →ₗ[ℚ] (↥G.roots → ℚ) :=
    { toFun x v := x.val v.val
      map_add' _ _ := rfl
      map_smul' _ _ := rfl }
  have t : Function.Injective r := by
    intro x y eq
    apply Subtype.ext
    funext v
    by_contra ne
    let S := univ.filter fun w => x.val w ≠ y.val w
    have h (e : E) : G.black e ∈ S ↔ G.white e ∈ S := by
      have u := congrFun (LinearMap.mem_ker.mp x.property) e
      have w := congrFun (LinearMap.mem_ker.mp y.property) e
      rw [primal_eval,Pi.zero_apply,sub_eq_zero] at u w
      simp [S,u,w]
    obtain ⟨z,hz,k⟩ := s.components S ⟨v,mem_filter.mpr ⟨mem_univ _,ne⟩⟩ h
    exact (mem_filter.mp hz).2 (congrFun eq ⟨z,k⟩)
  simpa [finrank_pi] using LinearMap.finrank_le_finrank_of_injective t

lemma gradient_ker (s : Sphere G) :
    finrank ℚ (LinearMap.ker (gradient G).mulVecLin) ≤ 1 := by
  let r : LinearMap.ker (gradient G).mulVecLin →ₗ[ℚ] ℚ :=
    { toFun x := x.val (G.sector 0)
      map_add' _ _ := rfl
      map_smul' _ _ := rfl }
  have t : Function.Injective r := by
    intro x y eq
    apply Subtype.ext
    funext v
    by_contra ne
    let S := univ.filter fun w => x.val w ≠ y.val w
    have h : S ≠ univ := by
      intro e
      exact (mem_filter.mp (show G.sector 0 ∈ S from e.symm ▸ mem_univ _)).2 eq
    obtain ⟨e,k⟩ := s.dual S ⟨v,mem_filter.mpr ⟨mem_univ _,ne⟩⟩ h
    have u := congrFun (LinearMap.mem_ker.mp x.property) e
    have w := congrFun (LinearMap.mem_ker.mp y.property) e
    rw [grad_eval,Pi.zero_apply,sub_eq_zero] at u w
    simp [S,u,w] at k
  simpa using LinearMap.finrank_le_finrank_of_injective t

lemma exact_faces (s : Sphere G) :
    LinearMap.range (gradient G).mulVecLin = LinearMap.ker (primal G).mulVecLin := by
  apply Submodule.eq_of_le_of_finrank_le
  · rintro _ ⟨x,rfl⟩
    exact LinearMap.mem_ker.mpr (telescope s x)
  · have a := (primal G).mulVecLin.finrank_range_add_finrank_ker
    have d := (primal G)ᵀ.mulVecLin.finrank_range_add_finrank_ker
    have g := (gradient G).mulVecLin.finrank_range_add_finrank_ker
    have e := (primal G).rank_transpose
    unfold Matrix.rank at e
    rw [finrank_pi] at a d g
    have v := primal_ker s
    have w := gradient_ker s
    have t := s.euler
    omega

end
end Road375

/-! ## Integral face potentials for all matching differences -/

namespace Road375
open Finset Matrix OMA.S_mo_375807
open scoped Classical
noncomputable section

variable {E V F : Type} {n : ℕ} {G : Roads E V F n}

def shift (G : Roads E V F n) (r : E → ℤ) (H : F → ℤ) : E → ℤ :=
  fun e => r e + H (G.plus e) - H (G.minus e)

def Feasible (G : Roads E V F n) (r : E → ℤ) (H : F → ℤ) :=
  ∀ e, H (target G e) ≤ H (source G e) + toll r e

variable {H : F → ℤ} {x r : E → ℤ}

lemma feasible : Feasible G r H ↔ ∀ e, shift G r H e = 0 ∨ shift G r H e = 1 := by
  constructor
  · intro h e
    have a := h (e,true)
    have b := h (e,false)
    simp only [source,target,toll,if_true,Bool.false_eq_true,if_false,shift] at a b ⊢
    omega
  · rintro h ⟨e,b⟩
    have t := h e
    unfold shift at t
    cases b <;> simp [source,target,toll] <;> omega

variable [Fintype E]

lemma degree_sub (G : Roads E V F n) (x r : E → ℤ) :
    degree G (x-r) = degree G x - degree G r := by
  funext v
  simp only [degree,Pi.sub_apply,sub_mul,sum_sub_distrib]

lemma cast_degree (G : Roads E V F n) (x : E → ℤ) (v : V) :
    (primal G).mulVecLin (fun e => (x e : ℚ)) v = (degree G x v : ℚ) := by
  change (∑ e, primal G v e * (x e : ℚ)) = _
  simp only [primal,of_apply,degree]
  push_cast
  apply sum_congr rfl
  intro e _
  split_ifs <;> simp

variable [Fintype V] [Fintype F]

lemma every_difference (s : Sphere G) (a : degree G x = degree G r) :
    ∃ H, x = shift G r H := by
  have h : (fun e => ((x-r) e : ℚ)) ∈ LinearMap.range (gradient G).mulVecLin := by
    rw [exact_faces s,LinearMap.mem_ker]
    funext v
    rw [cast_degree,degree_sub,a,sub_self]
    simp
  obtain ⟨f,t⟩ := h
  refine ⟨fun v => ⌊f v⌋,?_⟩
  funext e
  have y := congrFun t e
  rw [grad_eval,sub_eq_iff_eq_add',Pi.sub_apply] at y
  simp only [shift,y,Int.floor_add_intCast]
  omega

lemma same_degree (s : Sphere G) (r : E → ℤ) (H : F → ℤ) :
    degree G (shift G r H) = degree G r := by
  have t := telescope s (fun v => (H v : ℚ))
  have e : (gradient G).mulVecLin (fun v => (H v : ℚ)) =
      fun e => ((shift G r H - r) e : ℚ) := by
    funext e
    rw [grad_eval,Pi.sub_apply,shift]
    push_cast
    ring
  rw [e] at t
  apply sub_eq_zero.mp
  rw [← degree_sub]
  funext v
  have w := congrFun t v
  rw [cast_degree,Pi.zero_apply] at w
  exact_mod_cast w

end
end Road375

/-! ## Propagation stabilizes in at most one pass per region -/

namespace Road375
open Finset OMA.S_mo_375807
open scoped Classical
noncomputable section

variable {E V F : Type} {n : ℕ} {G : Roads E V F n}
variable [Fintype E] {r : E → ℤ} {H : F → ℤ}

def spanCost (r : E → ℤ) : ℤ := 1 + ∑ e, |r e|

lemma toll_max (r : E → ℤ) (e : E × Bool) : toll r e ≤ spanCost r := by
  have q : |r e.1| ≤ ∑ a, |r a| :=
    single_le_sum (fun a _ => abs_nonneg (r a)) (mem_univ e.1)
  have l := neg_le_abs (r e.1)
  have u := le_abs_self (r e.1)
  unfold toll spanCost
  split <;> omega

lemma retain (G : Roads E V F n) (r : E → ℤ) (d : F → ℤ) (v : F) :
    pass G r d v ≤ d v := min'_le _ _ (mem_insert_self _ _)

lemma cross (G : Roads E V F n) (r : E → ℤ) (d : F → ℤ) (e : E × Bool) :
    pass G r d (target G e) ≤ d (source G e) + toll r e := by
  apply min'_le
  exact mem_insert_of_mem (mem_image.mpr ⟨e,mem_univ _,by simp [offer]⟩)

lemma winner (G : Roads E V F n) (r : E → ℤ) (d : F → ℤ) (v : F)
    (u : pass G r d v < d v) :
    ∃ e, target G e = v ∧ pass G r d v = d (source G e) + toll r e := by
  have q : pass G r d v ∈ insert (d v) (univ.image (offer G r d v)) := min'_mem _ _
  obtain ⟨e,_,h⟩ := mem_image.mp ((mem_insert.mp q).resolve_left u.ne)
  unfold offer at h
  split at h
  · exact ⟨e,by assumption,h.symm⟩
  · exact False.elim (u.ne h.symm)

lemma smaller [Fintype F] (G : Roads E V F n) (r : E → ℤ) (i : ZMod n) (k : ℕ) :
    labels G r i (k+1) ≤ labels G r i k := retain G r _

lemma relaxation_fixed {d : F → ℤ} (e : pass G r d = d) : Feasible G r d := by
  intro a
  exact le_trans (le_of_eq (congrFun e.symm _)) (cross G r d a)

variable [Fintype F]

def low (d H : F → ℤ) (v : F) := univ.filter (fun y => d y - H y ≤ d v - H v)

lemma grow (s : Feasible G r H) (i : ZMod n) (k : ℕ) (v : F)
    (h : labels G r i (k+1) v < labels G r i k v) :
    k+2 ≤ (low (labels G r i (k+1)) H v).card := by
  induction k generalizing v with
  | zero =>
    change labels G r i 1 v < labels G r i 0 v at h
    obtain ⟨e,u,a⟩ := winner G r (labels G r i 0) v h
    let w := source G e
    have bound : labels G r i 0 w - H w ≤ labels G r i 1 v - H v := by
      have y := s e
      rw [u] at y
      change labels G r i 1 v = labels G r i 0 w + toll r e at a
      change H v ≤ H w + toll r e at y
      omega
    have ne : v ≠ w := by
      rintro rfl
      omega
    have b : ({v,w} : Finset F) ⊆ low (labels G r i 1) H v := by
      intro z hz
      simp only [mem_insert,mem_singleton] at hz
      rcases hz with rfl|rfl
      · exact mem_filter.mpr ⟨mem_univ _,le_rfl⟩
      · exact mem_filter.mpr ⟨mem_univ _,(sub_le_sub_right (smaller G r i 0 _) _).trans bound⟩
    simpa [ne] using card_le_card b
  | succ k ih =>
    obtain ⟨e,u,a⟩ := winner G r (labels G r i (k+1)) v h
    let w := source G e
    have y := s e
    have z := cross G r (labels G r i k) e
    rw [u] at y z
    change H v ≤ H w + toll r e at y
    change labels G r i (k+1) v ≤ labels G r i k w + toll r e at z
    change labels G r i (k+1+1) v = labels G r i (k+1) w + toll r e at a
    have ub : labels G r i (k+1) w - H w < labels G r i (k+1) v - H v := by omega
    have r₀ := ih w (by omega)
    have p : v ∉ low (labels G r i (k+1)) H w := fun l => ub.not_ge (mem_filter.mp l).2
    have b : insert v (low (labels G r i (k+1)) H w) ⊆
        low (labels G r i (k+1+1)) H v := by
      intro t ht
      refine mem_filter.mpr ⟨mem_univ _,?_⟩
      rcases mem_insert.mp ht with rfl|ht
      · exact le_rfl
      · have l : labels G r i (k+1) t - H t ≤ labels G r i (k+1) w - H w :=
          (mem_filter.mp ht).2
        have q : labels G r i (k+1+1) t ≤ labels G r i (k+1) t := smaller G r i (k+1) t
        omega
    have c := card_le_card b
    rw [card_insert_of_notMem p] at c
    omega

lemma stops (s : Feasible G r H) (i : ZMod n) :
    pass G r (labels G r i (Fintype.card F)) = labels G r i (Fintype.card F) := by
  funext v
  apply le_antisymm (retain _ _ _ _)
  by_contra! u
  have e := (grow s i (Fintype.card F) v u).trans (card_le_univ _)
  omega

end
end Road375

/-! ## Bounding all normalized potentials using dual connectivity -/

namespace Road375
open Finset OMA.S_mo_375807
open scoped Classical
noncomputable section

variable {E V F : Type} {n : ℕ} {G : Roads E V F n}
variable [Fintype E] [Fintype F] {r : E → ℤ} {H : F → ℤ}

def band (r : E → ℤ) (H : F → ℤ) (w : F) (k : ℕ) :=
  univ.filter fun v => H v - H w ≤ (k : ℤ) * spanCost r

lemma span_pos (r : E → ℤ) : 0 ≤ spanCost r := by unfold spanCost; positivity

lemma anchor_mem (r : E → ℤ) (H : F → ℤ) (w : F) (k : ℕ) : w ∈ band r H w k :=
  mem_filter.mpr ⟨mem_univ _,by rw [sub_self]; exact mul_nonneg (by positivity) (span_pos _)⟩

lemma wider (r : E → ℤ) (H : F → ℤ) (w : F) (k : ℕ) :
    band r H w k ⊆ band r H w (k+1) := by
  intro v h
  exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp h).2.trans
    (mul_le_mul_of_nonneg_right (by norm_cast; omega) (span_pos _))⟩

lemma reaches (h : Feasible G r H) (w : F) (k : ℕ) (e : E × Bool)
    (p : source G e ∈ band r H w k) : target G e ∈ band r H w (k+1) := by
  have s : H (source G e) - H w ≤ (k:ℤ) * spanCost r := (mem_filter.mp p).2
  refine mem_filter.mpr ⟨mem_univ _,?_⟩
  rw [Nat.cast_succ,add_mul,one_mul]
  have u := h e
  have v := toll_max r e
  omega

variable [Fintype V]

lemma large_band (s : Sphere G) (h : Feasible G r H) (w : F) (k : ℕ) (b : k ≤ Fintype.card F) :
    k ≤ (band r H w k).card := by
  induction k with
  | zero => exact Nat.zero_le _
  | succ k ih =>
    have a := wider r H w k
    by_cases c : band r H w k = univ
    · rw [c] at a
      exact b.trans (by simpa using card_le_card a)
    obtain ⟨e,v⟩ := s.dual _ ⟨w,anchor_mem r H w k⟩ c
    have t : band r H w k ⊂ band r H w (k+1) := by
      refine ⟨a,?_⟩
      rintro x
      rcases v with v|v
      · exact v.2 (x (reaches h w k (e,true) v.1))
      · exact v.2 (x (reaches h w k (e,false) v.1))
    exact Nat.succ_le_of_lt ((ih (by omega)).trans_lt (card_lt_card t))

lemma capped (s : Sphere G) (h : Feasible G r H) (w v : F) :
    H v - H w ≤ (Fintype.card F : ℤ) * spanCost r := by
  have e : band r H w (Fintype.card F) = univ :=
    eq_univ_of_card _ (le_antisymm (card_le_univ _) (large_band s h w _ le_rfl))
  exact (mem_filter.mp (show v ∈ band r H w (Fintype.card F) from e.symm ▸ mem_univ _)).2

lemma lower (s : Sphere G) (h : Feasible G r H) (i : ZMod n) (k : ℕ) (v : F) :
    H v - H (G.sector i) ≤ labels G r i k v := by
  induction k generalizing v with
  | zero =>
    simp only [labels]
    split
    · next t => rw [t,sub_self]
    · exact capped s h _ _
  | succ k ih =>
    rw [labels]
    rcases (retain G r (labels G r i k) v).eq_or_lt with e|u
    · rw [e]
      exact ih _
    obtain ⟨a,rfl,z⟩ := winner _ _ _ _ u
    rw [z]
    have t := h a
    have j := ih (source G a)
    omega

lemma at_anchor (s : Sphere G) (h : Feasible G r H) (i : ZMod n) (k : ℕ) :
    labels G r i k (G.sector i) = 0 := by
  induction k with
  | zero => simp [labels]
  | succ k ih =>
    have a : labels G r i (k+1) (G.sector i) ≤ labels G r i k (G.sector i) := smaller G r i k (G.sector i)
    have t := lower s h i (k+1) (G.sector i)
    omega

end
end Road375

/-! ## Simultaneous sharpness of the cyclic prefix bounds -/

namespace Road375
open Finset OMA.S_mo_375807
open scoped Classical
noncomputable section

variable {E V F : Type} {n : ℕ} (G : Roads E V F n)

lemma append (x : E → ℤ) (i : ZMod n) (k : ℕ) :
    prefixCount G x i (k+1) = prefixCount G x i k + useAt G x (i + (k:ZMod n)) :=
  sum_range_succ _ _

lemma advance (x : E → ℤ) (i : ZMod n) (k : ℕ) :
    prefixCount G x i (k+1) = prefixCount G x (i+1) k + useAt G x i := by
  rw [prefixCount,sum_range_succ',prefixCount]
  simp only [Nat.cast_succ,Nat.cast_zero,add_zero]
  congr 1
  apply sum_congr rfl
  intro t _
  congr 1
  ac_rfl

variable [Fintype E] [Fintype V] [Fintype F] {G}

lemma rim_sum (s : Sphere G) (r : E → ℤ) (H : F → ℤ) (i : ZMod n) (k : ℕ) :
    prefixCount G (shift G r H) i k =
      prefixCount G r i k + H (G.sector (i + (k:ZMod n))) - H (G.sector i) := by
  induction k with
  | zero => simp [prefixCount]
  | succ k ih =>
    rw [append,append,ih,Nat.cast_succ,← add_assoc i (k:ZMod n) 1]
    simp only [useAt,shift,(s.rim _).1,(s.rim _).2]
    omega

variable {r x y : E → ℤ} {a : V → ℤ}

lemma potential (s : Sphere G) (u : degree G r = a) (t : Matching G a x) :
    ∃ H, Feasible G r H ∧ x = shift G r H := by
  obtain ⟨H,e⟩ := every_difference s (t.1.trans u.symm)
  exact ⟨H,feasible.mpr (by rw [← e]; exact t.2),e⟩

lemma stable (s : Sphere G) (u : degree G r = a) (ne : ∃ x, Matching G a x) (i : ZMod n) :
    pass G r (labels G r i (Fintype.card F)) = labels G r i (Fintype.card F) := by
  obtain ⟨x,v⟩ := ne
  obtain ⟨_,t,_⟩ := potential s u v
  exact stops t i

lemma leading (s : Sphere G) (u : degree G r = a) (ne : ∃ x, Matching G a x) (i : ZMod n) :
    Leading G a i (probe G r i) := by
  let d := labels G r i (Fintype.card F)
  change Leading G a i (shift G r d)
  constructor
  · exact ⟨(same_degree s r d).trans u,feasible.mp (relaxation_fixed (stable s u ne i))⟩
  · intro x t k
    obtain ⟨H,h,rfl⟩ := potential s u t
    rw [rim_sum s,rim_sum s]
    have e : d (G.sector i) = 0 := at_anchor s h _ _
    have z : H (G.sector (i + (k:ZMod n))) - H (G.sector i) ≤ d (G.sector (i + (k:ZMod n))) :=
      lower s h _ _ _
    omega

variable [NeZero n]

omit [Fintype V] [Fintype F] in
lemma same_boundary {i : ZMod n} (u : Leading G a i x) (v : Leading G a i y) :
    useAt G x = useAt G y := by
  have h (k : ℕ) := le_antisymm (v.2 x u.1 k) (u.2 y v.1 k)
  funext j
  have e := h ((j-i).val+1)
  rw [append,append,h,ZMod.natCast_zmod_val,show i+(j-i)=j by abel] at e
  exact add_left_cancel e

lemma minimum {i : ZMod n} (s : Sphere G)
    (u : Leading G a (i+1) x) (v : Matching G a y) : useAt G x i ≤ useAt G y i := by
  obtain ⟨H,_,e⟩ := potential s v.1 u.1
  have t := u.2 y v ((i-(i+1)).val)
  rw [e,rim_sum s,ZMod.natCast_zmod_val,show i+1+(i-(i+1))=i by abel] at t
  rw [e,useAt,useAt,shift,(s.rim i).1,(s.rim i).2]
  omega

end
end Road375

/-! ## Following an oriented difference until the first return to the hub -/

namespace Road375
open Finset OMA.S_mo_375807
open scoped Classical
noncomputable section

variable {E V : Type}

def one (v w : V) : ℤ := if v=w then 1 else 0

def net (S : Finset E) (p q : E → V) (v : V) : ℤ :=
  ∑ e ∈ S, (one (p e) v - one (q e) v)

lemma net_erase {S : Finset E} {e : E} (h : e ∈ S) (p q : E → V) (v : V) :
    net (S.erase e) p q v + (one (p e) v - one (q e) v) = net S p q v :=
  sum_erase_add _ _ h

lemma net_insert {S : Finset E} {e : E} (h : e ∉ S) (p q : E → V) (v : V) :
    net (insert e S) p q v = one (p e) v - one (q e) v + net S p q v :=
  sum_insert h

lemma trail (p q : E → V) (y : V) (S : Finset E) (x : V)
    (h : ∀ v, net S p q v = one x v - one y v) :
    ∃ T : Finset E, T ⊆ S ∧ (∀ v, net T p q v = one x v - one y v) ∧
      ∀ e ∈ T, p e ≠ y := by
  induction S using Finset.strongInductionOn generalizing x with
  | _ S ih =>
    by_cases t : x=y
    · exact ⟨∅,empty_subset _,by simp [net,t],by simp⟩
    have u : ∃ e ∈ S, p e=x := by
      by_contra! b
      have e : net S p q x ≤ 0 := by
        apply sum_nonpos
        intro a ha
        simp only [one,if_neg (b a ha)]
        split <;> norm_num
      rw [h] at e
      simp [one,Ne.symm t] at e
    obtain ⟨e,he,r⟩ := u
    have a (v : V) : net (S.erase e) p q v = one (q e) v - one y v := by
      have j := net_erase he p q v
      rw [h,r] at j
      omega
    obtain ⟨T,s,b,d⟩ := ih (S.erase e) (erase_ssubset he) (q e) a
    have w : e ∉ T := fun u => (mem_erase.mp (s u)).1 rfl
    refine ⟨insert e T,insert_subset he (s.trans (erase_subset _ _)),?_,?_⟩
    · intro v
      rw [net_insert w,b,r]
      omega
    · intro a ha
      rcases mem_insert.mp ha with rfl|k
      · exact r ▸ t
      · exact d _ k

lemma cycle_through {p q : E → V} {S : Finset E} (h : ∀ v, net S p q v = 0)
    {e : E} (u : e ∈ S) :
    ∃ C : Finset E, C ⊆ S ∧ (∀ v, net C p q v = 0) ∧ e ∈ C ∧
      ∀ a ∈ C, p a = p e → a=e := by
  have eq (v : V) : net (S.erase e) p q v = one (q e) v - one (p e) v := by
    have t := net_erase u p q v
    rw [h] at t
    omega
  obtain ⟨T,s,b,d⟩ := trail p q _ _ _ eq
  have w : e ∉ T := fun t => (mem_erase.mp (s t)).1 rfl
  refine ⟨insert e T,insert_subset u (s.trans (erase_subset _ _)),?_,mem_insert_self _ _,?_⟩
  · intro v
    rw [net_insert w,b]
    omega
  · intro a ha r
    exact (mem_insert.mp ha).resolve_right (fun k => d _ k r)

end
end Road375

/-! ## Exchanging a balanced component rules out any other loss -/

namespace Road375
open Finset OMA.S_mo_375807
open scoped Classical
noncomputable section

variable {E V F : Type} {n : ℕ} (G : Roads E V F n)

def tail (x : E → ℤ) (e : E) := if x e = 1 then G.black e else G.white e
def head (x : E → ℤ) (e : E) := if x e = 1 then G.white e else G.black e

def correction (x y : E → ℤ) (C : Finset E) : E → ℤ :=
  fun e => if e ∈ C then x e - y e else 0

variable [Fintype E] {G} {a : V → ℤ} {x y : E → ℤ}

def changed (x y : E → ℤ) := univ.filter fun e => x e ≠ y e

lemma all_changed (x y : E → ℤ) : correction x y (changed x y) = x-y := by
  funext e
  by_cases t : x e = y e <;> simp [correction,changed,t]

lemma net_degree (h : Matching G a x) (k : Matching G a y)
    {T : Finset E} (s : T ⊆ changed x y) (v : V) :
    net T (tail G x) (head G x) v = degree G (correction x y T) v := by
  unfold degree
  simp only [correction,ite_mul,zero_mul,← sum_filter]
  rw [filter_mem_eq_inter,univ_inter]
  apply sum_congr rfl
  intro e he
  have t : x e ≠ y e := (mem_filter.mp (s he)).2
  rcases h.2 e with hx|hx <;> rcases k.2 e with hy|hy
  · exact False.elim (t (hx.trans hy.symm))
  · simp [tail,head,hx,hy,one]
  · simp [tail,head,hx,hy,one]
  · exact False.elim (t (hx.trans hy.symm))

lemma net_zero (h : Matching G a x) (k : Matching G a y) :
    ∀ v, net (changed x y) (tail G x) (head G x) v = 0 := by
  intro v
  rw [net_degree h k (Subset.refl _),all_changed,degree_sub,h.1,k.1,sub_self,Pi.zero_apply]

lemma switch_first (h : Matching G a x) (k : Matching G a y)
    {C : Finset E} (e : degree G (correction x y C) = 0) :
    Matching G a (x - correction x y C) := by
  refine ⟨by rw [degree_sub,h.1,e,sub_zero],?_⟩
  intro t
  simp only [Pi.sub_apply,correction]
  split
  · have := k.2 t
    omega
  · rw [sub_zero]
    exact h.2 t

lemma switch_second (h : Matching G a x) (k : Matching G a y)
    {C : Finset E} (e : degree G (correction x y C) = 0) :
    Matching G a (y + correction x y C) := by
  have z : correction y x C = 0 - correction x y C := by
    funext t
    simp only [Pi.sub_apply,Pi.zero_apply,correction]
    split <;> omega
  have d : degree G (correction y x C) = 0 := by
    rw [z,degree_sub,e,sub_zero]
    funext v
    simp [degree]
  have b := switch_first k h d
  rwa [z,zero_sub,sub_neg_eq_add] at b

lemma bit (h : Matching G a x) (i : ZMod n) : useAt G x i = 0 ∨ useAt G x i = 1 := by
  have := h.2 (G.spoke i)
  unfold useAt
  omega

lemma loss {i : ZMod n} (u : Leading G a i x) (v : Leading G a (i+1) y)
    {δ : E → ℤ} (c : Matching G a (x-δ)) (d : Matching G a (y+δ)) :
    ∀ k, 0 ≤ (∑ t ∈ range k, -δ (G.spoke (i + (t:ZMod n)))) ∧
       (∑ t ∈ range k, -δ (G.spoke (i+1 + (t:ZMod n)))) ≤ 0 := by
  intro k
  have e := u.2 _ c k
  have f := v.2 _ d k
  simp only [prefixCount,useAt,Pi.add_apply,Pi.sub_apply,sub_sub_eq_add_sub,sub_add_eq_sub_sub,
    sum_sub_distrib,sum_add_distrib] at e f
  rw [sum_neg_distrib,sum_neg_distrib]
  omega

variable [Fintype V] [Fintype F] [NeZero n]

lemma other_held (s : Sphere G) {i : ZMod n} (u : Leading G a i x) (v : Leading G a (i+1) y)
    (j : ZMod n) (z : i ≠ j) : useAt G x j ≤ useAt G y j := by
  by_contra! bad
  have m : x (G.spoke j) = 0 ∧ y (G.spoke j) = 1 := by
    have l := u.1.2 (G.spoke j)
    have t := v.1.2 (G.spoke j)
    unfold useAt at bad
    omega
  have t : G.spoke j ∈ changed x y := by simp [changed,m.1,m.2]
  obtain ⟨C,p,f,g,r⟩ := cycle_through (net_zero u.1 v.1) t
  let δ := correction x y C
  have w : degree G δ = 0 := by
    funext e
    exact (net_degree u.1 v.1 p e).symm.trans (f e)
  have l := loss u v (switch_first u.1 v.1 w) (switch_second u.1 v.1 w)
  have h : 0 ≤ δ (G.spoke i) := by
    by_contra! t
    have d : G.spoke i ∈ C ∧ x (G.spoke i) = 0 := by
      have tx := u.1.2 (G.spoke i)
      have ty := v.1.2 (G.spoke i)
      unfold δ correction at t
      split at t <;> first | omega | exact ⟨by assumption,by omega⟩
    have eq : tail G x (G.spoke i) = tail G x (G.spoke j) := by
      simp [tail,d.2,m.1,(s.spokes _).mpr ⟨_,rfl⟩]
    exact z (G.spoke.injective (r _ d.1 eq))
  have zeros (k : ℕ) : ∑ t ∈ range k, -δ (G.spoke (i + (t:ZMod n))) = 0 := by
    cases k with
    | zero => simp
    | succ k =>
      refine le_antisymm ?_ (l _).1
      rw [sum_range_succ']
      have b := (l k).2
      simp only [Nat.cast_succ,Nat.cast_zero,add_zero,add_comm (↑_ : ZMod n) 1,
        ← add_assoc]
      simpa only [add_comm i (1:ZMod n)] using add_nonpos b (neg_nonpos.mpr h)
  have e := zeros ((j-i).val+1)
  rw [sum_range_succ,zeros,ZMod.natCast_zmod_val,show i+(j-i)=j by abel] at e
  simp [δ,correction,g,m.1,m.2] at e

end
end Road375

/-! ## Permutation and fixed-point colors from the cyclic differences -/

namespace Road375
open Finset OMA.S_mo_375807
open scoped Classical
noncomputable section

variable {E V F : Type} {n : ℕ} [NeZero n]

omit [NeZero n] in
lemma one_z (i j : ZMod n) : one i j = if i=j then 1 else 0 := by
  unfold one
  split_ifs <;> rfl

lemma unique_one (w : ZMod n → ℤ) (h : ∀ i, 0 ≤ w i) (s : ∑ i, w i = 1) :
    ∃ j, w = one j := by
  have p : ∃ j, 0 < w j := by
    by_contra! z
    have e := sum_nonpos (s:=univ) (fun i _ => z i)
    omega
  obtain ⟨j,t⟩ := p
  have b : w j ≤ 1 := (single_le_sum (fun i _ => h i) (mem_univ j)).trans_eq s
  refine ⟨j,?_⟩
  funext k
  by_cases u : j=k
  · subst k
    simp [one]
    omega
  · have e := sum_le_sum_of_subset_of_nonneg (subset_univ ({j,k} : Finset (ZMod n)))
      (f:=w) (fun i _ _ => h i)
    rw [sum_pair u,s] at e
    have v := h k
    simp only [one,if_neg u]
    omega

lemma shift_sum (x : ZMod n → ℤ) : ∑ j, x (j+1) = ∑ j, x j :=
  Equiv.sum_comp (Equiv.addRight (1 : ZMod n)) x

variable [Fintype E] [Fintype V] [Fintype F]
variable {G : Roads E V F n} {a : V → ℤ} {r : E → ℤ}

lemma same_size (s : Sphere G) {x y : E → ℤ} (u : Matching G a x) (v : Matching G a y) :
    ∑ j, (useAt G y j - useAt G x j) = 0 := by
  obtain ⟨H,e⟩ := every_difference s (v.1.trans u.1.symm)
  have q (j : ZMod n) : useAt G y j - useAt G x j =
      H (G.sector (j+1)) - H (G.sector j) := by
    rw [e,useAt,useAt,shift,(s.rim j).1,(s.rim j).2]
    omega
  simp only [q,sum_sub_distrib]
  exact sub_eq_zero.mpr (shift_sum (fun j => H (G.sector j)))

lemma step_row (s : Sphere G) (u : degree G r = a) (ne : ∃ x, Matching G a x) (i j : ZMod n) :
    useAt G (probe G r (i+1)) j - useAt G (probe G r i) j + one i j =
      one (readout G r i) j := by
  have x := leading s u ne i
  have y := leading s u ne (i+1)
  let w (t : ZMod n) := useAt G (probe G r (i+1)) t - useAt G (probe G r i) t + one i t
  have z (t : ZMod n) : 0 ≤ w t := by
    unfold w one
    split
    · have d := bit x.1 t
      have f := bit y.1 t
      omega
    · next b =>
        have e := other_held s x y t b
        omega
  have g : ∑ t, w t = 1 := by
    unfold w
    rw [sum_add_distrib,same_size s x.1 y.1]
    simp [one_z]
  obtain ⟨k,h⟩ := unique_one w z g
  have l : ∑ t, w t • t = k := by rw [h]; simp [one,ite_smul]
  have v : ∑ t, w t • t = readout G r i := by
    simp only [w,add_smul,sum_add_distrib,readout]
    simp [one,ite_smul,add_comm]
  rw [← v,l]
  exact congrFun h j

lemma permutation (s : Sphere G) (u : degree G r = a) (ne : ∃ x, Matching G a x) :
    Function.Bijective (readout G r) := by
  apply Finite.surjective_iff_bijective.mp
  intro j
  have sum : ∑ i, one (readout G r i) j = 1 := by
    simp only [← step_row s u ne,sum_add_distrib,sum_sub_distrib]
    rw [shift_sum (fun i => useAt G (probe G r i) j)]
    simp [one_z]
  by_contra! h
  simp [one,h] at sum

lemma row_rule (s : Sphere G) (u : degree G r = a) (ne : ∃ x, Matching G a x)
    (i : ZMod n) (x y : E → ℤ) (h : Leading G a i x) (g : Leading G a (i+1) y) (j : ZMod n) :
    useAt G y j + (if i=j then 1 else 0) =
      useAt G x j + (if readout G r i=j then 1 else 0) := by
  rw [same_boundary h (leading s u ne _),same_boundary g (leading s u ne _)]
  have e := step_row s u ne i j
  rw [one_z,one_z] at e
  omega

lemma fixed_bit (s : Sphere G) (u : degree G r = a) (ne : ∃ x, Matching G a x)
    (i : ZMod n) (h : readout G r i = i) (x : E → ℤ) (t : Matching G a x) :
    useAt G x i = mark G r i := by
  have e := step_row s u ne i i
  rw [h] at e
  have z := minimum s (leading s u ne (i+1)) t
  have q := (leading s u ne i).2 x t 1
  simp [prefixCount] at q
  unfold mark
  omega

end
end Road375

open Road375

theorem OMA.solution : type_of% @OMA.S_mo_375807.main := by
  intro E V F _ _ _ n _ G s a r u ne
  exact ⟨stable s u ne,leading s u ne,permutation s u ne,row_rule s u ne,fixed_bit s u ne⟩
