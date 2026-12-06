import OMAStatements.S_mo_97282

namespace OMA.Sol97282
open OMA.S_mo_97282

universe u v

structure RG (V : Type u) (A : Type v) where
  root : V
  src : A → V
  rev : Equiv.Perm A
  next : Equiv.Perm A
  hrev : ∀ a, rev (rev a) = a
  hsrc : ∀ a, src (next a) = src a
  hcyc : ∀ a b, src a = src b → ∃ n : ℕ, next^[n] a = b

section
variable {V : Type u} {A : Type v}
variable (G : RG V A)

section
variable [Fintype V] [Fintype A] [DecidableEq V] [DecidableEq A]
def ev (x : V) : V → ℤ := fun w => if w = x then 1 else 0
end

section
variable [Fintype V] [Fintype A] [DecidableEq V] [DecidableEq A]
def dv (k : A → ℤ) : V → ℤ :=
  fun v => ∑ a : A, if G.src a = v then k a - k (G.rev a) else 0
end

section
variable [Fintype V] [Fintype A] [DecidableEq V] [DecidableEq A]
def lap (c : V → ℤ) : V → ℤ :=
  fun v => ∑ a : A, if G.src a = v then c v - c (G.src (G.rev a)) else 0
end

lemma sum_fiber [Fintype V] [Fintype A] [DecidableEq V] (F : V → A → ℤ) :
    ∑ v : V, ∑ a : A, (if G.src a = v then F v a else 0) = ∑ a : A, F (G.src a) a := by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun a _ => ?_)
  simp

lemma sum_rev [Fintype A] (k : A → ℤ) : ∑ a : A, k (G.rev a) = ∑ a : A, k a := Equiv.sum_comp G.rev k

lemma sum_dv [Fintype V] [Fintype A] [DecidableEq V] (k : A → ℤ) : ∑ v : V, dv G k v = 0 := by
  unfold dv
  rw [sum_fiber G (fun _ a => k a - k (G.rev a)), Finset.sum_sub_distrib, sum_rev]
  simp

lemma lap_eq_dv [Fintype A] [DecidableEq V] (c : V → ℤ) : lap G c = dv G (fun a => c (G.src a)) := by
  funext v
  unfold lap dv
  refine Finset.sum_congr rfl (fun a _ => ?_)
  split_ifs with h
  · subst h; rfl
  · rfl

lemma dv_add [Fintype A] [DecidableEq V] (k l : A → ℤ) : dv G (k + l) = dv G k + dv G l := by
  funext v
  simp only [dv, Pi.add_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun a _ => ?_)
  split_ifs <;> ring

lemma dv_sub [Fintype A] [DecidableEq V] (k l : A → ℤ) : dv G (k - l) = dv G k - dv G l := by
  funext v
  simp only [dv, Pi.sub_apply, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl (fun a _ => ?_)
  split_ifs <;> ring

lemma dv_zero [Fintype A] [DecidableEq V] : dv G (0 : A → ℤ) = 0 := by
  funext v
  simp [dv]

lemma lap_add [Fintype A] [DecidableEq V] (c d : V → ℤ) : lap G (c + d) = lap G c + lap G d := by
  rw [lap_eq_dv, lap_eq_dv, lap_eq_dv, ← dv_add]
  rfl

lemma lap_sub [Fintype A] [DecidableEq V] (c d : V → ℤ) : lap G (c - d) = lap G c - lap G d := by
  rw [lap_eq_dv, lap_eq_dv, lap_eq_dv, ← dv_sub]
  rfl

lemma lap_zero [Fintype A] [DecidableEq V] : lap G (0 : V → ℤ) = 0 := by
  rw [lap_eq_dv]
  exact dv_zero G

lemma lap_neg [Fintype A] [DecidableEq V] (c : V → ℤ) : lap G (-c) = -lap G c := by
  have h := lap_sub G 0 c
  rw [lap_zero, zero_sub, zero_sub] at h
  exact h

lemma sum_lap [Fintype V] [Fintype A] [DecidableEq V] (c : V → ℤ) : ∑ v : V, lap G c v = 0 := by
  rw [lap_eq_dv]
  exact sum_dv G _

lemma sum_ev [Fintype V] [DecidableEq V] (x : V) : ∑ v : V, ev x v = 1 := by
  simp [ev]

lemma dv_split [Fintype A] [DecidableEq V] (k : A → ℤ) (v : V) :
    dv G k v = (∑ a : A, if G.src a = v then k a else 0)
      - ∑ a : A, if G.src (G.rev a) = v then k a else 0 := by
  unfold dv
  rw [← Equiv.sum_comp G.rev (fun a => if G.src (G.rev a) = v then k a else 0),
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl (fun a _ => ?_)
  simp only [G.hrev]
  split_ifs <;> ring

lemma dv_single [Fintype A] [DecidableEq V] [DecidableEq A] (b : A) :
    dv G (fun d => if d = b then 1 else 0) = ev (G.src b) - ev (G.src (G.rev b)) := by
  funext v
  rw [dv_split]
  have h1 : ∀ a : A, (if G.src a = v then (if a = b then (1 : ℤ) else 0) else 0)
      = if a = b then (if G.src b = v then (1 : ℤ) else 0) else 0 := by
    intro a
    by_cases h : a = b
    · subst h; simp
    · simp [h]
  have h2 : ∀ a : A, (if G.src (G.rev a) = v then (if a = b then (1 : ℤ) else 0) else 0)
      = if a = b then (if G.src (G.rev b) = v then (1 : ℤ) else 0) else 0 := by
    intro a
    by_cases h : a = b
    · subst h; simp
    · simp [h]
  simp only [h1, h2, Finset.sum_ite_eq', Finset.mem_univ, if_true, ev, Pi.sub_apply]
  simp only [eq_comm]

lemma harmonic [Fintype V] [Fintype A] [DecidableEq V]
    (hconn : ∀ v, Relation.ReflTransGen
      (fun u w => ∃ a, G.src a = u ∧ G.src (G.rev a) = w) G.root v)
    (q : V → ℤ) (h : lap G q = 0) : ∀ v, q v = q G.root := by
  have key : ∀ a : A, q (G.src a) = q (G.src (G.rev a)) := by
    have e1 : ∑ a : A, q (G.src a) * (q (G.src a) - q (G.src (G.rev a))) = 0 := by
      rw [← sum_fiber G (fun v a => q v * (q v - q (G.src (G.rev a))))]
      refine Finset.sum_eq_zero (fun v _ => ?_)
      have hv := congrFun h v
      simp only [lap, Pi.zero_apply] at hv
      have h3 : ∑ a : A, (if G.src a = v then q v * (q v - q (G.src (G.rev a))) else 0)
          = q v * ∑ a : A, (if G.src a = v then q v - q (G.src (G.rev a)) else 0) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun a _ => ?_)
        split_ifs <;> simp
      rw [h3, hv, mul_zero]
    have e2 : ∑ a : A, q (G.src (G.rev a)) * (q (G.src (G.rev a)) - q (G.src a)) = 0 := by
      have h4 := Equiv.sum_comp G.rev
        (fun a => q (G.src a) * (q (G.src a) - q (G.src (G.rev a))))
      simp only [G.hrev] at h4
      rw [h4]
      exact e1
    have e3 : ∑ a : A, (q (G.src a) - q (G.src (G.rev a))) ^ 2 = 0 := by
      have h5 : ∀ a : A, (q (G.src a) - q (G.src (G.rev a))) ^ 2
          = q (G.src a) * (q (G.src a) - q (G.src (G.rev a)))
            + q (G.src (G.rev a)) * (q (G.src (G.rev a)) - q (G.src a)) := by
        intro a; ring
      simp only [h5, Finset.sum_add_distrib, e1, e2, add_zero]
    intro a
    have h6 := (Finset.sum_eq_zero_iff_of_nonneg (fun a _ => sq_nonneg _)).1 e3 a
      (Finset.mem_univ a)
    have h7 := pow_eq_zero_iff (two_ne_zero) |>.1 h6
    linarith
  intro v
  induction hconn v with
  | refl => rfl
  | tail _ hbc ih =>
    obtain ⟨a, rfl, rfl⟩ := hbc
    rw [← key a]
    exact ih

section
variable [Fintype V] [Fintype A] [DecidableEq V] [DecidableEq A]
noncomputable def bsv (x : V) (d : A) : A :=
  if h : ∃ a, G.src a = x then Classical.choose h else d
end

section
variable [Fintype V] [Fintype A] [DecidableEq V] [DecidableEq A]
noncomputable def bs (d : A) : A := bsv G (G.src d) d
end

lemma src_bs [Fintype A] [DecidableEq V] (d : A) : G.src (bs G d) = G.src d := by
  have h : ∃ a, G.src a = G.src d := ⟨d, rfl⟩
  unfold bs bsv
  rw [dif_pos h]
  exact Classical.choose_spec h

lemma bs_congr [Fintype A] [DecidableEq V] {d d' : A} (h : G.src d = G.src d') : bs G d = bs G d' := by
  have h' : ∃ a, G.src a = G.src d' := ⟨d', rfl⟩
  unfold bs
  rw [h]
  unfold bsv
  rw [dif_pos h', dif_pos h']

lemma src_iter (n : ℕ) (a : A) : G.src (G.next^[n] a) = G.src a := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', G.hsrc, ih]

section
variable [Fintype V] [Fintype A] [DecidableEq V] [DecidableEq A]
noncomputable def idx (d : A) : ℕ := Nat.find (G.hcyc (bs G d) d (src_bs G d))
end

lemma idx_spec [Fintype A] [DecidableEq V] [DecidableEq A] (d : A) : G.next^[idx G d] (bs G d) = d :=
  Nat.find_spec (G.hcyc (bs G d) d (src_bs G d))

lemma idx_min [Fintype A] [DecidableEq V] [DecidableEq A] (d : A) {n : ℕ} (h : G.next^[n] (bs G d) = d) : idx G d ≤ n :=
  Nat.find_min' _ h

lemma idx_inj [Fintype A] [DecidableEq V] [DecidableEq A] {d d' : A} (hs : G.src d = G.src d') (hi : idx G d = idx G d') : d = d' := by
  have h1 := idx_spec G d
  have h2 := idx_spec G d'
  rw [hi, bs_congr G hs] at h1
  exact h1.symm.trans h2

lemma idx_next_of_ne_zero [Fintype A] [DecidableEq V] [DecidableEq A] (a : A) (h : idx G (G.next a) ≠ 0) :
    idx G (G.next a) = idx G a + 1 := by
  have hb : bs G (G.next a) = bs G a := bs_congr G (G.hsrc a)
  apply le_antisymm
  · apply idx_min
    rw [hb, Function.iterate_succ_apply', idx_spec]
  · obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero h
    have h1 := idx_spec G (G.next a)
    rw [hk, hb, Function.iterate_succ_apply'] at h1
    have h2 := G.next.injective h1
    have h3 := idx_min G a h2
    omega

lemma idx_zero_iff [Fintype A] [DecidableEq V] [DecidableEq A] (d : A) : idx G d = 0 ↔ d = bs G d := by
  constructor
  · intro h
    have h1 := idx_spec G d
    rw [h] at h1
    exact h1.symm
  · intro h
    have h1 : idx G d ≤ 0 := idx_min G d (n := 0) h.symm
    omega

lemma idx_le_of_wrap [Fintype A] [DecidableEq V] [DecidableEq A] (a : A) (h : idx G (G.next a) = 0) {d : A} (hd : G.src d = G.src a) :
    idx G d ≤ idx G a := by
  have hb : bs G (G.next a) = bs G a := bs_congr G (G.hsrc a)
  have h0 : G.next a = bs G a := by
    rw [← hb]
    exact (idx_zero_iff G _).1 h
  have hp : Function.IsPeriodicPt G.next (idx G a + 1) (bs G a) := by
    unfold Function.IsPeriodicPt Function.IsFixedPt
    rw [Function.iterate_succ_apply', idx_spec, h0]
  have hd' : bs G d = bs G a := bs_congr G hd
  have h1 := idx_spec G d
  rw [hd'] at h1
  have h2 : G.next^[idx G d % (idx G a + 1)] (bs G d) = d := by
    rw [hd', hp.iterate_mod_apply]
    exact h1
  have h3 := idx_min G d h2
  have h4 := Nat.mod_lt (idx G d) (show 0 < idx G a + 1 by omega)
  omega

section
variable [Fintype V] [Fintype A] [DecidableEq V] [DecidableEq A]
noncomputable def oidx (o : Option A) : ℕ := o.elim 0 (idx G)
end

lemma oidx_some [Fintype A] [DecidableEq V] [DecidableEq A] (b : A) : oidx G (some b) = idx G b := rfl

lemma oidx_none [Fintype A] [DecidableEq V] [DecidableEq A] : oidx G (none : Option A) = 0 := rfl

section
variable [Fintype V] [Fintype A] [DecidableEq V] [DecidableEq A]
noncomputable def U (t : V → Option A) : A → ℤ :=
  fun d => if 0 < idx G d ∧ idx G d ≤ oidx G (t (G.src d)) then 1 else 0
end

lemma U_update [Fintype A] [DecidableEq V] [DecidableEq A] (t : V → Option A) (x : V) (a : A) (hta : t x = some a) (hsa : G.src a = x) :
    U G (Function.update t x (some (G.next a)))
      = U G t + (fun d => if d = G.next a then 1 else 0)
        - (fun d => if idx G (G.next a) = 0 then ev x (G.src d) else 0) := by
  funext d
  simp only [U, Pi.add_apply, Pi.sub_apply, ev]
  by_cases hd : G.src d = x
  · subst hd
    rw [Function.update_self, hta, oidx_some, oidx_some]
    by_cases hw : idx G (G.next a) = 0
    · have hle := idx_le_of_wrap G a hw hsa.symm
      have hz : d = G.next a ↔ idx G d = 0 := by
        rw [idx_zero_iff, bs_congr G hsa.symm, ← bs_congr G (G.hsrc a)]
        have h9 := (idx_zero_iff G (G.next a)).1 hw
        constructor
        · intro h; rw [h]; exact h9
        · intro h; rw [h]; exact h9.symm
      simp only [hw, hz, eq_self, if_true]
      split_ifs <;> omega
    · have hn := idx_next_of_ne_zero G a hw
      have he : d = G.next a ↔ idx G d = idx G a + 1 := by
        constructor
        · intro h; rw [h]; exact hn
        · intro h
          exact idx_inj G (by rw [G.hsrc, hsa]) (by rw [hn]; exact h)
      rw [if_neg hw]
      simp only [hn, he]
      split_ifs <;> omega
  · rw [Function.update_of_ne hd]
    have h8 : d ≠ G.next a := fun h => hd (by rw [h, G.hsrc, hsa])
    simp [h8, hd]

section
variable [Fintype V] [Fintype A] [DecidableEq V] [DecidableEq A]
noncomputable def Ssum (t : V → Option A) : ℕ := ∑ v : V, oidx G (t v)
end

lemma Ssum_update [Fintype V] [Fintype A] [DecidableEq V] [DecidableEq A] (t : V → Option A) (x : V) (a : A) (hta : t x = some a) (b : A) :
    Ssum G (Function.update t x (some b)) + idx G a = Ssum G t + idx G b := by
  unfold Ssum
  rw [← Finset.add_sum_erase Finset.univ (fun v => oidx G (Function.update t x (some b) v))
      (Finset.mem_univ x),
    ← Finset.add_sum_erase Finset.univ (fun v => oidx G (t v)) (Finset.mem_univ x)]
  have h1 : ∑ v ∈ Finset.univ.erase x, oidx G (Function.update t x (some b) v)
      = ∑ v ∈ Finset.univ.erase x, oidx G (t v) := by
    refine Finset.sum_congr rfl (fun v hv => ?_)
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hv)]
  rw [h1]
  simp only [Function.update_self, hta, oidx_some]
  omega

section
variable [Fintype V] [Fintype A] [DecidableEq V] [DecidableEq A]
def Lat : AddSubgroup (V → ℤ) where
  carrier := {d | ∃ c : V → ℤ, ∃ m : ℤ, d = lap G c + m • ev G.root}
  zero_mem' := ⟨0, 0, by rw [lap_zero, zero_smul, add_zero]⟩
  add_mem' := by
    rintro _ _ ⟨c, m, rfl⟩ ⟨c', m', rfl⟩
    exact ⟨c + c', m + m', by rw [lap_add, add_smul]; abel⟩
  neg_mem' := by
    rintro _ ⟨c, m, rfl⟩
    exact ⟨-c, -m, by rw [lap_neg, neg_smul]; abel⟩
end

lemma mem_Lat [Fintype A] [DecidableEq V] (d : V → ℤ) : d ∈ Lat G ↔ ∃ c : V → ℤ, ∃ m : ℤ, d = lap G c + m • ev G.root :=
  Iff.rfl

lemma lap_mem [Fintype A] [DecidableEq V] (c : V → ℤ) : lap G c ∈ Lat G := ⟨c, 0, by rw [zero_smul, add_zero]⟩

lemma ev_root_mem [Fintype A] [DecidableEq V] : ev G.root ∈ Lat G := ⟨0, 1, by rw [lap_zero, one_smul, zero_add]⟩

section
variable [Fintype V] [Fintype A] [DecidableEq V] [DecidableEq A]
def Valid (t : V → Option A) : Prop :=
  t G.root = none ∧ ∀ v, v ≠ G.root → ∃ a, t v = some a ∧ G.src a = v
end

section
variable [Fintype V] [Fintype A] [DecidableEq V] [DecidableEq A]
def Leads (x : V) (t : V → Option A) : Prop :=
  ∀ v, ∃ n : ℕ, (parent G.root G.src G.rev t)^[n] v = G.root ∨
    (parent G.root G.src G.rev t)^[n] v = x
end

section
variable [Fintype V] [Fintype A] [DecidableEq V] [DecidableEq A]
abbrev stp : V × (V → Option A) → V × (V → Option A) := step G.root G.src G.rev G.next
end

lemma step_eq [DecidableEq V] (x : V) (t : V → Option A) (hx : x ≠ G.root) (a : A) (ha : t x = some a) :
    stp G (x, t) = (G.src (G.rev (G.next a)), Function.update t x (some (G.next a))) := by
  simp [stp, step, hx, ha]

lemma Valid_update [DecidableEq V] {t : V → Option A} (hv : Valid G t) {x : V} (hx : x ≠ G.root) (b : A)
    (hb : G.src b = x) : Valid G (Function.update t x (some b)) := by
  refine ⟨by rw [Function.update_of_ne (Ne.symm hx)]; exact hv.1, fun v hvr => ?_⟩
  by_cases h : v = x
  · subst h
    exact ⟨b, by rw [Function.update_self], hb⟩
  · rw [Function.update_of_ne h]
    exact hv.2 v hvr

lemma Leads_update [DecidableEq V] {t : V → Option A} {x : V} (hl : Leads G x t) (b : A) :
    Leads G (G.src (G.rev b)) (Function.update t x (some b)) := by
  have hp : ∀ v, v ≠ x → parent G.root G.src G.rev (Function.update t x (some b)) v
      = parent G.root G.src G.rev t v := by
    intro v hv
    unfold parent
    rw [Function.update_of_ne hv]
  have hpx : parent G.root G.src G.rev (Function.update t x (some b)) x = G.src (G.rev b) := by
    unfold parent
    rw [Function.update_self]
    rfl
  have key : ∀ n v, ((parent G.root G.src G.rev t)^[n] v = G.root ∨
      (parent G.root G.src G.rev t)^[n] v = x) →
      ∃ m, (parent G.root G.src G.rev (Function.update t x (some b)))^[m] v = G.root ∨
        (parent G.root G.src G.rev (Function.update t x (some b)))^[m] v
          = G.src (G.rev b) := by
    intro n
    induction n with
    | zero =>
      intro v hv
      rcases hv with hv | hv
      · exact ⟨0, Or.inl hv⟩
      · refine ⟨1, Or.inr ?_⟩
        rw [Function.iterate_one, show v = x from hv, hpx]
    | succ n ih =>
      intro v hv
      by_cases hvx : v = x
      · refine ⟨1, Or.inr ?_⟩
        rw [Function.iterate_one, hvx, hpx]
      · rw [Function.iterate_succ_apply] at hv
        obtain ⟨m, hm⟩ := ih _ hv
        refine ⟨m + 1, ?_⟩
        rw [Function.iterate_succ_apply, hp v hvx]
        exact hm
  intro v
  obtain ⟨n, hn⟩ := hl v
  exact key n v hn

lemma run_inv [Fintype V] [Fintype A] [DecidableEq V] [DecidableEq A] (x : V) (t : V → Option A) (hv : Valid G t) (hl : Leads G x t) (k : ℕ) :
    (∀ j < k, ((stp G)^[j] (x, t)).1 ≠ G.root) →
    ∃ q : V → ℤ, q G.root = 0 ∧ (∀ v, 0 ≤ q v) ∧ Valid G ((stp G)^[k] (x, t)).2 ∧
      Leads G ((stp G)^[k] (x, t)).1 ((stp G)^[k] (x, t)).2 ∧
      ev ((stp G)^[k] (x, t)).1 + dv G (U G ((stp G)^[k] (x, t)).2)
        = ev x + dv G (U G t) - lap G q ∧
      (q = 0 → Ssum G ((stp G)^[k] (x, t)).2 = Ssum G t + k) := by
  induction k with
  | zero =>
    intro _
    exact ⟨0, rfl, fun _ => le_rfl, hv, hl, by rw [lap_zero, sub_zero]; rfl, fun _ => rfl⟩
  | succ k ih =>
    intro hk
    obtain ⟨q, hq0, hqn, hv', hl', hpot, hS⟩ := ih (fun j hj => hk j (Nat.lt_succ_of_lt hj))
    have hy := hk k (Nat.lt_succ_self k)
    rw [Function.iterate_succ_apply']
    generalize (stp G)^[k] (x, t) = p at hy hv' hl' hpot hS ⊢
    obtain ⟨y, s⟩ := p
    simp only at hy hv' hl' hpot hS
    obtain ⟨a, hsa, hsrc⟩ := hv'.2 y hy
    rw [step_eq G y s hy a hsa]
    simp only
    have hUu := U_update G s y a hsa hsrc
    by_cases hw : idx G (G.next a) = 0
    · refine ⟨q + ev y, ?_, ?_, Valid_update G hv' hy _ (by rw [G.hsrc, hsrc]),
        Leads_update G hl' _, ?_, ?_⟩
      · simp [hq0, ev, Ne.symm hy]
      · intro v
        have h1 := hqn v
        simp only [Pi.add_apply, ev]
        split_ifs <;> omega
      · simp only [hw, if_true] at hUu
        rw [hUu, dv_sub, dv_add, dv_single, lap_add, G.hsrc, hsrc, ← lap_eq_dv]
        linear_combination hpot
      · intro hq'
        exfalso
        have h1 := congrFun hq' y
        have h2 := hqn y
        simp only [Pi.add_apply, ev, if_true, Pi.zero_apply] at h1
        omega
    · refine ⟨q, hq0, hqn, Valid_update G hv' hy _ (by rw [G.hsrc, hsrc]),
        Leads_update G hl' _, ?_, ?_⟩
      · simp only [hw, if_false] at hUu
        have h0 : (fun _ : A => (0 : ℤ)) = 0 := rfl
        rw [hUu, dv_sub, dv_add, dv_single, G.hsrc, hsrc, h0, dv_zero]
        linear_combination hpot
      · intro hq'
        have h1 := hS hq'
        have h2 := Ssum_update G s y a hsa (G.next a)
        have h3 := idx_next_of_ne_zero G a hw
        omega

lemma terminates [Fintype V] [Fintype A] [DecidableEq V] [DecidableEq A]
    (hconn : ∀ v, Relation.ReflTransGen
      (fun u w => ∃ a, G.src a = u ∧ G.src (G.rev a) = w) G.root v)
    (x : V) (t : V → Option A) (hv : Valid G t) (hl : Leads G x t) :
    ∃ n, ((stp G)^[n] (x, t)).1 = G.root := by
  by_contra hne
  simp only [not_exists] at hne
  obtain ⟨n, m, hnm, hfe⟩ :=
    Finite.exists_ne_map_eq_of_infinite (fun n : ℕ => (stp G)^[n] (x, t))
  wlog hlt : n < m generalizing n m
  · exact this m n hnm.symm hfe.symm (lt_of_le_of_ne (not_lt.1 hlt) hnm.symm)
  obtain ⟨q0, -, -, hv', hl', -, -⟩ := run_inv G x t hv hl n (fun j _ => hne j)
  have hiter : ∀ j, (stp G)^[j] ((stp G)^[n] (x, t)) = (stp G)^[j + n] (x, t) :=
    fun j => (Function.iterate_add_apply _ j n _).symm
  obtain ⟨q, hq0, hqn, -, -, hpot, hS⟩ :=
    run_inv G ((stp G)^[n] (x, t)).1 ((stp G)^[n] (x, t)).2 hv' hl' (m - n)
      (fun j _ => by rw [Prod.mk.eta, hiter]; exact hne _)
  rw [Prod.mk.eta, hiter, Nat.sub_add_cancel hlt.le, ← hfe] at hpot hS
  have hlap : lap G q = 0 := by linear_combination hpot
  have hq : q = 0 := by
    funext v
    rw [harmonic G hconn q hlap v, hq0]
    rfl
  have h1 := hS hq
  omega

lemma route [Fintype V] [Fintype A] [DecidableEq V] [DecidableEq A]
    (hconn : ∀ v, Relation.ReflTransGen
      (fun u w => ∃ a, G.src a = u ∧ G.src (G.rev a) = w) G.root v)
    (v : V) (t : Trees G.root G.src G.rev) :
    ∃ n : ℕ, ∃ t' : Trees G.root G.src G.rev, (stp G)^[n] (v, t.val) = (G.root, t'.val) ∧
      (QuotientAddGroup.mk (dv G (U G t'.val)) : (V → ℤ) ⧸ Lat G)
        = QuotientAddGroup.mk (dv G (U G t.val)) + QuotientAddGroup.mk (ev v) := by
  have hv : Valid G t.val := ⟨t.2.1, t.2.2.1⟩
  have hl : Leads G v t.val := fun w => (t.2.2.2 w).imp (fun n hn => Or.inl hn)
  have hex := terminates G hconn v t.val hv hl
  obtain ⟨q, hq0, -, hv', hl', hpot, -⟩ :=
    run_inv G v t.val hv hl (Nat.find hex) (fun j hj => Nat.find_min hex hj)
  have hroot := Nat.find_spec hex
  refine ⟨Nat.find hex, ⟨((stp G)^[Nat.find hex] (v, t.val)).2, hv'.1, hv'.2, ?_⟩, ?_, ?_⟩
  · intro w
    obtain ⟨n, hn⟩ := hl' w
    rw [hroot] at hn
    exact ⟨n, hn.elim id id⟩
  · exact Prod.ext hroot rfl
  · rw [hroot] at hpot
    have h1 : dv G (U G ((stp G)^[Nat.find hex] (v, t.val)).2)
        = dv G (U G t.val) + ev v - (lap G q + ev G.root) := by
      linear_combination hpot
    show (QuotientAddGroup.mk (dv G (U G ((stp G)^[Nat.find hex] (v, t.val)).2)) :
      (V → ℤ) ⧸ Lat G) = _
    rw [h1, QuotientAddGroup.mk_sub, QuotientAddGroup.mk_add,
      (QuotientAddGroup.eq_zero_iff _).2 (add_mem (lap_mem G q) (ev_root_mem G)), sub_zero]

lemma comb [Fintype V] [Fintype A] [DecidableEq V] (t1 t2 : Trees G.root G.src G.rev) (g : A → ℤ) (c : V → ℤ)
    (hg0 : ∀ a, 0 ≤ g a) (hg1 : ∀ a, g a ≤ 1)
    (hbal : ∀ v, ∑ a : A,
      (if G.src a = v then g a - g (G.rev a) - c v + c (G.src (G.rev a)) else 0) = 0)
    (h1 : ∀ x a, t1.val x = some a → g a = 0)
    (h2 : ∀ d, 0 < g d → ∀ a, t2.val (G.src d) = some a → 0 < g a)
    (hroot : ∀ a, G.src a = G.root → g a = 0) :
    ∀ a, g a = 0 := by
  have hE : ∀ a : A, (c (G.src a) - c (G.src (G.rev a)))
      * (g a - g (G.rev a) - (c (G.src a) - c (G.src (G.rev a)))) = 0 := by
    have e1 : ∑ a : A, c (G.src a)
        * (g a - g (G.rev a) - c (G.src a) + c (G.src (G.rev a))) = 0 := by
      rw [← sum_fiber G (fun v a => c v * (g a - g (G.rev a) - c v + c (G.src (G.rev a))))]
      refine Finset.sum_eq_zero (fun v _ => ?_)
      have h3 : ∑ a : A, (if G.src a = v
            then c v * (g a - g (G.rev a) - c v + c (G.src (G.rev a))) else 0)
          = c v * ∑ a : A, (if G.src a = v
            then g a - g (G.rev a) - c v + c (G.src (G.rev a)) else 0) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun a _ => ?_)
        split_ifs <;> simp
      rw [h3, hbal v, mul_zero]
    have e2 : ∑ a : A, c (G.src (G.rev a))
        * (g (G.rev a) - g a - c (G.src (G.rev a)) + c (G.src a)) = 0 := by
      have h4 := Equiv.sum_comp G.rev
        (fun a => c (G.src a) * (g a - g (G.rev a) - c (G.src a) + c (G.src (G.rev a))))
      simp only [G.hrev] at h4
      rw [h4]
      exact e1
    have e3 : ∑ a : A, (c (G.src a) - c (G.src (G.rev a)))
        * (g a - g (G.rev a) - (c (G.src a) - c (G.src (G.rev a)))) = 0 := by
      have h5 : ∀ a : A, (c (G.src a) - c (G.src (G.rev a)))
          * (g a - g (G.rev a) - (c (G.src a) - c (G.src (G.rev a))))
          = c (G.src a) * (g a - g (G.rev a) - c (G.src a) + c (G.src (G.rev a)))
            + c (G.src (G.rev a))
              * (g (G.rev a) - g a - c (G.src (G.rev a)) + c (G.src a)) := by
        intro a; ring
      simp only [h5, Finset.sum_add_distrib, e1, e2, add_zero]
    have hnp : ∀ a ∈ (Finset.univ : Finset A), (c (G.src a) - c (G.src (G.rev a)))
        * (g a - g (G.rev a) - (c (G.src a) - c (G.src (G.rev a)))) ≤ 0 := by
      intro a _
      have ha0 := hg0 a
      have ha1 := hg1 a
      have hb0 := hg0 (G.rev a)
      have hb1 := hg1 (G.rev a)
      rcases lt_trichotomy (c (G.src a) - c (G.src (G.rev a))) 0 with h | h | h
      · exact mul_nonpos_of_nonpos_of_nonneg (by omega) (by omega)
      · rw [h]; simp
      · exact mul_nonpos_of_nonneg_of_nonpos (by omega) (by omega)
    intro a
    exact (Finset.sum_eq_zero_iff_of_nonpos hnp).1 e3 a (Finset.mem_univ a)
  have hle : ∀ n v, (parent G.root G.src G.rev t1.val)^[n] v = G.root → c v ≤ c G.root := by
    intro n
    induction n with
    | zero =>
      intro v hv
      rw [show v = G.root from hv]
    | succ n ih =>
      intro v hv
      by_cases hvr : v = G.root
      · rw [hvr]
      · rw [Function.iterate_succ_apply] at hv
        obtain ⟨a, hta, hsa⟩ := t1.2.2.1 v hvr
        have hpar : parent G.root G.src G.rev t1.val v = G.src (G.rev a) := by
          unfold parent
          rw [hta]
          rfl
        rw [hpar] at hv
        have h3 := ih _ hv
        have h4 := hE a
        have h5 := h1 v a hta
        have h6 := hg0 (G.rev a)
        rw [hsa, h5] at h4
        rcases mul_eq_zero.1 h4 with h | h <;> omega
  have hcr : ∀ v, c v ≤ c G.root := fun v => by
    obtain ⟨n, hn⟩ := t1.2.2.2 v
    exact hle n v hn
  have hbal2 : ∀ y, ∑ a : A, (if G.src a = y then g a + (c G.root - c (G.src a)) else 0)
      = ∑ a : A, (if G.src a = y
          then g (G.rev a) + (c G.root - c (G.src (G.rev a))) else 0) := by
    intro y
    rw [← sub_eq_zero, ← Finset.sum_sub_distrib]
    refine (Finset.sum_congr rfl (fun a _ => ?_)).trans (hbal y)
    split_ifs with h
    · rw [h]; ring
    · simp
  have hX : ∀ n x, (∃ a, G.src a = x ∧ 0 < g a + (c G.root - c (G.src a))) →
      ∃ a, G.src a = (parent G.root G.src G.rev t2.val)^[n] x ∧
        0 < g a + (c G.root - c (G.src a)) := by
    intro n
    induction n with
    | zero =>
      intro x hx
      exact hx
    | succ n ih =>
      intro x hx
      rw [Function.iterate_succ_apply]
      apply ih
      obtain ⟨a, hax, hpos⟩ := hx
      rw [hax] at hpos
      have hxr : x ≠ G.root := by
        intro hr
        have h3 := hroot a (hax.trans hr)
        rw [hr] at hpos
        omega
      obtain ⟨a2, hta2, hsa2⟩ := t2.2.2.1 x hxr
      have hpar : parent G.root G.src G.rev t2.val x = G.src (G.rev a2) := by
        unfold parent
        rw [hta2]
        rfl
      rw [hpar]
      have hf2 : 0 < g a2 + (c G.root - c (G.src a2)) := by
        have h3 := hcr x
        have h4 := hg0 a2
        rw [hsa2]
        by_cases h5 : c x < c G.root
        · omega
        · have h6 : 0 < g a := by omega
          have h7 := h2 a h6 a2 (by rw [hax]; exact hta2)
          omega
      have hb := hbal2 (G.src (G.rev a2))
      by_contra hno
      simp only [not_exists, not_and, not_lt] at hno
      have hL : ∑ a : A, (if G.src a = G.src (G.rev a2)
          then g a + (c G.root - c (G.src a)) else 0) ≤ 0 := by
        refine Finset.sum_nonpos (fun a _ => ?_)
        split_ifs with h
        · exact hno a h
        · exact le_rfl
      have hnn : ∀ a ∈ (Finset.univ : Finset A), 0 ≤ (if G.src a = G.src (G.rev a2)
          then g (G.rev a) + (c G.root - c (G.src (G.rev a))) else 0) := by
        intro a _
        split_ifs
        · have h8 := hg0 (G.rev a)
          have h9 := hcr (G.src (G.rev a))
          omega
        · exact le_rfl
      have h8 := Finset.single_le_sum hnn (Finset.mem_univ (G.rev a2))
      rw [if_pos rfl, G.hrev] at h8
      omega
  intro a
  by_contra hne
  have hpos : 0 < g a + (c G.root - c (G.src a)) := by
    have h3 := hg0 a
    have h4 := hcr (G.src a)
    omega
  obtain ⟨n, hn⟩ := t2.2.2.2 (G.src a)
  obtain ⟨b, hb, hbpos⟩ := hX n (G.src a) ⟨a, rfl, hpos⟩
  rw [hn] at hb
  have h3 := hroot b hb
  rw [hb] at hbpos
  omega

lemma phi_inj [Fintype V] [Fintype A] [DecidableEq V] [DecidableEq A] (t1 t2 : Trees G.root G.src G.rev)
    (h : (QuotientAddGroup.mk (dv G (U G t1.val)) : (V → ℤ) ⧸ Lat G)
      = QuotientAddGroup.mk (dv G (U G t2.val))) : t1 = t2 := by
  rw [QuotientAddGroup.eq] at h
  obtain ⟨c0, m, hc⟩ := h
  let eps : V → ℤ := fun x => if oidx G (t2.val x) < oidx G (t1.val x) then 1 else 0
  let g : A → ℤ := fun d => U G t2.val d - U G t1.val d + eps (G.src d)
  have hg : g = U G t2.val - U G t1.val + (fun d => eps (G.src d)) := rfl
  have hdg : dv G g = lap G (c0 + eps) + m • ev G.root := by
    rw [hg, dv_add, dv_sub, ← lap_eq_dv, lap_add]
    linear_combination hc
  have hm : m = 0 := by
    have h3 := congrArg (fun f : V → ℤ => ∑ v, f v) hdg
    simp only [Pi.add_apply, Finset.sum_add_distrib, sum_dv, sum_lap, Pi.smul_apply,
      ← Finset.smul_sum, sum_ev] at h3
    simpa using h3.symm
  have hbal : ∀ v, ∑ a : A, (if G.src a = v
      then g a - g (G.rev a) - (c0 + eps) v + (c0 + eps) (G.src (G.rev a)) else 0) = 0 := by
    intro v
    have h3 := congrFun hdg v
    rw [hm, zero_smul, add_zero] at h3
    simp only [dv, lap] at h3
    rw [← sub_eq_zero, ← Finset.sum_sub_distrib] at h3
    refine (Finset.sum_congr rfl (fun a _ => ?_)).trans h3
    split_ifs <;> ring
  have hg0 : ∀ a, 0 ≤ g a := by
    intro a
    simp only [g, U, eps]
    split_ifs <;> omega
  have hg1 : ∀ a, g a ≤ 1 := by
    intro a
    simp only [g, U, eps]
    split_ifs <;> omega
  have h1 : ∀ x a, t1.val x = some a → g a = 0 := by
    intro x a hta
    have hxr : x ≠ G.root := by
      intro hr
      rw [hr, t1.2.1] at hta
      cases hta
    obtain ⟨a', hta', hsa'⟩ := t1.2.2.1 x hxr
    have haa : a' = a := Option.some.inj (hta'.symm.trans hta)
    subst haa
    simp only [g, U, eps, hsa', hta, oidx_some]
    split_ifs <;> omega
  have h2 : ∀ d, 0 < g d → ∀ a, t2.val (G.src d) = some a → 0 < g a := by
    intro d hpos a hta
    have hxr : G.src d ≠ G.root := by
      intro hr
      rw [hr, t2.2.1] at hta
      cases hta
    obtain ⟨a', hta', hsa'⟩ := t2.2.2.1 (G.src d) hxr
    have haa : a' = a := Option.some.inj (hta'.symm.trans hta)
    subst haa
    simp only [g, U, eps, hsa', hta, oidx_some] at hpos ⊢
    split_ifs at hpos ⊢ <;> omega
  have hroot : ∀ a, G.src a = G.root → g a = 0 := by
    intro a ha
    simp only [g, U, eps, ha, t1.2.1, t2.2.1, oidx_none]
    split_ifs <;> omega
  have hzero := comb G t1 t2 g (c0 + eps) hg0 hg1 hbal h1 h2 hroot
  apply Subtype.ext
  funext x
  by_cases hxr : x = G.root
  · rw [hxr, t1.2.1, t2.2.1]
  · obtain ⟨a1, hta1, hsa1⟩ := t1.2.2.1 x hxr
    obtain ⟨a2, hta2, hsa2⟩ := t2.2.2.1 x hxr
    have h3 := hzero a2
    simp only [g, U, eps, hsa2, hta1, hta2, oidx_some] at h3
    have h4 : idx G a1 = idx G a2 := by
      split_ifs at h3 <;> omega
    rw [hta1, hta2, idx_inj G (hsa1.trans hsa2.symm) h4]

lemma phi_surj [Fintype V] [Fintype A] [DecidableEq V] [DecidableEq A]
    (hconn : ∀ v, Relation.ReflTransGen
      (fun u w => ∃ a, G.src a = u ∧ G.src (G.rev a) = w) G.root v)
    (t0 : Trees G.root G.src G.rev) (y : (V → ℤ) ⧸ Lat G) :
    ∃ t : Trees G.root G.src G.rev,
      (QuotientAddGroup.mk (dv G (U G t.val)) : (V → ℤ) ⧸ Lat G) = y := by
  have hfin : Finite (Trees G.root G.src G.rev) := by
    unfold Trees
    infer_instance
  let phi : Trees G.root G.src G.rev → (V → ℤ) ⧸ Lat G :=
    fun t => QuotientAddGroup.mk (dv G (U G t.val))
  have hroute : ∀ v, ∃ T : Trees G.root G.src G.rev → Trees G.root G.src G.rev,
      ∀ t, phi (T t) = phi t + QuotientAddGroup.mk (ev v) := by
    intro v
    choose n T hT using route G hconn v
    exact ⟨T, fun t => (hT t).2⟩
  let H : AddSubgroup ((V → ℤ) ⧸ Lat G) :=
    { carrier := {q | ∀ z, (∃ t, phi t = z) ↔ ∃ t, phi t = z + q}
      zero_mem' := by
        intro z
        rw [add_zero]
      add_mem' := by
        intro a b ha hb z
        rw [ha z, hb (z + a), add_assoc]
      neg_mem' := by
        intro a ha z
        rw [ha (z + -a), neg_add_cancel_right] }
  have hgen : ∀ v, (QuotientAddGroup.mk (ev v) : (V → ℤ) ⧸ Lat G) ∈ H := by
    intro v z
    obtain ⟨T, hT⟩ := hroute v
    have hinj : Function.Injective T := by
      intro a b hab
      apply phi_inj G
      have h3 := hT a
      rw [hab, hT b] at h3
      exact (add_right_cancel h3).symm
    have hsurj : Function.Surjective T := Finite.injective_iff_surjective.1 hinj
    constructor
    · rintro ⟨t, rfl⟩
      exact ⟨T t, hT t⟩
    · rintro ⟨t, ht⟩
      obtain ⟨t', rfl⟩ := hsurj t
      rw [hT t'] at ht
      exact ⟨t', add_right_cancel ht⟩
  have hall : ∀ d : V → ℤ, (QuotientAddGroup.mk d : (V → ℤ) ⧸ Lat G) ∈ H := by
    intro d
    have hd : d = ∑ v, d v • ev v := by
      funext w
      simp [ev, Finset.sum_apply]
    have h4 : (QuotientAddGroup.mk (∑ v, d v • ev v) : (V → ℤ) ⧸ Lat G)
        = ∑ v, d v • (QuotientAddGroup.mk (ev v) : (V → ℤ) ⧸ Lat G) := by
      simp
    rw [hd, h4]
    exact H.sum_mem (fun v _ => H.zsmul_mem (hgen v) _)
  obtain ⟨d, hd⟩ := QuotientAddGroup.mk_surjective (y - phi t0)
  have h6 := (hall d (phi t0)).1 ⟨t0, rfl⟩
  rw [hd, add_sub_cancel] at h6
  exact h6

section
variable [Fintype V] [Fintype A] [DecidableEq V] [DecidableEq A]
noncomputable def actHom {T Q M : Type*} [AddCommGroup Q] [AddGroup M] (Φ : T ≃ Q)
    (π : M →+ Q) : Multiplicative M →* Equiv.Perm T where
  toFun d :=
    { toFun := fun t => Φ.symm (Φ t + π (Multiplicative.toAdd d))
      invFun := fun t => Φ.symm (Φ t - π (Multiplicative.toAdd d))
      left_inv := by intro t; simp
      right_inv := by intro t; simp }
  map_one' := by
    ext t
    simp
  map_mul' := by
    intro a b
    ext t
    simp [add_comm, add_left_comm]
end

lemma hc_double [Fintype A] [DecidableEq V] (s : V → Bool) (hb : Bike G.root G.src G.rev s) :
    halfCut G.src G.rev s + halfCut G.src G.rev s = lap G (fun v => mark (s v)) := by
  funext v
  obtain ⟨k, hk⟩ := hb.2 v
  show signedCut G.src G.rev s v / 2 + signedCut G.src G.rev s v / 2
    = signedCut G.src G.rev s v
  omega

lemma mark_xor (a b : Bool) :
    mark (xor a b) = mark a + mark b - (mark (a && b) + mark (a && b)) := by
  cases a <;> cases b <;> rfl

lemma bike_xor [Fintype A] [DecidableEq V] (s u : V → Bool) (hs : Bike G.root G.src G.rev s)
    (hu : Bike G.root G.src G.rev u) :
    Bike G.root G.src G.rev (fun v => xor (s v) (u v)) ∧
    halfCut G.src G.rev (fun v => xor (s v) (u v))
      - (halfCut G.src G.rev s + halfCut G.src G.rev u) ∈ Lat G := by
  have key : lap G (fun v => mark (xor (s v) (u v)))
      = lap G (fun v => mark (s v)) + lap G (fun v => mark (u v))
        - (lap G (fun v => mark (s v && u v)) + lap G (fun v => mark (s v && u v))) := by
    rw [← lap_add, ← lap_add, ← lap_sub]
    congr 1
    funext v
    exact mark_xor _ _
  have keyv : ∀ v, signedCut G.src G.rev (fun v => xor (s v) (u v)) v
      = signedCut G.src G.rev s v + signedCut G.src G.rev u v
        - (lap G (fun v => mark (s v && u v)) v + lap G (fun v => mark (s v && u v)) v) :=
    fun v => congrFun key v
  refine ⟨⟨by simp [hs.1, hu.1], fun v => ?_⟩, ?_⟩
  · obtain ⟨p, hp⟩ := hs.2 v
    obtain ⟨q, hq⟩ := hu.2 v
    rw [keyv v, hp, hq]
    exact ⟨p + q - lap G (fun v => mark (s v && u v)) v, by ring⟩
  · have h3 : halfCut G.src G.rev (fun v => xor (s v) (u v))
        - (halfCut G.src G.rev s + halfCut G.src G.rev u)
        = -lap G (fun v => mark (s v && u v)) := by
      funext v
      obtain ⟨p, hp⟩ := hs.2 v
      obtain ⟨q, hq⟩ := hu.2 v
      have h4 := keyv v
      simp only [halfCut, Pi.sub_apply, Pi.add_apply, Pi.neg_apply]
      omega
    rw [h3]
    exact neg_mem (lap_mem G _)

lemma bike_mem [Fintype V] [Fintype A] [DecidableEq V]
    (hconn : ∀ v, Relation.ReflTransGen
      (fun u w => ∃ a, G.src a = u ∧ G.src (G.rev a) = w) G.root v)
    (s : V → Bool) (hs : Bike G.root G.src G.rev s) :
    halfCut G.src G.rev s ∈ Lat G ↔ ∀ v, s v = false := by
  constructor
  · rintro ⟨f, m, hf⟩
    have hd := hc_double G s hs
    have h2 : lap G (fun v => mark (s v)) = lap G (f + f) + (m + m) • ev G.root := by
      rw [← hd, hf, lap_add, add_smul]
      abel
    have hm : m + m = 0 := by
      have h3 := congrArg (fun f : V → ℤ => ∑ v, f v) h2
      simp only [Pi.add_apply, Finset.sum_add_distrib, sum_lap, Pi.smul_apply,
        ← Finset.smul_sum, sum_ev] at h3
      simpa using h3.symm
    rw [hm, zero_smul, add_zero] at h2
    have h4 : lap G ((fun v => mark (s v)) - (f + f)) = 0 := by
      rw [lap_sub, h2, sub_self]
    have h5 := harmonic G hconn _ h4
    intro v
    have h6 := h5 v
    simp only [Pi.sub_apply, Pi.add_apply, hs.1] at h6
    have e1 : mark true = 1 := rfl
    have e0 : mark false = 0 := rfl
    cases hsv : s v
    · rfl
    · rw [hsv, e1, e0] at h6
      omega
  · intro h
    have h3 : halfCut G.src G.rev s = 0 := by
      funext v
      simp [halfCut, signedCut, h]
    rw [h3]
    exact zero_mem _

lemma bike_double [Fintype V] [Fintype A] [DecidableEq V] (d : V → ℤ) :
    d + d ∈ Lat G ↔ ∃ s : V → Bool, Bike G.root G.src G.rev s ∧
      d - halfCut G.src G.rev s ∈ Lat G := by
  constructor
  · rintro ⟨f, m, hf⟩
    obtain ⟨m', hm⟩ : ∃ m' : ℤ, m = m' + m' := by
      refine ⟨∑ v, d v, ?_⟩
      have h3 := congrArg (fun f : V → ℤ => ∑ v, f v) hf
      simp only [Pi.add_apply, Finset.sum_add_distrib, sum_lap, Pi.smul_apply,
        ← Finset.smul_sum, sum_ev] at h3
      simpa using h3.symm
    subst hm
    let gg : V → ℤ := fun v => f v - f G.root
    let s : V → Bool := fun v => decide (gg v % 2 = 1)
    let hh : V → ℤ := fun v => (gg v - mark (s v)) / 2
    have e1 : mark true = 1 := rfl
    have e0 : mark false = 0 := rfl
    have hgg : ∀ v, gg v = mark (s v) + (hh v + hh v) := by
      intro v
      simp only [hh, s]
      by_cases hp : gg v % 2 = 1
      · simp only [hp, decide_true, e1]
        omega
      · simp only [hp, decide_false, e0]
        omega
    have hlap : lap G f = lap G (fun v => mark (s v)) + (lap G hh + lap G hh) := by
      have h1 : lap G f = lap G gg := by
        funext v
        simp only [lap, gg]
        refine Finset.sum_congr rfl (fun a _ => ?_)
        split_ifs <;> ring
      rw [h1, ← lap_add, ← lap_add]
      congr 1
      funext v
      exact hgg v
    have hsc : ∀ v, signedCut G.src G.rev s v
        = d v + d v - (m' * ev G.root v + m' * ev G.root v)
          - (lap G hh v + lap G hh v) := by
      intro v
      have h1 := congrFun hf v
      have h2 := congrFun hlap v
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h1 h2
      show lap G (fun v => mark (s v)) v = _
      linarith
    refine ⟨s, ⟨?_, fun v => ?_⟩, hh, m', ?_⟩
    · simp [s, gg]
    · rw [hsc v]
      exact ⟨d v - m' * ev G.root v - lap G hh v, by ring⟩
    · funext v
      have h1 := hsc v
      simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, halfCut]
      rw [h1]
      generalize m' * ev G.root v = z
      omega
  · rintro ⟨s, hb, hmem⟩
    have h2 := hc_double G s hb
    have h3 : d + d = (d - halfCut G.src G.rev s) + (d - halfCut G.src G.rev s)
        + lap G (fun v => mark (s v)) := by
      rw [← h2]
      abel
    rw [h3]
    exact add_mem (add_mem hmem hmem) (lap_mem G _)

theorem main_aux [Fintype V] [Fintype A] [DecidableEq V] [DecidableEq A]
    (hconn : ∀ v, Relation.ReflTransGen
      (fun u w => ∃ a, G.src a = u ∧ G.src (G.rev a) = w) G.root v) :
    ∃ act : Multiplicative (V → ℤ) →* Equiv.Perm (Trees G.root G.src G.rev),
      (∀ (v : V) (t : Trees G.root G.src G.rev), ∃ n : ℕ,
        (step G.root G.src G.rev G.next)^[n] (v, t.val) =
          (G.root, (act (Multiplicative.ofAdd
            (fun w : V => if w = v then (1 : ℤ) else 0)) t).val)) ∧
      (∀ t u : Trees G.root G.src G.rev, ∃ d : V → ℤ, act (Multiplicative.ofAdd d) t = u) ∧
      (∀ d : V → ℤ, act (Multiplicative.ofAdd (d + d)) = 1 ↔
        ∃ s : V → Bool, Bike G.root G.src G.rev s ∧
          act (Multiplicative.ofAdd d)
            = act (Multiplicative.ofAdd (halfCut G.src G.rev s))) ∧
      (∀ (s : V → Bool), Bike G.root G.src G.rev s → ∀ t : Trees G.root G.src G.rev,
        act (Multiplicative.ofAdd (halfCut G.src G.rev s)) t = t ↔ ∀ v, s v = false) ∧
      (∀ (s u : V → Bool), Bike G.root G.src G.rev s → Bike G.root G.src G.rev u →
        Bike G.root G.src G.rev (fun v => xor (s v) (u v)) ∧
        act (Multiplicative.ofAdd (halfCut G.src G.rev (fun v => xor (s v) (u v)))) =
          act (Multiplicative.ofAdd (halfCut G.src G.rev s)) *
          act (Multiplicative.ofAdd (halfCut G.src G.rev u))) := by
  rcases isEmpty_or_nonempty (Trees G.root G.src G.rev) with hE | ⟨⟨t0⟩⟩
  · refine ⟨1, fun v t => isEmptyElim t, fun t u => isEmptyElim t, fun d => ?_,
      fun s hs t => isEmptyElim t,
      fun s u hs hu => ⟨(bike_xor G s u hs hu).1, Subsingleton.elim _ _⟩⟩
    refine ⟨fun _ => ⟨fun _ => false, ?_, Subsingleton.elim _ _⟩,
      fun _ => Subsingleton.elim _ _⟩
    exact ⟨rfl, fun v => ⟨0, by simp [signedCut]⟩⟩
  · let phi : Trees G.root G.src G.rev → (V → ℤ) ⧸ Lat G :=
      fun t => QuotientAddGroup.mk (dv G (U G t.val))
    have hbij : Function.Bijective phi :=
      ⟨fun a b h => phi_inj G a b h, fun y => phi_surj G hconn t0 y⟩
    let Φ := Equiv.ofBijective phi hbij
    let act := actHom Φ (QuotientAddGroup.mk' (Lat G))
    have hact : ∀ (d : V → ℤ) (t : Trees G.root G.src G.rev),
        act (Multiplicative.ofAdd d) t
          = Φ.symm (Φ t + (QuotientAddGroup.mk d : (V → ℤ) ⧸ Lat G)) := fun d t => rfl
    have heq : ∀ d d' : V → ℤ, act (Multiplicative.ofAdd d) = act (Multiplicative.ofAdd d')
        ↔ d - d' ∈ Lat G := by
      intro d d'
      constructor
      · intro h
        have h1 := congrArg (fun p : Equiv.Perm (Trees G.root G.src G.rev) => p t0) h
        simp only [hact] at h1
        have h2 := add_left_cancel (Φ.symm.injective h1)
        exact QuotientAddGroup.eq_iff_sub_mem.1 h2
      · intro h
        ext t
        rw [hact, hact, QuotientAddGroup.eq_iff_sub_mem.2 h]
    have hfix : ∀ (d : V → ℤ) (t : Trees G.root G.src G.rev),
        act (Multiplicative.ofAdd d) t = t ↔ d ∈ Lat G := by
      intro d t
      rw [hact, Equiv.symm_apply_eq]
      constructor
      · intro h
        exact (QuotientAddGroup.eq_zero_iff d).1
          (add_left_cancel (a := Φ t) (by rw [h, add_zero]))
      · intro h
        rw [(QuotientAddGroup.eq_zero_iff d).2 h, add_zero]
    have hone : ∀ d : V → ℤ, act (Multiplicative.ofAdd d) = 1 ↔ d ∈ Lat G := by
      intro d
      have h1 := heq d 0
      rw [ofAdd_zero, map_one, sub_zero] at h1
      exact h1
    refine ⟨act, ?_, ?_, ?_, ?_, ?_⟩
    · intro v t
      obtain ⟨n, t', hn, hphi⟩ := route G hconn v t
      refine ⟨n, ?_⟩
      have h1 : act (Multiplicative.ofAdd (fun w : V => if w = v then (1 : ℤ) else 0)) t
          = t' := by
        rw [hact, Equiv.symm_apply_eq]
        exact hphi.symm
      rw [h1]
      exact hn
    · intro t u
      obtain ⟨d, hd⟩ := QuotientAddGroup.mk_surjective (Φ u - Φ t)
      exact ⟨d, by rw [hact, hd, add_sub_cancel, Equiv.symm_apply_apply]⟩
    · intro d
      rw [hone, bike_double]
      constructor
      · rintro ⟨s, hb, hm⟩
        exact ⟨s, hb, (heq _ _).2 hm⟩
      · rintro ⟨s, hb, hm⟩
        exact ⟨s, hb, (heq _ _).1 hm⟩
    · intro s hs t
      rw [hfix, bike_mem G hconn s hs]
    · intro s u hs hu
      obtain ⟨hb, hm⟩ := bike_xor G s u hs hu
      refine ⟨hb, ?_⟩
      rw [← map_mul, ← ofAdd_add]
      exact (heq _ _).2 hm

end

end OMA.Sol97282

theorem OMA.solution : type_of% @OMA.S_mo_97282.main := by
  intro V A _ _ _ root src rev next hrev hpair hconn hsrc hcyc
  classical
  exact OMA.Sol97282.main_aux ⟨root, src, rev, next, hrev, hsrc, hcyc⟩ hconn
