import OMAStatements.S_mo_256508
open OMA.S_mo_256508

namespace RD

-- ### Integer arithmetic is primitive recursive

theorem enc_ofNat (n : ℕ) : Encodable.encode ((n:ℕ) : ℤ) = 2 * n := by
  show Nat.bit false n = 2 * n
  simp [Nat.bit_val]

theorem enc_negSucc (n : ℕ) : Encodable.encode (Int.negSucc n) = 2 * n + 1 := by
  show Nat.bit true n = 2 * n + 1
  simp [Nat.bit_val]

theorem pr_natAbs : Primrec Int.natAbs :=
  (Primrec.nat_div.comp (Primrec.succ.comp Primrec.encode) (Primrec.const 2)).of_eq fun z => by
    cases z with
    | ofNat n => simp only [Int.ofNat_eq_natCast, enc_ofNat, Int.natAbs_natCast]; omega
    | negSucc n => simp only [enc_negSucc, Int.natAbs_negSucc]; omega

theorem pr_toNat : Primrec Int.toNat := by
  have h : Primrec (fun m : ℕ => if m % 2 = 0 then m / 2 else 0) :=
    Primrec.ite (Primrec.eq.comp (Primrec.nat_mod.comp Primrec.id (Primrec.const 2)) (Primrec.const 0))
      (Primrec.nat_div.comp Primrec.id (Primrec.const 2)) (Primrec.const 0)
  refine (h.comp Primrec.encode).of_eq fun z => ?_
  cases z with
  | ofNat n => simp only [Int.ofNat_eq_natCast, enc_ofNat, Int.toNat_natCast]; split_ifs <;> omega
  | negSucc n => simp only [enc_negSucc, Int.toNat_negSucc]; split_ifs <;> omega

theorem pr_negToNat : Primrec (fun z : ℤ => (-z).toNat) := by
  have h : Primrec (fun m : ℕ => if m % 2 = 1 then (m + 1) / 2 else 0) :=
    Primrec.ite (Primrec.eq.comp (Primrec.nat_mod.comp Primrec.id (Primrec.const 2)) (Primrec.const 1))
      (Primrec.nat_div.comp Primrec.succ (Primrec.const 2)) (Primrec.const 0)
  refine (h.comp Primrec.encode).of_eq fun z => ?_
  cases z with
  | ofNat n => simp only [Int.ofNat_eq_natCast, enc_ofNat]; split_ifs <;> omega
  | negSucc n => simp only [enc_negSucc]; split_ifs <;> omega

theorem pr_ofNat : Primrec (fun n : ℕ => (n : ℤ)) :=
  ((Primrec.ofNat ℤ).comp Primrec.nat_double).of_eq fun n => by
    rw [← enc_ofNat n]; exact Denumerable.ofNat_encode _

theorem pr_negOfNat : Primrec (fun n : ℕ => -(n : ℤ)) := by
  have h : Primrec (fun n : ℕ => if n = 0 then 0 else 2 * n - 1) :=
    Primrec.ite (Primrec.eq.comp Primrec.id (Primrec.const 0)) (Primrec.const 0)
      (Primrec.nat_sub.comp Primrec.nat_double (Primrec.const 1))
  refine ((Primrec.ofNat ℤ).comp h).of_eq fun n => ?_
  have : Encodable.encode (-(n:ℤ)) = if n = 0 then 0 else 2 * n - 1 := by
    cases n with
    | zero => simpa using enc_ofNat 0
    | succ m =>
      have : -((m + 1 : ℕ) : ℤ) = Int.negSucc m := by omega
      rw [this, enc_negSucc]; simp; omega
  rw [← this]; exact Denumerable.ofNat_encode _

def imk (p q : ℕ) : ℤ := (p : ℤ) - q

theorem pr_imk : Primrec₂ imk := by
  have h : Primrec (fun a : ℕ × ℕ => if a.2 ≤ a.1 then ((a.1 - a.2 : ℕ) : ℤ) else -((a.2 - a.1 : ℕ) : ℤ)) :=
    Primrec.ite (Primrec.nat_le.comp Primrec.snd Primrec.fst)
      (pr_ofNat.comp (Primrec.nat_sub.comp Primrec.fst Primrec.snd))
      (pr_negOfNat.comp (Primrec.nat_sub.comp Primrec.snd Primrec.fst))
  refine h.of_eq fun a => ?_
  unfold imk; split_ifs <;> omega

theorem pr_iadd : Primrec₂ (fun a b : ℤ => a + b) := by
  have h : Primrec (fun a : ℤ × ℤ => imk (a.1.toNat + a.2.toNat) ((-a.1).toNat + (-a.2).toNat)) :=
    pr_imk.comp (Primrec.nat_add.comp (pr_toNat.comp Primrec.fst) (pr_toNat.comp Primrec.snd))
      (Primrec.nat_add.comp (pr_negToNat.comp Primrec.fst) (pr_negToNat.comp Primrec.snd))
  refine h.of_eq fun a => ?_
  show imk _ _ = a.1 + a.2
  unfold imk; omega

theorem pr_isub : Primrec₂ (fun a b : ℤ => a - b) := by
  have h : Primrec (fun a : ℤ × ℤ => imk (a.1.toNat + (-a.2).toNat) ((-a.1).toNat + a.2.toNat)) :=
    pr_imk.comp (Primrec.nat_add.comp (pr_toNat.comp Primrec.fst) (pr_negToNat.comp Primrec.snd))
      (Primrec.nat_add.comp (pr_negToNat.comp Primrec.fst) (pr_toNat.comp Primrec.snd))
  refine h.of_eq fun a => ?_
  show imk _ _ = a.1 - a.2
  unfold imk; omega

theorem pr_ineg : Primrec (fun a : ℤ => -a) :=
  (pr_isub.comp (Primrec.const 0) Primrec.id).of_eq fun a => by simp

theorem pr_imul : Primrec₂ (fun a b : ℤ => a * b) := by
  have h : Primrec (fun a : ℤ × ℤ => imk (a.1.toNat * a.2.toNat + (-a.1).toNat * (-a.2).toNat)
      (a.1.toNat * (-a.2).toNat + (-a.1).toNat * a.2.toNat)) :=
    pr_imk.comp
      (Primrec.nat_add.comp (Primrec.nat_mul.comp (pr_toNat.comp Primrec.fst) (pr_toNat.comp Primrec.snd))
        (Primrec.nat_mul.comp (pr_negToNat.comp Primrec.fst) (pr_negToNat.comp Primrec.snd)))
      (Primrec.nat_add.comp (Primrec.nat_mul.comp (pr_toNat.comp Primrec.fst) (pr_negToNat.comp Primrec.snd))
        (Primrec.nat_mul.comp (pr_negToNat.comp Primrec.fst) (pr_toNat.comp Primrec.snd)))
  refine h.of_eq fun a => ?_
  obtain ⟨a, b⟩ := a
  show imk _ _ = a * b
  have ha := Int.toNat_sub_toNat_neg a
  have hb := Int.toNat_sub_toNat_neg b
  unfold imk
  push_cast
  conv_rhs => rw [← ha, ← hb]
  ring

end RD

namespace RD

-- ### The checker: definitions

abbrev Gen := ℕ × ℕ × ℕ
abbrev LL := List (List ℤ)
abbrev Cfg := LL × LL

def opL (g : Gen) (l : List ℤ) : List ℤ :=
  if g.2.2 = 2 then l.set g.1 (- l.getD g.1 0)
  else if g.1 = g.2.1 then l
  else if g.2.2 = 0 then l.set g.1 (l.getD g.1 0 + l.getD g.2.1 0)
  else if g.2.2 = 1 then l.set g.1 (l.getD g.1 0 - l.getD g.2.1 0)
  else l

def dualG (g : Gen) : Gen :=
  if g.2.2 = 0 then (g.2.1, g.1, 1) else if g.2.2 = 1 then (g.2.1, g.1, 0) else g

def appG (g : Gen) (c : Cfg) : Cfg := (c.1.map (opL g), c.2.map (opL (dualG g)))
def appW (w : List Gen) (c : Cfg) : Cfg := w.foldl (fun c g => appG g c) c
def nrm (n : ℕ) (L : LL) : LL := L.filter (fun l => l.length = n)

def congL (n N : ℕ) (l l' : List ℤ) : Prop :=
  l.length = n ∧ l'.length = n ∧ ∀ t ∈ List.range n, N ∣ (l.getD t 0 - l'.getD t 0).natAbs
def subL (n N : ℕ) (L L' : LL) : Prop := ∀ l ∈ L, ∃ l' ∈ L', congL n N l l'
def eqvC (n N : ℕ) (c c' : Cfg) : Prop :=
  (subL n N c.1 c'.1 ∧ subL n N c'.1 c.1) ∧ (subL n N c.2 c'.2 ∧ subL n N c'.2 c.2)
def zeroTail (n r : ℕ) (L : LL) : Prop :=
  ∀ l ∈ L, ∀ t ∈ List.range n, r ≤ t → l.getD t 0 = 0
def echelon (n r : ℕ) (L : LL) : Prop :=
  ∀ i ∈ List.range r, ∃ l ∈ L, l.getD i 0 ≠ 0 ∧ ∀ t ∈ List.range n, i < t → l.getD t 0 = 0
def decG (g : ℕ) : Gen := (g.unpair.1, g.unpair.2.unpair.1, g.unpair.2.unpair.2)
def allowed (n r : ℕ) (g : Gen) : Prop :=
  g.1 < n ∧ g.2.1 < n ∧ g.2.2 < 3 ∧ (g.2.2 = 2 ∨ r ≤ g.1 ∨ g.2.1 < r)
def closed (n r N : ℕ) (O : List Cfg) : Prop :=
  ∀ c ∈ O, ∀ g ∈ List.range (Nat.pair n (Nat.pair n 3)), allowed n r (decG g) →
    ∃ c' ∈ O, eqvC n N (appG (decG g) c) c'
def dotL (n : ℕ) (u l : List ℤ) : ℤ :=
  ((List.range n).map (fun t => u.getD t 0 * l.getD t 0)).foldr (fun x s => x + s) 0
def reflL (n : ℕ) (a' b a : List ℤ) : List ℤ :=
  (List.range n).map (fun t => a'.getD t 0 - dotL n a' b * a.getD t 0)
def pairOK (n : ℕ) (L L' : LL) (a b : List ℤ) : Prop :=
  dotL n a b = 2 ∧ (∀ a' ∈ L, reflL n a' b a ∈ L) ∧ (∀ b' ∈ L', reflL n b' a b ∈ L')
def noPartB (n : ℕ) (L L' : LL) (b : List ℤ) : Prop := b ∈ L' ∧ ∀ a ∈ L, ¬ pairOK n L L' a b
def noPartA (n : ℕ) (L L' : LL) (a : List ℤ) : Prop := a ∈ L ∧ ∀ b ∈ L', ¬ pairOK n L L' a b

abbrev Cert := ℕ × (List Gen × List Gen) × (ℕ × ℕ) × List Cfg × List ℤ

def cfgOf (Ψ : Code) : Cfg := (nrm Ψ.1 Ψ.2.1, nrm Ψ.1 Ψ.2.2)

def chkNo (n : ℕ) (P P₁ : Cfg) (k : Cert) : Prop :=
  zeroTail n k.2.2.1.1 (appW k.2.1.1 P).2 ∧ echelon n k.2.2.1.1 (appW k.2.1.1 P).2 ∧
  zeroTail n k.2.2.1.1 (appW k.2.1.2 P₁).2 ∧ echelon n k.2.2.1.1 (appW k.2.1.2 P₁).2 ∧
  closed n k.2.2.1.1 k.2.2.1.2 k.2.2.2.1 ∧
  (∃ c ∈ k.2.2.2.1, eqvC n k.2.2.1.2 (appW k.2.1.1 P) c) ∧
  (∀ c ∈ k.2.2.2.1, ¬ eqvC n k.2.2.1.2 (appW k.2.1.2 P₁) c)

def chkRank (n : ℕ) (P P₁ : Cfg) (k : Cert) : Prop :=
  k.2.2.1.1 ≠ k.2.2.1.2 ∧ k.2.2.1.1 ≤ n ∧ k.2.2.1.2 ≤ n ∧
  zeroTail n k.2.2.1.1 (appW k.2.1.1 P).2 ∧ echelon n k.2.2.1.1 (appW k.2.1.1 P).2 ∧
  zeroTail n k.2.2.1.2 (appW k.2.1.2 P₁).2 ∧ echelon n k.2.2.1.2 (appW k.2.1.2 P₁).2

def chk (x : Code × Code) (k : Cert) : Prop :=
  (k.1 = 0 ∧ x.1.1 = x.2.1 ∧ eqvC x.1.1 0 (appW k.2.1.1 (cfgOf x.1)) (cfgOf x.2)) ∨
  (k.1 = 1 ∧ x.1.1 ≠ x.2.1) ∨
  (k.1 = 2 ∧ x.1.1 = x.2.1 ∧ chkNo x.1.1 (cfgOf x.1) (cfgOf x.2) k) ∨
  (k.1 = 3 ∧ noPartB x.1.1 (cfgOf x.1).1 (cfgOf x.1).2 k.2.2.2.2) ∨
  (k.1 = 4 ∧ noPartA x.1.1 (cfgOf x.1).1 (cfgOf x.1).2 k.2.2.2.2) ∨
  (k.1 = 5 ∧ noPartB x.2.1 (cfgOf x.2).1 (cfgOf x.2).2 k.2.2.2.2) ∨
  (k.1 = 6 ∧ noPartA x.2.1 (cfgOf x.2).1 (cfgOf x.2).2 k.2.2.2.2) ∨
  (k.1 = 7 ∧ x.1.1 = x.2.1 ∧ chkRank x.1.1 (cfgOf x.1) (cfgOf x.2) k)

end RD

namespace RD

-- ### The checker is primitive recursive

section prim
variable {α β γ δ ε ζ : Type} [Primcodable α] [Primcodable β] [Primcodable γ] [Primcodable δ]
  [Primcodable ε] [Primcodable ζ]

theorem all_pr {f : α → List β} {p : β × α → Prop}
    (hf : Primrec f) (hp : PrimrecPred p) : PrimrecPred (fun a => ∀ b ∈ f a, p (b, a)) :=
  (PrimrecRel.forall_mem_list hp.primrecRel).comp hf Primrec.id

theorem any_pr {f : α → List β} {p : β × α → Prop}
    (hf : Primrec f) (hp : PrimrecPred p) : PrimrecPred (fun a => ∃ b ∈ f a, p (b, a)) :=
  (PrimrecRel.exists_mem_list hp.primrecRel).comp hf Primrec.id

theorem imp_pr {p q : α → Prop} (hp : PrimrecPred p) (hq : PrimrecPred q) :
    PrimrecPred (fun a => p a → q a) :=
  (hp.not.or hq).of_eq fun _ => imp_iff_not_or.symm

theorem Q1 : Primrec (fun a : α × β => a.1) := Primrec.fst
theorem Q2 : Primrec (fun a : α × β => a.2) := Primrec.snd
theorem Q21 : Primrec (fun a : α × β × γ => a.2.1) := Primrec.fst.comp Primrec.snd
theorem Q22 : Primrec (fun a : α × β × γ => a.2.2) := Primrec.snd.comp Primrec.snd
theorem Q221 : Primrec (fun a : α × β × γ × δ => a.2.2.1) := Q21.comp Primrec.snd
theorem Q222 : Primrec (fun a : α × β × γ × δ => a.2.2.2) := Q22.comp Primrec.snd
theorem Q2221 : Primrec (fun a : α × β × γ × δ × ε => a.2.2.2.1) := Q221.comp Primrec.snd
theorem Q2222 : Primrec (fun a : α × β × γ × δ × ε => a.2.2.2.2) := Q222.comp Primrec.snd
theorem Q22221 : Primrec (fun a : α × β × γ × δ × ε × ζ => a.2.2.2.2.1) := Q2221.comp Primrec.snd
theorem Q22222 : Primrec (fun a : α × β × γ × δ × ε × ζ => a.2.2.2.2.2) := Q2222.comp Primrec.snd
theorem Q222221 {η : Type} [Primcodable η] :
    Primrec (fun a : α × β × γ × δ × ε × ζ × η => a.2.2.2.2.2.1) := Q22221.comp Primrec.snd
theorem Q222222 {η : Type} [Primcodable η] :
    Primrec (fun a : α × β × γ × δ × ε × ζ × η => a.2.2.2.2.2.2) := Q22222.comp Primrec.snd

end prim

theorem pr_dvd : PrimrecRel (fun N m : ℕ => N ∣ m) :=
  PrimrecPred.of_eq (Primrec.eq.comp (Primrec.nat_mod.comp Primrec.snd Primrec.fst) (Primrec.const 0))
    (fun _ => (Nat.dvd_iff_mod_eq_zero).symm)

theorem pr_getD : Primrec₂ (fun (l : List ℤ) (t : ℕ) => l.getD t 0) := Primrec.list_getD 0

theorem pr_congL :
    PrimrecPred (fun a : ℕ × ℕ × List ℤ × List ℤ => congL a.1 a.2.1 a.2.2.1 a.2.2.2) := by
  have h1 : PrimrecPred (fun a : ℕ × ℕ × List ℤ × List ℤ => a.2.2.1.length = a.1) :=
    Primrec.eq.comp (Primrec.list_length.comp Q221) Q1
  have h2 : PrimrecPred (fun a : ℕ × ℕ × List ℤ × List ℤ => a.2.2.2.length = a.1) :=
    Primrec.eq.comp (Primrec.list_length.comp Q222) Q1
  have h3 : PrimrecPred (fun q : ℕ × (ℕ × ℕ × List ℤ × List ℤ) =>
      q.2.2.1 ∣ (q.2.2.2.1.getD q.1 0 - q.2.2.2.2.getD q.1 0).natAbs) :=
    pr_dvd.comp Q221
      (pr_natAbs.comp (pr_isub.comp (pr_getD.comp Q2221 Q1) (pr_getD.comp Q2222 Q1)))
  exact h1.and (h2.and (all_pr (Primrec.list_range.comp Q1) h3))

theorem pr_subL :
    PrimrecPred (fun a : ℕ × ℕ × LL × LL => subL a.1 a.2.1 a.2.2.1 a.2.2.2) := by
  have h : PrimrecPred (fun q : List ℤ × (List ℤ × (ℕ × ℕ × LL × LL)) =>
      congL q.2.2.1 q.2.2.2.1 q.2.1 q.1) :=
    pr_congL.comp (Primrec.pair Q221 (Primrec.pair Q2221 (Primrec.pair Q21 Q1)))
  exact all_pr Q221 (any_pr Q2222 h)

theorem pr_eqvC :
    PrimrecPred (fun a : ℕ × ℕ × Cfg × Cfg => eqvC a.1 a.2.1 a.2.2.1 a.2.2.2) := by
  have f1 : Primrec (fun a : ℕ × ℕ × Cfg × Cfg => a.2.2.1.1) := Primrec.fst.comp Q221
  have f2 : Primrec (fun a : ℕ × ℕ × Cfg × Cfg => a.2.2.1.2) := Primrec.snd.comp Q221
  have g1 : Primrec (fun a : ℕ × ℕ × Cfg × Cfg => a.2.2.2.1) := Primrec.fst.comp Q222
  have g2 : Primrec (fun a : ℕ × ℕ × Cfg × Cfg => a.2.2.2.2) := Primrec.snd.comp Q222
  have s1 := pr_subL.comp (Primrec.pair Q1 (Primrec.pair Q21 (Primrec.pair f1 g1)))
  have s2 := pr_subL.comp (Primrec.pair Q1 (Primrec.pair Q21 (Primrec.pair g1 f1)))
  have s3 := pr_subL.comp (Primrec.pair Q1 (Primrec.pair Q21 (Primrec.pair f2 g2)))
  have s4 := pr_subL.comp (Primrec.pair Q1 (Primrec.pair Q21 (Primrec.pair g2 f2)))
  exact (s1.and s2).and (s3.and s4)

theorem pr_opL : Primrec (fun a : Gen × List ℤ => opL a.1 a.2) := by
  have i : Primrec (fun a : Gen × List ℤ => a.1.1) := Primrec.fst.comp Primrec.fst
  have j : Primrec (fun a : Gen × List ℤ => a.1.2.1) := Q21.comp Primrec.fst
  have b : Primrec (fun a : Gen × List ℤ => a.1.2.2) := Q22.comp Primrec.fst
  have li : Primrec (fun a : Gen × List ℤ => a.2.getD a.1.1 0) := pr_getD.comp Primrec.snd i
  have lj : Primrec (fun a : Gen × List ℤ => a.2.getD a.1.2.1 0) := pr_getD.comp Primrec.snd j
  have st : ∀ {f : Gen × List ℤ → ℤ}, Primrec f →
      Primrec (fun a : Gen × List ℤ => a.2.set a.1.1 (f a)) := fun hf =>
    Primrec.list_set.comp Primrec.snd (Primrec.pair i hf)
  exact Primrec.ite (Primrec.eq.comp b (Primrec.const 2)) (st (pr_ineg.comp li))
    (Primrec.ite (Primrec.eq.comp i j) Primrec.snd
      (Primrec.ite (Primrec.eq.comp b (Primrec.const 0)) (st (pr_iadd.comp li lj))
        (Primrec.ite (Primrec.eq.comp b (Primrec.const 1)) (st (pr_isub.comp li lj)) Primrec.snd)))

theorem pr_dualG : Primrec dualG := by
  have b : Primrec (fun g : Gen => g.2.2) := Q22
  exact Primrec.ite (Primrec.eq.comp b (Primrec.const 0))
    (Primrec.pair Q21 (Primrec.pair Q1 (Primrec.const 1)))
    (Primrec.ite (Primrec.eq.comp b (Primrec.const 1))
      (Primrec.pair Q21 (Primrec.pair Q1 (Primrec.const 0))) Primrec.id)

theorem pr_appG1 : Primrec (fun q : (Gen × Cfg) × List ℤ => opL q.1.1 q.2) :=
  pr_opL.comp (Primrec.pair (Primrec.fst.comp Primrec.fst) Primrec.snd)

theorem pr_appG2 : Primrec (fun q : (Gen × Cfg) × List ℤ => opL (dualG q.1.1) q.2) :=
  pr_opL.comp (Primrec.pair (pr_dualG.comp (Primrec.fst.comp Primrec.fst)) Primrec.snd)

theorem pr_appG3 : Primrec (fun a : Gen × Cfg => a.2.1.map (opL a.1)) :=
  Primrec.list_map (f := fun a : Gen × Cfg => a.2.1) (g := fun a l => opL a.1 l)
    (Primrec.fst.comp Primrec.snd) pr_appG1

theorem pr_appG4 : Primrec (fun a : Gen × Cfg => a.2.2.map (opL (dualG a.1))) :=
  Primrec.list_map (f := fun a : Gen × Cfg => a.2.2) (g := fun a l => opL (dualG a.1) l)
    (Primrec.snd.comp Primrec.snd) pr_appG2

theorem pr_appG5 :
    Primrec (fun a : Gen × Cfg => (a.2.1.map (opL a.1), a.2.2.map (opL (dualG a.1)))) :=
  Primrec.pair pr_appG3 pr_appG4

theorem pr_appG : Primrec (fun a : Gen × Cfg => appG a.1 a.2) := pr_appG5

theorem pr_appW : Primrec (fun a : List Gen × Cfg => appW a.1 a.2) := by
  have h : Primrec₂ (fun (_ : List Gen × Cfg) (p : Cfg × Gen) => appG p.2 p.1) :=
    pr_appG.comp (Primrec.pair (Primrec.snd.comp Primrec.snd) (Primrec.fst.comp Primrec.snd))
  exact Primrec.list_foldl Primrec.fst Primrec.snd h

theorem pr_nrm : Primrec (fun a : ℕ × LL => nrm a.1 a.2) := by
  have h : PrimrecRel (fun (l : List ℤ) (n : ℕ) => l.length = n) :=
    Primrec.eq.comp (Primrec.list_length.comp Primrec.fst) Primrec.snd
  exact (h.listFilter.comp Primrec.snd Primrec.fst).of_eq fun a => rfl

theorem pr_zeroTail : PrimrecPred (fun a : ℕ × ℕ × LL => zeroTail a.1 a.2.1 a.2.2) := by
  have h : PrimrecPred (fun q : ℕ × (List ℤ × (ℕ × ℕ × LL)) =>
      q.2.2.2.1 ≤ q.1 → q.2.1.getD q.1 0 = 0) :=
    imp_pr (Primrec.nat_le.comp Q2221 Q1)
      (Primrec.eq.comp (pr_getD.comp Q21 Q1) (Primrec.const 0))
  exact all_pr Q22 (all_pr (Primrec.list_range.comp Q21) h)

theorem pr_echelon : PrimrecPred (fun a : ℕ × ℕ × LL => echelon a.1 a.2.1 a.2.2) := by
  have h : PrimrecPred (fun q : ℕ × (List ℤ × (ℕ × (ℕ × ℕ × LL))) =>
      q.2.2.1 < q.1 → q.2.1.getD q.1 0 = 0) :=
    imp_pr (Primrec.nat_lt.comp Q221 Q1)
      (Primrec.eq.comp (pr_getD.comp Q21 Q1) (Primrec.const 0))
  have h2 : PrimrecPred (fun q : List ℤ × (ℕ × (ℕ × ℕ × LL)) => q.1.getD q.2.1 0 ≠ 0) :=
    (Primrec.eq.comp (pr_getD.comp Q1 Q21) (Primrec.const 0)).not
  exact all_pr (Primrec.list_range.comp Q21)
    (any_pr Q222 (h2.and (all_pr (Primrec.list_range.comp Q221) h)))

theorem pr_decG : Primrec decG :=
  Primrec.pair (Primrec.fst.comp Primrec.unpair)
    (Primrec.pair (Primrec.fst.comp (Primrec.unpair.comp (Primrec.snd.comp Primrec.unpair)))
      (Primrec.snd.comp (Primrec.unpair.comp (Primrec.snd.comp Primrec.unpair))))

theorem pr_allowed : PrimrecPred (fun a : ℕ × ℕ × Gen => allowed a.1 a.2.1 a.2.2) := by
  have i : Primrec (fun a : ℕ × ℕ × Gen => a.2.2.1) := Q221
  have j : Primrec (fun a : ℕ × ℕ × Gen => a.2.2.2.1) := Q2221
  have b : Primrec (fun a : ℕ × ℕ × Gen => a.2.2.2.2) := Q2222
  exact (Primrec.nat_lt.comp i Q1).and ((Primrec.nat_lt.comp j Q1).and
    ((Primrec.nat_lt.comp b (Primrec.const 3)).and
      ((Primrec.eq.comp b (Primrec.const 2)).or
        ((Primrec.nat_le.comp Q21 i).or (Primrec.nat_lt.comp j Q21)))))

theorem pr_closed :
    PrimrecPred (fun a : ℕ × ℕ × ℕ × List Cfg => closed a.1 a.2.1 a.2.2.1 a.2.2.2) := by
  have gg : Primrec (fun q : Cfg × (ℕ × (Cfg × (ℕ × ℕ × ℕ × List Cfg))) => decG q.2.1) :=
    pr_decG.comp Q21
  have h : PrimrecPred (fun q : Cfg × (ℕ × (Cfg × (ℕ × ℕ × ℕ × List Cfg))) =>
      eqvC q.2.2.2.1 q.2.2.2.2.2.1 (appG (decG q.2.1) q.2.2.1) q.1) :=
    pr_eqvC.comp (Primrec.pair Q2221 (Primrec.pair Q222221
      (Primrec.pair (pr_appG.comp (Primrec.pair gg Q221)) Q1)))
  have h2 : PrimrecPred (fun q : ℕ × (Cfg × (ℕ × ℕ × ℕ × List Cfg)) =>
      allowed q.2.2.1 q.2.2.2.1 (decG q.1)) :=
    pr_allowed.comp (Primrec.pair Q221 (Primrec.pair Q2221 (pr_decG.comp Q1)))
  have f3 : Primrec (fun a : ℕ × ℕ × ℕ × List Cfg => Nat.pair a.1 (Nat.pair a.1 3)) :=
    Primrec₂.natPair.comp Q1 (Primrec₂.natPair.comp Q1 (Primrec.const 3))
  exact all_pr Q222 (all_pr (Primrec.list_range.comp (f3.comp Q2))
    (imp_pr h2 (any_pr Q22222 h)))

theorem pr_dotL : Primrec (fun a : ℕ × List ℤ × List ℤ => dotL a.1 a.2.1 a.2.2) := by
  have h : Primrec₂ (fun (a : ℕ × List ℤ × List ℤ) (t : ℕ) => a.2.1.getD t 0 * a.2.2.getD t 0) :=
    pr_imul.comp (pr_getD.comp (Q21.comp Primrec.fst) Primrec.snd)
      (pr_getD.comp (Q22.comp Primrec.fst) Primrec.snd)
  have h2 : Primrec₂ (fun (_ : ℕ × List ℤ × List ℤ) (p : ℤ × ℤ) => p.1 + p.2) :=
    pr_iadd.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)
  exact Primrec.list_foldr (Primrec.list_map (Primrec.list_range.comp Q1) h) (Primrec.const 0) h2

theorem pr_reflL :
    Primrec (fun a : ℕ × List ℤ × List ℤ × List ℤ => reflL a.1 a.2.1 a.2.2.1 a.2.2.2) := by
  have d : Primrec (fun q : (ℕ × List ℤ × List ℤ × List ℤ) × ℕ => dotL q.1.1 q.1.2.1 q.1.2.2.1) :=
    pr_dotL.comp (Primrec.pair (Q1.comp Primrec.fst)
      (Primrec.pair (Q21.comp Primrec.fst) (Q221.comp Primrec.fst)))
  have h : Primrec₂ (fun (a : ℕ × List ℤ × List ℤ × List ℤ) (t : ℕ) =>
      a.2.1.getD t 0 - dotL a.1 a.2.1 a.2.2.1 * a.2.2.2.getD t 0) :=
    pr_isub.comp (pr_getD.comp (Q21.comp Primrec.fst) Primrec.snd)
      (pr_imul.comp d (pr_getD.comp (Q222.comp Primrec.fst) Primrec.snd))
  exact Primrec.list_map (Primrec.list_range.comp Q1) h

theorem pr_mem : PrimrecPred (fun a : List ℤ × LL => a.1 ∈ a.2) := by
  have h : PrimrecPred (fun q : List ℤ × (List ℤ × LL) => q.1 = q.2.1) := Primrec.eq.comp Q1 Q21
  exact (any_pr Q2 h).of_eq fun a => by simp

theorem pr_pairOK : PrimrecPred (fun a : ℕ × LL × LL × List ℤ × List ℤ =>
    pairOK a.1 a.2.1 a.2.2.1 a.2.2.2.1 a.2.2.2.2) := by
  have h1 : PrimrecPred (fun a : ℕ × LL × LL × List ℤ × List ℤ => dotL a.1 a.2.2.2.1 a.2.2.2.2 = 2) :=
    Primrec.eq.comp (pr_dotL.comp (Primrec.pair Q1 (Primrec.pair Q2221 Q2222))) (Primrec.const 2)
  have h2 : PrimrecPred (fun q : List ℤ × (ℕ × LL × LL × List ℤ × List ℤ) =>
      reflL q.2.1 q.1 q.2.2.2.2.2 q.2.2.2.2.1 ∈ q.2.2.1) :=
    pr_mem.comp (Primrec.pair (pr_reflL.comp (Primrec.pair Q21 (Primrec.pair Q1
      (Primrec.pair Q22222 Q22221)))) Q221)
  have h3 : PrimrecPred (fun q : List ℤ × (ℕ × LL × LL × List ℤ × List ℤ) =>
      reflL q.2.1 q.1 q.2.2.2.2.1 q.2.2.2.2.2 ∈ q.2.2.2.1) :=
    pr_mem.comp (Primrec.pair (pr_reflL.comp (Primrec.pair Q21 (Primrec.pair Q1
      (Primrec.pair Q22221 Q22222)))) Q2221)
  exact h1.and ((all_pr Q21 h2).and (all_pr Q221 h3))

theorem pr_noPartB : PrimrecPred (fun a : ℕ × LL × LL × List ℤ =>
    noPartB a.1 a.2.1 a.2.2.1 a.2.2.2) := by
  have h : PrimrecPred (fun q : List ℤ × (ℕ × LL × LL × List ℤ) =>
      ¬ pairOK q.2.1 q.2.2.1 q.2.2.2.1 q.1 q.2.2.2.2) :=
    (pr_pairOK.comp (Primrec.pair Q21 (Primrec.pair Q221 (Primrec.pair Q2221
      (Primrec.pair Q1 Q2222))))).not
  exact (pr_mem.comp (Primrec.pair Q222 Q221)).and (all_pr Q21 h)

theorem pr_noPartA : PrimrecPred (fun a : ℕ × LL × LL × List ℤ =>
    noPartA a.1 a.2.1 a.2.2.1 a.2.2.2) := by
  have h : PrimrecPred (fun q : List ℤ × (ℕ × LL × LL × List ℤ) =>
      ¬ pairOK q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2 q.1) :=
    (pr_pairOK.comp (Primrec.pair Q21 (Primrec.pair Q221 (Primrec.pair Q2221
      (Primrec.pair Q2222 Q1))))).not
  exact (pr_mem.comp (Primrec.pair Q222 Q21)).and (all_pr Q221 h)

theorem pr_cfgOf : Primrec cfgOf :=
  Primrec.pair (pr_nrm.comp (Primrec.pair Q1 Q21)) (pr_nrm.comp (Primrec.pair Q1 Q22))

section chkparts
-- the tuple is (n, P, P₁, k)
abbrev T4 := ℕ × Cfg × Cfg × Cert

theorem pr_kr : Primrec (fun a : T4 => a.2.2.2.2.2.1.1) := Primrec.fst.comp (Q221.comp Q222)
theorem pr_kN : Primrec (fun a : T4 => a.2.2.2.2.2.1.2) := Primrec.snd.comp (Q221.comp Q222)
theorem pr_kO : Primrec (fun a : T4 => a.2.2.2.2.2.2.1) := Q2221.comp Q222
theorem pr_kw : Primrec (fun a : T4 => a.2.2.2.2.1.1) := Primrec.fst.comp (Q21.comp Q222)
theorem pr_kw1 : Primrec (fun a : T4 => a.2.2.2.2.1.2) := Primrec.snd.comp (Q21.comp Q222)
theorem pr_P' : Primrec (fun a : T4 => appW a.2.2.2.2.1.1 a.2.1) :=
  pr_appW.comp (Primrec.pair pr_kw Q21)
theorem pr_P1' : Primrec (fun a : T4 => appW a.2.2.2.2.1.2 a.2.2.1) :=
  pr_appW.comp (Primrec.pair pr_kw1 Q221)

theorem pr_chkNo : PrimrecPred (fun a : T4 => chkNo a.1 a.2.1 a.2.2.1 a.2.2.2) := by
  have z1 := pr_zeroTail.comp (Primrec.pair Q1 (Primrec.pair pr_kr (Primrec.snd.comp pr_P')))
  have e1 := pr_echelon.comp (Primrec.pair Q1 (Primrec.pair pr_kr (Primrec.snd.comp pr_P')))
  have z2 := pr_zeroTail.comp (Primrec.pair Q1 (Primrec.pair pr_kr (Primrec.snd.comp pr_P1')))
  have e2 := pr_echelon.comp (Primrec.pair Q1 (Primrec.pair pr_kr (Primrec.snd.comp pr_P1')))
  have c := pr_closed.comp (Primrec.pair Q1 (Primrec.pair pr_kr (Primrec.pair pr_kN pr_kO)))
  have m1 : PrimrecPred (fun q : Cfg × T4 =>
      eqvC q.2.1 q.2.2.2.2.2.2.1.2 (appW q.2.2.2.2.2.1.1 q.2.2.1) q.1) :=
    pr_eqvC.comp (Primrec.pair Q21 (Primrec.pair (pr_kN.comp Q2)
      (Primrec.pair (pr_P'.comp Q2) Q1)))
  have m2 : PrimrecPred (fun q : Cfg × T4 =>
      ¬ eqvC q.2.1 q.2.2.2.2.2.2.1.2 (appW q.2.2.2.2.2.1.2 q.2.2.2.1) q.1) :=
    (pr_eqvC.comp (Primrec.pair Q21 (Primrec.pair (pr_kN.comp Q2)
      (Primrec.pair (pr_P1'.comp Q2) Q1)))).not
  exact z1.and (e1.and (z2.and (e2.and (c.and ((any_pr pr_kO m1).and (all_pr pr_kO m2))))))

theorem pr_chkRank : PrimrecPred (fun a : T4 => chkRank a.1 a.2.1 a.2.2.1 a.2.2.2) := by
  have z1 := pr_zeroTail.comp (Primrec.pair Q1 (Primrec.pair pr_kr (Primrec.snd.comp pr_P')))
  have e1 := pr_echelon.comp (Primrec.pair Q1 (Primrec.pair pr_kr (Primrec.snd.comp pr_P')))
  have z2 := pr_zeroTail.comp (Primrec.pair Q1 (Primrec.pair pr_kN (Primrec.snd.comp pr_P1')))
  have e2 := pr_echelon.comp (Primrec.pair Q1 (Primrec.pair pr_kN (Primrec.snd.comp pr_P1')))
  exact ((Primrec.eq.comp pr_kr pr_kN).not).and ((Primrec.nat_le.comp pr_kr Q1).and
    ((Primrec.nat_le.comp pr_kN Q1).and (z1.and (e1.and (z2.and e2)))))

end chkparts

theorem pr_chk : PrimrecPred (fun a : (Code × Code) × Cert => chk a.1 a.2) := by
  have n : Primrec (fun a : (Code × Code) × Cert => a.1.1.1) := Q1.comp (Q1.comp Q1)
  have n1 : Primrec (fun a : (Code × Code) × Cert => a.1.2.1) := Q1.comp (Q2.comp Q1)
  have P : Primrec (fun a : (Code × Code) × Cert => cfgOf a.1.1) := pr_cfgOf.comp (Q1.comp Q1)
  have P1 : Primrec (fun a : (Code × Code) × Cert => cfgOf a.1.2) := pr_cfgOf.comp (Q2.comp Q1)
  have tg : Primrec (fun a : (Code × Code) × Cert => a.2.1) := Q1.comp Q2
  have cf : Primrec (fun a : (Code × Code) × Cert => a.2.2.2.2.2) := Q2222.comp Q2
  have w : Primrec (fun a : (Code × Code) × Cert => a.2.2.1.1) := Q1.comp (Q21.comp Q2)
  have tag : ∀ m : ℕ, PrimrecPred (fun a : (Code × Code) × Cert => a.2.1 = m) := fun m =>
    Primrec.eq.comp tg (Primrec.const m)
  have nn : PrimrecPred (fun a : (Code × Code) × Cert => a.1.1.1 = a.1.2.1) := Primrec.eq.comp n n1
  have c0 := pr_eqvC.comp (Primrec.pair n (Primrec.pair (Primrec.const 0)
    (Primrec.pair (pr_appW.comp (Primrec.pair w P)) P1)))
  have c2 := pr_chkNo.comp (Primrec.pair n (Primrec.pair P (Primrec.pair P1 Q2)))
  have c7 := pr_chkRank.comp (Primrec.pair n (Primrec.pair P (Primrec.pair P1 Q2)))
  have c3 := pr_noPartB.comp (Primrec.pair n (Primrec.pair (Q1.comp P) (Primrec.pair (Q2.comp P) cf)))
  have c4 := pr_noPartA.comp (Primrec.pair n (Primrec.pair (Q1.comp P) (Primrec.pair (Q2.comp P) cf)))
  have c5 := pr_noPartB.comp (Primrec.pair n1 (Primrec.pair (Q1.comp P1) (Primrec.pair (Q2.comp P1) cf)))
  have c6 := pr_noPartA.comp (Primrec.pair n1 (Primrec.pair (Q1.comp P1) (Primrec.pair (Q2.comp P1) cf)))
  exact ((tag 0).and (nn.and c0)).or (((tag 1).and nn.not).or (((tag 2).and (nn.and c2)).or
    (((tag 3).and c3).or (((tag 4).and c4).or (((tag 5).and c5).or (((tag 6).and c6).or
      ((tag 7).and (nn.and c7))))))))

end RD

namespace RD

-- ### Assembling the decision procedure by unbounded search

abbrev DInst := DecidablePred (fun a : (Code × Code) × Cert => chk a.1 a.2)

def cbF (inst : DInst) (x : Code × Code) (m : ℕ) : Bool :=
  Option.casesOn (Encodable.decode (α := Cert) m) false
    (fun k => @decide (chk x k) (inst (x, k)))

def tgF (m : ℕ) : Bool :=
  Option.casesOn (Encodable.decode (α := Cert) m) false (fun k => decide (k.1 = 0))

theorem pr_cbF1 (inst : DInst)
    (hP : Primrec (fun a : (Code × Code) × Cert => @decide (chk a.1 a.2) (inst a))) :
    Primrec (fun q : ((Code × Code) × ℕ) × Cert => @decide (chk q.1.1 q.2) (inst (q.1.1, q.2))) :=
  Primrec.comp (f := fun a : (Code × Code) × Cert => @decide (chk a.1 a.2) (inst a))
    (g := fun q : ((Code × Code) × ℕ) × Cert => (q.1.1, q.2)) hP
    (Primrec.pair (Primrec.fst.comp Primrec.fst) Primrec.snd)

theorem pr_cbF (inst : DInst)
    (hP : Primrec (fun a : (Code × Code) × Cert => @decide (chk a.1 a.2) (inst a))) :
    Primrec₂ (cbF inst) :=
  Primrec.option_casesOn (o := fun a : (Code × Code) × ℕ => Encodable.decode (α := Cert) a.2)
    (f := fun _ => false) (g := fun a k => @decide (chk a.1 k) (inst (a.1, k)))
    (Primrec.decode.comp Primrec.snd) (Primrec.const false) (pr_cbF1 inst hP)

theorem pr_tgF1 : Primrec (fun q : ℕ × Cert => decide (q.2.1 = 0)) :=
  (Primrec.eq.comp (Primrec.fst.comp Primrec.snd) (Primrec.const 0)).decide

theorem pr_tgF : Primrec tgF :=
  Primrec.option_casesOn (o := fun m : ℕ => Encodable.decode (α := Cert) m)
    (f := fun _ => false) (g := fun _ k => decide (k.1 = 0))
    Primrec.decode (Primrec.const false) pr_tgF1

theorem cbF_tot (inst : DInst) (tot : ∀ x : Code × Code, ∃ k : Cert, chk x k) (x : Code × Code) :
    ∃ m, cbF inst x m = true := by
  obtain ⟨k, hk⟩ := tot x
  refine ⟨Encodable.encode k, ?_⟩
  unfold cbF
  rw [Encodable.encodek]
  exact @decide_eq_true _ (inst (x, k)) hk

theorem cbF_spec (inst : DInst) (x : Code × Code) (m : ℕ) (h : cbF inst x m = true) :
    ∃ k : Cert, chk x k ∧ tgF m = decide (k.1 = 0) := by
  unfold cbF at h
  unfold tgF
  cases hd : Encodable.decode (α := Cert) m with
  | none => rw [hd] at h; exact absurd h (by simp)
  | some k =>
    rw [hd] at h
    exact ⟨k, @of_decide_eq_true _ (inst (x, k)) h, rfl⟩

theorem comp_search (inst : DInst)
    (hP : Primrec (fun a : (Code × Code) × Cert => @decide (chk a.1 a.2) (inst a)))
    (htot : ∀ x : Code × Code, ∃ m, cbF inst x m = true) :
    Computable (fun x : Code × Code => tgF (Nat.find (htot x))) := by
  have h1 : Partrec (fun x : Code × Code => Nat.rfind (cbF inst x : ℕ →. Bool)) :=
    Partrec.rfind (pr_cbF inst hP).to_comp.partrec₂
  have h2 : Partrec (fun x : Code × Code =>
      (Nat.rfind (cbF inst x : ℕ →. Bool)).map tgF) :=
    h1.map ((pr_tgF.to_comp.comp Computable.snd).to₂)
  refine h2.of_eq fun x => ?_
  have : Nat.find (htot x) ∈ Nat.rfind (cbF inst x : ℕ →. Bool) := by
    rw [Nat.mem_rfind]
    refine ⟨by simpa using Nat.find_spec (htot x), fun {m} hm => ?_⟩
    have := Nat.find_min (htot x) hm
    simpa using this
  rw [Part.eq_some_iff.2 this]
  simp

theorem main_aux
    (tot : ∀ x : Code × Code, ∃ k : Cert, chk x k)
    (snd : ∀ Ψ Ψ₁ : Code, IsRootDatum Ψ → IsRootDatum Ψ₁ →
      ∀ k : Cert, chk (Ψ, Ψ₁) k → (k.1 = 0 ↔ Iso Ψ Ψ₁)) :
    ∃ d : Code × Code → Bool, Computable d ∧
      ∀ Ψ Ψ₁ : Code, IsRootDatum Ψ → IsRootDatum Ψ₁ → (d (Ψ, Ψ₁) = true ↔ Iso Ψ Ψ₁) := by
  obtain ⟨inst, hP⟩ := pr_chk
  refine ⟨fun x => tgF (Nat.find (cbF_tot inst tot x)), comp_search inst hP _, ?_⟩
  intro Ψ Ψ₁ h h₁
  obtain ⟨k, hk, hk2⟩ := cbF_spec inst (Ψ, Ψ₁) _ (Nat.find_spec (cbF_tot inst tot (Ψ, Ψ₁)))
  show tgF _ = true ↔ _
  rw [hk2, decide_eq_true_iff]
  exact snd Ψ Ψ₁ h h₁ k hk

end RD

namespace RD

-- ### Semantics of lists as integer vectors

abbrev V (n : ℕ) := Fin n → ℤ

def vecOf (n : ℕ) (l : List ℤ) : V n := fun t => l.getD t 0

def setOf (n : ℕ) (L : LL) : Set (V n) := {v | ∃ l ∈ L, l.length = n ∧ vecOf n l = v}

def validL (n : ℕ) (L : LL) : Prop := ∀ l ∈ L, l.length = n

theorem nrm_valid (n : ℕ) (L : LL) : validL n (nrm n L) := by
  intro l hl
  simpa [nrm] using (List.mem_filter.1 hl).2

theorem vecs_eq (n : ℕ) (L : LL) : vecs n L = setOf n (nrm n L) := by
  ext v
  simp only [vecs, setOf, Set.mem_ofPred_eq, nrm, List.mem_filter, decide_eq_true_eq]
  constructor
  · rintro ⟨l, hl, hn, h⟩
    refine ⟨l, ⟨hl, hn⟩, hn, ?_⟩
    funext t
    have := h t
    simp [vecOf, List.getD_eq_getElem?_getD, this]
  · rintro ⟨l, ⟨hl, hn⟩, -, h⟩
    refine ⟨l, hl, hn, fun i => ?_⟩
    subst h
    have hi : (i : ℕ) < l.length := by rw [hn]; exact i.2
    simp [vecOf, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]

theorem vecOf_inj {n : ℕ} {l l' : List ℤ} (h : l.length = n) (h' : l'.length = n)
    (e : vecOf n l = vecOf n l') : l = l' := by
  apply List.ext_getElem (by rw [h, h'])
  intro i h1 h2
  have := congrFun e ⟨i, by rw [← h]; exact h1⟩
  simpa [vecOf, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1,
    List.getElem?_eq_getElem h2] using this

theorem vecOf_ofFn {n : ℕ} (v : V n) : vecOf n (List.ofFn v) = v := by
  funext t
  simp [vecOf, List.getD_eq_getElem?_getD]

theorem mem_setOf_iff {n : ℕ} {L : LL} (v : V n) : v ∈ setOf n L ↔ List.ofFn v ∈ L := by
  constructor
  · rintro ⟨l, hl, hlen, rfl⟩
    have : List.ofFn (vecOf n l) = l :=
      vecOf_inj (by simp) hlen (vecOf_ofFn _)
    rwa [this]
  · intro h
    exact ⟨_, h, by simp, vecOf_ofFn v⟩

-- ### Generators acting on vectors

def gz {n : ℕ} (v : V n) (j : ℕ) : ℤ := if h : j < n then v ⟨j, h⟩ else 0

def opF (n : ℕ) (g : Gen) (v : V n) : V n := fun t =>
  if (t : ℕ) = g.1 then
    (if g.2.2 = 2 then - v t else if g.1 = g.2.1 then v t
     else if g.2.2 = 0 then v t + gz v g.2.1 else if g.2.2 = 1 then v t - gz v g.2.1 else v t)
  else v t

def invG (g : Gen) : Gen :=
  if g.2.2 = 0 then (g.1, g.2.1, 1) else if g.2.2 = 1 then (g.1, g.2.1, 0) else g

theorem gz_vecOf {n : ℕ} {l : List ℤ} (h : l.length = n) (j : ℕ) :
    gz (vecOf n l) j = l.getD j 0 := by
  unfold gz vecOf
  split_ifs with hj
  · rfl
  · simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega : l.length ≤ j)]

theorem gz_val {n : ℕ} (v : V n) (t : Fin n) : gz v (t : ℕ) = v t := by
  unfold gz
  simp

theorem getD_set (l : List ℤ) (i t : ℕ) (x : ℤ) (ht : t < l.length) :
    (l.set i x).getD t 0 = if t = i then x else l.getD t 0 := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_set]
  by_cases h : i = t
  · subst h; simp [ht]
  · simp [h, Ne.symm h]

theorem opL_length (g : Gen) (l : List ℤ) : (opL g l).length = l.length := by
  unfold opL
  split_ifs <;> simp

theorem vecOf_opL {n : ℕ} (g : Gen) {l : List ℤ} (h : l.length = n) :
    vecOf n (opL g l) = opF n g (vecOf n l) := by
  funext t
  have ht : (t : ℕ) < l.length := by rw [h]; exact t.2
  show (opL g l).getD t 0 = opF n g (vecOf n l) t
  unfold opL opF
  simp only [gz_vecOf h]
  split_ifs <;> simp only [getD_set _ _ _ _ ht, vecOf] <;> simp_all

theorem gz_add {n : ℕ} (v w : V n) (j : ℕ) : gz (v + w) j = gz v j + gz w j := by
  unfold gz
  split_ifs <;> simp

theorem gz_smul {n : ℕ} (c : ℤ) (v : V n) (j : ℕ) : gz (c • v) j = c * gz v j := by
  unfold gz
  split_ifs <;> simp

theorem opF_add (n : ℕ) (g : Gen) (v w : V n) : opF n g (v + w) = opF n g v + opF n g w := by
  funext t
  simp only [opF, gz_add, Pi.add_apply]
  split_ifs <;> ring

theorem opF_smul (n : ℕ) (g : Gen) (c : ℤ) (v : V n) : opF n g (c • v) = c • opF n g v := by
  funext t
  simp only [opF, gz_smul, Pi.smul_apply, smul_eq_mul]
  split_ifs <;> ring

theorem gz_opF {n : ℕ} (g : Gen) (v : V n) (j : ℕ) (hj : j ≠ g.1) :
    gz (opF n g v) j = gz v j := by
  unfold gz
  split_ifs with h
  · simp only [opF]
    rw [if_neg]
    exact hj
  · rfl

theorem invG_invG (g : Gen) : invG (invG g) = g := by
  obtain ⟨i, j, b⟩ := g
  unfold invG
  simp only
  split_ifs <;> simp_all

theorem opF_inv (n : ℕ) (g : Gen) (v : V n) : opF n (invG g) (opF n g v) = v := by
  obtain ⟨i, j, b⟩ := g
  funext t
  by_cases hij : i = j
  · subst hij
    unfold invG opF
    simp only
    split_ifs <;> simp_all
  · have hz : ∀ b', gz (opF n (i, j, b') v) j = gz v j :=
      fun b' => gz_opF _ _ _ (fun h => hij h.symm)
    unfold invG
    simp only
    split_ifs with h0 h1
    · subst h0
      have := hz 0
      simp only [opF] at this ⊢
      rw [this]
      split_ifs <;> simp_all
    · subst h1
      have := hz 1
      simp only [opF] at this ⊢
      rw [this]
      split_ifs <;> simp_all
    · simp only [opF]
      split_ifs <;> simp_all

def opE (n : ℕ) (g : Gen) : V n ≃ₗ[ℤ] V n where
  toFun := opF n g
  invFun := opF n (invG g)
  map_add' := opF_add n g
  map_smul' := fun c v => by simpa using opF_smul n g c v
  left_inv := opF_inv n g
  right_inv := fun v => by
    have := opF_inv n (invG g) v
    rwa [invG_invG] at this

theorem opE_apply (n : ℕ) (g : Gen) (v : V n) : opE n g v = opF n g v := rfl

def wE (n : ℕ) : List Gen → (V n ≃ₗ[ℤ] V n)
  | [] => LinearEquiv.refl ℤ (V n)
  | g :: w => (opE n g).trans (wE n w)

theorem wE_nil (n : ℕ) (v : V n) : wE n [] v = v := rfl

theorem wE_cons (n : ℕ) (g : Gen) (w : List Gen) (v : V n) :
    wE n (g :: w) v = wE n w (opF n g v) := rfl

theorem wE_append (n : ℕ) (w w' : List Gen) (v : V n) :
    wE n (w ++ w') v = wE n w' (wE n w v) := by
  induction w generalizing v with
  | nil => rfl
  | cons g w ih => simp only [List.cons_append, wE_cons, ih]

def invW (w : List Gen) : List Gen := (w.map invG).reverse

theorem wE_inv_left (n : ℕ) (w : List Gen) (v : V n) : wE n (invW w) (wE n w v) = v := by
  induction w generalizing v with
  | nil => rfl
  | cons g w ih =>
    simp only [invW, List.map_cons, List.reverse_cons, wE_append, wE_cons, wE_nil]
    have := ih (opF n g v)
    simp only [invW] at this
    rw [this, opF_inv]

theorem wE_inv_right (n : ℕ) (w : List Gen) (v : V n) : wE n w (wE n (invW w) v) = v := by
  induction w generalizing v with
  | nil => rfl
  | cons g w ih =>
    simp only [invW, List.map_cons, List.reverse_cons, wE_append, wE_cons, wE_nil]
    have h1 : opF n g (opF n (invG g) (wE n (w.map invG).reverse v)) =
        wE n (w.map invG).reverse v := by
      have := opF_inv n (invG g) (wE n (w.map invG).reverse v)
      rwa [invG_invG] at this
    rw [h1]
    exact ih v

theorem wE_symm (n : ℕ) (w : List Gen) : (wE n w).symm = wE n (invW w) := by
  ext v : 1
  rw [LinearEquiv.symm_apply_eq, wE_inv_right]

-- ### Dot product is preserved by a generator and its dual

theorem sum_ite_gz {n : ℕ} (f : V n) (i : ℕ) (c : ℤ) :
    ∑ t : Fin n, (if (t : ℕ) = i then c * f t else 0) = c * gz f i := by
  unfold gz
  split_ifs with h
  · rw [Finset.sum_eq_single (⟨i, h⟩ : Fin n)]
    · simp
    · intro t _ ht
      rw [if_neg]
      intro h'
      exact ht (Fin.ext h')
    · simp
  · rw [Finset.sum_eq_zero]
    · simp
    · intro t _
      rw [if_neg]
      have := t.2
      omega

theorem opF_add_apply {n : ℕ} {i j : ℕ} (hij : i ≠ j) (v : V n) (t : Fin n) :
    opF n (i, j, 0) v t = v t + (if (t : ℕ) = i then gz v j else 0) := by
  simp only [opF]
  split_ifs <;> simp_all

theorem opF_sub_apply {n : ℕ} {i j : ℕ} (hij : i ≠ j) (v : V n) (t : Fin n) :
    opF n (i, j, 1) v t = v t - (if (t : ℕ) = i then gz v j else 0) := by
  simp only [opF]
  split_ifs <;> simp_all

theorem opF_flip_apply {n : ℕ} (i j : ℕ) (v : V n) (t : Fin n) :
    opF n (i, j, 2) v t = if (t : ℕ) = i then - v t else v t := by
  simp only [opF]
  split_ifs <;> simp_all

theorem opF_dot (n : ℕ) (g : Gen) (v u : V n) :
    opF n g v ⬝ᵥ opF n (dualG g) u = v ⬝ᵥ u := by
  obtain ⟨i, j, b⟩ := g
  unfold dotProduct
  by_cases hb2 : b = 2
  · subst hb2
    apply Finset.sum_congr rfl
    intro t _
    have hd : dualG (i, j, 2) = (i, j, 2) := by simp [dualG]
    rw [hd, opF_flip_apply, opF_flip_apply]
    split_ifs <;> ring
  by_cases hij : i = j
  · subst hij
    apply Finset.sum_congr rfl
    intro t _
    simp only [opF, dualG]
    split_ifs <;> simp_all
  have hji : j ≠ i := fun h => hij h.symm
  by_cases hb0 : b = 0
  · subst hb0
    have hd : dualG (i, j, 0) = (j, i, 1) := by simp [dualG]
    have key : ∀ t : Fin n, opF n (i, j, 0) v t * opF n (dualG (i, j, 0)) u t =
        v t * u t + (if (t : ℕ) = i then gz v j * u t else 0)
          - (if (t : ℕ) = j then gz u i * v t else 0) := by
      intro t
      rw [hd, opF_add_apply hij, opF_sub_apply hji]
      split_ifs <;> first | omega | ring
    rw [Finset.sum_congr rfl (fun t _ => key t), Finset.sum_sub_distrib, Finset.sum_add_distrib,
      sum_ite_gz, sum_ite_gz]
    ring
  by_cases hb1 : b = 1
  · subst hb1
    have hd : dualG (i, j, 1) = (j, i, 0) := by simp [dualG]
    have key : ∀ t : Fin n, opF n (i, j, 1) v t * opF n (dualG (i, j, 1)) u t =
        v t * u t - (if (t : ℕ) = i then gz v j * u t else 0)
          + (if (t : ℕ) = j then gz u i * v t else 0) := by
      intro t
      rw [hd, opF_sub_apply hij, opF_add_apply hji]
      split_ifs <;> first | omega | ring
    rw [Finset.sum_congr rfl (fun t _ => key t), Finset.sum_add_distrib, Finset.sum_sub_distrib,
      sum_ite_gz, sum_ite_gz]
    ring
  · apply Finset.sum_congr rfl
    intro t _
    simp only [opF, dualG]
    split_ifs <;> simp_all

theorem wE_dot (n : ℕ) (w : List Gen) (v u : V n) :
    wE n w v ⬝ᵥ wE n (w.map dualG) u = v ⬝ᵥ u := by
  induction w generalizing v u with
  | nil => rfl
  | cons g w ih => rw [List.map_cons, wE_cons, wE_cons, ih, opF_dot]

-- ### Semantics of the list-level action

theorem validL_map (n : ℕ) (g : Gen) {L : LL} (hL : validL n L) : validL n (L.map (opL g)) := by
  intro l hl
  obtain ⟨l0, h0, rfl⟩ := List.mem_map.1 hl
  rw [opL_length]
  exact hL l0 h0

theorem setOf_map_opL {n : ℕ} (g : Gen) {L : LL} (hL : validL n L) :
    setOf n (L.map (opL g)) = opE n g '' setOf n L := by
  ext v
  simp only [setOf, Set.mem_ofPred_eq, List.mem_map, Set.mem_image]
  constructor
  · rintro ⟨_, ⟨l, hl, rfl⟩, -, rfl⟩
    exact ⟨vecOf n l, ⟨l, hl, hL l hl, rfl⟩, (vecOf_opL g (hL l hl)).symm⟩
  · rintro ⟨_, ⟨l, hl, hlen, rfl⟩, rfl⟩
    exact ⟨opL g l, ⟨l, hl, rfl⟩, by rw [opL_length]; exact hlen, vecOf_opL g hlen⟩

def validC (n : ℕ) (c : Cfg) : Prop := validL n c.1 ∧ validL n c.2

theorem appG_valid {n : ℕ} (g : Gen) {c : Cfg} (hc : validC n c) : validC n (appG g c) :=
  ⟨validL_map n g hc.1, validL_map n (dualG g) hc.2⟩

theorem appW_cons (g : Gen) (w : List Gen) (c : Cfg) : appW (g :: w) c = appW w (appG g c) := rfl

theorem appW_append (w w' : List Gen) (c : Cfg) : appW (w ++ w') c = appW w' (appW w c) := by
  simp [appW, List.foldl_append]

theorem appW_valid {n : ℕ} (w : List Gen) {c : Cfg} (hc : validC n c) : validC n (appW w c) := by
  induction w generalizing c with
  | nil => exact hc
  | cons g w ih => exact ih (appG_valid g hc)

theorem appW_sem {n : ℕ} (w : List Gen) {c : Cfg} (hc : validC n c) :
    setOf n (appW w c).1 = wE n w '' setOf n c.1 ∧
    setOf n (appW w c).2 = wE n (w.map dualG) '' setOf n c.2 := by
  induction w generalizing c with
  | nil =>
    have e : ∀ S : Set (V n), (LinearEquiv.refl ℤ (V n)) '' S = S := fun S => by
      ext v; simp
    exact ⟨(e _).symm, (e _).symm⟩
  | cons g w ih =>
    obtain ⟨h1, h2⟩ := ih (appG_valid g hc)
    rw [appW_cons, h1, h2]
    constructor
    · show wE n w '' setOf n (c.1.map (opL g)) = _
      rw [setOf_map_opL g hc.1, Set.image_image]
      rfl
    · show wE n (w.map dualG) '' setOf n (c.2.map (opL (dualG g))) = _
      rw [setOf_map_opL (dualG g) hc.2, Set.image_image]
      rfl

-- ### Congruences

def cgV {n : ℕ} (N : ℕ) (v v' : V n) : Prop := ∀ t, (N : ℤ) ∣ v t - v' t

def subS {n : ℕ} (N : ℕ) (A A' : Set (V n)) : Prop := ∀ a ∈ A, ∃ a' ∈ A', cgV N a a'

theorem cgV_refl {n : ℕ} (N : ℕ) (v : V n) : cgV N v v := fun t => by simp

theorem cgV_symm {n N : ℕ} {v v' : V n} (h : cgV N v v') : cgV N v' v := fun t => by
  have := h t
  rw [← neg_sub]
  exact (dvd_neg).2 this

theorem cgV_trans {n N : ℕ} {v v' v'' : V n} (h : cgV N v v') (h' : cgV N v' v'') :
    cgV N v v'' := fun t => by
  have := dvd_add (h t) (h' t)
  simpa using this

theorem cgV_zero {n : ℕ} {v v' : V n} (h : cgV 0 v v') : v = v' := by
  funext t
  have := h t
  simpa [sub_eq_zero] using this

theorem cgV_map {n N : ℕ} (φ : V n →ₗ[ℤ] V n) {v v' : V n} (h : cgV N v v') :
    cgV N (φ v) (φ v') := by
  have hz : ∃ z : V n, v - v' = (N : ℤ) • z := by
    choose z hz using h
    exact ⟨z, by funext t; simp [hz t]⟩
  obtain ⟨z, hz⟩ := hz
  intro t
  have : φ v - φ v' = (N : ℤ) • φ z := by rw [← map_sub, hz, map_smul]
  have := congrFun this t
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at this
  rw [this]
  exact dvd_mul_right _ _

theorem congL_iff {n N : ℕ} {l l' : List ℤ} (h : l.length = n) (h' : l'.length = n) :
    congL n N l l' ↔ cgV N (vecOf n l) (vecOf n l') := by
  unfold congL cgV vecOf
  simp only [h, h', true_and, List.mem_range]
  constructor
  · intro H t
    exact Int.natCast_dvd.2 (H t t.2)
  · intro H t ht
    exact Int.natCast_dvd.1 (H ⟨t, ht⟩)

theorem subL_sem {n N : ℕ} {L L' : LL} (h : subL n N L L') :
    subS N (setOf n L) (setOf n L') := by
  rintro a ⟨l, hl, hlen, rfl⟩
  obtain ⟨l', hl', hc⟩ := h l hl
  exact ⟨vecOf n l', ⟨l', hl', hc.2.1, rfl⟩, (congL_iff hlen hc.2.1).1 hc⟩

theorem subL_of_sem {n N : ℕ} {L L' : LL} (hL : validL n L)
    (h : subS N (setOf n L) (setOf n L')) : subL n N L L' := by
  intro l hl
  obtain ⟨a', ⟨l', hl', hlen', rfl⟩, hc⟩ := h (vecOf n l) ⟨l, hl, hL l hl, rfl⟩
  exact ⟨l', hl', (congL_iff (hL l hl) hlen').2 hc⟩

theorem subS_refl {n : ℕ} (N : ℕ) (A : Set (V n)) : subS N A A :=
  fun a ha => ⟨a, ha, cgV_refl N a⟩

theorem subS_trans {n N : ℕ} {A A' A'' : Set (V n)} (h : subS N A A') (h' : subS N A' A'') :
    subS N A A'' := by
  intro a ha
  obtain ⟨a', ha', h1⟩ := h a ha
  obtain ⟨a'', ha'', h2⟩ := h' a' ha'
  exact ⟨a'', ha'', cgV_trans h1 h2⟩

theorem subS_zero {n : ℕ} {A A' : Set (V n)} (h : subS 0 A A') : A ⊆ A' := by
  intro a ha
  obtain ⟨a', ha', h1⟩ := h a ha
  rwa [cgV_zero h1]

theorem subS_image {n N : ℕ} (φ : V n →ₗ[ℤ] V n) {A A' : Set (V n)} (h : subS N A A') :
    subS N (φ '' A) (φ '' A') := by
  rintro _ ⟨a, ha, rfl⟩
  obtain ⟨a', ha', h1⟩ := h a ha
  exact ⟨φ a', ⟨a', ha', rfl⟩, cgV_map φ h1⟩

/-- semantic equivalence of configurations modulo `N` -/
def eqvS {n : ℕ} (N : ℕ) (A B A' B' : Set (V n)) : Prop :=
  (subS N A A' ∧ subS N A' A) ∧ (subS N B B' ∧ subS N B' B)

theorem eqvC_sem {n N : ℕ} {c c' : Cfg} (h : eqvC n N c c') :
    eqvS N (setOf n c.1) (setOf n c.2) (setOf n c'.1) (setOf n c'.2) :=
  ⟨⟨subL_sem h.1.1, subL_sem h.1.2⟩, ⟨subL_sem h.2.1, subL_sem h.2.2⟩⟩

theorem eqvC_of_sem {n N : ℕ} {c c' : Cfg} (hc : validC n c) (hc' : validC n c')
    (h : eqvS N (setOf n c.1) (setOf n c.2) (setOf n c'.1) (setOf n c'.2)) : eqvC n N c c' :=
  ⟨⟨subL_of_sem hc.1 h.1.1, subL_of_sem hc'.1 h.1.2⟩,
    ⟨subL_of_sem hc.2 h.2.1, subL_of_sem hc'.2 h.2.2⟩⟩

theorem eqvC_valid {n N : ℕ} {c c' : Cfg} (h : eqvC n N c c') : validC n c ∧ validC n c' := by
  refine ⟨⟨fun l hl => ?_, fun l hl => ?_⟩, ⟨fun l hl => ?_, fun l hl => ?_⟩⟩
  · obtain ⟨_, _, hc⟩ := h.1.1 l hl; exact hc.1
  · obtain ⟨_, _, hc⟩ := h.2.1 l hl; exact hc.1
  · obtain ⟨_, _, hc⟩ := h.1.2 l hl; exact hc.1
  · obtain ⟨_, _, hc⟩ := h.2.2 l hl; exact hc.1

end RD

namespace RD

-- ### Euclidean reduction by generator words

def Er (n r : ℕ) : Set (V n) := {x | ∀ t : Fin n, (t : ℕ) < r → x t = 0}

abbrev ei {n : ℕ} (s : Fin n) : V n := Pi.single s 1

theorem opF_fix {n : ℕ} (g : Gen) (x : V n) (hb : g.2.2 < 2) (hz : gz x g.2.1 = 0) :
    opF n g x = x := by
  funext t
  simp only [opF, hz]
  split_ifs <;> omega

theorem wE_fix {n : ℕ} (w : List Gen) (x : V n)
    (h : ∀ g ∈ w, g.2.2 < 2 ∧ gz x g.2.1 = 0) : wE n w x = x := by
  induction w with
  | nil => rfl
  | cons g w ih =>
    rw [wE_cons, opF_fix g x (h g (List.mem_cons_self)).1 (h g (List.mem_cons_self)).2]
    exact ih (fun g' hg' => h g' (List.mem_cons_of_mem _ hg'))

theorem invG_fst (g : Gen) : (invG g).1 = g.1 := by
  unfold invG; split_ifs <;> rfl

theorem invG_snd (g : Gen) : (invG g).2.1 = g.2.1 := by
  unfold invG; split_ifs <;> rfl

theorem invG_lt2 (g : Gen) (h : g.2.2 < 2) : (invG g).2.2 < 2 := by
  unfold invG; split_ifs <;> simp_all

theorem invG_lt3 (g : Gen) (h : g.2.2 < 3) : (invG g).2.2 < 3 := by
  unfold invG; split_ifs <;> simp_all

theorem invG_eq2 (g : Gen) (h : g.2.2 = 2) : (invG g).2.2 = 2 := by
  unfold invG; split_ifs <;> simp_all

theorem mem_invW {w : List Gen} {g : Gen} (h : g ∈ invW w) : ∃ g' ∈ w, g = invG g' := by
  unfold invW at h
  rw [List.mem_reverse, List.mem_map] at h
  obtain ⟨g', h1, h2⟩ := h
  exact ⟨g', h1, h2.symm⟩

theorem euclid {n : ℕ} (I : Finset (Fin n)) (j : Fin n) (hj : j ∈ I) :
    ∀ (m : ℕ) (v : V n), (∑ t ∈ I, (v t).natAbs) = m →
    ∃ w : List Gen,
      (∀ g ∈ w, ∃ i i' : Fin n, i ∈ I ∧ i' ∈ I ∧ i ≠ i' ∧ g.1 = (i : ℕ) ∧ g.2.1 = (i' : ℕ) ∧
        g.2.2 < 2) ∧
      (∀ t ∈ I, t ≠ j → wE n w v t = 0) := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro v hm
    by_cases hc : ∃ i ∈ I, ∃ i' ∈ I, i ≠ i' ∧ v i ≠ 0 ∧ v i' ≠ 0 ∧ (v i').natAbs ≤ (v i).natAbs
    · obtain ⟨i, hi, i', hi', hne, h1, h2, hle⟩ := hc
      have hne' : (i : ℕ) ≠ (i' : ℕ) := fun h => hne (Fin.ext h)
      obtain ⟨b, hb2, hdec⟩ : ∃ b < 2,
          (v i + (if b = 0 then v i' else - v i')).natAbs < (v i).natAbs := by
        rcases lt_or_gt_of_ne h1 with ha | ha <;> rcases lt_or_gt_of_ne h2 with hb | hb
        · exact ⟨1, by norm_num, by simp only [one_ne_zero, if_false]; omega⟩
        · exact ⟨0, by norm_num, by simp only [if_true]; omega⟩
        · exact ⟨0, by norm_num, by simp only [if_true]; omega⟩
        · exact ⟨1, by norm_num, by simp only [one_ne_zero, if_false]; omega⟩
      have hv' : ∀ t, opF n ((i : ℕ), (i' : ℕ), b) v t =
          if t = i then v i + (if b = 0 then v i' else - v i') else v t := by
        intro t
        have hb : b = 0 ∨ b = 1 := by omega
        rcases hb with rfl | rfl
        · rw [opF_add_apply hne', gz_val]
          by_cases ht : t = i
          · subst ht; simp
          · have : (t : ℕ) ≠ (i : ℕ) := fun h => ht (Fin.ext h)
            simp [ht, this]
        · rw [opF_sub_apply hne', gz_val]
          by_cases ht : t = i
          · subst ht; simp; ring
          · have : (t : ℕ) ≠ (i : ℕ) := fun h => ht (Fin.ext h)
            simp [ht, this]
      have hlt : ∑ t ∈ I, (opF n ((i : ℕ), (i' : ℕ), b) v t).natAbs < m := by
        rw [← hm]
        apply Finset.sum_lt_sum
        · intro t _
          rw [hv']
          by_cases ht : t = i
          · rw [if_pos ht, ht]; exact hdec.le
          · rw [if_neg ht]
        · exact ⟨i, hi, by rw [hv', if_pos rfl]; exact hdec⟩
      obtain ⟨w, hw1, hw2⟩ := ih _ hlt (opF n ((i : ℕ), (i' : ℕ), b) v) rfl
      refine ⟨((i : ℕ), (i' : ℕ), b) :: w, ?_, hw2⟩
      intro g' hg'
      rcases List.mem_cons.1 hg' with rfl | h
      · exact ⟨i, i', hi, hi', hne, rfl, rfl, hb2⟩
      · exact hw1 g' h
    · push Not at hc
      by_cases hall : ∀ t ∈ I, t ≠ j → v t = 0
      · exact ⟨[], by simp, hall⟩
      · push Not at hall
        obtain ⟨t₀, ht₀, hne, hnz⟩ := hall
        have hj0 : v j = 0 := by
          by_contra hjn
          rcases le_total (v t₀).natAbs (v j).natAbs with h | h
          · exact absurd h (not_le.2 (hc j hj t₀ ht₀ (Ne.symm hne) hjn hnz))
          · exact absurd h (not_le.2 (hc t₀ ht₀ j hj hne hnz hjn))
        have hothers : ∀ t ∈ I, t ≠ t₀ → v t = 0 := by
          intro t ht hne'
          by_contra htn
          rcases le_total (v t₀).natAbs (v t).natAbs with h | h
          · exact absurd h (not_le.2 (hc t ht t₀ ht₀ hne' htn hnz))
          · exact absurd h (not_le.2 (hc t₀ ht₀ t ht (Ne.symm hne') hnz htn))
        have hn1 : (j : ℕ) ≠ (t₀ : ℕ) := fun h => hne (Fin.ext h).symm
        refine ⟨[((j : ℕ), (t₀ : ℕ), 0), ((t₀ : ℕ), (j : ℕ), 1)], ?_, ?_⟩
        · intro g hg
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
          rcases hg with rfl | rfl
          · exact ⟨j, t₀, hj, ht₀, Ne.symm hne, rfl, rfl, by norm_num⟩
          · exact ⟨t₀, j, ht₀, hj, hne, rfl, rfl, by norm_num⟩
        · intro t ht htj
          show opF n ((t₀ : ℕ), (j : ℕ), 1) (opF n ((j : ℕ), (t₀ : ℕ), 0) v) t = 0
          rw [opF_sub_apply (Ne.symm hn1), gz_val, opF_add_apply hn1, opF_add_apply hn1, gz_val]
          have htj' : (t : ℕ) ≠ (j : ℕ) := fun h => htj (Fin.ext h)
          by_cases htt : t = t₀
          · subst htt; simp [hj0, htj']
          · have : (t : ℕ) ≠ (t₀ : ℕ) := fun h => htt (Fin.ext h)
            simp [this, htj', hothers t ht htt]

theorem clear_one {n : ℕ} (j t₀ : Fin n) (hne : t₀ ≠ j) :
    ∀ (m : ℕ) (v : V n), v j = 1 → (v t₀).natAbs = m →
    ∃ w : List Gen, (∀ g ∈ w, g.1 = (t₀ : ℕ) ∧ g.2.1 = (j : ℕ) ∧ g.2.2 < 2) ∧
      wE n w v t₀ = 0 ∧ ∀ t, t ≠ t₀ → wE n w v t = v t := by
  intro m
  induction m with
  | zero =>
    intro v _ h
    exact ⟨[], by simp, Int.natAbs_eq_zero.1 h, fun t _ => rfl⟩
  | succ m ih =>
    intro v hj h
    have hne' : (t₀ : ℕ) ≠ (j : ℕ) := fun h => hne (Fin.ext h)
    obtain ⟨b, hb, hdec⟩ : ∃ b < 2, (v t₀ + (if b = 0 then 1 else -1)).natAbs = m := by
      rcases lt_or_gt_of_ne (show v t₀ ≠ 0 by intro h0; rw [h0] at h; simp at h) with h' | h'
      · exact ⟨0, by norm_num, by simp only [if_true]; omega⟩
      · exact ⟨1, by norm_num, by simp only [one_ne_zero, if_false]; omega⟩
    have hv' : ∀ t, opF n ((t₀ : ℕ), (j : ℕ), b) v t =
        if t = t₀ then v t₀ + (if b = 0 then 1 else -1) else v t := by
      intro t
      have hb' : b = 0 ∨ b = 1 := by omega
      rcases hb' with rfl | rfl
      · rw [opF_add_apply hne', gz_val, hj]
        by_cases ht : t = t₀
        · subst ht; simp
        · have : (t : ℕ) ≠ (t₀ : ℕ) := fun h => ht (Fin.ext h)
          simp [ht, this]
      · rw [opF_sub_apply hne', gz_val, hj]
        by_cases ht : t = t₀
        · subst ht; simp; ring
        · have : (t : ℕ) ≠ (t₀ : ℕ) := fun h => ht (Fin.ext h)
          simp [ht, this]
    obtain ⟨w, hw1, hw2, hw3⟩ := ih (opF n ((t₀ : ℕ), (j : ℕ), b) v)
      (by rw [hv', if_neg (Ne.symm hne)]; exact hj) (by rw [hv', if_pos rfl]; exact hdec)
    refine ⟨((t₀ : ℕ), (j : ℕ), b) :: w, ?_, hw2, fun t ht => ?_⟩
    · intro g hg
      rcases List.mem_cons.1 hg with rfl | h
      · exact ⟨rfl, rfl, hb⟩
      · exact hw1 g h
    · rw [wE_cons, hw3 t ht, hv', if_neg ht]

theorem clear_all {n : ℕ} (j : Fin n) : ∀ S : Finset (Fin n), j ∉ S →
    ∀ v : V n, v j = 1 →
    ∃ w : List Gen, (∀ g ∈ w, ∃ t ∈ S, g.1 = (t : ℕ) ∧ g.2.1 = (j : ℕ) ∧ g.2.2 < 2) ∧
      (∀ t ∈ S, wE n w v t = 0) ∧ ∀ t, t ∉ S → wE n w v t = v t := by
  intro S
  induction S using Finset.induction_on with
  | empty =>
    intro _ v _
    exact ⟨[], by simp, by simp, fun t _ => rfl⟩
  | insert t₀ S ht₀ ih =>
    intro hS v hv
    have hjS : j ∉ S := fun h => hS (Finset.mem_insert_of_mem h)
    have hne : t₀ ≠ j := fun h => hS (h ▸ Finset.mem_insert_self _ _)
    obtain ⟨w1, a1, b1, c1⟩ := ih hjS v hv
    have hj1 : wE n w1 v j = 1 := by rw [c1 j hjS]; exact hv
    obtain ⟨w2, a2, b2, c2⟩ := clear_one j t₀ hne _ (wE n w1 v) hj1 rfl
    refine ⟨w1 ++ w2, ?_, ?_, ?_⟩
    · intro g hg
      rcases List.mem_append.1 hg with h | h
      · obtain ⟨t, ht, h3⟩ := a1 g h
        exact ⟨t, Finset.mem_insert_of_mem ht, h3⟩
      · exact ⟨t₀, Finset.mem_insert_self _ _, a2 g h⟩
    · intro t ht
      rw [wE_append]
      rcases Finset.mem_insert.1 ht with rfl | h
      · exact b2
      · rw [c2 t (fun e => ht₀ (e ▸ h)), b1 t h]
    · intro t ht
      rw [wE_append]
      have h1 : t ≠ t₀ := fun e => ht (e ▸ Finset.mem_insert_self _ _)
      have h2 : t ∉ S := fun e => ht (Finset.mem_insert_of_mem e)
      rw [c2 t h1, c1 t h2]

-- ### Allowed generators preserve the bottom coordinate subspace

theorem gz_Er {n r : ℕ} {x : V n} (hx : x ∈ Er n r) {j : ℕ} (hj : j < r) : gz x j = 0 := by
  unfold gz
  split_ifs with h
  · exact hx ⟨j, h⟩ hj
  · rfl

theorem allowed_invG {n r : ℕ} {g : Gen} (h : allowed n r g) : allowed n r (invG g) := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨by rw [invG_fst]; exact h1, by rw [invG_snd]; exact h2, invG_lt3 g h3, ?_⟩
  rw [invG_fst, invG_snd]
  rcases h4 with h | h | h
  · exact Or.inl (invG_eq2 g h)
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr h)

theorem allowed_Er_fwd {n r : ℕ} {g : Gen} (h : allowed n r g) {x : V n} (hx : x ∈ Er n r) :
    opF n g x ∈ Er n r := by
  intro t ht
  obtain ⟨h1, h2, h3, h4⟩ := h
  have hxt := hx t ht
  simp only [opF]
  split_ifs with a b c d e
  · simp [hxt]
  · exact hxt
  · have : gz x g.2.1 = 0 := by
      apply gz_Er hx
      rcases h4 with h | h | h
      · exact absurd h b
      · omega
      · exact h
    simp [hxt, this]
  · have : gz x g.2.1 = 0 := by
      apply gz_Er hx
      rcases h4 with h | h | h
      · exact absurd h b
      · omega
      · exact h
    simp [hxt, this]
  · exact hxt
  · exact hxt

theorem allowed_Er {n r : ℕ} {g : Gen} (h : allowed n r g) (x : V n) :
    opF n g x ∈ Er n r ↔ x ∈ Er n r := by
  constructor
  · intro hx
    have := allowed_Er_fwd (allowed_invG h) hx
    rwa [opF_inv] at this
  · exact allowed_Er_fwd h

theorem wE_Er {n r : ℕ} {w : List Gen} (h : ∀ g ∈ w, allowed n r g) (x : V n) :
    wE n w x ∈ Er n r ↔ x ∈ Er n r := by
  induction w generalizing x with
  | nil => rfl
  | cons g w ih =>
    rw [wE_cons, ih (fun g' hg' => h g' (List.mem_cons_of_mem _ hg')),
      allowed_Er (h g (List.mem_cons_self))]

theorem allowed_invW {n r : ℕ} {w : List Gen} (h : ∀ g ∈ w, allowed n r g) :
    ∀ g ∈ invW w, allowed n r g := by
  intro g hg
  obtain ⟨g', hg', rfl⟩ := mem_invW hg
  exact allowed_invG (h g' hg')

-- ### Generation

theorem fix_of_basis {n j : ℕ} (ψ : V n →ₗ[ℤ] V n)
    (hfix : ∀ s : Fin n, (s : ℕ) < j → ψ (ei s) = ei s) (x : V n)
    (hx : ∀ t : Fin n, j ≤ (t : ℕ) → x t = 0) : ψ x = x := by
  conv_lhs => rw [← Finset.univ_sum_single x]
  conv_rhs => rw [← Finset.univ_sum_single x]
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro s _
  by_cases hs : (s : ℕ) < j
  · have : (Pi.single s (x s) : V n) = x s • ei s := by
      ext t
      simp [ei, Pi.single_apply]
    rw [this, map_smul, hfix s hs]
  · rw [hx s (not_lt.1 hs)]
    simp

theorem gen_step {n r : ℕ} : ∀ j ≤ n, ∀ φ : V n ≃ₗ[ℤ] V n,
    (∀ x, φ x ∈ Er n r ↔ x ∈ Er n r) →
    ∃ w : List Gen, (∀ g ∈ w, allowed n r g) ∧
      ∀ s : Fin n, (s : ℕ) < j → wE n w (φ (ei s)) = ei s := by
  intro j
  induction j with
  | zero =>
    intro _ φ _
    exact ⟨[], by simp, fun s hs => absurd hs (by omega)⟩
  | succ j ih =>
    intro hjn φ hφ
    obtain ⟨w₀, hw₀, hfix₀⟩ := ih (by omega) φ hφ
    have hj : j < n := by omega
    let jj : Fin n := ⟨j, hj⟩
    let I : Finset (Fin n) := Finset.univ.filter (fun t => j ≤ (t : ℕ) ∧ (j < r → (t : ℕ) < r))
    have hjI : jj ∈ I := by simp [I, jj]
    obtain ⟨w₁, hw₁, hz₁⟩ := euclid I jj hjI _ (wE n w₀ (φ (ei jj))) rfl
    have hI : ∀ t : Fin n, t ∈ I ↔ (j ≤ (t : ℕ) ∧ (j < r → (t : ℕ) < r)) := by
      intro t; simp [I]
    -- allowedness of w₁ and that it fixes the earlier basis vectors
    have hw₁a : ∀ g ∈ w₁, allowed n r g := by
      intro g hg
      obtain ⟨i, i', hi, hi', -, e1, e2, hb⟩ := hw₁ g hg
      rw [hI] at hi hi'
      refine ⟨by rw [e1]; exact i.2, by rw [e2]; exact i'.2, by omega, ?_⟩
      rw [e1, e2]
      by_cases hjr : j < r
      · exact Or.inr (Or.inr (hi'.2 hjr))
      · exact Or.inr (Or.inl (by omega))
    have hw₁f : ∀ s : Fin n, (s : ℕ) < j → wE n w₁ (ei s) = ei s := by
      intro s hs
      apply wE_fix
      intro g hg
      obtain ⟨i, i', hi, hi', -, e1, e2, hb⟩ := hw₁ g hg
      rw [hI] at hi'
      refine ⟨hb, ?_⟩
      rw [e2, gz_val]
      have : i' ≠ s := fun h => by rw [h] at hi'; omega
      simp [ei, this]
    -- the combined map
    let W := w₀ ++ w₁
    have hWa : ∀ g ∈ W, allowed n r g := by
      intro g hg
      rcases List.mem_append.1 hg with h | h
      · exact hw₀ g h
      · exact hw₁a g h
    let ψ : V n ≃ₗ[ℤ] V n := φ.trans (wE n W)
    have hψ : ∀ x, ψ x = wE n W (φ x) := fun x => rfl
    have hψE : ∀ x, ψ x ∈ Er n r ↔ x ∈ Er n r := by
      intro x
      rw [hψ, wE_Er hWa, hφ]
    have hψfix : ∀ s : Fin n, (s : ℕ) < j → ψ (ei s) = ei s := by
      intro s hs
      rw [hψ, wE_append, hfix₀ s hs, hw₁f s hs]
    let v' : V n := ψ (ei jj)
    have hv'z : ∀ t ∈ I, t ≠ jj → v' t = 0 := by
      intro t ht htj
      have := hz₁ t ht htj
      rw [← wE_append] at this
      exact this
    -- the pivot is a unit
    have hd : v' jj = 1 ∨ v' jj = -1 := by
      let x₀ : V n := fun t => if (t : ℕ) < j then v' t else 0
      let z : V n := fun t => if (t : ℕ) ≤ j then 0 else v' t
      have hx₀ : ψ x₀ = x₀ := by
        apply fix_of_basis (ψ : V n →ₗ[ℤ] V n) hψfix
        intro t ht
        simp only [x₀]
        rw [if_neg (by omega)]
      have hdecomp : v' - x₀ = v' jj • ei jj + z := by
        ext t
        simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, x₀, z, ei,
          Pi.single_apply]
        by_cases h1 : (t : ℕ) < j
        · have : t ≠ jj := fun h => by rw [h] at h1; simp [jj] at h1
          simp [h1, this, le_of_lt h1]
        · by_cases h2 : t = jj
          · subst h2; simp [jj]
          · have : ¬ (t : ℕ) ≤ j := by
              intro h3
              apply h2
              apply Fin.ext
              simp only [jj]
              omega
            simp [h1, h2, this]
      have hzE : z ∈ Er n r := by
        intro t ht
        simp only [z]
        split_ifs with h1
        · rfl
        · apply hv'z t
          · rw [hI]; exact ⟨by omega, fun _ => ht⟩
          · intro h; rw [h] at h1; simp [jj] at h1
      have hz0 : ¬ j < r → z = 0 := by
        intro hjr
        ext t
        simp only [z, Pi.zero_apply]
        split_ifs with h1
        · rfl
        · apply hv'z t
          · rw [hI]; exact ⟨by omega, fun h => absurd h hjr⟩
          · intro h; rw [h] at h1; simp [jj] at h1
      have h1 : ψ (ei jj - x₀) = v' jj • ei jj + z := by
        rw [map_sub, hx₀]
        exact hdecomp
      have h2 : ei jj - x₀ = v' jj • ψ.symm (ei jj) + ψ.symm z := by
        rw [← ψ.symm_apply_apply (ei jj - x₀), h1, map_add, map_smul]
      have h3 : (ψ.symm z) jj = 0 := by
        by_cases hjr : j < r
        · have : ψ.symm z ∈ Er n r := by
            rw [← hψE, ψ.apply_symm_apply]
            exact hzE
          exact this jj hjr
        · rw [hz0 hjr, map_zero]
          rfl
      have h4 := congrFun h2 jj
      simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, h3, add_zero] at h4
      have h5 : (ei jj : V n) jj - x₀ jj = 1 := by
        simp [ei, x₀, jj]
      rw [h5] at h4
      exact Int.eq_one_or_neg_one_of_mul_eq_one h4.symm
    -- fix the sign
    obtain ⟨w₂, hw₂a, hw₂f, hw₂j, hw₂o⟩ : ∃ w₂ : List Gen, (∀ g ∈ w₂, allowed n r g) ∧
        (∀ s : Fin n, (s : ℕ) < j → wE n w₂ (ei s) = ei s) ∧ wE n w₂ v' jj = 1 ∧
        ∀ t, t ≠ jj → wE n w₂ v' t = v' t := by
      rcases hd with hd | hd
      · exact ⟨[], by simp, fun s _ => rfl, hd, fun t _ => rfl⟩
      · refine ⟨[(j, j, 2)], ?_, ?_, ?_, ?_⟩
        · intro g hg
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
          subst hg
          exact ⟨hj, hj, by norm_num, Or.inl rfl⟩
        · intro s hs
          show opF n (j, j, 2) (ei s) = ei s
          ext t
          rw [opF_flip_apply]
          split_ifs with h
          · have : t ≠ s := fun e => by rw [e] at h; omega
            simp [ei, this]
          · rfl
        · show opF n (j, j, 2) v' jj = 1
          rw [opF_flip_apply, if_pos rfl, hd]
          rfl
        · intro t ht
          show opF n (j, j, 2) v' t = v' t
          rw [opF_flip_apply, if_neg]
          intro h
          exact ht (Fin.ext h)
    -- clear the rest of the column
    let S : Finset (Fin n) := Finset.univ.filter (fun t => t ≠ jj ∧ (r ≤ (t : ℕ) ∨ j < r))
    have hSm : ∀ t : Fin n, t ∈ S ↔ (t ≠ jj ∧ (r ≤ (t : ℕ) ∨ j < r)) := by
      intro t; simp [S]
    have hjS : jj ∉ S := by rw [hSm]; simp
    obtain ⟨w₃, hw₃, hc₃, hk₃⟩ := clear_all jj S hjS (wE n w₂ v') hw₂j
    have hw₃a : ∀ g ∈ w₃, allowed n r g := by
      intro g hg
      obtain ⟨t, ht, e1, e2, hb⟩ := hw₃ g hg
      rw [hSm] at ht
      refine ⟨by rw [e1]; exact t.2, by rw [e2]; exact hj, by omega, ?_⟩
      rw [e1, e2]
      rcases ht.2 with h | h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr h)
    have hw₃f : ∀ s : Fin n, (s : ℕ) < j → wE n w₃ (ei s) = ei s := by
      intro s hs
      apply wE_fix
      intro g hg
      obtain ⟨t, ht, e1, e2, hb⟩ := hw₃ g hg
      refine ⟨hb, ?_⟩
      rw [e2]
      have : gz (ei s : V n) j = (ei s : V n) jj := gz_val (ei s) jj
      rw [this]
      have : jj ≠ s := fun h => by rw [← h] at hs; simp [jj] at hs
      simp [ei, this]
    have hfinal : wE n w₃ (wE n w₂ v') = ei jj := by
      ext t
      by_cases htj : t = jj
      · subst htj
        rw [hk₃ _ hjS, hw₂j]
        simp [ei]
      · by_cases htS : t ∈ S
        · rw [hc₃ t htS]
          simp [ei, htj]
        · rw [hk₃ t htS, hw₂o t htj]
          rw [hSm] at htS
          have h1 : (t : ℕ) < r ∧ r ≤ j := by
            by_contra hcon
            apply htS
            refine ⟨htj, ?_⟩
            omega
          have hej : (ei jj : V n) ∈ Er n r := by
            intro t' ht'
            have : t' ≠ jj := fun e => by rw [e] at ht'; simp [jj] at ht'; omega
            simp [ei, this]
          have : v' ∈ Er n r := (hψE (ei jj)).2 hej
          rw [this t h1.1]
          simp [ei, htj]
    refine ⟨W ++ w₂ ++ w₃, ?_, ?_⟩
    · intro g hg
      rcases List.mem_append.1 hg with h | h
      · rcases List.mem_append.1 h with h | h
        · exact hWa g h
        · exact hw₂a g h
      · exact hw₃a g h
    · intro s hs
      rw [wE_append, wE_append]
      by_cases hsj : (s : ℕ) < j
      · have := hψfix s hsj
        rw [hψ] at this
        rw [this, hw₂f s hsj, hw₃f s hsj]
      · have : s = jj := Fin.ext (by simp only [jj]; omega)
        subst this
        exact hfinal

theorem gen_complete {n r : ℕ} (φ : V n ≃ₗ[ℤ] V n) (h : ∀ x, φ x ∈ Er n r ↔ x ∈ Er n r) :
    ∃ w : List Gen, (∀ g ∈ w, allowed n r g) ∧ ∀ x, wE n w x = φ x := by
  obtain ⟨w, hw, hfix⟩ := gen_step n le_rfl φ h
  have hid : ∀ x, wE n w (φ x) = x := by
    intro x
    have := fix_of_basis (j := n) ((φ.trans (wE n w) : V n ≃ₗ[ℤ] V n) : V n →ₗ[ℤ] V n)
      (fun s _ => hfix s s.2) x (fun t ht => absurd t.2 (by omega))
    exact this
  refine ⟨invW w, allowed_invW hw, fun x => ?_⟩
  have := wE_inv_left n w (φ x)
  rw [hid] at this
  exact this

-- ### Triangularization

theorem triang {n : ℕ} (S : Set (V n)) : ∀ k r₀ : ℕ, r₀ + k = n → ∀ w₀ : List Gen,
    (∀ i : Fin n, (i : ℕ) < r₀ → ∃ b ∈ S, wE n w₀ b i ≠ 0 ∧
      ∀ t : Fin n, (i : ℕ) < (t : ℕ) → wE n w₀ b t = 0) →
    ∃ (w : List Gen) (r : ℕ), r ≤ n ∧ (∀ b ∈ S, ∀ t : Fin n, r ≤ (t : ℕ) → wE n w b t = 0) ∧
      (∀ i : Fin n, (i : ℕ) < r → ∃ b ∈ S, wE n w b i ≠ 0 ∧
        ∀ t : Fin n, (i : ℕ) < (t : ℕ) → wE n w b t = 0) := by
  intro k
  induction k with
  | zero =>
    intro r₀ hr w₀ hech
    exact ⟨w₀, r₀, by omega, fun b _ t ht => absurd t.2 (by omega), hech⟩
  | succ k ih =>
    intro r₀ hr w₀ hech
    by_cases hz : ∀ b ∈ S, ∀ t : Fin n, r₀ ≤ (t : ℕ) → wE n w₀ b t = 0
    · exact ⟨w₀, r₀, by omega, hz, hech⟩
    · push Not at hz
      obtain ⟨b₀, hb₀, t₀, ht₀, hnz⟩ := hz
      have hr₀ : r₀ < n := by omega
      let jj : Fin n := ⟨r₀, hr₀⟩
      let I : Finset (Fin n) := Finset.univ.filter (fun t => r₀ ≤ (t : ℕ))
      have hI : ∀ t : Fin n, t ∈ I ↔ r₀ ≤ (t : ℕ) := by intro t; simp [I]
      have hjI : jj ∈ I := by rw [hI]
      obtain ⟨w₁, hw₁, hz₁⟩ := euclid I jj hjI _ (wE n w₀ b₀) rfl
      have hgen : ∀ g ∈ w₁, g.2.2 < 2 ∧ r₀ ≤ g.2.1 ∧ g.2.1 < n := by
        intro g hg
        obtain ⟨i, i', hi, hi', -, e1, e2, hb⟩ := hw₁ g hg
        rw [hI] at hi'
        exact ⟨hb, by rw [e2]; exact hi', by rw [e2]; exact i'.2⟩
      have hfixw : ∀ (w : List Gen), (∀ g ∈ w, g.2.2 < 2 ∧ r₀ ≤ g.2.1 ∧ g.2.1 < n) →
          ∀ x : V n, (∀ t : Fin n, r₀ ≤ (t : ℕ) → x t = 0) → wE n w x = x := by
        intro w hw x hx
        apply wE_fix
        intro g hg
        obtain ⟨hb, h1, h2⟩ := hw g hg
        refine ⟨hb, ?_⟩
        have : gz x g.2.1 = x ⟨g.2.1, h2⟩ := gz_val x ⟨g.2.1, h2⟩
        rw [this]
        exact hx _ h1
      apply ih (r₀ + 1) (by omega) (w₀ ++ w₁)
      intro i hi
      by_cases hi' : (i : ℕ) < r₀
      · obtain ⟨b, hb, h1, h2⟩ := hech i hi'
        refine ⟨b, hb, ?_⟩
        have : wE n w₁ (wE n w₀ b) = wE n w₀ b :=
          hfixw w₁ hgen _ (fun t ht => h2 t (by omega))
        rw [wE_append, this]
        exact ⟨h1, h2⟩
      · have hij : i = jj := Fin.ext (by simp only [jj]; omega)
        subst hij
        refine ⟨b₀, hb₀, ?_, ?_⟩
        · rw [wE_append]
          intro h0
          have hall : ∀ t : Fin n, r₀ ≤ (t : ℕ) → wE n w₁ (wE n w₀ b₀) t = 0 := by
            intro t ht
            by_cases htj : t = jj
            · rw [htj]; exact h0
            · exact hz₁ t ((hI t).2 ht) htj
          have hinv : ∀ g ∈ invW w₁, g.2.2 < 2 ∧ r₀ ≤ g.2.1 ∧ g.2.1 < n := by
            intro g hg
            obtain ⟨g', hg', rfl⟩ := mem_invW hg
            obtain ⟨a, b, c⟩ := hgen g' hg'
            exact ⟨invG_lt2 g' a, by rw [invG_snd]; exact b, by rw [invG_snd]; exact c⟩
          have h1 := hfixw (invW w₁) hinv _ hall
          rw [wE_inv_left] at h1
          apply hnz
          rw [h1]
          exact hall t₀ ht₀
        · intro t ht
          rw [wE_append]
          apply hz₁ t ((hI t).2 (by simp only [jj] at ht; omega))
          intro h
          rw [h] at ht
          exact absurd ht (lt_irrefl _)

theorem dualG_dualG (g : Gen) : dualG (dualG g) = g := by
  obtain ⟨i, j, b⟩ := g
  unfold dualG
  simp only
  split_ifs <;> simp_all

theorem map_dualG_dualG (w : List Gen) : (w.map dualG).map dualG = w := by
  rw [List.map_map]
  have : dualG ∘ dualG = id := funext dualG_dualG
  rw [this, List.map_id]

end RD

namespace RD

-- ### Reflection pairs and the resulting lattice structure

def pOK {n : ℕ} (A B : Set (V n)) (a b : V n) : Prop :=
  a ⬝ᵥ b = 2 ∧ (∀ a' ∈ A, a' - (a' ⬝ᵥ b) • a ∈ A) ∧ (∀ b' ∈ B, b' - (b' ⬝ᵥ a) • b ∈ B)

def RPs {n : ℕ} (A B : Set (V n)) : Prop :=
  (∀ b ∈ B, ∃ a ∈ A, pOK A B a b) ∧ (∀ a ∈ A, ∃ b ∈ B, pOK A B a b)

def F1 {n : ℕ} (A B : Set (V n)) : Prop :=
  ∃ J : ℤ, J ≠ 0 ∧ ∀ x : V n, ∃ y ∈ Submodule.span ℤ A, ∃ z : V n,
    (∀ b ∈ B, z ⬝ᵥ b = 0) ∧ J • x = y + z

def F2 {n : ℕ} (A B : Set (V n)) : Prop :=
  ∀ v ∈ Submodule.span ℤ A, (∀ b ∈ B, v ⬝ᵥ b = 0) → v = 0

def pp {n : ℕ} (F : Finset (V n)) (x : V n) : V n := ∑ c ∈ F, (c ⬝ᵥ x) • c

theorem pp_add {n : ℕ} (F : Finset (V n)) (x y : V n) : pp F (x + y) = pp F x + pp F y := by
  simp only [pp, dotProduct_add, add_smul, Finset.sum_add_distrib]

theorem pp_smul {n : ℕ} (F : Finset (V n)) (c : ℤ) (x : V n) : pp F (c • x) = c • pp F x := by
  simp only [pp, dotProduct_smul, Finset.smul_sum, smul_smul, smul_eq_mul]

theorem pp_zero {n : ℕ} (F : Finset (V n)) : pp F (0 : V n) = 0 := by
  simp [pp]

theorem pp_sub {n : ℕ} (F : Finset (V n)) (x y : V n) : pp F (x - y) = pp F x - pp F y := by
  have := pp_add F (x - y) y
  rw [sub_add_cancel] at this
  rw [this, add_sub_cancel_right]

theorem pp_dot {n : ℕ} (F : Finset (V n)) (x : V n) :
    pp F x ⬝ᵥ x = ∑ c ∈ F, (c ⬝ᵥ x) * (c ⬝ᵥ x) := by
  simp only [pp, sum_dotProduct, smul_dotProduct, smul_eq_mul]

theorem pp_eq_zero {n : ℕ} (F : Finset (V n)) (x : V n) (h : pp F x ⬝ᵥ x = 0) :
    ∀ c ∈ F, c ⬝ᵥ x = 0 := by
  rw [pp_dot] at h
  have := (Finset.sum_eq_zero_iff_of_nonneg (fun c _ => mul_self_nonneg (c ⬝ᵥ x))).1 h
  intro c hc
  exact mul_self_eq_zero.1 (this c hc)

/-- the reflection identity -/
theorem refl_identity {n : ℕ} (F : Finset (V n)) (u w : V n) (huw : u ⬝ᵥ w = 2)
    (hF : ∀ a ∈ F, a - (a ⬝ᵥ w) • u ∈ F) :
    (2 : ℤ) • pp F w = (∑ a ∈ F, (a ⬝ᵥ w) * (a ⬝ᵥ w)) • u := by
  have hinv : ∀ a ∈ F, (a - (a ⬝ᵥ w) • u) - ((a - (a ⬝ᵥ w) • u) ⬝ᵥ w) • u = a := by
    intro a _
    have : (a - (a ⬝ᵥ w) • u) ⬝ᵥ w = - (a ⬝ᵥ w) := by
      rw [sub_dotProduct, smul_dotProduct, huw, smul_eq_mul]; ring
    rw [this]
    ext t
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have key : ∀ a : V n, ((a - (a ⬝ᵥ w) • u) ⬝ᵥ w) • (a - (a ⬝ᵥ w) • u) =
      - ((a ⬝ᵥ w) • a) + ((a ⬝ᵥ w) * (a ⬝ᵥ w)) • u := by
    intro a
    have : (a - (a ⬝ᵥ w) • u) ⬝ᵥ w = - (a ⬝ᵥ w) := by
      rw [sub_dotProduct, smul_dotProduct, huw, smul_eq_mul]; ring
    rw [this]
    ext t
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.add_apply, Pi.neg_apply]
    ring
  have h1 : ∑ a ∈ F, ((a - (a ⬝ᵥ w) • u) ⬝ᵥ w) • (a - (a ⬝ᵥ w) • u) = pp F w :=
    Finset.sum_nbij' (fun a => a - (a ⬝ᵥ w) • u) (fun a => a - (a ⬝ᵥ w) • u) hF hF hinv hinv
      (fun a _ => rfl)
  have h2 : pp F w = - pp F w + (∑ a ∈ F, (a ⬝ᵥ w) * (a ⬝ᵥ w)) • u := by
    conv_lhs => rw [← h1]
    rw [Finset.sum_congr rfl (fun a _ => key a), Finset.sum_add_distrib, Finset.sum_neg_distrib,
      Finset.sum_smul]
    rfl
  ext t
  have := congrFun h2 t
  simp only [Pi.add_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul] at this ⊢
  linarith

theorem sq_sum_ne_zero {n : ℕ} (F : Finset (V n)) (w a : V n) (ha : a ∈ F) (h : a ⬝ᵥ w = 2) :
    (∑ c ∈ F, (c ⬝ᵥ w) * (c ⬝ᵥ w)) ≠ 0 := by
  have h1 : (a ⬝ᵥ w) * (a ⬝ᵥ w) ≤ ∑ c ∈ F, (c ⬝ᵥ w) * (c ⬝ᵥ w) :=
    Finset.single_le_sum (f := fun c => (c ⬝ᵥ w) * (c ⬝ᵥ w))
      (fun c _ => mul_self_nonneg (c ⬝ᵥ w)) ha
  rw [h] at h1
  intro h0
  rw [h0] at h1
  norm_num at h1

theorem dot_span_zero {n : ℕ} (B : Set (V n)) (v : V n) (h : ∀ b ∈ B, v ⬝ᵥ b = 0) :
    ∀ w ∈ Submodule.span ℤ B, v ⬝ᵥ w = 0 := by
  intro w hw
  induction hw using Submodule.span_induction with
  | mem x hx => exact h x hx
  | zero => simp
  | add x y _ _ hx hy => rw [dotProduct_add, hx, hy, add_zero]
  | smul c x _ hx => rw [dotProduct_smul, hx, smul_zero]

theorem F2_of_RPs {n : ℕ} {A B : Set (V n)} (hA : A.Finite)
    (h : ∀ a ∈ A, ∃ b ∈ B, pOK A B a b) : F2 A B := by
  intro v hv hvB
  let Af := hA.toFinset
  have hAf : ∀ a, a ∈ Af ↔ a ∈ A := fun a => hA.mem_toFinset
  have claim : ∀ v ∈ Submodule.span ℤ A, ∃ Q : ℤ, Q ≠ 0 ∧ ∃ w ∈ Submodule.span ℤ B,
      Q • v = pp Af w := by
    intro v hv
    induction hv using Submodule.span_induction with
    | mem a ha =>
      obtain ⟨b, hb, h1, h2, -⟩ := h a ha
      have hid := refl_identity Af a b h1 (fun a' ha' => (hAf _).2 (h2 a' ((hAf a').1 ha')))
      refine ⟨_, sq_sum_ne_zero Af b a ((hAf a).2 ha) h1, (2 : ℤ) • b,
        Submodule.smul_mem _ _ (Submodule.subset_span hb), ?_⟩
      rw [pp_smul, hid]
    | zero => exact ⟨1, one_ne_zero, 0, Submodule.zero_mem _, by simp [pp_zero]⟩
    | add x y _ _ hx hy =>
      obtain ⟨Q₁, hQ₁, w₁, hw₁, e₁⟩ := hx
      obtain ⟨Q₂, hQ₂, w₂, hw₂, e₂⟩ := hy
      refine ⟨Q₁ * Q₂, mul_ne_zero hQ₁ hQ₂, Q₂ • w₁ + Q₁ • w₂,
        Submodule.add_mem _ (Submodule.smul_mem _ _ hw₁) (Submodule.smul_mem _ _ hw₂), ?_⟩
      rw [pp_add, pp_smul, pp_smul, ← e₁, ← e₂, smul_add, smul_smul, smul_smul, mul_comm Q₂ Q₁]
    | smul c x _ hx =>
      obtain ⟨Q, hQ, w, hw, e⟩ := hx
      refine ⟨Q, hQ, c • w, Submodule.smul_mem _ _ hw, ?_⟩
      rw [pp_smul, ← e, smul_comm]
  obtain ⟨Q, hQ, w, hw, e⟩ := claim v hv
  have h0 : pp Af w ⬝ᵥ w = 0 := by
    rw [← e, smul_dotProduct, dot_span_zero B v hvB w hw, smul_zero]
  have h1 : pp Af w = 0 := by
    unfold pp
    apply Finset.sum_eq_zero
    intro c hc
    rw [pp_eq_zero Af w h0 c hc, zero_smul]
  rw [h1] at e
  rcases smul_eq_zero.1 e with h | h
  · exact absurd h hQ
  · exact h

def Bperp {n : ℕ} (B : Set (V n)) : Submodule ℤ (V n) where
  carrier := {z | ∀ b ∈ B, z ⬝ᵥ b = 0}
  add_mem' := fun {x y} hx hy b hb => by rw [add_dotProduct, hx b hb, hy b hb, add_zero]
  zero_mem' := fun b _ => by simp
  smul_mem' := fun c x hx b hb => by rw [smul_dotProduct, hx b hb, smul_zero]

theorem mem_Bperp {n : ℕ} {B : Set (V n)} {z : V n} : z ∈ Bperp B ↔ ∀ b ∈ B, z ⬝ᵥ b = 0 :=
  Iff.rfl

theorem F1_of_RPs {n : ℕ} {A B : Set (V n)} (hB : B.Finite)
    (h : ∀ b ∈ B, ∃ a ∈ A, pOK A B a b) : F1 A B := by
  let Bf := hB.toFinset
  have hBf : ∀ b, b ∈ Bf ↔ b ∈ B := fun b => hB.mem_toFinset
  have claim : ∀ w ∈ Submodule.span ℤ B, ∃ Q : ℤ, Q ≠ 0 ∧ ∃ y ∈ Submodule.span ℤ A,
      pp Bf y = Q • w := by
    intro w hw
    induction hw using Submodule.span_induction with
    | mem b hb =>
      obtain ⟨a, ha, h1, -, h3⟩ := h b hb
      have h1' : b ⬝ᵥ a = 2 := by rw [dotProduct_comm]; exact h1
      have hid := refl_identity Bf b a h1' (fun b' hb' => (hBf _).2 (h3 b' ((hBf b').1 hb')))
      refine ⟨_, sq_sum_ne_zero Bf a b ((hBf b).2 hb) h1', (2 : ℤ) • a,
        Submodule.smul_mem _ _ (Submodule.subset_span ha), ?_⟩
      rw [pp_smul, hid]
    | zero => exact ⟨1, one_ne_zero, 0, Submodule.zero_mem _, by simp [pp_zero]⟩
    | add x y _ _ hx hy =>
      obtain ⟨Q₁, hQ₁, w₁, hw₁, e₁⟩ := hx
      obtain ⟨Q₂, hQ₂, w₂, hw₂, e₂⟩ := hy
      refine ⟨Q₁ * Q₂, mul_ne_zero hQ₁ hQ₂, Q₂ • w₁ + Q₁ • w₂,
        Submodule.add_mem _ (Submodule.smul_mem _ _ hw₁) (Submodule.smul_mem _ _ hw₂), ?_⟩
      rw [pp_add, pp_smul, pp_smul, e₁, e₂, smul_add, smul_smul, smul_smul, mul_comm Q₂ Q₁]
    | smul c x _ hx =>
      obtain ⟨Q, hQ, w, hw, e⟩ := hx
      refine ⟨Q, hQ, c • w, Submodule.smul_mem _ _ hw, ?_⟩
      rw [pp_smul, e, smul_comm]
  have step : ∀ x : V n, ∃ Q : ℤ, Q ≠ 0 ∧ Q • x ∈ Submodule.span ℤ A ⊔ Bperp B := by
    intro x
    have hx : pp Bf x ∈ Submodule.span ℤ B := by
      unfold pp
      apply Submodule.sum_mem
      intro c hc
      exact Submodule.smul_mem _ _ (Submodule.subset_span ((hBf c).1 hc))
    obtain ⟨Q, hQ, y, hy, e⟩ := claim _ hx
    refine ⟨Q, hQ, ?_⟩
    rw [Submodule.mem_sup]
    refine ⟨y, hy, Q • x - y, ?_, by abel⟩
    rw [mem_Bperp]
    have h0 : pp Bf (Q • x - y) = 0 := by
      rw [pp_sub, pp_smul, e, sub_self]
    intro b hb
    have := pp_eq_zero Bf (Q • x - y) (by rw [h0]; simp) b ((hBf b).2 hb)
    rw [dotProduct_comm]
    exact this
  choose Q hQ hmem using fun i : Fin n => step (ei i)
  refine ⟨∏ i, Q i, Finset.prod_ne_zero_iff.2 (fun i _ => hQ i), fun x => ?_⟩
  have hx : (∏ i, Q i) • x ∈ Submodule.span ℤ A ⊔ Bperp B := by
    have : x = ∑ i, x i • ei i := by
      conv_lhs => rw [← Finset.univ_sum_single x]
      apply Finset.sum_congr rfl
      intro s _
      ext t
      simp [ei, Pi.single_apply]
    rw [this, Finset.smul_sum]
    apply Submodule.sum_mem
    intro i _
    obtain ⟨c, hc⟩ := Finset.dvd_prod_of_mem Q (Finset.mem_univ i)
    have : (∏ i, Q i) • x i • ei i = (x i * c) • (Q i • ei i) := by
      rw [hc, smul_smul, smul_smul]
      congr 1
      ring
    rw [this]
    exact Submodule.smul_mem _ _ (hmem i)
  rw [Submodule.mem_sup] at hx
  obtain ⟨y, hy, z, hz, e⟩ := hx
  exact ⟨y, hy, z, mem_Bperp.1 hz, e.symm⟩

theorem RPs_of_rootDatum (Ψ : Code) (h : IsRootDatum Ψ) :
    RPs (vecs Ψ.1 Ψ.2.1) (vecs Ψ.1 Ψ.2.2) := by
  obtain ⟨c, hbij, h2, h3, h4⟩ := h
  have key : ∀ a ∈ vecs Ψ.1 Ψ.2.1, pOK (vecs Ψ.1 Ψ.2.1) (vecs Ψ.1 Ψ.2.2) a (c a) := by
    intro a ha
    refine ⟨h2 a ha, fun a' ha' => h3 a ha a' ha', fun b' hb' => ?_⟩
    obtain ⟨β, hβ, rfl⟩ := hbij.surjOn hb'
    have := h4 a ha β hβ
    rw [dotProduct_comm]
    exact this
  constructor
  · intro b hb
    obtain ⟨a, ha, rfl⟩ := hbij.surjOn hb
    exact ⟨a, ha, key a ha⟩
  · intro a ha
    exact ⟨c a, hbij.mapsTo ha, key a ha⟩

-- ### List-level reflection pairs

theorem foldr_range_sum (f : ℕ → ℤ) (n : ℕ) (c : ℤ) :
    ((List.range n).map f).foldr (fun x s => x + s) c = (∑ i ∈ Finset.range n, f i) + c := by
  induction n generalizing c with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.foldr_append, Finset.sum_range_succ]
    simp only [List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil]
    rw [ih]
    ring

theorem dotL_eq (n : ℕ) (u l : List ℤ) : dotL n u l = vecOf n u ⬝ᵥ vecOf n l := by
  unfold dotL dotProduct
  rw [foldr_range_sum, add_zero, Finset.sum_range]
  rfl

theorem reflL_length (n : ℕ) (a' b a : List ℤ) : (reflL n a' b a).length = n := by
  simp [reflL]

theorem vecOf_reflL (n : ℕ) (a' b a : List ℤ) :
    vecOf n (reflL n a' b a) = vecOf n a' - (vecOf n a' ⬝ᵥ vecOf n b) • vecOf n a := by
  funext t
  simp only [vecOf, reflL, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, dotL_eq]
  simp [List.getD_eq_getElem?_getD]

theorem mem_of_vecOf_mem {n : ℕ} {L : LL} {l : List ℤ} (hl : l.length = n)
    (h : vecOf n l ∈ setOf n L) : l ∈ L := by
  obtain ⟨l', hl', hlen, e⟩ := h
  rw [← vecOf_inj hlen hl e]
  exact hl'

theorem pairOK_iff {n : ℕ} {L L' : LL} (hL : validL n L) (hL' : validL n L') {a b : List ℤ} :
    pairOK n L L' a b ↔ pOK (setOf n L) (setOf n L') (vecOf n a) (vecOf n b) := by
  unfold pairOK pOK
  rw [dotL_eq]
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨h1, ?_, ?_⟩
    · rintro _ ⟨a', ha', -, rfl⟩
      rw [← vecOf_reflL]
      exact ⟨_, h2 a' ha', reflL_length _ _ _ _, rfl⟩
    · rintro _ ⟨b', hb', -, rfl⟩
      rw [← vecOf_reflL]
      exact ⟨_, h3 b' hb', reflL_length _ _ _ _, rfl⟩
  · rintro ⟨h1, h2, h3⟩
    refine ⟨h1, ?_, ?_⟩
    · intro a' ha'
      apply mem_of_vecOf_mem (reflL_length _ _ _ _)
      rw [vecOf_reflL]
      exact h2 _ ⟨a', ha', hL a' ha', rfl⟩
    · intro b' hb'
      apply mem_of_vecOf_mem (reflL_length _ _ _ _)
      rw [vecOf_reflL]
      exact h3 _ ⟨b', hb', hL' b' hb', rfl⟩

def RPL (n : ℕ) (L L' : LL) : Prop :=
  (∀ b ∈ L', ∃ a ∈ L, pairOK n L L' a b) ∧ (∀ a ∈ L, ∃ b ∈ L', pairOK n L L' a b)

theorem RPL_iff {n : ℕ} {L L' : LL} (hL : validL n L) (hL' : validL n L') :
    RPL n L L' ↔ RPs (setOf n L) (setOf n L') := by
  constructor
  · rintro ⟨h1, h2⟩
    constructor
    · rintro _ ⟨b, hb, -, rfl⟩
      obtain ⟨a, ha, hp⟩ := h1 b hb
      exact ⟨vecOf n a, ⟨a, ha, hL a ha, rfl⟩, (pairOK_iff hL hL').1 hp⟩
    · rintro _ ⟨a, ha, -, rfl⟩
      obtain ⟨b, hb, hp⟩ := h2 a ha
      exact ⟨vecOf n b, ⟨b, hb, hL' b hb, rfl⟩, (pairOK_iff hL hL').1 hp⟩
  · rintro ⟨h1, h2⟩
    constructor
    · intro b hb
      obtain ⟨_, ⟨a, ha, -, rfl⟩, hp⟩ := h1 _ ⟨b, hb, hL' b hb, rfl⟩
      exact ⟨a, ha, (pairOK_iff hL hL').2 hp⟩
    · intro a ha
      obtain ⟨_, ⟨b, hb, -, rfl⟩, hp⟩ := h2 _ ⟨a, ha, hL a ha, rfl⟩
      exact ⟨b, hb, (pairOK_iff hL hL').2 hp⟩

theorem setOf_finite (n : ℕ) (L : LL) : (setOf n L).Finite := by
  apply ((List.finite_toSet L).image (vecOf n)).subset
  rintro v ⟨l, hl, -, rfl⟩
  exact ⟨l, hl, rfl⟩

end RD

namespace RD

-- ### Lifting a congruence isomorphism to an exact one

def Fr (n r : ℕ) : Set (V n) := {x | ∀ t : Fin n, r ≤ (t : ℕ) → x t = 0}

def ech {n : ℕ} (r : ℕ) (B : Set (V n)) : Prop :=
  ∀ i : Fin n, (i : ℕ) < r → ∃ b ∈ B, b i ≠ 0 ∧ ∀ t : Fin n, (i : ℕ) < (t : ℕ) → b t = 0

def ErS (n r : ℕ) : Submodule ℤ (V n) where
  carrier := Er n r
  add_mem' := fun {x y} hx hy t ht => by
    show x t + y t = 0
    rw [hx t ht, hy t ht, add_zero]
  zero_mem' := fun t _ => rfl
  smul_mem' := fun c x hx t ht => by
    show c • x t = 0
    rw [hx t ht, smul_zero]

theorem dot_Er_Fr {n r : ℕ} {x b : V n} (hx : x ∈ Er n r) (hb : b ∈ Fr n r) : x ⬝ᵥ b = 0 := by
  unfold dotProduct
  apply Finset.sum_eq_zero
  intro t _
  by_cases h : (t : ℕ) < r
  · rw [hx t h, zero_mul]
  · rw [hb t (not_lt.1 h), mul_zero]

theorem perp_Er {n r : ℕ} {B : Set (V n)} (hech : ech r B) {x : V n}
    (hperp : ∀ b ∈ B, x ⬝ᵥ b = 0) : x ∈ Er n r := by
  have : ∀ m, ∀ t : Fin n, (t : ℕ) = m → (t : ℕ) < r → x t = 0 := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      intro t htm htr
      obtain ⟨b, hb, hbi, hbz⟩ := hech t htr
      have h0 := hperp b hb
      unfold dotProduct at h0
      rw [Finset.sum_eq_single t] at h0
      · rcases mul_eq_zero.1 h0 with h | h
        · exact h
        · exact absurd h hbi
      · intro s _ hst
        rcases lt_or_gt_of_ne (fun h => hst (Fin.ext h) : (s : ℕ) ≠ (t : ℕ)) with h | h
        · rw [ih (s : ℕ) (by omega) s rfl (by omega), zero_mul]
        · rw [hbz s h, mul_zero]
      · intro h
        exact absurd (Finset.mem_univ t) h
  exact fun t ht => this _ t rfl ht

theorem dot_eq_zero {n : ℕ} {y : V n} (h : ∀ x : V n, x ⬝ᵥ y = 0) : y = 0 := by
  funext t
  have := h (Pi.single t 1)
  simpa [single_dotProduct] using this

theorem exists_dual {n : ℕ} (φ : V n ≃ₗ[ℤ] V n) :
    ∃ ψ : V n ≃ₗ[ℤ] V n, ∀ v w, φ v ⬝ᵥ ψ w = v ⬝ᵥ w := by
  obtain ⟨w, -, hw⟩ := gen_complete (r := 0) φ
    (fun x => ⟨fun _ t ht => absurd ht (Nat.not_lt_zero _),
      fun _ t ht => absurd ht (Nat.not_lt_zero _)⟩)
  refine ⟨wE n (w.map dualG), fun v u => ?_⟩
  rw [← hw v]
  exact wE_dot n w v u

theorem dual_unique {n : ℕ} (φ ψ ψ' : V n ≃ₗ[ℤ] V n)
    (h : ∀ v w, φ v ⬝ᵥ ψ w = v ⬝ᵥ w) (h' : ∀ v w, φ v ⬝ᵥ ψ' w = v ⬝ᵥ w) (w : V n) :
    ψ w = ψ' w := by
  have : ∀ x : V n, x ⬝ᵥ (ψ w - ψ' w) = 0 := by
    intro x
    obtain ⟨v, rfl⟩ := φ.surjective x
    rw [dotProduct_sub, h, h', sub_self]
  exact sub_eq_zero.1 (dot_eq_zero this)

theorem exists_bound (D : Set ℤ) (hD : D.Finite) : ∃ K : ℕ, ∀ d ∈ D, d.natAbs < K :=
  ⟨hD.toFinset.sup Int.natAbs + 1, fun _ hd =>
    Nat.lt_succ_of_le (Finset.le_sup (f := Int.natAbs) (hD.mem_toFinset.2 hd))⟩

theorem exists_modulus {n : ℕ} (S : Set (V n)) (hS : S.Finite) (J : ℤ) (hJ : J ≠ 0) :
    ∃ N : ℕ, 0 < N ∧ J ∣ (N : ℤ) ∧
      (∀ v ∈ S, ∀ v' ∈ S, cgV N v v' → v = v') ∧
      (∀ a ∈ S, ∀ b ∈ S, ∀ a' ∈ S, ∀ b' ∈ S,
        (N : ℤ) ∣ a ⬝ᵥ b - a' ⬝ᵥ b' → a ⬝ᵥ b = a' ⬝ᵥ b') := by
  let D₁ : Set ℤ :=
    (fun p : (V n × V n) × Fin n => p.1.1 p.2 - p.1.2 p.2) '' ((S ×ˢ S) ×ˢ Set.univ)
  let D₂ : Set ℤ :=
    (fun p : (V n × V n) × (V n × V n) => p.1.1 ⬝ᵥ p.1.2 - p.2.1 ⬝ᵥ p.2.2) ''
      ((S ×ˢ S) ×ˢ (S ×ˢ S))
  have hD : (D₁ ∪ D₂).Finite :=
    (((hS.prod hS).prod Set.finite_univ).image _).union
      (((hS.prod hS).prod (hS.prod hS)).image _)
  obtain ⟨K, hK⟩ := exists_bound _ hD
  have hJpos : 0 < J.natAbs := Int.natAbs_pos.2 hJ
  have key : ∀ d ∈ D₁ ∪ D₂, ((J.natAbs * (K + 1) : ℕ) : ℤ) ∣ d → d = 0 := by
    intro d hd hdvd
    have h1 := hK d hd
    have h2 : J.natAbs * (K + 1) ∣ d.natAbs := Int.natCast_dvd.1 hdvd
    have h3 : d.natAbs < J.natAbs * (K + 1) :=
      calc d.natAbs < K + 1 := by omega
        _ ≤ J.natAbs * (K + 1) := Nat.le_mul_of_pos_left _ hJpos
    exact Int.natAbs_eq_zero.1 (Nat.eq_zero_of_dvd_of_lt h2 h3)
  refine ⟨J.natAbs * (K + 1), Nat.mul_pos hJpos (Nat.succ_pos K), ?_, ?_, ?_⟩
  · rw [Nat.cast_mul]
    exact Dvd.dvd.mul_right (Int.dvd_natAbs.2 dvd_rfl) _
  · intro v hv v' hv' hc
    funext t
    have := key (v t - v' t) (Or.inl ⟨((v, v'), t), ⟨⟨hv, hv'⟩, trivial⟩, rfl⟩) (hc t)
    exact sub_eq_zero.1 this
  · intro a ha b hb a' ha' b' hb' hdvd
    have := key _ (Or.inr ⟨((a, b), (a', b')), ⟨⟨ha, hb⟩, ⟨ha', hb'⟩⟩, rfl⟩) hdvd
    exact sub_eq_zero.1 this

theorem cg_dot {n N : ℕ} {u u' w w' : V n} (h : cgV N u u') (h' : cgV N w w') :
    (N : ℤ) ∣ u ⬝ᵥ w - u' ⬝ᵥ w' := by
  unfold dotProduct
  rw [← Finset.sum_sub_distrib]
  apply Finset.dvd_sum
  intro t _
  have : u t * w t - u' t * w' t = (u t - u' t) * w t + u' t * (w t - w' t) := by ring
  rw [this]
  exact dvd_add (Dvd.dvd.mul_right (h t) _) (Dvd.dvd.mul_left (h' t) _)

def dotLin {n : ℕ} (w : V n) : V n →ₗ[ℤ] ℤ where
  toFun := fun v => v ⬝ᵥ w
  map_add' := fun x y => add_dotProduct x y w
  map_smul' := fun c x => by
    show (c • x) ⬝ᵥ w = c • (x ⬝ᵥ w)
    rw [smul_dotProduct]

theorem dotLin_apply {n : ℕ} (w v : V n) : dotLin w v = v ⬝ᵥ w := rfl

theorem cancelV {n : ℕ} {J : ℤ} (hJ : J ≠ 0) (m m' : V n) (h : J • m = J • m') : m = m' := by
  funext t
  have := congrFun h t
  simp only [Pi.smul_apply, smul_eq_mul] at this
  exact mul_left_cancel₀ hJ this

theorem cancelZ {J : ℤ} (hJ : J ≠ 0) (m m' : ℤ) (h : J • m = J • m') : m = m' := by
  simp only [smul_eq_mul] at h
  exact mul_left_cancel₀ hJ h

theorem ext_uniq {n r : ℕ} {A : Set (V n)} {J : ℤ} (hJ : J ≠ 0)
    (hF1 : ∀ x : V n, ∃ y ∈ Submodule.span ℤ A, ∃ z ∈ Er n r, J • x = y + z)
    (H₁ H₂ : V n →ₗ[ℤ] V n)
    (hA : ∀ a ∈ A, H₁ a = H₂ a) (hE : ∀ z ∈ Er n r, H₁ z = H₂ z) : H₁ = H₂ := by
  apply LinearMap.ext
  intro x
  obtain ⟨y, hy, z, hz, e⟩ := hF1 x
  have h1 : H₁ y = H₂ y := LinearMap.eqOn_span hA hy
  have h2 : J • H₁ x = J • H₂ x := by
    rw [← H₁.map_smul, ← H₂.map_smul, e, map_add, map_add, h1, hE z hz]
  exact cancelV hJ _ _ h2

theorem ext_uniqZ {n r : ℕ} {A : Set (V n)} {J : ℤ} (hJ : J ≠ 0)
    (hF1 : ∀ x : V n, ∃ y ∈ Submodule.span ℤ A, ∃ z ∈ Er n r, J • x = y + z)
    (H₁ H₂ : V n →ₗ[ℤ] ℤ)
    (hA : ∀ a ∈ A, H₁ a = H₂ a) (hE : ∀ z ∈ Er n r, H₁ z = H₂ z) : H₁ = H₂ := by
  apply LinearMap.ext
  intro x
  obtain ⟨y, hy, z, hz, e⟩ := hF1 x
  have h1 : H₁ y = H₂ y := LinearMap.eqOn_span hA hy
  have h2 : J • H₁ x = J • H₂ x := by
    rw [← H₁.map_smul, ← H₂.map_smul, e, map_add, map_add, h1, hE z hz]
  exact cancelZ hJ _ _ h2

theorem lc_apply {n : ℕ} (σ : V n → V n) (l : V n →₀ ℤ) :
    Finsupp.linearCombination ℤ σ l = ∑ a ∈ l.support, l a • σ a := by
  rw [Finsupp.linearCombination_apply]
  rfl

theorem sum_basis {n : ℕ} (x : V n) : x = ∑ i, x i • ei i := by
  conv_lhs => rw [← Finset.univ_sum_single x]
  apply Finset.sum_congr rfl
  intro s _
  ext t
  simp [ei, Pi.single_apply]

theorem ext_map {n r : ℕ} {A : Set (V n)} {N : ℕ} {J : ℤ} (hJ : J ≠ 0) (hJN : J ∣ (N : ℤ))
    (hF1 : ∀ x : V n, ∃ y ∈ Submodule.span ℤ A, ∃ z ∈ Er n r, J • x = y + z)
    (hF2 : ∀ v ∈ Submodule.span ℤ A, v ∈ Er n r → v = 0)
    (f : V n →ₗ[ℤ] V n) (σ : V n → V n)
    (hσc : ∀ a ∈ A, cgV N (f a) (σ a))
    (hrel : ∀ l : V n →₀ ℤ, (↑l.support ⊆ A) → Finsupp.linearCombination ℤ id l = 0 →
      Finsupp.linearCombination ℤ σ l = 0) :
    ∃ G : V n →ₗ[ℤ] V n, (∀ a ∈ A, G a = σ a) ∧ (∀ z ∈ Er n r, G z = f z) := by
  have hF1' : ∀ x : V n, ∃ l : V n →₀ ℤ, ↑l.support ⊆ A ∧ ∃ z ∈ Er n r,
      J • x = Finsupp.linearCombination ℤ id l + z := by
    intro x
    obtain ⟨y, hy, z, hz, e⟩ := hF1 x
    rw [← Set.image_id A, Finsupp.mem_span_image_iff_linearCombination] at hy
    obtain ⟨l, hl, rfl⟩ := hy
    exact ⟨l, (Finsupp.mem_supported ℤ l).1 hl, z, hz, e⟩
  have hK2 : ∀ l : V n →₀ ℤ, ↑l.support ⊆ A →
      cgV N (f (Finsupp.linearCombination ℤ id l)) (Finsupp.linearCombination ℤ σ l) := by
    intro l hl t
    rw [lc_apply, lc_apply, map_sum]
    simp only [Finset.sum_apply, map_smul, Pi.smul_apply, smul_eq_mul, id]
    rw [← Finset.sum_sub_distrib]
    apply Finset.dvd_sum
    intro a ha
    rw [← mul_sub]
    exact Dvd.dvd.mul_left (hσc a (hl ha) t) _
  choose l hl z hz e using fun i : Fin n => hF1' (ei i)
  have hdiv : ∀ i, ∃ u : V n, J • u = Finsupp.linearCombination ℤ σ (l i) + f (z i) := by
    intro i
    have hd : ∀ t, J ∣ (Finsupp.linearCombination ℤ σ (l i) + f (z i)) t := by
      intro t
      have h1 : f (J • ei i) = f (Finsupp.linearCombination ℤ id (l i)) + f (z i) := by
        rw [e i, map_add]
      have h2 := hK2 (l i) (hl i) t
      have h3 : (Finsupp.linearCombination ℤ σ (l i) + f (z i)) t =
          J * (f (ei i)) t - (f (Finsupp.linearCombination ℤ id (l i)) t -
            Finsupp.linearCombination ℤ σ (l i) t) := by
        have := congrFun h1 t
        simp only [map_smul, Pi.smul_apply, smul_eq_mul, Pi.add_apply] at this ⊢
        linarith
      rw [h3]
      exact dvd_sub (dvd_mul_right _ _) (dvd_trans hJN h2)
    refine ⟨fun t => (Finsupp.linearCombination ℤ σ (l i) + f (z i)) t / J, ?_⟩
    funext t
    simp only [Pi.smul_apply, smul_eq_mul]
    exact Int.mul_ediv_cancel' (hd t)
  choose u hu using hdiv
  let G : V n →ₗ[ℤ] V n := Fintype.linearCombination ℤ u
  have hG : ∀ x, G x = ∑ i, x i • u i := fun x => Fintype.linearCombination_apply ℤ u x
  have key : ∀ (x : V n) (l' : V n →₀ ℤ), ↑l'.support ⊆ A → ∀ z' ∈ Er n r,
      J • x = Finsupp.linearCombination ℤ id l' + z' →
      J • G x = Finsupp.linearCombination ℤ σ l' + f z' := by
    intro x l' hl' z' hz' e'
    let ls : V n →₀ ℤ := ∑ i, x i • l i
    let zs : V n := ∑ i, x i • z i
    have hls : ls ∈ Finsupp.supported ℤ ℤ A :=
      Submodule.sum_mem _ (fun i _ =>
        Submodule.smul_mem _ _ ((Finsupp.mem_supported ℤ _).2 (hl i)))
    have hzs : zs ∈ ErS n r :=
      Submodule.sum_mem _ (fun i _ => Submodule.smul_mem _ _ (hz i))
    have h1 : J • G x = Finsupp.linearCombination ℤ σ ls + f zs := by
      rw [hG, Finset.smul_sum]
      simp only [ls, zs, map_sum, map_smul]
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      rw [smul_comm, hu i, smul_add]
    have h2 : J • x = Finsupp.linearCombination ℤ id ls + zs := by
      conv_lhs => rw [sum_basis x]
      rw [Finset.smul_sum]
      simp only [ls, zs, map_sum, map_smul]
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      rw [smul_comm, e i, smul_add]
    have h3 : Finsupp.linearCombination ℤ id (ls - l') = z' - zs := by
      rw [map_sub]
      have := h2.symm.trans e'
      rw [sub_eq_sub_iff_add_eq_add]
      exact this.trans (add_comm _ _)
    have hsupp : ls - l' ∈ Finsupp.supported ℤ ℤ A :=
      Submodule.sub_mem _ hls ((Finsupp.mem_supported ℤ _).2 hl')
    have h4 : Finsupp.linearCombination ℤ id (ls - l') = 0 := by
      apply hF2
      · rw [← Set.image_id A, Finsupp.mem_span_image_iff_linearCombination]
        exact ⟨ls - l', hsupp, rfl⟩
      · rw [h3]
        exact (ErS n r).sub_mem hz' hzs
    have h5 := hrel _ ((Finsupp.mem_supported ℤ _).1 hsupp) h4
    rw [map_sub, sub_eq_zero] at h5
    have h6 : z' = zs := by
      rw [h4] at h3
      exact sub_eq_zero.1 h3.symm
    rw [h1, h5, h6]
  refine ⟨G, ?_, ?_⟩
  · intro a ha
    have hs : (↑(Finsupp.single a J).support : Set (V n)) ⊆ A := by
      intro b hb
      have := Finsupp.support_single_subset hb
      rw [Finset.mem_singleton] at this
      rw [this]
      exact ha
    have := key a (Finsupp.single a J) hs 0 (ErS n r).zero_mem
      (by rw [Finsupp.linearCombination_single, add_zero]; rfl)
    rw [Finsupp.linearCombination_single, map_zero, add_zero] at this
    exact cancelV hJ _ _ this
  · intro z' hz'
    have := key z' 0 (by simp) (J • z') ((ErS n r).smul_mem J hz') (by simp)
    rw [map_zero, zero_add, map_smul] at this
    exact cancelV hJ _ _ this

theorem lift_iso {n r : ℕ} {A B A₁ B₁ : Set (V n)}
    (hA : A.Finite) (hBf : B.Finite) (hA₁ : A₁.Finite) (hB₁f : B₁.Finite)
    (hB : B ⊆ Fr n r) (hBe : ech r B) (hB₁ : B₁ ⊆ Fr n r) (hBe₁ : ech r B₁)
    (h1 : F1 A B) (h2 : F2 A B) (h1' : F1 A₁ B₁) (h2' : F2 A₁ B₁) :
    ∃ N : ℕ, 0 < N ∧ ∀ φ ψ : V n ≃ₗ[ℤ] V n, (∀ v w, φ v ⬝ᵥ ψ w = v ⬝ᵥ w) →
      (∀ x, φ x ∈ Er n r ↔ x ∈ Er n r) →
      eqvS N (φ '' A) (ψ '' B) A₁ B₁ →
      ∃ φ' ψ' : V n ≃ₗ[ℤ] V n, φ' '' A = A₁ ∧ ψ' '' B = B₁ ∧
        ∀ v w, v ⬝ᵥ w = φ' v ⬝ᵥ ψ' w := by
  obtain ⟨J, hJ, hJ1⟩ := h1
  obtain ⟨J₁, hJ₁, hJ1'⟩ := h1'
  have hF1 : ∀ x : V n, ∃ y ∈ Submodule.span ℤ A, ∃ z ∈ Er n r, J • x = y + z := by
    intro x
    obtain ⟨y, hy, z, hz, e⟩ := hJ1 x
    exact ⟨y, hy, z, perp_Er hBe hz, e⟩
  have hF1' : ∀ x : V n, ∃ y ∈ Submodule.span ℤ A₁, ∃ z ∈ Er n r, J₁ • x = y + z := by
    intro x
    obtain ⟨y, hy, z, hz, e⟩ := hJ1' x
    exact ⟨y, hy, z, perp_Er hBe₁ hz, e⟩
  have hF2 : ∀ v ∈ Submodule.span ℤ A, v ∈ Er n r → v = 0 :=
    fun v hv hE => h2 v hv (fun b hb => dot_Er_Fr hE (hB hb))
  have hF2' : ∀ v ∈ Submodule.span ℤ A₁, v ∈ Er n r → v = 0 :=
    fun v hv hE => h2' v hv (fun b hb => dot_Er_Fr hE (hB₁ hb))
  have hS : (A ∪ A₁ ∪ B ∪ B₁).Finite := ((hA.union hA₁).union hBf).union hB₁f
  obtain ⟨N, hN, hJN, hsep, hpair⟩ :=
    exists_modulus (A ∪ A₁ ∪ B ∪ B₁) hS (J * J₁) (mul_ne_zero hJ hJ₁)
  have hAS : A ⊆ A ∪ A₁ ∪ B ∪ B₁ := fun x hx => Or.inl (Or.inl (Or.inl hx))
  have hA₁S : A₁ ⊆ A ∪ A₁ ∪ B ∪ B₁ := fun x hx => Or.inl (Or.inl (Or.inr hx))
  have hBS : B ⊆ A ∪ A₁ ∪ B ∪ B₁ := fun x hx => Or.inl (Or.inr hx)
  have hB₁S : B₁ ⊆ A ∪ A₁ ∪ B ∪ B₁ := fun x hx => Or.inr hx
  refine ⟨N, hN, ?_⟩
  intro φ ψ hdot hE heq
  have e1 : ∀ a, ∃ a₁, a ∈ A → (a₁ ∈ A₁ ∧ cgV N (φ a) a₁) := by
    intro a
    by_cases ha : a ∈ A
    · obtain ⟨a₁, h, hc⟩ := heq.1.1 (φ a) ⟨a, ha, rfl⟩
      exact ⟨a₁, fun _ => ⟨h, hc⟩⟩
    · exact ⟨0, fun h => absurd h ha⟩
  choose σ hσ using e1
  have e2 : ∀ a₁, ∃ a, a₁ ∈ A₁ → (a ∈ A ∧ cgV N (φ a) a₁) := by
    intro a₁
    by_cases ha : a₁ ∈ A₁
    · obtain ⟨_, ⟨a, h, rfl⟩, hc⟩ := heq.1.2 a₁ ha
      exact ⟨a, fun _ => ⟨h, cgV_symm hc⟩⟩
    · exact ⟨0, fun h => absurd h ha⟩
  choose σ' hσ' using e2
  have e3 : ∀ b, ∃ b₁, b ∈ B → (b₁ ∈ B₁ ∧ cgV N (ψ b) b₁) := by
    intro b
    by_cases hb : b ∈ B
    · obtain ⟨b₁, h, hc⟩ := heq.2.1 (ψ b) ⟨b, hb, rfl⟩
      exact ⟨b₁, fun _ => ⟨h, hc⟩⟩
    · exact ⟨0, fun h => absurd h hb⟩
  choose τ hτ using e3
  have e4 : ∀ b₁, ∃ b, b₁ ∈ B₁ → (b ∈ B ∧ cgV N (ψ b) b₁) := by
    intro b₁
    by_cases hb : b₁ ∈ B₁
    · obtain ⟨_, ⟨b, h, rfl⟩, hc⟩ := heq.2.2 b₁ hb
      exact ⟨b, fun _ => ⟨h, cgV_symm hc⟩⟩
    · exact ⟨0, fun h => absurd h hb⟩
  choose τ' hτ' using e4
  have hσσ' : ∀ a₁ ∈ A₁, σ (σ' a₁) = a₁ := by
    intro a₁ h
    have ha := (hσ' a₁ h).1
    exact hsep _ (hA₁S (hσ _ ha).1) _ (hA₁S h)
      (cgV_trans (cgV_symm (hσ _ ha).2) (hσ' a₁ h).2)
  have hσ'σ : ∀ a ∈ A, σ' (σ a) = a := by
    intro a h
    have ha₁ := (hσ a h).1
    have hc : cgV N (φ (σ' (σ a))) (φ a) := cgV_trans (hσ' _ ha₁).2 (cgV_symm (hσ a h).2)
    have := cgV_map (φ.symm : V n →ₗ[ℤ] V n) hc
    simp only [LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply] at this
    exact hsep _ (hAS (hσ' _ ha₁).1) _ (hAS h) this
  have hττ' : ∀ b₁ ∈ B₁, τ (τ' b₁) = b₁ := by
    intro b₁ h
    have hb := (hτ' b₁ h).1
    exact hsep _ (hB₁S (hτ _ hb).1) _ (hB₁S h)
      (cgV_trans (cgV_symm (hτ _ hb).2) (hτ' b₁ h).2)
  have hp : ∀ a ∈ A, ∀ b ∈ B, σ a ⬝ᵥ τ b = a ⬝ᵥ b := by
    intro a ha b hb
    have := cg_dot (cgV_symm (hσ a ha).2) (cgV_symm (hτ b hb).2)
    rw [hdot] at this
    exact hpair _ (hA₁S (hσ a ha).1) _ (hB₁S (hτ b hb).1) _ (hAS ha) _ (hBS hb) this
  have hp' : ∀ a₁ ∈ A₁, ∀ b ∈ B, σ' a₁ ⬝ᵥ b = a₁ ⬝ᵥ τ b := by
    intro a₁ ha₁ b hb
    have := cg_dot (hσ' a₁ ha₁).2 (hτ b hb).2
    rw [hdot] at this
    exact hpair _ (hAS (hσ' a₁ ha₁).1) _ (hBS hb) _ (hA₁S ha₁) _ (hB₁S (hτ b hb).1) this
  have hrel : ∀ l : V n →₀ ℤ, ↑l.support ⊆ A → Finsupp.linearCombination ℤ id l = 0 →
      Finsupp.linearCombination ℤ σ l = 0 := by
    intro l hl h0
    apply h2'
    · rw [lc_apply]
      exact Submodule.sum_mem _ (fun a ha =>
        Submodule.smul_mem _ _ (Submodule.subset_span (hσ a (hl ha)).1))
    · intro b₁ hb₁
      have hb := (hτ' b₁ hb₁).1
      have : Finsupp.linearCombination ℤ σ l ⬝ᵥ τ (τ' b₁) =
          (Finsupp.linearCombination ℤ id l) ⬝ᵥ τ' b₁ := by
        rw [lc_apply, lc_apply, sum_dotProduct, sum_dotProduct]
        apply Finset.sum_congr rfl
        intro a ha
        rw [smul_dotProduct, smul_dotProduct, hp a (hl ha) _ hb]
        rfl
      rw [← hττ' b₁ hb₁, this, h0, zero_dotProduct]
  have hrel' : ∀ l : V n →₀ ℤ, ↑l.support ⊆ A₁ → Finsupp.linearCombination ℤ id l = 0 →
      Finsupp.linearCombination ℤ σ' l = 0 := by
    intro l hl h0
    apply h2
    · rw [lc_apply]
      exact Submodule.sum_mem _ (fun a ha =>
        Submodule.smul_mem _ _ (Submodule.subset_span (hσ' a (hl ha)).1))
    · intro b hb
      have : Finsupp.linearCombination ℤ σ' l ⬝ᵥ b =
          (Finsupp.linearCombination ℤ id l) ⬝ᵥ τ b := by
        rw [lc_apply, lc_apply, sum_dotProduct, sum_dotProduct]
        apply Finset.sum_congr rfl
        intro a ha
        rw [smul_dotProduct, smul_dotProduct, hp' a (hl ha) b hb]
        rfl
      rw [this, h0, zero_dotProduct]
  obtain ⟨G, hGA, hGE⟩ := ext_map hJ (Dvd.dvd.trans (dvd_mul_right J J₁) hJN) hF1 hF2
    (φ : V n →ₗ[ℤ] V n) σ (fun a ha => (hσ a ha).2) hrel
  simp only [LinearEquiv.coe_coe] at hGE
  have hσc' : ∀ a₁ ∈ A₁, cgV N ((φ.symm : V n →ₗ[ℤ] V n) a₁) (σ' a₁) := by
    intro a₁ h
    have := cgV_map (φ.symm : V n →ₗ[ℤ] V n) (hσ' a₁ h).2
    simp only [LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply] at this
    exact cgV_symm this
  obtain ⟨G', hG'A, hG'E⟩ := ext_map hJ₁ (Dvd.dvd.trans (dvd_mul_left J₁ J) hJN) hF1' hF2'
    (φ.symm : V n →ₗ[ℤ] V n) σ' hσc' hrel'
  simp only [LinearEquiv.coe_coe] at hG'E
  have hc1 : G'.comp G = LinearMap.id := by
    apply ext_uniq hJ hF1
    · intro a ha
      simp only [LinearMap.comp_apply, LinearMap.id_apply]
      rw [hGA a ha, hG'A _ (hσ a ha).1, hσ'σ a ha]
    · intro z hz
      simp only [LinearMap.comp_apply, LinearMap.id_apply]
      rw [hGE z hz, hG'E _ ((hE z).2 hz)]
      simp
  have hc2 : G.comp G' = LinearMap.id := by
    apply ext_uniq hJ₁ hF1'
    · intro a ha
      simp only [LinearMap.comp_apply, LinearMap.id_apply]
      rw [hG'A a ha, hGA _ (hσ' a ha).1, hσσ' a ha]
    · intro z hz
      have hz' : φ.symm z ∈ Er n r := by
        rw [← hE]
        simpa using hz
      simp only [LinearMap.comp_apply, LinearMap.id_apply]
      rw [hG'E z hz, hGE _ hz']
      simp
  let φ' : V n ≃ₗ[ℤ] V n := LinearEquiv.ofLinearMap G G' hc2 hc1
  have hφ' : ∀ x, φ' x = G x := fun x => rfl
  obtain ⟨ψ', hψ'⟩ := exists_dual φ'
  have hψ'B : ∀ b ∈ B, ψ' b = τ b := by
    intro b hb
    have hlin : (dotLin (τ b)).comp G = dotLin b := by
      apply ext_uniqZ hJ hF1
      · intro a ha
        simp only [LinearMap.comp_apply, dotLin_apply]
        rw [hGA a ha, hp a ha b hb]
      · intro z hz
        simp only [LinearMap.comp_apply, dotLin_apply]
        rw [hGE z hz, dot_Er_Fr ((hE z).2 hz) (hB₁ (hτ b hb).1), dot_Er_Fr hz (hB hb)]
    have : ∀ x : V n, x ⬝ᵥ (ψ' b - τ b) = 0 := by
      intro x
      obtain ⟨v, rfl⟩ := φ'.surjective x
      rw [dotProduct_sub, hψ', hφ']
      have := congrArg (fun L => L v) hlin
      simp only [LinearMap.comp_apply, dotLin_apply] at this
      rw [this, sub_self]
    exact sub_eq_zero.1 (dot_eq_zero this)
  refine ⟨φ', ψ', ?_, ?_, fun v w => (hψ' v w).symm⟩
  · ext x
    constructor
    · rintro ⟨a, ha, rfl⟩
      rw [hφ', hGA a ha]
      exact (hσ a ha).1
    · intro hx
      exact ⟨σ' x, (hσ' x hx).1, by rw [hφ', hGA _ (hσ' x hx).1, hσσ' x hx]⟩
  · ext x
    constructor
    · rintro ⟨b, hb, rfl⟩
      rw [hψ'B b hb]
      exact (hτ b hb).1
    · intro hx
      exact ⟨τ' x, (hτ' x hx).1, by rw [hψ'B _ (hτ' x hx).1, hττ' x hx]⟩

end RD

namespace RD

-- ### Soundness and totality of the certificate checker

def IsoS {n : ℕ} (A B A₁ B₁ : Set (V n)) : Prop :=
  ∃ φ ψ : V n ≃ₗ[ℤ] V n, φ '' A = A₁ ∧ ψ '' B = B₁ ∧ ∀ v w : V n, v ⬝ᵥ w = φ v ⬝ᵥ ψ w

theorem IsoS_symm {n : ℕ} {A B A₁ B₁ : Set (V n)} (h : IsoS A B A₁ B₁) : IsoS A₁ B₁ A B := by
  obtain ⟨φ, ψ, h1, h2, h3⟩ := h
  refine ⟨φ.symm, ψ.symm, ?_, ?_, fun v w => ?_⟩
  · rw [← h1, Set.image_image]
    simp
  · rw [← h2, Set.image_image]
    simp
  · rw [h3 (φ.symm v) (ψ.symm w)]
    simp

theorem IsoS_trans {n : ℕ} {A B A₁ B₁ A₂ B₂ : Set (V n)} (h : IsoS A B A₁ B₁)
    (h' : IsoS A₁ B₁ A₂ B₂) : IsoS A B A₂ B₂ := by
  obtain ⟨φ, ψ, h1, h2, h3⟩ := h
  obtain ⟨φ', ψ', h1', h2', h3'⟩ := h'
  refine ⟨φ.trans φ', ψ.trans ψ', ?_, ?_, fun v w => ?_⟩
  · rw [← h1', ← h1, Set.image_image]
    rfl
  · rw [← h2', ← h2, Set.image_image]
    rfl
  · rw [h3 v w, h3' (φ v) (ψ w)]
    rfl

theorem IsoS_pair {n : ℕ} (A B : Set (V n)) (φ ψ : V n ≃ₗ[ℤ] V n)
    (h : ∀ v w : V n, φ v ⬝ᵥ ψ w = v ⬝ᵥ w) : IsoS A B (φ '' A) (ψ '' B) :=
  ⟨φ, ψ, rfl, rfl, fun v w => (h v w).symm⟩

def IsoC (n : ℕ) (P P₁ : Cfg) : Prop :=
  IsoS (setOf n P.1) (setOf n P.2) (setOf n P₁.1) (setOf n P₁.2)

theorem IsoC_word {n : ℕ} (w : List Gen) {c : Cfg} (hc : validC n c) :
    IsoC n c (appW w c) := by
  unfold IsoC
  rw [(appW_sem w hc).1, (appW_sem w hc).2]
  exact IsoS_pair _ _ _ _ (wE_dot n w)

theorem IsoC_transfer {n : ℕ} (w w₁ : List Gen) {P P₁ : Cfg} (hP : validC n P)
    (hP₁ : validC n P₁) (h : IsoC n P P₁) : IsoC n (appW w P) (appW w₁ P₁) :=
  IsoS_trans (IsoS_trans (IsoS_symm (IsoC_word w hP)) h) (IsoC_word w₁ hP₁)

theorem IsoC_transfer' {n : ℕ} (w w₁ : List Gen) {P P₁ : Cfg} (hP : validC n P)
    (hP₁ : validC n P₁) (h : IsoC n (appW w P) (appW w₁ P₁)) : IsoC n P P₁ :=
  IsoS_trans (IsoS_trans (IsoC_word w hP) h) (IsoS_symm (IsoC_word w₁ hP₁))

theorem Iso_iff (n : ℕ) (L L' L₁ L₁' : LL) :
    Iso (n, L, L') (n, L₁, L₁') ↔
      IsoS (setOf n (nrm n L)) (setOf n (nrm n L')) (setOf n (nrm n L₁)) (setOf n (nrm n L₁')) := by
  rw [← vecs_eq, ← vecs_eq, ← vecs_eq, ← vecs_eq]
  constructor
  · rintro ⟨-, φ, ψ, h1, h2, h3⟩
    exact ⟨φ, ψ, h1, h2, h3⟩
  · rintro ⟨φ, ψ, h1, h2, h3⟩
    exact ⟨rfl, φ, ψ, h1, h2, h3⟩

theorem word_of_iso {n r : ℕ} (φ ψ : V n ≃ₗ[ℤ] V n)
    (hdot : ∀ v w : V n, v ⬝ᵥ w = φ v ⬝ᵥ ψ w) (hE : ∀ x, φ x ∈ Er n r ↔ x ∈ Er n r) :
    ∃ w : List Gen, (∀ g ∈ w, allowed n r g) ∧ (∀ x, wE n w x = φ x) ∧
      (∀ x, wE n (w.map dualG) x = ψ x) := by
  obtain ⟨w, hw, hφ⟩ := gen_complete φ hE
  refine ⟨w, hw, hφ, fun x => ?_⟩
  exact dual_unique (wE n w) _ _ (wE_dot n w)
    (fun v u => by rw [hφ]; exact (hdot v u).symm) x

theorem appW_sets {n : ℕ} (w : List Gen) {c : Cfg} (hc : validC n c) (φ ψ : V n ≃ₗ[ℤ] V n)
    (hφ : ∀ x, wE n w x = φ x) (hψ : ∀ x, wE n (w.map dualG) x = ψ x) :
    setOf n (appW w c).1 = φ '' setOf n c.1 ∧ setOf n (appW w c).2 = ψ '' setOf n c.2 := by
  rw [(appW_sem w hc).1, (appW_sem w hc).2]
  exact ⟨Set.image_congr (fun x _ => hφ x), Set.image_congr (fun x _ => hψ x)⟩

theorem eqvS_refl {n : ℕ} (N : ℕ) (A B : Set (V n)) : eqvS N A B A B :=
  ⟨⟨subS_refl N A, subS_refl N A⟩, ⟨subS_refl N B, subS_refl N B⟩⟩

theorem eqvS_symm {n N : ℕ} {A B A' B' : Set (V n)} (h : eqvS N A B A' B') :
    eqvS N A' B' A B :=
  ⟨⟨h.1.2, h.1.1⟩, ⟨h.2.2, h.2.1⟩⟩

theorem eqvS_trans {n N : ℕ} {A B A' B' A'' B'' : Set (V n)} (h : eqvS N A B A' B')
    (h' : eqvS N A' B' A'' B'') : eqvS N A B A'' B'' :=
  ⟨⟨subS_trans h.1.1 h'.1.1, subS_trans h'.1.2 h.1.2⟩,
    ⟨subS_trans h.2.1 h'.2.1, subS_trans h'.2.2 h.2.2⟩⟩

theorem eqvC_symm {n N : ℕ} {c c' : Cfg} (h : eqvC n N c c') : eqvC n N c' c :=
  ⟨⟨h.1.2, h.1.1⟩, ⟨h.2.2, h.2.1⟩⟩

theorem eqvC_trans {n N : ℕ} {c c' c'' : Cfg} (h : eqvC n N c c') (h' : eqvC n N c' c'') :
    eqvC n N c c'' :=
  eqvC_of_sem (eqvC_valid h).1 (eqvC_valid h').2 (eqvS_trans (eqvC_sem h) (eqvC_sem h'))

theorem eqvC_appG {n N : ℕ} (g : Gen) {c c' : Cfg} (h : eqvC n N c c') :
    eqvC n N (appG g c) (appG g c') := by
  obtain ⟨hc, hc'⟩ := eqvC_valid h
  apply eqvC_of_sem (appG_valid g hc) (appG_valid g hc')
  have hs := eqvC_sem h
  show eqvS N (setOf n (c.1.map (opL g))) (setOf n (c.2.map (opL (dualG g))))
    (setOf n (c'.1.map (opL g))) (setOf n (c'.2.map (opL (dualG g))))
  rw [setOf_map_opL g hc.1, setOf_map_opL _ hc.2, setOf_map_opL g hc'.1, setOf_map_opL _ hc'.2]
  exact ⟨⟨subS_image (opE n g : V n →ₗ[ℤ] V n) hs.1.1,
      subS_image (opE n g : V n →ₗ[ℤ] V n) hs.1.2⟩,
    ⟨subS_image (opE n (dualG g) : V n →ₗ[ℤ] V n) hs.2.1,
      subS_image (opE n (dualG g) : V n →ₗ[ℤ] V n) hs.2.2⟩⟩

theorem allowed_code {n r : ℕ} {g : Gen} (h : allowed n r g) :
    ∃ m ∈ List.range (Nat.pair n (Nat.pair n 3)), decG m = g := by
  obtain ⟨i, j, b⟩ := g
  obtain ⟨h1, h2, h3, -⟩ := h
  have h1' : i < n := h1
  have h2' : j < n := h2
  have h3' : b < 3 := h3
  refine ⟨Nat.pair i (Nat.pair j b), List.mem_range.2 ?_, ?_⟩
  · have a1 : Nat.pair j b < Nat.pair n b := Nat.pair_lt_pair_left _ h2'
    have a2 : Nat.pair n b < Nat.pair n 3 := Nat.pair_lt_pair_right _ h3'
    have a3 : Nat.pair i (Nat.pair j b) < Nat.pair n (Nat.pair j b) :=
      Nat.pair_lt_pair_left _ h1'
    have a4 : Nat.pair n (Nat.pair j b) < Nat.pair n (Nat.pair n 3) :=
      Nat.pair_lt_pair_right _ (lt_trans a1 a2)
    exact lt_trans a3 a4
  · simp [decG]

theorem closed_word {n r N : ℕ} {O : List Cfg} (hO : closed n r N O) :
    ∀ w : List Gen, (∀ g ∈ w, allowed n r g) → ∀ c : Cfg, (∃ c₀ ∈ O, eqvC n N c c₀) →
      ∃ c' ∈ O, eqvC n N (appW w c) c' := by
  intro w
  induction w with
  | nil =>
    intro _ c h
    exact h
  | cons g w ih =>
    intro hw c hc
    obtain ⟨c₀, hc₀, hcc⟩ := hc
    rw [appW_cons]
    have hg : allowed n r g := hw g (by simp)
    obtain ⟨m, hm, rfl⟩ := allowed_code hg
    obtain ⟨c₁, hc₁, h1⟩ := hO c₀ hc₀ m hm hg
    exact ih (fun g' hg' => hw g' (List.mem_cons_of_mem _ hg')) _
      ⟨c₁, hc₁, eqvC_trans (eqvC_appG _ hcc) h1⟩

theorem zeroTail_sem {n r : ℕ} {L : LL} (h : zeroTail n r L) : setOf n L ⊆ Fr n r := by
  rintro _ ⟨l, hl, -, rfl⟩ t ht
  exact h l hl t (List.mem_range.2 t.2) ht

theorem zeroTail_of_sem {n r : ℕ} {L : LL} (hL : validL n L) (h : setOf n L ⊆ Fr n r) :
    zeroTail n r L := by
  intro l hl t ht hrt
  exact h ⟨l, hl, hL l hl, rfl⟩ ⟨t, List.mem_range.1 ht⟩ hrt

theorem echelon_sem {n r : ℕ} {L : LL} (hL : validL n L) (h : echelon n r L) :
    ech r (setOf n L) := by
  intro i hi
  obtain ⟨l, hl, h1, h2⟩ := h i (List.mem_range.2 hi)
  exact ⟨vecOf n l, ⟨l, hl, hL l hl, rfl⟩, h1, fun t ht => h2 t (List.mem_range.2 t.2) ht⟩

theorem echelon_of_sem {n r : ℕ} {L : LL} (hr : r ≤ n) (h : ech r (setOf n L)) :
    echelon n r L := by
  intro i hi
  have hi' := List.mem_range.1 hi
  obtain ⟨_, ⟨l, hl, -, rfl⟩, h1, h2⟩ := h ⟨i, lt_of_lt_of_le hi' hr⟩ hi'
  exact ⟨l, hl, h1, fun t ht hit => h2 ⟨t, List.mem_range.1 ht⟩ hit⟩

theorem Er_of_adapted {n r r₁ : ℕ} {B B₁ : Set (V n)} (hB : B ⊆ Fr n r) (hBe : ech r B)
    (hB₁ : B₁ ⊆ Fr n r₁) (hBe₁ : ech r₁ B₁) (φ ψ : V n ≃ₗ[ℤ] V n) (hψ : ψ '' B = B₁)
    (hdot : ∀ v w : V n, v ⬝ᵥ w = φ v ⬝ᵥ ψ w) (x : V n) :
    φ x ∈ Er n r₁ ↔ x ∈ Er n r := by
  constructor
  · intro hx
    apply perp_Er hBe
    intro b hb
    have hb₁ : ψ b ∈ B₁ := by
      rw [← hψ]
      exact ⟨b, hb, rfl⟩
    rw [hdot]
    exact dot_Er_Fr hx (hB₁ hb₁)
  · intro hx
    apply perp_Er hBe₁
    intro b₁ hb₁
    rw [← hψ] at hb₁
    obtain ⟨b, hb, rfl⟩ := hb₁
    rw [← hdot]
    exact dot_Er_Fr hx (hB hb)

-- #### The rank lemma

def emb (n r : ℕ) : (Fin (n - r) → ℤ) →ₗ[ℤ] V n where
  toFun := fun y t => if h : r ≤ (t : ℕ) then y ⟨(t : ℕ) - r, by have := t.2; omega⟩ else 0
  map_add' := fun y y' => by
    funext t
    by_cases h : r ≤ (t : ℕ) <;> simp [h]
  map_smul' := fun c y => by
    funext t
    by_cases h : r ≤ (t : ℕ) <;> simp [h]

def prj (n r : ℕ) : V n →ₗ[ℤ] (Fin (n - r) → ℤ) where
  toFun := fun x j => x ⟨r + (j : ℕ), by have := j.2; omega⟩
  map_add' := fun _ _ => rfl
  map_smul' := fun _ _ => rfl

theorem emb_apply (n r : ℕ) (y : Fin (n - r) → ℤ) (t : Fin n) :
    emb n r y t = if h : r ≤ (t : ℕ) then y ⟨(t : ℕ) - r, by have := t.2; omega⟩ else 0 := rfl

theorem prj_apply (n r : ℕ) (x : V n) (j : Fin (n - r)) :
    prj n r x j = x ⟨r + (j : ℕ), by have := j.2; omega⟩ := rfl

theorem emb_mem (n r : ℕ) (y : Fin (n - r) → ℤ) : emb n r y ∈ Er n r := by
  intro t ht
  rw [emb_apply, dif_neg (not_le.2 ht)]

theorem prj_emb (n r : ℕ) (y : Fin (n - r) → ℤ) : prj n r (emb n r y) = y := by
  funext j
  rw [prj_apply, emb_apply, dif_pos (Nat.le_add_right r j)]
  congr 1
  apply Fin.ext
  simp

theorem emb_prj {n r : ℕ} {x : V n} (hx : x ∈ Er n r) : emb n r (prj n r x) = x := by
  funext t
  rw [emb_apply]
  by_cases h : r ≤ (t : ℕ)
  · rw [dif_pos h, prj_apply]
    congr 1
    apply Fin.ext
    simp only
    omega
  · rw [dif_neg h]
    exact (hx t (not_le.1 h)).symm

theorem rank_le {n r r₁ : ℕ} (hr : r ≤ n) (hr₁ : r₁ ≤ n) (φ : V n ≃ₗ[ℤ] V n)
    (h : ∀ x, x ∈ Er n r → φ x ∈ Er n r₁) : r₁ ≤ r := by
  let F : (Fin (n - r) → ℤ) →ₗ[ℤ] (Fin (n - r₁) → ℤ) :=
    (prj n r₁).comp ((φ : V n →ₗ[ℤ] V n).comp (emb n r))
  have hinj : Function.Injective F := by
    intro y y' e
    have e' : emb n r₁ (prj n r₁ (φ (emb n r y))) = emb n r₁ (prj n r₁ (φ (emb n r y'))) :=
      congrArg (emb n r₁) e
    have a1 := emb_prj (h _ (emb_mem n r y))
    have a2 := emb_prj (h _ (emb_mem n r y'))
    have h1 : φ (emb n r y) = φ (emb n r y') := a1.symm.trans (e'.trans a2)
    have h2 := φ.injective h1
    rw [← prj_emb n r y, ← prj_emb n r y', h2]
  have := LinearMap.finrank_le_finrank_of_injective hinj
  rw [Module.finrank_fin_fun, Module.finrank_fin_fun] at this
  omega

theorem rank_eq {n r r₁ : ℕ} (hr : r ≤ n) (hr₁ : r₁ ≤ n) (φ : V n ≃ₗ[ℤ] V n)
    (h : ∀ x, φ x ∈ Er n r₁ ↔ x ∈ Er n r) : r = r₁ := by
  have h1 : r₁ ≤ r := rank_le hr hr₁ φ (fun x hx => (h x).2 hx)
  have h2 : r ≤ r₁ := rank_le hr₁ hr φ.symm (fun x hx => (h (φ.symm x)).1 (by simpa using hx))
  omega

-- #### Transfer of the structure facts

theorem F1_image {n : ℕ} {A B : Set (V n)} (φ ψ : V n ≃ₗ[ℤ] V n)
    (hdot : ∀ v w : V n, φ v ⬝ᵥ ψ w = v ⬝ᵥ w) (h : F1 A B) : F1 (φ '' A) (ψ '' B) := by
  obtain ⟨J, hJ, hx⟩ := h
  refine ⟨J, hJ, fun x => ?_⟩
  obtain ⟨y, hy, z, hz, e⟩ := hx (φ.symm x)
  refine ⟨φ y, ?_, φ z, ?_, ?_⟩
  · exact Submodule.apply_mem_span_image_of_mem_span (φ : V n →ₗ[ℤ] V n) hy
  · rintro _ ⟨b, hb, rfl⟩
    rw [hdot]
    exact hz b hb
  · rw [← map_add, ← e, map_smul]
    simp

theorem F2_image {n : ℕ} {A B : Set (V n)} (φ ψ : V n ≃ₗ[ℤ] V n)
    (hdot : ∀ v w : V n, φ v ⬝ᵥ ψ w = v ⬝ᵥ w) (h : F2 A B) : F2 (φ '' A) (ψ '' B) := by
  intro v hv hperp
  have h1 : φ.symm v ∈ Submodule.span ℤ A := by
    have := Submodule.apply_mem_span_image_of_mem_span (φ.symm : V n →ₗ[ℤ] V n) hv
    rw [Set.image_image] at this
    simpa using this
  have h2 : ∀ b ∈ B, φ.symm v ⬝ᵥ b = 0 := by
    intro b hb
    rw [← hdot, LinearEquiv.apply_symm_apply]
    exact hperp _ ⟨b, hb, rfl⟩
  have := h _ h1 h2
  simpa using this

-- #### Finitely many classes modulo `N`

theorem fin_reps {α β : Type} [Inhabited α] [Finite β] (R : Set α) (f : α → β) :
    ∃ O : List α, (∀ c ∈ O, c ∈ R) ∧ ∀ c ∈ R, ∃ c' ∈ O, f c = f c' := by
  have hfin : (f '' R).Finite := Set.toFinite _
  have : ∀ y : β, ∃ c : α, y ∈ f '' R → (c ∈ R ∧ f c = y) := by
    intro y
    by_cases hy : y ∈ f '' R
    · obtain ⟨c, hc, e⟩ := hy
      exact ⟨c, fun _ => ⟨hc, e⟩⟩
    · exact ⟨default, fun h => absurd h hy⟩
  choose g hg using this
  refine ⟨hfin.toFinset.toList.map g, ?_, ?_⟩
  · intro c hc
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hc
    exact (hg y (hfin.mem_toFinset.1 (Finset.mem_toList.1 hy))).1
  · intro c hc
    have hy : f c ∈ f '' R := ⟨c, hc, rfl⟩
    exact ⟨g (f c), List.mem_map.2 ⟨f c, Finset.mem_toList.2 (hfin.mem_toFinset.2 hy), rfl⟩,
      (hg _ hy).2.symm⟩

def resS {n : ℕ} (N : ℕ) (A : Set (V n)) : Set (Fin n → ZMod N) :=
  (fun (v : V n) (t : Fin n) => ((v t : ℤ) : ZMod N)) '' A

theorem subS_of_res {n N : ℕ} {A A' : Set (V n)} (h : resS N A = resS N A') : subS N A A' := by
  intro a ha
  have hm : (fun t : Fin n => ((a t : ℤ) : ZMod N)) ∈ resS N A' := by
    rw [← h]
    exact ⟨a, ha, rfl⟩
  obtain ⟨a', ha', e⟩ := hm
  refine ⟨a', ha', fun t => ?_⟩
  have := congrFun e t
  exact (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 this

theorem reps_exist (n N : ℕ) (hN : 0 < N) (R : Set Cfg) (hR : ∀ c ∈ R, validC n c) :
    ∃ O : List Cfg, (∀ c ∈ O, c ∈ R) ∧ ∀ c ∈ R, ∃ c' ∈ O, eqvC n N c c' := by
  have : NeZero N := ⟨hN.ne'⟩
  obtain ⟨O, h1, h2⟩ :=
    fin_reps R (fun c : Cfg => (resS N (setOf n c.1), resS N (setOf n c.2)))
  refine ⟨O, h1, fun c hc => ?_⟩
  obtain ⟨c', hc', e⟩ := h2 c hc
  have e1 : resS N (setOf n c.1) = resS N (setOf n c'.1) := congrArg Prod.fst e
  have e2 : resS N (setOf n c.2) = resS N (setOf n c'.2) := congrArg Prod.snd e
  exact ⟨c', hc', eqvC_of_sem (hR c hc) (hR c' (h1 c' hc'))
    ⟨⟨subS_of_res e1, subS_of_res e1.symm⟩, ⟨subS_of_res e2, subS_of_res e2.symm⟩⟩⟩

-- #### Soundness

theorem sound0 {n : ℕ} {P P₁ : Cfg} (hP : validC n P) (w : List Gen)
    (h : eqvC n 0 (appW w P) P₁) : IsoC n P P₁ := by
  have hs := eqvC_sem h
  have e1 : setOf n (appW w P).1 = setOf n P₁.1 :=
    Set.Subset.antisymm (subS_zero hs.1.1) (subS_zero hs.1.2)
  have e2 : setOf n (appW w P).2 = setOf n P₁.2 :=
    Set.Subset.antisymm (subS_zero hs.2.1) (subS_zero hs.2.2)
  have := IsoC_word w hP
  unfold IsoC at this ⊢
  rw [e1, e2] at this
  exact this

theorem complete0 {n : ℕ} {P P₁ : Cfg} (hP : validC n P) (hP₁ : validC n P₁)
    (h : IsoC n P P₁) : ∃ w : List Gen, eqvC n 0 (appW w P) P₁ := by
  obtain ⟨φ, ψ, h1, h2, h3⟩ := h
  obtain ⟨w, -, hφ, hψ⟩ := word_of_iso (r := 0) φ ψ h3
    (fun x => ⟨fun _ t ht => absurd ht (Nat.not_lt_zero _),
      fun _ t ht => absurd ht (Nat.not_lt_zero _)⟩)
  obtain ⟨s1, s2⟩ := appW_sets w hP φ ψ hφ hψ
  refine ⟨w, eqvC_of_sem (appW_valid w hP) hP₁ ?_⟩
  rw [s1, s2, h1, h2]
  exact eqvS_refl _ _ _

theorem sound2 {n : ℕ} {P P₁ : Cfg} (hP : validC n P) (hP₁ : validC n P₁) (k : Cert)
    (h : chkNo n P P₁ k) : ¬ IsoC n P P₁ := by
  obtain ⟨hz, he, hz₁, he₁, hcl, ⟨c₀, hc₀, hin⟩, hout⟩ := h
  intro hiso
  have hP' := appW_valid k.2.1.1 hP
  have hP₁' := appW_valid k.2.1.2 hP₁
  obtain ⟨φ, ψ, h1, h2, h3⟩ := IsoC_transfer k.2.1.1 k.2.1.2 hP hP₁ hiso
  have hE := Er_of_adapted (zeroTail_sem hz) (echelon_sem hP'.2 he) (zeroTail_sem hz₁)
    (echelon_sem hP₁'.2 he₁) φ ψ h2 h3
  obtain ⟨w, hw, hφ, hψ⟩ := word_of_iso φ ψ h3 hE
  obtain ⟨s1, s2⟩ := appW_sets w hP' φ ψ hφ hψ
  have e : eqvC n k.2.2.1.2 (appW w (appW k.2.1.1 P)) (appW k.2.1.2 P₁) := by
    apply eqvC_of_sem (appW_valid w hP') hP₁'
    rw [s1, s2, h1, h2]
    exact eqvS_refl _ _ _
  obtain ⟨c', hc', hcc'⟩ := closed_word hcl w hw _ ⟨c₀, hc₀, hin⟩
  exact hout c' hc' (eqvC_trans (eqvC_symm e) hcc')

theorem sound7 {n : ℕ} {P P₁ : Cfg} (hP : validC n P) (hP₁ : validC n P₁) (k : Cert)
    (h : chkRank n P P₁ k) : ¬ IsoC n P P₁ := by
  obtain ⟨hne, hr, hr₁, hz, he, hz₁, he₁⟩ := h
  intro hiso
  have hP' := appW_valid k.2.1.1 hP
  have hP₁' := appW_valid k.2.1.2 hP₁
  obtain ⟨φ, ψ, h1, h2, h3⟩ := IsoC_transfer k.2.1.1 k.2.1.2 hP hP₁ hiso
  have hE := Er_of_adapted (zeroTail_sem hz) (echelon_sem hP'.2 he) (zeroTail_sem hz₁)
    (echelon_sem hP₁'.2 he₁) φ ψ h2 h3
  exact hne (rank_eq hr hr₁ φ hE)

theorem RPL_cfg (Ψ : Code) (h : IsRootDatum Ψ) : RPL Ψ.1 (cfgOf Ψ).1 (cfgOf Ψ).2 := by
  have := RPs_of_rootDatum Ψ h
  rw [vecs_eq, vecs_eq] at this
  exact (RPL_iff (nrm_valid _ _) (nrm_valid _ _)).2 this

-- #### Totality

theorem noPart_or (n : ℕ) (L L' : LL) :
    RPL n L L' ∨ (∃ b, noPartB n L L' b) ∨ (∃ a, noPartA n L L' a) := by
  by_cases h1 : ∀ b ∈ L', ∃ a ∈ L, pairOK n L L' a b
  · by_cases h2 : ∀ a ∈ L, ∃ b ∈ L', pairOK n L L' a b
    · exact Or.inl ⟨h1, h2⟩
    · push Not at h2
      obtain ⟨a, ha, h⟩ := h2
      exact Or.inr (Or.inr ⟨a, ha, h⟩)
  · push Not at h1
    obtain ⟨b, hb, h⟩ := h1
    exact Or.inr (Or.inl ⟨b, hb, h⟩)

theorem adapt {n : ℕ} {P : Cfg} (hP : validC n P) :
    ∃ (w : List Gen) (r : ℕ), r ≤ n ∧ zeroTail n r (appW w P).2 ∧
      echelon n r (appW w P).2 := by
  obtain ⟨w', r, hr, h1, h2⟩ := triang (setOf n P.2) n 0 (Nat.zero_add n) []
    (fun i hi => absurd hi (Nat.not_lt_zero _))
  refine ⟨w'.map dualG, r, hr, ?_, ?_⟩
  · apply zeroTail_of_sem (appW_valid _ hP).2
    rw [(appW_sem _ hP).2, map_dualG_dualG]
    rintro _ ⟨b, hb, rfl⟩ t ht
    exact h1 b hb t ht
  · apply echelon_of_sem hr
    rw [(appW_sem _ hP).2, map_dualG_dualG]
    intro i hi
    obtain ⟨b, hb, h3, h4⟩ := h2 i hi
    exact ⟨_, ⟨b, hb, rfl⟩, h3, h4⟩

theorem no_cert {n : ℕ} {P P₁ : Cfg} (hP : validC n P) (hP₁ : validC n P₁)
    (hR : RPs (setOf n P.1) (setOf n P.2)) (hR₁ : RPs (setOf n P₁.1) (setOf n P₁.2))
    (hiso : ¬ IsoC n P P₁) (w w₁ : List Gen) (r : ℕ)
    (hz : zeroTail n r (appW w P).2) (he : echelon n r (appW w P).2)
    (hz₁ : zeroTail n r (appW w₁ P₁).2) (he₁ : echelon n r (appW w₁ P₁).2) :
    ∃ (N : ℕ) (O : List Cfg), closed n r N O ∧ (∃ c ∈ O, eqvC n N (appW w P) c) ∧
      ∀ c ∈ O, ¬ eqvC n N (appW w₁ P₁) c := by
  have hP' := appW_valid w hP
  have hP₁' := appW_valid w₁ hP₁
  obtain ⟨sA, sB⟩ := appW_sem w hP
  obtain ⟨sA₁, sB₁⟩ := appW_sem w₁ hP₁
  have f1 : F1 (setOf n (appW w P).1) (setOf n (appW w P).2) := by
    rw [sA, sB]
    exact F1_image _ _ (wE_dot n w) (F1_of_RPs (setOf_finite n _) hR.1)
  have f2 : F2 (setOf n (appW w P).1) (setOf n (appW w P).2) := by
    rw [sA, sB]
    exact F2_image _ _ (wE_dot n w) (F2_of_RPs (setOf_finite n _) hR.2)
  have f1' : F1 (setOf n (appW w₁ P₁).1) (setOf n (appW w₁ P₁).2) := by
    rw [sA₁, sB₁]
    exact F1_image _ _ (wE_dot n w₁) (F1_of_RPs (setOf_finite n _) hR₁.1)
  have f2' : F2 (setOf n (appW w₁ P₁).1) (setOf n (appW w₁ P₁).2) := by
    rw [sA₁, sB₁]
    exact F2_image _ _ (wE_dot n w₁) (F2_of_RPs (setOf_finite n _) hR₁.2)
  obtain ⟨N, hN, hlift⟩ := lift_iso (setOf_finite n _) (setOf_finite n _) (setOf_finite n _)
    (setOf_finite n _) (zeroTail_sem hz) (echelon_sem hP'.2 he) (zeroTail_sem hz₁)
    (echelon_sem hP₁'.2 he₁) f1 f2 f1' f2'
  let R : Set Cfg := {c | ∃ w₂ : List Gen, (∀ g ∈ w₂, allowed n r g) ∧ c = appW w₂ (appW w P)}
  have hRv : ∀ c ∈ R, validC n c := by
    rintro _ ⟨w₂, -, rfl⟩
    exact appW_valid w₂ hP'
  obtain ⟨O, hO1, hO2⟩ := reps_exist n N hN R hRv
  refine ⟨N, O, ?_, ?_, ?_⟩
  · intro c hc m hm hal
    obtain ⟨w₂, hw₂, rfl⟩ := hO1 c hc
    apply hO2
    refine ⟨w₂ ++ [decG m], ?_, ?_⟩
    · intro g hg
      rcases List.mem_append.1 hg with h | h
      · exact hw₂ g h
      · rw [List.mem_singleton.1 h]
        exact hal
    · rw [appW_append]
      rfl
  · exact hO2 _ ⟨[], fun g hg => by simp at hg, rfl⟩
  · intro c hc heq
    obtain ⟨w₂, hw₂, rfl⟩ := hO1 c hc
    apply hiso
    apply IsoC_transfer' w w₁ hP hP₁
    have hs := eqvS_symm (eqvC_sem heq)
    rw [(appW_sem w₂ hP').1, (appW_sem w₂ hP').2] at hs
    exact hlift (wE n w₂) (wE n (w₂.map dualG)) (wE_dot n w₂) (wE_Er hw₂) hs

theorem total {n : ℕ} {P P₁ : Cfg} (hP : validC n P) (hP₁ : validC n P₁) :
    ∃ k : Cert, (k.1 = 0 ∧ eqvC n 0 (appW k.2.1.1 P) P₁) ∨ (k.1 = 2 ∧ chkNo n P P₁ k) ∨
      (k.1 = 3 ∧ noPartB n P.1 P.2 k.2.2.2.2) ∨ (k.1 = 4 ∧ noPartA n P.1 P.2 k.2.2.2.2) ∨
      (k.1 = 5 ∧ noPartB n P₁.1 P₁.2 k.2.2.2.2) ∨ (k.1 = 6 ∧ noPartA n P₁.1 P₁.2 k.2.2.2.2) ∨
      (k.1 = 7 ∧ chkRank n P P₁ k) := by
  rcases noPart_or n P.1 P.2 with hR | ⟨b, hb⟩ | ⟨a, ha⟩
  · rcases noPart_or n P₁.1 P₁.2 with hR₁ | ⟨b, hb⟩ | ⟨a, ha⟩
    · by_cases hiso : IsoC n P P₁
      · obtain ⟨w, hw⟩ := complete0 hP hP₁ hiso
        exact ⟨(0, (w, []), (0, 0), [], []), Or.inl ⟨rfl, hw⟩⟩
      · obtain ⟨w, r, hr, hz, he⟩ := adapt hP
        obtain ⟨w₁, r₁, hr₁, hz₁, he₁⟩ := adapt hP₁
        by_cases hrr : r = r₁
        · subst hrr
          obtain ⟨N, O, h1, h2, h3⟩ := no_cert hP hP₁ ((RPL_iff hP.1 hP.2).1 hR)
            ((RPL_iff hP₁.1 hP₁.2).1 hR₁) hiso w w₁ r hz he hz₁ he₁
          exact ⟨(2, (w, w₁), (r, N), O, []),
            Or.inr (Or.inl ⟨rfl, hz, he, hz₁, he₁, h1, h2, h3⟩)⟩
        · exact ⟨(7, (w, w₁), (r, r₁), [], []),
            Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
              ⟨rfl, hrr, hr, hr₁, hz, he, hz₁, he₁⟩)))))⟩
    · exact ⟨(5, ([], []), (0, 0), [], b),
        Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, hb⟩))))⟩
    · exact ⟨(6, ([], []), (0, 0), [], a),
        Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, ha⟩)))))⟩
  · exact ⟨(3, ([], []), (0, 0), [], b), Or.inr (Or.inr (Or.inl ⟨rfl, hb⟩))⟩
  · exact ⟨(4, ([], []), (0, 0), [], a), Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, ha⟩)))⟩

theorem tot (x : Code × Code) : ∃ k : Cert, chk x k := by
  obtain ⟨⟨n, L, L'⟩, ⟨n₁, L₁, L₁'⟩⟩ := x
  by_cases hn : n = n₁
  · subst hn
    obtain ⟨k, hk⟩ := total (n := n) (P := cfgOf (n, L, L')) (P₁ := cfgOf (n, L₁, L₁'))
      ⟨nrm_valid _ _, nrm_valid _ _⟩ ⟨nrm_valid _ _, nrm_valid _ _⟩
    refine ⟨k, ?_⟩
    rcases hk with h | h | h | h | h | h | h
    · exact Or.inl ⟨h.1, rfl, h.2⟩
    · exact Or.inr (Or.inr (Or.inl ⟨h.1, rfl, h.2⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨h.1, rfl, h.2⟩))))))
  · exact ⟨(1, ([], []), (0, 0), [], []), Or.inr (Or.inl ⟨rfl, hn⟩)⟩

theorem snd (Ψ Ψ₁ : Code) (h : IsRootDatum Ψ) (h₁ : IsRootDatum Ψ₁) (k : Cert)
    (hk : chk (Ψ, Ψ₁) k) : k.1 = 0 ↔ Iso Ψ Ψ₁ := by
  have hR := RPL_cfg Ψ h
  have hR₁ := RPL_cfg Ψ₁ h₁
  obtain ⟨n, L, L'⟩ := Ψ
  obtain ⟨n₁, L₁, L₁'⟩ := Ψ₁
  have hv : validC n (cfgOf (n, L, L')) := ⟨nrm_valid _ _, nrm_valid _ _⟩
  have hv₁ : validC n₁ (cfgOf (n₁, L₁, L₁')) := ⟨nrm_valid _ _, nrm_valid _ _⟩
  rcases hk with ⟨h0, hn, he⟩ | ⟨h0, hn⟩ | ⟨h0, hn, hc⟩ | ⟨h0, hc⟩ | ⟨h0, hc⟩ | ⟨h0, hc⟩ |
    ⟨h0, hc⟩ | ⟨h0, hn, hc⟩
  · have hn' : n = n₁ := hn
    subst hn'
    exact ⟨fun _ => (Iso_iff n L L' L₁ L₁').2 (sound0 hv _ he), fun _ => h0⟩
  · have hn' : n ≠ n₁ := hn
    exact ⟨fun e => by omega, fun hi => absurd hi.1 hn'⟩
  · have hn' : n = n₁ := hn
    subst hn'
    have hno := sound2 hv hv₁ k hc
    exact ⟨fun e => by omega, fun hi => absurd ((Iso_iff n L L' L₁ L₁').1 hi) hno⟩
  · obtain ⟨a, ha, hp⟩ := hR.1 _ hc.1
    exact absurd hp (hc.2 a ha)
  · obtain ⟨b, hb, hp⟩ := hR.2 _ hc.1
    exact absurd hp (hc.2 b hb)
  · obtain ⟨a, ha, hp⟩ := hR₁.1 _ hc.1
    exact absurd hp (hc.2 a ha)
  · obtain ⟨b, hb, hp⟩ := hR₁.2 _ hc.1
    exact absurd hp (hc.2 b hb)
  · have hn' : n = n₁ := hn
    subst hn'
    have hno := sound7 hv hv₁ k hc
    exact ⟨fun e => by omega, fun hi => absurd ((Iso_iff n L L' L₁ L₁').1 hi) hno⟩

end RD

theorem OMA.solution : type_of% @OMA.S_mo_256508.main := by
  exact RD.main_aux RD.tot RD.snd
