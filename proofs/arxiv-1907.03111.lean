import OMAStatements.S_arxiv_1907_03111

namespace OMA.P1907

open Cardinal Set OMA.S_arxiv_1907_03111

universe u

lemma dn_mono {κ lam : Cardinal.{u}} {r r' : Maps κ lam → Maps κ lam → Prop}
    (h : ∀ f g, r f g → r' f g) (hr : ∀ f, r f f) :
    dominatingNumber r' ≤ dominatingNumber r := by
  unfold dominatingNumber
  apply csInf_le_csInf'
  · exact ⟨_, Set.univ, rfl, fun f => ⟨f, trivial, hr f⟩⟩
  · rintro c ⟨F, rfl, hF⟩
    refine ⟨F, rfl, fun f => ?_⟩
    obtain ⟨g, hg, hfg⟩ := hF f
    exact ⟨g, hg, h _ _ hfg⟩

instance idx_nonempty {c : Cardinal.{u}} [h : Fact (ℵ₀ ≤ c)] : Nonempty (Idx c) := by
  rw [← mk_ne_zero_iff, mk_ord_toType]
  exact ne_of_gt (lt_of_lt_of_le aleph0_pos h.out)

lemma iio_lt {c : Cardinal.{u}} (i : Idx c) : #(Iio i) < c := by
  simpa using mk_Iio_lt i

/-- a map with unbounded fibers -/
lemma exists_pi {lam : Cardinal.{u}} (hl : ℵ₀ ≤ lam) :
    ∃ π : Idx lam → Idx lam, ∀ x b, ∃ a, b ≤ a ∧ π a = x := by
  have hcard : #(Idx lam × Idx lam) = #(Idx lam) := by
    rw [mk_prod, lift_id, mk_ord_toType, mul_eq_self hl]
  obtain ⟨e⟩ := Cardinal.eq.1 hcard
  refine ⟨fun a => (e.symm a).1, fun x b => ?_⟩
  by_contra hcon
  push Not at hcon
  have hinj : Function.Injective (fun y : Idx lam => (⟨e (x, y), mem_Iio.2 (by
      by_contra hle
      exact hcon _ (not_lt.1 hle) (by simp))⟩ : Iio b)) := by
    intro y1 y2 hy
    simp only [Subtype.mk.injEq, EmbeddingLike.apply_eq_iff_eq, Prod.mk.injEq, true_and] at hy
    exact hy
  have := mk_le_of_injective hinj
  rw [mk_ord_toType] at this
  exact absurd (iio_lt b) (not_lt.2 this)

lemma lam_le {κ lam : Cardinal.{u}} (hk : ℵ₀ ≤ κ) (hl : ℵ₀ ≤ lam) (F : Set (Maps κ lam))
    (hF : ∀ f, ∃ g ∈ F, tailLE f g) : lam < #F := by
  have : NoMaxOrder (Idx κ) := Cardinal.noMaxOrder hk
  have : Fact (ℵ₀ ≤ κ) := ⟨hk⟩
  by_contra hle
  push Not at hle
  obtain ⟨π, hπ⟩ := exists_pi hl
  have hne : Nonempty F := by
    obtain ⟨g, hg, -⟩ := hF (fun _ => Classical.arbitrary _)
    exact ⟨⟨g, hg⟩⟩
  have hle' : #F ≤ #(Idx lam) := by rwa [mk_ord_toType]
  obtain ⟨ι⟩ := hle'
  set s : Idx lam → F := Function.invFun ι with hs
  have hsurj : Function.Surjective s := Function.invFun_surjective ι.injective
  let f : Maps κ lam := fun a => Order.succ ((s (π a)).1 a)
  obtain ⟨g, hg, b, hb⟩ := hF f
  obtain ⟨x, hx⟩ := hsurj ⟨g, hg⟩
  obtain ⟨a, hba, hax⟩ := hπ x b
  have h1 := hb a hba
  have h2 : f a = Order.succ (g a) := by
    simp only [f, hax, hx]
  rw [h2] at h1
  exact absurd (Order.lt_succ (g a)) (not_lt.2 h1)

lemma every_le_tail {κ lam : Cardinal.{u}} (hk : ℵ₀ ≤ κ) (hl : ℵ₀ ≤ lam) :
    dominatingNumber (κ := κ) (lam := lam) (· ≤ ·) ≤ dominatingNumber (tailLE (κ := κ) (lam := lam)) := by
  have : Fact (ℵ₀ ≤ lam) := ⟨hl⟩
  have hne : {c | ∃ F : Set (Maps κ lam), #F = c ∧ ∀ f, ∃ g ∈ F, tailLE f g}.Nonempty :=
    ⟨_, Set.univ, rfl, fun f => ⟨f, trivial, ⟨Classical.arbitrary _, fun _ _ => le_rfl⟩⟩⟩
  obtain ⟨F, hFc, hF⟩ := csInf_mem hne
  obtain ⟨π, hπ⟩ := exists_pi hl
  choose ch hch1 hch2 using hπ
  let H : F × Idx lam → Maps κ lam := fun p x => p.1.1 (ch x p.2)
  have hdom : ∀ f, ∃ g ∈ range H, f ≤ g := by
    intro f
    obtain ⟨g, hg, b, hb⟩ := hF (fun a => f (π a))
    refine ⟨H (⟨g, hg⟩, b), mem_range_self _, fun x => ?_⟩
    have := hb (ch x b) (hch1 x b)
    simp only [hch2] at this
    exact this
  have hlt := lam_le hk hl F hF
  unfold dominatingNumber
  rw [← hFc]
  refine le_trans (csInf_le' ⟨range H, rfl, hdom⟩) ?_
  refine le_trans mk_range_le ?_
  rw [mk_prod, lift_id, lift_id, mk_ord_toType]
  rw [mul_eq_left (hl.trans hlt.le) hlt.le (ne_of_gt (lt_of_lt_of_le aleph0_pos hl))]

lemma tail_le_small {κ lam : Cardinal.{u}} (h : κ ≤ lam.ord.cof) (f g : Maps κ lam)
    (hfg : smallLE f g) : tailLE f g := by
  unfold smallLE at hfg
  by_contra hcon
  have hcof : IsCofinal {a | g a < f a} := by
    intro b
    unfold tailLE at hcon
    push Not at hcon
    obtain ⟨a, hba, ha⟩ := hcon b
    exact ⟨a, ha, hba⟩
  have := Order.cof_le hcof
  rw [Ordinal.cof_toType] at this
  exact absurd (hfg.trans_le h) (not_lt.2 this)

theorem sol : ∀ (κ lam : Cardinal.{u}), κ.IsRegular → κ ≤ lam →
    dominatingNumber (κ := κ) (lam := lam) (· ≤ ·) = dominatingNumber (tailLE (κ := κ) (lam := lam)) ∧
      (κ ≤ lam.ord.cof → dominatingNumber (smallLE (κ := κ) (lam := lam)) =
        dominatingNumber (tailLE (κ := κ) (lam := lam))) := by
  intro κ lam hreg hkl
  have hk : ℵ₀ ≤ κ := hreg.aleph0_le
  have hl : ℵ₀ ≤ lam := hk.trans hkl
  have hκpos : (0 : Cardinal) < κ := lt_of_lt_of_le aleph0_pos hk
  have : Fact (ℵ₀ ≤ lam) := ⟨hl⟩
  have e1 : dominatingNumber (κ := κ) (lam := lam) (· ≤ ·) = dominatingNumber (tailLE (κ := κ) (lam := lam)) := by
    apply le_antisymm (every_le_tail hk hl)
    apply dn_mono
    · intro f g hfg
      exact ⟨Classical.arbitrary _, fun a _ => hfg a⟩
    · intro f; exact le_rfl
  refine ⟨e1, fun hcof => le_antisymm ?_ ?_⟩
  · rw [← e1]
    apply dn_mono
    · intro f g hfg
      unfold smallLE
      have : {a | g a < f a} = ∅ := by
        ext a; simp only [mem_setOf_eq, mem_empty_iff_false, iff_false, not_lt]; exact hfg a
      rw [this, mk_emptyCollection]; exact hκpos
    · intro f; exact le_rfl
  · apply dn_mono
    · exact tail_le_small hcof
    · intro f
      unfold smallLE
      have : {a | f a < f a} = ∅ := by
        ext a; simp
      rw [this, mk_emptyCollection]; exact hκpos

end OMA.P1907

theorem OMA.solution : type_of% @OMA.S_arxiv_1907_03111.main := by
  exact OMA.P1907.sol
