import FormalConjectures.ErdosProblems.«687»

/-!
# A negative moment estimate for prime residue coverings

Write P for the primorial of x. Take the arithmetic signal gcd(t,P)^(-P),
convolve over one period with the one-sided kernel 2^(-j), then take
the unnormalized negative q-th moment M(q). We show

    2^((Y−2)q) ≤ M(q) ≤ 2^(Yq+2x)    (Y ≥ 2).

Thus the binary order of the integer part of M(x), divided by x, has
bounded additive error. This gives an explicit rational computation,
even for the stronger asymptotic equivalence. The period is large.
The estimate does not settle the conjectured power growth.

The CRT construction uses the upstream witness method for the primorial
bound and the additive inverse argument of our Erdos452 submission.
-/

open Finset Filter Asymptotics
namespace SieveMoment

def signal (P t : ℕ) : ℚ := ((t.gcd P : ℚ)⁻¹)^P
def smooth (P a : ℕ) : ℚ :=
  ∑ j ∈ range P, (1/2:ℚ)^j * signal P (a+(j+1))
def moment (x q : ℕ) : ℚ :=
  ∑ a ∈ range (primorial x), ((smooth (primorial x) a)⁻¹)^q
def order (x q : ℕ) := Nat.log 2 ⌊moment x q⌋₊
def estimate (x : ℕ) := order x x / x

def opp (p z : ℕ) := p - z % p
lemma opp_dvd (p z : ℕ) (hp : 0 < p) : p ∣ z + opp p z := by
  have h := (Nat.mod_lt z hp).le
  rw [Nat.dvd_iff_mod_eq_zero,← Nat.mod_add_mod,opp,Nat.add_sub_of_le h,Nat.mod_self]

lemma bounded (x : ℕ) : BddAbove {y : ℕ | Green46.IsCoveredByResidues x y} :=
  ⟨primorial x,fun _ h => (Erdos687.lt_primorial_of_isCoveredByResidues h).le⟩

lemma achieve (x : ℕ) : Green46.IsCoveredByResidues x (Erdos687.Y x) := by
  refine Nat.sSup_mem (s:={y | Green46.IsCoveredByResidues x y}) ⟨0,?_⟩ (bounded x)
  exact ⟨fun _ => 0,fun m hm => by simp at hm⟩

lemma lt_per (x : ℕ) : Erdos687.Y x < primorial x :=
  Erdos687.lt_primorial_of_isCoveredByResidues (achieve x)

lemma linear (x : ℕ) : x - 1 ≤ Erdos687.Y x := by
  apply le_csSup (bounded x)
  refine ⟨fun p => opp p 1,fun m hm => ?_⟩
  obtain ⟨h1,h2⟩ := mem_Icc.mp hm
  obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd (show m+1 ≠ 1 by omega)
  have hl := Nat.le_of_dvd (by omega) hd
  refine ⟨p,by omega,hp,Nat.ModEq.add_left_cancel' 1 ?_⟩
  exact (Nat.modEq_zero_iff_dvd.mpr (by rwa [add_comm])).trans
    (Nat.modEq_zero_iff_dvd.mpr (opp_dvd p 1 hp.pos)).symm

lemma witness (x : ℕ) :
    ∃ a < primorial x, ∀ j < Erdos687.Y x, 2 ≤ (a + (j+1)).gcd (primorial x) := by
  obtain ⟨r,hr⟩ := achieve x
  let t := (range (x+1)).filter Nat.Prime
  have nz : ∀ p ∈ t, (fun p : ℕ => p) p ≠ 0 := fun p h => (mem_filter.mp h).2.ne_zero
  have pp : Set.Pairwise (t : Set ℕ) (Function.onFun Nat.Coprime fun p : ℕ => p) :=
    fun _ hi _ hj h => (Nat.coprime_primes (mem_filter.mp hi).2 (mem_filter.mp hj).2).mpr h
  let a := Nat.chineseRemainderOfFinset (fun p => opp p (r p)) (fun p => p) t nz pp
  refine ⟨a.val,Nat.chineseRemainderOfFinset_lt_prod _ _ nz pp,fun j hj => ?_⟩
  obtain ⟨p,hl,hp,he⟩ := hr (j+1) (mem_Icc.mpr ⟨by omega,hj⟩)
  have ht : p ∈ t := mem_filter.mpr ⟨mem_range.mpr (by omega),hp⟩
  have hd : p ∣ a.val + (j+1) := by
    rw [add_comm]
    exact Nat.modEq_zero_iff_dvd.mp ((he.add (a.property p ht)).trans
      (Nat.modEq_zero_iff_dvd.mpr (opp_dvd _ _ hp.pos)))
  exact hp.two_le.trans (Nat.le_of_dvd (Nat.gcd_pos_of_pos_right _ (primorial_pos x))
    (Nat.dvd_gcd hd (hp.dvd_primorial_iff.mpr hl)))

lemma escape (x a : ℕ) :
    ∃ j ≤ Erdos687.Y x, (a + (j+1)).gcd (primorial x) = 1 := by
  by_contra! h
  have hc : Green46.IsCoveredByResidues x (Erdos687.Y x + 1) := by
    refine ⟨fun p => opp p a,fun m hm => ?_⟩
    obtain ⟨h1,h2⟩ := mem_Icc.mp hm
    have hn : ¬Nat.Coprime (a+m) (primorial x) := by
      have h' := h (m-1) (by omega)
      rw [Nat.sub_add_cancel h1] at h'
      exact h'
    obtain ⟨p,hp,hd,hP⟩ := Nat.Prime.not_coprime_iff_dvd.mp hn
    refine ⟨p,hp.dvd_primorial_iff.mp hP,hp,Nat.ModEq.add_left_cancel' a ?_⟩
    exact (Nat.modEq_zero_iff_dvd.mpr hd).trans (Nat.modEq_zero_iff_dvd.mpr
      (opp_dvd p a hp.pos)).symm
  exact Nat.not_succ_le_self _ (show Erdos687.Y x + 1 ≤ Erdos687.Y x from
    le_csSup (bounded x) hc)

lemma sig_pos {P : ℕ} (hP : 0 < P) (t : ℕ) : 0 < signal P t := by
  have h := Nat.gcd_pos_of_pos_right t hP
  unfold signal
  positivity

lemma sig_le {P : ℕ} (hP : 0 < P) (t : ℕ) : signal P t ≤ 1 := by
  have h1 : (1:ℚ) ≤ t.gcd P := by exact_mod_cast Nat.gcd_pos_of_pos_right t hP
  unfold signal
  exact pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ h1)

lemma sig_small {P t : ℕ} (h : 2 ≤ t.gcd P) : signal P t ≤ (1/2:ℚ)^P := by
  have hc : (2:ℚ) ≤ t.gcd P := by exact_mod_cast h
  unfold signal
  have he := one_div_le_one_div_of_le (by norm_num : (0:ℚ) < 2) hc
  rw [one_div,one_div] at he
  rw [one_div]
  exact pow_le_pow_left₀ (by positivity) he _

lemma geom_le (m : ℕ) : ∑ k ∈ range m, (1/2:ℚ)^k ≤ 2 := by
  linarith [geom_sum_mul (1/2:ℚ) m, show 0 ≤ (1/2:ℚ)^m by positivity]

lemma smooth_lower (x a : ℕ) :
    (1/2:ℚ)^(Erdos687.Y x) ≤ smooth (primorial x) a := by
  obtain ⟨j,hj,e⟩ := escape x a
  have hjp := hj.trans_lt (lt_per x)
  calc
    _ ≤ (1/2:ℚ)^j := pow_le_pow_of_le_one (by norm_num) (by norm_num) hj
    _ = (1/2:ℚ)^j * signal (primorial x) (a+(j+1)) := by simp [signal,e]
    _ ≤ _ := single_le_sum (f:=fun k => (1/2:ℚ)^k * signal (primorial x) (a+(k+1)))
      (fun _ _ => mul_nonneg (by positivity) (sig_pos (primorial_pos _) _).le)
      (mem_range.mpr hjp)

lemma smooth_pos (x a : ℕ) : 0 < smooth (primorial x) a :=
  lt_of_lt_of_le (by positivity) (smooth_lower x a)

lemma smooth_upper (x : ℕ) :
    ∃ a < primorial x, smooth (primorial x) a ≤ 4 * (1/2:ℚ)^(Erdos687.Y x) := by
  obtain ⟨a,ha,h⟩ := witness x
  refine ⟨a,ha,?_⟩
  let P := primorial x
  let y := Erdos687.Y x
  let f (j : ℕ) := (1/2:ℚ)^j * signal P (a+(j+1))
  have hy : y < P := lt_per x
  change ∑ j ∈ range P, f j ≤ 4 * (1/2:ℚ)^y
  have eq := sum_range_add f y (P-y)
  rw [Nat.add_sub_of_le hy.le] at eq
  have h1 : ∑ j ∈ range y, f j ≤ 2 * (1/2:ℚ)^y := by
    calc
      _ ≤ ∑ j ∈ range y, (1/2:ℚ)^j * (1/2:ℚ)^y := by
        refine sum_le_sum fun j hj => mul_le_mul_of_nonneg_left ?_ (by positivity)
        exact (sig_small (h j (mem_range.mp hj))).trans
          (pow_le_pow_of_le_one (by norm_num) (by norm_num) hy.le)
      _ ≤ _ := by
        rw [← sum_mul]
        exact mul_le_mul_of_nonneg_right (geom_le _) (by positivity)
  have h2 : ∑ j ∈ range (P-y), f (y+j) ≤ (1/2:ℚ)^y * 2 := by
    calc
      _ ≤ ∑ j ∈ range (P-y), (1/2:ℚ)^y * (1/2:ℚ)^j := by
        refine sum_le_sum fun j _ => ?_
        rw [← pow_add]
        exact mul_le_of_le_one_right (by positivity) (sig_le (primorial_pos x) _)
      _ ≤ _ := by
        rw [← mul_sum]
        exact mul_le_mul_of_nonneg_left (geom_le _) (by positivity)
  linarith only [eq,h1,h2]

theorem moment_upper (x q : ℕ) : moment x q ≤ (2:ℚ)^(Erdos687.Y x * q + 2*x) := by
  have h1 (a : ℕ) : (smooth (primorial x) a)⁻¹ ≤ (2:ℚ)^(Erdos687.Y x) := by
    have h := one_div_le_one_div_of_le (show 0 < (1/2:ℚ)^(Erdos687.Y x) by positivity)
      (smooth_lower x a)
    simpa [one_div] using h
  have hP : (primorial x:ℚ) ≤ (2:ℚ)^(2*x) := by
    rw [pow_mul,show (2:ℚ)^2=4 by norm_num]
    exact_mod_cast primorial_le_four_pow x
  calc
    _ ≤ ∑ _a ∈ range (primorial x), ((2:ℚ)^Erdos687.Y x)^q :=
      sum_le_sum fun a _ => pow_le_pow_left₀ (inv_nonneg.mpr (smooth_pos x a).le) (h1 a) _
    _ ≤ _ := by
      rw [sum_const,card_range,nsmul_eq_mul,← pow_mul,pow_add,mul_comm]
      exact mul_le_mul_of_nonneg_left hP (by positivity)

theorem moment_lower (x q : ℕ) (hx : 3 ≤ x) :
    (2:ℚ)^((Erdos687.Y x - 2)*q) ≤ moment x q := by
  obtain ⟨a,ha,h⟩ := smooth_upper x
  have hy : 2 ≤ Erdos687.Y x := by have := linear x; omega
  have h1 : (2:ℚ)^(Erdos687.Y x - 2) ≤ (smooth (primorial x) a)⁻¹ := by
    rw [le_inv_comm₀ (by positivity) (smooth_pos x a)]
    refine h.trans (le_of_eq ?_)
    rw [one_div,inv_pow,← show Erdos687.Y x - 2 + 2 = Erdos687.Y x from
      Nat.sub_add_cancel hy, Nat.add_sub_cancel, pow_add]
    field_simp
    ring
  rw [pow_mul]
  refine (pow_le_pow_left₀ (by positivity) h1 q).trans ?_
  exact single_le_sum (f:=fun i => ((smooth (primorial x) i)⁻¹)^q)
    (fun i _ => pow_nonneg (inv_nonneg.mpr (smooth_pos x i).le) _) (mem_range.mpr ha)

theorem order_bounds (x q : ℕ) (hx : 3 ≤ x) :
    (Erdos687.Y x - 2) * q ≤ order x q ∧ order x q ≤ Erdos687.Y x * q + 2*x := by
  constructor
  · apply Nat.le_log_of_pow_le (by decide)
    apply Nat.le_floor
    push_cast
    exact moment_lower x q hx
  · have h : ⌊moment x q⌋₊ ≤ 2^(Erdos687.Y x * q + 2*x) := by
      apply Nat.floor_le_of_le
      push_cast
      exact moment_upper x q
    have l := Nat.log_mono_right (b:=2) h
    rw [Nat.log_pow (by decide)] at l
    exact l

/-- The first negative moment alone already suffices for constant factors. -/
theorem first_moment (x : ℕ) (hx : 3 ≤ x) :
    Erdos687.Y x - 2 ≤ order x 1 ∧ order x 1 ≤ 3 * Erdos687.Y x + 2 := by
  have := linear x
  have := order_bounds x 1 hx
  omega

theorem accuracy (x : ℕ) (hx : 3 ≤ x) :
    Erdos687.Y x ≤ estimate x + 2 ∧ estimate x ≤ Erdos687.Y x + 2 := by
  have hx' : 0 < x := by omega
  obtain ⟨l,u⟩ := order_bounds x x hx
  have le := (Nat.le_div_iff_mul_le hx').mpr l
  have ge : order x x / x ≤ Erdos687.Y x + 2 := by
    refine (Nat.div_le_div_right u).trans ?_
    rw [← add_mul, Nat.mul_div_cancel _ hx']
  unfold estimate
  omega

theorem equiv : (fun x : ℕ => (Erdos687.Y x : ℝ)) ~[atTop]
    (fun x => (estimate x:ℝ)) := by
  refine isLittleO_iff.mpr ?_
  intro c hc
  filter_upwards [eventually_ge_atTop (⌈2/c⌉₊+3)] with x hx
  obtain ⟨l,u⟩ := accuracy x (by omega)
  have h := linear x
  have hmin : ⌈2/c⌉₊ ≤ estimate x := by omega
  have h2 : 2/c ≤ (estimate x:ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hmin)
  rw [div_le_iff₀ hc,mul_comm] at h2
  have l' : (Erdos687.Y x:ℝ) ≤ estimate x + 2 := by exact_mod_cast l
  have u' : (estimate x:ℝ) ≤ Erdos687.Y x + 2 := by exact_mod_cast u
  simp only [Pi.sub_apply,Real.norm_eq_abs,abs_of_nonneg (show (0:ℝ) ≤ estimate x by positivity)]
  exact le_trans (abs_le.mpr ⟨by linarith,by linarith⟩) h2

end SieveMoment

noncomputable def OMA.answer : ℕ → ℝ := fun x => (SieveMoment.estimate x:ℝ)

theorem OMA.solution : Erdos687.erdos_687.parts.i.answer = OMA.answer →
    type_of% @Erdos687.erdos_687.parts.i := by
  intro h
  rw [h]
  exact SieveMoment.equiv.isTheta
