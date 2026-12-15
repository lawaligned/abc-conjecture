module

public import Arithmetic.CoreLib.NSAbsFinEq.LogPowLePow
public import Arithmetic.CoreLib.NSAbsFinEq.ExistsStructLam
public import Arithmetic.CoreLib.NSAbsFinEq.AddFintypeSumMemPow

@[expose] public section

open Filter Topology Asymptotics
open scoped NNReal BigOperators
noncomputable section

namespace CoreLib.NSAbsFinEq.NSEq21
open UltrafilterFilterLeAtTopImp

variable {A : GlobalSystem} {d : DegreeFn A} {R : UltrafilterFilterLeAtTopImp} {b C : ℕ} {Λ : ℝ → Finset ℝ}
  {ζ : ℝ → ∀ P : Nat.Primes, Struct71 (p := P) (A.res P) R.n} {κ : ℝ}

theorem fn164 {q : ℝ → Prop} (h : ∀ᶠ J in atTop, q J) : ∀ᶠ i in (R.U : Filter ℕ), q (R.J i) := tendsto_filter_atTop.eventually h

theorem one_pow_le_and :
    ∀ᶠ p in R.comapEqGtOneDef, R.J p.1 ^ 10 ≤ ((p.2 : ℕ) : ℝ) ∧ ((p.2 : ℕ) : ℝ) ≤ 2 * R.J p.1 ^ 10 := by
  rw [R.comapEq_iff_setsEq_prime]
  filter_upwards [R.mem_window_one, R.tendsto_setsEq_filter.eventually (fn164 (eventually_ge_atTop 1))] with p h tendstoAtTop _
  exact ⟨(R.aux384 h tendstoAtTop).2.1, (R.aux384 h tendstoAtTop).2.2.1⟩

theorem one_le23 : ∀ᶠ p in R.comapEqGtOneDef, R.J p.1 ≤ ((p.2 : ℕ) : ℝ) := by
  filter_upwards [one_pow_le_and, R.tendsto_comapEq_filter.eventually (fn164 (eventually_ge_atTop 1))] with p h tendstoAtTop
  exact (le_self_pow₀ tendstoAtTop (by norm_num)).trans h.1

theorem addFintype_one_pow_one (hT : ∀ᶠ J in atTop, LeMemZeroLt d b C J (Λ J) (ζ J)) : ∀ᶠ p in R.comapEqGtOneDef,
    AddFintypeDecidableEq (ζ (R.J p.1) p.2) (pow2 (R.J p.1) (Λ (R.J p.1))) (sumMemInvPowMulLogRatio (R.J p.1) (Λ (R.J p.1))) (fn289 b (R.J p.1)) := by
  filter_upwards [one_pow_le_and, R.tendsto_comapEq_filter.eventually (fn164 hT)] with p window h
  obtain ⟨𝒥, hζ, -⟩ := h.eq32
  have := addFintype_sum_mem_pow (𝒥 p.2 window.1 window.2) (fn289 b (R.J p.1)) (zero_invPow_and_invPow_one h.field167)
    fun x hx => ⟨(h.mem x hx).1, (h.mem x hx).2.trans pow_le5⟩
  rwa [← (hζ p.2 window.1 window.2).2] at this

theorem invPow_mul_pow_add (hT : ∀ᶠ J in atTop, LeMemZeroLt d b C J (Λ J) (ζ J))
    (hκ : Tendsto (fun J => pow2 J (Λ J) / (fn289 b J : ℝ) ^ 2) atTop (𝓝 κ)) (c : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ J in atTop, ∀ P : ℝ, J ≤ P → invPow J * (R.n * pow2 J (Λ J)) + c * ((Λ J).card + 1) ^ 2 * (fn289 b J : ℝ) ^ 2 / P ≤
      ε * (fn289 b J : ℝ) ^ 2 := by
  have small := (tendsto_invPow_atTop_zero.mul (hκ.const_mul (R.n : ℝ))).add ((tendsto_eq_gt_log_pow_div_atTop 6).const_mul |c|)
  rw [zero_mul, mul_zero, add_zero] at small
  filter_upwards [hT, small.eventually_le_const hε, eventually_gt_atTop 0] with J h le tendstoAtTop P hP
  have lam := one_le14 (b := b) h.field167
  have ht := h.field167
  have card : ((Λ J).card + 1 : ℝ) ≤ Real.log J ^ 3 := by nlinarith [h.card]
  have second : c * ((Λ J).card + 1) ^ 2 / P ≤ |c| * (Real.log J ^ 6 / J) := by
    rw [mul_div_assoc, show 6 = 3 * 2 from rfl, pow_mul]
    refine (mul_le_mul_of_nonneg_right (le_abs_self c) (div_nonneg (sq_nonneg _) (tendstoAtTop.le.trans hP))).trans ?_
    gcongr
  rw [← div_le_iff₀ (by positivity), add_div, mul_div_assoc, mul_div_assoc, div_right_comm,
    mul_div_cancel_right₀ _ (by positivity)]
  linarith

theorem pred_one_pow_one (hT : ∀ᶠ J in atTop, LeMemZeroLt d b C J (Λ J) (ζ J))
    (hκ : Tendsto (fun J => pow2 J (Λ J) / (fn289 b J : ℝ) ^ 2) atTop (𝓝 κ))
    {σ : Type} [Fintype σ] [DecidableEq σ] {α γ : σ} {a : σ × Fin R.n → ℝ≥0} (k : ℕ) {ε : ℝ} (h6 : α ≠ γ)
    (ha : field33 (fun j => a (α, j)) fun j => a (γ, j)) (hε : 0 < ε) : ∀ᶠ p in R.comapEqGtOneDef,
      Pred40 (ζ (R.J p.1) p.2) (pow2 (R.J p.1) (Λ (R.J p.1))) α γ a k (ε * (fn289 b (R.J p.1) : ℝ) ^ 2) := by
  obtain ⟨c, hc⟩ := pred_sum_mem_pow h6 a ha k
  filter_upwards [one_pow_le_and, one_le23, R.tendsto_comapEq_filter.eventually (fn164 (hT.and ((invPow_mul_pow_add hT hκ c hε).and
    (eventually_ge_atTop ((2 * k + 8 : ℕ) : ℝ)))))] with p window hP ⟨h, err, hk⟩
  obtain ⟨𝒥, hζ, -⟩ := h.eq32
  have main := hc p.2 _ _ _ (𝒥 p.2 window.1 window.2) (fn289 b (R.J p.1)) (hζ _ _ _).1 (zero_invPow_and_invPow_one h.field167).1
    (zero_invPow_and_invPow_one h.field167).2 (fun x hx => ⟨(h.mem x hx).1, (h.mem x hx).2.trans pow_le5⟩) (Nat.cast_le.1 (hk.trans hP))
  rw [← (hζ p.2 window.1 window.2).2] at main
  intro E N β χ s hE hN hβ hs
  exact le_trans (sub_le_sub_left (err _ hP) _) (main E N β χ s hE hN hβ hs)

theorem zMod_pow_isUniform_eq_of_exists_primes {z : ℕ → ℝ} (hz : R.FilterLeAnd z) :
    ∃ E : ∀ p : ℕ × Nat.Primes, Unit → Omega → ZMod ((p.2 : ℕ) ^ R.n), (∀ p, IsUniform fun ω α => E p α ω) ∧
      ∀ᶠ p in R.comapEqGtOneDef, (prOf fun ω => ∃ α, E p α ω ≠ (ModP.toIntCoordOfMul (z p.1) 0 ω : ZMod _)) ≤ (R.J p.1)⁻¹ ^ 4 := by
  choose E isUniform hE using fun p : ℕ × Nat.Primes => zMod_isUniform_eq_gt_of_exists_unit (z p.1) ((p.2 : ℕ) ^ R.n)
  refine ⟨E, isUniform, ?_⟩
  have power : ∀ᶠ p in R.comapEqGtOneDef, R.J p.1 * (((p.2 : ℕ) ^ (R.n + 1) : ℕ) : ℝ) ≤ Real.exp (R.logPowAbbrev p.1) :=
    NSPred7.one_mul_pow_le (R := { R with n := R.n + 1 })
  filter_upwards [power, one_pow_le_and, R.tendsto_comapEq_filter.eventually (hz.1.and (hz.zero_le29.and
    (fn164 (eventually_ge_atTop 2))))] with p hp window ⟨low, h₀, tendstoAtTop⟩
  refine (hE p h₀).trans ?_
  have four : R.J p.1 ^ 4 ≤ (p.2 : ℕ) := (pow_le_pow_right₀ (by linarith) (by norm_num)).trans window.1
  rw [inv_pow, div_le_iff₀ (Real.exp_pos _), ← div_eq_inv_mul, le_div_iff₀ (by positivity)]
  refine le_trans ?_ (hp.trans (Real.exp_le_exp.2 low))
  push_cast
  rw [pow_succ _ R.n, mul_assoc]
  gcongr

theorem eq_gt4 {ι : Type} {l : Filter ι} {J f : ι → ℝ} (tendstoAtTop : Tendsto J l atTop)
    (h : ∀ᶠ x in l, |f x| ≤ 10 * (Real.log (J x))⁻¹ * Real.log (J x) ^ b) :
    f =o[l] fun x => (fn289 b (J x) : ℝ) := by
  refine .of_bound fun ε hε => ?_
  have small := (tendsto_eq_gt_log_inv_atTop_zero.comp tendstoAtTop).const_mul 10
  rw [mul_zero] at small
  filter_upwards [h, small.eventually_le_const hε, tendstoAtTop.eventually_ge_atTop 1] with x hx le one
  rw [Real.norm_natCast]
  exact hx.trans (mul_le_mul le pow_le5 (pow_nonneg (Real.log_nonneg one) b) hε.le)

theorem pow_le_inv_mul {t : ℝ} (ht : 3 ≤ t) (hb : 3 ≤ b) : t ^ 2 ≤ t⁻¹ * t ^ b := by
  rw [← div_eq_inv_mul, le_div_iff₀ (by linarith), ← pow_succ]
  exact pow_le_pow_right₀ (by linarith) hb

theorem mul_pow_mul_add {t e : ℝ} (ht : 3 ≤ t) (hb : 3 ≤ b) (he : e ≤ 1) :
    2 * t ^ 2 * (2 + t ^ b * (2 * t⁻¹ ^ 5) + √e) ≤ 10 * t⁻¹ * t ^ b := by
  have t₀ : 0 < t := by linarith
  have root : t ^ 2 * √e ≤ t ^ 2 * 1 := mul_le_mul_of_nonneg_left (Real.sqrt_le_one.2 he) (sq_nonneg t)
  have inv : t ^ 2 * t⁻¹ ^ 5 ≤ t⁻¹ := by
    rw [show t ^ 2 * t⁻¹ ^ 5 = t⁻¹ ^ 3 by field_simp]
    exact pow_le_of_le_one (by positivity) (inv_le_one_of_one_le₀ (by linarith)) (by norm_num)
  linarith [pow_le_inv_mul ht hb, mul_le_mul_of_nonneg_right inv (pow_pos t₀ b).le]

section Lift
variable {c : ℝ} {j : Fin R.n} {z : ℕ → ℝ} {L : impOmegaImp} {y : ℕ → A.M.F} {fn136 : ℕ → Finset ℕ} {err : ℕ → Nat.Primes → ℝ}

theorem of_exists5 {ι β : Type*} {l : Filter ι} {p q : ι → β → Prop} (oneElimEq : ∀ i, ∃ x, p i x)
    (h : ∀ᶠ i in l, ∃ x, p i x ∧ q i x) : ∃ f : ι → β, (∀ i, p i (f i)) ∧ ∀ᶠ i in l, q i (f i) := by
  have all : ∀ i, ∃ x, p i x ∧ ((∃ x, p i x ∧ q i x) → q i x) := fun i => by
    by_cases good : ∃ x, p i x ∧ q i x
    · exact good.imp fun _ hx => ⟨hx.1, fun _ => hx.2⟩
    · exact (oneElimEq i).imp fun _ hx => ⟨hx, fun h => absurd h good⟩
  choose f hp hq using all
  exact ⟨f, hp, h.mono hq⟩

theorem rangeStep_and_integralIn_log (hA : d.Struct65 c) (hT : ∀ᶠ J in atTop, LeMemZeroLt d b C J (Λ J) (ζ J)) (hz : R.FilterLeAnd z)
    (j : Fin R.n) : ∃ (y : ℕ → A.M.F) (fn136 : ℕ → Finset ℕ) (err : ℕ → Nat.Primes → ℝ),
      (∀ i, A.RangeStepFinite (y i) ∧ ProjLine.IntegralIn (y i) ⌊Real.log (R.J i) ^ (b + 5)⌋₊) ∧ ∀ᶠ i in (R.U : Filter ℕ),
        MeanAbsAverageAbsLe d c b C (R.J i) (pow2 (R.J i) (Λ (R.J i))) (ζ (R.J i)) j (z i) (ModP.toIntCoordOfMul (z i) 0) (y i) (fn136 i)
          (err i) := by
  obtain ⟨c', hc', high⟩ := hz.2
  obtain ⟨f, hf⟩ := of_exists5 (l := (R.U : Filter ℕ))
    (p := fun i (x : A.M.F × Finset ℕ × (Nat.Primes → ℝ)) => A.RangeStepFinite x.1 ∧ ProjLine.IntegralIn x.1 ⌊Real.log (R.J i) ^ (b + 5)⌋₊)
    (q := fun i x => MeanAbsAverageAbsLe d c b C (R.J i) (pow2 (R.J i) (Λ (R.J i))) (ζ (R.J i)) j (z i) (ModP.toIntCoordOfMul (z i) 0)
      x.1 x.2.1 x.2.2) (fun _ => ⟨(0, ∅, 0), .trivObj, ProjLine.IntegralIn.trivObj.aux217 (Nat.zero_le _)⟩) (by
    filter_upwards [fn164 hT, hz.1, high, hz.zero_le29, fn164 (eventually_ge_atTop 0),
      fn164 (Real.tendsto_log_atTop.eventually_ge_atTop C)] with i h low high h₀ tendstoAtTop hC
    have above : C * Real.log (R.J i) ≤ z i := by
      rw [logPowAbbrev, sq] at low
      exact (mul_le_mul_of_nonneg_right hC (by linarith [h.field167])).trans low
    obtain ⟨y, fn136, err, hy⟩ := h.rangeStep_and_integralIn_pow_add_and hA j above
      (high.trans (mul_le_mul_of_nonneg_right hc'.le tendstoAtTop)) (ModP.pred_toInt tendstoAtTop h₀ 0)
    exact ⟨(y, fn136, err), hy⟩)
  exact ⟨fun i => (f i).1, fun i => (f i).2.1, fun i => (f i).2.2, hf⟩

theorem mul_one_mul_le (hc : 0 ≤ c) (hκ : Tendsto (fun J => pow2 J (Λ J) / (fn289 b J : ℝ) ^ 2) atTop (𝓝 κ))
    (hz : R.FilterLeAnd z) (h : ∀ᶠ i in (R.U : Filter ℕ), MeanAbsAverageAbsLe d c b C (R.J i) (pow2 (R.J i) (Λ (R.J i))) (ζ (R.J i)) j
      (z i) (L i) (y i) (fn136 i) (err i)) :
    ∃ g : ℕ → ℝ, Tendsto g (R.U : Filter ℕ) (𝓝 ((j + 1) * κ * R.fn65 z)) ∧ ∀ᶠ i in (R.U : Filter ℕ),
      ∀ T : Finset Nat.Primes,
        d.D (y i) + ∑ P ∈ T, err i P * Real.log P ≤ g i * ((fn289 b (R.J i) : ℝ) ^ 2 * R.J i) := by
  have factor : Tendsto (fun J : ℝ => 1 + 3 / √(Real.log J)) atTop (𝓝 (1 + 0)) :=
    (tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp Real.tendsto_log_atTop)).const_add 1
  have main := (((factor.mul_const ((j : ℕ) + 1 : ℝ)).mul hκ).comp R.tendsto_filter_atTop).mul hz.tendsto6
  have mul_mul_add := (((tendsto_eq_gt_log_pow_div_atTop (2 + b + C)).const_mul 2).add
    ((tendsto_eq_gt_log_pow_div_atTop (2 + (b + 5) * 2)).const_mul (4 * c))).comp R.tendsto_filter_atTop
  have both := main.add mul_mul_add
  simp only [add_zero, mul_zero, one_mul] at both
  refine ⟨_, both, ?_⟩
  filter_upwards [h, fn164 (Real.tendsto_log_atTop.eventually_ge_atTop 3), fn164 (eventually_gt_atTop 0)]
    with i hi ht tendstoAtTop T
  refine (hi.height T).trans ?_
  have lam := one_le14 (b := b) ht
  simp only [Function.comp]
  set t := Real.log (R.J i)
  set l : ℝ := (fn289 b (R.J i) : ℝ)
  have Pred41 : 2 * t ^ 2 * (t ^ b * t ^ C + 2 * c * (t ^ (b + 5)) ^ 2) ≤
      2 * t ^ 2 * (t ^ b * t ^ C + 2 * c * (t ^ (b + 5)) ^ 2) * l ^ 2 :=
    le_mul_of_one_le_right (by positivity) (one_le_pow₀ lam)
  refine (add_le_add le_rfl Pred41).trans_eq ?_
  field_simp
  ring

theorem eq_gt_dist_pushforwardEq (hb : 3 ≤ b) (h : ∀ᶠ i in (R.U : Filter ℕ), MeanAbsAverageAbsLe d c b C (R.J i) (pow2 (R.J i) (Λ (R.J i)))
      (ζ (R.J i)) j (z i) (L i) (y i) (fn136 i) (err i))
    (sub5 : ∀ᶠ i in (R.U : Filter ℕ), ∀ T : Finset Nat.Primes, ∑ P ∈ T, err i P * Real.log P ≤ R.J i ^ 4)
    {E : ∀ p : ℕ × Nat.Primes, Unit → Omega → ZMod ((p.2 : ℕ) ^ R.n)} (isUniform : ∀ p, IsUniform fun ω α => E p α ω)
    (hat : ∀ᶠ p in R.comapEqGtOneDef, (prOf fun ω => ∃ α, E p α ω ≠ (L p.1 ω : ZMod _)) ≤ (R.J p.1)⁻¹ ^ 4) :
    (fun p => dist (A.pushforwardEqRes p.2 (y p.1)) (ζ (R.J p.1) p.2 (E p) (Pi.single ((), j) 1))) =o[R.comapEqGtOneDef]
      fun p => (fn289 b (R.J p.1) : ℝ) := by
  have share : Tendsto (fun i => 2 * (Real.log (R.J i))⁻¹ ^ 3) (R.U : Filter ℕ) (𝓝 0) := by
    simpa only [zero_pow three_ne_zero, mul_zero, Function.comp] using
      ((tendsto_eq_gt_log_inv_atTop_zero.comp R.tendsto_filter_atTop).pow 3).const_mul 2
  have good : ∀ᶠ p in R.comapEqGtOneDef, (p.2 : ℕ) ∉ fn136 p.1 :=
    R.comapEq_iff_setsEq_prime.2 ((R.not_mem_one fn136 _ share (h.mono fun i hi => hi.cardLeMulInv)).mono fun _ hp _ => hp)
  refine eq_gt4 (R.tendsto_filter_atTop.comp R.tendsto_comapEq_filter) ?_
  filter_upwards [good, hat, one_pow_le_and, R.one_le_one_div err (h.mono fun i hi => hi.zeroLeErr) sub5,
    R.tendsto_comapEq_filter.eventually (h.and (fn164 ((Real.tendsto_log_atTop.eventually_ge_atTop 3).and
      ((log_pow_le_pow (b + 5) one_pos).and (eventually_ge_atTop 8)))))]
    with p good hat window small ⟨sum, ht, range, tendstoAtTop⟩
  rw [abs_of_nonneg dist_nonneg]
  refine (sum.red p.2 window.1 window.2 good _ (isUniform p) hat).trans (mul_pow_mul_add ht hb ?_)
  rw [Real.rpow_one] at range
  calc 8 * Real.log (R.J p.1) ^ (b + 5) * err p.1 p.2 ≤ R.J p.1 * R.J p.1 * (1 / R.J p.1 ^ 2) := by
        have := sum.zeroLeErr p.2
        gcongr
    _ = 1 := by field_simp

theorem aux345 (hA : d.Struct65 c) (hb : 3 ≤ b) (hT : ∀ᶠ J in atTop, LeMemZeroLt d b C J (Λ J) (ζ J))
    (hκ : Tendsto (fun J => pow2 J (Λ J) / (fn289 b J : ℝ) ^ 2) atTop (𝓝 κ)) (hz : R.FilterLeAnd z) (j : Fin R.n) :
    ∃ (L : impOmegaImp) (y : ℕ → A.M.F) (E : _), R.Pred45 L z ∧ And2 d R (fun i => fn289 b (R.J i)) y ∧
      fn139 R.U (fun i => d.D (y i) / ((fn289 b (R.J i) : ℝ) ^ 2 * R.J i)) ≤ (j + 1) * κ * R.fn65 z ∧
      R.IsUniformEqGtAnd (fun _ : Unit => L) E ∧
      (fun p => dist (A.pushforwardEqRes p.2 (y p.1)) (ζ (R.J p.1) p.2 (E p) (Pi.single ((), j) 1))) =o[R.comapEqGtOneDef]
        fun p => (fn289 b (R.J p.1) : ℝ) := by
  have field167 := fn164 (R := R) (Real.tendsto_log_atTop.eventually_ge_atTop 3)
  obtain ⟨y, fn136, err, fin, sum⟩ := rangeStep_and_integralIn_log hA hT hz j
  obtain ⟨g, lim, bound⟩ := mul_one_mul_le hA.nonneg hκ hz sum
  set K := (j + 1) * κ * R.fn65 z + 1
  have hK := lim.eventually_le_const (lt_add_one _)
  have pos : ∀ᶠ i in (R.U : Filter ℕ), 0 < (fn289 b (R.J i) : ℝ) ^ 2 * R.J i := by
    filter_upwards [field167, fn164 (eventually_gt_atTop 0)] with i ht tendstoAtTop
    exact mul_pos (pow_pos (one_pos.trans_le (one_le14 ht)) 2) tendstoAtTop
  have height : ∀ᶠ i in (R.U : Filter ℕ), d.D (y i) / ((fn289 b (R.J i) : ℝ) ^ 2 * R.J i) ≤ g i := by
    filter_upwards [bound, pos] with i hi h₀
    simpa only [div_le_iff₀ h₀, Finset.sum_empty, add_zero] using hi ∅
  have h6 : ∀ᶠ i in (R.U : Filter ℕ), |d.D (y i) / ((fn289 b (R.J i) : ℝ) ^ 2 * R.J i)| ≤ K := by
    filter_upwards [height, hK, pos] with i hi le h₀
    exact (abs_of_nonneg (div_nonneg (d.zero_le2 (fin i).1) h₀.le)).trans_le (hi.trans le)
  have sub5 : ∀ᶠ i in (R.U : Filter ℕ), ∀ T : Finset Nat.Primes, ∑ P ∈ T, err i P * Real.log P ≤ R.J i ^ 4 := by
    filter_upwards [bound, hK, pos, field167, fn164 (eventually_ge_atTop K), fn164 (eventually_ge_atTop 1),
      fn164 (log_pow_le_pow ((b + 1) * 2) one_pos)] with i hi le h₀ ht h₁ tendstoAtTop lam T
    rw [Real.rpow_one, pow_mul] at lam
    have sq : (fn289 b (R.J i) : ℝ) ^ 2 ≤ R.J i := (pow_le_pow_left₀ (Nat.cast_nonneg _) (le_log_pow_add ht) 2).trans lam
    calc ∑ P ∈ T, err i P * Real.log P ≤ g i * ((fn289 b (R.J i) : ℝ) ^ 2 * R.J i) := by
          linarith [hi T, d.zero_le2 (fin i).1]
      _ ≤ R.J i * (R.J i * R.J i) := by
          gcongr
          exact le.trans h₁
      _ = R.J i ^ 3 := by ring
      _ ≤ R.J i ^ 4 := pow_le_pow_right₀ tendstoAtTop (by norm_num)
  obtain ⟨E, isUniform, hat⟩ := zMod_pow_isUniform_eq_of_exists_primes hz
  refine ⟨fun i => ModP.toIntCoordOfMul (z i) 0, y, E, ?_, ⟨fun i => (fin i).1, ⟨_, fun i => (fin i).2, ?_⟩, ?_, ?_⟩,
    le_of_tendsto_of_tendsto (tendsto5 R.U h6) lim height, ⟨.of_forall isUniform, ?_⟩,
    eq_gt_dist_pushforwardEq hb sum sub5 isUniform hat⟩
  · exact pred30 (fun i => loc_toInt2 _) hz
      (eqFilter_eq_gt_zero.mono' (.of_forall fun _ => zero_le_iSup3 _ _) (hz.zero_le29.mono fun _ => iSup_map_toInt_zero))
  · refine .of_bound' ?_
    filter_upwards [field167, fn164 (log_pow_le_pow (b + 5) (by norm_num : (0 : ℝ) < 1 / 10))] with i ht le
    rw [Real.norm_natCast]
    exact (Nat.floor_le (by positivity)).trans (le.trans (le_abs_self _))
  · refine eq_gt4 R.tendsto_filter_atTop ?_
    filter_upwards [sum, field167] with i hi ht
    linarith [hi.mean, pow_le_inv_mul ht hb, sq_nonneg (Real.log (R.J i))]
  · refine .of_bound K ?_
    filter_upwards [h6, pos] with i hi h₀
    rwa [abs_div, div_le_iff₀ (abs_pos.2 h₀.ne')] at hi
  · refine NSPred7.eq170 (isBigO_refl _ _) (fun _ => NSPred7.zero_le_prOf2 _) ?_
    filter_upwards [hat, R.tendsto_comapEq_filter.eventually (fn164 (eventually_ge_atTop 1))] with p hp tendstoAtTop
    rw [one_div]
    exact hp.trans (pow_le_of_le_one (by positivity) (inv_le_one_of_one_le₀ tendstoAtTop) (by norm_num))
end Lift

end CoreLib.NSAbsFinEq.NSEq21
