module

public import Arithmetic.CoreLib.ModP.UnitEqGtEqEqGtOfExistsFinSystem
import Arithmetic.CoreLib.ModP.DistUnitAuxToNNReal
import Arithmetic.CoreLib.ModP.Tow696799DimOfSysAction

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace CoreLib.ModP
open MetricCone Convexity
variable {p : ℕ} [Fact p.Prime] {M : FinSystem.{0} (Fbar p)} {Γ : Type} [Group Γ]

def And2 (V x : ℕ → M.F) : Prop :=
  ∀ ε > 0, ∃ A : ℝ, ∀ᶠ d in atTop, ∫ t, (max (|t| - A) 0) ^ 2 ∂jointMapEq (x d) (V d) ≤ ε

structure FinSystemZeroFbar (a : SysAction Γ M) (V : ℕ → M.F) where
  N : FinSystem.{0} (Fbar p)
  mass : N.totalOf = 1
  U : Ultrafilter ℕ
  hU : (U : Filter ℕ) ≤ atTop
  eq53 : FinSystem.FintypeSubImp M N
  low : (ℕ → M.F) → N.F
  andImpAnd : ∀ x y, And2 V x → And2 V y → dist (low x) (low y) = fn139 U fun d => iInfGeZero (V d) (x d) (y d)
  unitEqLow : ∀ u, eq53.unit2 u = low fun d => u ⊞₂ V d
  b : SysAction Γ N
  andImpUnit : ∀ g x, And2 V x → b.unit2 g (low x) = low fun d => a.unit2 g (x d)
  fintypeSubApp : ∀ g (ι : Type) [Fintype ι] (S : M.Sub ι), (b.hom g).app ι (eq53.eq53 ι S) = eq53.eq53 ι ((a.hom g).app ι S)
  bot : ∀ (C : Finset (OnePoint (ZMod p))) (z : OnePoint (ZMod p) → M.F) s,
    (∀ᶠ d in atTop, inner_ (V d) (eqGtEq5 p C z s) ≤ ∑ v ∈ C, inner_ (V d) (z v)) →
    eq53.unit2 (eqGtEq5 p C z s) = eqGtEq5 p C (fun v => eq53.unit2 (z v)) s

private theorem And2.gtZero {V x : ℕ → M.F} (hx : And2 V x) {N : ℕ → FinSystem.{0} (Fbar p)} {eq53 : ∀ d, FinSystem.FintypeSubImp M (N d)}
    {V' : ∀ d, (N d).F} (h : ∀ d, FinSystem.OppositeInner_Eq (eq53 d) (V d) (V' d)) {𝒰 : Ultrafilter ℕ}
    (h𝒰 : (𝒰 : Filter ℕ) ≤ atTop) : RFiltration.GtZeroExistsZero 𝒰 fun d => (eq53 d).unit2 (x d) ⊞₂ V' d := fun ε hε => by
  obtain ⟨A, hA⟩ := hx (ε ^ 2) (by positivity)
  exact ⟨A.toNNReal, h𝒰 <| hA.mono fun d hd =>
    (pow_le_pow_iff_left₀ dist_nonneg hε.le two_ne_zero).1 ((NSDistEq.dist_unit_aux_toNNReal (h d) (x d) A).trans hd)⟩

theorem nonempty_finSystem2 (hM : M.totalOf = 1) (a : SysAction Γ M) (V : ℕ → M.F) (h : ∀ g, ∀ᶠ d in atTop, a.unit2 g (V d) = V d) :
    Nonempty (FinSystemZeroFbar a V) := by
  let H : ℕ → Subgroup Γ := fun d => @MulAction.stabilizer Γ M.F _ (NSDistEq.toF a).smulEqOne_smulEqMul_smul (V d)
  choose N eq53 V' b fn164 fix field157 bot using fun d => unit_eqGt_eq_eqGt_eq_gt_unit (a.comp (H d).subtype) (V d) fun g => g.2
  have h𝒰 : (hyperfilter ℕ : Filter ℕ) ≤ atTop := Nat.hyperfilter_le_atTop
  obtain ⟨Ω, ⟨U⟩⟩ := FinSystem.nonempty_struct4 (hyperfilter ℕ) N M.totalOf fun d => (eq53 d).totalOf.le
  obtain ⟨B, π, hπ, hB⟩ := NSDistEq.filter_eq_and_fintype_app_eqEq_eq U H (fun g => h𝒰 (h g)) fun d => NSDistEq.toF (b d)
  have h6 : ∀ g, ∀ᶠ d in (hyperfilter ℕ : Filter ℕ), ∀ (ι : Type) [Fintype ι] (S : M.Sub ι),
      ((b d).hom (π g d)).app ι ((eq53 d).eq53 ι S) = (eq53 d).eq53 ι ((a.hom g).app ι S) :=
    fun g => (hπ g).mono fun d hd ι _ S =>
      (field157 d (π g d) ι S).trans (congrArg (fun γ => (eq53 d).eq53 ι ((a.hom γ).app ι S)) hd)
  refine ⟨{
    N := Ω
    mass := (U.eq54 eq53).totalOf.trans hM
    U := hyperfilter ℕ
    hU := h𝒰
    eq53 := U.eq54 eq53
    low := fun x => U.eq25 fun d => (eq53 d).unit2 (x d) ⊞₂ V' d
    andImpAnd := fun x y hx hy => ?_
    unitEqLow := fun u => ?_
    b := NSDistEq.tow696799DimOfSysAction B
    andImpUnit := fun g x hx => ?_
    fintypeSubApp := fun g ι _ S => (hB g ι _).trans (U.eq405 ((h6 g).mono fun d hd => hd ι S))
    bot := fun C z s hz => NSDistEq.unit_eqGt_eq_eqGt C z s U eq53 (h𝒰 (hz.mono fun d hd => bot d C z s hd)) }⟩
  · refine (eq_eq5 ?_).symm
    simpa only [NSDistEq.dist_eq2 (fn164 _)] using (U.clsEqEqEqMap_sup'Eq Unit).tendsto_eq_gt_dist2 (hx.gtZero fn164 h𝒰) (hy.gtZero fn164 h𝒰)
  · simp only [NSDistEq.eq280 (fn164 _), U.unit_eq_unit6]
  · refine (U.unit_eq_gt_unit3 (b := B) (fun d => (b d).dimOf (π g d)) (hB g Unit) (hx.gtZero fn164 h𝒰)).trans ?_
    refine (U.clsEqEqEqMap_sup'Eq Unit).eq470 ((h6 g).mono fun d hd => ?_)
    rw [FinSystem.eq551]
    exact congrArg₂ _ (RFiltration.ext (funext fun c => hd Unit _)) (fix d (π g d))

theorem and8 {V x : ℕ → M.F} {y y' : M.F} (h : ∀ᶠ d in atTop, jointMapEq (x d) (V d) = jointMapEq y y') :
    And2 V x := fun ε hε => by
  obtain ⟨A, hA⟩ := ((NSDistEq.tendsto_eq_gt2 (NSDistEq.memLp_eq_gt_jointMap y y')).eventually_le_const hε).exists
  exact ⟨A, h.mono fun d hd => by rwa [hd]⟩
theorem and_eq_gt (V : ℕ → M.F) (u : M.F) : And2 V fun d => u ⊞₂ V d :=
  and8 (.of_forall fun d => NSDistEq.jointMap_eq_jointMap_zero (V d) u)
theorem And2.congr {V x y : ℕ → M.F} (h : And2 V x) (e : ∀ᶠ d in atTop, x d = y d) : And2 V y := fun ε hε => by
  obtain ⟨A, hA⟩ := h ε hε
  exact ⟨A, (hA.and e).mono fun d hd => hd.2 ▸ hd.1⟩

private theorem and9 (V : ℕ → M.F) : And2 V V := by simpa only [zero_eq10] using and_eq_gt V 0

private theorem And2.fn189 {V x : ℕ → M.F} (h : And2 V x) : ∃ C, ∀ᶠ d in atTop, dist (x d) (V d) ≤ C := by
  obtain ⟨A, hA⟩ := h 1 one_pos
  refine ⟨√(2 * 1 + 2 * A ^ 2 * M.totalOf), hA.mono fun d hd => Real.le_sqrt_of_sq_le ?_⟩
  linarith [NSDistEq.dist_pow_le_mul_integral_max_abs (x d) (V d) A]

namespace FinSystemZeroFbar
variable {a : SysAction Γ M} {V : ℕ → M.F} (T : FinSystemZeroFbar a V)

private theorem tendsto_eq_gt_dist2 {x y : ℕ → M.F} (hx : And2 V x) (hy : And2 V y) :
    Tendsto (fun d => iInfGeZero (V d) (x d) (y d)) T.U (𝓝 (dist (T.low x) (T.low y))) := by
  obtain ⟨C, hC⟩ := hx.fn189
  obtain ⟨D, hD⟩ := hy.fn189
  rw [T.andImpAnd x y hx hy]
  refine tendsto5 (C := C + D) _ (T.hU ((hC.and hD).mono fun d hd => ?_))
  rw [abs_of_nonneg (zero_le_iInf _ _ _)]
  linarith [iInf_le_dist3 (V d) (x d) (y d), dist_triangle_right (x d) (y d) (V d), hd.1, hd.2]

private theorem eq521 {f : ℕ → ℝ} {r s : ℝ} (h : Tendsto f T.U (𝓝 s)) (e : ∀ᶠ d in atTop, f d = r) : s = r :=
  tendsto_nhds_unique h (tendsto_const_nhds.congr' (T.hU (e.mono fun _ hd => hd.symm)))

private theorem le120 {f g : ℕ → ℝ} {r s : ℝ} (h : Tendsto f T.U (𝓝 r)) (h' : Tendsto g T.U (𝓝 s))
    (e : ∀ᶠ d in atTop, f d ≤ g d) : r ≤ s := le_of_tendsto_of_tendsto h h' (T.hU e)

theorem low_eq_low2 {x y : ℕ → M.F} (h : And2 V x) (e : ∀ᶠ d in atTop, x d = y d) : T.low x = T.low y :=
  dist_eq_zero.1 <| T.eq521 (T.tendsto_eq_gt_dist2 h (h.congr e)) <| e.mono fun d hd =>
    le_antisymm (by simpa only [hd, dist_self] using iInf_le_dist3 (V d) (y d) (y d)) (zero_le_iInf _ _ _)
theorem low_eq_zero : T.low V = 0 := by simpa only [zero_eq10, FinSystem.FintypeSubImp.unit_zero_eq_zero] using (T.unitEqLow 0).symm
theorem unit_eq_unit3 (g : Γ) (u : M.F) : T.b.unit2 g (T.eq53.unit2 u) = T.eq53.unit2 (a.unit2 g u) :=
  RFiltration.ext (funext fun c => T.fintypeSubApp g Unit (u.step c))

private theorem tendsto_eq_gt_nrm2 {x : ℕ → M.F} (h : And2 V x) :
    Tendsto (fun d => dist (x d) (V d)) T.U (𝓝 (nrm (T.low x))) := by
  simpa only [NSDistEq.iInf_eq_dist3, T.low_eq_zero, nrm] using T.tendsto_eq_gt_dist2 h (and9 V)

theorem nrm_eq {x : ℕ → M.F} (h : And2 V x) {r : ℝ} (e : ∀ᶠ d in atTop, dist (x d) (V d) = r) :
    nrm (T.low x) = r := T.eq521 (T.tendsto_eq_gt_nrm2 h) e

private theorem tendsto_eq_gt_inner__inner_ {x : ℕ → M.F} (hx : And2 V x) (u : M.F) :
    Tendsto (fun d => (dist (x d) (V d) ^ 2 + nrm u ^ 2 - iInfGeZero (V d) (x d) (u ⊞₂ V d) ^ 2) / 2) T.U
      (𝓝 (inner_ (T.low x) (T.eq53.unit2 u))) := by
  rw [inner_, FinSystem.FintypeSubImp.nrm_unit_eq_nrm4, T.unitEqLow]
  exact ((((T.tendsto_eq_gt_nrm2 hx).pow 2).add_const _).sub ((T.tendsto_eq_gt_dist2 hx (and_eq_gt V u)).pow 2)).div_const 2

theorem le_inner__low_unit {x : ℕ → M.F} (hx : And2 V x) (u : M.F) {r : ℝ}
    (h : ∀ᶠ d in atTop, r ≤ inner_ (x d) u - inner_ (V d) u) : r ≤ inner_ (T.low x) (T.eq53.unit2 u) :=
  T.le120 tendsto_const_nhds (T.tendsto_eq_gt_inner__inner_ hx u) (h.mono fun _ hd => hd.trans (NSDistEq.inner__sub_inner__le_dist_pow_add _ _ _))
theorem low_average_eq {x : ℕ → M.F} (h : And2 V x) {r : ℝ} (e : ∀ᶠ d in atTop, (x d).average - (V d).average = r) :
    (T.low x).average = r := by
  have key : ∀ c : ℝ, c * r ≤ c * (T.low x).average := fun c => by
    have := T.le_inner__low_unit h (RFiltration.const c) (r := c * r) <| e.mono fun d hd => by
      rw [inner__eq_inner_, inner__eq_inner_ (V d), RFiltration.inner__const_eq_mul, RFiltration.inner__const_eq_mul, ← hd, mul_sub]
    rwa [FinSystem.FintypeSubImp.unit2, RFiltration.pushforward_const_eq_const, inner__eq_inner_, RFiltration.inner__const_eq_mul] at this
  linarith [key 1, key (-1)]
theorem dist_unit_eq_dist_and_unit_eq {u u' : M.F} (h : ∀ᶠ d in atTop, inner_ (V d) (u ⊞₂ u') = inner_ (V d) u + inner_ (V d) u') :
    dist (T.eq53.unit2 u) (T.eq53.unit2 u') = dist u u' ∧ T.eq53.unit2 (u ⊞₂ u') = T.eq53.unit2 u ⊞₂ T.eq53.unit2 u' := by
  have iso : dist (T.eq53.unit2 u) (T.eq53.unit2 u') = dist u u' := by
    rw [T.unitEqLow, T.unitEqLow]
    exact T.eq521 (T.tendsto_eq_gt_dist2 (and_eq_gt V u) (and_eq_gt V u')) (h.mono fun _ => NSDistEq.iInf_eq_dist)
  exact ⟨iso, RFiltration.pushforward_eq_pushforward3 _ _ _ iso⟩
theorem smul_eq_smul30 (c : ℝ≥0) (u : M.F) : T.eq53.unit2 (c • u) = c • T.eq53.unit2 u := T.eq53.unit_smul_eq_smul_unit c u
theorem dist_eq2 {x y : ℕ → M.F} (hx : And2 V x) (hy : And2 V y) {r : ℝ}
    (h : ∀ᶠ d in atTop, inner_ (V d) (x d ⊞₂ y d) = inner_ (V d) (x d) + inner_ (V d) (y d) ∧ dist (x d) (y d) = r) :
    dist (T.low x) (T.low y) = r :=
  T.eq521 (T.tendsto_eq_gt_dist2 hx hy) (h.mono fun _ hd => (NSDistEq.iInf_eq_dist2 hd.1).trans hd.2)
theorem dist_low_le {x y : ℕ → M.F} (hx : And2 V x) (hy : And2 V y) {r : ℝ}
    (h : ∀ᶠ d in atTop, dist (x d) (y d) ≤ r) : dist (T.low x) (T.low y) ≤ r :=
  T.le120 (T.tendsto_eq_gt_dist2 hx hy) tendsto_const_nhds (h.mono fun _ hd => (iInf_le_dist3 _ _ _).trans hd)
theorem eq280 {x y z : ℕ → M.F} (hx : And2 V x) (hy : And2 V y) (hz : And2 V z)
    (h : ∀ᶠ d in atTop, inner_ (V d) (x d ⊞₂ y d) = inner_ (V d) (x d) + inner_ (V d) (y d) ∧ x d ⊞₂ y d = z d ⊞₂ V d) :
    T.low x ⊞₂ T.low y = T.low z := by
  have norm : nrm (T.low z) ^ 2 = nrm (T.low x ⊞₂ T.low y) ^ 2 := by
    have lim := ((((T.tendsto_eq_gt_nrm2 hx).pow 2).const_mul 2).add (((T.tendsto_eq_gt_nrm2 hy).pow 2).const_mul 2)).sub
      ((T.tendsto_eq_gt_dist2 hx hy).pow 2)
    have := tendsto_nhds_unique_of_eventuallyEq ((T.tendsto_eq_gt_nrm2 hz).pow 2) lim <| T.hU <| h.mono fun d hd => by
      simp only [NSDistEq.iInf_eq_dist2 hd.1]
      exact NSDistEq.dist_pow_eq_mul hd.1 hd.2
    rw [this, nrm_pow_eq_nrm_pow_add_nrm, dist_pow_eq_pow_add]
    ring
  have h₁ : dist (T.low z) (T.low x) ≤ nrm (T.low y) :=
    T.le120 (T.tendsto_eq_gt_dist2 hz hx) (T.tendsto_eq_gt_nrm2 hy) (h.mono fun _ hd => NSDistEq.iInf_le_dist hd.2)
  have h₂ : dist (T.low z) (T.low y) ≤ nrm (T.low x) :=
    T.le120 (T.tendsto_eq_gt_dist2 hz hy) (T.tendsto_eq_gt_nrm2 hx)
      (h.mono fun _ hd => NSDistEq.iInf_le_dist ((eq70 _ _).trans hd.2))
  refine (eq298 ?_ ?_).symm
  · exact (pow_left_inj₀ (zero_le_nrm _) (zero_le_nrm _) two_ne_zero).1 norm |>.le
  · have h₃ := pow_le_pow_left₀ dist_nonneg h₁ 2
    have h₄ := pow_le_pow_left₀ dist_nonneg h₂ 2
    rw [dist_pow_eq_pow_add] at h₃ h₄
    linarith
theorem low_unit_eq_low {x : ℕ → M.F} {u : M.F} (hx : And2 V x) (hz : And2 V fun d => x d ⊞₂ u)
    (h : ∀ᶠ d in atTop, inner_ (V d) (x d ⊞₂ u) = inner_ (V d) (x d) + inner_ (V d) u) :
    T.low x ⊞₂ T.eq53.unit2 u = T.low fun d => x d ⊞₂ u := by
  rw [T.unitEqLow]
  refine T.eq280 hx (and_eq_gt V u) hz (h.mono fun d hd => ?_)
  have e : x d ⊞₂ (u ⊞₂ V d) = x d ⊞₂ u ⊞₂ V d := by
    simpa only [MetricCone.zero_ge_zero_smul, zero_eq, zero_add, one_smul] using smul_eq_add_smul3 (V d) (x d) u hd 0 1
  exact ⟨by rw [e, NSDistEq.inner__eq_inner__add_inner_, NSDistEq.inner__eq_inner__add_inner_, hd, add_assoc], e⟩
theorem pred_unit_low {n n' : M.F} (h : RFiltration.Opposite n n') (hk : ∀ᶠ d in atTop, RFiltration.Pred64 n n' (V d)) :
    RFiltration.Opposite (T.eq53.unit2 n) (T.eq53.unit2 n') ∧ (∀ u, RFiltration.Pred64 n n' u → RFiltration.Pred64 (T.eq53.unit2 n) (T.eq53.unit2 n') (T.eq53.unit2 u)) ∧
    ∀ x, And2 V x → (∀ᶠ d in atTop, RFiltration.Pred64 n n' (x d)) → RFiltration.Pred64 (T.eq53.unit2 n) (T.eq53.unit2 n') (T.low x) := by
  have zero : n ⊞₂ n' = 0 := h
  have opposite2 : RFiltration.Opposite (T.eq53.unit2 n) (T.eq53.unit2 n') := by
    have := (T.dist_unit_eq_dist_and_unit_eq (u := n) (u' := n') <| hk.mono fun d hd => by
      rw [zero, inner__zero_eq_zero3, (h.eq_pred_iff _).1 hd]).2
    rw [zero, FinSystem.FintypeSubImp.unit_zero_eq_zero] at this
    exact this.symm
  refine ⟨opposite2, fun u hu => (opposite2.eq_pred_iff _).2 (le_antisymm (opposite2.inner__inner__le _) ?_),
    fun x hx hx' => (opposite2.eq_pred_iff _).2 (le_antisymm (opposite2.inner__inner__le _) ?_)⟩
  · linarith [(h.eq_pred_iff _).1 hu, T.eq53.inner__inner__le u n, T.eq53.inner__inner__le u n']
  · refine T.le120 tendsto_const_nhds ((T.tendsto_eq_gt_inner__inner_ hx n).add (T.tendsto_eq_gt_inner__inner_ hx n')) ?_
    filter_upwards [hk, hx'] with d h₁ h₂
    linarith [(h.eq_pred_iff _).1 h₁, (h.eq_pred_iff _).1 h₂, NSDistEq.inner__sub_inner__le_dist_pow_add (V d) (x d) n, NSDistEq.inner__sub_inner__le_dist_pow_add (V d) (x d) n']
end FinSystemZeroFbar

end CoreLib.ModP
