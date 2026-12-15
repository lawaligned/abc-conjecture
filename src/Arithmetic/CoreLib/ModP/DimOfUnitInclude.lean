module

public import Arithmetic.CoreLib.ModP.Fbar
public import Arithmetic.CoreLib.MetricCone.ZeroLeInner

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace CoreLib.ModP.NSStructStructStruct
open MetricCone Convexity
variable {p : ℕ} [Fact p.Prime] {M : FinSystem.{0} (Fbar p)}

section Curves
variable (N : Finset (OnePoint (ZMod p))) {z z' : OnePoint (ZMod p) → M.F} (s : OnePoint (ZMod p))
@[simp] theorem invFun_ptEmb_eq_fbar_ptEmb_eq (v : OnePoint (ZMod p)) : Function.invFun (ptEmb (K := Fbar p) p) (ptEmb p v) = v :=
  Function.leftInverse_invFun (ptEmb p).injective v
theorem eqGt_eq_eqGt8 (h : ∀ v ∈ N, z v = z' v) : eqGtEq5 p N z s = eqGtEq5 p N z' s :=
  frobLimit_eq_frobLimit2 p _ _ _ _ (Finset.forall_mem_map.2 fun v fn94 => by simpa using h v fn94)
theorem dist_eqGt_le_sum_mem_dist : dist (eqGtEq5 p N z s) (eqGtEq5 p N z' s) ≤ ∑ v ∈ N, dist (z v) (z' v) :=
  (dist_frobLimit_le_sum_mem_dist p _ _ _ _).trans_eq (by simp)
theorem eqGt_eq_gt_zero : eqGtEq5 p N (fun _ => (0 : M.F)) s = 0 := frobLimit_eq_gt_zero p _ _
theorem nrm_eqGt_eq_nrm (s') : nrm (eqGtEq5 p N z s) = nrm (eqGtEq5 p N z s') := nrm_frobLimit_eq_nrm_frobLimit p _ _ _ _
variable {n n' : M.F} (hn : RFiltration.Opposite n n') (hk : ∀ v ∈ N, Struct39 n n' (z v))
include hn hk
theorem struct_eqGt : Struct39 n n' (eqGtEq5 p N z s) :=
  (hn.eq_pred_iff _).1 (pred_frobLimit2 p _ _ _ hn (Finset.forall_mem_map.2 fun v fn94 => by
    simpa using (hn.eq_pred_iff _).2 (hk v fn94)))
theorem eqGt_eq_gt_smul_eq_eqGt_card (c : ℝ≥0) : eqGtEq5 p N (fun v => z v ⊞₂ c • n) s = eqGtEq5 p N z s ⊞₂ (N.card * c) • n := by
  have := frobLimit_eq_gt_smul p (N.map (ptEmb p)) (fun v => z (Function.invFun (ptEmb p) v)) (ptEmb p s) hn
    (Finset.forall_mem_map.2 fun v fn94 => by simpa using (hn.eq_pred_iff _).2 (hk v fn94)) fun _ => c
  simpa [eqGtEq5] using this
end Curves

section FactPrimeNeZero31
variable {s t : OnePoint (ZMod p)}
theorem absInfty_eq_zero (s : OnePoint (ZMod p)) : absInftyEqGtCoordFn s (absInftyEqGtOne s) = 0 := absInfty_eq_zero_iff_eq.2 rfl
theorem absInfty_ne_zero (h : s ≠ t) : absInftyEqGtCoordFn s (absInftyEqGtOne t) ≠ 0 := mt absInfty_eq_zero_iff_eq.1 h
theorem linearIndependent_zMod_absInfty2 (h : s ≠ t) : LinearIndependent (ZMod p) ![absInftyEqGtOne s, absInftyEqGtOne t] :=
  LinearIndependent.pair_iff.2 fun a b e => by
    have h₁ := congrArg (absInftyEqGtCoordFn s) e
    have h₂ := congrArg (absInftyEqGtCoordFn t) e
    simp only [map_add, _root_.map_smul, absInfty_eq_zero, smul_eq_mul, mul_zero, zero_add, add_zero, map_zero] at h₁ h₂
    exact ⟨(mul_eq_zero.1 h₂).resolve_right (absInfty_ne_zero h.symm), (mul_eq_zero.1 h₁).resolve_right (absInfty_ne_zero h)⟩
theorem linearIndependent_zMod_absInfty (h : s ≠ t) : LinearIndependent (ZMod p) ![absInftyEqGtCoordFn s, absInftyEqGtCoordFn t] :=
  LinearIndependent.pair_iff.2 fun a b e => by
    have h₁ := LinearMap.congr_fun e (absInftyEqGtOne s)
    have h₂ := LinearMap.congr_fun e (absInftyEqGtOne t)
    simp only [LinearMap.add_apply, LinearMap.smul_apply, absInfty_eq_zero, smul_eq_mul, mul_zero, zero_add, add_zero,
      LinearMap.zero_apply] at h₁ h₂
    exact ⟨(mul_eq_zero.1 h₂).resolve_right (absInfty_ne_zero h), (mul_eq_zero.1 h₁).resolve_right (absInfty_ne_zero h.symm)⟩
end FactPrimeNeZero31

variable (B : FinSystemZeroFbarMassTotalOf p M)
abbrev mulSum (γ : ℝ → ℝ≥0) (s : OnePoint (ZMod p)) : M.F := B.F γ (absInftyEqGtOne s)
abbrev hyp (γ : ℝ → ℝ≥0) (s : OnePoint (ZMod p)) : M.F := B.H γ (absInftyEqGtCoordFn s)
def V (γ : ℝ → ℝ≥0) : M.F := B.F γ (e p 0) ⊞₂ B.F γ (e p 1)
def V' (γ : ℝ → ℝ≥0) : M.F := B.H γ (coordFn p 0) ⊞₂ B.H γ (coordFn p 1)
def fn203 (γ : ℝ → ℝ≥0) (s : OnePoint (ZMod p)) : M.F := (1 / 2 : ℝ≥0) • (mulSum B γ s ⊞₂ hyp B γ s)
abbrev dimOfUnitInclude (x : B.M₀.F) : M.F := FinSystem.fn101 B.φ (B.dimOf Unit) x
include B in
theorem totalOf_eq_one : M.totalOf = 1 := by
  rw [← B.mass, FinSystem.totalOf, FinSystem.totalOf, ← B.dimOf Unit ⊤]
  exact congrArg _ (B.φ.app Unit).map_top'.symm

variable {γ γ' : ℝ → ℝ≥0} (hγ : AdmissibleWt p γ) (hγ' : AdmissibleWt p γ') {s t : OnePoint (ZMod p)}
include hγ
theorem eq533 (d) : B.F γ d = dimOfUnitInclude B ((B.B.field44 ⟨γ, hγ⟩).F d) := dite_eq_left hγ
theorem eq69 (φ) : B.H γ φ = dimOfUnitInclude B ((B.B.field44 ⟨γ, hγ⟩).H φ) := dite_eq_left hγ
theorem eq494 : V B γ = dimOfUnitInclude B (B.B.field44 ⟨γ, hγ⟩).V := by rw [V, eq533 B hγ, eq533 B hγ, ← eq551]; rfl
theorem eq540 : V' B γ = dimOfUnitInclude B (B.B.field44 ⟨γ, hγ⟩).V' := by rw [V', eq69 B hγ, eq69 B hγ, ← eq551]; rfl
theorem eq_dimOf_field (s) : fn203 B γ s = dimOfUnitInclude B ((B.B.field44 ⟨γ, hγ⟩).fn203 s) := by
  rw [fn203, mulSum, hyp, eq533 B hγ, eq69 B hγ, ← eq551, ← smul_eq_smul42]; rfl
theorem opposite7 : RFiltration.Opposite (V B γ) (V' B γ) := by
  rw [eq494 B hγ, eq540 B hγ]
  exact (opposite10 _ _).2 (VecImpCovec.opposite7 _)
theorem opposite11 (h : s ≠ t) : RFiltration.Opposite (fn203 B γ s) (fn203 B γ t) := by
  rw [eq_dimOf_field B hγ, eq_dimOf_field B hγ]
  exact (opposite10 _ _).2 (VecImpCovec.opposite13 _ h)
theorem one_div_ge_zero_smul_eq2 (s) : fn203 B γ s ⊞₂ (1 / 2 : ℝ≥0) • V B γ = mulSum B γ s ∧
    fn203 B γ s ⊞₂ (1 / 2 : ℝ≥0) • V' B γ = hyp B γ s := by
  rw [eq_dimOf_field B hγ, eq494 B hγ, eq540 B hγ, mulSum, hyp, eq533 B hγ, eq69 B hγ, ← smul_eq_smul42, ← smul_eq_smul42, ← eq551,
    ← eq551, (VecImpCovec.one_div_ge_zero_smul_eq2 _ s).1, (VecImpCovec.one_div_ge_zero_smul_eq2 _ s).2]
  exact ⟨rfl, rfl⟩
include hγ' in
theorem struct_struct_struct (s) : Struct39 (V B γ) (V' B γ) (fn203 B γ' s) ∧ Struct39 (V B γ) (V' B γ) (mulSum B γ' s) ∧
    Struct39 (V B γ) (V' B γ) (hyp B γ' s) := by
  have h := (B.B.zeroAnd11 ⟨γ', hγ'⟩ ⟨γ, hγ⟩).pred_and_pred_absInfty s
  simp only [Struct39, ← (opposite7 B hγ).eq_pred_iff]
  rw [eq494 B hγ, eq540 B hγ, eq_dimOf_field B hγ', mulSum, hyp, eq533 B hγ', eq69 B hγ']
  exact ⟨(pred82 _ _).2 h.1, (pred82 _ _).2 h.2.1, (pred82 _ _).2 h.2.2⟩
theorem eq_mulSum_and_eq (h : s ≠ t) : V B γ = mulSum B γ s ⊞₂ mulSum B γ t ∧ V' B γ = hyp B γ s ⊞₂ hyp B γ t := by
  have o : V B γ ⊞₂ V' B γ = 0 := opposite7 B hγ
  have o' : V' B γ ⊞₂ V B γ = 0 := (eq70 _ _).trans o
  have fn206 : fn203 B γ s ⊞₂ fn203 B γ t = 0 := opposite11 B hγ h
  have h6 := (struct_struct_struct B hγ hγ s).1
  have kt := (struct_struct_struct B hγ hγ t).1
  rw [← (one_div_ge_zero_smul_eq2 B hγ s).1, ← (one_div_ge_zero_smul_eq2 B hγ t).1, ← (one_div_ge_zero_smul_eq2 B hγ s).2, ← (one_div_ge_zero_smul_eq2 B hγ t).2,
    smul_eq_add_smul3 _ _ _ (Struct39.inner__eq_inner__add_inner_2 o h6 kt), smul_eq_add_smul3 _ _ _ (Struct39.inner__eq_inner__add_inner_2 o' h6.symm kt.symm), fn206]
  norm_num

section Products
open Classical
include hγ'
theorem inner__mulSum_eq_integral_mul_zero (s t) :
    inner_ (mulSum B γ s) (mulSum B γ' t) = if s = t then ∫ μ, (γ μ * γ' μ : ℝ) ∂B.m else 0 := by
  split_ifs with h
  exacts [h ▸ B.inner__eq3 hγ hγ' (absInfty_ne_zero2 s), B.inner__eq_zero13 hγ hγ' (linearIndependent_zMod_absInfty2 h)]
theorem inner__mulSum_eq_zero_sub_integral_mul (s t) :
    inner_ (mulSum B γ s) (hyp B γ' t) = if s = t then 0 else -∫ μ, (γ μ * γ' μ : ℝ) ∂B.m := by
  split_ifs with h
  exacts [B.inner__eq_zero17 hγ hγ' (isFinCovec_absInfty t) (absInfty_ne_zero2 s) (absInfty_eq_zero_iff_eq.2 h.symm),
    B.inner__eq_sub hγ hγ' (isFinCovec_absInfty t) (absInfty_ne_zero (Ne.symm h))]
theorem inner__eq_integral_mul (s t) :
    inner_ (hyp B γ s) (hyp B γ' t) = if s = t then ∫ μ, (γ μ * γ' μ : ℝ) ∂B.m else 0 := by
  split_ifs with h
  exacts [h ▸ B.inner__eq4 hγ hγ' (isFinCovec_absInfty s),
    B.inner__eq_zero12 hγ hγ' (isFinCovec_absInfty s) (isFinCovec_absInfty t) (linearIndependent_zMod_absInfty h)]
theorem inner__mulSum_eq_zero (h0 : ∀ μ, γ μ * γ' μ = 0) (s t) : inner_ (mulSum B γ s) (mulSum B γ' t) = 0 ∧
    inner_ (mulSum B γ s) (hyp B γ' t) = 0 ∧ inner_ (hyp B γ s) (hyp B γ' t) = 0 := by
  have : ∫ μ, (γ μ * γ' μ : ℝ) ∂B.m = 0 := by simp only [← NNReal.coe_mul, h0, NNReal.coe_zero, integral_zero]
  simp [inner__mulSum_eq_integral_mul_zero B hγ hγ', inner__mulSum_eq_zero_sub_integral_mul B hγ hγ', inner__eq_integral_mul B hγ hγ', this]
end Products

omit hγ in
def Pred63 (γ : ℝ → ℝ≥0) (y : M.F) : Prop := ∀ s, 0 ≤ inner_ y (mulSum B γ s) ∧ 0 ≤ inner_ y (hyp B γ s)
variable {B} {y y' : M.F}
theorem pred56 (h : B.IsFinCovecImpNe y) : Pred63 B γ y := fun s =>
  ⟨((h.field44 hγ).1 _ (absInfty_ne_zero2 s)).ge, ((h.field44 hγ).2.1 _ (isFinCovec_absInfty s)).ge⟩
include hγ' in
theorem pred_mulSum (h0 : ∀ μ, γ μ * γ' μ = 0) (s) : Pred63 B γ' (mulSum B γ s) := fun t =>
  ⟨(inner__mulSum_eq_zero B hγ hγ' h0 s t).1.ge, (inner__mulSum_eq_zero B hγ hγ' h0 s t).2.1.ge⟩
omit hγ in
theorem Pred63.box (h : Pred63 B γ y) (h' : Pred63 B γ y') : Pred63 B γ (y ⊞₂ y') := fun s => by
  simp only [inner__eq_inner_ (y ⊞₂ y')]
  exact ⟨zero_le_inner_2 (inner__eq_inner_ y _ ▸ (h s).1) (inner__eq_inner_ y' _ ▸ (h' s).1),
    zero_le_inner_2 (inner__eq_inner_ y _ ▸ (h s).2) (inner__eq_inner_ y' _ ▸ (h' s).2)⟩
theorem Pred63.struct_struct_struct (h : Pred63 B γ y) : Struct39 (V B γ) (V' B γ) y := by
  have pair := eq_mulSum_and_eq B hγ (OnePoint.coe_ne_infty (0 : ZMod p))
  refine struct35 (opposite7 B hγ) ?_ ?_
  · rw [pair.1]; exact zero_le_inner_2 (h _).1 (h _).1
  · rw [pair.2]; exact zero_le_inner_2 (h _).2 (h _).2
theorem Pred63.aux476 (h : Pred63 B γ y) (hst : t ≠ s) : Struct39 (mulSum B γ s) (hyp B γ t) y :=
  struct35 (B.opposite2 hγ (isFinCovec_absInfty t) (absInfty_ne_zero hst)) (h s).1 (h t).2
theorem Pred63.pred_pred (h : Pred63 B γ y) (hst : s ≠ t) : RFiltration.Pred64 (fn203 B γ s) (fn203 B γ t) y := by
  have pos : ∀ u, 0 ≤ inner_ y (fn203 B γ u) := fun u => by
    rw [fn203, inner__smul_eq_mul_inner_2]
    exact mul_nonneg (NNReal.coe_nonneg _) (zero_le_inner_2 (h u).1 (h u).2)
  exact ((opposite11 B hγ hst).eq_pred_iff y).2 (struct35 (opposite11 B hγ hst) (pos s) (pos t))

theorem neImp {I : Set ℝ} (hI : γ = I.indicator Real.toNNReal) :
    NeImpOpposite p fun v => fn203 B γ (Function.invFun (ptEmb p) v) where
  opposite2 s s' h := by simpa only [invFun_ptEmb_eq_fbar_ptEmb_eq] using opposite11 B hγ h
  field124 s := by
    classical
    let T : Finset (OnePoint (ZMod p)) := {((0 : ZMod p) : OnePoint _), ((1 : ZMod p) : OnePoint _), OnePoint.infty}
    have card : T.card = 3 := Finset.card_eq_three.2 ⟨_, _, _, by simp, by simp, by simp, rfl⟩
    have three := (B.B.setImpGeOne I ⟨γ, hγ⟩ (congrFun hI)).aux17 B.mass T card s
    simp only [invFun_ptEmb_eq_fbar_ptEmb_eq, eq_dimOf_field B hγ]
    rw [frobLimit_eq_gt_eq2, ← three]
    congr 2
    ext v
    simp [T, ptEmb]
theorem Pred63.zeroOne_eq_gt_invFun (h : Pred63 B γ y) : ZeroOneAnd (fun v => fn203 B γ (Function.invFun (ptEmb p) v)) y := by
  have h₀ : ((0 : Fbar p) : OnePoint (Fbar p)) = ptEmb p (0 : ZMod p) := by simp [ptEmb]
  have h₁ : ((1 : Fbar p) : OnePoint (Fbar p)) = ptEmb p (1 : ZMod p) := by simp [ptEmb]
  have h₂ : (OnePoint.infty : OnePoint (Fbar p)) = ptEmb p OnePoint.infty := by simp [ptEmb]
  simp only [ZeroOneAnd, h₀, h₁]
  rw [h₂]
  simp only [invFun_ptEmb_eq_fbar_ptEmb_eq]
  exact ⟨h.pred_pred hγ (by simp), h.pred_pred hγ (by simp), h.pred_pred hγ (by simp)⟩

omit hγ in
theorem smul_eq_smul18 {n n' : M.F} (hn : RFiltration.Opposite n n') (hy : Struct39 n n' y) (hy' : Struct39 n n' y') (c : ℝ≥0) :
    y ⊞₂ c • n ⊞₂ y' = y ⊞₂ y' ⊞₂ c • n := by
  rw [eq70 _ y', eq70 y y', Struct39.eq520 (smul_zero2 hn c) (hy'.smul8 c) (hy.smul8 c)]

theorem eqGt_eq_gt_smul_mulSum_eq_card {I : Set ℝ} (hI : γ = I.indicator Real.toNNReal) (ω : ℝ≥0) (N : Finset (OnePoint (ZMod p)))
    {y : OnePoint (ZMod p) → M.F} (hy : ∀ v ∈ N, Pred63 B γ (y v)) (s) :
    eqGtEq5 p N (fun v => ω • mulSum B γ v ⊞₂ y v) s =
      ((N.card * ω - eqGtAbbrev N ω) / 2) • V B γ ⊞₂ eqGtAbbrev N ω • mulSum B γ (eq12 N ω s) ⊞₂ eqGtEq5 p N y s := by
  have o := opposite7 B hγ
  have h6 := fun v => (struct_struct_struct B hγ hγ v).1
  have x2 := fun v fn94 => (hy v fn94).struct_struct_struct hγ
  have split : ∀ (c : ℝ≥0) v, c • mulSum B γ v = c • fn203 B γ v ⊞₂ (c / 2) • V B γ := fun c v => by
    rw [← (one_div_ge_zero_smul_eq2 B hγ v).1, smul_eq_smul, ← mul_smul, mul_one_div]
  have fn127 : ∀ v ∈ N, ω • mulSum B γ v ⊞₂ y v = ω • fn203 B γ v ⊞₂ y v ⊞₂ (ω / 2) • V B γ := fun v fn94 => by
    rw [split, smul_eq_smul18 o ((h6 v).smul ω) (x2 v fn94)]
  have S : eqGtEq5 p N (fun v => ω • fn203 B γ v ⊞₂ y v) s = eqGtAbbrev N ω • fn203 B γ (eq12 N ω s) ⊞₂ eqGtEq5 p N y s := by
    have := frobLimit_map_ptEmb_eq_gt_smul_ptEmb p (totalOf_eq_one B) (neImp hγ hI) N (fun v => y (Function.invFun (ptEmb p) v))
      (fun v fn94 => by simpa using (hy v fn94).zeroOne_eq_gt_invFun hγ) (fun _ => ω) (fun _ => ω) (fun _ _ => rfl) s
    simpa only [invFun_ptEmb_eq_fbar_ptEmb_eq, eqGtEq5] using this
  have weights : eqGtAbbrev N ω / 2 + (N.card * ω - eqGtAbbrev N ω) / 2 = N.card * (ω / 2) := by
    rw [← add_div, add_tsub_cancel_of_le (by simpa using le_sum_mem2 N fun _ => ω), mul_div_assoc]
  rw [eqGt_eq_eqGt8 N s fn127, eqGt_eq_gt_smul_eq_eqGt_card N s o fun v fn94 => Struct39.box o ((h6 v).smul ω) (x2 v fn94), S,
    ← smul_eq_smul18 o ((h6 _).smul _) (struct_eqGt N s o x2), split, eq70 (_ • V B γ), smul_eq_add_smul6, weights]

end CoreLib.ModP.NSStructStructStruct
