module

public import Arithmetic.CoreLib.ModP.Box
public import Arithmetic.CoreLib.ModP.FrobLimitMapPtEmbEqGtSmulPtEmb
public import Arithmetic.CoreLib.ModP.CurveReduction
public import Arithmetic.CoreLib.ModP.FrobLimitEqGtEqGtFrobLimitEq
public import Arithmetic.CoreLib.ProjLine.LawOnEqLawOn
import Arithmetic.CoreLib.ModP.NrmFrobLimitEqGt
import Arithmetic.CoreLib.ModP.NrmEqNrm

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace CoreLib.ModP
open MetricCone Convexity

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K]
variable {M N : FinSystem.{0} K} {a : SysAction (GLfin p) M} {b : SysAction (GLfin p) N}
open Classical in
def field19 (z : OnePoint (ZMod p) → M.F) (t : OnePoint K) : M.F :=
  frobLimit p (Finset.univ.map (ptEmb p)) (fun v => z (Function.invFun (ptEmb p) v)) t
def fn233 (z : OnePoint (ZMod p) → M.F) : ℝ := nrm (field19 z OnePoint.infty)
namespace VecImpCovec
def star (X : VecImpCovec a) (l : ℝ≥0) (t : OnePoint K) : M.F := field19 (fun s => l • X.fn203 s) t
def S (X : VecImpCovec a) : ℝ := nrm (X.star 1 OnePoint.infty)
def NrmStarOne (X : VecImpCovec a) : Prop :=
  nrm (X.star 1 OnePoint.infty) = (p - 1) * nrm (X.fn203 OnePoint.infty)
def fieldEqGt (X : VecImpCovec a) : M.F := field19 (fun s => X.F (absInftyEqGtOne s)) OnePoint.infty
def fn109 (X : VecImpCovec a) : ℝ := nrm X.fieldEqGt ^ 2
def field32 (X L : VecImpCovec a) : ℝ :=
  dist (((p : ℝ≥0) + 1) • X.fn203 OnePoint.infty) ((2 : ℝ≥0) • L.fn203 OnePoint.infty)
structure CompatEqSection (X P : VecImpCovec a) : Prop where
  compat : ZeroAndZero X P
  field124 : P.NrmStarOne
  eq : X.S = field32 X P
end VecImpCovec

section Sec129
omit [Infinite K] [CharP K p] [PerfectRing K p]
theorem invFun_ptEmb_eq_fbar_ptEmb_eq (s : OnePoint (ZMod p)) : Function.invFun (ptEmb (K := K) p) (ptEmb p s) = s :=
  Function.leftInverse_invFun (ptEmb p).injective s
theorem map_ptEmb_eq_card : (Finset.univ.map (ptEmb (K := K) p)).card = p + 1 := by
  rw [Finset.card_map, Finset.card_univ, card_onePoint_zMod_eq_add_one]
theorem sum_mem_map_ptEmb_eq_invFun {A : Type*} [AddCommMonoid A] (f : OnePoint (ZMod p) → A) :
    ∑ v ∈ Finset.univ.map (ptEmb (K := K) p), f (Function.invFun (ptEmb p) v) = ∑ s, f s := by
  simp only [Finset.sum_map, invFun_ptEmb_eq_fbar_ptEmb_eq]
private theorem le_map_ptEmb_eq : 3 ≤ (Finset.univ.map (ptEmb (K := K) p)).card := by
  have := (Fact.out : p.Prime).two_le
  rw [map_ptEmb_eq_card]; omega
private theorem card_eq2 : ((Finset.univ.map (ptEmb (K := K) p)).card : ℝ) - 2 = p - 1 := by
  rw [map_ptEmb_eq_card]; push_cast; ring
private theorem memNe_map_ptEmb_eq {z : OnePoint (ZMod p) → M.F} (ho : ∀ s t, s ≠ t → RFiltration.Opposite (z s) (z t)) {n : ℝ}
    (hn : ∀ s, nrm (z s) = n) : MemNeImp (Finset.univ.map (ptEmb p)) (fun v => z (Function.invFun (ptEmb p) v)) n := by
  refine ⟨fun a ha b hb hab => ho _ _ ?_, fun _ _ => hn _⟩
  obtain ⟨s, -, rfl⟩ := Finset.mem_map.1 ha
  obtain ⟨t, -, rfl⟩ := Finset.mem_map.1 hb
  rw [invFun_ptEmb_eq_fbar_ptEmb_eq, invFun_ptEmb_eq_fbar_ptEmb_eq]
  exact fun e => hab (congrArg _ e)
private theorem VecImpCovec.memNe_map_ptEmb_eq_gt_invFun_ptEmb (X : VecImpCovec a) : MemNeImp (Finset.univ.map (ptEmb p))
    (fun v => X.fn203 (Function.invFun (ptEmb p) v)) (nrm (X.fn203 OnePoint.infty)) :=
  memNe_map_ptEmb_eq (fun _ _ h => X.opposite13 h) fun s => X.nrm_eq_nrm10 s _
end Sec129
theorem eq_nrm_zero_map (z : OnePoint (ZMod p) → M.F) :
    fn233 z = nrm (zero7 p (Finset.univ.map (ptEmb p)) fun v => z (Function.invFun (ptEmb p) v)) := (nrm_zero_eq_nrm p _ _ _).symm
theorem eq_gt_eq9 (φ : M.toLatticeSystem.Hom N.toLatticeSystem) (h : ∀ A : M.Sub Unit, FinSystem.dimOf (M := N) (φ.app Unit A) = FinSystem.dimOf A)
    (z : OnePoint (ZMod p) → M.F) : fn233 (fun s => FinSystem.fn101 φ h (z s)) = fn233 z :=
  (congrArg nrm (frobLimit_eq_gt_eq2 p _ _ _ φ h)).trans (nrm_eq_nrm16 φ h _)
theorem eq_gt_smul_eq2 (γ : GL (Fin 2) (ZMod p)) (z : OnePoint (ZMod p) → M.F) : fn233 (fun s => z (γ • s)) = fn233 z := by
  classical
  set γ' : GL (Fin 2) K := γ.map (algebraMap (ZMod p) K) with hγ
  have move : ∀ s, γ' • ptEmb p s = ptEmb p (γ • s) := fun s => (OnePoint.map_smul _ γ s).symm
  have nodes : (Finset.univ.map (ptEmb p)).image (γ' • ·) = Finset.univ.map (ptEmb (K := K) p) := by
    ext v
    simp only [Finset.mem_image, Finset.mem_map, Finset.mem_univ, true_and, exists_exists_eq_and, move]
    exact ⟨fun ⟨s, h⟩ => ⟨_, h⟩, fun ⟨s, h⟩ => ⟨γ⁻¹ • s, by rwa [smul_inv_smul]⟩⟩
  have h := frobLimit_image_smul_eq p (Finset.univ.map (ptEmb p)) (fun v => z (γ • Function.invFun (ptEmb p) v)) OnePoint.infty γ'
  rw [nodes, frobLimit_eq_frobLimit2 p _ _ (fun v => z (Function.invFun (ptEmb p) v)) _ fun v fn94 => ?_] at h
  · exact (congrArg nrm h).symm.trans (nrm_frobLimit_eq_nrm_frobLimit p _ _ _ _)
  · obtain ⟨s, -, rfl⟩ := Finset.mem_map.1 fn94
    rw [inv_smul_eq_iff.2 ((move (γ⁻¹ • s)).trans (by rw [smul_inv_smul])).symm, invFun_ptEmb_eq_fbar_ptEmb_eq, invFun_ptEmb_eq_fbar_ptEmb_eq,
      smul_inv_smul]
theorem eq_gt_ge_zero (z : OnePoint (ZMod p) → M.F) : fn233 (fun s => (p : ℝ≥0) • z s) = p * fn233 z := by
  have h := frobLimit_map_ptEmb_eq p (fun v : OnePoint K => z (Function.invFun (ptEmb p) v)) OnePoint.infty Finset.univ 1
  rw [pow_one] at h
  exact (nrm_frobLimit_eq_nrm_frobLimit p _ _ _ _).trans ((congrArg nrm h).trans (nrm_smul_eq_mul_nrm _ _))
theorem VecImpCovec.eq427 (X : VecImpCovec a) : X.S = fn233 X.fn203 := by simp only [S, star, _root_.one_smul, fn233]
theorem VecImpCovec.nrmStar_iff_eq_sub (X : VecImpCovec a) : X.NrmStarOne ↔ X.S = (p - 1) * nrm (X.fn203 OnePoint.infty) := Iff.rfl

variable [IsAlgClosed K]
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
theorem le_eq_gt_unit (hM : M.totalOf = 1) (d : FinSystem.FintypeSubImp M N) (z : OnePoint (ZMod p) → M.F) :
    fn233 z ≤ fn233 fun s => d.unit2 (z s) := nrm_frobLimit_le_nrm_frobLimit_eq_gt p _ _ _ d _
theorem le_add_sum_dist (hM : M.totalOf = 1) (z z' : OnePoint (ZMod p) → M.F) :
    fn233 z ≤ fn233 z' + ∑ s, dist (z s) (z' s) := by
  have h := dist_frobLimit_le_sum_mem_dist p (Finset.univ.map (ptEmb p)) (fun v : OnePoint K => z (Function.invFun (ptEmb p) v))
    (fun v => z' (Function.invFun (ptEmb p) v)) OnePoint.infty
  rw [sum_mem_map_ptEmb_eq_invFun fun s => dist (z s) (z' s)] at h
  exact (dist_triangle _ (field19 z' OnePoint.infty) 0).trans ((add_le_add_left h _).trans_eq (add_comm _ _))
theorem pow_le_pow_add_one_mul_add (hM : M.totalOf = 1) (z : OnePoint (ZMod p) → M.F) {n t : ℝ} (hn : ∀ s, nrm (z s) ^ 2 = n)
    (ht : ∀ s s', s ≠ s' → inner_ (z s) (z s') = t) : fn233 z ^ 2 ≤ (p ^ 2 + 1) * n + 2 * p * t := by
  refine nrm_frobLimit_pow_le map_ptEmb_eq_card (Fact.out : p.Prime).pos (fun _ _ => hn _) (fun v fn94 v' hv' h => ht _ _ ?_) _
  obtain ⟨s, -, rfl⟩ := Finset.mem_map.1 fn94
  obtain ⟨s', -, rfl⟩ := Finset.mem_map.1 hv'
  rw [invFun_ptEmb_eq_fbar_ptEmb_eq, invFun_ptEmb_eq_fbar_ptEmb_eq]
  exact fun e => h (congrArg _ e)
theorem eq_gt_pow_eq_pow_add_one (hM : M.totalOf = 1) (z : OnePoint (ZMod p) → M.F) {n n' : M.F} (h : RFiltration.Opposite n n')
    (hk : ∀ s, RFiltration.Pred64 n n' (z s)) (h0 : ∑ s, inner_ (z s) n = 0) :
    fn233 (fun s => z s ⊞₂ n) ^ 2 = fn233 z ^ 2 + (p + 1) ^ 2 * nrm n ^ 2 := by
  have h₁ := nrm_frobLimit_eq_gt_smul_pow_eq (p := p) (N := Finset.univ.map (ptEmb p))
    (z := fun v : OnePoint K => z (Function.invFun (ptEmb p) v)) h (fun _ _ => hk _) (fun _ => 1) (fun _ => 0)
    OnePoint.infty
  rw [sum_mem_map_ptEmb_eq_invFun fun s => inner_ (z s) n, h0] at h₁
  simpa [card_onePoint_zMod_eq_add_one, fn233, field19] using h₁
theorem eq_gt_div_ge (hM : M.totalOf = 1) (z : OnePoint (ZMod p) → M.F) (ho : ∀ s t, s ≠ t → RFiltration.Opposite (z s) (z t)) {n : ℝ}
    (hn : ∀ s, nrm (z s) = n) (h : (p - 1) * n ≤ fn233 z) : fn233 (fun s => (2 / ((p : ℝ≥0) + 1)) • z s) = 0 := by
  rw [eq_nrm_zero_map] at h ⊢
  refine (memNe_map_ptEmb_eq ho hn).nrm_zero_eq_gt le_map_ptEmb_eq (by rwa [card_eq2]) ?_
  rw [map_ptEmb_eq_card]
  push_cast
  field_simp
namespace VecImpCovec
variable {X Y Z L : VecImpCovec a} (hM : M.totalOf = 1)
include hM
theorem star_eq_smul_star (X : VecImpCovec a) (l : ℝ≥0) (t) : X.star l t = (l • X).star 1 t := by
  simp only [star, smul_eq_smul29, _root_.one_smul]
theorem nrm_star_eq_smul (X : VecImpCovec a) (l : ℝ≥0) (t) : nrm (X.star l t) = (l • X).S := by
  rw [star_eq_smul_star hM]
  exact nrm_frobLimit_eq_nrm_frobLimit p _ _ _ _
theorem Eqv.star (h : Eqv X Y) (l t) : X.star l t = Y.star l t := by simp only [VecImpCovec.star, h.fn203]
theorem Eqv.S (h : Eqv X Y) : X.S = Y.S := congrArg nrm (h.star hM 1 _)
theorem star_eq_unit_star (i : HomTov747052DimOf a b) (X : VecImpCovec a) (l t) : (X.fn266 i).star l t = i.unit2 (X.star l t) := by
  simp only [star, field19, eq_unit5, HomTov747052DimOf.unit2, ← smul_eq_smul42, frobLimit_eq_gt_eq2]
theorem eq452 (i : HomTov747052DimOf a b) (X : VecImpCovec a) : (X.fn266 i).S = X.S :=
  (congrArg nrm (star_eq_unit_star hM i X 1 _)).trans (nrm_eq_nrm16 _ _ _)
theorem eq417 (X : VecImpCovec a) : X.aux44.S = X.S := by
  obtain ⟨γ, h⟩ := eq_smul6 (K := K) (p := p)
  rw [eq427, eq427, funext (h X), eq_gt_smul_eq2]
theorem eq422 (X : VecImpCovec a) (ι) : (X.eq52 ι).S = X.S := by
  obtain ⟨g, h⟩ := eq_unit3 (a := a) ι
  rw [eq427, eq427, funext (h X)]
  exact eq_gt_eq9 _ _ _
theorem le248 {d : FintypeSubApp a b} {X' : VecImpCovec b} (h : d.Pred10 X X') : X.S ≤ X'.S := by
  rw [eq427, eq427, funext h.fn203]
  exact le_eq_gt_unit hM d.toFintypeSubImp _
theorem eq_add_one_pow (X : VecImpCovec a) : X.fn109 = (p + 1) ^ 2 * nrm (X.f 0) ^ 2 / 2 + X.S ^ 2 := by
  have ho : RFiltration.Opposite ((1 / 2 : ℝ≥0) • X.V) ((1 / 2 : ℝ≥0) • X.V') := smul_zero2 X.opposite7 _
  have h := eq_gt_pow_eq_pow_add_one hM X.fn203 ho (fun s => (pred_iff_struct ho).2
    (((pred_iff_struct X.opposite7).1 (X.zeroAnd13.pred_and_pred_absInfty s).1).smul8 _))
    (Finset.sum_eq_zero fun s _ => X.inner__one_div_ge s)
  simp only [(X.one_div_ge_zero_smul_eq2 _).1] at h
  rw [nrm_smul_eq_mul_nrm, mul_pow, nrm_pow_eq_mul_nrm_zero_pow, ← eq427] at h
  refine h.trans ?_
  push_cast
  ring
theorem le_sub_one_mul (X : VecImpCovec a) : X.S ≤ (p - 1) * nrm (X.fn203 OnePoint.infty) := by
  rw [eq427, eq_nrm_zero_map, ← card_eq2 (K := K)]
  exact X.memNe_map_ptEmb_eq_gt_invFun_ptEmb.nrm_zero_le_nrm (Nat.le_of_succ_le le_map_ptEmb_eq)
theorem leDistAddDist (X Y : VecImpCovec a) : X.S ≤ Y.S + (p + 1) * dist (X.fn203 OnePoint.infty) (Y.fn203 OnePoint.infty) := by
  have h := le_add_sum_dist hM X.fn203 Y.fn203
  rw [Finset.sum_congr rfl fun s _ => dist_eq_dist14 X Y s OnePoint.infty, Finset.sum_const, Finset.card_univ, card_onePoint_zMod_eq_add_one,
    nsmul_eq_mul, Nat.cast_succ] at h
  rwa [eq427, eq427]
theorem ge_zero_smul_eq_mul (X : VecImpCovec a) : ((p : ℝ≥0) • X).S = p * X.S := by
  rw [eq427, eq427, funext (smul_eq_smul29 _ X), eq_gt_ge_zero]
omit [IsAlgClosed K] hM in
theorem field_pow_eq_add (h : ZeroAndZero X L) : field32 X L ^ 2 =
    ((p + 1) ^ 2 * nrm (X.f 0) ^ 2 - 4 * (p + 1) * eq63 X L + 4 * nrm (L.f 0) ^ 2) / 2 := by
  rw [field32, dist_pow_eq_pow_add, nrm_smul_eq_mul_nrm, nrm_smul_eq_mul_nrm, inner__smul_eq_inner_, mul_pow, mul_pow, nrm_pow_eq_nrm_pow_div, nrm_pow_eq_nrm_pow_div, h.inner__eq_div2]
  push_cast
  ring
theorem NrmStarOne.div_ge_zero_add (h : L.NrmStarOne) : ((2 / ((p : ℝ≥0) + 1)) • L).S = 0 := by
  rw [eq427, funext (smul_eq_smul29 _ L)]
  exact eq_gt_div_ge hM L.fn203 (fun _ _ h => L.opposite13 h) (fun s => L.nrm_eq_nrm10 s _) (eq427 L ▸ (nrmStar_iff_eq_sub L).1 h).ge
theorem le_field2 (X : VecImpCovec a) (h : L.NrmStarOne) : X.S ≤ field32 X L := by
  have h₁ := leDistAddDist hM X ((2 / ((p : ℝ≥0) + 1)) • L)
  have h₂ := MetricCone.dist_smul_eq_mul_dist ((p : ℝ≥0) + 1) (X.fn203 OnePoint.infty) ((2 / ((p : ℝ≥0) + 1)) • L.fn203 OnePoint.infty)
  rw [← mul_smul, mul_div_cancel₀ _ (by positivity), NNReal.coe_add, NNReal.coe_natCast, NNReal.coe_one] at h₂
  rwa [h.div_ge_zero_add hM, zero_add, smul_eq_smul29, ← h₂] at h₁
omit [IsAlgClosed K] hM in
private theorem NrmStarOne.finNrm (h : X.NrmStarOne) : ∃ w : CurveReduction p M, FinNrmEq (Finset.univ.map (ptEmb p))
    (fun v => X.fn203 (Function.invFun (ptEmb p) v)) (nrm (X.fn203 OnePoint.infty)) w :=
  X.memNe_map_ptEmb_eq_gt_invFun_ptEmb.finNrm le_map_ptEmb_eq (by rw [card_eq2, ← eq_nrm_zero_map, ← eq427]; exact ((nrmStar_iff_eq_sub X).1 h).ge)
theorem nrmStar2 (h : (p - 1) * nrm (X.fn203 OnePoint.infty) ≤ X.S) : X.NrmStarOne := le_antisymm (le_sub_one_mul hM X) h
theorem nrmStar (h : (p - 1) ^ 2 * nrm (X.fn203 OnePoint.infty) ^ 2 ≤ X.S ^ 2) : X.NrmStarOne :=
  nrmStar2 hM (le_of_sq_le_sq (by rwa [mul_pow]) (zero_le_nrm _))
open Classical in
theorem NrmStarOne.aux17 (h : X.NrmStarOne) (T : Finset (OnePoint (ZMod p))) (hT : T.card = 3) (s) :
    frobLimit p (T.map (ptEmb p)) (fun v => X.fn203 (Function.invFun (ptEmb p) v)) (ptEmb p s) = X.fn203 s := by
  obtain ⟨w, hw⟩ := h.finNrm
  have sub : T.map (ptEmb (K := K) p) ⊆ Finset.univ.map (ptEmb p) := Finset.map_subset_map.2 T.subset_univ
  rw [← zero_eq_frobLimit, (hw.mono sub).zero_eq_card_sub (X.memNe_map_ptEmb_eq_gt_invFun_ptEmb.mono sub) (by simp [hT]), Finset.card_map, hT,
    show ((3 - 2 : ℕ) : ℝ≥0) = 1 by norm_num, _root_.one_smul,
    hw.eq20 (Finset.mem_map_of_mem _ (Finset.mem_univ s)) (X.nrm_eq_nrm10 _ _), invFun_ptEmb_eq_fbar_ptEmb_eq]
theorem NrmStarOne.congr (h : X.NrmStarOne) (e : Eqv X Y) : Y.NrmStarOne := by
  rwa [nrmStar_iff_eq_sub, ← e.S hM, ← e.fn203]
theorem ge_zero_smul_nrmStar : ((p : ℝ≥0) • X).NrmStarOne ↔ X.NrmStarOne := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  rw [nrmStar_iff_eq_sub, nrmStar_iff_eq_sub, ge_zero_smul_eq_mul hM, smul_eq_smul29, nrm_smul_eq_mul_nrm, NNReal.coe_natCast, mul_left_comm,
    mul_right_inj' hp]
theorem NrmStarOne.ge_zero_pow_smul (h : X.NrmStarOne) (n : ℤ) : (((p : ℝ≥0) ^ n) • X).NrmStarOne := by
  have hp : (p : ℝ≥0) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  have step : ∀ n : ℤ, (((p : ℝ≥0) ^ (n + 1)) • X).NrmStarOne ↔ (((p : ℝ≥0) ^ n) • X).NrmStarOne := fun n => by
    rw [zpow_add_one₀ hp, mul_comm, ← VecImpCovec.smul_eq_mul_smul, ge_zero_smul_nrmStar hM]
  induction n using Int.induction_on with
  | zero => rwa [zpow_zero, VecImpCovec.one_ge_zero_smul]
  | succ n ih => exact (step n).2 ih
  | pred n ih => exact (step _).1 (by rwa [sub_add_cancel])
theorem zero_ge_zero_smul_nrmStar (X : VecImpCovec a) : ((0 : ℝ≥0) • X).NrmStarOne := nrmStar2 hM <| by
  rw [smul_eq_smul29, MetricCone.zero_ge_zero_smul, nrm_zero_eq_zero, mul_zero]
  exact zero_le_nrm _
theorem NrmStarOne.aux332 {X : ℕ → VecImpCovec a} (h : ∀ n, (X n).NrmStarOne)
    (hf : Tendsto (fun n => (X n).f 0) atTop (𝓝 (Y.f 0))) (hh : Tendsto (fun n => (X n).h 0) atTop (𝓝 (Y.h 0))) :
    Y.NrmStarOne := by
  have lim : Tendsto (fun n => dist ((X n).fn203 OnePoint.infty) (Y.fn203 OnePoint.infty)) atTop (𝓝 0) := by
    refine squeeze_zero (fun _ => dist_nonneg) (fun n => dist_le_dist_zero (X n) Y _) ?_
    simpa using ((tendsto_iff_dist_tendsto_zero.1 hf).add (tendsto_iff_dist_tendsto_zero.1 hh)).div_const 2
  have h₁ := ((tendsto_iff_dist_tendsto_zero.2 lim).dist (tendsto_const_nhds (x := (0 : M.F)))).const_mul ((p : ℝ) - 1)
  have h₂ := (lim.const_mul ((p : ℝ) + 1)).const_add Y.S
  rw [mul_zero, add_zero] at h₂
  exact nrmStar2 hM (le_of_tendsto_of_tendsto' h₁ h₂ fun n =>
    ((nrmStar_iff_eq_sub _).1 (h n)).ge.trans (leDistAddDist hM (X n) Y))
theorem NrmStarOne.aux462 {d : FintypeSubApp a b} {X' : VecImpCovec b} (h : X.NrmStarOne) (hd : d.Pred10 X X') :
    X'.NrmStarOne := by
  have hN : N.totalOf = 1 := (totalOf_eq_totalOf2 d.toFintypeSubImp).trans hM
  refine nrmStar2 hN (le_trans ?_ (le248 hM hd))
  rw [hd.fn203, FintypeSubApp.unit2, nrm_unit_eq_nrm3, (nrmStar_iff_eq_sub X).1 h]
theorem nrmStar_iff_nrmStar (i : HomTov747052DimOf a b) : (X.fn266 i).NrmStarOne ↔ X.NrmStarOne := by
  rw [nrmStar_iff_eq_sub, nrmStar_iff_eq_sub, eq452 hM, eq_unit5, HomTov747052DimOf.unit2, nrm_eq_nrm16]
theorem NrmStarOne.aux44 (h : X.NrmStarOne) : X.aux44.NrmStarOne := by
  obtain ⟨γ, hγ⟩ := eq_smul6 (K := K) (p := p)
  rwa [nrmStar_iff_eq_sub, eq417 hM, hγ, nrm_eq_nrm10 X _ OnePoint.infty]
theorem NrmStarOne.eq52 (h : X.NrmStarOne) (ι) : (X.eq52 ι).NrmStarOne := by
  obtain ⟨g, hg⟩ := eq_unit3 (a := a) ι
  rwa [nrmStar_iff_eq_sub, eq422 hM, hg, SysAction.unit2, nrm_eq_nrm16]
omit [IsAlgClosed K] hM [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K] in
private theorem Eq4.nrm_pow_eq_nrm_pow_div (h : Eq4 X Y Z) (h0 : VecImpCovec.eq63 X Y = 0) (s) :
    nrm (Z.fn203 s) ^ 2 = nrm (X.fn203 s) ^ 2 + nrm (Y.fn203 s) ^ 2 := by
  rw [h.fn203, nrm_pow_eq_nrm_pow_add_nrm, h.1.inner__eq_zero26 h0, mul_zero, add_zero]
theorem NrmStarOne.aux16 (h : Eq4 X Y Z) (h0 : eq63 X Y = 0) (hX : X.NrmStarOne) (hY : Y.NrmStarOne) :
    Z.NrmStarOne := by
  obtain ⟨w, hw⟩ := hX.finNrm
  obtain ⟨w', hw'⟩ := hY.finNrm
  refine nrmStar hM ?_
  rw [h.nrm_pow_eq_nrm_pow_div h0, eq427, funext h.fn203, eq_nrm_zero_map, ← card_eq2 (K := K)]
  exact hw.card_sub_pow_mul hw' X.memNe_map_ptEmb_eq_gt_invFun_ptEmb Y.memNe_map_ptEmb_eq_gt_invFun_ptEmb le_map_ptEmb_eq fun _ _ _ _ => h.1.inner__eq_zero26 h0 _ _
theorem NrmStarOne.eq7 (h : Eq4 X Y Z) (h0 : eq63 X Y = 0) (eqGt5 : Z.NrmStarOne) : X.NrmStarOne := by
  have h₁ : fn233 (fun s => X.fn203 s ⊞₂ Y.fn203 s) ^ 2 ≤ fn233 X.fn203 ^ 2 + _ :=
    nrm_frobLimit_eq_gt hM Y.memNe_map_ptEmb_eq_gt_invFun_ptEmb (Nat.le_of_succ_le le_map_ptEmb_eq) (fun _ _ _ _ => h.1.inner__eq_zero26 h0 _ _) _
  rw [← funext h.fn203, ← eq427, ← eq427, (nrmStar_iff_eq_sub Z).1 eqGt5, mul_pow, h.nrm_pow_eq_nrm_pow_div h0, card_eq2] at h₁
  exact nrmStar hM (by linarith)
theorem nrmStar3 (h : (p ^ 2 + 1) * nrm (X.f 0) ^ 2 ≤ X.fn109) : X.NrmStarOne := by
  rw [eq_add_one_pow hM] at h
  refine nrmStar hM ?_
  rw [nrm_pow_eq_nrm_pow_div]
  linarith
theorem CompatEqSection.aux462 {d : FintypeSubApp a b} {P : VecImpCovec a} {X' P' : VecImpCovec b} (h : CompatEqSection X P) (hX : d.Pred10 X X')
    (hP : d.Pred10 P P') : CompatEqSection X' P' := by
  have hN : N.totalOf = 1 := (totalOf_eq_totalOf2 d.toFintypeSubImp).trans hM
  obtain ⟨hc, hip⟩ := hX.zeroAnd11 hP h.compat
  have hu := h.field124.aux462 hM hP
  have hg : field32 X' P' = field32 X P := (sq_eq_sq₀ dist_nonneg dist_nonneg).1 <| by
    change field32 X' P' ^ 2 = field32 X P ^ 2
    rw [field_pow_eq_add hc, field_pow_eq_add h.compat, hip, hX.1, hP.1, FintypeSubApp.unit2, FintypeSubApp.unit2, nrm_unit_eq_nrm3, nrm_unit_eq_nrm3]
  exact ⟨hc, hu, le_antisymm (le_field2 hN X' hu) (by rw [hg, ← h.eq]; exact le248 hM hX)⟩
end VecImpCovec

end CoreLib.ModP
