module

public import Arithmetic.CoreLib.ModP.Opposite
public import Arithmetic.CoreLib.ModP.AbsZeroEqGtDirac
public import Arithmetic.CoreLib.FinSystem.DimOfEqAppEqApp

@[expose] public section

open MeasureTheory
open scoped NNReal ENNReal BigOperators Measure
noncomputable section
namespace CoreLib.ModP.NSPred6
open MetricCone ProjLine LatticeSystem FinSystem
variable {K : Type} [Field K] {M : FinSystem.{0} K} (p : ℕ) [Fact p.Prime] [CharP K p] [Algebra (ZMod p) K]
  [IsAlgClosed K]

def smulSectionOne (L : OnePoint K → bool2 M) (c : ℝ≥0) (s : OnePoint K) : bool2 (aux38 M) :=
  fn101 (fn234 M) dimOf_eq_aux_app (L s) ⊞₂ c • fn87 M s

section One
variable (hM : M.totalOf = 1) {L : OnePoint K → bool2 M} {c : ℝ≥0} {s s' : OnePoint K}
include hM
omit [IsAlgClosed K]

theorem struct_smul_dimOf (h : s ≠ s') (c : ℝ≥0) (x : bool2 M) :
    Struct39 (c • fn87 M s) (c • fn87 M s') (fn101 (fn234 M) dimOf_eq_aux_app x) :=
  Struct39.smul8 (((opposite18 hM h).eq_pred_iff _).1 (pred_dimOf hM s s' x)) c

theorem opposite_smulSection (h : s ≠ s') (o : RFiltration.Opposite (L s) (L s')) : RFiltration.Opposite (smulSectionOne L c s) (smulSectionOne L c s') :=
  (aux447 (smul_zero2 (opposite18 hM h) c) ((opposite_iff_opposite _ _).2 o) (struct_smul_dimOf hM h c _) (struct_smul_dimOf hM h c _)).1

theorem pred_smulSection_dimOf (h : s ≠ s') (o : RFiltration.Opposite (L s) (L s')) {y : bool2 M} (k : RFiltration.Pred64 (L s) (L s') y) :
    RFiltration.Pred64 (smulSectionOne L c s) (smulSectionOne L c s') (fn101 (fn234 M) dimOf_eq_aux_app y) :=
  ((opposite_smulSection hM h o).eq_pred_iff _).2 <|
    (aux447 (smul_zero2 (opposite18 hM h) c) ((opposite_iff_opposite _ _).2 o) (struct_smul_dimOf hM h c _) (struct_smul_dimOf hM h c _)).2 _
      (struct_smul_dimOf hM h c y) ((((opposite_iff_opposite _ _).2 o).eq_pred_iff _).1 (pred82 _ _ o k))

theorem smulSection_lawOn_eq_lawOn (hc : c ≠ 0) (s : OnePoint K) : (smulSectionOne L c s).lawOn = (L s).lawOn ∗ oneZero (c * (1 / 2)) := by
  have prod := RFiltration.joint_eq_prod_lawOn (x := fn101 (fn234 M) dimOf_eq_aux_app (L s)) (y := c • fn87 M s) fun a b =>
    dimOf_eq_dimOf_mul (indep_range_app_unit_abs_exists_eq hM) ⟨_, rfl⟩ ⟨s, _, RFiltration.smul_step_step hc _ b⟩
  rw [smulSectionOne, RFiltration.lawOn_eq_joint_map, prod, fn101, RFiltration.pushforward_lawOn_eq_lawOn,
    smul_lawOn_eq_oneZero (x := fn87 M s) (lawOn_one_div_eq (L := subUnitAbbrev (aux38 M)) (aux_totalOf_eq_one hM) (dimOf_eq_one_div hM s)) hc]
  rfl

theorem dist_dimOf_smulSection_eq (s : OnePoint K) : dist (fn101 (fn234 M) dimOf_eq_aux_app (L s)) (smulSectionOne L c s) = c * (1 / 2) := by
  rw [smulSectionOne, dist_eq_nrm2, nrm_smul_eq_mul_nrm, fn87, nrm_eq_one_div (L := subUnitAbbrev (aux38 M)) (aux_totalOf_eq_one hM) (dimOf_eq_one_div hM s)]
end One

omit [CharP K p] [IsAlgClosed K] in
theorem zeroOne_iff_pred_ptEmb {L : OnePoint K → bool2 M} {y : bool2 M} : ZeroOneAnd L y ↔
    RFiltration.Pred64 (L (ptEmb p (0 : ZMod p))) (L (ptEmb p (1 : ZMod p))) y ∧
      RFiltration.Pred64 (L (ptEmb p (0 : ZMod p))) (L (ptEmb p .infty)) y ∧
        RFiltration.Pred64 (L (ptEmb p (1 : ZMod p))) (L (ptEmb p .infty)) y := by
  rw [ptEmb_eq_zero_zMod_eq_zero, ptEmb_eq_one_zMod_eq_one, ptEmb_eq_infty_eq_infty, ZeroOneAnd]

omit [CharP K p] [IsAlgClosed K] in
theorem zeroOne2 {M' : FinSystem.{0} K} {L : OnePoint K → bool2 M} {L' : OnePoint K → bool2 M'} {y : bool2 M} {y' : bool2 M'}
    (h : ∀ s s', s ≠ s' → RFiltration.Pred64 (L (ptEmb p s)) (L (ptEmb p s')) y → RFiltration.Pred64 (L' (ptEmb p s)) (L' (ptEmb p s')) y')
    (k : ZeroOneAnd L y) : ZeroOneAnd L' y' :=
  (zeroOne_iff_pred_ptEmb p).2 (((zeroOne_iff_pred_ptEmb p).1 k).imp (h _ _ (by simp)) (And.imp (h _ _ (by simp)) (h _ _ (by simp))))

theorem neImp_smulSection_ge_zero (hM : M.totalOf = 1) {L : OnePoint K → bool2 M} (hL : NeImpOpposite p L) (i : ℕ) :
    NeImpOpposite p (smulSectionOne L ((p : ℝ≥0) ^ i)⁻¹) where
  opposite2 s s' h := opposite_smulSection hM ((ptEmb p).injective.ne h) (hL.opposite2 s s' h)
  field124 s := by
    have ne : ((p : ℝ≥0) ^ i)⁻¹ ≠ 0 := inv_ne_zero (pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero))
    refine (frobLimit_eq_gt_eq_frobLimit p (fn6 K) (fun v => fn101 (fn234 M) dimOf_eq_aux_app (L v)) (fun v => ((p : ℝ≥0) ^ i)⁻¹ • fn87 M v)
      (ptEmb p s) (indep_range_app_unit_abs_exists_eq hM) (fun v _ a => .gen ⟨_, rfl⟩) fun v _ a => .gen ⟨v, _, RFiltration.smul_step_step ne _ a⟩).trans ?_
    rw [frobLimit_eq_gt_eq2, hL.field124 s, (neImp_eq_gt_ge p (neImp2 p hM) i).field124 s, smulSectionOne]

omit [IsAlgClosed K] in
theorem dimOf_eq_comp_app_unit_eq_dimOf {N P : FinSystem.{0} K} {φ : M.toLatticeSystem.Hom N.toLatticeSystem} (hφ : ∀ A, dimOf (M := N) (φ.app Unit A) = dimOf A)
    {ψ : N.toLatticeSystem.Hom P.toLatticeSystem} (hψ : ∀ A, dimOf (M := P) (ψ.app Unit A) = dimOf A) (A : M.Sub Unit) :
    dimOf (M := P) ((ψ.comp φ).app Unit A) = dimOf A := (hψ _).trans (hφ A)

omit [IsAlgClosed K] in
theorem comp_dimOf_eq {N P : FinSystem.{0} K} (φ : M.toLatticeSystem.Hom N.toLatticeSystem) (hφ) (ψ : N.toLatticeSystem.Hom P.toLatticeSystem) (hψ) (x : bool2 M) :
    fn101 (ψ.comp φ) (dimOf_eq_comp_app_unit_eq_dimOf hφ hψ) x = fn101 ψ hψ (fn101 φ hφ x) := RFiltration.ext rfl

structure Struct62 (L : OnePoint K → bool2 M) (r : ℝ) (ν : Measure ℝ) where
  N : FinSystem.{0} K
  mass : N.totalOf = 1
  φ : M.toLatticeSystem.Hom N.toLatticeSystem
  subUnitDimOf : ∀ A : M.Sub Unit, dimOf (M := N) (φ.app Unit A) = dimOf A
  T : OnePoint K → bool2 N
  neImp : NeImpOpposite p T
  pred5 : ∀ s s' y, s ≠ s' → RFiltration.Pred64 (L (ptEmb p s)) (L (ptEmb p s')) y →
    RFiltration.Pred64 (T (ptEmb p s)) (T (ptEmb p s')) (fn101 φ subUnitDimOf y)
  dist_le : ∀ s, dist (T s) (fn101 φ subUnitDimOf (L s)) ≤ r
  tail : ∀ s (A : ℝ≥0), ∃ y, RFiltration.Eq5 y (A + r) ∧ dist (T s) y ≤ dist (L s) ((L s).aux11 A)
  law : ∀ s, (T s).lawOn = (L s).lawOn ∗ ν

variable {p} {L : OnePoint K → bool2 M} {r r' : ℝ} {ν : Measure ℝ}

def Struct62.trivObj (hM : M.totalOf = 1) (hL : NeImpOpposite p L) : Struct62 p L 0 (Measure.dirac 0) where
  N := M
  mass := hM
  φ := Hom.fn177 _
  subUnitDimOf _ := rfl
  T := L
  neImp := hL
  pred5 _ _ _ _ k := k
  dist_le s := (dist_self (L s)).le
  tail s A := ⟨_, (add_zero (A : ℝ)).symm ▸ RFiltration.aux323 (L s) A, le_rfl⟩
  law _ := (Measure.conv_dirac_zero _).symm

def Struct62.aux42 [SFinite ν] (S : Struct62 p L r ν) (i : ℕ) (h : r + (((p : ℝ≥0) ^ i)⁻¹ : ℝ≥0) * (1 / 2) ≤ r') :
    Struct62 p L r' (ν ∗ oneZero ((((p : ℝ≥0) ^ i)⁻¹ : ℝ≥0) * (1 / 2))) where
  N := aux38 S.N
  mass := aux_totalOf_eq_one S.mass
  φ := (fn234 S.N).comp S.φ
  subUnitDimOf := dimOf_eq_comp_app_unit_eq_dimOf S.subUnitDimOf dimOf_eq_aux_app
  T := smulSectionOne S.T ((p : ℝ≥0) ^ i)⁻¹
  neImp := neImp_smulSection_ge_zero p S.mass S.neImp i
  pred5 s s' y ne k := by
    rw [comp_dimOf_eq S.φ S.subUnitDimOf _ dimOf_eq_aux_app]
    exact pred_smulSection_dimOf S.mass ((ptEmb p).injective.ne ne) (S.neImp.opposite2 s s' ne) (S.pred5 s s' y ne k)
  dist_le s := by
    rw [comp_dimOf_eq S.φ S.subUnitDimOf _ dimOf_eq_aux_app]
    refine (dist_triangle_left _ _ (fn101 (fn234 S.N) dimOf_eq_aux_app (S.T s))).trans ?_
    have := (isometry4 (fn234 S.N) dimOf_eq_aux_app).dist_eq (S.T s) (fn101 S.φ S.subUnitDimOf (L s))
    exact (add_le_add (dist_dimOf_smulSection_eq S.mass s).le (this.trans_le (S.dist_le s))).trans (by linarith)
  tail s A := by
    obtain ⟨y, hy, imp2⟩ := S.tail s A
    refine ⟨fn101 (fn234 S.N) dimOf_eq_aux_app y ⊞₂ ((p : ℝ≥0) ^ i)⁻¹ • fn87 S.N s,
      (Eq5.box (Eq5.pushforward _ _ _ hy) ((one_div2 _).smul _)).mono (by linarith), (dist_dist2 ..).trans ?_⟩
    rwa [dist_self, add_zero, (isometry4 _ _).dist_eq]
  law s := by
    rw [smulSection_lawOn_eq_lawOn S.mass (inv_ne_zero (pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero))), S.law,
      Measure.conv_assoc]

variable (p) in
def zeroAdd (i₀ n : ℕ) : ℝ := (((p : ℝ≥0) ^ (i₀ + n))⁻¹ : ℝ≥0)

theorem zero_lt_zeroAdd (i₀ n : ℕ) : 0 < zeroAdd p i₀ n := by
  have := (Fact.out : p.Prime).pos
  unfold zeroAdd
  positivity

theorem mul_zeroAdd_add_one (i₀ n : ℕ) : 2 * zeroAdd p i₀ (n + 1) ≤ zeroAdd p i₀ n := by
  have two : (2 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).two_le
  have e : zeroAdd p i₀ n = p * zeroAdd p i₀ (n + 1) := by
    simp only [zeroAdd, ← add_assoc, pow_succ]
    push_cast
    field_simp
  rw [e]
  exact mul_le_mul_of_nonneg_right two (zero_lt_zeroAdd _ _).le

theorem nonempty_struct_zeroAdd_zero (hM : M.totalOf = 1) (hL : NeImpOpposite p L) (i₀ n : ℕ) :
    Nonempty (Struct62 p L (zeroAdd p i₀ 0 - zeroAdd p i₀ n) (absZeroEqGtDirac (zeroAdd p i₀) n)) := by
  induction n with
  | zero => rw [sub_self]; exact ⟨Struct62.trivObj hM hL⟩
  | succ n ih =>
    refine ⟨ih.some.aux42 (i₀ + n) ?_⟩
    change _ + zeroAdd p i₀ n * _ ≤ _
    linarith [mul_zeroAdd_add_one (p := p) i₀ n]
end CoreLib.ModP.NSPred6
