module

public import Arithmetic.CoreLib.NSAbsFinEq.StructRepOne
import Arithmetic.CoreLib.NSAbsFinEq.IntegralInAux
import Arithmetic.CoreLib.NSAbsFinEq.AbsOneDivLam
import Arithmetic.CoreLib.NSAbsFinEq.LipschitzWithOneEqGt

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
noncomputable section

namespace CoreLib.NSAbsFinEq

open MetricCone NSEq9
namespace ImpImp5
variable {R : UltrafilterFilterLeAtTopImp} (S : ImpImp5 R)
private theorem abs_exists_struct_one (x : S.X) : {r | ∃ y, S.Struct41 y x.1 ∧ r = S.ht y}.Nonempty :=
  ⟨_, _, S.struct_rep_one x, rfl⟩
private theorem struct_one_and_eq_zero_le (x : S.X) : ∀ r ∈ {r | ∃ y, S.Struct41 y x.1 ∧ r = S.ht y}, 0 ≤ r := by
  rintro _ ⟨y, h, rfl⟩
  exact (And2.tendsto_eq_gt_div7 h.1).2

theorem le167 {x : S.X} {y} (h : S.Struct41 y x.1) : S.D x ≤ S.ht y :=
  csInf_le ⟨0, S.struct_one_and_eq_zero_le x⟩ ⟨y, h, rfl⟩
theorem struct_one_and_eq (x : S.X) : ∃ y, S.Struct41 y x.1 ∧ S.ht y = S.D x := by
  obtain ⟨y, rep, le⟩ := struct_and_le (S.struct_rep_one x) (c := S.D x) fun ε hε => by
    obtain ⟨_, ⟨y, rep, rfl⟩, lt⟩ := exists_lt_of_csInf_lt (S.abs_exists_struct_one x) (lt_add_of_pos_right (S.D x) hε)
    exact ⟨x.1, x.2, y, rep, (dist_self _).trans_lt hε, lt⟩
  exact ⟨y, rep, le.antisymm (S.le167 rep)⟩
theorem struct_one_and_eq2 {a : ℝ≥0} {x : S.X} (hx : x ∈ S.fn189 a) :
    ∃ y, S.Struct41 y x.1 ∧ S.ht y = S.D x ∧ ∀ i, ProjLine.IntegralIn (y i) ⌈(a : ℝ) * S.lam i⌉₊ := by
  obtain ⟨y, rep, least⟩ := S.struct_one_and_eq x
  obtain ⟨y', h6, le, fn225⟩ := struct_and_le_and_integralIn rep (n := fun i => ⌈(a : ℝ) * S.lam i⌉₊)
    (NSAbsDivLam.eq_gt_add_eq (fun i => by positivity) ((NSAbsDivLam.eq_gt_lam_eq_filter_eq_gt S).const_mul_left a) 0)
    fun ε hε => ⟨a, x.1, hx, (dist_self _).trans_lt hε, .of_forall fun _ => le_rfl⟩
  exact ⟨y', h6, (le.trans_eq least).antisymm (S.le167 h6), fn225⟩
theorem zero_le2 (x : S.X) : 0 ≤ S.D x := le_csInf (S.abs_exists_struct_one x) (S.struct_one_and_eq_zero_le x)
private theorem smul_le_mul2 (t : ℝ≥0) (x : S.X) : S.D (t • x) ≤ t * S.D x := by
  obtain ⟨y, rep, least⟩ := S.struct_one_and_eq x
  obtain ⟨y', h6, le, -⟩ := rep.smul t
  exact (S.le167 (x := t • x) h6).trans (least ▸ le)
theorem smul_eq_mul2 (t : ℝ≥0) (x : S.X) : S.D (t • x) = t * S.D x := by
  refine (S.smul_le_mul2 t x).antisymm ?_
  obtain rfl | ht := eq_or_ne t 0
  · simpa only [NNReal.coe_zero, zero_mul] using S.zero_le2 _
  · have back := S.smul_le_mul2 t⁻¹ (t • x)
    rw [inv_smul_smul₀ ht, NNReal.coe_inv] at back
    exact (le_inv_mul_iff₀ (NNReal.coe_pos.2 ht.bot_lt)).1 back
private theorem smul_le (g : ProjectiveVarieties) (x : S.X) : S.D (g • x) ≤ S.D x := by
  obtain ⟨y, rep, least⟩ := S.struct_one_and_eq x
  exact (S.le167 (x := g • x) (rep.eqEq9 g).1).trans_eq ((rep.eqEq9 g).2.trans least)
theorem smulEq3 (g : ProjectiveVarieties) (x : S.X) : S.D (g • x) = S.D x :=
  (S.smul_le g x).antisymm (by simpa only [inv_smul_smul] using S.smul_le g⁻¹ (g • x))
theorem add12 (x z : S.X) : S.D (x ⊞ z) ≤ S.D x + S.D z := by
  obtain ⟨y, rep, least⟩ := S.struct_one_and_eq x
  obtain ⟨y', h6, x2⟩ := S.struct_one_and_eq z
  exact (S.le167 (x := x ⊞ z) (rep.box h6).1).trans (least ▸ x2 ▸ (rep.box h6).2)
theorem lowerSemicontinuous : LowerSemicontinuous S.D := by
  refine lowerSemicontinuous_iff_isClosed_preimage.2 fun c => isClosed_of_closure_subset fun x hx => ?_
  obtain ⟨y, rep, le⟩ := struct_and_le (S.struct_rep_one x) (c := c) fun ε hε => by
    obtain ⟨z, hz, close⟩ := Metric.mem_closure_iff.1 hx ε hε
    obtain ⟨y, rep, least⟩ := S.struct_one_and_eq z
    exact ⟨z.1, z.2, y, rep, close, (least.trans_le hz).trans_lt (lt_add_of_pos_right c hε)⟩
  exact (S.le167 rep).trans le
theorem le4 (a : ℝ≥0) (x : S.X) : S.D (S.aux11 a x) ≤ S.D x := by
  obtain ⟨y, rep, least⟩ := S.struct_one_and_eq x
  obtain ⟨y', h6, le, -⟩ := rep.aux11 a
  exact (S.le167 (x := S.aux11 a x) h6).trans (le.trans_eq least)
theorem nrmLeNrm (a : ℝ≥0) (x : S.X) : nrm (S.aux11 a x) ≤ nrm x := by
  have short := (lipschitzWith_one_eqGt2 S a).dist_le_mul x.1 0
  rwa [eqGt_eq4 struct_eq_gt_zero (.of_forall fun _ => NSAbsDivLam.aux484 _), NNReal.coe_one, one_mul] at short
theorem tendstoEqGtAtTop (x : S.X) : Tendsto (fun a => S.aux11 a x) atTop (𝓝 x) := by
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  obtain ⟨x', hx', close⟩ := Metric.mem_closure_iff.1 x.2.2 (ε / 2) (half_pos hε)
  obtain ⟨a, ha⟩ := Set.mem_iUnion.1 hx'
  filter_upwards [eventually_ge_atTop (a + 1)] with a' ha'
  have short := (lipschitzWith_one_eqGt2 S a').dist_le_mul x.1 x'
  rw [eqGt_eq8 ha ha', NNReal.coe_one, one_mul] at short
  change dist (S.eqGtAux a' x.1) x.1 < ε
  linarith [dist_triangle_right (S.eqGtAux a' x.1) x.1 x']
theorem dense2 : Dense (⋃ a, S.fn189 a) := fun x =>
  mem_closure_of_tendsto (S.tendstoEqGtAtTop x)
    (.of_forall fun a => Set.mem_iUnion.2 ⟨2 * a, S.eqGt_mem_pred_mul a x.1 x.2⟩)
end ImpImp5

end CoreLib.NSAbsFinEq
