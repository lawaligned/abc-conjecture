module

public import Arithmetic.CoreLib.ModP.DimOfEqOneDiv
import Arithmetic.CoreLib.FinSystem.DimOfEqAppEqApp

@[expose] public section

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace CoreLib.ModP.NSPred6
open MetricCone ProjLine LatticeSystem FinSystem
variable {K : Type} [Field K] {M : FinSystem.{0} K} (p : ℕ) [Fact p.Prime] [CharP K p] [Algebra (ZMod p) K]
  [IsAlgClosed K]

omit [CharP K p] [IsAlgClosed K] in
theorem ptEmb_eq_onePoint_zMod (a : ZMod p) : ptEmb (K := K) p (a : OnePoint (ZMod p)) = (algebraMap (ZMod p) K a : K) := rfl
omit [CharP K p] [IsAlgClosed K] in
theorem ptEmb_eq_zero_zMod_eq_zero : ptEmb (K := K) p ((0 : ZMod p) : OnePoint (ZMod p)) = (0 : K) := by rw [ptEmb_eq_onePoint_zMod, map_zero]
omit [CharP K p] [IsAlgClosed K] in
theorem ptEmb_eq_one_zMod_eq_one : ptEmb (K := K) p ((1 : ZMod p) : OnePoint (ZMod p)) = (1 : K) := by rw [ptEmb_eq_onePoint_zMod, map_one]
omit [CharP K p] [IsAlgClosed K] in
theorem ptEmb_eq_infty_eq_infty : ptEmb (K := K) p OnePoint.infty = OnePoint.infty := rfl

open Classical in
abbrev fn6 (K : Type) [Field K] : Finset (OnePoint K) := {((0 : K) : OnePoint K), ((1 : K) : OnePoint K), .infty}

omit [CharP K p] [IsAlgClosed K] in
theorem eq_zMod_map_ptEmb : fn6 K = (fn6 (ZMod p)).map (ptEmb p) := by
  classical
  rw [fn6, fn6, Finset.map_insert, Finset.map_insert, Finset.map_singleton, ptEmb_eq_zero_zMod_eq_zero, ptEmb_eq_one_zMod_eq_one, ptEmb_eq_infty_eq_infty]

theorem card_onePoint_zMod_eq_add_one (K : Type) [Field K] : (fn6 K).card = 3 := by
  classical
  exact Finset.card_eq_three.2 ⟨_, _, _, by simp, by simp, by simp, rfl⟩

theorem neImp_eq_gt_ge {L : OnePoint K → bool2 M} (hL : NeImpOpposite p L) (i : ℕ) :
    NeImpOpposite p fun s => ((p : ℝ≥0) ^ i)⁻¹ • L s where
  opposite2 s s' h := smul_zero2 (hL.opposite2 s s' h) _
  field124 s := by
    have ne : (p : ℝ≥0) ^ i ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)
    have h := frobLimit_map_ptEmb_eq p (fun v => ((p : ℝ≥0) ^ i)⁻¹ • L v) (ptEmb p s) (fn6 (ZMod p)) i
    simp only [← mul_smul, mul_inv_cancel₀ ne, one_smul, (ptEmb_eq_ptEmb_and p i s).1, ← eq_zMod_map_ptEmb] at h
    rw [← hL.field124 s, h, ← mul_smul, inv_mul_cancel₀ ne, one_smul]

omit [Algebra (ZMod p) K] in
theorem frobLimit_eq_gt_indic {Λ : OnePoint K → M.Sub Unit} (h : Λ (0 : K) ⊔ Λ .infty = ⊤) (s : OnePoint K) :
    (frobLimit p (fn6 K) (fun v => RFiltration.indic (Λ v)) s).step 1 = ⊤ := by
  classical
  let z : OnePoint K → bool2 M := fun v => if v = (1 : K) then 0 else RFiltration.indic (Λ v)
  have drop : frobLimit p (fn6 K) z s = z (0 : K) ⊞₂ z .infty := by
    rw [← frobLimit_eq p z s (by simp)]
    exact frobLimit_eq_frobLimit3 p z s (by simp [Finset.subset_iff]) (by simp [z])
  refine top_unique (le_trans ?_ (frobLimit_step_le_frobLimit_step p (fn6 K) z _ s (fun v _ a => ?_) 1))
  · rw [drop, ← h]
    refine sup_le ?_ ?_
    · simpa [z, RFiltration.indic_step_one_eq, RFiltration.indic_step_eq_top] using RFiltration.step_le_step_add (z (0 : K)) (z .infty) 1 0
    · simpa [z, RFiltration.indic_step_one_eq, RFiltration.indic_step_eq_top] using RFiltration.step_le_step_add (z (0 : K)) (z .infty) 0 1
  · by_cases fn94 : v = (1 : K)
    · simp only [z, fn94, ite_true, RFiltration.zero_rFiltration_step_zero, RFiltration.indic_step_eq_le]
      split_ifs <;> simp
    · simp [z, fn94]

variable (hM : M.totalOf = 1)
include hM

omit [Algebra (ZMod p) K] in
theorem frobLimit_eq_gt_indic_eq_indic_aux (s : OnePoint K) :
    frobLimit p (fn6 K) (fun v => RFiltration.indic (fn215 M v)) s = (RFiltration.indic (fn215 M s)).aux30 1 := by
  have sup : fn215 M (0 : K) ⊔ fn215 M .infty = ⊤ := ValLattice.eq_top6 <| by
    have := dimOf_add_dimOf_eq_dimOf_add_dimOf (fn215 M (0 : K)) (fn215 M .infty)
    rw [eq_bot8 (by simp), dimOf_bot_sub_eq, dimOf_eq_one_div hM, dimOf_eq_one_div hM] at this
    change (aux38 M).totalOf ≤ dimOf _
    rw [aux_totalOf_eq_one hM]
    linarith
  refine (RFiltration.eq388 (fun a => ?_) ?_).symm
  · rw [RFiltration.aux_step_eq_step_sub, RFiltration.indic_step_eq_le]
    split_ifs with h₁ h₂
    · exact (frobLimit_eq_gt_indic p sup s).ge.trans (RFiltration.anti _ (by linarith))
    · refine (map_binaryMonomials_pointOf_le p (fn6 K) (fn215 M) (fun _ _ => le_rfl) s).trans (RFiltration.anti _ ?_)
      rw [card_onePoint_zMod_eq_add_one]
      push_cast
      linarith
    · exact bot_le
  · have : CoreLib.totalOf ((aux38 M).Sub Unit) = 1 := aux_totalOf_eq_one hM
    simp only [frobLimit_average_eq_sum, RFiltration.aux_average_eq_average, RFiltration.indic_average_eq, eq_dimOf, dimOf_eq_one_div hM, this, Finset.sum_const, card_onePoint_zMod_eq_add_one]
    norm_num

omit hM in
def fn87 (M : FinSystem.{0} K) (s : OnePoint K) : bool2 (aux38 M) := fn230 (fn215 M s)

omit [IsAlgClosed K] in
theorem opposite18 {s s' : OnePoint K} (h : s ≠ s') : RFiltration.Opposite (fn87 M s) (fn87 M s') :=
  opposite14 (L := subUnitAbbrev (aux38 M)) (aux_totalOf_eq_one hM) (dimOf_eq_one_div hM s) (dimOf_eq_one_div hM s') (eq_bot8 h)

theorem neImp2 : NeImpOpposite p (fn87 M) where
  opposite2 s s' h := opposite18 hM ((ptEmb p).injective.ne h)
  field124 s := by
    refine (frobLimit_eq_gt_aux p (fn6 K) (fun v => RFiltration.indic (fn215 M v)) (ptEmb p s) fun _ => -(1 / 2)).trans ?_
    rw [frobLimit_eq_gt_indic_eq_indic_aux p hM, RFiltration.aux_eq_aux_add, Finset.sum_const, card_onePoint_zMod_eq_add_one, fn87, fn230]
    norm_num

omit [IsAlgClosed K] in
theorem indep_range_app_unit_abs_exists_eq : Indep (Set.range ((fn234 M).app Unit)) {U | ∃ s a, U = (fn87 M s).step a} := by
  refine indep_range_app_unit hM ?_
  rintro f _ ⟨s, a, rfl⟩
  rw [fn87, step_eq_le_sub]
  split_ifs
  · exact fun _ _ => trivial
  · exact pred_compLeft_fin f s
  · exact (Struct70.bot (𝒰 := ∅) Unit).predPred (by simp)

omit [IsAlgClosed K] in
theorem pred_dimOf (s s' : OnePoint K) (x : bool2 M) :
    RFiltration.Pred64 (fn87 M s) (fn87 M s') (fn101 (fn234 M) dimOf_eq_aux_app x) := fun a => by
  have meet : ∀ s, val (L := (aux38 M).Sub Unit) ((fn234 M).app Unit (x.step a) ⊓ fn215 M s) =
      val (L := (aux38 M).Sub Unit) ((fn234 M).app Unit (x.step a)) / 2 := fun s => by
    have := dimOf_eq_dimOf_mul (indep_range_app_unit_abs_exists_eq hM) ⟨x.step a, rfl⟩ (T := fn215 M s) ⟨s, 0, by simp [fn87, step_eq_le_sub]⟩
    rw [eq_dimOf, eq_dimOf, this, dimOf_eq_one_div hM]
    ring
  exact pred85 (meet s) (meet s')
end CoreLib.ModP.NSPred6
