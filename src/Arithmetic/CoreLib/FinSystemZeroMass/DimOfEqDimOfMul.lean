module

public import Arithmetic.CoreLib.CoordIdxImpCoordIdx
import Arithmetic.CoreLib.FinSystemZeroMass.TopLawOnEqZero
import Arithmetic.CoreLib.AbsAbs.DimOfEqDimOfMul

@[expose] public section

open Filter Topology
open scoped NNReal
noncomputable section
namespace CoreLib
open MetricCone FinSystem

namespace FinSystemZeroMass
variable {m : FinSystemZeroMass CoordIdx} {J : ImpImpImpStructure CoordIdx} {Δ : ℕ → ImpImpImpStructure CoordIdx} (tendstoAtTop : m.FintypeDecidableEqFintype20 J) (h : StructUnitFintype VarPath.IsTame J Δ)
  {M : FinSystem.{0} ℚ} {F : VarPath CoordIdx → M.F} (r : Struct41 VarPath.IsTame J M F)
include tendstoAtTop h r

theorem FintypeDecidableEqFintype20.dimOf_eq_dimOf_mul2 {I I' : Finset CoordIdx} (hd : Disjoint I I') (hI : I.Nonempty) (hI' : I'.Nonempty)
    {ι κ : Type} [Fintype ι] [Fintype κ] {S : M.Sub ι} {T : M.Sub κ} (hS : LatticeSystem.Struct70 (absExistsAnd VarPath.IsTame F I) ι S)
    (hT : LatticeSystem.Struct70 (absExistsAnd VarPath.IsTame F I') κ T) : dimOf (M := M) (S.fn169 T) = dimOf S * dimOf T := by
  have B : ∀ n : ℕ, FinSystemMassTotalOf (m.fn129 I) (m.fn129 I') (m.top I) (m.top I') n (1 / (n + 1)) := fun n =>
    (nonempty_finSystem5 m.mass (m.prod.aux451 hd) (LatticeSystem.closed2_eq_gt_abs _) (LatticeSystem.closed2_eq_gt_abs _) (m.step_top I)
      (m.step_top I') (m.average_eq_zero6 I) (m.average_eq_zero6 I') (m.top_lawOn_eq_zero hI) (m.top_lawOn_eq_zero hI') n (by positivity)).some
  let Q : VarPath CoordIdx → Prop := fun x => x.Tame I ∨ x.Tame I'
  have chain : ∀ {x : VarPath CoordIdx} {I₀}, x.Tame I₀ → ∀ᶠ n : ℕ in atTop, (x.lift (n : ℝ≥0) I₀).PosPath :=
    fun hx => tendsto_natCast_atTop_atTop.eventually hx.lift_posPath
  refine dimOf_eq_dimOf_mul3 (l := atTop) (U := fun n => oneStepCoreLib2 Q (approx (B n))) (V := oneStepCoreLib2 Q F)
    (r.tendsto_eq_gt_dimOf_eq_eval_oneStep plusImp_isTame_varPath_imp h atTop Q (fun x hx => hx.elim (⟨I, ·⟩) (⟨I', ·⟩)) (.inl VarPath.trivObj_varPath_tame)
      (fun n => (B n).N) (fun n => (B n).mass) (fun n => approx (B n)) (fun n => approx_trivObj_eq_zero (B n))
      (tendstoAtTop.tendsto_eq_gt_finiteEq hd B))
    (fun n => (B n).closed) (fun n => (B n).closed') (fun n => (B n).indep)
    (p := fun a => a.1.1.Tame I) (p' := fun a => a.1.1.Tame I')
    (fun a ha => (chain ha).mono fun n hn => step_approx (B n) ha hn a.2)
    (fun a ha => (chain ha).mono fun n hn => step_fintypeSet_approx (B n) hd ha hn a.2) (hS.mono ?_) (hT.mono ?_)
  · rintro _ ⟨x, a, -, hx, rfl⟩
    exact .gen ⟨⟨(⟨x, .inl hx⟩, a), hx⟩, rfl⟩
  · rintro _ ⟨x, a, -, hx, rfl⟩
    exact .gen ⟨⟨(⟨x, .inr hx⟩, a), hx⟩, rfl⟩

theorem FintypeDecidableEqFintype20.finsetDisjoint : FinsetDisjointImp VarPath.IsTame F := by
  intro I I' hd ι κ _ _ S T hS hT
  have : Infinite CoordIdx := inferInstanceAs (Infinite (ℕ × ℕ))
  obtain ⟨n, hn⟩ := Infinite.exists_notMem_finset (I ∪ I')
  obtain ⟨n', hn'⟩ := Infinite.exists_notMem_finset (insert n (I ∪ I'))
  have fn166 : ∀ (I : Finset CoordIdx) (n : CoordIdx), ∀ U ∈ absExistsAnd VarPath.IsTame F I,
      LatticeSystem.Struct70 (absExistsAnd VarPath.IsTame F (insert n I)) Unit U := by
    rintro I n _ ⟨x, a, hx, hI, rfl⟩
    exact .gen ⟨x, a, hx, hI.tame2 (Finset.subset_insert n I), rfl⟩
  refine tendstoAtTop.dimOf_eq_dimOf_mul2 h r ?_ (Finset.insert_nonempty n I) (Finset.insert_nonempty n' I')
    (hS.mono (fn166 I n)) (hT.mono (fn166 I' n'))
  simp only [Finset.mem_insert, Finset.mem_union, not_or] at hn hn'
  simp [hd, hn.2, hn'.1, hn'.2.1]

end FinSystemZeroMass
end CoreLib
