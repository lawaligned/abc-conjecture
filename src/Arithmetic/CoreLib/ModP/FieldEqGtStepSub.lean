module

public import Arithmetic.CoreLib.ModP.FinAddOneDefCoeffOne

@[expose] public section

open Polynomial
open scoped BigOperators
noncomputable section
namespace CoreLib.ModP
namespace NSDef2
open MetricCone Convexity ProjLine LatticeSystem.Sub FinSystem
variable {K : Type} [Field K] {M : FinSystem.{0} K}

abbrev fieldEqGtStepSub (g : Matrix (Fin 2) (Fin 2) K) (z : M.F) (R q : ℕ) : M.Sub (FinAddOneDefCoeffOne q) :=
  field17 q (ExistsFinFintypeEq.fn236 g fun j => z.step (R - j))

theorem dimOf_eq_sum_mem {e : ℕ} {A : M.Sub (Fin e)} {a : ℕ → ℝ} (h : dimOf A = ∑ j ∈ Finset.range e, a j) :
    dimOfSubDimOf A = ∑ j ∈ Finset.range e, (M.totalOf - a j) := by
  simp [dimOfSubDimOf, h, dimOf_top_sub_eq]

theorem dimOf_fieldEq_eq_mul {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) {z : M.F} {R : ℕ} (hz : IntegralIn z R) {q : ℕ}
    (hq : 2 * R ≤ q) : dimOfSubDimOf (fieldEqGtStepSub g z R q) = q * mulTotalOfSub z R - nrmPowSub z R := by
  rw [dimOf_field_eq_sum, ← sum_mem_range_sum3 hz hq]
  refine Finset.sum_congr rfl fun d _ => dimOf_eq_sum_mem ?_
  rw [ExistsFinFintypeEq.fn236, NSDegNatDegree.dimOf_eq_map_eq_dimOf (NSDegNatDegree.pullback_bot_sub_eq_bot (linFactor_det_ne_zero hg _)), dimOf_boxProd_eq_sum_dimOf,
    Finset.sum_range fun j => dimOf (z.step (R - j))]

variable [Infinite K]

theorem sum_dimOf_fieldEq_sub {k : ℕ} (D : Data2 M k) {s : K × K} (hs : s ≠ 0) {q : ℕ} (hq : 2 * D.eq_add ≤ q) :
    ∑ v, dimOfSubDimOf (fieldEqGtStepSub (D.g v) (D.z v) (D.R v) q) - dimOfSubDimOf (⨅ v, fieldEqGtStepSub (D.g v) (D.z v) (D.R v) q) =
      nrmPowSub (D.eqGtTheoremPred.eq20 s) D.eq_add - ∑ v, nrmPowSub (D.z v) (D.R v) := by
  have hR : ∀ v, 2 * D.R v ≤ q := fun v =>
    (Nat.mul_le_mul_left 2 (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ v))).trans hq
  have h₁ : dimOfSubDimOf (⨅ v, fieldEqGtStepSub (D.g v) (D.z v) (D.R v) q) =
      q * mulTotalOfSub (D.eqGtTheoremPred.eq20 s) D.eq_add - nrmPowSub (D.eqGtTheoremPred.eq20 s) D.eq_add := by
    rw [iInf_field_eq_field, dimOf_field_eq_sum, ← sum_mem_range_sum3 (D.integralIn13 hs) hq]
    exact Finset.sum_congr rfl fun d _ => dimOf_eq_sum_mem (D.dimOf_eq_sum_mem_range_dimOf_step hs (d + 1))
  have h₂ : mulTotalOfSub (D.eqGtTheoremPred.eq20 s) D.eq_add = ∑ v, mulTotalOfSub (D.z v) (D.R v) := by
    simp only [mulTotalOfSub, D.average_eq_sum_average hs, Data2.eq_add, Nat.cast_sum, Finset.sum_mul, Finset.sum_sub_distrib]
  rw [h₁, h₂, Finset.sum_congr rfl fun v _ => dimOf_fieldEq_eq_mul (D.det v) (D.int v) (hR v), Finset.sum_sub_distrib,
    ← Finset.mul_sum]
  ring

variable {p : ℕ} [Fact p.Prime] [Algebra (ZMod p) K]

omit [Infinite K] in
theorem card_onePoint_zMod_eq : Fintype.card (OnePoint (ZMod p)) = p + 1 :=
  (Fintype.card_congr (Equiv.refl (Option (ZMod p)))).trans (by simp)

theorem sum_dimOf_fieldEq_ptMatrix {y : OnePoint (ZMod p) → M.F} {R : ℕ} (hy : ∀ t, IntegralIn (y t) R) {q : ℕ}
    (hq : 2 * ((p + 1) * R) ≤ q) :
    ∑ t, dimOfSubDimOf (fieldEqGtStepSub (ptMatrix (ptEmb p t)) (y t) R q) - dimOfSubDimOf (⨅ t, fieldEqGtStepSub (ptMatrix (ptEmb p t)) (y t) R q) =
      nrmPowSub (eqPtPointOfDef (mapPtEmbDef p K) (invFunPtEmbVariable p y) R OnePoint.infty) ((p + 1) * R) - ∑ t, nrmPowSub (y t) R := by
  let e : OnePoint (ZMod p) ≃ Fin (mapPtEmbDef p K).card :=
    (Equiv.ofBijective (fun t => (⟨ptEmb p t, Finset.mem_map_of_mem _ (Finset.mem_univ t)⟩ : mapPtEmbDef p K))
      ⟨fun _ _ h => (ptEmb p).injective (congrArg Subtype.val h), fun v => by
        obtain ⟨t, -, ht⟩ := Finset.mem_map.1 v.2
        exact ⟨t, Subtype.ext ht⟩⟩).trans (mapPtEmbDef p K).equivFin
  let D := eqPtMatrixSymm (mapPtEmbDef p K) (invFunPtEmbVariable p y) R
  have he : ∀ t, ((mapPtEmbDef p K).equivFin.symm (e t)).1 = ptEmb p t := fun t =>
    congrArg Subtype.val ((mapPtEmbDef p K).equivFin.symm_apply_apply _)
  have hg : ∀ t, D.g (e t) = ptMatrix (ptEmb p t) := fun t => congrArg ptMatrix (he t)
  have hz : ∀ t, D.z (e t) = y t := fun t => by
    simp only [D, eqPtMatrixSymm, invFunPtEmbVariable, he, Function.leftInverse_invFun (ptEmb p).injective t, (hy t).fn54]
  have hR : D.eq_add = (p + 1) * R := by
    rw [Data2.eq_add, ← e.sum_comp, ← card_onePoint_zMod_eq]
    simp [D, eqPtMatrixSymm]
  have h := sum_dimOf_fieldEq_sub D (ne_zero34 OnePoint.infty) (hR ▸ hq)
  rw [← e.sum_comp, ← e.sum_comp, ← e.iInf_comp, hR] at h
  simp only [hg, hz, Nat.cast_mul, Nat.cast_add, Nat.cast_one] at h
  exact h

end NSDef2
end CoreLib.ModP
