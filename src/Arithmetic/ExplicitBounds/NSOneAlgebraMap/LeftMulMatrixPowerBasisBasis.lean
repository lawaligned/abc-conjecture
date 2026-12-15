import Arithmetic.ExplicitBounds.NSOneAlgebraMap.FinrankAlgebraicNumbers2Def

noncomputable section
namespace ExplicitBounds2.NSOneAlgebraMap
open Arithmetic2 Arithmetic2.PlaneModel2
open NumberField Polynomial IntermediateField Module WithZero Arithmetic2.D

variable {R : Type} [CommRing R]

def leftMulMatrixPowerBasis'Basis (g A : R[X][X]) (hg : g.Monic) : R[X][X] :=
  (Algebra.leftMulMatrix (AdjoinRoot.powerBasis' hg).basis (AdjoinRoot.mk g A)).charpoly

theorem leftMul_monic (g A : R[X][X]) (hg : g.Monic) : (leftMulMatrixPowerBasis'Basis g A hg).Monic := by
  exact Matrix.charpoly_monic _

theorem leftMul_natDegree_eq_natDegree [Nontrivial R] (g A : R[X][X]) (hg : g.Monic) :
    (leftMulMatrixPowerBasis'Basis g A hg).natDegree = g.natDegree := by
  rw [leftMulMatrixPowerBasis'Basis, Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
  rfl

theorem leftMul_eval₂_eval₂RingHom_eval₂ {S : Type} [CommRing S] (g A : R[X][X]) (hg : g.Monic)
    (ψ : R →+* S) (t y : S) (hy : g.eval₂ (eval₂RingHom ψ t) y = 0) :
    (leftMulMatrixPowerBasis'Basis g A hg).eval₂ (eval₂RingHom ψ t) (A.eval₂ (eval₂RingHom ψ t) y) = 0 := by
  set φ : AdjoinRoot g →+* S := AdjoinRoot.lift (eval₂RingHom ψ t) y hy
  have hφ : φ.comp (algebraMap R[X] (AdjoinRoot g)) = eval₂RingHom ψ t :=
    AdjoinRoot.lift_comp_of hy
  have h6 : aeval (AdjoinRoot.mk g A) (leftMulMatrixPowerBasis'Basis g A hg) = 0 := by
    apply (injective_iff_map_eq_zero
      (Algebra.leftMulMatrix (AdjoinRoot.powerBasis' hg).basis)).mp
      (Algebra.leftMulMatrix_injective _)
    rw [← Polynomial.aeval_algHom_apply, leftMulMatrixPowerBasis'Basis, Matrix.aeval_self_charpoly]
  have h := congrArg φ h6
  rw [aeval_def, Polynomial.hom_eval₂, hφ, map_zero] at h
  simpa [φ, AdjoinRoot.lift_mk] using h

end ExplicitBounds2.NSOneAlgebraMap
