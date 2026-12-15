import Arithmetic.CoreLib.DegreeFn.OneNamespaceGlobalSystem
import Arithmetic.ExplicitBounds.Abc.Lemmas
import Arithmetic.ExplicitBounds.Abc.DataStruct

section

noncomputable section
namespace ExplicitBounds2.Abc.NSAddMulSqrt
open CoreLib

theorem struct25 {A : GlobalSystem} (d : DegreeFn A) {C : ℝ} (hP : (3 + 4 * √integralPowGaussianReal) * Real.pi ≤ C)
    (hC : 16 * 90 + 416 ≤ C) : d.Struct65 C :=
  ⟨by linarith, varPath2 d hP, zeroLt27 d (by linarith), finImp18 d (by linarith),
    dataFin22 d (by linarith), dataFin20 d (by linarith), dataFin16 d
                              (by linarith),
    dataFin21 d hC, dataFin18 d (by linarith), dataStruct4 d (by linarith)⟩

end ExplicitBounds2.Abc.NSAddMulSqrt
