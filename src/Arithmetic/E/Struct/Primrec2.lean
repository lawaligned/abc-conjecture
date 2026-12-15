import Arithmetic.E.Struct.Primrec
import Arithmetic.ComputableEqGt

namespace Arithmetic2.E.Struct64
open Arithmetic2

theorem primrec₂EqGtImpPrimcodableImp : Primrec₂EqGtImpPrimcodableImp := fun _ _ =>
  computable_eq_gt_mul (computable_eq_gt_mul (computable_eq_gt 32) (computable_eq_gt_pow (computable_eq_gt_add Computable.id (computable_eq_gt 1)) (computable_eq_gt 2)))
    (computable_eq_gt_add (computable_eq_gt_add (computable_eq_gt_mul (computable_eq_gt_mul (computable_eq_gt 128) (computable_eq_gt_pow (computable_eq_gt_add Computable.id (computable_eq_gt 2)) (computable_eq_gt 2)))
      (computable_eq_gt_pow (computable_eq_gt_add Computable.id (computable_eq_gt 2)) (computable_eq_gt 5))) (computable_eq_gt_mul (computable_eq_gt 16) (computable_eq_gt_pow (computable_eq_gt_add Computable.id (computable_eq_gt 2)) (computable_eq_gt 5))))
      (computable_eq_gt_mul (computable_eq_gt 16) (computable_eq_gt_pow (computable_eq_gt_add Computable.id (computable_eq_gt 1)) (computable_eq_gt 3))))

end Arithmetic2.E.Struct64
