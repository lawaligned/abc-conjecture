import Arithmetic.E.Struct.PrimcodableImpComputable
import Arithmetic.ComputableEqGt

namespace Arithmetic2.E.Struct64
open Arithmetic2

theorem primrec₂EqGt : Primrec₂EqGt := Primrec₂.unpaired'.1 Nat.Primrec.pow

theorem primcodableImp : PrimcodableImpComputable := fun _ _ _ _ hf hg =>
  ⟨computable_eq_gt_add hf hg, computable_eq_gt_mul hf hg, computable_eq_gt_pow hf hg, Primrec.nat_max.to_comp.comp hf hg, Primrec.nat_sub.to_comp.comp hf hg⟩

end Arithmetic2.E.Struct64
