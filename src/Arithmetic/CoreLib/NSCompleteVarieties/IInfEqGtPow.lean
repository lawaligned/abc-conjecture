module

public import Arithmetic.CoreLib.LatticeSystem.Lemmas

@[expose] public section

noncomputable section
namespace CoreLib.NSCompleteVarieties
universe u
open LatticeSystem
variable {R : Type} [CommRing R] {I : Type} {M : I → LatticeSystem.{u} R} {ι : Type} [Fintype ι]

theorem iInf_eq_gt_pow (S : ∀ i, (M i).Sub Unit) : iInfOneComap (fun i => (S i).pow ι) = (iInfOneComap S).pow ι :=
  Sub.ext fun _ => mem_iInf_one_iff_eq_gt_mem.trans <| (forall_congr' fun _ => Sub.mem_one_iff_eq_gt_mem).trans <| forall_comm.trans <|
    (Sub.mem_one_iff_eq_gt_mem.trans (forall_congr' fun _ => mem_iInf_one_iff_eq_gt_mem)).symm

end CoreLib.NSCompleteVarieties
