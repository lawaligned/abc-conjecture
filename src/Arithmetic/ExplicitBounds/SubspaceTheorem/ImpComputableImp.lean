import Arithmetic.ExplicitBounds.SubspaceTheorem.Kappa3
import Arithmetic.ExplicitBounds.SubspaceTheorem.Kappa4
section

noncomputable section
namespace ExplicitBounds2.SubspaceTheorem2
open Arithmetic2 Arithmetic2.Roth2 Arithmetic2.Roth2.Subspace2
variable {f3 : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ} {C₃ f4 C₇ Cₛ : ℕ → ℕ → ℕ → ℕ} {f5 : ℕ → ℕ}

def ImpComputableImp : Prop :=
  ∀ (B : ℕ → ℕ) (cF : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ), Computable B →
    Computable (fun p : ℕ × ℕ × ℕ × ℕ × ℕ => cF p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2) →
    Computable (fun p : ℕ × ℕ × ℕ × ℕ × ℕ => kappa30 (kappa29 B cF) p.1 p.2.1 p.2.2.1 p.2.2.2.1
        p.2.2.2.2)

theorem computable_powMul : Computable powMulAddOneDef :=
  show Computable fun n : ℕ => 4 ^ n * n * (n + 1) from
    computable_eq_gt_mul (computable_eq_gt_mul (computable_eq_gt_pow (computable_eq_gt 4) Computable.id) Computable.id) (computable_eq_gt_add Computable.id (computable_eq_gt 1))

theorem existsImp25
    (h6 : Computable fun p : ℕ × ℕ × ℕ × ℕ × ℕ => f3 p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2)
    (c₃ : Computable fun p : ℕ × ℕ × ℕ => C₃ p.1 p.2.1 p.2.2)
    (h8 : Computable fun p : ℕ × ℕ × ℕ => f4 p.1 p.2.1 p.2.2)
    (h9 : Computable fun p : ℕ × ℕ × ℕ => C₇ p.1 p.2.1 p.2.2)
    (h10 : Computable fun p : ℕ × ℕ × ℕ => Cₛ p.1 p.2.1 p.2.2) (c3 : Computable f5)
    (hH : LeImpField f3) (hG : ImpLeImpImp4) (hE : ImpFieldNumberImp5)
    (h1 : FieldNumberFieldFin3) (h3 : FieldNumberFieldFinrank21 C₃) (he : FieldNumberFieldFinrank15 f4) (hcb :
        CommRingMatrixFin) (hdm : FieldAbsoluteValueMatrix2)
    (hdu : FieldAbsoluteValueAdd) (hw : FieldNumberFieldLt) (h7 : FieldNumberFieldFinrank13 C₇) (f6 :
        FieldNumberFieldFin12) (hn : FieldNumberFieldSubmoduleFinImp)
    (hs : FieldNumberFieldFinrank6 Cₛ) (hp : FieldNumberFieldFinrank11 f5) : ExistsImpComputable6 :=
  ⟨fun p => kappa38Kappa37Def f3 C₃ f4 C₇ Cₛ f5 p.1 p.2.1 p.2.2.1 p.2.2.2, powMulAddOneDef,
    computable_eq_gt_kappaKappa2 h6 c₃ h8 h9 h10 c3 Computable.fst (Computable.fst.comp Computable.snd)
      (Computable.fst.comp (Computable.snd.comp Computable.snd))
      (Computable.snd.comp (Computable.snd.comp Computable.snd)),
    computable_powMul, leImp_kappaKappa_powMul hH hG hE h1 h3 he hcb hdm hdu hw h7 f6 hn hs hp⟩

theorem existsImp29
    (h6 : Computable fun p : ℕ × ℕ × ℕ × ℕ × ℕ => f3 p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2)
    (c₃ : Computable fun p : ℕ × ℕ × ℕ => C₃ p.1 p.2.1 p.2.2)
    (h8 : Computable fun p : ℕ × ℕ × ℕ => f4 p.1 p.2.1 p.2.2)
    (h9 : Computable fun p : ℕ × ℕ × ℕ => C₇ p.1 p.2.1 p.2.2)
    (h10 : Computable fun p : ℕ × ℕ × ℕ => Cₛ p.1 p.2.1 p.2.2) (c3 : Computable f5)
    (hH : LeImpField f3) (hG : ImpLeImpImp4) (hE : ImpFieldNumberImp5)
    (h1 : FieldNumberFieldFin3) (h3 : FieldNumberFieldFinrank21 C₃) (he : FieldNumberFieldFinrank15 f4) (hcb :
        CommRingMatrixFin) (hdm : FieldAbsoluteValueMatrix2)
    (hdu : FieldAbsoluteValueAdd) (hw : FieldNumberFieldLt) (h7 : FieldNumberFieldFinrank13 C₇) (f6 :
        FieldNumberFieldFin12) (hn : FieldNumberFieldSubmoduleFinImp)
    (hs : FieldNumberFieldFinrank6 Cₛ) (hp : FieldNumberFieldFinrank11 f5) (hF :
        FieldNumberFieldFinImpNe) : ExistsImpComputable4 :=
  ⟨fun p => max (kappa38Kappa37Def f3 C₃ f4 C₇ Cₛ f5 p.1 p.2.1 p.2.2.1 p.2.2.2) (powMulAddOneDef p.1),
    Primrec.nat_max.to_comp.comp
      (computable_eq_gt_kappaKappa2 h6 c₃ h8 h9 h10 c3 Computable.fst (Computable.fst.comp Computable.snd)
        (Computable.fst.comp (Computable.snd.comp Computable.snd))
        (Computable.snd.comp (Computable.snd.comp Computable.snd)))
      (computable_powMul.comp Computable.fst),
    leImp_eq_gt_max_kappaKappa_powMul hH hG hE h1 h3 he hcb hdm hdu hw h7 f6 hn hs hp hF⟩

theorem existsImp22
    (h6 : Computable fun p : ℕ × ℕ × ℕ × ℕ × ℕ => f3 p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2)
    (c₃ : Computable fun p : ℕ × ℕ × ℕ => C₃ p.1 p.2.1 p.2.2)
    (h8 : Computable fun p : ℕ × ℕ × ℕ => f4 p.1 p.2.1 p.2.2)
    (h9 : Computable fun p : ℕ × ℕ × ℕ => C₇ p.1 p.2.1 p.2.2) (c3 : Computable f5)
    (hH : LeImpField f3) (hG : ImpLeImpImp4) (hE : ImpFieldNumberImp2)
    (h1 : FieldNumberFieldFin3) (h3 : FieldNumberFieldFinrank21 C₃) (he : FieldNumberFieldFinrank15 f4) (hcb :
        CommRingMatrixFin) (hdm : FieldAbsoluteValueMatrix2)
    (hdu : FieldAbsoluteValueAdd) (hw : FieldNumberFieldLt) (h7 : FieldNumberFieldFinrank13 C₇) (hp :
        FieldNumberFieldFinrank11 f5)
    (hsub : FieldNumberFieldSubmodule) : ExistsImpComputable2 :=
  ⟨fun p => kappa39 f3 C₃ f4 C₇ f5 p.1 p.2.1 p.2.2,
    computable_eq_gt_kappaKappa2 (Cₛ := fun _ _ _ => 0) h6 c₃ h8 h9 (Computable.const 0) c3 Computable.fst
      (computable_eq_gt_add Computable.fst (computable_eq_gt 1)) (Computable.fst.comp Computable.snd) (Computable.snd.comp
          Computable.snd),
    leImp_kappa39 hH hG hE h1 h3 he hcb hdm hdu hw h7 hp hsub⟩

end ExplicitBounds2.SubspaceTheorem2
