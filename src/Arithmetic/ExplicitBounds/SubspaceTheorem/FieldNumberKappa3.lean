import Arithmetic.ExplicitBounds.SubspaceTheorem.LeImpKappa4
import Arithmetic.ExplicitBounds.SubspaceTheorem.MaxMul
import Arithmetic.E.Struct.Primrec2
import Arithmetic.E.Struct.PrimcodableImp
import Arithmetic.ExplicitBounds.SubspaceTheorem.Lemmas2
import Arithmetic.ExplicitBounds.SubspaceTheorem.Lemmas9
import Arithmetic.ExplicitBounds.SubspaceTheorem.FieldNumber10
import Arithmetic.ExplicitBounds.SubspaceTheorem.FieldNumber6
import Arithmetic.ExplicitBounds.SubspaceTheorem.FintypeImp
import Arithmetic.ExplicitBounds.SubspaceTheorem.LogMaxAbsInlInvFunLe
import Arithmetic.ExplicitBounds.SubspaceTheorem.LeImpKappa5
import Arithmetic.ExplicitBounds.SubspaceTheorem.MulKappa11MulAddKappa11Add2
import Arithmetic.ExplicitBounds.SubspaceTheorem.AddOneMulLeKappa
import Arithmetic.ExplicitBounds.SubspaceTheorem.FieldCriterion
import Arithmetic.ExplicitBounds.SubspaceTheorem.FintypeZero
import Arithmetic.ExplicitBounds.SubspaceTheorem.ZeroLeAbsInl2
import Arithmetic.ExplicitBounds.SubspaceTheorem.FactPrime3
import Arithmetic.ExplicitBounds.SubspaceTheorem.Lemmas17
import Arithmetic.ExplicitBounds.SubspaceTheorem.FieldNumber3
import Arithmetic.ExplicitBounds.SubspaceTheorem.FieldNumber20
import Arithmetic.ExplicitBounds.SubspaceTheorem.Lemmas13
import Arithmetic.ExplicitBounds.SubspaceTheorem.FieldNumber12
import Arithmetic.ExplicitBounds.SubspaceTheorem.FieldNumber18
import Arithmetic.ExplicitBounds.SubspaceTheorem.FieldNumberKappa5
import Arithmetic.ExplicitBounds.SubspaceTheorem.MatrixFin
import Arithmetic.ExplicitBounds.SubspaceTheorem.FieldNumberKappa6
import Arithmetic.ExplicitBounds.SubspaceTheorem.FieldNumberKappa4
import Arithmetic.ExplicitBounds.SubspaceTheorem.FieldNumberEqGt
import Arithmetic.ExplicitBounds.SubspaceTheorem.FieldNumberMulFactorial
import Arithmetic.ExplicitBounds.SubspaceTheorem.FieldNumber22
import Arithmetic.ExplicitBounds.SubspaceTheorem.FieldNumber8
import Arithmetic.ExplicitBounds.SubspaceTheorem.FieldNumber19
import Arithmetic.ExplicitBounds.SubspaceTheorem.LeFactorialMulMulOne
import Arithmetic.ExplicitBounds.SubspaceTheorem.FieldNumber13
import Arithmetic.ExplicitBounds.SubspaceTheorem.FieldNumber14
import Arithmetic.ExplicitBounds.SubspaceTheorem.Lemmas8
import Arithmetic.ExplicitBounds.SubspaceTheorem.FieldNumber7
import Arithmetic.ExplicitBounds.SubspaceTheorem.FieldNumber
import Arithmetic.ExplicitBounds.SubspaceTheorem.FieldNumber2
import Arithmetic.ExplicitBounds.SubspaceTheorem.MulAddOneFactorialMul
import Arithmetic.ExplicitBounds.SubspaceTheorem.FieldNumber4
import Arithmetic.ExplicitBounds.SubspaceTheorem.FieldNumber16
import Arithmetic.ExplicitBounds.SubspaceTheorem.ComputableEq
import Arithmetic.ExplicitBounds.SubspaceTheorem.IsIntegralEqGtOne
import Arithmetic.ExplicitBounds.SubspaceTheorem.Lemmas4
import Arithmetic.ExplicitBounds.SubspaceTheorem.FactPrime10
import Arithmetic.ExplicitBounds.SubspaceTheorem.FactPrime16
import Arithmetic.ExplicitBounds.SubspaceTheorem.FactPrime5
import Arithmetic.ExplicitBounds.SubspaceTheorem.FactPrime13
import Arithmetic.ExplicitBounds.SubspaceTheorem.FactPrime15
import Arithmetic.ExplicitBounds.SubspaceTheorem.Lemmas10
import Arithmetic.ExplicitBounds.SubspaceTheorem.Lemmas14
import Arithmetic.E.Struct.PrimcodableImp
import Arithmetic.ExplicitBounds.FintypeCardPowAdd

namespace ExplicitBounds2.SubspaceTheorem2
open Arithmetic2 Arithmetic2.Roth2 Arithmetic2.Roth2.Subspace2
open Arithmetic2.E

def kappa30Kappa29Kappa31 : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ := kappa30
    (kappa29 (kappa31 powAddPow NSOneLeOne.mulAddOne10)
    kappa28)

def mulAddDefEq : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ := mulAddOne11 kappa30Kappa29Kappa31

def maxKappaKappaKappa34 (n R d t : ℕ) : ℕ :=
  max (kappa38Kappa37Def kappa30Kappa29Kappa31 kappa34 (kappa33 kappa32) (kappa35 kappa34) (fun _ _ d =>
      d) kappa36 n R d t) (powMulAddOneDef n)

theorem leImp40 : LeImpOne3 :=
  factPrime143 factPrime67 factPrime17 factPrime32
      factPrime130
  factPrime127 leImp29 factPrime123

theorem leImp_kappa28 : LeImpField2 kappa28 :=
  impLe9 _ _ _ leImp_kappa25
    (leImp_kappa26 (fieldNumber27 fieldNumber23 fieldNumber34)
      fintypeImp23)
    (leImp_kappa27_2 fieldLe2 fieldNumber5 fieldNumber49) leImp28
        leImp4 fieldNumber34

theorem fieldNumber_kappa33_kappa32 : FieldNumberFieldFinrank15 (kappa33 kappa32) :=
  fieldNumber_kappa33 matrixFin fieldNumber_kappa32

theorem fieldNumber_kappa34_2 : FieldNumberFieldFinrank21 kappa34 := fieldNumber_kappa34 matrixFin

theorem field120 : FieldNumberFieldFinrank13 (kappa35 kappa34) := fieldNumber_kappa35 fieldNumber_kappa34_2

section

theorem leImp41 : LeImpOne8 :=
  leImp24 leImp40 factPrime141 leImp22 factPrime127

theorem leImp_kappaKappa2 : LeImpField kappa30Kappa29Kappa31 :=
  leImp_kappa30_kappa29_kappa31 fintypeCard_powAdd NSOneLeOne.powLe_mulAdd
      impFintype9 fintypeZero
      leImp3
    fieldNumber3 leImp_kappa28 (leImp41)
        impLe3

theorem leImp_mulAdd3 : LeImpField3 mulAddDefEq := impLe4 _ (leImp_kappaKappa2)

theorem leImp_kappaKappa_mulAdd_kappa34 : LeImpFieldNumber2 (kappa38Kappa37Def mulAddDefEq kappa34 (kappa33
    kappa32) (kappa35 kappa34) (fun _ _ d => d) kappa36) :=
  leImp_kappaKappa (leImp_mulAdd3) impLe7 impField9 fieldNumber54 fieldNumber_kappa34_2
      fieldNumber_kappa33_kappa32 commRing11 fieldAbsolute2 fieldAbsolute7 fieldNumber8 field120
          fieldNumber42 fieldNumber13 fieldNumber_eq_gt
    fieldNumber_kappa36

theorem leImp35 : LeImpExists5 := fun n R d t hn => ⟨_, leImp_kappaKappa_mulAdd_kappa34 n R d t hn⟩

theorem leImp_factorialMul_mulAdd_kappa34 : LeImpFieldNumber5 (factorialMulKappaKappaTheorem mulAddDefEq kappa34 (kappa33
    kappa32) (kappa35 kappa34) (fun _ _ d => d) kappa36 mulFactorialPow) :=
  leImp_factorialMul (leImp_mulAdd3) impLe7 impField9 fieldNumber54 fieldNumber_kappa34_2
      fieldNumber_kappa33_kappa32 commRing11 fieldAbsolute2 fieldAbsolute7 fieldNumber8 field120
          fieldNumber42 fieldNumber13 fieldNumber_eq_gt
    fieldNumber_kappa36 impLe2 fieldNumber_mulFactorial
    fieldNumber57 fieldNumber40 fieldNumber15

theorem leImp36 : LeImpExists3 := fun n R d t hn => ⟨_, leImp_factorialMul_mulAdd_kappa34 n R d t hn⟩

theorem leImp_kappaKappa_mulAdd_kappa34_kappa33_kappa32 : LeImpFieldNumberDefExistsImp (kappa38Kappa37Def mulAddDefEq kappa34 (kappa33
    kappa32) (kappa35 kappa34) (fun _ _ d => d) kappa36) powMulAdd2 :=
  leImp_kappaKappa_powMul2 (leImp_mulAdd3) impLe7 impField10 fieldNumber54 fieldNumber_kappa34_2
      fieldNumber_kappa33_kappa32 commRing11 fieldAbsolute2 fieldAbsolute7 fieldNumber8 field120
          fieldNumber41 fieldNumber13
    fieldNumber_eq_gt fieldNumber_kappa36 fieldNumber30

theorem existsImp32 : ExistsImpLeImpExists :=
  ⟨powMulAdd2, fun n R d t hn => ⟨_, leImp_kappaKappa_mulAdd_kappa34_kappa33_kappa32 n R d t hn⟩⟩

theorem leImp_kappaKappa_kappa34_kappa33 : LeImpFieldNumber (kappa38Kappa37Def kappa30Kappa29Kappa31 kappa34
    (kappa33 kappa32) (kappa35 kappa34) (fun _ _ d => d) kappa36) powMulAddOneDef :=
  leImp_kappaKappa_powMul (leImp_kappaKappa2) impLe8 impField11 fieldNumber54
      fieldNumber_kappa34_2 fieldNumber_kappa33_kappa32 commRing11 fieldAbsolute2 fieldAbsolute7 fieldNumber8
          field120 fieldNumber41
    fieldNumber13 fieldNumber_eq_gt fieldNumber_kappa36

theorem existsImp33 : ExistsImpLe :=
  ⟨powMulAddOneDef, fun n R d t hn => ⟨_, leImp_kappaKappa_kappa34_kappa33 n R d t hn⟩⟩

theorem leImp_maxKappa : LeImpFieldNumber3 (maxKappaKappaKappa34) :=
  leImp_eq_gt_max_kappaKappa_powMul (leImp_kappaKappa2) impLe8 impField11 fieldNumber54
      fieldNumber_kappa34_2 fieldNumber_kappa33_kappa32 commRing11 fieldAbsolute2 fieldAbsolute7 fieldNumber8
          field120 fieldNumber41
    fieldNumber13 fieldNumber_eq_gt fieldNumber_kappa36 fieldNumber30

theorem leImp38 : LeImpExistsFieldNumberDef := fun n R d t hn => ⟨_, leImp_maxKappa n R d t hn⟩

theorem leImp_kappa39_kappaKappa_kappa34 : LeImpDef (kappa39 kappa30Kappa29Kappa31 kappa34
    (kappa33 kappa32) (kappa35 kappa34) kappa36) :=
  leImp_kappa39 (leImp_kappaKappa2) impLe8 impField8 fieldNumber54
      fieldNumber_kappa34_2 fieldNumber_kappa33_kappa32 commRing11 fieldAbsolute2 fieldAbsolute7 fieldNumber8
          field120 fieldNumber_kappa36
    fieldNumber48

theorem leImp39 : LeImpExists2 := fun n d t hn => ⟨_, leImp_kappa39_kappaKappa_kappa34 n d t hn⟩

theorem leImp_kappa40_kappa39_kappaKappa : LeImpFieldNumber6 (kappa40 (kappa39 kappa30Kappa29Kappa31 kappa34 (kappa33
    kappa32) (kappa35 kappa34) kappa36)) :=
  leImp_kappa40 (leImp_kappa39_kappaKappa_kappa34) fieldNumber25
      fieldNumber16 fieldNumber59
    fieldNumber37

theorem leImp34 : LeImpExists6 := fun n d t hn => ⟨_, leImp_kappa40_kappa39_kappaKappa n d t hn⟩

theorem maxMul_maxKappa_mulAdd : Le3 (maxMulAdd (maxKappaKappaKappa34) mulAddOneFactorialMul) :=
  maxMul (leImp_maxKappa) fieldNumber_mulAdd fieldNumber14
      fieldNumber4 fieldNumber37

theorem leImp33 : LeImpExists4 := fun n q d t hn => ⟨_, maxMul_maxKappa_mulAdd n q d t hn⟩

end

theorem computable_mulAdd : Computable NSOneLeOne.mulAddOne10 := Struct64.primrec₂EqGtImpPrimcodableImp Struct64.primrec₂EqGt
    Struct64.primcodableImp

theorem computable_kappa31_powAdd_mulAdd : Computable (kappa31 powAddPow
    NSOneLeOne.mulAddOne10) :=
  show Computable
      fun k => (powAddPow (NSOneLeOne.mulAddOne10 k) + 1) *
        (NSOneLeOne.mulAddOne10 k + 1) from
    computable_eq_gt_mul (computable_eq_gt_add (primrec_powAdd.to_comp.comp computable_mulAdd) (computable_eq_gt 1)) (computable_eq_gt_add computable_mulAdd
        (computable_eq_gt 1))

theorem computable_eq_gt_one2 : Computable fun p : ℕ × ℕ × ℕ => p.1.choose 2 :=
  (computable_eq_gt_div (computable_eq_gt_mul Computable.fst (computable_eq_gt_sub Computable.fst (computable_eq_gt 1))) (computable_eq_gt 2)).of_eq
    fun p => (Nat.choose_two_right p.1).symm

theorem computable_eq_gt_kappa34 : Computable fun p : ℕ × ℕ × ℕ => kappa34 p.1 p.2.1 p.2.2 :=
  show Computable fun p : ℕ × ℕ × ℕ => 6 * ((p.1 + 1) ^ 2 * (p.2.2 + 1) ^ 2 * (p.2.1 ^ p.1 + p.2.2
      + 2)) from
    computable_eq_gt_mul (computable_eq_gt 6) (computable_eq_gt_mul (computable_eq_gt_mul (computable_eq_gt_pow (computable_eq_gt_add Computable.fst (computable_eq_gt 1)) (computable_eq_gt 2))
      (computable_eq_gt_pow (computable_eq_gt_add (Computable.snd.comp Computable.snd) (computable_eq_gt 1)) (computable_eq_gt 2)))
      (computable_eq_gt_add (computable_eq_gt_add (computable_eq_gt_pow (Computable.fst.comp Computable.snd) Computable.fst) (Computable.snd.comp
          Computable.snd))
        (computable_eq_gt 2)))

theorem computable_eq_gt_kappa33 :
    Computable fun p : ℕ × ℕ × ℕ => kappa33 kappa32 p.1 p.2.1 p.2.2 :=
  show Computable fun p : ℕ × ℕ × ℕ => 2 ^ p.1 * p.1 + p.1 ^ 2 + p.1 * (2 * p.2.2 * (p.2.2 +
      1)) from
    computable_eq_gt_add (computable_eq_gt_add (computable_eq_gt_mul (computable_eq_gt_pow (computable_eq_gt 2) Computable.fst) Computable.fst) (computable_eq_gt_pow Computable.fst (computable_eq_gt 2)))
      (computable_eq_gt_mul Computable.fst (computable_eq_gt_mul (computable_eq_gt_mul (computable_eq_gt 2) (Computable.snd.comp Computable.snd))
        (computable_eq_gt_add (Computable.snd.comp Computable.snd) (computable_eq_gt 1))))

theorem computable_eq_gt_kappa35 : Computable fun p : ℕ × ℕ × ℕ => kappa35 kappa34 p.1 p.2.1 p.2.2 :=
  show Computable fun p : ℕ × ℕ × ℕ =>
      p.1 * kappa34 p.1 p.2.1 p.2.2 + 16 * (p.2.1 ^ p.1 + 1) * 2 ^ p.1 * (p.1 + 1) ^ 3 from
    computable_eq_gt_add (computable_eq_gt_mul Computable.fst computable_eq_gt_kappa34)
      (computable_eq_gt_mul (computable_eq_gt_mul (computable_eq_gt_mul (computable_eq_gt 16) (computable_eq_gt_add (computable_eq_gt_pow (Computable.fst.comp Computable.snd) Computable.fst)
          (computable_eq_gt 1)))
        (computable_eq_gt_pow (computable_eq_gt 2) Computable.fst)) (computable_eq_gt_pow (computable_eq_gt_add Computable.fst (computable_eq_gt 1)) (computable_eq_gt 3)))

theorem computable_eq_gt_mulAdd_one : Computable fun p : ℕ × ℕ => mulAddOneFactorialMul p.1 p.2 :=
  show Computable fun p : ℕ × ℕ => 2 * (p.1 + 1).factorial * p.2 ^ (p.1 + 2) from
    computable_eq_gt_mul (computable_eq_gt_mul (computable_eq_gt 2) (computable_eq_gt_factorial (computable_eq_gt_add Computable.fst (computable_eq_gt 1)))) (computable_eq_gt_pow Computable.snd
        (computable_eq_gt_add Computable.fst (computable_eq_gt 2)))

theorem computable_kappa36 : Computable kappa36 :=
  show Computable fun d : ℕ => 2 * d + 2 from computable_eq_gt_add (computable_eq_gt_mul (computable_eq_gt 2) Computable.id) (computable_eq_gt 2)

theorem computable_mulFactorial : Computable mulFactorialPow :=
  show Computable fun d : ℕ => 2 * d.factorial ^ 2 + 2 * d.factorial * d ^ 2 * (d + 2) from
    computable_eq_gt_add (computable_eq_gt_mul (computable_eq_gt 2) (computable_eq_gt_pow (computable_eq_gt_factorial Computable.id) (computable_eq_gt 2)))
      (computable_eq_gt_mul (computable_eq_gt_mul (computable_eq_gt_mul (computable_eq_gt 2) (computable_eq_gt_factorial Computable.id)) (computable_eq_gt_pow Computable.id (computable_eq_gt 2)))
        (computable_eq_gt_add Computable.id (computable_eq_gt 2)))

theorem computable_eq_gt_eq : Computable fun p : ℕ × ℕ × ℕ => (fun _ _ d => d) p.1 p.2.1 p.2.2 :=
  Computable.snd.comp Computable.snd

section

theorem computable_eq_gt_kappaKappa :
    Computable fun p : ℕ × ℕ × ℕ × ℕ × ℕ => kappa30Kappa29Kappa31 p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2 :=
  impComputable _ kappa28 computable_kappa31_powAdd_mulAdd computableEq

theorem computable_eq_gt_mulAdd :
    Computable fun p : ℕ × ℕ × ℕ × ℕ × ℕ => mulAddDefEq p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2 :=
  computable_eq_gt_add (computable_eq_gt4 (C := kappa30Kappa29Kappa31) computable_eq_gt_kappaKappa Computable.fst (Computable.fst.comp
      Computable.snd)
      (Computable.fst.comp (Computable.snd.comp Computable.snd))
      (computable_eq_gt_add (computable_eq_gt_mul (computable_eq_gt 2) (Computable.fst.comp (Computable.snd.comp (Computable.snd.comp
          Computable.snd))))
        (computable_eq_gt 1))
      (Computable.snd.comp (Computable.snd.comp (Computable.snd.comp Computable.snd))))
    (computable_eq_gt_mul (computable_eq_gt 2) (computable_eq_gt_add (Computable.fst.comp (Computable.snd.comp (Computable.snd.comp
        Computable.snd)))
      (computable_eq_gt 1)))

theorem computable_eq_gt_kappa39 :
    Computable fun p : ℕ × ℕ × ℕ => kappa39 kappa30Kappa29Kappa31 kappa34 (kappa33
        kappa32) (kappa35 kappa34) kappa36 p.1 p.2.1 p.2.2 :=
  computable_eq_gt_kappaKappa2 (Cₛ := fun _ _ _ => 0) computable_eq_gt_kappaKappa computable_eq_gt_kappa34 computable_eq_gt_kappa33
      computable_eq_gt_kappa35 (Computable.const 0) computable_kappa36 Computable.fst
    (computable_eq_gt_add Computable.fst (computable_eq_gt 1)) (Computable.fst.comp Computable.snd) (Computable.snd.comp
        Computable.snd)

theorem computable_eq_gt_maxKappa :
    Computable fun p : ℕ × ℕ × ℕ × ℕ => maxKappaKappaKappa34 p.1 p.2.1 p.2.2.1 p.2.2.2 :=
  Primrec.nat_max.to_comp.comp
    (computable_eq_gt_kappaKappa2 computable_eq_gt_kappaKappa computable_eq_gt_kappa34 computable_eq_gt_kappa33 computable_eq_gt_kappa35 computable_eq_gt_eq
        computable_kappa36 Computable.fst
      (Computable.fst.comp Computable.snd) (Computable.fst.comp (Computable.snd.comp
          Computable.snd))
      (Computable.snd.comp (Computable.snd.comp Computable.snd)))
    (computable_powMul.comp Computable.fst)

theorem existsImp40 : ExistsImpComputable3 :=
  existsImp24 computable_eq_gt_mulAdd computable_eq_gt_kappa34 computable_eq_gt_kappa33 computable_eq_gt_kappa35
      computable_eq_gt_eq computable_kappa36 (leImp_mulAdd3) impLe7 impField9
    fieldNumber54 fieldNumber_kappa34_2 fieldNumber_kappa33_kappa32 commRing11 fieldAbsolute2 fieldAbsolute7
        fieldNumber8 field120 fieldNumber42 fieldNumber13 fieldNumber_eq_gt
            fieldNumber_kappa36

theorem existsImp39 : ExistsImpComputable12 :=
  existsImp30 computable_eq_gt_mulAdd computable_eq_gt_kappa34 computable_eq_gt_kappa33 computable_eq_gt_kappa35
      computable_eq_gt_eq
      computable_kappa36 computable_mulFactorial (leImp_mulAdd3) impLe7
          impField9
    fieldNumber54 fieldNumber_kappa34_2 fieldNumber_kappa33_kappa32 commRing11 fieldAbsolute2 fieldAbsolute7
        fieldNumber8 field120 fieldNumber42 fieldNumber13 fieldNumber_eq_gt
            fieldNumber_kappa36
    impLe2 fieldNumber_mulFactorial fieldNumber57
        fieldNumber40
    fieldNumber15

theorem existsImp37 : ExistsImpComputable10 :=
  existsImp26 computable_eq_gt_mulAdd computable_eq_gt_kappa34 computable_eq_gt_kappa33 computable_eq_gt_kappa35
      computable_eq_gt_eq computable_kappa36 (leImp_mulAdd3) impLe7 impField10
    fieldNumber54 fieldNumber_kappa34_2 fieldNumber_kappa33_kappa32 commRing11 fieldAbsolute2 fieldAbsolute7
        fieldNumber8 field120 fieldNumber41 fieldNumber13
            fieldNumber_eq_gt fieldNumber_kappa36
    fieldNumber30

theorem existsImp38 : ExistsImpComputable6 :=
  existsImp25 computable_eq_gt_kappaKappa computable_eq_gt_kappa34 computable_eq_gt_kappa33 computable_eq_gt_kappa35
      computable_eq_gt_eq computable_kappa36 (leImp_kappaKappa2) impLe8
    impField11 fieldNumber54 fieldNumber_kappa34_2 fieldNumber_kappa33_kappa32 commRing11 fieldAbsolute2
        fieldAbsolute7 fieldNumber8 field120 fieldNumber41
            fieldNumber13 fieldNumber_eq_gt
    fieldNumber_kappa36

theorem existsImp31 : ExistsImpComputable4 :=
  ⟨fun p => maxKappaKappaKappa34 p.1 p.2.1 p.2.2.1 p.2.2.2, computable_eq_gt_maxKappa, leImp_maxKappa⟩

theorem existsImp34 : ExistsImpComputable2 :=
  ⟨fun p => kappa39 kappa30Kappa29Kappa31 kappa34 (kappa33 kappa32) (kappa35 kappa34)
      kappa36 p.1 p.2.1 p.2.2, computable_eq_gt_kappa39, leImp_kappa39_kappaKappa_kappa34⟩

theorem existsImp35 : ExistsImpComputable11 :=
  ⟨fun p => kappa40 (kappa39 kappa30Kappa29Kappa31 kappa34 (kappa33 kappa32) (kappa35
      kappa34)
      kappa36) p.1 p.2.1 p.2.2,
    computable_eq_gt_add (computable_eq_gt3 (C := kappa39 kappa30Kappa29Kappa31 kappa34 (kappa33 kappa32) (kappa35
        kappa34) kappa36) (computable_eq_gt_kappa39) Computable.fst
        (Computable.fst.comp Computable.snd)
        (computable_eq_gt_mul (computable_eq_gt_add (Computable.snd.comp Computable.snd) (computable_eq_gt 1)) (computable_eq_gt_add computable_eq_gt_one2 (computable_eq_gt 1))))
      (computable_eq_gt_mul (computable_eq_gt_mul (computable_eq_gt 2) Computable.fst) Computable.fst),
    leImp_kappa40_kappa39_kappaKappa⟩

set_option maxHeartbeats 2000000 in
theorem existsImp9 {C_c : ℕ → ℕ → ℕ} (hP : FieldNumberFieldFin5 C_c) (hc : Computable fun p : ℕ × ℕ => C_c p.1
    p.2) :
    ExistsImpComputableAndEq := by
  have hA : Computable fun p : ℕ × ℕ × ℕ × ℕ => maxKappaKappaKappa34 p.1 p.2.1 p.2.2.1 (2 * p.2.2.2 + 1) :=
    computable_eq_gt2 (C := maxKappaKappaKappa34) computable_eq_gt_maxKappa Computable.fst
      (Computable.fst.comp Computable.snd) (Computable.fst.comp (Computable.snd.comp
          Computable.snd))
      (computable_eq_gt_add (computable_eq_gt_mul (computable_eq_gt 2) (Computable.snd.comp (Computable.snd.comp Computable.snd))) (computable_eq_gt 1))
  have hB : Computable fun p : ℕ × ℕ × ℕ × ℕ => 2 * (p.2.2.2 + 1) * C_c p.1 p.2.1 + 1 :=
    computable_eq_gt_add (computable_eq_gt_mul (computable_eq_gt_mul (computable_eq_gt 2) (computable_eq_gt_add (Computable.snd.comp (Computable.snd.comp Computable.snd))
        (computable_eq_gt 1)))
      (hc.comp (Computable.fst.pair (Computable.fst.comp Computable.snd)))) (computable_eq_gt 1)
  have hM : Computable fun p : ℕ × ℕ × ℕ × ℕ =>
      max (maxKappaKappaKappa34 p.1 p.2.1 p.2.2.1 (2 * p.2.2.2 + 1)) (2 * (p.2.2.2 + 1) * C_c p.1 p.2.1 + 1)
          :=
    Primrec.nat_max.to_comp.comp hA hB
  have hM' : Computable fun p : ℕ × ℕ × ℕ × ℕ => maxMulAdd maxKappaKappaKappa34 C_c p.1 p.2.1 p.2.2.1 p.2.2.2 :=
    hM.of_eq fun p => by unfold maxMulAdd; rfl
  exact ⟨_, hM', maxMul leImp_maxKappa hP fieldNumber14 fieldNumber4
      fieldNumber37⟩

theorem existsImp14 : ExistsImpComputableAndEq := existsImp9 fieldNumber_mulAdd computable_eq_gt_mulAdd_one

end

end ExplicitBounds2.SubspaceTheorem2
