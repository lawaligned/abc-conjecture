import Arithmetic.ExplicitBounds.Curves.AddMulAddOneTheorem
import Arithmetic.ExplicitBounds.Curves.FactPrime
import Arithmetic.ExplicitBounds.Curves.FactPrime2
import Arithmetic.ExplicitBounds.Curves.FactPrime3
import Arithmetic.ExplicitBounds.FintypeCardPowAdd
import Arithmetic.ExplicitBounds.NSOneLeOne.Lemmas
import Arithmetic.FintypeCardLe
import Arithmetic.D.HP
import Arithmetic.D.Lemmas

noncomputable section

namespace ExplicitBounds2.Curves

open Arithmetic2 Arithmetic2.D

theorem fieldNumber_mul_add_one {f3 : ℕ → ℕ → ℕ → ℕ} (hF : FieldNumberFieldFinrank22 f3) (hA : FactPrimeLtImpMvPolynomial)
    (hP : FactPrimeCommRing2) {a N d J₀ Q : ℕ}
    (hO : FieldCriterion d (Fin 5) (Fin 2) 2 1 (mulAddOneMulDef a N d) J₀ Q) :
    FieldNumberFieldFinrank27 a N d ((f3 a N d * (J₀ + Q + 1) : ℕ) : ℝ) := by
  intro F _ _ hd G α β lam hD s t hst
  by_contra hlt
  obtain ⟨J, finBoolCubeAdd, m0, z, x2, M, x3, x4, x5, hz, hρ, hnx, hγ, x6, hMk, hp⟩ :=
    hF a N d J₀ Q F hd G α β lam hD s t hst (lt_of_not_ge hlt)
  obtain ⟨p, _, σ, x7, hkp, -, fn94⟩ := hO F hd J z (eval₂RenameZeroSubMul finBoolCubeAdd m0) (fun _ => 0)
    (fun _ => mulPowMulAdd a N + 1) (fun l => x2 * oneAbbrevFin a l)
    (fun _ => d * mulPowMulAdd a N * x2) M x3 x4 hz hρ
    (fun _ _ => ⟨(D.mulPow_add_one_le a N).trans
      (D.addMul_le_mulAdd a N d), hnx, by positivity, hγ⟩) x6 hMk
  have hk : addMulPow a N < p :=
    (D.addMul_le_mulAdd a N d).trans_lt hkp
  obtain ⟨abbrevDivNotEq, x8, h6⟩ := hP a N d (mulAddOneMulDef a N d) p σ finBoolCubeAdd m0 z x2 x5
    (D.mul_addMul_le_mulAdd a N d) fun i => by
      obtain ⟨α', β', x9, x10, x11, x12, hxz, hx, hm, x13⟩ := hp p (σ i) x7 hkp
      exact hA a N p hk (finBoolCubeAdd.map (MvPolynomial.map (σ i))) (σ i m0) (fun l => σ i (z l)) α' β'
        x9 x10 x11 x12 hxz hx hm x13
  exact h6 (fn94 abbrevDivNotEq x8)

def mulMulAddAddMulAddAdd (B f4 : ℕ → ℕ) (f3 : ℕ → ℕ → ℕ → ℕ) (a N d : ℕ) : ℕ :=
  f3 a N d * (B (f4 (mulAddOneMulDef a N d)) +
    (B (f4 (mulAddOneMulDef a N d)) + 1) * f4 (mulAddOneMulDef a N d) + 1)

theorem pred_mulMul {B f4 : ℕ → ℕ} {f3 : ℕ → ℕ → ℕ → ℕ} (hB : FintypeCardLe2 B)
    (hO : PowLeAnd f4)
    (hF : FieldNumberFieldFinrank22 f3) (hA : FactPrimeLtImpMvPolynomial) (hP : FactPrimeCommRing2) :
    Pred40 (mulMulAddAddMulAddAdd B f4 f3) := by
  intro a N d
  have h5 := D.le_mulAdd5 a N d
  have h6 := D.mul_le_mulAdd2 a N d
  generalize hk : mulAddOneMulDef a N d = k at h5 h6
  have h8 : k ≤ f4 k := le_trans (by nlinarith) (hO.1 k)
  have hc : FieldCriterion d (Fin 5) (Fin 2) 2 1 k (B (f4 k)) ((B (f4 k) + 1) * f4 k) :=
    hO.2 d (Fin 5) (Fin 2) 2 1 k _ _ (by simp; omega) (by simp; omega) (by omega) (by norm_num)
      (by omega) (by omega)
      (hB _ _ _ _ _ _ (by simp; omega) (by simp; omega) (by simp; omega) (by norm_num) (by omega)
        (by omega))
  subst hk
  exact fieldNumber_mul_add_one hF hA hP hc

theorem factPrime148 : FactPrimeLtImpMvPolynomial :=
  factPrime11 factPrime145

def mulMulPowAddMulAdd (f5 : ℕ → ℕ → ℕ → ℕ) : ℕ → ℕ → ℕ → ℕ :=
  mulMulAddAddMulAddAdd powAddPow NSOneLeOne.mulAddOne10 (addOneAddMulMulOne f5)

def mulAddTheoremPred : ℕ → ℕ → ℕ → ℕ := mulMulPowAddMulAdd mulAddPowTheoremOne

theorem pred_mulAdd : Pred40 mulAddTheoremPred :=
  pred_mulMul fintypeCard_powAdd NSOneLeOne.powLe_mulAdd fieldNumber_addOne_mulAdd
    factPrime148 factPrime134

theorem field123 : ExistsFieldNumberDefPredImp :=
  fun a N d => ⟨_, pred_mulAdd a N d⟩

end ExplicitBounds2.Curves
