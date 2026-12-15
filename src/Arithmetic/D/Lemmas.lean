import Arithmetic.FintypeCardLe
import Arithmetic.ExplicitBounds.Curves.DefFieldFact

noncomputable section
namespace Arithmetic2.D
open NumberField Polynomial CoreLib CoreLib.JetTheory.Jet
open CoreLib.ModP (Fbar)

theorem le_addMul (a N : ℕ) : 5 ≤ ExplicitBounds2.Curves.addMulPow a N := Nat.le_add_left 5 _

theorem mulPow_add_one_le (a N : ℕ) : ExplicitBounds2.Curves.mulPowMulAdd a N + 1 ≤ ExplicitBounds2.Curves.addMulPow a N := by
  unfold ExplicitBounds2.Curves.addMulPow
  generalize 100 * a ^ 2 * N ^ 4 = X
  omega

theorem addMul_le_mulAdd (a N d : ℕ) : ExplicitBounds2.Curves.addMulPow a N ≤ ExplicitBounds2.Curves.mulAddOneMulDef a N d := by
  unfold ExplicitBounds2.Curves.mulAddOneMulDef
  nlinarith [Nat.zero_le (ExplicitBounds2.Curves.addMulPow a N)]

theorem mul_addMul_le_mulAdd (a N d : ℕ) : 2 * d * ExplicitBounds2.Curves.addMulPow a N ≤ ExplicitBounds2.Curves.mulAddOneMulDef a N d := by
  unfold ExplicitBounds2.Curves.mulAddOneMulDef
  nlinarith [Nat.zero_le (ExplicitBounds2.Curves.addMulPow a N)]

theorem mul_le_mulAdd2 (a N d : ℕ) : 5 * d ≤ ExplicitBounds2.Curves.mulAddOneMulDef a N d := by
  have := le_addMul a N
  unfold ExplicitBounds2.Curves.mulAddOneMulDef
  nlinarith

theorem le_mulAdd5 (a N d : ℕ) : 5 ≤ ExplicitBounds2.Curves.mulAddOneMulDef a N d := le_trans (le_addMul a N) (addMul_le_mulAdd a N d)

theorem fieldNumber_mul_add_one {f3 : ℕ → ℕ → ℕ → ℕ} (hF : ExplicitBounds2.Curves.FieldNumberFieldFinrank22 f3) (hA : ExplicitBounds2.Curves.FactPrimeLtImpMvPolynomial) (hP : ExplicitBounds2.Curves.FactPrimeCommRing2) {a N d J₀ Q : ℕ}
    (hO : FieldCriterion d (Fin 5) (Fin 2) 2 1 (ExplicitBounds2.Curves.mulAddOneMulDef a N d) J₀ Q) :
    FieldNumberFieldFinrank27 a N d ((f3 a N d * (J₀ + Q + 1) : ℕ) : ℝ) := by
  intro F _ _ hd G α β lam hD s t hst
  by_contra hlt
  have hlt' := lt_of_not_ge hlt
  obtain ⟨J, finBoolCubeAdd, m0, z, x2, M, x3, x4, x5, hz, hρ, hnx, hγ, x6, hMk, hp⟩ :=
    hF a N d J₀ Q F hd G α β lam hD s t hst hlt'
  obtain ⟨p, hpp, σ, x7, hkp, -, fn94⟩ := hO F hd J z (ExplicitBounds2.Curves.eval₂RenameZeroSubMul finBoolCubeAdd m0) (fun _ => 0) (fun _ => ExplicitBounds2.Curves.mulPowMulAdd a N + 1)
    (fun l => x2 * ExplicitBounds2.Curves.oneAbbrevFin a l) (fun _ => d * ExplicitBounds2.Curves.mulPowMulAdd a N * x2) M x3 x4 hz hρ
    (fun j _ => ⟨le_trans (mulPow_add_one_le a N) (addMul_le_mulAdd a N d), hnx, by positivity, hγ⟩)
    x6 hMk
  have hk : ExplicitBounds2.Curves.addMulPow a N < p := lt_of_le_of_lt (addMul_le_mulAdd a N d) hkp
  obtain ⟨abbrevDivNotEq, x8, h6⟩ := hP a N d (ExplicitBounds2.Curves.mulAddOneMulDef a N d) p σ finBoolCubeAdd m0 z x2 x5 (mul_addMul_le_mulAdd a N d) fun i => by
    obtain ⟨α', β', x9, x10, x11, x12, hxz, hx, hm, x13⟩ := hp p (σ i) x7 hkp
    exact hA a N p hk (finBoolCubeAdd.map (MvPolynomial.map (σ i))) (σ i m0) (fun l => σ i (z l)) α' β' x9 x10 x11 x12 hxz hx hm x13
  exact h6 (fn94 abbrevDivNotEq x8)

end Arithmetic2.D

namespace Arithmetic2.D

def mulMulAddAdd2 (B f4 : ℕ → ℕ) (f3 : ℕ → ℕ → ℕ → ℕ) (a N d : ℕ) : ℕ :=
  f3 a N d * (B (f4 (ExplicitBounds2.Curves.mulAddOneMulDef a N d)) + (B (f4 (ExplicitBounds2.Curves.mulAddOneMulDef a N d)) + 1) * f4 (ExplicitBounds2.Curves.mulAddOneMulDef a N d) + 1)

theorem pred_mulMul {B f4 : ℕ → ℕ} {f3 : ℕ → ℕ → ℕ → ℕ} (hB : FintypeCardLe2 B) (hO : PowLeAnd f4)
    (hF : ExplicitBounds2.Curves.FieldNumberFieldFinrank22 f3) (hA : ExplicitBounds2.Curves.FactPrimeLtImpMvPolynomial) (hP : ExplicitBounds2.Curves.FactPrimeCommRing2) : Pred40 (mulMulAddAdd2 B f4 f3) := by
  intro a N d
  have h5 := le_mulAdd5 a N d
  have h6 := mul_le_mulAdd2 a N d
  generalize hk : ExplicitBounds2.Curves.mulAddOneMulDef a N d = k at h5 h6
  have hs := hO.1 k
  have h8 : k ≤ f4 k := le_trans (by nlinarith) hs
  have hc : FieldCriterion d (Fin 5) (Fin 2) 2 1 k (B (f4 k)) ((B (f4 k) + 1) * f4 k) :=
    hO.2 d (Fin 5) (Fin 2) 2 1 k _ _ (by rw [Fintype.card_fin]; omega) (by rw [Fintype.card_fin]; omega)
      (by omega) (by norm_num) (by omega) (by omega)
      (hB _ _ _ _ _ _ (by rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]; omega)
        (by rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]; omega)
        (by rw [Fintype.card_unit]; omega) (by norm_num) (by omega) (by omega))
  subst hk
  exact fieldNumber_mul_add_one hF hA hP hc

end Arithmetic2.D
