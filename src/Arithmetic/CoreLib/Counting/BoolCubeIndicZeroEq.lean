module

public import Arithmetic.CoreLib.Counting.FinAbbrevEq

@[expose] public section

namespace CoreLib.Counting
open Finset NSExistsFinsetLe Classical
open NSAux31 (BoolCube)
open W (F)
open Comp (Unary encode invFunEncodeLemma_prj encode_invFun_eq_prj encode_lt_pow_prj injective_encode_eq_prj encode_eq_sum_mul_prj)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section

namespace Struct67
variable (𝓛 : Struct67)

def eq26 (A B : 𝓛.boolCubeImpFinAdd) (t : Fin (𝓛.H + 2)) : 𝓛.boolCubeImpFinAdd := fun g p => if p.1.1.val < t.val then B g p else A g p

lemma eq_of_eqGt_eq (c : Fin (𝓛.H + 1)) (s s' : 𝓛.boolCubeImpFinAdd) :
    (𝓛.eqGtOneEqGt c s).2 = (𝓛.eqGtOneEqGt c s').2 ↔ ∀ g p, p.1.1 ≠ c → s g p = s' g p := by
  constructor
  · rintro h g ⟨⟨d, q⟩, j⟩ hd
    obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hd
    exact congrFun (congrFun h g) (k, q, j)
  · intro h
    funext g p
    exact h g ((c.succAbove p.1, p.2.1), p.2.2) (c.succAbove_ne p.1)

lemma zero_eq_and_last (A B : 𝓛.boolCubeImpFinAdd) (sg : Fin (𝓛.H + 2) → 𝓛.boolCubeImpFinAdd) :
    ((sg 0 = A ∧ sg (.last _) = B) ∧
      ∀ c : Fin (𝓛.H + 1), (𝓛.eqGtOneEqGt c (sg c.castSucc)).2 = (𝓛.eqGtOneEqGt c (sg c.succ)).2) ↔ sg = 𝓛.eq26 A B := by
  simp only [eq_of_eqGt_eq]
  constructor
  · rintro ⟨⟨rfl, rfl⟩, h⟩
    funext t g p
    unfold eq26
    split_ifs with ht
    · induction t using Fin.reverseInduction with
      | last => rfl
      | cast t ih => exact (h t g p (Fin.ne_of_lt ht)).trans (ih (Nat.lt_succ_of_lt ht))
    · induction t using Fin.induction with
      | zero => rfl
      | succ t ih =>
        exact (h t g p (Fin.ne_of_gt (not_lt.1 ht))).symm.trans (ih fun o => ht (Nat.lt_succ_of_lt o))
  · rintro rfl
    refine ⟨⟨?_, ?_⟩, fun c g p hp => ?_⟩
    · funext g p; simp [eq26]
    · funext g p; simp [eq26, p.1.1.2]
    · have x2 := Fin.val_ne_of_ne hp
      simp only [eq26, Fin.val_succ, Fin.val_castSucc]
      exact if_congr (by omega) rfl rfl

lemma eqGt_castSucc_one_eq (A B : 𝓛.boolCubeImpFinAdd) (c : Fin (𝓛.H + 1)) :
    (𝓛.eqGtOneEqGt c (𝓛.eq26 A B c.castSucc)).1 = (𝓛.eqGtOneEqGt c A).1 := by
  funext g p; simp [eqGtOneEqGt, eq26]

lemma eqGt_succ_one_eq (A B : 𝓛.boolCubeImpFinAdd) (c : Fin (𝓛.H + 1)) :
    (𝓛.eqGtOneEqGt c (𝓛.eq26 A B c.succ)).1 = (𝓛.eqGtOneEqGt c B).1 := by
  funext g p; simp [eqGtOneEqGt, eq26]

lemma boolCube_indic_zero_eq (A B : 𝓛.boolCubeImpFinAdd) (G : Fin (𝓛.H + 1) → 𝓛.boolCubeImpFin → 𝓛.boolCubeImpFin → GroupRing) :
    ∑ sg : Fin (𝓛.H + 2) → 𝓛.boolCubeImpFinAdd, indic (sg 0 = A) * indic (sg (.last _) = B) *
      ∏ c : Fin (𝓛.H + 1), G c (𝓛.eqGtOneEqGt c (sg c.castSucc)).1 (𝓛.eqGtOneEqGt c (sg c.succ)).1 *
        indic ((𝓛.eqGtOneEqGt c (sg c.castSucc)).2 = (𝓛.eqGtOneEqGt c (sg c.succ)).2) =
      ∏ c, G c (𝓛.eqGtOneEqGt c A).1 (𝓛.eqGtOneEqGt c B).1 := by
  have key : ∀ sg : Fin (𝓛.H + 2) → 𝓛.boolCubeImpFinAdd, indic (sg 0 = A) * indic (sg (.last _) = B) *
      ∏ c : Fin (𝓛.H + 1), G c (𝓛.eqGtOneEqGt c (sg c.castSucc)).1 (𝓛.eqGtOneEqGt c (sg c.succ)).1 *
        indic ((𝓛.eqGtOneEqGt c (sg c.castSucc)).2 = (𝓛.eqGtOneEqGt c (sg c.succ)).2) =
      indic (sg = 𝓛.eq26 A B) *
        ∏ c : Fin (𝓛.H + 1), G c (𝓛.eqGtOneEqGt c (sg c.castSucc)).1 (𝓛.eqGtOneEqGt c (sg c.succ)).1 := fun sg => by
    rw [prod_mul_distrib, prod_indic_eq_indic, indic_mul_indic_eq_indic_and, mul_comm (∏ c, _), ← mul_assoc, indic_mul_indic_eq_indic_and,
      indic_eq_indic (𝓛.zero_eq_and_last A B sg)]
  rw [sum_congr rfl fun sg _ => key sg, sum_indic_eq_mul_eq2]
  simp only [eqGt_castSucc_one_eq, eqGt_succ_one_eq]
end Struct67

end
end CoreLib.Counting
