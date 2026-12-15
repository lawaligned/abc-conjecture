module

public import Arithmetic.CoreLib.Counting.IndicMulIndic

@[expose] public section

namespace CoreLib.Counting.NSBoolImpGrid
open Finset NSExistsFinsetLe Classical
open W (F)
open Comp (Unary)
open Fintype (card)
set_option linter.unusedSectionVars false
noncomputable section
variable [Val]

variable {x w D i s u m : ℕ} {p : AbbrevTriEq} {J finAbbrevEq T : Type} [Fintype J] [Fintype finAbbrevEq] [Fintype T]
  (A : boolImpGrid x w) (fn205 : finAddBool J finAbbrevEq T x w) (actOnTheoremStruct : finAbbrevEq ↪ T) (em : eqAddAbbrevEqAdd x ↪ Fin w) (c : J → Bool ⊕ finAbbrevEq → F)
  (y : J → Grid x w → F) (t : J → Bool × Grid x w → F)

def fn257 (u : J → eqAddFinAbbrev x w → F) (σ : J → Struct49 x w → F) : GroupRing := ∏ j, eq12 A (c j) (u j) (σ j) (y j) (t j)
def Struct28 (u : J → eqAddFinAbbrev x w → F) (σ : J → Struct49 x w → F) (Y : fn298 x → finBool J T x w → F) : GroupRing :=
  fn257 A c y t u σ * ∏ κ, translate fn205 c (fun j k => u j (.inl k)) σ κ (Y κ)
def Pred25 (u : J → eqAddFinAbbrev x w → F) (Y : fn298 x → finBool J T x w → F) : GroupRing := (∏ o, eqGt12 (elimCondElim actOnTheoremStruct em c u o)) * ∏ κ, eqGt12 (Y κ)
def FinAddBool3 (D i : ℕ) (p : AbbrevTriEq) (u m : ℕ) : Prop := ∀ (κ : Fin (x + 2)) (c : J × (Bool ⊕ finAbbrevEq) → F),
  one8 (fun j k => c (j, k)) → Exists2 D i p u m
    (fun z : J × Grid κ w → F => indic (∀ a b, InlTrueEqOneAnd (fun j k => c (j, k)) a b → ∀ k, z (a, k) = z (b, k)))
    (fun z y => fn205 κ (Sum.elim (Sum.elim c z) y) * eqGt12 y) fun _ y => boolAbsOneInlTrue y

variable {A c y t}
lemma eq_zero_of_neOne_inl (h1 : NeZeroImp A) {u σ} (h : fn257 A c y t u σ ≠ 0) (j : J) :
    NeOneImp (c j (.inl true)) (fun k => u j (.inl k)) ∧ (∀ r i, u j (.inl (.inl r)) = 0 → u j (.inr (r, i)) = 0) ∧
    ∀ h c i, u j (.inl (.inr (h, c))) = 0 → σ j (h, ⟨c, i⟩) = 0 :=
  fn191 h1 (prod_ne_zero_iff.1 h j (mem_univ _))

lemma struct_mul_pred_actOn (h1 : NeZeroImp A) (u σ Y) : Struct28 A fn205 c y t u σ Y * Pred25 actOnTheoremStruct em c u Y =
    indic (one8 c ∧ ∀ j, u j = u (eq14 c j)) * fn257 A c y t u σ *
      ∏ κ, translate fn205 c (fun j k => u j (.inl k)) σ κ (Y κ) * eqGt12 (Y κ) := by
  by_cases z : fn257 A c y t u σ = 0
  · simp [Struct28, z]
  rw [Struct28, Pred25, prod_eqGt_elimCond_actOn actOnTheoremStruct em fun j => ⟨(eq_zero_of_neOne_inl h1 z j).1, (eq_zero_of_neOne_inl h1 z j).2.1⟩, prod_mul_distrib]
  ring

lemma nrm_mul_indic_le {a : GroupRing} {r : ℝ} (h : nrm D a ≤ r) (q : Prop) : nrm D (a * indic q) ≤ r :=
  nrm_mul_le_nrm.trans ((mul_le_of_le_one_right (zero_le_nrm ..) (nrm_indic_le_one q)).trans h)
lemma nrm_prod_le_pow_card_mul {I : Type} [Fintype I] {f : I → GroupRing} {n : ℕ} (h : ∀ j, nrm D (f j) ≤ 2 ^ n) :
    nrm D (∏ j, f j) ≤ 2 ^ (card I * n) :=
  (nrm_prod_mem_le ..).trans ((prod_le_prod₀ (fun _ _ => zero_le_nrm ..) fun j _ => h j).trans_eq (by
    rw [prod_const, card_univ, ← pow_mul, mul_comm]))

lemma supportedBetween_add_one_and (hA : ∀ b y, SupportedBetween i (i + 1) (A b y) ∧ nrm D (A b y) ≤ 2 ^ (2 * s)) (u σ) :
    SupportedBetween i (i + 1) (fn257 A c y t u σ) ∧ nrm D (fn257 A c y t u σ) ≤ 2 ^ (card J * (2 * s)) := by
  refine ⟨SupportedBetween.aux5 fun j _ => ?_, nrm_prod_le_pow_card_mul fun j => ?_⟩ <;> unfold eq12 indicFalseEq <;> split_ifs
  exacts [(hA ..).1, (hA ..).1.mul (ExistsSignTypeEq.indic _).f670928, (ExistsSignTypeEq.indic _).f670928.mul (ExistsSignTypeEq.indic _).f670928, (hA ..).2,
    nrm_mul_indic_le (hA ..).2 _, nrm_mul_indic_le ((nrm_indic_le_one _).trans (one_le_pow₀ one_le_two)) _]

lemma exists_add_one_card2 (h1 : NeZeroImp A) (hA : ∀ b y, SupportedBetween i (i + 1) (A b y) ∧ nrm D (A b y) ≤ 2 ^ (2 * s))
    (h3 : FinAddBool3 fn205 D (i + 1) p u m) (U : J → eqAddFinAbbrev x w → F) (σ : J → Struct49 x w → F) :
    Exists2 D (i + 1) p (card (fn298 x) * u) (card J * (2 * s) + card (fn298 x) * m)
      (fun _ : Unit => indic (one8 c ∧ ∀ j, U j = U (eq14 c j)) * fn257 A c y t U σ * indic (∀ j, σ j = σ (eq14 c j)))
      (fun _ (Y : fn298 x → finBool J T x w → F) => indic (one8 c ∧ ∀ j, U j = U (eq14 c j)) * fn257 A c y t U σ *
        ∏ κ, translate fn205 c (fun j k => U j (.inl k)) σ κ (Y κ) * eqGt12 (Y κ)) fun _ Y b => ∑ κ, boolAbsOneInlTrue (Y κ) b := by
  by_cases z : indic (one8 c ∧ ∀ j, U j = U (eq14 c j)) * fn257 A c y t U σ = 0
  · exact exists7 (fun _ => by rw [z, zero_mul]) fun _ _ => by rw [z, zero_mul]
  obtain ⟨fn94, e⟩ := aux517 (left_ne_zero_of_mul z)
  have z := eq_zero_of_neOne_inl h1 (right_ne_zero_of_mul z)
  have h := eqAnd c fn94
  have e' : ∀ j, (fun k => U j (.inl k)) = fun k => U (eq14 c j) (.inl k) := fun j => by rw [← e j]
  have k := Exists2.aux5 fun κ : fn298 x => exists_unit_eq_gt
    (h3 κ.2 _ (eq_of_one_eq2 (L := Unit) h (fun j => (z j).1) e' κ).1) fun q => σ q.1 (κ.1, ⟨κ.2, q.2⟩)
  refine (exists_add_eq_gt k (fun _ => indic (one8 c ∧ ∀ j, U j = U (eq14 c j)) * fn257 A c y t U σ)
    (fun _ => (ExistsSignTypeEq.indic _).f670928.mul ((supportedBetween_add_one_and hA U σ).1.mono i.zero_le le_rfl))
    fun _ => mul_comm (fn257 A c y t U σ) _ ▸ nrm_mul_indic_le (supportedBetween_add_one_and hA U σ).2 _).congr (fun _ => ?_) fun _ _ => rfl
  rw [prod_indic_eq_indic, one_eq_one_of_eq_iff h (fun j => (z j).1) (fun j => (z j).2.2) e']

lemma exists_add_one_card (h1 : NeZeroImp A) (hA : ∀ b y, SupportedBetween i (i + 1) (A b y) ∧ nrm D (A b y) ≤ 2 ^ (2 * s))
    (h3 : FinAddBool3 fn205 D (i + 1) p u m) (v : J → eqAddFinAbbrev x w ⊕ Struct49 x w → F) :
    Exists2 D (i + 1) p (card (fn298 x) * u) (card J * (2 * s) + card (fn298 x) * m) (fun _ : Unit => indicMulIndic A c y t v)
      (fun _ Y => Struct28 A fn205 c y t (fun j k => v j (.inl k)) (fun j k => v j (.inr k)) Y *
        Pred25 actOnTheoremStruct em c (fun j k => v j (.inl k)) Y) fun _ Y b => ∑ κ, boolAbsOneInlTrue (Y κ) b := by
  have e : indicMulIndic A c y t v = indic (one8 c ∧ ∀ j, (fun k => v j (.inl k)) = fun k => v (eq14 c j) (.inl k)) *
      fn257 A c y t (fun j k => v j (.inl k)) (fun j k => v j (.inr k)) *
      indic (∀ j, (fun k => v j (.inr k)) = fun k => v (eq14 c j) (.inr k)) := by
    rw [mul_right_comm, indic_mul_indic_eq_indic_and, indicMulIndic, ← mul_assoc, indic_mul_indic_eq_indic_and]
    refine congrArg (· * _) (indic_eq_indic ?_)
    simp only [funext_iff, Sum.forall (α := eqAddFinAbbrev x w), forall_and, and_assoc]
  simp only [e, struct_mul_pred_actOn fn205 actOnTheoremStruct em h1]
  exact exists_add_one_card2 fn205 h1 hA h3 (fun j k => v j (.inl k)) fun j k => v j (.inr k)

end
end CoreLib.Counting.NSBoolImpGrid
