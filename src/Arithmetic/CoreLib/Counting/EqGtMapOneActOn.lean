module

public import Arithmetic.CoreLib.Counting.MapOneElimDef

@[expose] public section

namespace CoreLib.Counting.NSBoolImpGrid
open Finset NSExistsFinsetLe Classical
open W (F)
open Comp (Unary)
open Fintype (card)
set_option linter.unusedSectionVars false
noncomputable section
variable [Val]

variable {x w D i s s' : ℕ} {J finAbbrevEq T T' ι : Type} [Fintype J] [Fintype finAbbrevEq] [Fintype T] [Fintype T']
  {A : boolImpGrid x w} {fn205 : finAddBool J finAbbrevEq T x w} (actOnTheoremStruct : finAbbrevEq ↪ T) (em : eqAddAbbrevEqAdd x ↪ Fin w) (e : (Option (eq_add x) ⊕ fn298 x) ⊕ T ↪ T')

lemma eq_gt_indicFalse_eq (r : Bool × Grid x w → ι) : fn163 (x * w) fun z : ι → F => indicFalseEq fun q => z (r q) := by
  simpa [indicFalseEq] using card_mul_eq_gt fun k : Grid x w => one_eq_gt_indic (.aux45 (r (false, k))) (.aux45 (r (true, k))) (.aux45 (r (true, k)))
    fun a b _ => a = b

lemma eq_gt_eq_gt_of_mul_add (hA : ∀ b, fn163 s (A b)) (c : Bool ⊕ finAbbrevEq → ι) (u : eqAddFinAbbrev x w → ι) (σ : Struct49 x w → ι) (y : Grid x w → ι)
    (t : Bool × Grid x w → ι) : fn163 (200 * (s + x * w + card (eqAddFinAbbrev x w) + card (Struct49 x w))) fun z : ι → F =>
      eq12 A (fun k => z (c k)) (fun k => z (u k)) (fun k => z (σ k)) (fun k => z (y k)) fun k => z (t k) := by
  have : Nonempty ι := ⟨c (.inl true)⟩
  have a : ∀ b, fn163 s fun z : ι → F => A b (Sum.elim (fun k => z (u k))
      (Sum.elim (Sum.elim (fun k => z (y k)) fun k => z (σ k)) fun k => z (t k))) := fun b =>
    (hA b).comp (by rintro (_ | (_ | _) | _) <;> exact .aux45 _)
  exact aux523 (mul_add_mul_eq_gt_eq_one (.aux45 _) (mul_add_mul_eq_gt_eq_one (.aux45 _) (a _) ((a _).mul (eq_gt_indicFalse_eq t)))
    ((add_eq_gt_indic (card_eq_gt_indic_eq (fun _ => .aux45 _) fun _ => .const _) (card_eq_gt_indic_eq (fun _ => .aux45 _) fun _ => .const _)).mul (eq_gt_indicFalse_eq t)))
    (by omega)

lemma card_eq_gt_indic {Q : Type} [Fintype Q] (f : Q → ι) {g : (ι → F) → Q → F}
    (h : ∀ q, (∀ z, g z q = 0) ∨ ∃ a b, ∀ z, g z q = z a * z b) :
    fn163 (card Q) fun z => indic ((fun q => z (f q)) = g z) := by
  refine (card_mul_eq_gt (s := 1) (p := fun q z => z (f q) = g z q) fun q => ?_).mono (by simp)
    fun z => indic_eq_indic funext_iff.symm
  rcases h q with h | ⟨a, b, h⟩ <;> simp only [h]
  exacts [one_eq_gt_indic (.aux45 (f q)) (.aux45 (f q)) (.aux45 (f q)) fun a _ _ => a = 0,
    one_eq_gt_indic (.aux45 (f q)) (.aux45 a) (.aux45 b) fun a b c => a = b * c]

lemma card_bool_add_card (hA : ∀ b, fn163 s (A b)) (hL : ∀ κ, fn163 s' (fn205 κ)) :
    fn163 (card (Bool × bool2 J x) + (card (Bool × bool2 J x) +
      (card J * (200 * (s + x * w + card (eqAddFinAbbrev x w) + card (Struct49 x w))) + card (fn298 x) * s'))) (eqGtEq4 A fn205) := by
  refine (card_eq_gt_indic _ ?_).mul ((card_eq_gt_indic (ι := boolGridStructBoolFinBool J finAbbrevEq T x w) (fun q => .inl (.inr (.inr q))) ?_).mul
    ((card_mul_eq_gt_prod fun j => eq_gt_eq_gt_of_mul_add (ι := boolGridStructBoolFinBool J finAbbrevEq T x w) hA (fun k => .inl (.inl (.inl (j, .inl k))))
      (fun k => .inl (.inr (.inl (j, .inl k))))
      (fun k => .inl (.inr (.inl (j, .inr k)))) (fun k => .inl (.inl (.inl (j, .inr k))))
      fun q => .inl (.inl (.inr (q.1, j, q.2)))).mul (card_mul_eq_gt_prod fun κ : fn298 x => (hL κ.2).comp ?_)))
  · rintro ⟨b, j | r⟩
    exacts [.inl fun _ => rfl, .inr ⟨_, _, fun _ => rfl⟩]
  · rintro ⟨b, j | r⟩
    exacts [.inr ⟨_, _, fun _ => rfl⟩, .inl fun _ => rfl]
  · rintro ((⟨_, (_ | _) | _⟩ | _) | _) <;> exact .aux45 _

lemma supportedBetween_add_eqGt_and (hA : ∀ b y, SupportedBetween i (i + 1) (A b y) ∧ nrm D (A b y) ≤ 2 ^ (2 * s))
    (hL : ∀ κ y, SupportedBetween (i + 1) (i + 1 + 1) (fn205 κ y) ∧ nrm D (fn205 κ y) ≤ 2 ^ s') (z : boolGridStructBoolFinBool J finAbbrevEq T x w → F) :
    SupportedBetween i (i + 2) (eqGtEq4 A fn205 z) ∧ nrm D (eqGtEq4 A fn205 z) ≤ 2 ^ (card J * (2 * s) + card (fn298 x) * s') := by
  refine ⟨(ExistsSignTypeEq.indic _).f670928.mul ((ExistsSignTypeEq.indic _).f670928.mul (((supportedBetween_add_one_and hA _ _).1.mono le_rfl (by omega)).mul
    (SupportedBetween.aux5 fun κ _ => (hL ..).1.mono (by omega) le_rfl))), ?_⟩
  rw [eqGtEq4, mul_comm, indicEqGt, mul_comm (indic _), pow_add]
  exact nrm_mul_indic_le (nrm_mul_indic_le (nrm_mul_le_nrm.trans (mul_le_mul (supportedBetween_add_one_and hA _ _).2 (nrm_prod_le_pow_card_mul fun κ => (hL ..).2)
    (zero_le_nrm ..) (by positivity))) _) _

lemma eq_gt_mapOne_actOn (q : optionEqAddBoolFin J x × ((Bool ⊕ T') ⊕ Fin w)) : Unary fun z : boolGridStructBoolFinBool J finAbbrevEq T x w → F => mapOneElimDef actOnTheoremStruct em e z q := by
  have : Nonempty (boolGridStructBoolFinBool J finAbbrevEq T x w) := ⟨.inl (.inl (.inl (q.1.elim (·.2) (·.2.1), .inl (.inl true))))⟩
  refine unary_eq_gt4 e _ ?_ q
  rintro ⟨⟨_ | r, j⟩ | κ, ((_ | _) | t) | t⟩ <;> first
    | exact .aux45 _
    | exact Unary.unary_eq_gt (fun _ => .aux45 _) fun _ => .const _

end
end CoreLib.Counting.NSBoolImpGrid
