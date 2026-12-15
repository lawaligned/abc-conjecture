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

variable {x w : ℕ} {γ : ℝ} {J finAbbrevEq T T' : Type} [Fintype J] [Fintype finAbbrevEq] [Fintype T] [Fintype T']
  {A : boolImpGrid x w} (fn205 : finAddBool J finAbbrevEq T x w) (actOnTheoremStruct : finAbbrevEq ↪ T) (em : eqAddAbbrevEqAdd x ↪ Fin w) (e : (Option (eq_add x) ⊕ fn298 x) ⊕ T ↪ T')

def FinAddBoolImpEq : Prop := ∀ (κ : Fin (x + 2)) (c : J × (Bool ⊕ finAbbrevEq) → F), one8 (fun j k => c (j, k)) →
  ∃ ρ : J × Bool × Bool → F, ∀ z y, fn205 κ (Sum.elim (Sum.elim c z) y) * eqGt12 y ≠ 0 →
    ∀ r : J × Bool × Bool, y ((r.1, .inl r.2), .inl (.inl false)) = ρ r

def elimEqGtElimOne (m : J → eqAddAbbrevEqAdd x → F) (θ : J → eq_add x × Fin w → F) (σ : J × Struct49 x w → F) (f : Bool × bool2 J x → F) : structBoolAbbrev J x w → F :=
  Sum.elim (fun q => Sum.elim (Sum.elim (m q.1) (θ q.1)) (fun k => σ (q.1, k)) q.2) f
def elimEqGtOneLemma (Y : fn298 x → finBool J T x w → F) (f : Bool × bool2 J x → F) : finBoolBoolAbbrev J T x w → F := Sum.elim (fun q => Y q.1 q.2) f

lemma sum_eq_sum_elimEq (G : (structBoolAbbrev J x w → F) → GroupRing) : ∑ a, G a = ∑ m, ∑ σ, ∑ θ, ∑ f, G (elimEqGtElimOne m θ σ f) := by
  rw [sum_eq_sum_elim3]
  refine (eq_gt_eq_sum fun v : J → eqAddFinAbbrev x w ⊕ Struct49 x w → F => ∑ f, G (Sum.elim (fun q => v q.1 q.2) f)).trans ?_
  rw [eq_gt_elim, eq_gt_elim]
  refine sum_congr rfl fun m _ => sum_comm.trans ?_
  exact (eq_gt_eq_sum fun σ : J → Struct49 x w → F => ∑ θ, ∑ f, G (elimEqGtElimOne m θ (fun q => σ q.1 q.2) f)).symm
lemma sum_eq_sum_elimEq2 (G : (finBoolBoolAbbrev J T x w → F) → GroupRing) : ∑ a, G a = ∑ Y, ∑ f, G (elimEqGtOneLemma Y f) := by
  rw [sum_eq_sum_elim3]
  exact eq_gt_eq_sum fun Y : fn298 x → finBool J T x w → F => ∑ f, G (elimEqGtOneLemma Y f)

lemma mul28 (h1 : NeZeroImp A) (z : boolGridStructBoolFinBool J finAbbrevEq T x w → F) : eqGtEq4 A fn205 z * eqGt12 (mapOneElimDef actOnTheoremStruct em e z) =
    indic ((fun q => z (.inr (.inr q))) = elimEqGtZeroEq fun κ k => z (.inr (.inl (κ, k)))) *
    (indicEqGt (fun k => z (.inl (.inl k))) (fun k => z (.inl (.inr k))) *
    (indic (one8 (fun j k => z (.inl (.inl (.inl (j, .inl k))))) ∧ ∀ j, (fun k => z (.inl (.inr (.inl (j, .inl k))))) =
        fun k => z (.inl (.inr (.inl (eq14 (fun j k => z (.inl (.inl (.inl (j, .inl k))))) j, .inl k))))) *
      fn257 A (fun j k => z (.inl (.inl (.inl (j, .inl k))))) (fun j k => z (.inl (.inl (.inl (j, .inr k)))))
        (fun j q => z (.inl (.inl (.inr (q.1, j, q.2))))) (fun j k => z (.inl (.inr (.inl (j, .inl k)))))
        (fun j k => z (.inl (.inr (.inl (j, .inr k))))) *
      ∏ κ, translate fn205 (fun j k => z (.inl (.inl (.inl (j, .inl k))))) (fun j k => z (.inl (.inr (.inl (j, .inl (.inl k))))))
        (fun j k => z (.inl (.inr (.inl (j, .inr k))))) κ (fun k => z (.inr (.inl (κ, k)))) *
        eqGt12 fun k => z (.inr (.inl (κ, k))))) := by
  rw [eqGtEq4, eqGt_mapOne_actOn_eq, mul_assoc, mul_assoc, struct_mul_pred_actOn fn205 actOnTheoremStruct em h1]

structure Struct53 (c : J → Bool ⊕ finAbbrevEq → F) (m : J → eqAddAbbrevEqAdd x → F) (Y : fn298 x → finBool J T x w → F) (f₁ f₂ : Bool × bool2 J x → F) :
    Prop where
  one14 : one8 c
  ok : ∀ j, NeOneImp (c j (.inl true)) (m j)
  eq : ∀ j, m j = m (eq14 c j)
  one : f₁ = elimEqGt12 c m
  two : f₂ = elimEqGtZeroEq Y
  tr : ∃ σ, ∀ κ, translate fn205 c m σ κ (Y κ) * eqGt12 (Y κ) ≠ 0

lemma struct_eq_gt_inl (h1 : NeZeroImp A) {z : boolGridStructBoolFinBool J finAbbrevEq T x w → F} (h : eqGtEq4 A fn205 z * eqGt12 (mapOneElimDef actOnTheoremStruct em e z) ≠ 0) :
    Struct53 fn205 (fun j k => z (.inl (.inl (.inl (j, .inl k))))) (fun j k => z (.inl (.inr (.inl (j, .inl (.inl k))))))
      (fun κ k => z (.inr (.inl (κ, k)))) (fun q => z (.inl (.inr (.inr q)))) fun q => z (.inr (.inr q)) := by
  simp only [mul28 fn205 actOnTheoremStruct em e h1, mul_ne_zero_iff] at h
  obtain ⟨a, b, ⟨c, d⟩, f⟩ := h
  exact ⟨(aux517 c).1, fun j => (eq_zero_of_neOne_inl h1 d j).1, fun j => funext fun k => congrFun ((aux517 c).2 j) (.inl k),
    aux517 b, aux517 a, _, fun κ => prod_ne_zero_iff.1 f κ (mem_univ _)⟩

lemma Struct53.eq_elimEq (h4 : FinAddBoolImpEq fn205) {c : J → Bool ⊕ finAbbrevEq → F} {m : J → eqAddAbbrevEqAdd x → F} {Y Y' : fn298 x → finBool J T x w → F}
    {f₁ f₂} (h : Struct53 fn205 c m Y f₁ f₂) {σ} (h' : ∀ κ, NSBoolImpGrid.translate fn205 c m σ κ (Y' κ) * eqGt12 (Y' κ) ≠ 0)
    (a : ∀ κ j, Y' κ (j, .inl (.inl true)) = Y κ (j, .inl (.inl true))) : f₂ = elimEqGtZeroEq Y' := by
  obtain ⟨σ₀, h₀⟩ := h.tr
  rw [h.two]
  ext ⟨b, j | ⟨κ, j, s⟩⟩
  · rfl
  obtain ⟨ρ, hρ⟩ := h4 κ.2 _ (eq_of_one_eq2 (L := Unit) (eqAnd c h.one14) h.ok h.eq κ).1
  exact congrArg₂ (· * ·) (a ..).symm ((hρ _ _ (h₀ κ) (j, s, b)).trans (hρ _ _ (h' κ) (j, s, b)).symm)

lemma sum_indic_eq_gt (h1 : NeZeroImp A) (h4 : FinAddBoolImpEq fn205) {z₀ : boolGridStructBoolFinBool J finAbbrevEq T x w → F} (h : eqGtEq4 A fn205 z₀ * eqGt12 (mapOneElimDef actOnTheoremStruct em e z₀) ≠ 0)
    (z : boolGridBoolGridDef J finAbbrevEq x w → F) :
    ∑ a₁, ∑ a₂, indic ((fun q => Sum.elim (Sum.elim z a₁) a₂ (elimEqGt9 q)) = fun q => z₀ (elimEqGt9 q)) *
      (eqGtEq4 A fn205 (Sum.elim (Sum.elim z a₁) a₂) * eqGt12 (mapOneElimDef actOnTheoremStruct em e (Sum.elim (Sum.elim z a₁) a₂))) =
    indic ((fun j k => z (.inl (j, .inl k))) = fun j k => z₀ (.inl (.inl (.inl (j, .inl k))))) *
      Core A fn205 (fun j k => z₀ (.inl (.inl (.inl (j, .inl k)))))
        (fun j k => z₀ (.inl (.inr (.inl (j, .inl (.inl k))))))
        (fun κ j => z₀ (.inr (.inl (κ, j, .inl (.inl true))))) z := by
  have L := struct_eq_gt_inl fn205 actOnTheoremStruct em e h1 h
  have nm : ∀ m θ σ f₁ (Y : fn298 x → finBool J T x w → F) f₂,
      ((fun q => Sum.elim (Sum.elim z (elimEqGtElimOne m θ σ f₁)) (elimEqGtOneLemma Y f₂) (elimEqGt9 q)) = fun q => z₀ (elimEqGt9 q)) ↔
      (f₂ = fun q => z₀ (.inr (.inr q))) ∧ (f₁ = fun q => z₀ (.inl (.inr (.inr q)))) ∧
      (m = fun j k => z₀ (.inl (.inr (.inl (j, .inl (.inl k)))))) ∧
      ((fun j k => z (.inl (j, .inl k))) = fun j k => z₀ (.inl (.inl (.inl (j, .inl k))))) ∧
      ∀ κ j, Y κ (j, .inl (.inl true)) = z₀ (.inr (.inl (κ, j, .inl (.inl true)))) := fun m θ σ f₁ Y f₂ => by
    simp only [funext_iff, Sum.forall (α := _ ⊕ J × eqAddAbbrevEqAdd x), Sum.forall (α := J × _), Sum.forall (α := fn298 x × _),
      Sum.forall (α := Bool × bool2 J x), Prod.forall (α := J), Prod.forall (α := fn298 x), elimEqGt9, elimEqGtElimOne, elimEqGtOneLemma, Sum.elim_inl,
      Sum.elim_inr]
    tauto
  simp only [sum_eq_sum_elimEq, sum_eq_sum_elimEq2, nm]
  simp only [mul28 fn205 actOnTheoremStruct em e h1, Sum.elim_inl, Sum.elim_inr, elimEqGtElimOne, elimEqGtOneLemma, indicEqGt]
  generalize (fun j k => z₀ (.inl (.inl (.inl (j, .inl k))))) = c at L ⊢
  generalize (fun j k => z₀ (.inl (.inr (.inl (j, .inl (.inl k)))))) = m at L ⊢
  generalize (fun q => z₀ (.inl (.inr (.inr q)))) = f₁ at L ⊢
  generalize (fun q => z₀ (.inr (.inr q))) = f₂ at L ⊢
  by_cases hc : (fun j k => z (.inl (j, .inl k))) = c
  swap
  · simp only [hc, false_and, and_false, indic_false_eq_zero, zero_mul, sum_const_zero]
  simp only [hc, ← indic_mul_indic_eq_indic_and, mul_assoc, ← mul_sum, sum_indic_eq_mul_eq2, indic_true_eq_one, one_mul, Core]
  refine sum_congr rfl fun σ _ => ?_
  rw [← sum_prod_eq_prod, sum_mul_sum]
  refine sum_congr rfl fun θ _ => sum_congr rfl fun Y _ => ?_
  have e1 : (∀ j, Sum.elim (m j) (θ j) = Sum.elim (m (eq14 c j)) (θ (eq14 c j))) ↔ ∀ j, θ j = θ (eq14 c j) :=
    forall_congr' fun j => Sum.elim_eq_iff.trans (and_iff_right (L.eq j))
  rw [prod_mul_distrib (f := fun _ => indic _), prod_indic_eq_indic, indic_eq_one L.one, indic_eq_one L.one14, indic_eq_indic e1]
  by_cases a : ∀ κ j, Y κ (j, .inl (.inl true)) = z₀ (.inr (.inl (κ, j, .inl (.inl true))))
  swap
  · simp only [indic_eq_zero a, zero_mul, mul_zero]
  by_cases n : ∏ κ, translate fn205 c m (fun j k => σ (j, k)) κ (Y κ) * eqGt12 (Y κ) = 0
  · simp only [n, mul_zero]
  rw [indic_eq_one (L.eq_elimEq fn205 h4 (fun κ => prod_ne_zero_iff.1 n κ (mem_univ _)) a)]
  ring

lemma eq_gt_sum_indic (h0 : Eq17 A) (h1 : NeZeroImp A) (h2 : CutOutInWeightElimBool A) (h3 : FinAddBool2 fn205 γ) (h4 : FinAddBoolImpEq fn205) (ν : bool J finAbbrevEq x → F)
    (h : Bool) : CutOutInWeight (Sum.elim (fun _ => false) fun q : Bool × J × Grid x w => q.1 == h)
      (card J * (x * w) + 3 * card J * w + (x + 2) * γ + ∑ κ, mul2 x w fun j => ν (.inr (.inl ((h, κ), j))))
      fun z : boolGridBoolGridDef J finAbbrevEq x w → F => ∑ a₁, ∑ a₂, indic ((fun q => Sum.elim (Sum.elim z a₁) a₂ (elimEqGt9 q)) = ν) *
        (eqGtEq4 A fn205 (Sum.elim (Sum.elim z a₁) a₂) * eqGt12 (mapOneElimDef actOnTheoremStruct em e (Sum.elim (Sum.elim z a₁) a₂))) := by
  by_cases n : ∃ z₀ : boolGridStructBoolFinBool J finAbbrevEq T x w → F, (fun q => z₀ (elimEqGt9 q)) = ν ∧ eqGtEq4 A fn205 z₀ * eqGt12 (mapOneElimDef actOnTheoremStruct em e z₀) ≠ 0
  swap
  · refine CutOutInWeight.trivObj.congr fun z => sum_eq_zero fun a₁ _ => sum_eq_zero fun a₂ _ => by_contra fun o => ?_
    exact n ⟨_, aux517 (left_ne_zero_of_mul o), right_ne_zero_of_mul o⟩
  obtain ⟨z₀, rfl, n⟩ := n
  have L := struct_eq_gt_inl fn205 actOnTheoremStruct em e h1 n
  have loc : CutOutInWeight (Sum.elim (fun _ => false) fun q : Bool × J × Grid x w => q.1 == h) 0 fun z : boolGridBoolGridDef J finAbbrevEq x w → F =>
      indic ((fun j k => z (.inl (j, .inl k))) = fun j k => z₀ (.inl (.inl (.inl (j, .inl k))))) :=
    CutOutInWeight.loc2 false fun y y' o => by simp only [fun i => o (.inl i) rfl]
  exact ((loc.mul (cutOutInWeight_elim_eq_gt h0 h2 h3 L.one14 L.ok L.eq (fun κ j => z₀ (.inr (.inl (κ, j, .inl (.inl true))))) h)).mono
    (zero_add _).le).congr (sum_indic_eq_gt fn205 actOnTheoremStruct em e h1 h4 n)

end
end CoreLib.Counting.NSBoolImpGrid
