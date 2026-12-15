module

public import Arithmetic.CoreLib.Counting.EqGtAbbrevBoolFinAbbrev
public import Arithmetic.CoreLib.Counting.BoolCubeIndicZeroEq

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

lemma sum_indic_eq_mul_eq_sum {Y B : Type} [Fintype Y] [Fintype B] (s : Y → B) (r : B → Y) (h : ∀ y, r (s y) = y) (f : Y → GroupRing) :
    ∑ b, indic (b = s (r b)) * f (r b) = ∑ y, f y := by
  refine (Fintype.sum_of_injective s (Function.LeftInverse.injective h) _ _ (fun b hb => ?_) fun y => ?_).symm
  · rw [indic_eq_zero fun e => hb ⟨r b, e.symm⟩, zero_mul]
  · rw [h, indic_eq_one rfl, one_mul]

namespace ImpSrcImp
variable {𝓛 : Struct67} {p : ImpSrcImp 𝓛} {w : BoolCube 𝓛.T × (𝓛.finAddOneFinAbbrev ⊕ Fin 𝓛.field65) → Term (𝓛.l + 1)}

lemma indicEq_eq_gt_inl (s : F) (γ : 𝓛.boolCubeImpFinBoolCubeAdd) (sg : 𝓛.boolCubeImpFinAdd) :
    p.indicEqOne s γ (fun g k => w (g, .inl k.1) (Fin.cons s k.2)) sg = indic (sg = p.fn185 w s) *
      indic (∀ g j r, γ g (.inr (.inl r, Fin.cons s j)) = p.oneEqGtOneEq w (Fin.cons s j) (g, .inr r)) := by
  rw [indicEqOne, indic_mul_indic_eq_indic_and]
  refine indic_eq_indic ⟨fun h => ⟨?_, fun g j => (h g j).2⟩, fun h g j => ⟨fun q => ?_, h.2 g j⟩⟩
  · funext g k; exact (h g k.2).1 k.1
  · rw [h.1]; rfl

def tags (β : BoolCube 𝓛.T → 𝓛.finAbbrevEqFinBool × BoolCube (𝓛.l + 1) → F) (t : BoolCube 𝓛.T × Fin 𝓛.field99) : Term (𝓛.l + 1) :=
  fun j => β t.1 (.inr (.inl t.2), j)

lemma aux319 (κ : BoolCube 𝓛.T → Fin 𝓛.k₀ → F) (β : BoolCube 𝓛.T → 𝓛.finAbbrevEqFinBool × BoolCube (𝓛.l + 1) → F) :
    p.indicInrInl (fun g => Sum.elim (κ g) (β g)) (fun a => w (a.1, .inr a.2)) *
      (indic (∀ g j r, β g (.inl r, Fin.cons 0 j) = p.oneEqGtOneEq w (Fin.cons 0 j) (g, .inr r)) *
        indic (∀ g j r, β g (.inl r, Fin.cons 1 j) = p.oneEqGtOneEq w (Fin.cons 1 j) (g, .inr r))) =
    indic (β = p.field5 w (tags β)) * indic (∀ t, p.existsSrcOne (t.1, .inr (.inl (t.2, false))) = none → tags β t = 0) := by
  rw [indicInrInl, indic_mul_indic_eq_indic_and, indic_mul_indic_eq_indic_and, indic_mul_indic_eq_indic_and]
  refine indic_eq_indic ⟨fun ⟨h, h0, h1⟩ => ⟨?_, fun t ht => funext fun j => (h t.1 j).1 t.2 ht⟩, fun ⟨h, hz⟩ => ?_⟩
  · funext g ⟨k, j⟩
    obtain r | r | a := k
    · rw [← Fin.cons_self_tail j]
      rcases (by decide : ∀ s : F, s = 0 ∨ s = 1) (j 0) with e | e <;> rw [e]
      exacts [h0 g _ r, h1 g _ r]
    · rfl
    · exact (h g j).2 a
  · exact ⟨fun g j => ⟨fun r hr => congrFun (hz (g, r) hr) j, fun a => congrFun (congrFun h g) (.inr (.inr a), j)⟩,
      fun g j r => congrFun (congrFun h g) (.inl r, _), fun g j r => congrFun (congrFun h g) (.inl r, _)⟩

lemma prod_prodEq_eqGt_zero (hp : p.IsValid) (hψ : p.Struct33) (E : (𝓛.boolCubeAddOneDefEqGt → F) → GroupRing) {y : BoolCube 𝓛.T × Fin 𝓛.field99 → Term (𝓛.l + 1)}
    {γ : 𝓛.boolCubeImpFinBoolCubeAdd} (hγ : ∀ g k, γ g (.inr k) = p.field5 w y g k) :
    ∏ c, 𝓛.fn237 (prodEqGtStructureImpSrc E) (p.fn197 c (γ, (𝓛.eqGtOneEqGt c (p.fn185 w 0)).1, (𝓛.eqGtOneEqGt c (p.fn185 w 1)).1)) =
      ∏ j, E (p.window w y j) := by
  simp only [eqGt_zero_one_eqGt hp hψ hγ, prodEqGtStructureImpSrc, Fintype.prod_prod_type]
  exact prod_comm

lemma boolCube_indicInr_eq_gt (hp : p.IsValid) (hψ : p.Struct33) (E : (𝓛.boolCubeAddOneDefEqGt → F) → GroupRing) (κ : BoolCube 𝓛.T → Fin 𝓛.k₀ → F) :
    ∑ β : BoolCube 𝓛.T → 𝓛.finAbbrevEqFinBool × BoolCube (𝓛.l + 1) → F, ∑ sg : Fin (𝓛.H + 2) → 𝓛.boolCubeImpFinAdd,
      p.indicInrInl (fun g => Sum.elim (κ g) (β g)) (fun a => w (a.1, .inr a.2)) *
        p.indicEqOne 0 (fun g => Sum.elim (κ g) (β g)) (fun g k => w (g, .inl k.1) (Fin.cons 0 k.2)) (sg 0) *
        p.indicEqOne 1 (fun g => Sum.elim (κ g) (β g)) (fun g k => w (g, .inl k.1) (Fin.cons 1 k.2)) (sg (.last _)) *
        ∏ c : Fin (𝓛.H + 1), 𝓛.fn237 (prodEqGtStructureImpSrc E) (p.fn197 c (fun g => Sum.elim (κ g) (β g),
            (𝓛.eqGtOneEqGt c (sg c.castSucc)).1, (𝓛.eqGtOneEqGt c (sg c.succ)).1)) *
          indic ((𝓛.eqGtOneEqGt c (sg c.castSucc)).2 = (𝓛.eqGtOneEqGt c (sg c.succ)).2) = p.val E w := by
  refine (sum_congr rfl fun β _ => ?_).trans (sum_indic_eq_mul_eq_sum (p.field5 w) tags (fun _ => rfl) fun y =>
    indic (∀ t, p.existsSrcOne (t.1, .inr (.inl (t.2, false))) = none → y t = 0) * ∏ j, E (p.window w y j))
  have x2 := 𝓛.boolCube_indic_zero_eq (p.fn185 w 0) (p.fn185 w 1) fun c a b =>
    𝓛.fn237 (prodEqGtStructureImpSrc E) (p.fn197 c (fun g => Sum.elim (κ g) (β g), a, b))
  have h6 : indic (β = p.field5 w (tags β)) * ∏ j, E (p.window w (tags β) j) = indic (β = p.field5 w (tags β)) *
      ∏ c, 𝓛.fn237 (prodEqGtStructureImpSrc E) (p.fn197 c (fun g => Sum.elim (κ g) (β g),
        (𝓛.eqGtOneEqGt c (p.fn185 w 0)).1, (𝓛.eqGtOneEqGt c (p.fn185 w 1)).1)) := by
    by_cases h : β = p.field5 w (tags β)
    · rw [prod_prodEq_eqGt_zero hp hψ E fun g k => congrFun (congrFun h g) k]
    · rw [indic_eq_zero h, zero_mul, zero_mul]
  rw [mul_left_comm, h6, ← mul_assoc, mul_comm (indic _) (indic _), ← aux319 κ β, ← x2, mul_sum]
  refine sum_congr rfl fun sg _ => ?_
  simp only [indicEq_eq_gt_inl, Sum.elim_inr]
  ring
end ImpSrcImp

end
end CoreLib.Counting
