module

public import Arithmetic.CoreLib.Counting.FinAbbrevEq
public import Arithmetic.CoreLib.Counting.MulCardAddOneEqGtIndic

@[expose] public section

namespace CoreLib.Counting.NSBoolCubeAdd
open Finset NSExistsFinsetLe Classical
open NSAux31 (BoolCube)
open W (F)
open Comp (Unary)
open Fintype (card)
noncomputable section
variable {𝓛 : Struct67}

abbrev boolCubeImpBoolCube (𝓛 : Struct67) := BoolCube 𝓛.T → BoolCube (𝓛.l + 1) × Fin 𝓛.field65 → F

def eq28 (δ : boolCubeImpBoolCube 𝓛) (xl f3 : 𝓛.boolCubeImpFinAdd) : BoolCube 𝓛.T → 𝓛.fn3 → F := fun g p =>
  p.2.elim (fun q => (if (𝓛.ε.symm g).2 0 = 0 then xl else f3) (𝓛.ε ((𝓛.ε.symm g).1, p.1))
    (q, Fin.tail (𝓛.ε.symm g).2)) fun a => δ g (p.1, a)

def fn129 (δ : boolCubeImpBoolCube 𝓛) (a : BoolCube 𝓛.T × Fin 𝓛.field65) : Term (𝓛.l + 1) :=
  fun j => δ (𝓛.ε ((𝓛.ε.symm a.1).1, j)) ((𝓛.ε.symm a.1).2, a.2)

lemma eq_gt_symmOne_one (δ : boolCubeImpBoolCube 𝓛) (xl f3 : 𝓛.boolCubeImpFinAdd) : (fun a => 𝓛.symmOneSymmOneDef (eq28 δ xl f3) (a.1, .inr a.2)) = fn129 δ := rfl

lemma eq_zero119 (δ : boolCubeImpBoolCube 𝓛) (xl f3 : 𝓛.boolCubeImpFinAdd) (s : F) : 𝓛.fn230 s (eq28 δ xl f3) = if s = 0 then xl else f3 := by
  funext g p
  simp [Struct67.fn230, Struct67.symmOneSymmOneDef, eq28]

def BoolCubeAddOne (x : BoolCube 𝓛.T → 𝓛.fn3 → F) : Prop :=
  ∀ g (p : BoolCube (𝓛.l + 1) × 𝓛.finAddOneFinAbbrev), x g (p.1, .inl p.2) = x (g + 𝓛.ε (0, Pi.single 0 1)) (p.1, .inl p.2)

lemma boolCube_iff_eq (δ : boolCubeImpBoolCube 𝓛) (xl f3 : 𝓛.boolCubeImpFinAdd) : BoolCubeAddOne (eq28 δ xl f3) ↔ xl = f3 := by
  have ht : ∀ j : BoolCube (𝓛.l + 1), Fin.tail (j + Pi.single 0 1 : BoolCube (𝓛.l + 1)) = Fin.tail j := fun j =>
    funext fun k => by simp [Fin.tail]
  refine ⟨fun H => funext₂ fun g p => ?_, ?_⟩
  · have := H (𝓛.ε ((𝓛.ε.symm g).1, Fin.cons 0 p.2)) ((𝓛.ε.symm g).2, p.1)
    simpa [eq28, ht] using this
  · rintro rfl g p
    simp [eq28, ht]

lemma eq_gt_indic_boolCube : @field30 Val.fn283 _ _ (card 𝓛.fn3) fun x : BoolCube 𝓛.T → 𝓛.fn3 → F => indic (BoolCubeAddOne x) := by
  let _ := Val.fn283
  refine field182 (field_eq_gt_prod (card_mul_eq_gt fun p : BoolCube (𝓛.l + 1) × 𝓛.finAddOneFinAbbrev =>
    one_eq_gt_indic (Unary.aux45 (0, (p.1, .inl p.2))) (Unary.aux45 (𝓛.ε (0, Pi.single 0 1), (p.1, .inl p.2)))
      (Unary.aux45 (0, (p.1, .inl p.2))) fun a b _ => a = b)) ?_ fun x => ?_
  · rw [mul_one]
    exact Fintype.card_le_of_injective (fun p => (p.1, .inl p.2)) fun p q e => by
      simpa [Prod.ext_iff] using e
  · simp only [prod_indic_eq_indic, add_zero, BoolCubeAddOne]

lemma field_add_eq_gt_pow_mul_pow {T s h₀ : ℕ} {ι : Type} {Θ : (BoolCube T → ι → F) → GroupRing} (H : @field30 Val.fn283 _ _ s Θ) :
    @field30 Val.fn283 _ _ (h₀ + s) fun x => 2 ^ (h₀ * 2 ^ T) * Θ x := by
  let _ := Val.fn283
  refine field182 (eq_gt_elim_of_field_card (B := Fin h₀) (field_eq_gt_eq_gt (f := fun x i => x (.inl i)) H fun _ => Unary.aux45 _)) (by simp)
    fun x => ?_
  simp [pow_mul]

lemma and_of_exists2 {I : Type} {s α h₀ y : ℕ} {Ψ : I → (BoolCube 𝓛.T → 𝓛.fn3 → F) → ℤ}
    (H : @ExistsFintypeBoolCube Val.fn283 _ _ _ s α fun i x => (Ψ i x : GroupRing)) (hα : α ≤ 2 ^ (𝓛.l + 1) * 𝓛.field65)
    (hy : 10 * (h₀ + card 𝓛.fn3 + s) + 𝓛.T + 1 ≤ y) :
    ∃ U : (BoolCube 𝓛.T → 𝓛.fn3 → F) → GroupRing, @field30 Val.fn283 _ _ y U ∧ ∀ i, ∃ δ : boolCubeImpBoolCube 𝓛, ∀ xl f3, U (eq28 δ xl f3) =
      ((2 ^ (h₀ * 2 ^ 𝓛.T) * indic (xl = f3) + Ψ i (eq28 δ xl f3) : ℤ) : GroupRing) := by
  let _ := Val.fn283
  obtain ⟨D, _, Θ, d, hD, hΘ, hd⟩ := H
  obtain ⟨em⟩ := Function.Embedding.nonempty_of_card_le (α := D) (β := BoolCube (𝓛.l + 1) × Fin 𝓛.field65)
    (by simpa using hD.trans hα)
  have x2 := field_eq_gt_eq_gt (f := fun x : 𝓛.fn3 → F => Sum.elim (fun a => x ((em a).1, .inr (em a).2)) x) hΘ
    (by rintro (_ | _) <;> exact Unary.aux45 _)
  refine ⟨_, field182 (field_mul_add_one (field_add_eq_gt_pow_mul_pow (h₀ := h₀) eq_gt_indic_boolCube) x2) hy fun _ => rfl,
    fun i => ⟨fun g => Function.extend em (d i g) 0, fun xl f3 => ?_⟩⟩
  have e : ∀ g a, eq28 (fun g => Function.extend em (d i g) 0) xl f3 g ((em a).1, .inr (em a).2) = d i g a :=
    fun g a => em.injective.extend_apply ..
  simp only [e, hd, boolCube_iff_eq]
  by_cases q : xl = f3 <;> simp [q]

end
end CoreLib.Counting.NSBoolCubeAdd
