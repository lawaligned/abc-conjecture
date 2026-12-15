module

public import Arithmetic.CoreLib.Networks.HalfPerimeterEqMulRange
public import Arithmetic.CoreLib.Networks.ImpFintypeDecidableEq
import Arithmetic.CoreLib.Networks.EqUnivZero
import Arithmetic.CoreLib.Networks.EqGtPowerOfMemAndPowerOf

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace CoreLib.Networks
variable {B Z W V Z' W' V' A M P : Type} {X X' : V → Type}

namespace fn2

theorem powerOf_mul_eq_prod_of_exists_eq [Fintype B] [DecidableEq B] [Fintype Z] (T : fn2 B Z W V X) (m ν : ℕ)
    (u : Fin m → B → (Fin ν → Z) → Fin ν → W) (θ : Fin m → B → (Fin ν → Z) → ℚ)
    (hθ : ∀ s b z, θ s b z = 0 ∨ θ s b z = 1) :
    ∃ u' θ', (∀ b z, θ' b z = 0 ∨ θ' b z = 1) ∧ ∀ x : ∀ v, Fin (m * ν) → X v,
      (T.powerOf (m * ν)).fn39 u' θ' x =
        ∏ s, (T.powerOf ν).fn39 (u s) (θ s) fun v i => x v (finProdFinEquiv (s, i)) :=
  NSEq3.powerOf_mul_eq_prod_of_exists_eq T m ν u θ hθ

end fn2

def absEqVariable (node : A → B) (pos : A → Plane) (b : B) : Set Plane := pos '' {a | node a = b}

variable [Fintype B] [DecidableEq B] [Fintype Z] [Fintype W] [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)]
  [Fintype A] [DecidableEq A] [Fintype M] {G : ℝ}

namespace ImpFintypeDecidableEq
variable (ψ : ImpFintypeDecidableEq P B G)

theorem zero_le29 (T : fn2 B Z W V X) (y : V → P) : 0 ≤ ψ.val T y :=
  NSEq3.zero_le29 ψ T y
theorem pow (T : fn2 B Z W V X) (y : V → P) (n : ℕ) : ψ.val (T.powerOf n) y = n * ψ.val T y :=
  NSEq3.pow ψ T y n
theorem defTensor_le (T : fn2 B Z W V X) (y : V → P) (u : B → Z → W) (θ : B → Z → ℚ) :
    ψ.val (fn2.defTensorProdEq B (T.fn39 u θ)) y ≤ ψ.val T y :=
  NSEq3.defTensor_le ψ T y u θ
theorem aux404 (hG : 0 < G) : ∃ F : ImpZeroImp P, ψ.ImpFintypeDecidableEqFintypeImp F id id :=
  NSEq3.aux404 ψ hG
set_option linter.unusedVariables false in
theorem memAnd_elim_eq_add_sum_div_eq (hG : 0 < G) {T : fn2 B Z W V X} (h0 : T ≠ 0) (y : V → P) (node : A → B)
    (pos : A → P) (arg65 : B → Finset M) (hM : ∀ b, (arg65 b).Nonempty) :
    ψ.val (T.memAndInr node arg65) (Sum.elim y pos) =
      ψ.val T y + ∑ b, ψ.I b (fun a : {a // node a = b} => pos a) * Real.log (arg65 b).card :=
  NSEq3.memAnd_elim_eq_add_sum_div_eq ψ h0 y node pos arg65 hM
theorem comp_le {A' : Type} [Fintype A'] [DecidableEq A'] (b : B) (pos : A → P) (f : A' → A) :
    ψ.I b (pos ∘ f) ≤ ψ.I b pos :=
  NSEq3.comp_le ψ b pos f
theorem le166 {F : ImpZeroImp P} (hF : ψ.ImpFintypeDecidableEqFintypeImp F id id) (b : B) (pos : A → P) : F.g pos ≤ ψ.I b pos :=
  NSEq3.le166 ψ hF b pos
theorem option_eq_gt_elim_le_add_option (hG : 0 < G) {F : ImpZeroImp P} (hF : ψ.ImpFintypeDecidableEqFintypeImp F id id) [Nonempty A] (b : B) (pos : A → P) (q : P) :
    ψ.I b (fun o : Option A => o.elim q pos) ≤
      ψ.I b pos + (F.g (fun o : Option A => o.elim q pos) - F.g pos) :=
  NSEq3.option_eq_gt_elim_le_add_option ψ hG hF b pos q
set_option linter.unusedVariables false in
theorem le_add_sum (hG : 0 < G) {F : ImpZeroImp P} (hF : ψ.ImpFintypeDecidableEqFintypeImp F id id) (b : B) (pos pos' : A → P) :
    ψ.I b pos' ≤ ψ.I b pos + ∑ a, F.d (pos a) (pos' a) :=
  NSEq3.le_add_sum ψ hF b pos pos'

theorem aux363 {ι : Type} (hG : 0 < G) (𝒰 : Ultrafilter ι) (Ψ : ι → ImpFintypeDecidableEq P B G) : ∃ ψ : ImpFintypeDecidableEq P B G,
    ∀ {Z W V : Type} {X : V → Type} [Fintype Z] [Fintype W] [Fintype V] [DecidableEq V]
    [∀ v, Fintype (X v)] (T : fn2 B Z W V X)
      (y : V → P), Tendsto (fun i => (Ψ i).val T y) 𝒰 (𝓝 (ψ.val T y)) :=
  NSEq3.aux363 hG 𝒰 Ψ
end ImpFintypeDecidableEq

section ext
variable {Q P₀ : Type} (F : ImpZeroImp Q) (ι : P₀ → Q) (h6 : 0 < G)
  (hG : ∀ (V : Type) [Fintype V] [DecidableEq V] (y : V → P₀), F.g (ι ∘ y) ≤ G)
include h6 hG

theorem impFintype_and_le_and_div_eq_gt [Nonempty V] {T : fn2 B Z W V X} (h0 : T ≠ 0) (y : V → P₀) (node : A → B) (pos : A → P₀)
    (s : ℝ) (r : B → ℝ) (h : ∀ n : ℕ, FintypeImpFinsetImpMemAnd F (T.powerOf n) (ι ∘ y) node (ι ∘ pos) (n * s) r) :
    ∃ ψ : ImpFintypeDecidableEq P₀ B G, ψ.ImpFintypeDecidableEqFintypeImp F ι id ∧ ψ.val T y ≤ s ∧
      ∀ b, ψ.I b (fun a : {a // node a = b} => pos a) ≤ r b :=
  NSEq3.impFintype_and_le_and_div_eq_gt (F := F.pullback ι) h6 hG h0 y node pos s r fun n M _ arg65 u θ x2 =>
    (congrArg (fun y => F.val (defSumLogStruct _ y)) (Sum.comp_elim ..)).trans_le (h n M arg65 u θ x2)

theorem impFintype_inl_and_le {J : Type} [Fintype J] (p₀ : P₀) {T : fn2 B Z W V X} (h0 : T ≠ 0) (y : V → P₀ ⊕ J) (s : ℝ)
    (h : ∀ (n : ℕ) u θ φ, 0 < n → EqInrImp y φ → sumIsLeftImp y φ ((T.powerOf n).fn39 u θ) ≠ 0 →
      F.val (defSumLogStruct (sumIsLeftImp y φ ((T.powerOf n).fn39 u θ)) fun v => ι ((y v).elim id fun _ => p₀)) ≤ n * s) :
    ∃ ψ : ImpFintypeDecidableEq (P₀ ⊕ J) B G, ψ.ImpFintypeDecidableEqFintypeImp F ι Sum.inl ∧ ψ.val T y ≤ s :=
  NSEq3.impFintype_inl_and_le (F := F.pullback ι) h6 hG p₀ h0 y s h
end ext

end CoreLib.Networks
