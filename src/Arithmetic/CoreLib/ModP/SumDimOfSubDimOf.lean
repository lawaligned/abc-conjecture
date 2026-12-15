module

public import Arithmetic.CoreLib.ProjLine.IInfPullbackSelMat

@[expose] public section

open Polynomial
open scoped BigOperators
noncomputable section
namespace CoreLib.ModP
namespace NSDef2
open MetricCone Convexity ProjLine LatticeSystem.Sub FinSystem
variable {K : Type} [Field K] {M : FinSystem.{0} K} {ι κ ι' κ' : Type} [Fintype ι] [Fintype κ] [Fintype ι'] [Fintype κ']

def dimOfSubDimOf (A : M.Sub ι) : ℝ := dimOf (⊤ : M.Sub ι) - dimOf A

theorem dimOf_le_dimOf3 {A B : M.Sub ι} (h : A ≤ B) : dimOfSubDimOf B ≤ dimOfSubDimOf A := sub_le_sub_left (strictMono_dimOf_sub_imp.monotone h) _

theorem dimOf_eq_pullback_eq (t : Matrix κ ι K) (B : M.Sub κ) :
    dimOfSubDimOf (M := M) (B.pullback t) = dimOfSubDimOf B - dimOfSubDimOf (M := M) (map t ⊤ ⊔ B) := by
  have h₁ := dimOf_eq_dimOf_map t (⊤ : M.Sub ι)
  have h₂ := dimOf_eq_dimOf_map (M := M) t (B.pullback t)
  have h₃ := dimOf_add_dimOf_eq_dimOf_add_dimOf (M := M) (map t ⊤) B
  rw [top_inf_eq] at h₁
  rw [pullback_map_eq, inf_eq_right.2 (aux293 t bot_le)] at h₂
  simp only [dimOfSubDimOf]
  linarith

theorem dimOf_sub_dimOf_eq_pullback_le_dimOf {t : Matrix κ ι K} {t' : Matrix κ' ι' K} {J : Matrix κ' κ K} {B : M.Sub κ} {B' : M.Sub κ'}
    (field49 : map J (⊤ : M.Sub κ) = ⊤) (ht : map J (map t (⊤ : M.Sub ι)) ≤ map t' ⊤) (hB : B.map J ≤ B') :
    dimOfSubDimOf B' - dimOfSubDimOf (M := M) (B'.pullback t') ≤ dimOfSubDimOf B - dimOfSubDimOf (M := M) (B.pullback t) := by
  have h₁ := dimOf_eq_pullback_eq (M := M) J (map t' ⊤ ⊔ B')
  have h₂ : dimOfSubDimOf (M := M) (pullback J (map t' ⊤ ⊔ B')) ≤ dimOfSubDimOf (M := M) (map t ⊤ ⊔ B) :=
    dimOf_le_dimOf3 (map_le_iff_le_pullback.1 (by rw [LatticeSystem.Sub.map3]; exact sup_le_sup ht hB))
  rw [field49, top_sup_eq, dimOfSubDimOf.eq_1 ⊤, sub_self, sub_zero] at h₁
  rw [dimOf_eq_pullback_eq, dimOf_eq_pullback_eq t]
  linarith

section Blocks
variable {J : Type} [Fintype J] {τ : J → Type} [∀ j, Fintype (τ j)] {f : ∀ j, τ j → ι}

theorem dimOf_iInf_eq_sum_dimOf (hf : Function.Bijective fun p : Σ j, τ j => f p.1 p.2) (A : ∀ j, M.Sub (τ j)) :
    dimOfSubDimOf (NSDegNatDegree.iInfPullbackSelMat f A) = ∑ j, dimOfSubDimOf (A j) := by
  have top : NSDegNatDegree.iInfPullbackSelMat f (fun j => (⊤ : M.Sub (τ j))) = ⊤ :=
    top_unique fun _ _ => (NSDegNatDegree.mem_iInf_one_iff_comp_mem_one f).2 fun _ => mem_top_sub_one _
  simp only [dimOfSubDimOf, Finset.sum_sub_distrib]
  rw [← top, NSDegNatDegree.dimOf_iInf_eq_sum hf, NSDegNatDegree.dimOf_iInf_eq_sum hf]

theorem dimOf_eq_piProd_eq_sum_dimOf (A : J → M.Sub ι) : dimOfSubDimOf (M := M) (LatticeSystem.Sub.piProd A) = ∑ j, dimOfSubDimOf (A j) := by
  have e : LatticeSystem.Sub.piProd A = NSDegNatDegree.iInfPullbackSelMat (fun j i => (i, j)) A :=
    eq213 fun _ => mem_piProd_one_iff_eq_gt.trans (NSDegNatDegree.mem_iInf_one_iff_comp_mem_one _).symm
  rw [e]
  exact dimOf_iInf_eq_sum_dimOf ((Equiv.sigmaEquivProd J ι).trans (Equiv.prodComm J ι)).bijective A
end Blocks

theorem sum_dimOf_sub_dimOf {L X V τ : Type} [Fintype L] [Fintype X] [Fintype V] [Fintype τ] [DecidableEq X] [DecidableEq τ]
    (E : L → M.Sub ι) (ℓ : X → V → L) (hℓ : ∀ x, Function.Injective (ℓ x)) (J : X → Matrix τ ι K)
    (S : X → Matrix ι τ K) (hS : ∀ x y, J x * S y = if x = y then 1 else 0) (B : X → V → M.Sub τ)
    (hB : ∀ x v, (E (ℓ x v)).map (J x) ≤ B x v) :
    ∑ x, (∑ v, dimOfSubDimOf (B x v) - dimOfSubDimOf (⨅ v, B x v)) ≤ ∑ l, dimOfSubDimOf (E l) - dimOfSubDimOf (⨅ l, E l) := by
  classical
  let 𝒥 : Matrix (τ × X × V) (ι × L) K := .of fun k m => if m.2 = ℓ k.2.1 k.2.2 then J k.2.1 k.1 m.1 else 0
  have h6 (F : ι × L → M.W) (φ : X × V) :
      (fun j => actOn M.W 𝒥 F (j, φ)) = actOn M.W (J φ.1) fun i => F (i, ℓ φ.1 φ.2) := by
    funext j
    simp [𝒥, actOn_eq_sum_smul, Fintype.sum_prod_type]
  have key := dimOf_sub_dimOf_eq_pullback_le_dimOf (M := M) (t := selMat K (Prod.fst : ι × L → ι))
    (t' := selMat K fun k : τ × X × V => (k.1, k.2.1)) (J := 𝒥) (B := LatticeSystem.Sub.piProd E)
    (B' := LatticeSystem.Sub.piProd fun φ : X × V => B φ.1 φ.2) ?_ ?_ ?_
  · have e : pullback (selMat K (Prod.fst : ι × L → ι)) (LatticeSystem.Sub.piProd E) = (⨅ l, E l : M.Sub ι) :=
      eq213 fun F => mem_pullback_selMat_one.trans (mem_piProd_one_iff_eq_gt.trans (NSDegNatDegree.mem_iInf_one_iff_mem_one (x := F)).symm)
    have e' : pullback (selMat K fun k : τ × X × V => (k.1, k.2.1)) (LatticeSystem.Sub.piProd fun φ : X × V => B φ.1 φ.2) =
        LatticeSystem.Sub.piProd fun x => (⨅ v, B x v : M.Sub τ) := eq213 fun _ => by
      simp only [mem_pullback_selMat_one, mem_piProd_one_iff_eq_gt, NSDegNatDegree.mem_iInf_one_iff_mem_one, Prod.forall]
      rfl
    rwa [e, e', dimOf_eq_piProd_eq_sum_dimOf, dimOf_eq_piProd_eq_sum_dimOf, dimOf_eq_piProd_eq_sum_dimOf, Fintype.sum_prod_type, ← Finset.sum_sub_distrib] at key
  · refine top_sub_map_eq (s := .of fun m k => if m.2 = ℓ k.2.1 k.2.2 then S k.2.1 m.1 k.1 else 0) ?_
    ext ⟨j, x, v⟩ ⟨j', x', v'⟩
    have h := congrFun (congrFun (hS x x') j) j'
    rw [Matrix.mul_apply] at h
    simp only [𝒥, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.of_apply, ite_mul, zero_mul, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true, mul_ite, mul_zero, Finset.sum_ite_irrel, Finset.sum_const_zero, h]
    by_cases hx : x = x'
    · subst hx
      simp [(hℓ x).eq_iff, Matrix.one_apply, and_comm, ite_and, @eq_comm _ v']
    · simp [hx]
  · rintro _ ⟨_, ⟨F, -, rfl⟩, rfl⟩
    refine mem_map_selMat_one.2 ⟨fun k => actOn M.W (J k.2) F k.1, mem_top_sub_one _, funext fun k => ?_⟩
    rw [actOn_selMat_eq_comp]
    exact (congrFun (h6 (F ∘ Prod.fst) k.2) k.1).symm
  · rintro _ ⟨F, hF, rfl⟩
    exact mem_piProd_one_iff_eq_gt.2 fun φ => h6 F φ ▸ hB φ.1 φ.2 ⟨_, mem_piProd_one_iff_eq_gt.1 hF _, rfl⟩

end NSDef2
end CoreLib.ModP
