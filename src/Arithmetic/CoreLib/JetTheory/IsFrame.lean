module

public import Arithmetic.CoreLib.ConvexityImports
import Arithmetic.CoreLib.LatticeSystem.EqOneZeroTheoremCommRing

@[expose] public section

open scoped BigOperators
noncomputable section
namespace CoreLib.JetTheory.TransferProp.NSIsFrame
open FinSystem LatticeSystem Matrix

variable {K : Type} [Field K] {ι : Type} [Fintype ι]

structure IsFrame (b : Submodule K (ι → K)) {r : ℕ} (t : Matrix ι (Fin r) K) (s : Matrix (Fin r) ι K) : Prop where
  left_inv : s * t = 1
  eqGtMem : ∀ j, (fun i => t i j) ∈ b
  fix : ∀ v ∈ b, t *ᵥ s *ᵥ v = v

theorem isFrame (b : Submodule K (ι → K)) :
    ∃ (t : Matrix ι (Fin (Module.finrank K b)) K) (s : Matrix (Fin (Module.finrank K b)) ι K), IsFrame b t s := by
  classical
  let e := (Module.finBasis K b).equivFun.symm
  let T : (Fin (Module.finrank K b) → K) →ₗ[K] (ι → K) := b.subtype ∘ₗ e.toLinearMap
  obtain ⟨S, hS⟩ := T.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.2 (b.subtype_injective.comp e.injective))
  refine ⟨LinearMap.toMatrix' T, LinearMap.toMatrix' S, ?_, fun j => ?_, fun v fn94 => ?_⟩
  · rw [← LinearMap.toMatrix'_comp, hS, LinearMap.toMatrix'_id]
  · exact (e (Pi.single j 1)).2
  · obtain ⟨c, rfl⟩ : ∃ c, T c = v := ⟨e.symm ⟨v, fn94⟩, congrArg Subtype.val (e.apply_symm_apply _)⟩
    rw [LinearMap.toMatrix'_mulVec, LinearMap.toMatrix'_mulVec, ← LinearMap.comp_apply S, hS, LinearMap.id_apply]

section SysAction
variable {W : Type} [AddCommGroup W] [Module K W] {κ : Type}

theorem actOn_eq_gt_smul (t : Matrix κ ι K) (v : ι → K) (w : W) : actOn W t (fun i => v i • w) = fun k => (t *ᵥ v) k • w := by
  funext k
  simp [actOn_eq_sum_smul, mulVec, dotProduct, Finset.sum_smul, mul_smul]

theorem actOn_eq_sum_eq (t : Matrix κ ι K) (y : ι → W) : actOn W t y = ∑ j, fun k => t k j • y j := by
  funext k
  simp [actOn_eq_sum_smul]

theorem eq_gt_actOn_eq (l : Module.Dual K W) (t : Matrix κ ι K) (x : ι → W) :
    (fun k => l (actOn W t x k)) = t *ᵥ fun i => l (x i) := by
  funext k
  simp [actOn_eq_sum_smul, mulVec, dotProduct]
end SysAction

variable {M : FinSystem.{0} K} {b : Submodule K (ι → K)} {r : ℕ} {t : Matrix ι (Fin r) K} {s : Matrix (Fin r) ι K}

abbrev spanAbsExists2 (b : Submodule K (ι → K)) (U : M.Sub Unit) : Submodule K (ι → M.toLatticeSystem.W) :=
  Submodule.span K {x | ∃ v ∈ b, ∃ w : M.toLatticeSystem.W, (fun _ : Unit => w) ∈ U.1 ∧ x = fun i => v i • w}

theorem eq_gt_smul_mem {κ : Type} [Fintype κ] {U : M.Sub Unit} (v : κ → K) {w : M.toLatticeSystem.W}
    (hw : (fun _ : Unit => w) ∈ U.1) : (fun i => v i • w) ∈ (U.pow κ).1 :=
  Sub.mem_one_iff_eq_gt_mem.2 fun i => U.1.smul_mem (v i) hw

theorem IsFrame.pow_fin_map_one (h : IsFrame b t s) (U : M.Sub Unit) : ((U.pow (Fin r)).map t).1 = spanAbsExists2 b U := by
  refine le_antisymm ?_ (Submodule.span_le.2 ?_)
  · rintro _ ⟨y, hy, rfl⟩
    rw [actOn_eq_sum_eq]
    exact Submodule.sum_mem _ fun j _ => Submodule.subset_span ⟨_, h.eqGtMem j, y j, Sub.mem_one_iff_eq_gt_mem.1 hy j, rfl⟩
  · rintro _ ⟨v, fn94, w, hw, rfl⟩
    exact ⟨_, eq_gt_smul_mem (s *ᵥ v) hw, by rw [actOn_eq_gt_smul, h.fix v fn94]⟩

theorem IsFrame.dimOf_pow_fin_map (h : IsFrame b t s) (U : M.Sub Unit) : dimOf ((U.pow (Fin r)).map t : M.Sub ι) = r * dimOf U := by
  have ker : (Sub.pullback t ⊥ : M.Sub (Fin r)) = ⊥ := bot_unique fun y hy => by
    have e : actOn M.toLatticeSystem.W t y = 0 := hy
    have := congrArg (actOn M.toLatticeSystem.W s) e
    rwa [actOn_eq_actOn_mul, h.left_inv, actOn_one_matrix_eq2, map_zero] at this
  have := dimOf_eq_dimOf_map t (U.pow (Fin r))
  rw [ker, inf_bot_eq, dimOf_bot_sub_eq, add_zero, dimOf_eq_pow_eq_card_mul_dimOf, Fintype.card_fin] at this
  exact this.symm

theorem mem_spanAbs_iff_mem {U : M.Sub Unit} {x : ι → M.toLatticeSystem.W} :
    x ∈ spanAbsExists2 b U ↔ x ∈ (U.pow ι).1 ∧ ∀ l : Module.Dual K M.toLatticeSystem.W, (fun i => l (x i)) ∈ b := by
  obtain ⟨t, s, h⟩ := isFrame b
  rw [← h.pow_fin_map_one]
  constructor
  · rintro ⟨y, hy, rfl⟩
    refine ⟨Sub.pow_map_le_pow t U ⟨y, hy, rfl⟩, fun l => ?_⟩
    have e : (t *ᵥ fun j => l (y j)) = ∑ j, l (y j) • fun i => t i j := by
      funext i
      simp [mulVec, dotProduct, mul_comm]
    rw [eq_gt_actOn_eq, e]
    exact b.sum_mem fun j _ => b.smul_mem _ (h.eqGtMem j)
  · rintro ⟨hx, hl⟩
    refine ⟨actOn _ s x, Sub.pow_map_le_pow s U ⟨x, hx, rfl⟩, funext fun i => ?_⟩
    refine Module.eval_apply_injective K (LinearMap.ext fun l => ?_)
    have e := eq_gt_actOn_eq l t (actOn _ s x)
    rw [eq_gt_actOn_eq l s, h.fix _ (hl l)] at e
    exact congrFun e i

end CoreLib.JetTheory.TransferProp.NSIsFrame
