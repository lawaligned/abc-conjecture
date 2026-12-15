module

public import Arithmetic.CoreLib.Networks.ExistsFintypeImpFintypeImp
public import Arithmetic.CoreLib.Networks.FintypeImp
import Arithmetic.CoreLib.Networks.EqOptionLogPlusOffPart

@[expose] public section

open Finset Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace CoreLib.Networks

theorem tendsto_eq_gt_eqGt_of_exists_fintypeImp (F : Flat) {q : ℕ} (n : ℕ → Fin q → ℕ) (e : Fin q → ℝ) (he : ∀ i, 0 < e i)
    (hn : ∀ i, Tendsto (fun j => Real.log (n j i) / 2 ^ j) atTop (𝓝 (e i))) :
    ∃ r : FintypeImpTagNamespace (EuclideanSpace ℝ (Fin q)) (EuclideanSpace ℝ (Fin q)), FintypeImpTagImpTag r ∧
      ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (b : κ → Tag (Fin q → ℝ)) (a : ι → Tag (Fin q → ℝ)) (m : Matrix κ ι ℚ),
        (∀ k i, 0 ≤ (b k).c i) → (∀ k i, 0 ≤ (a k).c i) →
        Tendsto (fun j => (eqGt20 1 (fun k => (eqOptionFin (n j) j (b k).c).up (-(b k).h))
          (fun i => (eqOptionFin (n j) j (a i).c).up (a i).h) m).ex F 1) hyperfilterDefFinsetBit
          (𝓝 (r.N (Tag.map (fun ξ => WithLp.toLp 2 fun i => ξ i * √(e i)) ∘ b)
            (Tag.map (fun ξ => WithLp.toLp 2 fun i => ξ i * √(e i)) ∘ a) m)) := by
  have hhy : (hyperfilterDefFinsetBit : Filter ℕ) ≤ atTop := Nat.hyperfilter_le_atTop
  have t3 : TendstoEqGt (hyperfilterDefFinsetBit : Filter ℕ) (NSEqImpEq.eqOptionLogPlusOffPart n e) := fun ξ => (NSEqImpEq.tendstoEq_atTop_eqOption n e ξ).mono_left hhy
  have x2 := fun ξ ζ => (NSEqImpEq.tendsto_eq_gt_paired F he hn ξ ζ).mono_left hhy
  obtain ⟨r, hr, hshift⟩ := fintypeImp_and_struct2 F hyperfilterDefFinsetBit one_pos (NSEqImpEq.eqOptionLogPlusOffPart n e) (NSEqImpEq.eqOptionLogPlusOffPart n e) t3 t3
    fun ξ ζ => ⟨_, (x2 ξ ζ).eventually_le_const (lt_add_one _)⟩
  refine ⟨r, ⟨hshift, fun b a m ξ field47 β β' θ hθ => ?_, fun b a m ζ ζ' β β' θ hθ => ?_,
    fun ξ ζ => tendsto_nhds_unique (hr.one_one F ξ ζ) (x2 ξ ζ)⟩,
    fun b a m hb ha => NSEqImpEq.tendsto_eq_gt_eqGt_one_eq_gt F he hn hhy hr b a m hb ha⟩
  · refine NSEqImpEq.le_pow_one_sub F n e hr m hθ (fun _ => NSEqImpEq.eqOne6 θ _) ?_
    rintro (_ | i)
    exacts [rfl, NSEqImpEq.eqOne6 θ _]
  · refine NSEqImpEq.le_pow_one_sub F n e hr m hθ ?_ fun _ => NSEqImpEq.eqOne6 θ _
    rintro (_ | k)
    exacts [rfl, NSEqImpEq.eqOne6 θ _]

end CoreLib.Networks
