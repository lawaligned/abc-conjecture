module

public import Arithmetic.CoreLib.ModP.MulAddModP
public import Arithmetic.CoreLib.ProjLine.AntiAntitoneEqGtStep
import Arithmetic.CoreLib.ModP.AntiAntitoneMapEnd

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace CoreLib.ModP
open MetricCone Convexity ProjLine Matrix
variable {K : Type} [Field K] [Infinite K] {M : FinSystem.{0} K}

omit [Infinite K] in
theorem pred_of_exists_impIdem (G : ImpIdemMulEqNe M) (P : ℤ → M.Sub Unit) (anti : Antitone P) (c₁ : ∀ i, IsCompl (P i) (G.ltLt i))
    (c₂ : ∀ i, IsCompl (P i) (G.iSupGeDef (-i)))
    (k₁ : ∀ (n : ℕ) j, (P j).mapEnd (G.aux43 (mulAddModP K (-1) 0 n)) ≤ P (j - n))
    (k₂ : ∀ (n : ℕ) j, (P j).mapEnd (G.aux43 (mulAddModP K 1 1 n)) ≤ P (j - n)) :
    ∃ S : ImpIdem M, S.toImpIdemMulEqNe = G ∧ (∀ i, (G.iSupGeDef i).mapEnd (S.u 1) = P i) ∧
      ∀ T, (∀ i, Stab (G.π i) T) → (∀ i, Pred54 (P i) (G.ltLt i) T) → (∀ i, Pred54 (P i) (G.iSupGeDef (-i)) T) →
        S.Pred T := by
  obtain ⟨U, u, hu⟩ := NSAntiAntitoneMap.zero13 G anti c₁ k₁
  obtain ⟨V, v, fn94⟩ := NSAntiAntitoneMap.zero13 G.oneOneSubOne anti (fun i => NSAntiAntitoneMap.ltLt_eq_iSup_sub G i ▸ c₂ i) fun n j => by
    have : (fun i => mulAddModP K (-1) 0 n (-i - 1)) = mulAddModP K 1 1 n := funext fun i => by
      simp only [mulAddModP]
      congr 2
      ring
    rw [NSAntiAntitoneMap.aux_eq_aux_eq_gt_sub_one, this]
    exact k₂ n j
  have top : ∀ i (l : ℕ), G.oneOneSubOne.π (-(i + l) - 1 + l) = G.π i := fun i l => congrArg G.π (by ring)
  refine ⟨⟨G, U, V, u, v, hu.zero, fn94.zero, hu.deg, fun i l => ?_, hu.low, hu.up, fun β i l => ?_, fun β i j hij => ?_,
    hu.add, fn94.add, fun i => ?_⟩, rfl, hu.flag, fun T hT h₁ h₂ => ⟨hT, fun l => ⟨hu.fn26 T hT h₁ l, ?_⟩⟩⟩
  · simpa only [top, NSAntiAntitoneMap.sub_one_eq] using fn94.deg (-(i + l) - 1) l
  · simpa only [top, NSAntiAntitoneMap.sub_one_eq] using fn94.low β (-(i + l) - 1) l
  · simpa only [NSAntiAntitoneMap.sub_one_eq] using fn94.up β (-i - 1) (-j - 1) (by omega)
  · rw [hu.flag, ← G.iSup_eq_ltLt_sub, fn94.flag]
  · exact fn94.fn26 T (fun i => hT _) (fun i => NSAntiAntitoneMap.ltLt_eq_iSup_sub G i ▸ h₂ i) l
end CoreLib.ModP
