module

public import Arithmetic.CoreLib.ProjLine.MapTruncEq
public import Arithmetic.CoreLib.ProjLine.DimOfEqDimOf

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace CoreLib
open MetricCone Convexity
namespace ProjLine
variable {K : Type} [Field K] {M : FinSystem.{0} K}

def finEqGtAuxDef (z : M.F) (q : ℕ) : RFiltration (M.Sub (Fin q)) := theoremImpStep fun i : Fin q => z.aux30 (i : ℕ)
def boxProdFinMulEqGt (z : M.F) (R : ℕ) : M.Sub (Fin (2 * R)) := boxProd fun i : Fin (2 * R) => z.step (R - i)

namespace SatIsSaturatedNamespace
variable (𝔟 : SatIsSaturatedNamespace M)
def sub3 (g : Matrix (Fin 2) (Fin 2) K) (z : M.F) (R : ℕ) : ℝ :=
  FinSystem.dimOf (M := M) (𝔟.fn125 g (2 * R) ⊓ boxProdFinMulEqGt z R) - R * 𝔟.fn262
def eqEq3 (g : Matrix (Fin 2) (Fin 2) K) (z : M.F) : ℝ := limUnder atTop fun q : ℕ =>
  (inner_ (finEqGtAuxDef z q) (RFiltration.indic (𝔟.fn125 g q)) - inner_ (finEqGtAuxDef (0 : M.F) q) (RFiltration.indic (𝔟.fn125 g q))) / q
def fn237 (g : Matrix (Fin 2) (Fin 2) K) (z : M.F) (R j : ℕ) : M.Sub Unit :=
  (𝔟.fn125 g (2 * R + 1) ⊓ boxProd fun i : Fin (2 * R + 1) =>
    z.step (R - i + if (i : ℕ) < j then 1 else 0)).map (coordOf K _ j) ⊔ z.step (R - j + 1)
end SatIsSaturatedNamespace

def SatIsSaturatedNamespace.fn275 (𝔟 : SatIsSaturatedNamespace M) (g : Matrix (Fin 2) (Fin 2) K) (c : OppositePair M) : M.Sub Unit :=
  ⨆ j : Fin (2 * c.R + 1), 𝔟.fn237 g c.z c.R j ⊓ c.z'.step (j - c.R)

structure Struct21 (M : FinSystem.{0} K) where
  step : ℝ → SatIsSaturatedNamespace M
  fin : (Set.range step).Finite
  deg : ∀ a, (step a).BddAboveRangeEq
  anti : Antitone step
  left : ∀ a, ∃ ε > 0, ∀ s ∈ Set.Ioc (a - ε) a, step s = step a
  low : ∃ a, step a = SatIsSaturatedNamespace.const ⊤
  high : ∃ a, step a = SatIsSaturatedNamespace.const ⊥

namespace Struct21
variable (c c' : Struct21 M)
theorem antiAntitone_eq_gt_step2 {L : Type*} [ValLattice L] (f : SatIsSaturatedNamespace M → L) (hf : Monotone f) (ht : f (SatIsSaturatedNamespace.const ⊤) = ⊤)
    (hb : f (SatIsSaturatedNamespace.const ⊥) = ⊥) : AntiAntitoneStep fun a => f (c.step a) := by
  refine AntiAntitoneStep.aux166 (fun a b h => hf (c.anti h)) (fun a => ?_) ?_ ?_
  · obtain ⟨ε, hε, h⟩ := c.left a
    exact ⟨ε, hε, fun s hs => by rw [h s hs]⟩
  · obtain ⟨a, h⟩ := c.low; exact ⟨a, by rw [h, ht]⟩
  · obtain ⟨a, h⟩ := c.high; exact ⟨a, by rw [h, hb]⟩
theorem antiAntitone_eq_gt3 (p : K × K) : AntiAntitoneStep fun a => (c.step a).eq20 p :=
  c.antiAntitone_eq_gt_step2 (·.eq20 p) (fun _ _ h => SatIsSaturatedNamespace.le244 h p) (SatIsSaturatedNamespace.const_eq _ p) (SatIsSaturatedNamespace.const_eq _ p)
def eq20 (p : K × K) : M.F := (c.antiAntitone_eq_gt3 p).unit2
theorem antiAntitone_eq_gt_step8 (g : Matrix (Fin 2) (Fin 2) K) (hg : g.det ≠ 0) (q : ℕ) : AntiAntitoneStep fun a => (c.step a).fn125 g q :=
  c.antiAntitone_eq_gt_step2 (·.fn125 g q) (fun _ _ h => SatIsSaturatedNamespace.le239 h g q) ((SatIsSaturatedNamespace.const_eq_boxProd_eq_gt _ hg q).trans boxProd_eq_gt_top)
    ((SatIsSaturatedNamespace.const_eq_boxProd_eq_gt _ hg q).trans boxProd_eq_gt_bot_sub_unit_eq)
def fn125 (g : Matrix (Fin 2) (Fin 2) K) (hg : g.det ≠ 0) (q : ℕ) : RFiltration (M.Sub (Fin q)) := (c.antiAntitone_eq_gt_step8 g hg q).unit2
def fn179 : ℝ := ∫ a, (c.step a).fn179
def limUnderCofiniteEq : ℝ := limUnder cofinite fun s : K => inner_ (c.eq20 (s, 1)) (c'.eq20 (s, 1))
def sqrtAddSub : ℝ := √(c.limUnderCofiniteEq c + c'.limUnderCofiniteEq c' - 2 * c.limUnderCofiniteEq c')
def sub3 (g : Matrix (Fin 2) (Fin 2) K) (z : M.F) (R : ℕ) : ℝ :=
  ∫ a, ((c.step a).sub3 g z R - if a < 0 then z.average else 0)
def eqEq3 (g : Matrix (Fin 2) (Fin 2) K) (z : M.F) : ℝ :=
  ∫ a, ((c.step a).eqEq3 g z - if a < 0 then z.average else 0)
end Struct21

end ProjLine
end CoreLib
