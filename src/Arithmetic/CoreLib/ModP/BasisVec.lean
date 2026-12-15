module

public import Arithmetic.CoreLib.ModP.NrmEqGtPowLeMulCardMul
public import Arithmetic.CoreLib.ModP.FinSystemZeroFbar

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace CoreLib.ModP
open MetricCone Convexity
variable {p : ℕ} [Fact p.Prime] {W : ModPSystem p} {j : ℕ}

def evens : ℕ ↪ ℕ := ⟨fun l => 2 * l, fun _ _ h => by simpa using h⟩
def eqGtMul : ℕ ↪ ℕ := ⟨fun l => 2 * l + 1, fun _ _ h => by simpa using h⟩
abbrev VecPow (p j : ℕ) : Type := ℕ →₀ ZMod (p ^ (j + 1))
abbrev fn85 (p j : ℕ) := carrierEqAbsAtTopSingle (ZMod (p ^ (j + 1)))
abbrev linFormEvensAbbrev (a : VecPow p j) : Omega → ZMod (p ^ (j + 1)) := linForm _ evens a
abbrev basisVec (l : ℕ) : VecPow p j := Finsupp.single l 1
abbrev absEqGt (g : fn85 p j) (l : ℕ) : VecPow p j := g.1 (basisVec l)
def coordIdxPowAdd (ι : ℕ ↪ ℕ) (g : fn85 p j) (l : ℕ) : Struct4 := ⟨fn258 _ ι g, {coordIdx (p ^ (j + 1)) (ι l)}⟩
def fn151 (W : ModPSystem p) (ι : ℕ ↪ ℕ) (g : fn85 p j) (β : ℕ →₀ ℝ) : W.M.F :=
  bigSum β.support fun l => fn162 ((coordIdxPowAdd ι g l).top W) ((coordIdxPowAdd ι g l).sub6 W) (β l)
def bigSumEqGt (G : OmegaImpZMod W j) (g : fn85 p j) (s : Finset ℕ) : W.M.F := bigSum s fun l => G.up (j + 1) (linFormEvensAbbrev (absEqGt g l))
def one8 (G : OmegaImpZMod W j) (d : ℕ) : W.M.F := bigSumEqGt G 1 (Finset.range d)
def Struct5 (p j d : ℕ) (σ : Ren) : Prop :=
  Renaming σ.1 (rangeImageEq (p ^ (j + 1)) evens d ∪ rangeImageEq (p ^ (j + 1)) eqGtMul d) ∧ ∀ l < d,
    permute σ (coordOf (p ^ (j + 1)) (evens l)) = (fun ω => coordOf (p ^ (j + 1)) (evens l) ω + coordOf (p ^ (j + 1)) (eqGtMul l) ω) ∧
    permute σ (coordOf (p ^ (j + 1)) (eqGtMul l)) = coordOf (p ^ (j + 1)) (eqGtMul l)
def ExistsSupportedInAnd (p j : ℕ) (u : W.M.F) : Prop := ∃ I, SupportedIn I u ∧ ∀ l, coordIdx (p ^ (j + 1)) (eqGtMul l) ∉ I
def ExistsSupportedInAndCoordIdxPow (p j : ℕ) (u : W.M.F) : Prop := ∃ I, SupportedIn I u ∧ ∀ l, coordIdx (p ^ (j + 1)) l ∉ I
def ExistsFinsetCoordIdxDependsOnSet (p j : ℕ) {Δ : Type} (Z : Omega → Δ) : Prop :=
  ∃ I : Finset CoordIdx, DependsOn Z (I : Set CoordIdx) ∧ ∀ l, coordIdx (p ^ (j + 1)) l ∉ I
def ExistsSupportedAndPred (d : ℕ) (g : fn85 p j) (β : ℕ →₀ ℝ) (u : W.M.F) : Prop :=
  ExistsSupportedInAnd p j u ∧ RFiltration.Pred64 ((Struct4.oneEq (rangeImageEq (p ^ (j + 1)) evens d)).top W) (leSubTopDef W (rangeImageEq (p ^ (j + 1)) evens d)) u ∧
    ∀ σ, Struct5 p j d σ → σ • (u ⊞₂ fn151 W eqGtMul g β) = u ⊞₂ fn151 W eqGtMul g β
def AtTopAndInner_ (G : OmegaImpZMod W j) (g : fn85 p j) (β : ℕ →₀ ℝ) (u : W.M.F) : Prop :=
  ∀ᶠ d in atTop, ExistsSupportedAndPred d g β u ∧ inner_ (one8 G d) u = inner_ (one8 G d) (fn151 W evens g β)
def closureAbsExistsTheoremModPSystem (G : OmegaImpZMod W j) (g : fn85 p j) : Set W.M.F := closure {u | ∃ β, AtTopAndInner_ G g β u}
theorem unit_eq_evens_smul (W : ModPSystem p) (j : ℕ) : ∃ a : SysAction (fn85 p j) W.M, ∀ g y, a.unit2 g y = fn258 _ evens g • y :=
  ⟨SysAction.comp ⟨W.act, W.fintypeSubDimOf⟩ (fn258 _ evens), fun _ _ => rfl⟩
def theoremUnitEq (W : ModPSystem p) (j : ℕ) : SysAction (fn85 p j) W.M := (unit_eq_evens_smul W j).choose
theorem theoremUnit_unit_eq_evens (g : fn85 p j) (y : W.M.F) : (theoremUnitEq W j).unit2 g y = fn258 _ evens g • y := (unit_eq_evens_smul W j).choose_spec g y

end CoreLib.ModP
