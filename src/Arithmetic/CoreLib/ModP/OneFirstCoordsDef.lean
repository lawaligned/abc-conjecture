module

public import Arithmetic.CoreLib.ModP.DistUnitEqDist

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace CoreLib.ModP
open MetricCone Convexity
variable {p : ℕ} [Fact p.Prime] {W : ModPSystem p} {j : ℕ}

def bigSumRangeEqGtMem (G : OmegaImpZMod W j) (g : fn85 p j) (s : Finset ℕ) (d : ℕ) : W.M.F :=
  bigSum (Finset.range d) fun l => if l ∈ s then ofRVPDigitZero G (linFormEvensAbbrev (absEqGt g l)) else G.up (j + 1) (linFormEvensAbbrev (absEqGt g l))
def Pred15 (g : fn85 p j) (s : Finset ℕ) (d : ℕ) (finOptionFin : Submodule (ZMod p) (Vec p)) : Prop :=
  carrierEqAbsAtTopSingle.Within g d ∧ s ⊆ Finset.range d ∧ finOptionFin = Submodule.span (ZMod p) ((fun l => mapRangePDigitZero (absEqGt g l)) '' s)
open Classical in
def one9 (G : OmegaImpZMod W j) (finOptionFin : Submodule (ZMod p) (Vec p)) (d : ℕ) : W.M.F :=
  if h : ∃ logBoolDiv : fn85 p j × Finset ℕ, Pred15 logBoolDiv.1 logBoolDiv.2 d finOptionFin then bigSumRangeEqGtMem G h.choose.1 h.choose.2 d else 0
def firstCoords (p d : ℕ) [Fact p.Prime] : Submodule (ZMod p) (Vec p) := Finsupp.supported _ _ (Finset.range d : Set ℕ)
def oneFirstCoordsDef (G : OmegaImpZMod W j) (d : ℕ) : W.M.F := one9 G (firstCoords p d) d
def bigSumRangeEqGtDivZ (D : ImpGeZeroImpOmega W) (η l : ℝ) (g : fn85 p j) (d : ℕ) : W.M.F :=
  bigSum (Finset.range d) (fun i => divZCompDef D η l j (linFormEvensAbbrev (absEqGt g i))) ⊞₂ leSubTopDef W (rangeImageEq (p ^ (j + 1)) evens d)
def kerFirstCoordsDef (D : ImpGeZeroImpOmega W) (η l : ℝ) (G : OmegaImpZMod W j) (g : fn85 p j) (φ : Covec p) (d : ℕ) : W.M.F :=
  one9 G (LinearMap.ker φ ⊓ firstCoords p d) d ⊞₂ bigSumRangeEqGtDivZ D η l g d
open Classical in
def existsLeImp (D : ImpGeZeroImpOmega W) (η l : ℝ) (G : OmegaImpZMod W j) (φ : Covec p) : W.M.F :=
  if h : ∃ d, ∀ i, d ≤ i → φ (Finsupp.single i 1) = 0 then kerFirstCoordsDef D η l G 1 φ h.choose else 0

end CoreLib.ModP
