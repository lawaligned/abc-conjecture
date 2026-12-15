module

public import Arithmetic.CoreLib.ModP.ZeroEqGtZeroFinsetEq
public import Arithmetic.CoreLib.ModP.LiftToNNRealEqGt

@[expose] public section

open scoped NNReal
noncomputable section
namespace CoreLib.ModP
variable {p : ℕ} [Fact p.Prime] {W : ModPSystem p} {D : ImpGeZeroImpOmega W} {η l : ℝ}

def ExistsFinSystemLift (D : ImpGeZeroImpOmega W) (η l : ℝ) {j : ℕ} (G : OmegaImpZMod W j) (G' q : OmegaImpZMod W (j + 1)) : Prop :=
  ∃ O : FinSystemVecNe D η l G, O.Lift 1 (windowInd η l) G' ∧ O.Lift (upperEndToNNRealDef η l) (fn235 η l) q ∧ ∀ ρ : ℝ≥0, 1 ≤ ρ → ∀ L, IsUniform L →
    dist (aux28 W l.toNNReal (fun E => ρ • q E) L) (l.toNNReal • G' L) ^ 2 ≤ l ^ 2 / ρ

variable [W.IsDense]
theorem and_and2 (h : Struct39 p η l) {j : ℕ} {G : OmegaImpZMod W j} (hG : And3 D η l j G) :
    ∃ G' q, And3 D η l (j + 1) G' ∧ ExistsFinSystemLift D η l G G' q := by
  obtain ⟨O⟩ := nonempty_finSystem4 h hG
  have hf : O.Lift l.toNNReal (Set.univ.indicator fun _ => l.toNNReal) fun E => l.toNNReal • ofRVPDigitZero G E := by
    have := (O.lift_one_ofRVP h hG).smul h hG l.toNNReal
    convert this using 1
    · simp
    · funext μ; simp
  obtain ⟨q, hq, -⟩ := O.zero_eqGt_zeroFinset_eq h hG MeasurableSet.univ (Set.subset_univ _) hf
  obtain ⟨G', hG', hρ⟩ := O.dist_aux_toNNReal_eq h hG hq
  exact ⟨G', q, hG'.add_one h hG, O, hG', hq, hρ⟩

structure Zero4 (D : ImpGeZeroImpOmega W) (η l : ℝ) where
  G : ∀ j, OmegaImpZMod W j
  q : ∀ j, OmegaImpZMod W (j + 1)
  zero : G 0 = fun _ => 0
  good : ∀ j, And3 D η l j (G j)
  step : ∀ j, ExistsFinSystemLift D η l (G j) (G (j + 1)) (q j)

theorem zero_zero (h : Struct39 p η l) : Nonempty (Zero4 D η l) := by
  choose x2 q hg hs using fun (j : ℕ) (G : {G : OmegaImpZMod W j // And3 D η l j G}) => and_and2 h G.2
  let S : ∀ j, {G : OmegaImpZMod W j // And3 D η l j G} := fun j =>
    Nat.rec ⟨fun _ => 0, and_zero_eq_gt h⟩ (fun j G => ⟨x2 j G, hg j G⟩) j
  exact ⟨⟨fun j => (S j).1, fun j => q j (S j), rfl, fun j => (S j).2, fun j => hs j (S j)⟩⟩

end CoreLib.ModP
