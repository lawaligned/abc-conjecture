module
public import Arithmetic.CoreLib.JetTheory.ActSysActionStruct
public import Arithmetic.CoreLib.ModP.LiftOneSmulWindowIndAndEq
import Arithmetic.CoreLib.JetTheory.LinFormAbsEqOne

@[expose] public section
open scoped NNReal BigOperators
noncomputable section
namespace CoreLib.JetTheory
open MetricCone ModP
variable {p : ℕ} [Fact p.Prime] {W : ModPSystem p} {D : ImpGeZeroImpOmega W} [W.IsDense] {η l : ℝ}

def eqZeroEqGt {n : ℕ} (x y : OmegaImpZMod W n) (X Y : Omega → ZMod (p ^ n)) : OnePoint (Fbar p) → W.M.F :=
  eqZeroFbar (x X) (x (fun ω => X ω + Y ω) ⊞₂ y Y) (x Y)
def eqGtAddDefEqGt {n : ℕ} (x y : OmegaImpZMod W n) (X Y : Omega → ZMod (p ^ n)) : OnePoint (Fbar p) → W.M.F :=
  eqZeroFbar (x X ⊞₂ y Y) (x fun ω => X ω + Y ω) (x Y)
def eqGtAddZModPow {n : ℕ} (x y : OmegaImpZMod W n) (X Y : Omega → ZMod (p ^ n)) (s : ZMod p) : W.M.F :=
  (x X ⊞₂ x Y) ⊞₂ (x (fun ω => X ω + (s.val : ZMod (p ^ n)) * Y ω) ⊞₂ y Y)

omit [W.IsDense] in
private theorem smul_eqZero_eq_eqZero (σ : Ren) (a b c : W.M.F) (v : OnePoint (Fbar p)) :
    σ • eqZeroFbar a b c v = eqZeroFbar (σ • a) (σ • b) (σ • c) v := by
  unfold eqZeroFbar
  split_ifs <;> rfl

theorem aux381 (h : ModP.Struct39 p η l) (L : Zero4 D η l) (j : ℕ) {X Y : Omega → ZMod (p ^ (j + 1))}
    (hE : IsUniform (paired X Y)) :
    let x := OmegaImpZMod.mul (lo η l).toNNReal (L.G (j + 1))
    let y := OmegaImpZMod.mul (lo η l).toNNReal ((L.G j).up (j + 1))
    zero7 p (zeroFbarOnePoint p) (eqZeroEqGt x y X Y) = zero7 p (zeroFbarOnePoint p) (eqGtAddDefEqGt x y X Y) ∧
      ∀ s : ZMod p, dist (frobLimit p (zeroFbarOnePoint p) (eqZeroEqGt x y X Y) (ptEmb p s)) (eqGtAddZModPow x y X Y s) ^ 2 ≤
        2 * (η * l) ^ 2 * logRatio η := by
  intro x y
  obtain ⟨O, hG', -⟩ := L.step j
  have hG := L.good j
  have hx : O.Lift (lo η l).toNNReal ((lo η l).toNNReal • windowInd η l) x := by
    simpa using hG'.smul h hG (lo η l).toNNReal
  have ex := hx.eqvIsEqvIsEqvIs.eqv
  have e3 : Eqv y := (O.lift_zero_eq_gt_smul_add_one h hG _).eqvIsEqvIsEqvIs.eqv
  obtain ⟨σ, linFormAbsEqOne, fn17⟩ := NSLineZeroEq.permute_eq5 hE
  have sum : ∀ c : ZMod (p ^ (j + 1)), σ • x (fun ω => X ω + c * Y ω) =
      x fun ω => NSPlane.linFormAbsEqOne p j ω + c * NSPlane.fn17 p j ω := fun c => by
    rw [ex σ _ (hE.isUniform_paired_eq_gt2 (c * ·)).aux165, NSPlane.linFormAbsEqOne, NSPlane.fn17, ← linFormAbsEqOne, ← fn17]
    rfl
  have h6 := sum 1
  simp only [one_mul] at h6
  refine ⟨NSPlane.zero_eq_zero17 fun s hs => MulAction.injective σ ?_, fun s => ?_⟩
  · obtain ⟨h8, h9⟩ := NSPlane.aux470 h hG hx (.inl hs)
    obtain ⟨h10, h11⟩ := NSPlane.aux468 h hG hx (.inl hs)
    simp only [NSPlane.smul_frobLimit_eq_frobLimit, eqZeroEqGt, eqGtAddDefEqGt, smul_eqZero_eq_eqZero, smulEqSmul, ex σ _ hE.aux165, ex σ _ hE.snd, e3 σ _ hE.snd, h6, linFormAbsEqOne, fn17]
    exact O.eq314 h hG h8 h10 (h9.trans h11.symm)
  · rw [← dist_smul σ]
    simp only [NSPlane.smul_frobLimit_eq_frobLimit, eqZeroEqGt, eqGtAddZModPow, smul_eqZero_eq_eqZero, smulEqSmul, ex σ _ hE.aux165, ex σ _ hE.snd, e3 σ _ hE.snd, h6, sum, linFormAbsEqOne, fn17]
    exact NSPlane.omegaImp_add_one2 h hG hx s

end CoreLib.JetTheory
