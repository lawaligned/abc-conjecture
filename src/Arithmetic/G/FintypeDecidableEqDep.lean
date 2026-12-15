import Arithmetic.G.EqGtDep
import Arithmetic.CoreLib.JetTheory.PowGeodPtTheorem

open MeasureTheory
open scoped NNReal
noncomputable section
namespace Arithmetic2.G
open CoreLib
open CoreLib.JetTheory (ZeroZero2)
open CoreLib.JetTheory.TransferProp (StructLtIsUniform Struct47 Struct39 Struct19 AlgFpbarDep one11 fn216 fn126 of_existsZero_eq2 eq_mul_and_eq_of_exists_zero nonempty_struct
  nonempty_algFpbar numAtoms)

structure FintypeDecidableEqDep : Prop where
  aux56 : ∀ {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ} {p : ℕ} [Fact p.Prime]
    [NeZero p] {W : ModP.ModPSystem p} {n : ℕ} {ζ : NSAbsFinEq.Struct71 W n} {κ : ℝ}
    {E : bool dep → ModP.Omega → ZMod (p ^ n)} (d : StructLtIsUniform ζ κ (one11 dep) E) {σ : ℝ} {s : ZeroZero2}
    {P : Struct39}, Nonempty (Struct4 dep) → P.A = s.A * σ →
      (ZeroZero2.M dep s (V := ι → ZMod (p ^ n))).eval (absEqStepMul ζ E σ) = d.geodPt.M P
  aux53 : ∀ {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ} {p : ℕ} [Fact p.Prime]
    [NeZero p] {W : ModP.ModPSystem p} {n : ℕ} {ζ : NSAbsFinEq.Struct71 W n} {κ : ℝ}
    {E : bool dep → ModP.Omega → ZMod (p ^ n)} (d : StructLtIsUniform ζ κ (one11 dep) E) {σ : ℝ} {s : ZeroZero2}
    {P : Struct39}, Nonempty (Struct4 dep) → P.A = s.A * σ → P.N = s.N * σ → P.Δ = s.ε * P.N →
      (ZeroZero2.Alg dep s (V := ι → ZMod (p ^ n))).eval (absEqStepMul ζ E σ) = d.geodPt.Alg P
  aux63 : ∀ {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ} {p : ℕ} [Fact p.Prime]
    [NeZero p] {W : ModP.ModPSystem p} {n : ℕ} {ζ : NSAbsFinEq.Struct71 W n} {κ : ℝ}
    {E : bool dep → ModP.Omega → ZMod (p ^ n)} (d : StructLtIsUniform ζ κ (one11 dep) E) {σ : ℝ} {s : ZeroZero2}
    {P : Struct39}, Nonempty (Struct4 dep) → P.A = s.A * σ → P.N = s.N * σ → P.Δ = s.ε * P.N →
    ∀ (z : ι → ZMod (p ^ n)) (T : Finset ι) (θ : ℝ),
      (ZeroZero2.S dep s (.t z T θ)).eval (absEqStepMul ζ E σ) =
        d.geodPt.M P ⊓ d.geodPt.Y (fun β => ((z β.1.1).val : ℤ)) (fn126 (fn216 dep T)) 0
          ((fn216 dep T).card * P.A - θ * P.N) ⊔ d.geodPt.Alg P
  aux57 : ∀ {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ} {p : ℕ} [Fact p.Prime]
    [NeZero p] {W : ModP.ModPSystem p} {n : ℕ} {ζ : NSAbsFinEq.Struct71 W n} {κ : ℝ}
    {E : bool dep → ModP.Omega → ZMod (p ^ n)} (d : StructLtIsUniform ζ κ (one11 dep) E) {σ : ℝ} {s : ZeroZero2}
    {P : Struct39}, Nonempty (Struct4 dep) → P.A = s.A * σ → P.N = s.N * σ → P.Δ = s.ε * P.N →
    ∀ (ω : ι → ℝ≥0) (γ : ℝ),
      (ZeroZero2.S dep s (V := ι → ZMod (p ^ n)) (.c ω γ)).eval (absEqStepMul ζ E σ) =
        d.geodPt.M P ⊓ d.geodPt.Y 0 0 (fun β => ω β.1.1) (γ * P.N) ⊔ d.geodPt.Alg P
  dep2 : ∀ {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ} {p : ℕ} [Fact p.Prime] {n : ℕ},
    (∀ l, dep l ≤ n) → ∀ (y : ι → ℤ) (w : ι → ℝ) (θ : ℝ),
      JetTheory.Jet.vanishAt dep (ModP.Fbar p)
          (JetTheory.Jet.intPt p (ModP.Fbar p) y) w θ =
        JetTheory.Jet.vanishAt dep (ModP.Fbar p)
          (JetTheory.Jet.intPt p (ModP.Fbar p)
            fun l => ((y l : ZMod (p ^ n)).val : ℤ)) w θ

end Arithmetic2.G
