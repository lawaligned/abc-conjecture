import Arithmetic.CoreLib.JetTheory.SumMemUpperEndPowSub
import Arithmetic.CoreLib.ModP.BoxAddOne
import Arithmetic.CoreLib.ModP.PredImpExistsIsRatAdd
import Arithmetic.NSDef.PowLeLam
import Arithmetic.CoreLib.ModP.LogRatioLe
import Arithmetic.CoreLib.ModP.IsRatAddAddAbs
import Arithmetic.CoreLib.ModP.Lemmas
import Arithmetic.CoreLib.ModP.IsRatAddOneAndOfAbsOmega
import Arithmetic.CoreLib.ModP.DistCondProjEqGtOfAbsPrimeWindow
import Arithmetic.CoreLib.ModP.MulLogZero

section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Arithmetic2.NSDef
open CoreLib CoreLib.ModP CoreLib.JetTheory MetricCone

section Zero4
variable [K : Def2] {A : GlobalSystem} {d : DegreeFn A} {C : ℝ} {n C₀ : ℕ}

theorem aux452 {a a' c c' : ℕ} (ha : a' ≤ a) (hc : c ≤ c') : ∀ᶠ s : Sc in abs5,
    (Arithmetic2.NSDef.invPowDefDef s) a ≤ (Arithmetic2.NSDef.invPowDefDef s) a' ∧ s.lam ^ c ≤ s.lam ^ c' := by
  filter_upwards [zero_lt_invPow_and_antitone_invPow_and, aux494] with s h₁ h₂
  exact ⟨h₁.2.1 ha, pow_le_pow_right₀ (by linarith [h₂.1, h₂.2.1]) hc⟩

theorem OmegaImpPredImpAbs.mono {j a a' c c' : ℕ} (h : OmegaImpPredImpAbs d n C₀ j a c) (ha : a' ≤ a) (hc : c ≤ c') :
    OmegaImpPredImpAbs d n C₀ j a' c' := by
  filter_upwards [h, aux452 ha hc] with s H m 𝒮 V hV hb
  obtain ⟨y, hy, hl⟩ := H 𝒮 V hV hb
  exact ⟨y, hy.mono le_rfl m.2, hl.mono m.1 m.1⟩

theorem MulLogDefLeImpLe.mono {C₁ : ℝ} {j a c c' : ℕ} (h : MulLogDefLeImpLe d n C₀ C₁ j a c) (hc : c ≤ c') :
    MulLogDefLeImpLe d n C₀ C₁ j a c' := by
  filter_upwards [h, aux452 (le_refl a) hc] with s H m 𝒮 z h₁ h₂ L hL
  obtain ⟨y, hy, hl⟩ := H 𝒮 z h₁ h₂ L hL
  exact ⟨y, hy.mono le_rfl (by linarith [m.2]), hl⟩

variable [Pred12 (n : ℝ)] [Pred12 (C₀ : ℝ)] [Pred12 C]

end Zero4

open Classical in
def FinsetMemPow {A : GlobalSystem} (d : DegreeFn A)
    (Q : ∀ (p : Nat.Primes) (n : ℕ) (η : ℝ) (Λ : Finset ℝ), CombFintypeImp (p := p) (A.res p) n η Λ → Prop)
    (n C₀ : ℕ) (C₁ : ℝ) (b C : ℕ) (J t : ℝ) : Prop :=
    ∀ Λ : Finset ℝ, (∀ l ∈ Λ, t ^ b / 2 ≤ l ∧ l ≤ t ^ b) →
    (∀ l ∈ Λ, ∀ l' ∈ Λ, l < l' → upperEnd (t⁻¹ ^ 2) l ≤ lo (t⁻¹ ^ 2) l') →
    ∃ 𝒥 : ∀ p : Nat.Primes, J ^ C₀ ≤ (p : ℕ) → (p : ℕ) ≤ 2 * J ^ C₀ →
        CombFintypeImp (p := p) (A.res p) n (t⁻¹ ^ 2) Λ,
      (∀ p h h', (𝒥 p h h').FinOmegaImp ∧ Q p _ _ _ (𝒥 p h h')) ∧
      ∀ (l : Λ) (j : Fin n) (z : ℝ) (L : Omega → ℤ), C * t ≤ z → z ≤ C₁ * J → Pred45 J z L →
        ∃ (y : A.M.F) (fn136 : Finset ℕ), A.RangeStepFinite y ∧ y.average = 0 ∧
          y.step (t + 2) = ⊥ ∧ y.step (-(t + 2)) = ⊤ ∧
          d.D y ≤ (1 + 3 / √t) * (j + 1) * lo (t⁻¹ ^ 2) l * logRatio (t⁻¹ ^ 2) * z +
            t ^ C ∧
          (fn136.card : ℝ) ≤ t⁻¹ ^ 5 *
            ((Finset.Icc ⌈J ^ C₀⌉₊ ⌊2 * J ^ C₀⌋₊).filter Nat.Prime).card ∧
          ∀ (p : Nat.Primes) h h', p.1 ∉ fn136 → ∀ (E : Omega → ZMod ((p : ℕ) ^ n)) (I : Finset CoordIdx), IsUniform E →
            VarT.Supported (Setoid.ker E) I → VarT.Supported (Setoid.ker L) I →
            prOfImpFinSize I (fun ω => E ω ≠ L ω) ≤ J⁻¹ ^ 4 →
            dist (A.pushforwardEqRes p y) ((𝒥 p h h').comb (fun _ : Unit => E) fun q => if q.2 = (l, j) then 1 else 0) ≤
              2 * t⁻¹ ^ 5

end Arithmetic2.NSDef
