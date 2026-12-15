import Arithmetic.CountingFields.Defs
import Arithmetic.CountingFields.Basic
import Mathlib.Computability.Partrec

section

noncomputable section
namespace Arithmetic2.Variants2.ExplicitInequalities2.Torsion2
open NumberField Module CountingFields2

def ZeroLtImpLeImp (C : ℕ → ℕ → ℕ) : Prop := ∀ d g m M : ℕ, 0 < m → m ≤ M →
  AtMost2 {K | finrank ℚ K.1 = d ∧ (discr K.1).natAbs ≤ M ∧ ∀ p : ℕ, p.Prime → (p : ℤ) ∣ discr K.1 → p ∣ m}
    (C d g * (M : ℝ) ^ (1 / (g + 1 : ℝ)))

def UnramifiedOutsideWith2 (C : ℕ → ℕ → ℕ) : Prop := ∀ d g m : ℕ, 0 < m →
  AtMost2 {K | finrank ℚ K.1 = d ∧ ∀ p : ℕ, p.Prime → (p : ℤ) ∣ discr K.1 → p ∣ m}
    (C d g * (m : ℝ) ^ (1 / (g + 1 : ℝ)))

def DiscriminantMultiplicityWith2 (C : ℕ → ℕ → ℕ) : Prop := ∀ d g D : ℕ, 0 < D →
  AtMost2 {K | finrank ℚ K.1 = d ∧ (discr K.1).natAbs = D} (C d g * (D : ℝ) ^ (1 / (g + 1 : ℝ)))

def NearlyLinearWith2 (C : ℕ → ℕ → ℕ) : Prop := ∀ (d g : ℕ) (X : ℝ), 1 ≤ X →
  AtMost2 {K | finrank ℚ K.1 = d ∧ |(discr K.1 : ℝ)| ≤ X} (C d g * X ^ (1 + 1 / (g + 1 : ℝ)))

def MalleUpperWith2 (C : ℕ → ℕ → ℕ) : Prop := ∀ d a g : ℕ, 0 < a → ∀ X : ℝ, 1 ≤ X →
  AtMost2 {K | finrank ℚ K.1 = d ∧ |(discr K.1 : ℝ)| ≤ X ∧ ∀ σ, index K σ = 0 ∨ a ≤ index K σ}
    (C d g * X ^ (1 / (a : ℝ) + 1 / (g + 1 : ℝ)))

def ZeroLtImpImp (C : ℕ → ℕ → ℕ → ℕ) : Prop := ∀ d l g : ℕ, 0 < l → ∀ (K ι : Type) [Field K] [NumberField K]
  [Fintype ι] (m : ℕ) (z : ι → K), finrank ℚ K = d → 0 < m → (∀ p : ℕ, p.Prime → (p : ℤ) ∣ discr K → p ∣ m) →
    (∀ i, z i ≠ 0 ∧ NS117.HeightOneSpectrumNot_memAsIdeal m l (z i)) → (∀ i j, (∃ y : K, z i = z j * y ^ l) → i = j) →
    (Fintype.card ι : ℝ) ≤ C d l g * (m : ℝ) ^ (1 / (g + 1 : ℝ))

def ClassGroupTorsionWith2 (C : ℕ → ℕ → ℕ → ℕ) : Prop := ∀ d l g : ℕ, 0 < l →
  ∀ (K : Type) [Field K] [NumberField K], finrank ℚ K = d →
    (Nat.card {c : ClassGroup (𝓞 K) // c ^ l = 1} : ℝ) ≤ C d l g * |(discr K : ℝ)| ^ (1 / (g + 1 : ℝ))

def powAddOne (C : ℕ → ℕ → ℕ) (d g : ℕ) : ℕ := C d ((d ^ 2 + 1) * (g + 1) - 1)

def powMulSum (C : ℕ → ℕ → ℕ) (d l g : ℕ) : ℕ := l ^ l * l * ∑ j ∈ Finset.range (l + 1), C (d * j) g

def ImpComputable₂ImpComputable₂PowAdd : Prop :=
  ∀ C : ℕ → ℕ → ℕ, Computable₂ C → Computable₂ (powAddOne C)

def ImpComputable₂Imp : Prop := ∀ C : ℕ → ℕ → ℕ, Computable₂ C →
  Computable fun p : ℕ × ℕ × ℕ => powMulSum C p.1 p.2.1 p.2.2

end Arithmetic2.Variants2.ExplicitInequalities2.Torsion2
