import Arithmetic.ExplicitBounds.SumMemMvPolynomialEqNatAbs
import Arithmetic.ExplicitBounds.NSEq.LiesOver
import Arithmetic.AbcStatement.SharpInequalityAt

section

noncomputable section
namespace ExplicitBounds2.NSEq
open MvPolynomial NumberField IsDedekindDomain
def sumMemSupportCoeffNatAbs {σ : Type} (P : MvPolynomial σ ℤ) : ℕ := ∑ a ∈ P.support, (P.coeff a).natAbs

def Pred11 (X b : ℕ) {σ : Type} (P : MvPolynomial σ ℤ) : Prop := P.totalDegree ≤ b ∧ sumMemSupportCoeffNatAbs P ≤ X ^ b

def NatDegreeLeAndPredCoeff (X b : ℕ) {σ : Type} (q : Polynomial (MvPolynomial σ ℤ)) : Prop :=
  q.natDegree ≤ b ∧ ∀ k, Pred11 X b (q.coeff k)

def PredAndPred (X b : ℕ) {s : ℕ} {Φ B : Type} (𝓜 : MvPolynomialFinPolynomial Empty s Φ B) : Prop :=
  Pred11 X b 𝓜.dl ∧ NatDegreeLeAndPredCoeff X b 𝓜.W ∧ (∀ f, NatDegreeLeAndPredCoeff X b (𝓜.el f) ∧ NatDegreeLeAndPredCoeff X b (𝓜.mp f)) ∧
    ∀ β, Pred11 X b (𝓜.P β)

section Symbols
variable {L : Type} [Field L]
def eqGtEqGtOne : Fin 3 → L → L := ![fun x => x, fun x => 1 - x, fun x => x⁻¹]

def eqGtOne : Fin 3 → L → L := ![fun _ => 1, fun _ => -1, fun x => -(x ^ 2)⁻¹]

structure PermFinCoord (d : ℕ) where
  perm : Equiv.Perm (Fin d)
  coord : Fin 3
  start : Fin d
  fn195 : Fin d.factorial
  shift : Bool
deriving DecidableEq, Fintype

variable {d s : ℕ} (ζ : L) (x : Fin d → L) (g : Fin d → Fin s → L)
def PermFinCoord.Eq14 (b : PermFinCoord d) : Prop := b.shift = true → (b.fn195 : ℕ) = 0

def PermFinCoord.eqEq16 (b : PermFinCoord d) : L :=
  (∑ j ∈ Finset.range d.factorial,
      ζ ^ (j * (b.fn195 : ℕ)) * eqGtEqGtOne b.coord (x ((b.perm ^ j) b.start))) +
    if b.shift then 1 else 0

def PermFinCoord.value2 (b : PermFinCoord d) : L := b.eqEq16 ζ x ^ d.factorial

def PermFinCoord.sumMemRangeFactorialPow (b : PermFinCoord d) : Fin s → L :=
  ∑ j ∈ Finset.range d.factorial,
    (ζ ^ (j * (b.fn195 : ℕ)) * eqGtOne b.coord (x ((b.perm ^ j) b.start))) •
      g ((b.perm ^ j) b.start)

def eqGt (H : Fin s → PermFinCoord d) : L :=
  (Matrix.of fun a => ((d.factorial : L) / (H a).eqEq16 ζ x) • (H a).sumMemRangeFactorialPow ζ x g).det

structure Pred5 : Prop where
  prim : IsPrimitiveRoot ζ d.factorial
  ne : ∀ i, x i ≠ 0 ∧ x i ≠ 1
  permFinSumMemNe : ∀ b : PermFinCoord d, b.sumMemRangeFactorialPow ζ x g ≠ 0 → b.eqEq16 ζ x ≠ 0

def EqAndEq [NumberField L] (γ : L ≃ₐ[ℚ] L) (π : Equiv.Perm (Fin d)) : Prop :=
  γ ζ = ζ ∧ ∀ i, γ (x i) = x (π i)

end Symbols
section NSEqAbsNorm
variable {L : Type} [Field L] [NumberField L]
def classicalValuationEqOneZero {d s : ℕ} (ζ : L) (x : Fin d → L) (w : heightOneSpectrumSectionVariable L) (H : Fin s → PermFinCoord d) : ℝ := by
  classical exact if ∀ a, w.valuation L ((H a).eqEq16 ζ x) = 1 then 0 else 1

def ValuationLeAndValuationLe (w : heightOneSpectrumSectionVariable L) (γ : L ≃ₐ[ℚ] L) : Prop :=
  ValuationLeOne w γ ∧ ∀ h, ValuationLeOne w h → h ∈ Subgroup.zpowers γ

def maxZeroAdd (v : L → ℝ) (y : L) : ℝ := max (v y) 0 + max (v (1 - y)) 0 - max (-v y) 0

end NSEqAbsNorm
def FieldNumberFieldIsGaloisFieldNumberField : Prop :=
  ∀ (L F : Type) [Field L] [NumberField L] [IsGalois ℚ L] [Field F] [NumberField F] {d s : ℕ}
    (σ : Fin d ≃ (F →ₐ[ℚ] L)) (x₀ : F) (ζ : L) (g : Fin d → Fin s → L) (A : Fin s → Fin d),
    Module.finrank ℚ F = d → Pred5 ζ (fun i => σ i x₀) g → (Matrix.of fun a => g (A a)).det ≠ 0 →
    ∃ (w : Nat.Primes → heightOneSpectrumSectionVariable L) (H : Nat.Primes → Fin s → PermFinCoord d) (τ : L →+* ℂ)
      (OmegaImpIndep : Fin s → PermFinCoord d),
      (∀ q : Nat.Primes, LiesOver2 (w q) q ∧ eqGt ζ (fun i => σ i x₀) g (H q) ≠ 0 ∧
        (∀ a, (H q a).Eq14) ∧
        ((q : ℕ) ≤ Nat.card (L ≃ₐ[ℚ] L) → ∀ a, (H q a).perm = 1) ∧
        (Nat.card (L ≃ₐ[ℚ] L) < q → ∃ γ π, ValuationLeAndValuationLe (w q) γ ∧ EqAndEq ζ (fun i => σ i x₀) γ π ∧
          ∀ a, (H q a).perm = π)) ∧
      eqGt ζ (fun i => σ i x₀) g OmegaImpIndep ≠ 0 ∧ (∀ a, (OmegaImpIndep a).perm = 1 ∧ (OmegaImpIndep a).Eq14) ∧
      s * (AbcStatement2.ht x₀ - AbcStatement2.logarithmicRadical x₀ - Real.log |(discr F : ℝ)| / d) -
          4 * (s + 1) * (Nat.card (L ≃ₐ[ℚ] L) + 1) ^ 2 ≤
        (∑ᶠ q : Nat.Primes, (-divDefValuationLe (w q) q (eqGt ζ (fun i => σ i x₀) g (H q)) -
          classicalValuationEqOneZero ζ (fun i => σ i x₀) (w q) (H q)) * Real.log (q : ℕ)) +
          Real.log ‖τ (eqGt ζ (fun i => σ i x₀) g OmegaImpIndep)‖

def FieldNumberFieldFinImpAlgEquiv : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] {d : ℕ} (ζ : L) (x : Fin d → L) (γ : L ≃ₐ[ℚ] L)
      (b : PermFinCoord d),
    IsPrimitiveRoot ζ d.factorial → b.Eq14 → EqAndEq ζ x γ b.perm → γ (b.value2 ζ x) = b.value2 ζ x

abbrev Frame (d s : ℕ) := Fin s → Option (PermFinCoord d)

abbrev BoolFinPermFin (d s : ℕ) (S : Finset (Frame d s)) : Type :=
  Bool × (Fin s ⊕ PermFinCoord d ⊕ PermFinCoord d ⊕ Fin d × Bool ⊕ Fin d × Fin s ⊕ Unit ⊕ S × Fin 3)

structure Statement_holdsElimNe {s : ℕ} {Φ B : Type} (𝓜 : MvPolynomialFinPolynomial Empty s Φ B) (b : ℕ) (t : Fin s → ℚ)
    (L : Type) [Field L] [NumberField L] (ϑ : L) : Prop where
  statement_holds : 𝓜.Pred57 Empty.elim
  ne : eval₂HomCastRingHomElimEqGt Empty.elim t 𝓜.dl ≠ 0
  sep : ∀ f, ((𝓜.mp f).map (eval₂HomCastRingHomElimEqGt Empty.elim t)).Separable
  card : Nat.card (L ≃ₐ[ℚ] L) ≤ b
  split : (𝓜.W.map (eval₂HomCastRingHomElimEqGt Empty.elim fun i => (t i : L))).Splits ∧
    ∀ f, ((𝓜.mp f).map (eval₂HomCastRingHomElimEqGt Empty.elim fun i => (t i : L))).Splits
  root : eval₂Eval₂HomCastRingHomElimEqGtDef Empty.elim (fun i => (t i : L)) ϑ 𝓜.W = 0

def Pred18 (d : ℕ) (pow2 : ℕ → ℕ) (fn35 : ℕ → ℕ → ℕ) : Prop :=
  ∀ (s : ℕ) (S : Finset (Frame d s)) (𝓜 : MvPolynomialFinPolynomial Empty s (BoolFinPermFin d s S) S) (X b m : ℕ)
    (J : ℝ) (t : Fin s → ℚ) (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] (ϑ : L)
    (w : Nat.Primes → heightOneSpectrumSectionVariable L) (β : Nat.Primes → S) (τ : L →+* ℂ) (βi : S),
    0 < s → s ≤ d → d ≤ b → 2 ≤ X → PredAndPred X b 𝓜 → fn35 b m * Real.log X ≤ J →
    Statement_holdsElimNe 𝓜 b t L ϑ →
    (∀ i, Height.logHeight₁ (t i) ≤ b * J) →
    (∀ q : Nat.Primes, LiesOver2 (w q) q ∧
      (b < (q : ℕ) → ∀ i, ImpEqDef (w q) (𝓜.value2 Empty.elim t ϑ (𝓜.fr (β q) i)))) →
    J / b ≤ (∑ᶠ q : Nat.Primes, (divDefValuationLe (w q) q (𝓜.value2 Empty.elim t ϑ (𝓜.field27 (β q))) -
        𝓜.valuationValue2Eq Empty.elim t ϑ (w q) (β q)) * Real.log (q : ℕ)) -
      Real.log ‖τ (𝓜.value2 Empty.elim t ϑ (𝓜.field27 βi))‖ →
    NSEq.ExistsMvPolynomialNeZeroAnd (pow2 b) m J t

def coeff2 {F : Type} [Field F] [NumberField F] (d : ℕ) (x₀ : F) : Fin d → ℚ :=
  fun i => (Algebra.lmul ℚ F x₀).charpoly.coeff i

def ExistsMvPolynomialFin (X κ : ℕ) {s : ℕ} (t : Fin s → ℚ) : Prop :=
  ∃ H : MvPolynomial (Fin s) ℤ, H ≠ 0 ∧ Pred11 X κ H ∧ aeval t H = 0

structure Struct43 (X b s r : ℕ) {d : ℕ} (a : Fin d → ℚ) where
  left : Matrix (Fin s ⊕ Fin r) (Fin d) ℤ
  right : Matrix (Fin d) (Fin s ⊕ Fin r) ℤ
  inv : left * right = 1 ∧ right * left = 1 ∧ (∀ i j, (left i j).natAbs ≤ X ^ b) ∧
    ∀ i j, (right i j).natAbs ≤ X ^ b
  scale : ℤ
  scaleNeZero : scale ≠ 0 ∧ scale.natAbs ≤ X ^ b
  eqn : Fin r → Polynomial (MvPolynomial (Fin s) ℤ)
  eqnMonicAnd : ∀ i, (eqn i).Monic ∧ NatDegreeLeAndPredCoeff X b (eqn i) ∧
    (eqn i).eval₂ (aeval fun j => ∑ l, (left (.inl j) l : ℚ) * a l).toRingHom
      (scale * ∑ l, (left (.inr i) l : ℚ) * a l) = 0

def Struct43.fn150 {X b s r d : ℕ} {a : Fin d → ℚ} (S : Struct43 X b s r a) : Fin s → ℚ :=
  fun j => ∑ l, (S.left (.inl j) l : ℚ) * a l

def ExistsImpMonotone (P : (ℕ → ℕ) → Prop) : Prop :=
  ∃ G₀ : ℕ → ℕ, ∀ G : ℕ → ℕ, Monotone G → (∀ b, G₀ b ≤ G b) → P G

def FinImpStructAddOne (G : ℕ → ℕ) : Prop :=
  ∀ (X b s r d : ℕ) (a : Fin d → ℚ) (S : Struct43 X b (s + 1) r a), s + 1 + r = d → 2 ≤ X → d ≤ b →
    ExistsMvPolynomialFin X b S.fn150 → Nonempty (Struct43 X (G b) s (r + 1) a)

def FieldNumberFieldFinrank30 (G : ℕ → ℕ) : Prop :=
  ∀ (X b d : ℕ) (F : Type) [Field F] [NumberField F] (x₀ : F),
    Module.finrank ℚ F = d → 2 ≤ X → d ≤ b →
    Struct43 X b 0 d (coeff2 d x₀) → AbcStatement2.ht x₀ < G b * Real.log X

def FieldNumberFieldStructFinrankEq (G : ℕ → ℕ) : Prop :=
  ∀ (X b s r d : ℕ) (F : Type) [Field F] [NumberField F] (x₀ : F)
    (S : Struct43 X b s r (coeff2 d x₀)),
    Module.finrank ℚ F = d → 2 ≤ X → d ≤ b → Real.log X ≤ AbcStatement2.ht x₀ →
    ∀ i, Height.logHeight₁ (S.fn150 i) ≤ G b * AbcStatement2.ht x₀

def FieldNumberFieldStruct (G : ℕ → ℕ) : Prop :=
  ∀ (X b s r d : ℕ) (F : Type) [Field F] [NumberField F] (x₀ : F)
    (S₀ : Struct43 X b s r (coeff2 d x₀)),
    Module.finrank ℚ F = d → s + r = d → x₀ ≠ 0 → x₀ ≠ 1 → 2 ≤ X → d ≤ b → 0 < s →
    ExistsMvPolynomialFin X (G b) S₀.fn150 ∨
    ∃ (L : Type) (_ : Field L) (_ : NumberField L) (_ : IsGalois ℚ L)
      (σ : Fin d ≃ (F →ₐ[ℚ] L)) (ζ ϑ : L) (g : Fin d → Fin s → L) (A : Fin s → Fin d)
      (S : Finset (Frame d s)) (𝓜 : MvPolynomialFinPolynomial Empty s (BoolFinPermFin d s S) S),
      PredAndPred X (G b) 𝓜 ∧ Statement_holdsElimNe 𝓜 (G b) S₀.fn150 L ϑ ∧ Pred5 ζ (fun i => σ i x₀) g ∧
      (Matrix.of fun a => g (A a)).det ≠ 0 ∧
      ∀ H : Fin s → PermFinCoord d, eqGt ζ (fun i => σ i x₀) g H ≠ 0 →
        ∃ (β : S) (π : Equiv.Perm (Fin s)),
          (∀ a, 𝓜.value2 Empty.elim S₀.fn150 ϑ (𝓜.fr β a) = (H (π a)).value2 ζ fun i => σ i x₀) ∧
          (𝓜.value2 Empty.elim S₀.fn150 ϑ (𝓜.field27 β) * eqGt ζ (fun i => σ i x₀) g H) ^ 2 = 1

def FinImpStructLeImp : Prop :=
  (∀ (X X' b b' s r d : ℕ) (a : Fin d → ℚ) (S : Struct43 X b s r a), 2 ≤ X → X ≤ X' → b ≤ b' →
    ∃ S' : Struct43 X' b' s r a, S'.fn150 = S.fn150) ∧
  ∀ (X X' κ κ' s : ℕ) (t : Fin s → ℚ), 2 ≤ X → X ≤ X' → κ ≤ κ' →
    ExistsMvPolynomialFin X κ t → ExistsMvPolynomialFin X' κ' t

def absZeroEq21 (G : ℕ → ℕ) (fn35 : ℕ → ℕ → ℕ) : ℕ → ℕ → ℕ
  | 0, b => G b
  | s + 1, b => fn35 (G b) (2 * absZeroEq21 G fn35 s (G^[4] b)) +
      4 * absZeroEq21 G fn35 s (G^[4] b) + 2 * G (G b)

def addMulAddDefEq (G : ℕ → ℕ) (fn35 : ℕ → ℕ → ℕ) (d n : ℕ) : ℕ :=
  absZeroEq21 G fn35 d (d + 2 * n + 5)

def ImpMonotoneImp : Prop :=
  ∀ (d : ℕ) (G : ℕ → ℕ) (fn35 : ℕ → ℕ → ℕ), Monotone G → (∀ b, 100 * (b + 1) ^ 5 ≤ G b) →
    FinImpStructAddOne G → FieldNumberFieldFinrank30 G → FieldNumberFieldStructFinrankEq G → FieldNumberFieldStruct G → Pred18 d G fn35 →
    FieldNumberFieldIsGaloisFieldNumberField → FieldNumberFieldFinImpAlgEquiv → FinImpStructLeImp →
    ∀ n : ℕ, AbcStatement2.SharpInequalityAt d (1 / (n + 1)) (addMulAddDefEq G fn35 d n)

end ExplicitBounds2.NSEq
