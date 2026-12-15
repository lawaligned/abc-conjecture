import Arithmetic.CoreLib.ModP.Fbar
import Arithmetic.CoreLib.JetTheory.InclOfDepMemWtEq
import Arithmetic.D.HP
import Arithmetic.Criterion
import Arithmetic.CoreLib.JetTheory.FinrankSubFinrank
import Arithmetic.CoreLib.JetTheory.NumAtoms

noncomputable section
namespace ExplicitBounds2.Curves
open NumberField Polynomial CoreLib Arithmetic2.D CoreLib.JetTheory.Jet
open CoreLib.ModP (Fbar)

section
variable {R : Type} [CommRing R]

def eval₂RenameZero (G : (MvPolynomial (Fin 2) R)[X]) : MvPolynomial (Fin 5) R :=
  G.eval₂ (MvPolynomial.rename ![(0 : Fin 5), 2]).toRingHom (MvPolynomial.X 1)

def eval₂RenameZeroSubMul (G : (MvPolynomial (Fin 2) R)[X]) (m0 : R) : Fin 2 → MvPolynomial (Fin 5) R :=
  ![eval₂RenameZero G,
    MvPolynomial.C m0 - MvPolynomial.X 3 * MvPolynomial.X 0 - MvPolynomial.X 4 * MvPolynomial.X 2]

end

structure MonicNatDegree_eqNatDegree {R : Type} [CommRing R] (a N : ℕ) (G : (MvPolynomial (Fin 2) R)[X]) :
    Prop where
  monic : G.Monic
  natDegree_eq : G.natDegree = N
  leCoeffIsHomogeneous : ∀ i ≤ N, (G.coeff i).IsHomogeneous (a * (N - i))

structure Struct31 {K : Type} [Field K] (a N : ℕ) (G : (mvPolynomialFinSection K)[X]) (α β : K)
    (lam : mvPolynomialFinSection K) : Prop where
  one_le : 1 ≤ a
  two_le : 2 ≤ N
  covec : Covec a N G
  isHomogeneousSubOne : lam.IsHomogeneous (a - 1)
  irreducible : Irreducible G
  dvdImp : ∀ h : mvPolynomialFinSection K, h ∣ eq52 G (derivative G) →
    h ∣ eq52 G (mulVarWtZero G α β lam) → h.totalDegree + 2 * N < a * N * (N - 1)

def mulPowDefEqMul (a N : ℕ) : ℕ := 8 * a * N ^ 2

def mulPowMulAdd (a N : ℕ) : ℕ := mulPowDefEqMul a N * (a * N + 2) + 2 * a * (N - 1)

def addMulPow (a N : ℕ) : ℕ := mulPowMulAdd a N + 100 * a ^ 2 * N ^ 4 + 5

def mulAddOneMulDef (a N d : ℕ) : ℕ := 2 * (d + 1) * addMulPow a N

def oneAbbrevFin (a : ℕ) : Fin 5 → ℝ := ![1, a, 1, 1, 1]

abbrev defFieldFact : Fin 5 → ℕ := fun _ => 2

def field10 {p : ℕ} [Fact p.Prime] {K : Type} [CommRing K] : WittVector p K →+* K :=
  WittVector.constantCoeff

def FactPrimeLtImpMvPolynomial : Prop :=
  ∀ (a N p : ℕ) [Fact p.Prime], addMulPow a N < p →
  ∀ (G : (MvPolynomial (Fin 2) (WittVector p (Fbar p)))[X]) (m0 : WittVector p (Fbar p))
    (ζ : Fin 5 → WittVector p (Fbar p)) (α β : Fbar p) (lam : mvPolynomialFinSection (Fbar p)),
    MonicNatDegree_eqNatDegree a N G →
    Struct31 a N (G.map (MvPolynomial.map field10)) α β lam →
    MvPolynomial.eval ![0, 1] (eq52 (G.map (MvPolynomial.map field10))
      (derivative (G.map (MvPolynomial.map field10)))) ≠ 0 →
    MvPolynomial.eval ![field10 (ζ 0), field10 (ζ 2)]
      (eq52 (G.map (MvPolynomial.map field10))
        (derivative (G.map (MvPolynomial.map field10)))) ≠ 0 →
    field10 (ζ 0) ≠ 0 → field10 m0 ≠ 0 →
    (∀ q, MvPolynomial.eval ζ (eval₂RenameZeroSubMul G m0 q) = 0) →
    ∃ P : Alg (Fbar p) defFieldFact, P ∈ wtLE p defFieldFact (Fbar p) 1 (addMulPow a N) ∧
      P ∈ wtLE p defFieldFact (Fbar p) (oneAbbrevFin a) (mulPowMulAdd a N) ∧
      P ∈ (Submodule.span (Fbar p)
            {inclOf p defFieldFact (Fbar p) (MvPolynomial.X 0) ^ (mulPowMulAdd a N + 1)} ⊔
          Arithmetic2.relSpan p (Fbar p) 2 (addMulPow a N)
            (fun q => MvPolynomial.eval₂ (WittVector.map MvPolynomial.C) (genPt p defFieldFact (Fbar p))
              (eval₂RenameZeroSubMul G m0 q))) *
        wtLE p defFieldFact (Fbar p) 1 (addMulPow a N) ∧
      ev (Fbar p) defFieldFact ζ P ≠ 0

def FactPrimeCommRing2 : Prop :=
  ∀ (a N d k p : ℕ) [Fact p.Prime] {R : Type} [CommRing R] (σ : Fin d → (R →+* WittVector p (Fbar p)))
    (G : (MvPolynomial (Fin 2) R)[X]) (m0 : R) (z : Fin 5 → R) (r3 : ℝ), 0 ≤ r3 →
    2 * d * addMulPow a N ≤ k →
    (∀ i, ∃ P : Alg (Fbar p) defFieldFact, P ∈ wtLE p defFieldFact (Fbar p) 1 (addMulPow a N) ∧
      P ∈ wtLE p defFieldFact (Fbar p) (oneAbbrevFin a) (mulPowMulAdd a N) ∧
      P ∈ (Submodule.span (Fbar p)
            {inclOf p defFieldFact (Fbar p) (MvPolynomial.X 0) ^ (mulPowMulAdd a N + 1)} ⊔
          Arithmetic2.relSpan p (Fbar p) 2 (addMulPow a N)
            (fun q => MvPolynomial.eval₂ (WittVector.map MvPolynomial.C) (genPt p defFieldFact (Fbar p))
              (eval₂RenameZeroSubMul (G.map (MvPolynomial.map (σ i))) (σ i m0) q))) *
        wtLE p defFieldFact (Fbar p) 1 (addMulPow a N) ∧
      ev (Fbar p) defFieldFact (fun l => σ i (z l)) P ≠ 0) →
    ∃ abbrevDivNotEq ∈ Arithmetic2.null (ι := Fin 5 × Fin d) (κ := Fin 2 × Fin d) (φ := Unit) p (Fbar p) 2 k
        (fun q => MvPolynomial.eval₂ ((WittVector.map MvPolynomial.C).comp (σ q.2))
          (fun l => genPt p (fun _ : Fin 5 × Fin d => 2) (Fbar p) (l, q.2)) (eval₂RenameZeroSubMul G m0 q.1))
        (fun q => (fun l => r3 * oneAbbrevFin a l) q.1) (fun _ => d * mulPowMulAdd a N * r3)
        (fun j _ => (∏ i, inclOf p _ _ (MvPolynomial.X ((fun _ : ℕ => (0 : Fin 5)) j, i))) ^
          (fun _ : ℕ => mulPowMulAdd a N + 1) j) 1,
      ev (Fbar p) (fun _ : Fin 5 × Fin d => 2) (fun q => σ q.2 (z q.1)) abbrevDivNotEq ≠ 0

def FieldNumberFieldFinrank22 (P1 : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ (a N d J₀ Q : ℕ) (F : Type) [Field F] [NumberField F], Module.finrank ℚ F = d →
  ∀ (G : (mvPolynomialFinSection F)[X]) (α β : F) (lam : mvPolynomialFinSection F), Data2 a N G α β lam →
  ∀ s t : F, G.eval₂ (MvPolynomial.eval ![1, t]) s = 0 →
    ((P1 a N d * (J₀ + Q + 1) : ℕ) : ℝ) *
        (1 + sumMemSupport6 G + AbcStatement2.ht α + AbcStatement2.ht β + hP3 lam +
          Real.log |(discr F : ℝ)|) < AbcStatement2.ht t →
    ∃ (J : ℝ) (finBoolCubeAdd : (MvPolynomial (Fin 2) (𝓞 F))[X]) (m0 : 𝓞 F) (z : Fin 5 → 𝓞 F) (r3 : ℝ) (M : ℤ),
      (J₀ : ℝ) ≤ J ∧ Q * (1 + Real.log |(discr F : ℝ)|) ≤ J ∧ 0 ≤ r3 ∧
      (∀ l, Real.log (max 1 (house (z l : F))) ≤ r3 * oneAbbrevFin a l * J ∧
        r3 * oneAbbrevFin a l ≤ 1 / 5) ∧
      (∀ i, (eval₂RenameZeroSubMul finBoolCubeAdd m0 i).totalDegree ≤ mulAddOneMulDef a N d ∧
        (∀ m, Q * Real.log (max 1 (house (((eval₂RenameZeroSubMul finBoolCubeAdd m0 i).coeff m : 𝓞 F) : F))) ≤ J) ∧
        MvPolynomial.eval z (eval₂RenameZeroSubMul finBoolCubeAdd m0 i) = 0) ∧
      Arithmetic2.logPlus (Algebra.norm ℤ (z 0)) ≤ J / 5 ∧
      (d * mulPowMulAdd a N * r3 : ℝ) + 1 / mulAddOneMulDef a N d ≤
        (mulPowMulAdd a N + 1 : ℕ) * (Arithmetic2.logPlus (Algebra.norm ℤ (z 0)) / J) ∧
      M ≠ 0 ∧ Arithmetic2.logPlus M ≤ mulAddOneMulDef a N d * J ∧
      ∀ (p : ℕ) [Fact p.Prime] (σ : 𝓞 F →+* WittVector p (Fbar p)), ¬ (p : ℤ) ∣ M →
        mulAddOneMulDef a N d < p →
        ∃ (α' β' : Fbar p) (m2 : mvPolynomialFinSection (Fbar p)),
          MonicNatDegree_eqNatDegree a N (finBoolCubeAdd.map (MvPolynomial.map σ)) ∧
          Struct31 a N ((finBoolCubeAdd.map (MvPolynomial.map σ)).map (MvPolynomial.map field10))
            α' β' m2 ∧
          MvPolynomial.eval ![0, 1]
            (eq52 ((finBoolCubeAdd.map (MvPolynomial.map σ)).map (MvPolynomial.map field10))
              (derivative ((finBoolCubeAdd.map (MvPolynomial.map σ)).map (MvPolynomial.map field10))))
                ≠ 0 ∧
          MvPolynomial.eval ![field10 (σ (z 0)), field10 (σ (z 2))]
            (eq52 ((finBoolCubeAdd.map (MvPolynomial.map σ)).map (MvPolynomial.map field10))
              (derivative ((finBoolCubeAdd.map (MvPolynomial.map σ)).map (MvPolynomial.map field10))))
                ≠ 0 ∧
          field10 (σ (z 0)) ≠ 0 ∧ field10 (σ m0) ≠ 0 ∧
          ∀ q, MvPolynomial.eval (fun l => σ (z l))
            (eval₂RenameZeroSubMul (finBoolCubeAdd.map (MvPolynomial.map σ)) (σ m0) q) = 0

def FieldNumberFieldLe (cS : ℕ → ℕ → ℕ) : Prop :=
  ∀ (N m a : ℕ) (F : Type) [Field F] [NumberField F], 2 ≤ N → 3 ≤ a * (N - 1) →
    (m = a * N ∨ m + 1 = a * N) → ∀ f : F[X], Squarefree f → f.natDegree = m →
      ∃ (G : (mvPolynomialFinSection F)[X]) (α β : F) (lam : mvPolynomialFinSection F), Data2 a N G α β lam ∧
        sumMemSupport6 G + AbcStatement2.ht α + AbcStatement2.ht β + hP3 lam ≤
          cS N m * (1 + hU2 f) ∧
        ∀ s t : F, s ^ N = f.eval t → G.eval₂ (MvPolynomial.eval ![1, t]) s = 0

def FieldNumberFieldLeImpMvPolynomial (P1 : ℕ → ℕ) : Prop :=
  ∀ (N : ℕ) (F : Type) [Field F] [NumberField F], 4 ≤ N → ∀ G : MvPolynomial (Fin 3) F,
    Smooth2 N G →
    ∃ (G' : (mvPolynomialFinSection F)[X]) (α β : F) (lam : mvPolynomialFinSection F), Data2 1 N G' α β lam ∧
      sumMemSupport6 G' + AbcStatement2.ht α + AbcStatement2.ht β + hP3 lam ≤
        P1 N * (1 + hP3 G) ∧
      ∀ P : Fin 3 → F, P ≠ 0 → MvPolynomial.eval P G = 0 → ∀ i j, P i ≠ 0 →
        AbcStatement2.ht (P j / P i) ≤ P1 N * (1 + hP3 G) ∨
        ∃ s t : F, G'.eval₂ (MvPolynomial.eval ![1, t]) s = 0 ∧
          AbcStatement2.ht (P j / P i) ≤ P1 N * (1 + hP3 G + AbcStatement2.ht t)

end ExplicitBounds2.Curves
