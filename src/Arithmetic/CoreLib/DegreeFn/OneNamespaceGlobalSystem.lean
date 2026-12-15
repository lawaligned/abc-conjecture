module

public import Arithmetic.CoreLib.GlobalSystem.DegreeFn

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace CoreLib
open MetricCone Convexity

def mulLogMul (m : ℕ) : ℝ := m * Real.log (2 * m)
def prodOneDen {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℚ) : ℕ := ∏ p : κ × ι, (t p.1 p.2).den
def prodOneMulNum {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℚ) : Matrix κ ι ℤ :=
  fun k i => ((prodOneDen t : ℚ) * t k i).num
def AbsLeDef {ι κ : Type} (t : Matrix κ ι ℚ) (N : ℝ) : Prop := ∀ k i, |(t k i : ℝ)| ≤ N
def StepEqStep {L : Type} [ValLattice L] (y : RFiltration L) (δ R : ℝ) : Prop :=
  (∀ a, y.step a = y.step (δ * ⌈a / δ⌉)) ∧ y.step (-R) = ⊤ ∧ ∀ a > R, y.step a = ⊥
def ht (p : ℤ × ℤ) : ℝ := Real.log (max p.1.natAbs p.2.natAbs : ℕ)
def oneNamespaceGlobalSystem (p : ℤ × ℤ) : ℚ × ℚ := (p.1, p.2)

namespace GlobalSystem
variable (A : GlobalSystem)
def along (ℓ : Nat.Primes) (y z : A.M.F) : ℝ :=
  ∫ c, (⨅ s : Finset ℝ, (A.pl ℓ).T.rel (A.inclOf ℓ ((y ⊞₂ z).step c))
    (s.sup fun a => A.inclOf ℓ (y.step a ⊓ z.step (c - a)))).toReal
def inclOfOneDef (ℓ : Nat.Primes) {ι : Type} [Fintype ι] (S : A.M.Sub ι) (n : A.X ℓ) : ℝ :=
  (A.pl ℓ).T.limUnderAtTopEqGtPow (A.inclOf ℓ S) n.pt.1
def relInclSubInclOf (ℓ : Nat.Primes) {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℤ) (S : A.M.Sub ι)
    (n : A.X ℓ) : ℝ :=
  A.relInclOfMapCastMatInclOf ℓ t S - A.inclOfOneDef ℓ S n + A.inclOfOneDef ℓ (botEq t S) n + A.inclOfOneDef ℓ (aux23 t S) n
structure Struct24 (A : GlobalSystem) where
  supp : Finset Nat.Primes
  n : ∀ ℓ, A.X ℓ
  fn269 : ∀ ℓ, (A.pl ℓ).fn269 (n ℓ) = 0
def logMulPadicValInt (ℓ : Nat.Primes) (u : ℤ) (y z : A.M.F) : ℝ :=
  Real.log ℓ * (A.pl ℓ).b y ((A.pl ℓ).eq55 ((padicValInt ℓ u : ℝ≥0) • z))
def mul2 (u : ℤ) (y z : A.M.F) : ℝ := ∑ᶠ ℓ : Nat.Primes, A.logMulPadicValInt ℓ u y z
structure Data2FinImpMatrixFin (A : GlobalSystem) (k : ℕ) extends ProjLine.Data2 A.M k where
  field40 : Fin k → Matrix (Fin 2) (Fin 2) ℤ
  cast : ∀ v, g v = castMat ℚ (field40 v)
  one : ∀ v, (field40 v).det = 1
  fin : ∀ v, A.RangeStepFinite (z v)
  H : ℕ
  bound : ∀ v, supEqGtOneNatAbs (field40 v) ≤ H
variable {A}
def Data2FinImpMatrixFin.u {k} (E : Data2FinImpMatrixFin A k) (v : Fin k) (p : ℤ × ℤ) : ℤ := E.field40 v 0 0 * p.1 + E.field40 v 0 1 * p.2
def Data2FinImpMatrixFin.EqCastMatAnd {k} (E : Data2FinImpMatrixFin A k) (P : Nat.Primes) (E' : ProjLine.Data2 (A.res P).M k) : Prop :=
  (∀ v, E'.g v = castMat _ (E.field40 v)) ∧ (∀ v, E'.z v = A.pushforwardEqRes P (E.z v)) ∧ E'.R = E.R
def Struct24.triv (A : GlobalSystem) : Struct24 A := ⟨∅, fun ℓ => (A.pl ℓ).eq55 0, fun ℓ => ((A.pl ℓ).of_dist_le 0 0).2.1⟩
end GlobalSystem

namespace DegreeFn
open GlobalSystem
variable {A : GlobalSystem} (d : DegreeFn A) {ι κ : Type} [Fintype ι] [Fintype κ]
def D (y : A.M.F) : ℝ := -∫ a, d.deg (y.step a)
def fn269 (S : A.M.Sub ι) (t : Matrix κ ι ℤ) : ℝ :=
  d.deg S - d.deg (botEq t S) - d.deg (GlobalSystem.aux23 t S) + A.fn119 t S
def prodOneSubDimOf (S : A.M.Sub ι) (t : Matrix κ ι ℚ) : ℝ :=
  d.fn269 S (prodOneMulNum t) - FinSystem.dimOf (M := A.M) (S.map t) * Real.log (prodOneDen t)
def prodOnePullbackDef (S₀ : A.M.Sub ι) (t : Matrix Unit ι ℚ) (S : A.M.Sub Unit) : ℝ := d.prodOneSubDimOf (S₀ ⊓ S.pullback t) t
def _root_.CoreLib.GlobalSystem.boxProdEqGtStepSub (z : A.M.F) (R : ℕ) : A.M.Sub (Fin (2 * R + 1)) :=
  ProjLine.boxProd fun i => z.step (((i : ℕ) : ℝ) - R)
def _root_.CoreLib.powSubDef (x : ℚ) (R : ℕ) : Matrix Unit (Fin (2 * R + 1)) ℚ := fun _ i => x ^ (((i : ℕ) : ℤ) - R)
def fn229 (y z : A.M.F) (R' R : ℕ) (x : ℚ) : ℝ :=
  ∑ i ∈ Finset.Ioc (-(R' : ℤ)) R', (d.prodOnePullbackDef (boxProdEqGtStepSub z R) (powSubDef x R) (y.step i) -
    FinSystem.dimOf (y.step i) * (z.average * Real.log |(x : ℝ)|))
def degAddSum (ν : Struct24 A) (S : A.M.Sub ι) : ℝ := d.deg S + ∑ ℓ ∈ ν.supp, Real.log ℓ * A.inclOfOneDef ℓ S (ν.n ℓ)
def subSumMem (ν : Struct24 A) (y : A.M.F) : ℝ := d.D y - ∑ ℓ ∈ ν.supp, Real.log ℓ * (A.pl ℓ).b y (ν.n ℓ)
def addSubSum (y z : A.M.F) : ℝ :=
  d.D y + d.D z - d.D (y ⊞₂ z) - ∑' ℓ : Nat.Primes, Real.log ℓ * A.along ℓ y z

variable (C : ℝ)

def VarPathCoordIdxZero : Prop := ∀ (x : VarPath CoordIdx) δ θ (h : 0 < δ) (a : ℝ≥0), x.IsTame →
  A.RangeStepFinite (((A.F x).aux26 δ θ h).aux11 a) ∧ d.D (((A.F x).aux26 δ θ h).aux11 a) ≤ C * (nrm (A.F x) + δ)

def ZeroLtImp14 : Prop := ∀ y z δ R, 0 < δ → δ ≤ R → A.RangeStepFinite y → A.RangeStepFinite z → StepEqStep y δ R → StepEqStep z δ R →
  -(C * R * Real.log (2 * R / δ)) ≤ d.addSubSum y z

def FinImpFinsetCoordIdxRenamingGroup : Prop :=
  ∀ (B : ℕ) (I : Fin B → Finset CoordIdx) (g : RenamingGroup CoordIdx) (ν : Struct24 A) (c : Nat.Primes → Fin B) (a : ℝ),
    Pairwise (fun i j => Disjoint (I i) (I j)) →
    (∀ ℓ ∈ ν.supp, ∀ h ∈ fn26 (ofCoords (I (c ℓ))), (g * h * g⁻¹) • ν.n ℓ = ν.n ℓ) →
    (∀ i, ∑ ℓ ∈ ν.supp with c ℓ = i, dist (ν.n ℓ) PosPath.o * Real.log ℓ ≤ a) →
    ∀ y (R : ℕ), A.RangeStepFinite y → ProjLine.IntegralIn y R → -d.subSumMem ν y ≤
      5 * (B : ℝ) ^ (3 / 4 : ℝ) * a * nrm y.average2 + C * (B : ℝ) ^ (3 / 2 : ℝ) * R * Real.log (2 + R * B * a)

def DataFinIsCoprimeOne : Prop := ∀ {k} (E : Data2FinImpMatrixFin A k) (p : ℤ × ℤ), IsCoprime p.1 p.2 → E.Pred49 (oneNamespaceGlobalSystem p) →
  d.D (E.eq20 (oneNamespaceGlobalSystem p)) ≤ ∑ v, d.D (E.z v) + E.eq_add ^ 2 * ht p + C * E.eq_add ^ 2 * Real.log (2 * E.H * E.eq_add)

def _root_.CoreLib.mulPowMul (C : ℝ) (k R H : ℕ) : ℝ :=
  C * k ^ 3 * R ^ 2 * Real.log (2 * H) + C * (k * R) ^ 2 * Real.log (2 * k * R)

def DataFinStructEq : Prop :=
  ∀ {k} (E : Data2FinImpMatrixFin A k) (R : ℕ) (p : ℤ × ℤ) (ν : Struct24 A), (∀ v, E.R v = R) → IsCoprime p.1 p.2 →
    E.Pred49 (oneNamespaceGlobalSystem p) → (∀ ℓ ∈ ν.supp, ∀ v, ¬ ((ℓ : ℕ) : ℤ) ∣ E.u v p) →
    (ht p * nrm (E.eq20 (oneNamespaceGlobalSystem p)).average2 ^ 2 - ∑ v, d.subSumMem ν (E.z v) - mulPowMul C k R E.H -
        4 * k * R ^ 2 * ∑ v, max (ht p - Real.log |(E.u v p : ℝ)|) 0 ≤
      ∑ v, A.mul2 (E.u v p) (E.eq20 (oneNamespaceGlobalSystem p)) (E.z v) - d.subSumMem ν (E.eq20 (oneNamespaceGlobalSystem p))) ∧
    (∀ v, A.mul2 (E.u v p) (E.eq20 (oneNamespaceGlobalSystem p)) (E.z v) ≤
      ht p * nrm (E.z v).average2 * nrm (E.eq20 (oneNamespaceGlobalSystem p)).average2 + mulPowMul C k R E.H) ∧
    ∀ v₀, E.field40 v₀ = 1 → p.1.natAbs < p.2.natAbs →
      ht p * nrm (E.eq20 (oneNamespaceGlobalSystem p)).average2 ^ 2 - ∑ v, d.subSumMem ν (E.z v) - mulPowMul C k R E.H -
        4 * k * R ^ 2 * ∑ v with v ≠ v₀, max (ht p - Real.log |(E.u v p : ℝ)|) 0 ≤
      ∑ v, A.mul2 (E.u v p) (E.eq20 (oneNamespaceGlobalSystem p)) (E.z v) +
        d.fn229 (E.eq20 (oneNamespaceGlobalSystem p)) (E.z v₀) (k * R) R (p.2 / p.1) - d.subSumMem ν (E.eq20 (oneNamespaceGlobalSystem p))

def DataFinExistsPrimes : Prop := ∀ {k} (E : Data2FinImpMatrixFin A k), ∃ fn198 : Nat.Primes → ℝ, (∀ P, 0 ≤ fn198 P) ∧
  (∀ s : Finset Nat.Primes, ∑ P ∈ s, fn198 P * Real.log P ≤
    2 * E.eq_add * (∑ v, d.D (E.z v) + C * E.eq_add ^ 2 * Real.log (2 * E.H * E.eq_add))) ∧
  ∀ P (E' : ProjLine.Data2 (A.res P).M k), E.EqCastMatAnd P E' →
    (∀ (p : ℚ × ℚ) (p' : AlgebraicClosureZModOne P × AlgebraicClosureZModOne P), p ≠ 0 → p' ≠ 0 →
      nrm ((E'.h (A.res P).mass).eq20 p') ^ 2 = nrm ((E.h A.mass).eq20 p) ^ 2 + 2 * fn198 P) ∧
    ∀ p : ℤ × ℤ, E'.Pred49 (p.1, p.2) →
      dist (A.pushforwardEqRes P (E.eq20 (oneNamespaceGlobalSystem p))) (E'.eq20 (p.1, p.2)) ^ 2 ≤ 4 * E.eq_add * fn198 P

def mulEqAddAdd {k} (E : Data2FinImpMatrixFin A k) (p : ℤ × ℤ) : ℝ :=
  C * (E.eq_add + 1) ^ 2 * (∑ v, d.D (E.z v) + (E.eq_add + 1) ^ 2 * (Real.log (2 * E.H * (E.eq_add + 1)) + ht p))

def DataFinIsCoprimeOneImpRangeStep : Prop := ∀ {k} (E : Data2FinImpMatrixFin A k) (p : ℤ × ℤ), IsCoprime p.1 p.2 →
  A.RangeStepFinite ((E.h A.mass).eq20 (oneNamespaceGlobalSystem p)) ∧ d.D ((E.h A.mass).eq20 (oneNamespaceGlobalSystem p)) ≤ d.mulEqAddAdd C E p ∧
  ∃ err : Nat.Primes → ℝ, (∀ P, 0 ≤ err P) ∧
    (∀ s : Finset Nat.Primes, ∑ P ∈ s, err P * Real.log P ≤ d.mulEqAddAdd C E p) ∧
    ∀ P (E' : ProjLine.Data2 (A.res P).M k), E.EqCastMatAnd P E' →
      dist (A.pushforwardEqRes P ((E.h A.mass).eq20 (oneNamespaceGlobalSystem p))) ((E'.h (A.res P).mass).eq20 (p.1, p.2)) ^ 2 ≤ 4 * E.eq_add * err P

def DataFinZeroOne : Prop := ∀ {k} (E : Data2FinImpMatrixFin A k), E.Pred49 (0, 1) → ∃ τ₀ : Nat.Primes → ℝ, (∀ ℓ, 0 ≤ τ₀ ℓ) ∧
  (∀ s : Finset Nat.Primes, ∑ ℓ ∈ s, τ₀ ℓ * Real.log ℓ ≤
    ∑ v, d.D (E.z v) + C * E.eq_add ^ 2 * Real.log (2 * E.H * E.eq_add)) ∧
  ∀ (u : ℤ) (ℓ : Nat.Primes) (z' : A.M.F) (R' : ℕ), u ≠ 0 → E.Pred49 (u, 1) → A.RangeStepFinite z' → ProjLine.IntegralIn z' R' →
    padicValInt ℓ u * ((E.h A.mass).sub3 1 z' R' - z'.average * ∑ v, (E.z v).average) - 2 * R' * τ₀ ℓ ≤
      (A.pl ℓ).b (E.eq20 (u, 1)) ((A.pl ℓ).eq55 ((padicValInt ℓ u : ℝ≥0) • z'))

def Data2StructOne : Prop :=
  ∀ (a b c : ℕ) (E : ProjLine.Data2 A.M 4) (R₀ R₁ : ℕ) (ν : Struct24 A), 1 ≤ a → a ≤ b → a + b = c →
    Nat.Coprime a b → 1 ≤ R₀ → 1 ≤ R₁ → (∀ v, A.RangeStepFinite (E.z v)) → E.R = ![R₀, R₀, R₀, R₁] →
    (fun v => E.g v 0) = ![![1, 0], ![-1, 1], ![0, 1], ![(c : ℚ), -(a : ℚ)]] →
    (∀ ℓ ∈ ν.supp, ¬ (ℓ : ℕ) ∣ a * b * c * (a + c)) →
    -d.subSumMem ν (E.z 3) + A.mul2 a (E.z 3) (E.z 0) + A.mul2 b (E.z 3) (E.z 1) + A.mul2 c (E.z 3) (E.z 2) +
        d.fn229 (E.z 3) (E.z 0) R₁ R₀ (c / a) ≤
      Real.log c * nrm (E.z 3).average2 * nrm (E.eq20 (1, -1)).average2 + 9 * R₁ ^ 2 * Real.log c +
        (d.subSumMem ν (E.z 0) + d.subSumMem ν (E.z 1) + d.subSumMem ν (E.z 2)) - d.subSumMem ν (E.eq20 (1, -1)) +
        C * E.eq_add ^ 3 * Real.log (2 * E.eq_add)

structure Struct65 : Prop where
  nonneg : 0 ≤ C
  field39 : d.VarPathCoordIdxZero C
  box : d.ZeroLtImp14 C
  finImp3 : d.FinImpFinsetCoordIdxRenamingGroup C
  dataFin : d.DataFinIsCoprimeOne C
  dataFin2 : d.DataFinStructEq C
  goodReduction : d.DataFinExistsPrimes C
  node : d.DataFinIsCoprimeOneImpRangeStep C
  mulAdd_sub_one : d.DataFinZeroOne C
  dataStruct : d.Data2StructOne C

def _root_.CoreLib.GlobalSystem.Mul2 (A : GlobalSystem) (lam : ℕ → ℕ) (c : ℕ) (y : ℕ → A.M.F) : Prop :=
  ∀ J, A.RangeStepFinite (y J) ∧ ProjLine.IntegralIn (y J) (c * lam J)

structure ValLatticePlace2Cls (𝒰 : Ultrafilter ℕ) (u lam : ℕ → ℕ) where
  𝔏 : Type
  [rk : ValLattice 𝔏]
  v : Place2 𝔏
  cls : (ℕ → A.M.F) → RFiltration 𝔏
  mv : (ℕ → RenamingGroup CoordIdx) →* (v.T.toSubUnitFintype.X ≃ᵢ v.T.toSubUnitFintype.X)
  mem3 : ∀ g, ∀ n ∈ v.B, mv g n ∈ v.B
  eq76 : ∀ g n, v.fn269 (mv g n) = v.fn269 n
  eq78 : ∀ g, mv g PosPath.o = PosPath.o
  lamLam : ∀ c y z, A.Mul2 lam c y → A.Mul2 lam c z →
    Tendsto (fun J => inner_ (y J) (z J) / (lam J : ℝ) ^ 2) 𝒰 (𝓝 (inner_ (cls y) (cls z)))
  lamTendstoEq : ∀ c y, A.Mul2 lam c y → Tendsto (fun J => (y J).average / lam J) 𝒰 (𝓝 (cls y).average)
  lamLam2 : ∀ c y z, A.Mul2 lam c y → A.Mul2 lam c z → cls (fun J => y J ⊞₂ z J) = cls y ⊞₂ cls z
  lam3 : ∀ c y z (ξ : ℝ≥0), A.Mul2 lam c y → A.Mul2 lam c z →
    Tendsto (fun J => dist (ξ • y J) (z J) / lam J) 𝒰 (𝓝 (dist (ξ • cls y) (cls z)))
  impRenamingGroupCoordIdx : ∀ c y (g : ℕ → RenamingGroup CoordIdx), A.Mul2 lam c y →
    v.eq55 (cls fun J => A.toFieldSystem.eqEq9 (g J) (y J)) = mv g (v.eq55 (cls y))
  field154 : ∀ c y (g : ℕ → RenamingGroup CoordIdx) n, A.Mul2 lam c y →
    v.b (cls fun J => A.toFieldSystem.eqEq9 (g J) (y J)) (mv g n) = v.b (cls y) n
  impGeZero : ∀ (c : ℕ) (y z : ℕ → A.M.F) (R' R : ℕ → ℕ) (x : ℕ → ℚ) (ξ : ℝ≥0),
    (∀ J, A.RangeStepFinite (y J) ∧ A.RangeStepFinite (z J) ∧ ProjLine.IntegralIn (y J) (R' J) ∧ ProjLine.IntegralIn (z J) (R J) ∧
      R' J ≤ c * lam J ∧ R J ≤ c * lam J ∧ 1 ≤ |x J|) →
    Tendsto (fun J => Real.log |(x J : ℝ)| / Real.log (u J)) 𝒰 (𝓝 ξ) →
    Tendsto (fun J => d.fn229 (y J) (z J) (R' J) (R J) (x J) / ((lam J : ℝ) ^ 2 * Real.log (u J))) 𝒰
      (𝓝 (v.b (cls y) (v.eq55 (ξ • cls z))))
  mulLamImp : ∀ c y z (κ : ℝ), A.Mul2 lam c y → A.Mul2 lam c z →
    (∀ᶠ J in (𝒰 : Filter ℕ), d.addSubSum (y J) (z J) ≤ κ * ((lam J : ℝ) ^ 2 * Real.log (u J))) →
    ∀ n ∈ v.B, v.fn269 n = 0 → v.b (cls y) n + v.b (cls z) n - κ ≤ v.b (cls y ⊞₂ cls z) n

attribute [instance] ValLatticePlace2Cls.rk

end DegreeFn
end CoreLib
