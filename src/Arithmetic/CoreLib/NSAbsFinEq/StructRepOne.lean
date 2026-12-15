module

public import Arithmetic.CoreLib.NSAbsFinEq.TendstoEqGtDiv2

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
noncomputable section

namespace CoreLib.NSAbsFinEq

open MetricCone
namespace ImpImp5
variable {R : UltrafilterFilterLeAtTopImp} (S : ImpImp5 R)
def X : Type := S.Struct8
instance : MetricSpaceZeroMulAction S.X := MetricSpaceZeroMulAction.toMetricSpaceEqMetricSpace S.Struct8 S.zero_eqEq_mem_struct S.smul_mem_struct S.mem_struct2
instance : MulAction ProjectiveVarieties S.X where
  smul g x := ⟨S.eqGtSmulOneTheorem g x.1, S.eqGt_mem_struct g x.1 x.2⟩
  one_smul x := Subtype.ext (S.eqGt_one_eq x.1)
  mul_smul g h x := Subtype.ext (S.eqGt_mul_eq_eqGt g h x.1)
def D (x : S.X) : ℝ := S.lam2 x.1
def fn189 (a : ℝ≥0) : Set S.X := {x | x.1 ∈ S.Pred23 a}
def aux11 (a : ℝ≥0) (x : S.X) : S.X := ⟨S.eqGtAux a x.1, Pred23.struct2 (S.eqGt_mem_pred_mul a x.1 x.2)⟩
def rep (x : S.X) : ℕ → S.A.M.F := x.2.1.choose
theorem struct_rep_one (x : S.X) : S.Struct41 (S.rep x) x.1 := x.2.1.choose_spec
def Def3 (x : S.X) (w : ∀ p : ℕ × Nat.Primes, (S.A.res p.2).M.F) : Prop := ExistsStructLam S.d R S.lam x.1 w
open Classical in
def K {σ : Type} [Fintype σ] (Z : σ → impOmegaImp) (a : σ × Fin R.n → ℝ≥0) : S.X :=
  if h : (∀ α i, Loc (Z α i)) ∧ ∃ x : S.X, ∃ E, R.IsUniformEqGtAnd Z E ∧ S.Def3 x fun p => S.ζ p (E p) a then h.2.choose else 0
def fn103 (x y z : S.A.M.F) : S.A.M.F := existsData2Eq S.A.mass (zeroOnePointOneOnePoint ℚ) ![x, y, z] (0, 1)
def eqGtNrm (x y z : S.X) : ℝ := fn139 R.U fun i => MetricCone.nrm (S.fn103 (S.rep x i) (S.rep y i) (S.rep z i)) / S.lam i
def fn157 (v : ℕ → ℕ) (y z : S.X) : ℝ :=
  fn139 R.U fun i => S.A.mul2 (v i) (S.rep y i) (S.rep z i) / ((S.lam i : ℝ) ^ 2 * R.J i)

structure MetricSpaceConvexityMulAction : Type 1 where
  B : Type
  [powAddOneDivSub : MetricSpace B]
  [arg3 : Convexity B]
  [arg16 : MulAction ProjectiveVarieties B]
  [arg50 : IsIsometricSMul ProjectiveVarieties B]
  ν : S.X → B
  field5 : S.X → B → ℝ
attribute [instance] MetricSpaceConvexityMulAction.powAddOneDivSub MetricSpaceConvexityMulAction.arg3 MetricSpaceConvexityMulAction.arg16 MetricSpaceConvexityMulAction.arg50
variable {S}
structure MetricSpaceConvexityMulAction.Struct52 (v : S.MetricSpaceConvexityMulAction) : Prop where
  smulEqSmul2 : ∀ (g : ProjectiveVarieties) x, v.ν (g • x) = g • v.ν x
  distLeDist : ∀ x y, dist (v.ν x) (v.ν y) ≤ dist x y
  distEq : ∀ x, dist (v.ν x) (v.ν 0) = nrm x
  memIcc : ∀ x, Convexity.MemIccZeroOneSub (v.field5 x)
  eqZero : ∀ x, v.field5 x (v.ν 0) = 0
  smulEq : ∀ (t : ℝ≥0) x p, v.field5 (t • x) p = t * v.field5 x p
  smul3 : ∀ (g : ProjectiveVarieties) x p, v.field5 (g • x) (g • p) = v.field5 x p
  sub8 : ∀ x y p q, (v.field5 x p - v.field5 y p) - (v.field5 x q - v.field5 y q) ≤ dist x y * dist p q
  inner_Le : ∀ x z, inner_ x z ≤ v.field5 x (v.ν z)
  distPowLeDistPow : ∀ x p, dist p (v.ν x) ^ 2 ≤ dist p (v.ν 0) ^ 2 + nrm x ^ 2 - 2 * v.field5 x p
variable (S)
def fn191 (m : ℕ) : Finset Nat.Primes := (m.primeFactors.subtype Nat.Prime :)
abbrev impDefSumMem := ℕ → ∀ ℓ, S.A.X ℓ
def sumMemLog (u : ℕ → ℕ) (n n' : S.impDefSumMem) (i : ℕ) : ℝ :=
  (∑ ℓ ∈ fn191 (u i), Real.log ℓ / (u i).factorization ℓ * dist (n i ℓ) (n' i ℓ) ^ 2) /
    (Real.log (u i) * (S.lam i : ℝ) ^ 2)
def EqZeroAndExistsFilter (u : ℕ → ℕ) (n : S.impDefSumMem) : Prop :=
  (∀ i ℓ, (S.A.pl ℓ).fn269 (n i ℓ) = 0) ∧ ∃ C, ∀ᶠ i in (R.U : Filter ℕ), S.sumMemLog u n (fun _ _ => PosPath.o) i ≤ C
variable {S}
structure SurjExistsAnd (u : ℕ → ℕ) (v : S.MetricSpaceConvexityMulAction) (pt : S.impDefSumMem → v.B) : Prop where
  surj : ∀ p, ∃ n, S.EqZeroAndExistsFilter u n ∧ pt n = p
  field150 : ∀ n n', S.EqZeroAndExistsFilter u n → S.EqZeroAndExistsFilter u n' →
    Tendsto (S.sumMemLog u n n') (R.U : Filter ℕ) (𝓝 (dist (pt n) (pt n') ^ 2))
  projectiveVarietiesEqZeroImp : ∀ (g : ProjectiveVarieties) n, S.EqZeroAndExistsFilter u n → S.EqZeroAndExistsFilter u (fun i ℓ => g i • n i ℓ) ∧ g • pt n = pt fun i ℓ => g i • n i ℓ
  structOneImp : ∀ (x : S.X) y, S.Struct41 y x.1 →
    S.EqZeroAndExistsFilter u (fun i ℓ => (S.A.pl ℓ).eq55 (((u i).factorization ℓ : ℝ≥0) • y i)) ∧
    v.ν x = pt fun i ℓ => (S.A.pl ℓ).eq55 (((u i).factorization ℓ : ℝ≥0) • y i)
  structOneImpEqZeroImp : ∀ (x : S.X) y n, S.Struct41 y x.1 → S.EqZeroAndExistsFilter u n → Tendsto (fun i =>
    (∑ ℓ ∈ fn191 (u i), Real.log ℓ * (S.A.pl ℓ).b (y i) (n i ℓ)) / (Real.log (u i) * (S.lam i : ℝ) ^ 2))
    (R.U : Filter ℕ) (𝓝 (v.field5 x (pt n)))
structure ImpGeZeroStructOne (u : ℕ → ℕ) (v : S.MetricSpaceConvexityMulAction) : Prop where
  fn229 : ∀ (x z : S.X) y y' (ρ ρ' : ℕ → ℕ) (c : ℝ) (t : ℕ → ℚ) (ξ : ℝ≥0), S.Struct41 y x.1 → S.Struct41 y' z.1 →
    (∀ᶠ i in (R.U : Filter ℕ), ProjLine.IntegralIn (y i) (ρ i) ∧ ProjLine.IntegralIn (y' i) (ρ' i) ∧ (ρ i : ℝ) ≤ c * S.lam i ∧
      (ρ' i : ℝ) ≤ c * S.lam i ∧ 1 ≤ |t i|) →
    Tendsto (fun i => Real.log |(t i : ℝ)| / Real.log (u i)) (R.U : Filter ℕ) (𝓝 ξ) →
    Tendsto (fun i => S.d.fn229 (y i) (y' i) (ρ i) (ρ' i) (t i) / ((S.lam i : ℝ) ^ 2 * Real.log (u i)))
      (R.U : Filter ℕ) (𝓝 (v.field5 x (v.ν (ξ • z))))
  col : ∀ (x z : S.X) y y' (c : ℕ) (e : ℝ), S.Struct41 y x.1 → S.Struct41 y' z.1 →
    (∀ᶠ i in (R.U : Filter ℕ), ProjLine.IntegralIn (y i) (c * S.lam i) ∧ ProjLine.IntegralIn (y' i) (c * S.lam i) ∧
      S.d.addSubSum (y i) (y' i) ≤ e * ((S.lam i : ℝ) ^ 2 * Real.log (u i))) →
    ∀ n, v.field5 x n + v.field5 z n - e ≤ v.field5 (x ⊞ z) n
end ImpImp5

end CoreLib.NSAbsFinEq
