import Arithmetic.E.NSIsUniformP.EqCastSuccAdd
import Arithmetic.NSDef.FinsetMemPow

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.E.NSIsUniformP
open CoreLib CoreLib.ModP MetricCone
open Arithmetic2.NSDef (Def2 fn284 invPow invPowDefDef fn75)

def FieldCharZeroFinSystem : Prop := ∀ {K : Type} [Field K] [CharZero K] {M : FinSystem.{0} K} {k m' R : ℕ} (z : ℕ → M.F) {r : ℝ},
  0 < k → 0 < m' → (∀ s, ProjLine.IntegralIn (z s) R) → (∀ s, nrm (z s) = r) →
  ∃ (v : Fin k → ℕ) (E : ProjLine.Data2 M k), (∀ a, 1 ≤ v a ∧ v a ≤ k * m') ∧
    (∀ a, E.g a = castMat K !![1, -(v a : ℤ); 0, 1]) ∧ (∀ a, E.z a = z (v a)) ∧ (∀ a, E.R a = R) ∧
    (𝔼 s : Fin (k * m'), dist (z (s + 1)) ((k : ℝ≥0)⁻¹ • E.eqGtTheoremPred.eq20 (((s : ℕ) + 1 : ℕ), 1)) ^ 2) ≤
      r ^ 2 - nrm ((k : ℝ≥0)⁻¹ • E.eqGtTheoremPred.eq20 (0, 1)) ^ 2 + 4 * r ^ 2 / k

section Defs
variable [K : Def2] {A : GlobalSystem} (d : DegreeFn A) (n a : ℕ)
def mulPowMulToNNRealDef (s : Sc) : ℝ≥0 := (8 * n * fn284 s ^ (2 * a)).toNNReal
def addDivMulPow (s : Sc) : ℝ := invPow s + 2 / mulPowMulToNNRealDef n a s
def mul2 (s : Sc) : ℝ := fn284 s ^ (2 * a + 2)
def mulAddMul2 (s : Sc) : ℝ := invPowDefDef s ((4 * a + 4) * (n + 1) + 1)
def fn119 (s : Sc) : ℝ := mulAddMul2 n a s * s.lam / fn284 s
abbrev size (s : Sc) (i : ℕ) : ℕ := s.fn65 n 10 (3 * n + 51 - i)
structure Pred6 (s : Sc) : Prop where
  order : 1 ≤ n
  accuracy : 1 ≤ a
  exponent : (12 * a + 12) * (n + 1) + 9 ≤ K.al
  ok : Def2.IsValid s
variable {n}
structure ImpGeLowZero {s : Sc} (𝒮 : Arithmetic2.NSDef.fn2 A n 10 s) where
  D : ∀ p, ImpGeZeroImpOmega (𝒮 p).W
  low : ∀ p, Zero4 (D p) (invPow s) s.eq24
  high : ∀ p, Zero4 (D p) (addDivMulPow n a s) s.eq24
  link : ∀ p j, (𝒮 p).T.G j = ((low p).G j).up n
variable {a} {s : Sc} {𝒮 : Arithmetic2.NSDef.fn2 A n 10 s} (T : ImpGeLowZero a 𝒮)
structure Struct43 (c : PosPath n (size n s)) (I : Finset CoordIdx) (u : A.M.F) (uo : ∀ p, (𝒮 p).W.M.F) (R B ς e δ : ℝ) : Prop where
  rat : IsRat d u R B
  mem : ∀ i < n, c.name i ∈ I
  fix : ∀ p, DependsOnRV (coordsOn I) (uo p)
  good : AlmostAll ς fun p => dist (A.pushforwardEqRes p.1 u) ((𝒮 p).fn271 (uo p)) ≤ e ∧ Pred43 (T.low p) c I δ (uo p)
def ExistsEqvAnd (k j : ℕ) : Prop := ∃ y : ∀ p, OmegaImpZMod (𝒮 p).W j, (∀ p, Eqv (y p)) ∧
  (AlmostAll (9 * mul2 a s ^ k * mulAddMul2 n a s) fun p =>
    IsUniformPairedImp (mul2 a s ^ k * √(fn284 s * mulAddMul2 n a s) * s.lam) (fun E => s.eq24 • (T.low p).G j E) (y p) ∧
    IsUniformPairedImp (mul2 a s ^ k * √(fn284 s * mulAddMul2 n a s) * s.lam) (y p) (fun E => s.eq24 • aux33 (T.high p) (j - k) j E) ∧
    ∀ E, IsUniform E → nrm (projAbsRenSmul (y p E)) ≤ 2 * (mul2 a s ^ k * mulAddMul2 n a s * s.lam)) ∧
  ∀ V, Pred4 s n 10 V → (∀ ω, |(V ω : ℝ)| ≤ s.fn65 n 10 (2 * n + 50 - k)) →
    ∃ u, IsRat d u (6 * mul2 a s ^ k * s.lam * fn284 s ^ 2) (3 * mul2 a s ^ k * s.lam ^ 255) ∧
      Arithmetic2.NSDef.Eq20 𝒮 (9 * mul2 a s ^ k * mulAddMul2 n a s) (mul2 a s ^ k * mulAddMul2 n a s * s.lam) u (fun p => (y p).up n) V
end Defs

def DefPredImpPrimeWindowLeSum : Prop := ∀ [Def2] {n a : ℕ} {s : Sc} [NSDef.Pred12 (n : ℝ)] [NSDef.Pred12 ((10 : ℕ) : ℝ)], Pred6 n a s →
  ∀ p : PrimeWindow 10 s.J, LeSumAdd p.1 n s.eq24 (mulSubDiv (addDivMulPow n a s) s.eq24) (upperEndToNNRealDefToNNGe (addDivMulPow n a s) s.eq24) (fn284 s) s.J ∧
    ModP.Struct39 p.1 (invPow s) s.eq24 ∧ ModP.Struct39 p.1 (addDivMulPow n a s) s.eq24 ∧ ((p.1 : ℕ) : ℝ) ^ n ≤ s.fn65 n 10 1

def DefPredImp : Prop := ∀ [Def2] {n a : ℕ} {s : Sc} [NSDef.Pred12 (n : ℝ)] [NSDef.Pred12 ((10 : ℕ) : ℝ)], Pred6 n a s →
  1 ≤ mulPowMulToNNRealDef n a s ∧ 202 * (mulPowMulToNNRealDef n a s : ℝ) ≤ mul2 a s ∧ fn284 s ^ 6 ≤ mulAddMul2 n a s ^ 3 * s.lam ∧
    mul2 a s ^ (n + 1) * √(fn284 s * mulAddMul2 n a s) = 1 ∧ n * (logRatio (addDivMulPow n a s) - logRatio (invPow s)) ≤ invPowDefDef s a ^ 2 / 4 ∧
    n * logRatio (addDivMulPow n a s) ≤ 1 ∧ (∀ k, 2 * (s.fn65 n 10 k : ℝ) * s.J ^ 45 ≤ s.fn65 n 10 (k + 1)) ∧
    400 * n * Real.log (size n s 0) ≤ fn284 s ^ 2

def DefGlobalSystemDegreeFn3 : Prop := ∀ [Def2] {A : GlobalSystem} {d : DegreeFn A} {C : ℝ} {n a : ℕ} {s : Sc} [NSDef.Pred12 (n : ℝ)] [NSDef.Pred12 ((10 : ℕ) : ℝ)] [NSDef.Pred12 C]
  {𝒮 : Arithmetic2.NSDef.fn2 A n 10 s} (T : ImpGeLowZero a 𝒮) {c : PosPath n (size n s)} {I : Finset CoordIdx} {u : A.M.F}
  {uo : ∀ p, (𝒮 p).W.M.F} {R B ς e δ : ℝ}, d.Struct65 C → Pred6 n a s → Struct43 d T c I u uo R B ς e δ →
  R ≤ 2 * s.lam * fn284 s ^ 2 → B ≤ s.J → nrm u ≤ 3 / 2 * s.lam * fn284 s → c.name n ∉ I → ∀ i : Fin n,
  ∃ (Ψ : ℝ) (u' : A.M.F) (h6 : ∀ p, (𝒮 p).W.M.F),
    Struct43 d T c (insert (c.name n) I) u' h6 (R + 4) (B + s.lam ^ 4) (ς + 2 * s.lamInvPow 3) (e + 5) (δ + 2) ∧
    nrm u' ^ 2 ≤ nrm u ^ 2 - Ψ + 23 * s.lam * fn284 s ^ 2 ∧
    AlmostAll (ς + 2 * s.lamInvPow 3) fun p => dist ((c.box i).g p.1 • uo p) (uo p) ≤ 3 * √Ψ + 2 * e + 5

def DefGlobalSystemDegreeFn5 : Prop := ∀ [Def2] {A : GlobalSystem} {d : DegreeFn A} {C : ℝ} {n a : ℕ} {s : Sc} [NSDef.Pred12 (n : ℝ)] [NSDef.Pred12 ((10 : ℕ) : ℝ)] [NSDef.Pred12 C]
  {𝒮 : Arithmetic2.NSDef.fn2 A n 10 s} (T : ImpGeLowZero a 𝒮), d.Struct65 C → Pred6 n a s →
  ∃ (c : PosPath n (size n s)) (I : Finset CoordIdx) (u : A.M.F) (uo : ∀ p, (𝒮 p).W.M.F),
    Struct43 d T c I u uo (2 * s.lam * fn284 s ^ 2) (s.lam ^ 5) (mulAddMul2 n a s) (fn119 n a s) (fn119 n a s) ∧ c.name n ∉ I ∧
    AlmostAll (mulAddMul2 n a s) fun p => ∀ i, dist ((c.box i).g p.1 • uo p) (uo p) ≤ 6 * fn119 n a s

def DefGlobalSystemDegreeFnPredNeZero : Prop := ∀ [Def2] {A : GlobalSystem} {d : DegreeFn A} {C : ℝ} {n a : ℕ} {s : Sc} [NSDef.Pred12 (n : ℝ)] [NSDef.Pred12 ((10 : ℕ) : ℝ)] [NSDef.Pred12 C]
  {𝒮 : Arithmetic2.NSDef.fn2 A n 10 s} {Δ : Type} {k j Q : ℕ} [NeZero Q] {Z : Omega → Δ} {x : Δ → ZMod Q}
  {v : A.M.F} {R B ς e δ : ℝ} {b : ∀ p, (𝒮 p).W.M.F} {Y : ∀ p, OmegaImpZMod (𝒮 p).W j}, d.Struct65 C → Pred6 n a s →
  1 ≤ k → k ≤ 2 * n + 50 → j ≤ n → Q ≤ size n s 0 → IsRat d v R B → R ≤ s.lam ^ 2 → B ≤ s.J →
  (∀ p, LocIsUniformComp Z x (b p) j (2 * s.fn65 n 10 k) s.J) → (∀ p, EqvAndIsUniformImpIndep Z x (b p) s.eq24 (Y p)) →
  (AlmostAll ς fun p => dist (A.pushforwardEqRes p.1 v) ((𝒮 p).fn271 (b p)) ≤ e ∧ Pred38 Z x (b p) j (2 * s.fn65 n 10 k) s.J δ) →
  (AlmostAll (ς + 3 * s.lamInvPow 1) fun p => ∀ E, IsUniform E → nrm (projAbsRenSmul (Y p E)) ≤ e + δ + 5) ∧
  ∀ V, Pred4 s n 10 V → (∀ ω, |(V ω : ℝ)| ≤ s.fn65 n 10 k) →
    ∃ u, IsRat d u (R + s.lam * fn284 s ^ 2 + 2) (B + s.lam ^ 138) ∧
      Arithmetic2.NSDef.Eq20 𝒮 (ς + 2 * s.lamInvPow 1) (e + δ + 4) u (fun p => (Y p).up n) V

def DefGlobalSystemDegreeFnPredBox : Prop := ∀ [Def2] {A : GlobalSystem} {d : DegreeFn A} {C : ℝ} {n a : ℕ} {s : Sc} [NSDef.Pred12 (n : ℝ)] [NSDef.Pred12 ((10 : ℕ) : ℝ)] [NSDef.Pred12 C]
  {𝒮 : Arithmetic2.NSDef.fn2 A n 10 s} {k j : ℕ} (B : Box (s.fn65 n 10 k) (s.fn65 n 10 1)) {θ : ℝ≥0}
  {v v' : A.M.F} {R D ς e : ℝ} {y y₄ : ∀ p, OmegaImpZMod (𝒮 p).W (j + 1)} {y' : ∀ p, OmegaImpZMod (𝒮 p).W j}, d.Struct65 C →
  Pred6 n a s → 2 ≤ k → k ≤ 2 * n + 50 → j < n → θ ≤ 2 * s.lam → IsRat d v R D → IsRat d v' R D →
  3 * R ≤ s.lam ^ 2 → 3 * D ≤ s.J → 30 ≤ e → (∀ p, Eqv (y p) ∧ Eqv (y' p)) → (∀ p, EqvAndIsUniform θ (y p) (y' p) (y₄ p)) →
  Arithmetic2.NSDef.Eq20 𝒮 ς e v (fun p => (y p).up n) (toInt B.X) → Arithmetic2.NSDef.Eq20 𝒮 ς e v' (fun p => (y' p).up n) (toInt B.Y) →
  ∃ (u : A.M.F) (b : ∀ p, (𝒮 p).W.M.F), IsRat d u (6 * R + 4 * s.lam * fn284 s ^ 2) (6 * D + 2 * s.lam ^ 255) ∧
    (∀ p, DependsOnRV B.permuteVariableFact (b p)) ∧ AlmostAll (2 * ς + s.lamInvPow 1) fun p => dist (A.pushforwardEqRes p.1 u) ((𝒮 p).fn271 (b p)) ≤ 7 * e ∧
      (∀ E E₂, IsUniform (paired E E₂) → nrm (projAbsRenSmul (eqGtAddMul θ (y p) (y' p) E E₂)) ≤ 19 * e) ∧
      ∀ E : Omega → ZMod ((p.1 : ℕ) ^ n), IsUniform E → prOf (fun ω => E ω ≠ zModDefOmega _ (toInt B.permuteVariableFact) ω) ≤ s.J⁻¹ ^ 4 / 2 →
        dist (b p) ((y₄ p).up n E) ≤ 12 * e

def DefGlobalSystemDegreeFnPredImpGe : Prop := ∀ [Def2] {A : GlobalSystem} {d : DegreeFn A} {C : ℝ} {n a : ℕ} {s : Sc} [NSDef.Pred12 (n : ℝ)] [NSDef.Pred12 ((10 : ℕ) : ℝ)] [NSDef.Pred12 C]
  {𝒮 : Arithmetic2.NSDef.fn2 A n 10 s} (T : ImpGeLowZero a 𝒮), d.Struct65 C → Pred6 n a s →
  ∀ j ≤ n, ExistsEqvAnd d T 0 j

def DefGlobalSystemDegreeFn9 : Prop := ∀ [Def2] {A : GlobalSystem} {d : DegreeFn A} {C : ℝ} {n a : ℕ} {s : Sc} [NSDef.Pred12 (n : ℝ)] [NSDef.Pred12 ((10 : ℕ) : ℝ)] [NSDef.Pred12 C]
  {𝒮 : Arithmetic2.NSDef.fn2 A n 10 s} (T : ImpGeLowZero a 𝒮), d.Struct65 C → Pred6 n a s →
  ∀ k j, k ≤ j → j < n → ExistsEqvAnd d T k (j + 1) → ExistsEqvAnd d T k j → ExistsEqvAnd d T (k + 1) (j + 1)

def DefGlobalSystemDegreeFn6 : Prop := ∀ [Def2] {A : GlobalSystem} {d : DegreeFn A} {C : ℝ} {n a : ℕ} {s : Sc} [NSDef.Pred12 (n : ℝ)] [NSDef.Pred12 ((10 : ℕ) : ℝ)] [NSDef.Pred12 C]
  {𝒮 : Arithmetic2.NSDef.fn2 A n 10 s} (T : ImpGeLowZero a 𝒮), d.Struct65 C → Pred6 n a s →
  ∀ j ≤ n, ExistsEqvAnd d T j j → ∀ V : Omega → ℤ, Pred4 s n 10 V → (∀ ω, |(V ω : ℝ)| ≤ s.fn65 n 10 (ex n j)) →
  ∃ y, IsRat d y (fn284 s + 1) (s.lam ^ 256) ∧ Arithmetic2.NSDef.Eq20 𝒮 (invPowDefDef s a) (invPowDefDef s a) y (fun p => (𝒮 p).T.G j) V

end Arithmetic2.E.NSIsUniformP
