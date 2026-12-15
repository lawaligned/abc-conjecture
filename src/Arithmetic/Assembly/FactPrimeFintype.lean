import Arithmetic.Assembly.FinSystemZeroFpbarVarTDep

open Filter MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.Assembly
open CoreLib CoreLib.FinSystem CoreLib.LatticeSystem
open CoreLib.JetTheory (Term)
open CoreLib.JetTheory.TransferProp (Fpbar Def2 fn61 Eq6 Zero3 Struct20 Struct39 StructLtIsUniform WittPtFpbarImp one11 fn216 numAtoms)
open CoreLib.JetTheory.Jet (Mon VarT Alg TruncJets intPt weightEqGt SurjLeImp wtLE wtLT vanishAt indWt ev)

def FactPrimeNeZero21 : Prop := ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : ModP.ModPSystem p) (n : ℕ)
  (ζ : NSAbsFinEq.Struct71 W n) (κ : ℝ) (B : Type) [Fintype B] [DecidableEq B] (j : B → ℕ)
  (E : B × Bool → ModP.Omega → ZMod (p ^ n)) (d : StructLtIsUniform ζ κ j E), ∃ X : ImpSubUnit p W.M j κ, X.toStruct20 = d.geodPt
def FactPrimeFintype7 : Prop := ∀ (p : ℕ) [Fact p.Prime] (B : Type) [Fintype B] [DecidableEq B] (j : B → ℕ) (c : ℕ)
  (η : ℝ), 0 < η → ∃ s : ℕ, ∀ (M : FinSystem.{0} (Fpbar p)) (w : Zero3 M j c), Nonempty (FinSystemZeroFpbarLiftSub w s η)
def FactPrimeFintype10 : Prop := ∀ (p : ℕ) [Fact p.Prime] (B : Type) [Fintype B] [DecidableEq B] (j : B → ℕ)
  (Ω : FinSystem.{0} (Fpbar p)) (κ : ℝ) (X : Struct20 p Ω j κ) (P : Struct39) (D : ℕ) (G : Eq6 (X.Pred34 P) (B → ℕ)),
  (∀ H : Set (B → ℕ), G.aux36 H = X.translate P (X.C.cell {ω | ∃ h ∈ H, ∀ β, Struct20.fn24 (p := p) P D ω β = h β})) →
  ∀ S, X.C.Pred37 S → G.Pred3 (X.translate P S)
def FactPrimeFintype6 : Prop := ∀ (p : ℕ) [Fact p.Prime] (B : Type) [Fintype B] [DecidableEq B] (j : B → ℕ)
  (Ω : FinSystem.{0} (Fpbar p)) (κ : ℝ) (X : Struct20 p Ω j κ) (P : Struct39) (c : ℕ) (η : ℝ), 0 < η →
  ∀ᶠ D in atTop, WittPtFpbarImp X D c → Nonempty (FinSystemZeroFpbarLiftSubRelDim X P D η)
def FactPrimeFintype11 : Prop := ∀ (p : ℕ) [Fact p.Prime] (ι : Type) [Fintype ι] [DecidableEq ι] (dep : ι → ℕ),
  ∃ π e, SurjLeImp p dep (Fpbar p) π e ∧ ∀ (Ω : FinSystem.{0} (Fpbar p)) (κ : ℝ) (X : Struct20 p Ω (one11 dep) κ) (P : Struct39) (D : ℕ) (η : ℝ),
    0 ≤ P.R + P.Δ → Fintype.card (VarT dep) * (P.R + P.Δ + 2) < p → FinSystemZeroFpbarLiftSubRelDim X P D η → Nonempty (Dep X P η e)
def FactPrimeFintype2 : Prop := ∀ (p : ℕ) [Fact p.Prime] (ι : Type) [Fintype ι] [DecidableEq ι] (dep : ι → ℕ)
  (Z : FinSystemZeroFpbarVarTDep p dep), (∀ (a : Mon dep) t u, Z.G.π u * Z.ϱ (MvPolynomial.monomial a 1) * Z.G.π t ≠ 0 →
    ∀ ω : ι → ℝ, sumOneMul p ω u = sumOneMul p ω t + weightEqGt p ω a) ∧
  ∀ φ, MvPolynomial.constantCoeff φ = 1 → IsUnit (Z.ϱ φ)
def FactPrimeFintype4 : Prop := ∀ (p : ℕ) [Fact p.Prime] (ι : Type) [Fintype ι] [DecidableEq ι] (dep : ι → ℕ)
  (Z : FinSystemZeroFpbarVarTDep p dep) (h : ℕ), Nonempty (Z.Struct54 h)
def FactPrimeFintype8 : Prop := ∀ (p : ℕ) [Fact p.Prime] (B : Type) [Fintype B] [DecidableEq B] (j : B → ℕ)
  (Ω N : FinSystem.{0} (Fpbar p)) (κ η r : ℝ) (X : Struct20 p Ω j κ) (P : Struct39) (G : Eq6 N (B → ℕ)) (τ : (B → ℕ) → B → ℝ)
  (L : LiftSubUnit X P η G τ r) (S S' : Ω.Sub Unit), S ≤ X.M P →
  (X.fn272 P ≤ S → X.fn272 P ≤ S' → S' ≤ X.M P → |ModularVal.rel S S' - ModularVal.rel (L.lift S) (L.lift S')| ≤ η ∧
    ModularVal.rel (L.lift (S ⊔ S')) (L.lift S ⊔ L.lift S') ≤ 2 * η) ∧
  (S' ≤ S → dimOf (L.lift S) - dimOf (L.lift S') ≤ dimOf S - dimOf S' + η)
def StructImpEq : Prop := ∀ (b n : ℕ) (a e σ : ℝ) (P : Struct39), Struct23 b n a e σ → P = fn110 b n a e σ →
  80 * b ≤ P.Δ ∧ 8 * P.Δ ≤ P.N ∧ 2 * b * P.Δ = e * P.N ∧ 24 * P.N ≤ σ ∧ 3 * σ ≤ P.A ∧ 8 * b * (P.A * P.N) ≤ σ ^ 2 ∧
    1000 * b * n ≤ σ ∧ b * (P.R + P.Δ + 2) < σ ^ 3
def FintypeImpFinset : Prop := ∀ (B : Type) [Fintype B] (j : B → ℕ) (σ c w : ℝ) (T : Finset B), 0 < σ → 0 ≤ w → T.Nonempty →
  (fn61 j (σ ^ 2)).real {ω | c ≤ ∑ β ∈ T, (ω β).1 ∧ ∑ β ∈ T, (ω β).1 ≤ c + w} ≤ 2 / 5 * w / σ
def FintypeDecidableEqDepImpStruct : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (n : ℕ) (a e σ : ℝ) (P : Struct39),
  (∀ l, dep l ≤ n) → Struct23 (Fintype.card (VarT dep)) n a e σ → P = fn110 (Fintype.card (VarT dep)) n a e σ →
  ∃ v : ℝ, 2 * prodVarTExp dep n a e ≤ v ∧
    v ≤ (fn61 (one11 dep) (σ ^ 2)).real (P.interAbsZero ∩ {ω | ∀ β, P.Δ + 6 ≤ P.y ω β ∧ P.y ω β < 2 * P.Δ}) ∧
    (∀ I : Finset (VarT dep), (fn61 (one11 dep) (σ ^ 2)).real (P.interAbsZero ∩ {ω | ∀ β,
      P.y ω β - (if β ∈ I then (⌈P.N⌉₊ : ℝ) else 0) ∈ Set.Icc P.Δ (2 * P.Δ + 6)}) ≤ 3 * v) ∧
    (fn61 (one11 dep) (σ ^ 2)).real {ω | ∃ β, P.R ≤ (ω β).2} ≤ 1 / σ
def FactPrimeEqGt : Prop := FactPrimeFintype5 fun p _ ι _ _ _ _ _ e _ S _ P => S.X.fn272 P ≤ S.X.Alg P ∧ S.X.Alg P ≤ S.X.M P ∧
  S.Z.G.aux36 {t | (1 + e) * P.N ≤ sumOneMul p 1 t} ≤ S.Z.L.lift (S.X.Alg P) ∧
  S.Z.L.lift (S.X.Alg P) ≤ S.Z.G.aux36 {t | (1 - e) * P.N ≤ sumOneMul p 1 t} ∧
  ∀ (ω : ι → ℝ≥0) (γ : ℝ), (∀ l, ω l ≤ 1) → S.Z.L.lift (fn158 S.X.toStruct20 P (.c ω γ)) ≤
    S.Z.G.aux36 {t | (γ - e) * P.N ≤ sumOneMul p (fun l => ω l) t ∨ (1 - e) * P.N ≤ sumOneMul p 1 t}
def FactPrimeEqGtNonemptyImp : Prop := FactPrimeFintype5 fun _ _ _ _ _ _ _ _ _ σ S b P => ∀ z T (θ : ℝ), T.Nonempty →
  S.Z.eqEq22 (.t z T θ) ≤ S.Z.L.lift (fn158 S.X.toStruct20 P (.t z T θ)) ∧
    ModularVal.rel (S.Z.L.lift (fn158 S.X.toStruct20 P (.t z T θ))) (S.Z.eqEq22 (.t z T θ)) ≤ (18 / 5 * b + 3 / 4) / σ
def FactPrimeEqGtTermConstraint : Prop := FactPrimeFintype5 fun _ _ ι _ _ _ _ _ _ σ S b P => ∀ K : Term (Constraint ι (ι → ℤ)), K.AllAtoms Pred6 →
  (S.X.Alg P ≤ K.eval (fn158 S.X.toStruct20 P) ∧ K.eval (fn158 S.X.toStruct20 P) ≤ S.X.M P) ∧
  K.eval S.Z.eqEq22 ≤ S.Z.L.lift (K.eval (fn158 S.X.toStruct20 P)) ∧
    ModularVal.rel (S.Z.L.lift (K.eval (fn158 S.X.toStruct20 P))) (K.eval S.Z.eqEq22) ≤ numAtoms K * (5 * b / σ)
def FactPrimeDepEqGtFinset : Prop := FactPrimeFintype5 fun p _ _ _ _ dep _ a _ σ S _ P => ∀ (I : Finset (VarT dep)), ∀ β ∉ I,
  dimOf (S.Z.G.aux36 {t | ∀ β', divPowOne p t β' - (if β' ∈ I then (⌈P.N⌉₊ : ℝ) else 0) ∈ Set.Ico (P.Δ + 3) (2 * P.Δ + 3)} ⊓
           Sub.oneComapCompLeft (S.Z.ν β ^ (p ^ β.1.2 * ⌈P.N⌉₊)) ⊥) ≤
    Real.exp (-(a - 1) ^ 2 / 4) * (fn61 (one11 dep) (σ ^ 2)).real (P.interAbsZero ∩ {ω | ∀ β',
      P.y ω β' - (if β' ∈ I then (⌈P.N⌉₊ : ℝ) else 0) ∈ Set.Icc P.Δ (2 * P.Δ + 6)}) +
    (fn61 (one11 dep) (σ ^ 2)).real {ω | ∃ β', P.R ≤ (ω β').2} + 1 / (2 * σ)
def FactPrimeDepEq : Prop := FactPrimeFintype5 fun _ _ _ _ _ dep n a e σ S b P => prodVarTExp dep n a e - 3 / 2 * b / σ ≤
  dimOf (S.Z.box (P.Δ + 3) (2 * P.Δ + 3)) - dimOf (S.Z.box (P.Δ + 3) (2 * P.Δ + 3) ⊓ S.Z.kernel ⌈P.N⌉₊)
def FactPrimeDepEqGtStruct : Prop := FactPrimeFintype5 fun p _ ι _ _ dep _ _ e _ S _ P => ∀ (ρ : S.Z.Struct54 ⌈P.N⌉₊) z
  (K : Term (Constraint ι (ι → ℤ))) (U : S.Z.N.Sub Unit), K.AllAtoms Pred6 → wtLT p dep (Fpbar p) 1 ((1 - e) * P.N) ≤
    absAtomEqGtVanishAt p dep P.N ((1 - e) * P.N) (K.map (fn51 e) ⊓ .atom (.t z Finset.univ (2 * e))) →
  U ≤ S.Z.G.aux36 {t | sumOneMul p 1 t ≤ 2 * e * P.N} → U.mapEnd (S.Z.ϱ (S.E z)) ≤ K.eval S.Z.eqEq22 →
  ∀ a : Mon dep, weightEqGt p 1 a < (1 - e) * P.N → U.mapEnd (ρ.π a) = ⊥
def FactPrimeFintype3 : Prop := ∀ (p : ℕ) [Fact p.Prime] (ι : Type) [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) π E,
  SurjLeImp p dep (Fpbar p) π E → ∀ (N x : ℝ) (z : ι → ℤ) (ws : List (ι → ℤ)) (T : Finset ι), 0 < N → N ≤ p →
  (∀ F ∈ wtLT p dep (Fpbar p) 1 N, (∀ w ∈ ws, F ∈ vanishAt dep (Fpbar p) (intPt p (Fpbar p) w) (indWt T) x) →
    ev (Fpbar p) dep (intPt p (Fpbar p) z) F = 0) →
  E z ∈ (⨆ w ∈ ws, (JetTheory.Jet.restrictSupportAbsWeightEqLeDef p dep (Fpbar p) (indWt T) x).map (LinearMap.mulLeft (Fpbar p) (E w))) ⊔
    JetTheory.Jet.fn100 p dep (Fpbar p) 1 N
def FactPrimeDepEqGtNonempty : Prop := FactPrimeFintype5 fun p _ _ _ _ dep _ _ e σ S b P => ∀ z w ws T T' (x x' : ℝ), T.Nonempty → T ⊆ T' →
  (∀ F ∈ wtLT p dep (Fpbar p) 1 ((1 + e) * P.N), (∀ v ∈ w :: ws, F ∈ vanishAt dep (Fpbar p) (intPt p (Fpbar p) v) (indWt T) (x * P.N)) →
    ev (Fpbar p) dep (intPt p (Fpbar p) z) F = 0) →
  ModularVal.rel (fn158 S.X.toStruct20 P (.t z T' x')) ((atomMapEq w ws T (x + x' + e)).eval (fn158 S.X.toStruct20 P)) ≤ 5 * b / σ
def FactPrimeDepEqGtTerm : Prop := FactPrimeFintype5 fun p _ ι _ _ dep n a e σ S b P => ∀ z T (x : ℝ) (K : Term (Constraint ι (ι → ℤ))),
  T.Nonempty → e ≤ x → K.AllAtoms Pred6 → wtLT p dep (Fpbar p) 1 ((1 - e) * P.N) ≤
    absAtomEqGtVanishAt p dep P.N ((1 - e) * P.N) (K.map (fn51 e) ⊓ .atom (.t z Finset.univ (2 * e))) →
  prodVarTExp dep n a e - (numAtoms K + 1) * (5 * b / σ) ≤
    ModularVal.rel (fn158 S.X.toStruct20 P (.t z T x)) (K.eval (fn158 S.X.toStruct20 P))
def FactPrimeFintype9 : Prop := ∀ (p : ℕ) [Fact p.Prime] (ι : Type) [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (z : ι → ℤ)
  (F G : Alg (Fpbar p) dep) (x : ℝ), ev (Fpbar p) dep (intPt p (Fpbar p) z) F ≠ 0 →
  ∃ H ∈ wtLE p dep (Fpbar p) 1 x, G - F * H ∈ vanishAt dep (Fpbar p) (intPt p (Fpbar p) z) (indWt Finset.univ) x
def FactPrimeFintypeDecidableEqDep : Prop := ∀ (p : ℕ) [Fact p.Prime] (ι V : Type) [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (N e : ℝ)
  (y y' : V → ι → ℤ) (K : Term (Constraint ι V)), (∀ v l, y v l ≡ y' v l [ZMOD (p : ℤ) ^ dep l]) →
  ∀ F ∈ ConstantTuple.absAtomEqGtAbsEq p dep ((1 - e) * N) y K,
    F.1 ∈ absAtomEqGtVanishAt p dep N ((1 - e) * N) (((K.map (absEqGtOneSub e)).map (G.absEqGtAbsEq y')).map (fn51 e))
def FintypeDepImp : Prop := ∀ (ι : Type) [Fintype ι] (dep : ι → ℕ) (n c E : ℕ) (a b F : ℝ), Nonempty ι →
  (∀ l, 0 < dep l ∧ dep l ≤ n) → Fintype.card ι ≤ c → 4 ≤ E → a = mulSqrtLog (c * n) → b = Fintype.card (VarT dep) →
  F = transferBound c n E → 3 ≤ a ∧ 6 * b ≤ Real.exp ((a - 1) ^ 2 / 4) ∧ 2 ≤ F * prodVarTExp dep n a (1 / E) ∧
    320 * b ^ 3 * n * a * E ^ 2 ≤ F

def FactPrimeImpFactPrime15 : Prop := FactPrimeFintype7 → FactPrimeFintype10 → FactPrimeFintype6
def StructImpImpFintypeDecidable : Prop := StructImpEq → FintypeDecidableEqDepImpStruct
def StructImpImpFactPrimeDefEq : Prop := StructImpEq → FactPrimeEqGt
def StructImpImpFactPrime2 : Prop := StructImpEq → FactPrimeFintype2 → FactPrimeFintype8 → FintypeImpFinset → FactPrimeEqGt → FactPrimeEqGtNonemptyImp
def StructImpImpFactPrimeImpFactPrime : Prop := StructImpEq → FactPrimeFintype8 → FactPrimeEqGt → FactPrimeEqGtNonemptyImp → FactPrimeEqGtTermConstraint
def StructImpImpFactPrime : Prop := StructImpEq → FactPrimeFintype8 → FactPrimeDepEqGtFinset
def StructImpImpFintypeDecidableImpFactPrime : Prop := StructImpEq → FintypeDecidableEqDepImpStruct → FactPrimeDepEqGtFinset → FactPrimeDepEq
def StructImpImpFactPrime4 : Prop := StructImpEq → FactPrimeEqGt → FactPrimeDepEqGtStruct
def StructImpImpFactPrime6 : Prop :=
  StructImpEq → FactPrimeFintype2 → FactPrimeFintype8 → FactPrimeEqGt → FactPrimeEqGtNonemptyImp → FactPrimeEqGtTermConstraint → FactPrimeFintype3 → FactPrimeDepEqGtNonempty
def StructImpImpFactPrime5 : Prop := StructImpEq → FactPrimeFintype2 → FactPrimeFintype8 → FactPrimeEqGt → FactPrimeFintype4 → FactPrimeEqGtNonemptyImp → FactPrimeEqGtTermConstraint →
  FactPrimeDepEq → FactPrimeDepEqGtStruct → FactPrimeDepEqGtTerm
def StructImpImpFactPrime3 : Prop := StructImpEq → FactPrimeNeZero21 → FactPrimeFintype6 → FactPrimeFintype11 → FactPrimeDepEqGtNonempty →
  FactPrimeDepEqGtTerm → FactPrimeFintype9 → FactPrimeFintypeDecidableEqDep → FintypeDepImp → TransferProp transferBound

theorem transferProp_transferBound (geodPt : FactPrimeNeZero21) (window : FactPrimeFintype7) (trace : FactPrimeFintype10) (field17 : FactPrimeImpFactPrime15)
    (cells : FactPrimeFintype11) (shift : FactPrimeFintype2) (res : FactPrimeFintype4) (len : FactPrimeFintype8) (scale : StructImpEq)
    (eqGt8 : FintypeImpFinset) (box : StructImpImpFintypeDecidable) (field35 : StructImpImpFactPrimeDefEq) (imp2 : StructImpImpFactPrime2) (word : StructImpImpFactPrimeImpFactPrime)
    (block : StructImpImpFactPrime) (kernel : StructImpImpFintypeDecidableImpFactPrime) (mulTheoremCommEq : StructImpImpFactPrime4) (point : FactPrimeFintype3)
    (upper : StructImpImpFactPrime6) (lower : StructImpImpFactPrime5) (unit : FactPrimeFintype9) (absEqGtOneSub : FactPrimeFintypeDecidableEqDep) (bound : FintypeDepImp)
    (glue : StructImpImpFactPrime3) : TransferProp transferBound :=
  have hf := field35 scale
  have hn := imp2 scale shift len eqGt8 hf
  have hw := word scale len hf hn
  glue scale geodPt (field17 window trace) cells (upper scale shift len hf hn hw point)
    (lower scale shift len hf res hn hw (kernel scale (box scale) (block scale len)) (mulTheoremCommEq scale hf)) unit absEqGtOneSub bound

end Arithmetic2.Assembly
