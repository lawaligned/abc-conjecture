import Arithmetic.E.NSIsUniformP.CondProjSmulOfRV

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.E.NSIsUniformP
open CoreLib CoreLib.ModP CoreLib.ModP.NSIsValid MetricCone

def OmegaImpOmega : Prop := ∀ {Γ Δ Θ : Type} {T : Omega → Γ} {Z : Omega → Δ} {E : Omega → Θ}, Indep T Z → Loc E →
  ∃ g : Ren, permute g T = T ∧ Indep (paired (permute g E) T) Z

def FactPrimeNeZeroModPSystemLam : Prop := ∀ {p : ℕ} [Fact p.Prime] [NeZero p] {field54 : ModPSystem p} {n : ℕ} {lam η e : ℝ} {Γ Δ : Type}
  (S : Struct63 field54 n lam η) {Z : Omega → Γ} {T : Omega → Δ} {y : S.W.M.F} {r : field54.M.F}, Loc Z → Loc T → DependsOnRV T y →
  (∀ g : Ren, permute g Z = Z → dist r (S.fn271 (g • y)) ≤ e) → dist r (S.fn271 (condProj Z y)) ≤ e

def FactPrimeNeZero4 : Prop := ∀ {p : ℕ} [Fact p.Prime] [NeZero p] {W : ModPSystem p} [W.IsDense] {Γ Δ : Type} [Fintype Γ]
  [AddCommGroup Γ] {x y : (Omega → Γ) → W.M.F} {Z : Omega → Δ} {f : Δ → Γ} {z : W.M.F} {a b : ℝ}, Eqv x → EqvIsUniformImp y → DependsOnRV Z z →
  IsUniformPairedImp a x y → IsUniformImpIndep b y Z f z → IsUniformImpIndep (2 * a + 2 * b) x Z f z

def FactPrimeNeZero23 : Prop := ∀ {p : ℕ} [Fact p.Prime] [NeZero p] {W : ModPSystem p} [W.IsDense] {n j : ℕ} {l ρ : ℝ≥0}
  {t J η : ℝ} {D : ImpGeZeroImpOmega W} (L : Zero4 D η l), LeSumAdd p n l (mulSubDiv η l) (upperEndToNNRealDefToNNGe η l) t J → ModP.Struct39 p η l → j < n →
  1 ≤ ρ → EqvIsAndEqvIs l (mulSubDiv η l) (upperEndToNNRealDefToNNGe η l) t (ofRVPDigitZero (L.G j)) (L.G j) (L.q j) ∧
    EqvIsUniformImp (aux28 W l fun E => ρ • L.q j E) ∧ Le (aux28 W l fun E => ρ • L.q j E) fun E => l • L.G (j + 1) E

def FactPrimeNeZero22 : Prop := ∀ {p : ℕ} [Fact p.Prime] [NeZero p] {W : ModPSystem p} [W.IsDense] {n j : ℕ} {l ρ : ℝ≥0}
  {t J η η' : ℝ} {D : ImpGeZeroImpOmega W} (L : Zero4 D η' l), LeSumAdd p n l (mulSubDiv η l) (upperEndToNNRealDefToNNGe η l) t J → ModP.Struct39 p η l →
  ModP.Struct39 p η' l → 1 ≤ ρ → η = η' + 2 / ρ → j < n →
  ∃ q, EqvIsAndEqvIs l (mulSubDiv η l) (upperEndToNNRealDefToNNGe η l) t (L.G (j + 1)) (L.G j) q ∧ Le (fun E => l • L.G (j + 1) E) fun E => ρ • q E

def FactPrimeNeZero18 : Prop := ∀ {p : ℕ} [Fact p.Prime] [NeZero p] {W : ModPSystem p} [W.IsDense] {j : ℕ} (θ : ℝ≥0)
  {y : OmegaImpZMod W (j + 1)} {y' : OmegaImpZMod W j}, 7 ≤ p → Eqv y → Eqv y' → ∃ y₄, EqvAndIsUniform θ y y' y₄

def FactPrimeNeZero12 : Prop := ∀ {p : ℕ} [Fact p.Prime] [NeZero p] {W : ModPSystem p} [W.IsDense] {j : ℕ} {l θ R : ℝ≥0} {t d π : ℝ}
  {x y q y₄ : OmegaImpZMod W (j + 1)} {x' y' : OmegaImpZMod W j}, 7 ≤ p → EqvIsAndEqvIs l θ R t x x' q → Eqv y → Eqv y' → EqvAndIsUniform θ y y' y₄ →
  0 ≤ t → (∀ E E₂, IsUniform (paired E E₂) → nrm (projAbsRenSmul (eqGtAddMul θ y y' E E₂)) ≤ π) →
  (IsUniformPairedImp d (fun E => l • x E) y → IsUniformPairedImp d (fun E => l • x' E) y' → IsUniformPairedImp (6 * d + 2 * √(20 * l * t * π)) q y₄) ∧
  (IsUniformPairedImp d y (fun E => l • x E) → IsUniformPairedImp d y' (fun E => l • x' E) → IsUniformPairedImp (6 * d + 2 * √(20 * l * t * π)) y₄ q)

def FactPrimeNeZero27 : Prop := ∀ {p : ℕ} [Fact p.Prime] [NeZero p] {W : ModPSystem p} [W.IsDense] {j : ℕ} {l : ℝ≥0} {d η η' ν : ℝ}
  {D : ImpGeZeroImpOmega W} (L : Zero4 D η l) (L' : Zero4 D η' l) {y : OmegaImpZMod W j}, ModP.Struct39 p η l → ModP.Struct39 p η' l →
  j * logRatio η ≤ 1 → j * logRatio η' ≤ 1 → Eqv y → IsUniformPairedImp d (fun E => l • L'.G j E) y → (IsUniformPairedImp d y fun E => l • L.G j E) →
  (∀ E, IsUniform E → nrm (projAbsRenSmul (y E)) ≤ ν) → ∀ E, IsUniform E →
  dist (y E) (l • L'.G j E) ^ 2 ≤ l ^ 2 * (j * (logRatio η - logRatio η')) + (d + ν) * (4 * l + (d + ν))

def FactPrimeNeZero25 : Prop := ∀ {p : ℕ} [Fact p.Prime] [NeZero p] {W : ModPSystem p} [W.IsDense] {j : ℕ} {c : ℝ≥0} {x x' : OmegaImpZMod W j},
  EqvIsUniformImp x → (Le x fun E => c • ofRV W E) → EqvIsUniformImp x' → ∀ A₁ A₂, IsUniform (paired A₁ A₂) → ∀ s : ℤ,
  pre c x (addMul A₁ A₂ s) ⊞₂ pre c x' A₂ =
    c • ofRV W (paired (pDigit p 0 ∘ A₁) (pDigit p 0 ∘ A₂)) ⊞₂ (x (addMul (divZModPow p j ∘ A₁) (divZModPow p j ∘ A₂) s) ⊞₂ x' (divZModPow p j ∘ A₂))

def FactPrimeNeZero20 : Prop := ∀ {p : ℕ} [Fact p.Prime] [NeZero p] {W : ModPSystem p} [W.IsDense] {j : ℕ} {c : ℝ≥0} {x : OmegaImpZMod W j},
  EqvIsUniformImp x → (Le x fun E => c • ofRV W E) →
  EqvIsUniformImp (pre c x) ∧ Le (pre c x) (fun E => c • ofRV W E) ∧ ∀ x', EqvIsUniformImp x' → Le x x' → Le (pre c x) (pre c x')

def FactPrimeNeZero9 : Prop := ∀ {p : ℕ} [Fact p.Prime] [NeZero p] {W : ModPSystem p} [W.IsDense] {j : ℕ} {l θ R : ℝ≥0} {t : ℝ}
  {x q : OmegaImpZMod W (j + 1)} {x' : OmegaImpZMod W j}, 7 ≤ p → θ + R = 3 * l → EqvIsAndEqvIs l θ R t x x' q →
  EqvIsAndEqvIs l θ R t (ofRVPDigitZero x) (ofRVPDigitZero x') (pre R q)

def FactPrimeNeZero19 : Prop := ∀ {p : ℕ} [Fact p.Prime] [NeZero p] {W : ModPSystem p} [W.IsDense] {j : ℕ} {l R ρ : ℝ≥0} {q : OmegaImpZMod W j},
  l ≤ ρ * R → EqvIsUniformImp q → ∀ E, IsUniform E → aux28 W l (fun E => ρ • pre R q E) E = pre l (aux28 W l fun E => ρ • q E) E

def FactPrimeNeZero24 : Prop := ∀ {p : ℕ} [Fact p.Prime] [NeZero p] {W : ModPSystem p} [W.IsDense] {j : ℕ} {l : ℝ≥0} {η : ℝ}
  {D : ImpGeZeroImpOmega W} (L : Zero4 D η l) (E : Omega → ZMod (p ^ j)), IsUniform E → aux33 L j j E = ofRV W E

def FactPrimeNeZero26 : Prop := ∀ {p : ℕ} [Fact p.Prime] [NeZero p] {W : ModPSystem p} [W.IsDense] {n i j : ℕ} {l ρ : ℝ≥0}
  {t J η : ℝ} {D : ImpGeZeroImpOmega W} (L : Zero4 D η l), LeSumAdd p n l (mulSubDiv η l) (upperEndToNNRealDefToNNGe η l) t J → ModP.Struct39 p η l → 1 ≤ ρ →
  i ≤ j → j < n → ∃ q, EqvIsAndEqvIs l (mulSubDiv η l) (upperEndToNNRealDefToNNGe η l) t (aux33 L (i + 1) (j + 1)) (aux33 L i j) q ∧
    EqvIsUniformImp (aux28 W l fun E => ρ • q E) ∧ Le (aux28 W l fun E => ρ • q E) fun E => l • aux33 L i (j + 1) E

def FactPrimeNeZero2 : Prop := ∀ {p : ℕ} [Fact p.Prime] [NeZero p] {W : ModPSystem p} [W.IsDense] {j Q : ℕ} [NeZero Q] {Δ : Type}
  (l : ℝ≥0) {J m : ℝ} {Z : Omega → Δ} {x : Δ → ZMod Q} {a : W.M.F}, LocIsUniformComp Z x a j m J → ∃ Y : OmegaImpZMod W j, EqvAndIsUniformImpIndep Z x a l Y

def FactPrimeNeZeroModPSystemIsDense : Prop := ∀ {p : ℕ} [Fact p.Prime] [NeZero p] {W : ModPSystem p} [W.IsDense] {n j Q : ℕ} [NeZero Q] {Δ : Type}
  {l θ R : ℝ≥0} {t J m d : ℝ} {Z : Omega → Δ} {x : Δ → ZMod Q} {a : W.M.F} {Y : OmegaImpZMod W j}, LeSumAdd p n l θ R t J → j ≤ n →
  LocIsUniformComp Z x a j m J → EqvAndIsUniformImpIndep Z x a l Y → Pred38 Z x a j m J d → ∀ V : Omega → ℤ, Indep V Z → (∀ ω, 2 * |(V ω : ℝ)| ≤ m) →
  ∀ E, IsUniform E → prOf (fun ω => E ω ≠ zModDefOmega _ V ω) ≤ J⁻¹ ^ 4 → dist (condProjSmulOfRV Z x a l V) (Y E) ≤ d + 1

def FactPrimeNeZero : Prop := ∀ {p : ℕ} [Fact p.Prime] [NeZero p] {W : ModPSystem p} [W.IsDense] {n j Q : ℕ} [NeZero Q] {Δ : Type}
  {l θ R : ℝ≥0} {t J m d : ℝ} {Z : Omega → Δ} {x : Δ → ZMod Q} {a : W.M.F} {Y : OmegaImpZMod W j}, LeSumAdd p n l θ R t J → j ≤ n →
  LocIsUniformComp Z x a j m J → EqvAndIsUniformImpIndep Z x a l Y → Pred38 Z x a j m J d → IsUniformPairedImp (d + 1) Y fun E => l • ofRV W E

def FactPrimeNeZero3 : Prop := ∀ {p : ℕ} [Fact p.Prime] [NeZero p] {W : ModPSystem p} [W.IsDense] {n j Q : ℕ} [NeZero Q] {Δ : Type}
  {l θ R : ℝ≥0} {t J m d : ℝ} {Z : Omega → Δ} {x : Δ → ZMod Q} {a : W.M.F} {Y r : OmegaImpZMod W j}, LeSumAdd p n l θ R t J → j ≤ n →
  LocIsUniformComp Z x a j m J → EqvAndIsUniformImpIndep Z x a l Y → EqvIsUniformImp r → (Le r fun E => l • ofRV W E) → Pred53 Z x a r d → IsUniformPairedImp (d + 1) r Y

def FactPrimeNeZero5 : Prop := ∀ {p : ℕ} [Fact p.Prime] [NeZero p] {W : ModPSystem p} [W.IsDense] {n j Q : ℕ} [NeZero Q] {Δ : Type}
  {l θ R ρ : ℝ≥0} {t J m d ν : ℝ} {Z : Omega → Δ} {x : Δ → ZMod Q} {a : W.M.F} {Y q : OmegaImpZMod W j}, LeSumAdd p n l θ R t J →
  j ≤ n → LocIsUniformComp Z x a j m J → EqvAndIsUniformImpIndep Z x a l Y → EqvIsUniformImp q → 1 ≤ ρ → (∀ E, IsUniform E → nrm (q E) ≤ 2 * ρ * l * t) →
  EqvIsUniformImp (aux28 W l q) → OmegaImpIndep Z x a q m J d → (∀ E, IsUniform E → nrm (projAbsRenSmul (Y E)) ≤ ν) →
  IsUniformPairedImp (d + 1 + 2 * √(6 * ρ * l * t * ν)) Y (aux28 W l q)

def FactPrimeNeZero11 : Prop := ∀ {p : ℕ} [Fact p.Prime] [NeZero p] {W : ModPSystem p} [W.IsDense] {n j Q : ℕ} [NeZero Q]
  {l θ R : ℝ≥0} (ρ : ℝ≥0) {t J m e : ℝ} {X : Omega → ZMod Q} {a : W.M.F} {y : OmegaImpZMod W j}, LeSumAdd p n l θ R t J → j ≤ n →
  LocIsUniformComp X id a j m J → Eqv y → (p : ℝ) ^ n ≤ m →
  (∀ E : Omega → ZMod (p ^ n), IsUniform E → prOf (fun ω => E ω ≠ zModDefOmega _ (toInt X) ω) ≤ J⁻¹ ^ 4 / 2 → dist a (y.up n E) ≤ e) →
  Pred38 X id (ρ • a) j m J (2 * ρ * e) ∧
  (∀ (r : OmegaImpZMod W j) (c : ℝ), Eqv r → Le r (fun E => l • ofRV W E) → IsUniformPairedImp c r (fun E => ρ • y E) →
    Pred53 X id (ρ • a) r (c + 2 * ρ * e + 1)) ∧
  ∀ (q : OmegaImpZMod W j) (b : ℝ), IsUniformPairedImp b y q → OmegaImpIndep X id (ρ • a) (fun E => ρ • q E) m J (ρ * (b + 2 * e))

def FactPrimeNeZero8 : Prop := ∀ {p : ℕ} [Fact p.Prime] [NeZero p] {W : ModPSystem p} [W.IsDense] {n : ℕ} {l θ R : ℝ≥0} {t J η : ℝ}
  {D : ImpGeZeroImpOmega W} (L : Zero4 D η l) {q : ℕ → ℕ} [∀ i, NeZero (q i)] (c : PosPath n q) {I : Finset CoordIdx},
  LeSumAdd p n l θ R t J → ModP.Struct39 p η l → (∀ i < n, (q (i + 1) : ℝ) * J ^ 45 ≤ q i) → (∀ i, 2 ≤ q i) →
  (∀ i < n, c.name i ∈ I) →
  Pred43 L c I 0 (toNNRealDefAddMul η l • ofRV W fun ω (i : Fin n) => c.X i ω)

def FactPrimeNeZero15 : Prop := ∀ {p : ℕ} [Fact p.Prime] [NeZero p] {W : ModPSystem p} [W.IsDense] {σ Γ : Type} [Fintype σ] [DecidableEq σ]
  {Z : σ → Omega → Γ} {x : σ → W.M.F} {s : Finset σ} {i : σ}, LocAndPrOf Z → (∀ α, InPolar (x α) ∧ DependsOnRV (Z α) (x α)) → i ∈ s →
  bigSum s x = x i ⊞₂ bigSum (s.erase i) x

def FactPrimeNeZero6 : Prop := ∀ {p : ℕ} [Fact p.Prime] [NeZero p] {W : ModPSystem p} [W.IsDense] {n j k : ℕ} {l : ℝ≥0} {η : ℝ} {Δ : Type}
  {D : ImpGeZeroImpOmega W} (L : Zero4 D η l) {c : Fin k → ℤ} {E : Omega → ZMod (p ^ n)} {Z : Omega → Δ} {y : Fin k → W.M.F},
  ModP.Struct39 p η l → j ≤ n → (Function.Injective fun i => (c i : ZMod p)) → IsUniform E → Indep E Z → (∀ v, DependsOnRV Z (y v)) →
  ∀ (α : ℝ≥0) (s : ℤ), eqGt5 p c (fun v => α • (L.G j).up n E ⊞₂ y v) s = ((k : ℝ≥0) * α) • (L.G j).up n E ⊞₂ eqGt5 p c y s

def FactPrimeNeZero7 : Prop := ∀ {p : ℕ} [Fact p.Prime] [NeZero p] {W : ModPSystem p} [W.IsDense] {n j k : ℕ} {l : ℝ≥0} {η : ℝ} {Δ : Type}
  {D : ImpGeZeroImpOmega W} (L : Zero4 D η l) {c : Fin k → ℤ} {E₁ E₂ : Omega → ZMod (p ^ n)} {Z : Omega → Δ} {y : Fin k → W.M.F}
  {x : ℤ → W.M.F}, ModP.Struct39 p η l → j < n → 3 ≤ k → (Function.Injective fun i => (c i : ZMod p)) →
  IsUniform (paired E₁ E₂) → Indep (paired E₁ E₂) Z → (∀ v, DependsOnRV Z (y v)) →
  (∀ s, x s = toNNRealDefAddMul η l • (L.G (j + 1)).up n (addMul E₁ E₂ s) ⊞₂ toNNRealDefAddMul η l • (L.G j).up n E₂) → ∀ s : ℤ,
  eqGt5 p c (fun v => x (c v) ⊞₂ y v) s = eqGt5 p c (fun v => x (c v)) s ⊞₂ eqGt5 p c y s ∧
    dist (eqGt5 p c (fun v => x (c v)) s) ((k : ℝ≥0) • x s) ^ 2 = upperEnd η l ^ 2 - lo η l ^ 2

def eqCastSuccAdd {N n : ℕ} (E : Omega → Fin (n + 1) → ZMod N) (i : Fin n) (v : ℤ) : Omega → Fin n → ZMod N :=
  fun ω a => if a = i then E ω a.castSucc + v * E ω i.succ else E ω a.castSucc

def FactPrimeNeZero17 : Prop := ∀ {p : ℕ} [Fact p.Prime] [NeZero p] {W : ModPSystem p} [W.IsDense] {n k : ℕ} {l : ℝ≥0} {t η : ℝ}
  {Δ : Type} {D : ImpGeZeroImpOmega W} (L : Zero4 D η l) {c : Fin k → ℤ} {E : Omega → Fin (n + 1) → ZMod (p ^ n)} {Z : Omega → Δ}
  {y : Fin k → W.M.F} (i : Fin n), ModP.Struct39 p η l → 0 < t → η ≤ t⁻¹ ^ 2 → 3 ≤ k → (l : ℝ) ≤ k →
  (Function.Injective fun a => (c a : ZMod p)) → IsUniform E → Indep E Z → (∀ v, DependsOnRV Z (y v)) →
  dist ((k : ℝ≥0)⁻¹ • eqGt5 p c (fun v => eqGt11 L n (eqCastSuccAdd E i (c v)) ⊞₂ y v) 0)
    (eqGt11 L n (eqCastSuccAdd E i 0) ⊞₂ (k : ℝ≥0)⁻¹ • eqGt5 p c y 0) ≤ 2 / t

def FactPrimeNeZero14 : Prop := ∀ {p : ℕ} [Fact p.Prime] [NeZero p] {W : ModPSystem p} [W.IsDense] {n : ℕ} {l θ R : ℝ≥0}
  {t J η δ : ℝ} {D : ImpGeZeroImpOmega W} (L : Zero4 D η l) {q : ℕ → ℕ} [∀ i, NeZero (q i)] (c : PosPath n q) {I : Finset CoordIdx}
  {u : W.M.F} (i : Fin n) (v : ℕ) {E : Omega → Fin (n + 1) → ZMod (p ^ n)}, LeSumAdd p n l θ R t J → ModP.Struct39 p η l →
  (∀ i < n, (q (i + 1) : ℝ) * J ^ 45 ≤ q i) → (∀ i, 2 ≤ q i) → (∀ i ≤ n, c.name i ∈ I) → DependsOnRV (coordsOn I) u →
  Pred43 L c I δ u → (v : ℝ) ≤ J ^ 40 → IsUniform E → Indep E (coordsOn I) →
  dist (eqGt11 L n (eqCastSuccAdd (fun ω a => E ω a + zModDefOmega _ (toInt (c.X a)) ω) i v) ⊞₂ (c.box i).g v • u)
    (eqGt11 L n (eqCastSuccAdd E i v) ⊞₂ (c.box i).g v • u) ≤ δ + 1 / 2

def FactPrimeNeZero10 : Prop := ∀ {p : ℕ} [Fact p.Prime] [NeZero p] {W : ModPSystem p} [W.IsDense] {n k : ℕ} {l θ R : ℝ≥0}
  {t J η δ : ℝ} {D : ImpGeZeroImpOmega W} (L : Zero4 D η l) {q : ℕ → ℕ} [∀ i, NeZero (q i)] (c : PosPath n q) {I : Finset CoordIdx}
  {u : W.M.F} (i : Fin n) (v : Fin k → ℕ), LeSumAdd p n l θ R t J → ModP.Struct39 p η l →
  (∀ i < n, (q (i + 1) : ℝ) * J ^ 45 ≤ q i) → (∀ i, 2 ≤ q i) → η ≤ t⁻¹ ^ 2 → (∀ i ≤ n, c.name i ∈ I) → DependsOnRV (coordsOn I) u →
  Pred43 L c I δ u → 3 ≤ k → (l : ℝ) ≤ k → (∀ a, (v a : ℝ) ≤ J ^ 40) → (Function.Injective fun a => (v a : ZMod p)) →
  DependsOnRV (coordsOn I) ((k : ℝ≥0)⁻¹ • eqGt5 p (fun a => (v a : ℤ)) (fun a => (c.box i).g (v a) • u) 0) ∧
    Pred43 L c I (δ + 2) ((k : ℝ≥0)⁻¹ • eqGt5 p (fun a => (v a : ℤ)) (fun a => (c.box i).g (v a) • u) 0)

def FactPrimeNeZero13 : Prop := ∀ {p : ℕ} [Fact p.Prime] [NeZero p] {W : ModPSystem p} [W.IsDense] {n : ℕ} {l θ R : ℝ≥0}
  {t J m η δ e : ℝ} {D : ImpGeZeroImpOmega W} (L : Zero4 D η l) {q : ℕ → ℕ} [∀ i, NeZero (q i)] (c : PosPath n q) {I : Finset CoordIdx}
  {u : W.M.F}, LeSumAdd p n l θ R t J → ModP.Struct39 p η l → (∀ i < n, (q (i + 1) : ℝ) * J ^ 45 ≤ q i) →
  (∀ i, 2 ≤ q i) → (∀ i < n, c.name i ∈ I) → c.name n ∉ I → DependsOnRV (coordsOn I) u → Pred43 L c I δ u →
  (∀ k : Fin n, dist ((c.box k).g p • u) u ≤ e) → m * J ^ 5 ≤ q n → (n : ℝ) ≤ J → ∀ (i : Fin n) (x : _ → ZMod (q i)),
  x ∘ coordsOn (insert (c.name n) I) = c.X i →
  Pred38 (coordsOn (insert (c.name n) I)) x ((l / toNNRealDefAddMul η l) • u) (n - i) m J (4 * n * e) ∧
    Pred53 (coordsOn (insert (c.name n) I)) x ((l / toNNRealDefAddMul η l) • u) (fun E => l • L.G (n - i) E) (2 * δ)

end Arithmetic2.E.NSIsUniformP
