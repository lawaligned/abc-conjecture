module

public import Arithmetic.CoreLib.ModP.ExistsFinSystemLift
import Arithmetic.CoreLib.ModP.IsUniformTruncModComp
import Arithmetic.CoreLib.ModP.InPolarEqGtZeroFinsetEq

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace CoreLib.ModP
open MetricCone Convexity
variable {p : ℕ} [Fact p.Prime] {W : ModPSystem p}

def fn199 {n : ℕ} (x y : OmegaImpZMod W n) (α : ℝ≥0) : OmegaImpZMod W n := fun E => (1 - α) • x E ⊞₂ α • y E
abbrev OmegaImpZMod.mul {n : ℕ} (c : ℝ≥0) (x : OmegaImpZMod W n) : OmegaImpZMod W n := fun E => c • x E

structure Zero3 (D : ImpGeZeroImpOmega W) (n : ℕ) (η l : ℝ) where
  G : ℕ → OmegaImpZMod W n
  f : ℕ → OmegaImpZMod W n
  q : ℕ → OmegaImpZMod W n
  zeroEqZero : ∀ E, G 0 E = 0
  eqvIs3 : ∀ j ≤ n, EqvIsUniformImp (G j)
  le26 : ∀ j ≤ n, ∀ E E', (∀ ω, (p : ZMod (p ^ n)) ^ j ∣ E ω - E' ω) → G j E = G j E'
  field121 : ∀ j ≤ n, ∀ (β : (ZMod (p ^ n))ˣ) E, IsUniform E → G j (fun ω => β * E ω) = G j E
  field126 : ∀ j j', j ≤ j' → j' ≤ n → Le (G j) (G j')
  ofRV3 : ∀ j ≤ n, Le (G j) (ofRV W)
  inner_OfRV : ∀ j ≤ n, ∀ E, IsUniform E → inner_ (ofRV W E) (G j E) = j * logRatio η ∧ nrm (G j E) ^ 2 = j * logRatio η
  field132 : ∀ j ≤ n, ∀ E, IsUniform E →
    Eq7 (bigSumRangeEq2 W n E) (G j E) (fn244 D n (fun i => if i < j then windowInd η l else 0) E)
  ltIsUniformPairedImp : ∀ j < n, ∀ L L', IsUniform (paired L L') →
    G (j + 1) (fun ω => L ω + p * L' ω) ⊞₂ G j L' = G (j + 1) L ⊞₂ G j L'
  eqvIs : ∀ j < n, EqvIsUniformImp (f j)
  ofRV2 : ∀ j < n, Le (f j) (ofRV W)
  ltIsUniformImpNrmPow : ∀ j < n, ∀ E, IsUniform E → nrm (f j E) ^ 2 = Real.log p + j * logRatio η
  ltZModPow : ∀ j < n, ∀ E E', (∀ ω, (p : ZMod (p ^ n)) ^ (j + 1) ∣ E ω - E' ω) → f j E = f j E'
  field96 : ∀ j < n, Le (f j) (f j)
  eq77 : ∀ j < n, ∀ L L', IsUniform (paired L L') → f j (fun ω => L ω + p * L' ω) ⊞₂ G j L' = f j L ⊞₂ G j L'
  ltAddOne : ∀ j < n, Le (G (j + 1)) (f j)
  ltEqvIs : ∀ j < n, EqvIsUniformImp (q j)
  ltZModPowAddOne : ∀ j < n, ∀ E E', (∀ ω, (p : ZMod (p ^ n)) ^ (j + 1) ∣ E ω - E' ω) → q j E = q j E'
  ltZModPowIsUniformImp : ∀ j < n, ∀ (β : (ZMod (p ^ n))ˣ) E, IsUniform E → q j (fun ω => β * E ω) = q j E
  lt2 : ∀ j < n, Le (q j) (q j)
  field141 : ∀ j < n, Le (q j) fun E => upperEndToNNRealDef η l • ofRV W E
  ltIsUniformImpNrmLe : ∀ j < n, ∀ E, IsUniform E → nrm (q j E) ≤ 2 * l * √(n + 1)
  ltIsUniformPaired2 : ∀ j < n, ∀ L L', IsUniform (paired L L') →
    q j (fun ω => L ω + p * L' ω) ⊞₂ upperEndToNNRealDef η l • G j L' = q j L ⊞₂ upperEndToNNRealDef η l • G j L'
  field142 : ∀ j < n, ∀ α ≤ 1, EqvIsUniformImp (fn199 (G j) (G (j + 1)) α) ∧ Le (fn199 (G j) (G (j + 1)) α) (ofRV W) ∧
    Le (G j) (fn199 (G j) (G (j + 1)) α)
  field134 : ∀ j < n, ∀ α ≤ 1, ∀ α' ≤ 1, ∀ E, IsUniform E →
    inner_ (fn199 (G j) (G (j + 1)) α E) (fn199 (G j) (G (j + 1)) α' E) = (j + α * α') * logRatio η
  field148 : ∀ j < n, ∀ α ≤ 1, ∀ L L', IsUniform (paired L L') →
    fn199 (G j) (G (j + 1)) α (fun ω => L ω + p * L' ω) ⊞₂ G j L' = fn199 (G j) (G (j + 1)) α L ⊞₂ G j L'
  pred_pred_pred_pred : ∀ j < n, ∀ α ≤ 1, ∀ E E', IsUniform (paired E E') → Pred42 (fn199 (G j) (G (j + 1)) α E) ∧ Pred42 (q j E) ∧
    Pred42 (fn199 (G j) (G (j + 1)) α E ⊞₂ G j E') ∧ Pred42 (q j E ⊞₂ upperEndToNNRealDef η l • G j E')
  field149 : ∀ j < n, ∀ x, x = f j ∨ x = G (j + 1) → ∀ E₁ E₂, IsUniform (paired E₁ E₂) →
    let X := fn225 (OmegaImpZMod.mul l.toNNReal x) (OmegaImpZMod.mul l.toNNReal (G j)) E₁ E₂
    (∀ {Δ : Type} (Z : Omega → Δ) (y : OnePoint (ZMod p) → W.M.F) (C : Finset (OnePoint (ZMod p))) s,
      Indep (paired E₁ E₂) Z → (∀ v ∈ C, DependsOnRV Z (y v)) →
      eqGtEq5 p C (fun v => X v ⊞₂ y v) s = eqGtEq5 p C X s ⊞₂ eqGtEq5 p C y s) ∧
    InPolar (eqGtEq5 p (zeroFinsetZMod p) X (6 : ZMod p)) ∧
    zero3 W (fn109 η l) (eqGtEq5 p (zeroFinsetZMod p) X (6 : ZMod p)) = fn225 (q j) (OmegaImpZMod.mul (upperEndToNNRealDef η l) (G j)) E₁ E₂ (6 : ZMod p)
  field166 : ∀ j < n, ∀ ρ : ℝ≥0, 1 ≤ ρ → EqvIsUniformImp (aux28 W l.toNNReal (OmegaImpZMod.mul ρ (q j))) ∧ ∀ E, IsUniform E →
    dist (aux28 W l.toNNReal (OmegaImpZMod.mul ρ (q j)) E) (l.toNNReal • G (j + 1) E) ^ 2 ≤ l ^ 2 / ρ
  ltGeZeroLeImp : ∀ j < n, ∀ c ϱ : ℝ≥0, c ≤ ϱ → ∀ E E' : Omega → ZMod (p ^ n), IsUniform (paired E E') →
    condProj E (c • ofRV W (fun ω => E ω + p * E' ω) ⊞₂ ϱ • G j E') = c • f j E
  geZero2 : ∀ j < n, ∀ α : ℝ≥0, α ≤ 1 → ∀ (C : Finset (OnePoint (ZMod p))) E₁ E₂ s, IsUniform (paired E₁ E₂) →
    2 * Real.exp (logRatio η) ≤ C.card * (α : ℝ) →
    let c : ℝ≥0 := (lo η l).toNNReal
    let x := fun v => c • fn225 (fn199 (G j) (G (j + 1)) α) (G j) E₁ E₂ v
    nrm (eqGtEq5 p C x s) ^ 2 = C.card ^ 2 * nrm (x s) ^ 2 - 2 * C.card * α * lo η l * (upperEnd η l - lo η l) +
      (upperEnd η l ^ 2 - lo η l ^ 2) ∧
    dist (eqGtEq5 p C x s) ((C.card : ℝ≥0) • x s) ^ 2 = upperEnd η l ^ 2 - lo η l ^ 2 ∧
    dist (((C.card : ℝ≥0) * c)⁻¹ • eqGtEq5 p C x s)
      (fn225 (fn199 (G j) (G (j + 1)) (α - (C.card : ℝ≥0)⁻¹)) (fn199 (G j) (G (j + 1)) (C.card : ℝ≥0)⁻¹) E₁ E₂ s) ≤
      η * √(2 * logRatio η) / C.card
  field140 : ∀ j < n, ∀ (C : Finset (OnePoint (ZMod p))) E₁ E₂ s, IsUniform (paired E₁ E₂) → 3 ≤ C.card →
    let Φ := fn225 (q j) (OmegaImpZMod.mul (upperEndToNNRealDef η l) (G j)) E₁ E₂
    dist (eqGtEq5 p C Φ s) ((C.card : ℝ≥0) • Φ s) ≤ 7 * l * √(logRatio η)

open NSAux15 in
private theorem Zero4.le_pow5 [W.IsDense] {D : ImpGeZeroImpOmega W} {η l : ℝ} (h : Struct39 p η l) (T : Zero4 D η l) {n j j' : ℕ}
    (hj : j ≤ j') (hn : j' ≤ n) : Le ((T.G j).up n) ((T.G j').up n) := by
  induction j', hj using Nat.le_induction with
  | base => exact NSAux15.le_pow5 hn (T.good j).flat
  | succ i hi ih =>
    obtain ⟨O, hG', -⟩ := T.step i
    have hi' := i.le_succ.trans hn
    have step := NSAux15.le_pow5 hn ((O.lift_one_zero_add h (T.good i)).mono h (T.good i) hG' le_rfl fun _ _ => zero_le)
    rw [eq313 i.le_succ hn] at step
    exact Le.trans (eqvIs6 (hi.trans hi') (T.good j).eqvIsEqvIsEqvIs).eqv (eqvIs6 hi' (T.good i).eqvIsEqvIsEqvIs)
      (eqvIs6 hn (T.good (i + 1)).eqvIsEqvIsEqvIs).eqv (ih hi') step
namespace NSAux15
variable {j n : ℕ}
private theorem eq423 (x y : OmegaImpZMod W j) (α : ℝ≥0) : fn199 (x.up n) (y.up n) α = (fn199 x y α).up n := rfl
private theorem mul_eq_mul9 (c : ℝ≥0) (x : OmegaImpZMod W j) : OmegaImpZMod.mul c (x.up n) = (OmegaImpZMod.mul c x).up n := rfl

variable [W.IsDense] {D : ImpGeZeroImpOmega W} {η l : ℝ} {G : OmegaImpZMod W j} {O : FinSystemVecNe D η l G} (h : Struct39 p η l) (hG : And3 D η l j G)
  (hj : j + 1 ≤ n) {G' q x : OmegaImpZMod W (j + 1)} {E₁ E₂ : Omega → ZMod (p ^ n)}
include h hG hj
private theorem eq_gt_add_mul_smul_eq_smul {ϱ : ℝ≥0} {γ} (hx : O.Lift ϱ γ x) (hE : IsUniform (paired E₁ E₂)) :
    x.up n (fun ω => E₁ ω + p * E₂ ω) ⊞₂ ϱ • G.up n E₂ = x.up n E₁ ⊞₂ ϱ • G.up n E₂ := by
  rw [← eq313 j.le_succ hj G]
  exact eq_gt_add_mul_eq (y := OmegaImpZMod.mul ϱ (G.up (j + 1))) hj (fun _ _ => hx.shift h hG le_rfl) hE
private theorem pred_and_pred_smul {ϱ : ℝ≥0} {γ} (hx : O.Lift ϱ γ x) (hE : IsUniform (paired E₁ E₂)) :
    Pred42 (x.up n E₁) ∧ Pred42 (x.up n E₁ ⊞₂ ϱ • G.up n E₂) := by
  rw [← eq313 j.le_succ hj G]
  exact hx.pred_pred_pred_pred h hG (O.lift_zero_eq_gt_smul_add_one h hG ϱ) (isUniform_paired_truncMod_comp hj hj hE)
private theorem lift_one_smul_windowInd_and_eq (hG' : O.Lift 1 (windowInd η l) G') {α : ℝ≥0} (hα : α ≤ 1) :
    ∃ x, O.Lift 1 (α • windowInd η l) x ∧ fn199 (G.up n) (G'.up n) α = x.up n :=
  ⟨_, lift_one_smul_windowInd h hG hG' hα, by rw [← eq313 j.le_succ hj G, eq423]; rfl⟩

variable (hG' : O.Lift 1 (windowInd η l) G') (hq : O.Lift (upperEndToNNRealDef η l) (fn235 η l) q)
section Sec95
variable {α α' : ℝ≥0} (hα : α ≤ 1)
include hG' hα
private theorem field142 : EqvIsUniformImp (fn199 (G.up n) (G'.up n) α) ∧ Le (fn199 (G.up n) (G'.up n) α) (ofRV W) ∧
    Le (G.up n) (fn199 (G.up n) (G'.up n) α) := by
  obtain ⟨x, hx, e⟩ := lift_one_smul_windowInd_and_eq h hG hj hG' hα
  rw [e, ← eq313 j.le_succ hj G]
  exact ⟨eqvIs6 hj hx.eqvIsEqvIsEqvIs, ofRV5 hj hx.eqvIsEqvIsEqvIs.eqv (by simpa only [one_smul] using hx.le),
    le_pow5 hj ((O.lift_one_zero_add h hG).mono h hG hx le_rfl fun _ _ => zero_le)⟩
private theorem field134 (hα' : α' ≤ 1) (hE : IsUniform E₁) :
    inner_ (fn199 (G.up n) (G'.up n) α E₁) (fn199 (G.up n) (G'.up n) α' E₁) = (j + α * α') * logRatio η := by
  rw [← eq313 j.le_succ hj G]
  exact inner__one_sub_smul h hG hG' hα hα' (isUniform_truncMod_comp hj hE)
private theorem field148 (hE : IsUniform (paired E₁ E₂)) :
    fn199 (G.up n) (G'.up n) α (fun ω => E₁ ω + p * E₂ ω) ⊞₂ G.up n E₂ = fn199 (G.up n) (G'.up n) α E₁ ⊞₂ G.up n E₂ := by
  obtain ⟨x, hx, e⟩ := lift_one_smul_windowInd_and_eq h hG hj hG' hα
  simpa only [one_smul, e] using eq_gt_add_mul_smul_eq_smul h hG hj hx hE
include hq in
private theorem pred_pred_pred_pred (hE : IsUniform (paired E₁ E₂)) : Pred42 (fn199 (G.up n) (G'.up n) α E₁) ∧ Pred42 (q.up n E₁) ∧
    Pred42 (fn199 (G.up n) (G'.up n) α E₁ ⊞₂ G.up n E₂) ∧ Pred42 (q.up n E₁ ⊞₂ upperEndToNNRealDef η l • G.up n E₂) := by
  obtain ⟨x, hx, e⟩ := lift_one_smul_windowInd_and_eq h hG hj hG' hα
  have sub := pred_and_pred_smul h hG hj hx hE
  rw [one_smul, ← e] at sub
  exact ⟨sub.1, (pred_and_pred_smul h hG hj hq hE).1, sub.2, (pred_and_pred_smul h hG hj hq hE).2⟩
private theorem geZero2 (C : Finset (OnePoint (ZMod p))) (s) (hE : IsUniform (paired E₁ E₂))
    (hC : 2 * Real.exp (logRatio η) ≤ C.card * (α : ℝ)) :
    let c : ℝ≥0 := (lo η l).toNNReal
    let x := fun v => c • fn225 (fn199 (G.up n) (G'.up n) α) (G.up n) E₁ E₂ v
    nrm (eqGtEq5 p C x s) ^ 2 = C.card ^ 2 * nrm (x s) ^ 2 - 2 * C.card * α * lo η l * (upperEnd η l - lo η l) +
      (upperEnd η l ^ 2 - lo η l ^ 2) ∧
    dist (eqGtEq5 p C x s) ((C.card : ℝ≥0) • x s) ^ 2 = upperEnd η l ^ 2 - lo η l ^ 2 ∧
    dist (((C.card : ℝ≥0) * c)⁻¹ • eqGtEq5 p C x s) (fn225 (fn199 (G.up n) (G'.up n) (α - (C.card : ℝ≥0)⁻¹))
      (fn199 (G.up n) (G'.up n) (C.card : ℝ≥0)⁻¹) E₁ E₂ s) ≤ η * √(2 * logRatio η) / C.card := by
  rw [← eq313 j.le_succ hj G, eq423, eq423, eq423, eq_truncMod_comp_truncMod hj, eq_truncMod_comp_truncMod hj]
  exact hG'.omegaImp_add_one h hG (isUniform_paired_truncMod_comp hj hj hE) C hα hC s
end Sec95

include hq
include hG' in
private theorem field149 {x : OmegaImpZMod W n} (hx : x = (ofRVPDigitZero G).up n ∨ x = G'.up n) (hE : IsUniform (paired E₁ E₂)) :
    let X := fn225 (OmegaImpZMod.mul l.toNNReal x) (OmegaImpZMod.mul l.toNNReal (G.up n)) E₁ E₂
    (∀ {Δ : Type} (Z : Omega → Δ) (y : OnePoint (ZMod p) → W.M.F) (C : Finset (OnePoint (ZMod p))) s,
      Indep (paired E₁ E₂) Z → (∀ v ∈ C, DependsOnRV Z (y v)) →
      eqGtEq5 p C (fun v => X v ⊞₂ y v) s = eqGtEq5 p C X s ⊞₂ eqGtEq5 p C y s) ∧
    InPolar (eqGtEq5 p (zeroFinsetZMod p) X (6 : ZMod p)) ∧ zero3 W (fn109 η l) (eqGtEq5 p (zeroFinsetZMod p) X (6 : ZMod p)) =
      fn225 (q.up n) (OmegaImpZMod.mul (upperEndToNNRealDef η l) (G.up n)) E₁ E₂ (6 : ZMod p) := by
  obtain ⟨x', rfl, hx'⟩ : ∃ x' : OmegaImpZMod W (j + 1), x = x'.up n ∧ (x' = ofRVPDigitZero G ∨ x' = G') :=
    hx.elim (⟨_, ·, .inl rfl⟩) (⟨_, ·, .inr rfl⟩)
  obtain ⟨S, hS, hA, lift⟩ := measurableSet_and_window_subset h hG hG' hx'
  have u := isUniform_paired_truncMod_comp hj hj hE
  have low : FactorsThru (paired (truncMod p (j + 1) ∘ E₁) (truncMod p (j + 1) ∘ E₂)) (paired E₁ E₂) := fun _ _ e =>
    congrArg (fun a : ZMod (p ^ n) × ZMod (p ^ n) => (truncMod p (j + 1) a.1, truncMod p (j + 1) a.2)) e
  rw [← eq313 j.le_succ hj G, mul_eq_mul9 _ x', mul_eq_mul9 l.toNNReal (G.up _), mul_eq_mul9 (upperEndToNNRealDef η l), eq_truncMod_comp_truncMod hj, eq_truncMod_comp_truncMod hj]
  exact ⟨fun Z y C s eqGt5 hy => lift.eqGt_eq_gt_eq_gt_smul_add h hG u C (eqGt5.mono low fun _ _ e => e) y hy s, inPolar_eqGt_zeroFinset_eq h hG hq hS hA lift u⟩
private theorem field166 {ρ : ℝ≥0} (hρ : 1 ≤ ρ) (imp2 : ∀ L, IsUniform L →
      dist (aux28 W l.toNNReal (fun E => ρ • q E) L) (l.toNNReal • G' L) ^ 2 ≤ l ^ 2 / ρ) :
    EqvIsUniformImp (aux28 W l.toNNReal (OmegaImpZMod.mul ρ (q.up n))) ∧ ∀ E, IsUniform E →
      dist (aux28 W l.toNNReal (OmegaImpZMod.mul ρ (q.up n)) E) (l.toNNReal • G'.up n E) ^ 2 ≤ l ^ 2 / ρ := by
  have eqv : Eqv (OmegaImpZMod.mul ρ q) := hq.eqvIsEqvIsEqvIs.eqv.smul ρ
  rw [mul_eq_mul9]
  refine ⟨⟨eqv_aux3 (eqv.comp (cardDiv_truncMod_zMod_pow hj)) _, fun E hE => ?_⟩, fun E hE => ?_⟩ <;> rw [aux_eq_aux_truncMod hj eqv _ hE]
  exacts [(O.lift_toNNReal_eq_gt h hG hq hρ).eqvIsEqvIsEqvIs.inPolar _ (isUniform_truncMod_comp hj hE), imp2 _ (isUniform_truncMod_comp hj hE)]
private theorem field140 (C : Finset (OnePoint (ZMod p))) (s) (hE : IsUniform (paired E₁ E₂)) (hC : 3 ≤ C.card) :
    let Φ := fn225 (q.up n) (OmegaImpZMod.mul (upperEndToNNRealDef η l) (G.up n)) E₁ E₂
    dist (eqGtEq5 p C Φ s) ((C.card : ℝ≥0) • Φ s) ≤ 7 * l * √(logRatio η) := by
  rw [← eq313 j.le_succ hj G, mul_eq_mul9, eq_truncMod_comp_truncMod hj]
  exact hq.aux335 h hG (isUniform_paired_truncMod_comp hj hj hE) C hC s
end NSAux15

end CoreLib.ModP
