module

public import Arithmetic.CoreLib.ModP.CondProjSmulOfRVEqGtAddEq

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace CoreLib.ModP.NSAux15
open MetricCone Convexity
variable {p : ℕ} [Fact p.Prime] {W : ModPSystem p} {i j n : ℕ}

def mk'TruncModTheorem (h : j ≤ n) : ZMod (p ^ n) →+ ZMod (p ^ j) := AddMonoidHom.mk' (truncMod p j) (truncMod_add_eq_truncMod h)
theorem surjective_mkTrunc_eq (h : j ≤ n) : Function.Surjective (mk'TruncModTheorem (p := p) h) := fun y =>
  (ZMod.castHom_surjective (pow_dvd_pow p h) y).imp fun x hx => (truncMod_eq_castHom_pow_dvd_pow_zMod_pow h x).trans hx
theorem mkTrunc_eq_zero_iff (h : j ≤ n) (x : ZMod (p ^ n)) : mk'TruncModTheorem h x = 0 ↔ (p : ZMod (p ^ n)) ^ j ∣ x := by
  rw [← map_zero (mk'TruncModTheorem h), ← sub_zero x, ← truncMod_eq_truncMod_iff h, sub_zero]
  rfl
theorem truncMod_zMod_pow_eq (h : j ≤ n) (m : ℕ) : truncMod p j (m : ZMod (p ^ n)) = m := by rw [truncMod_eq_castHom_pow_dvd_pow_zMod_pow h, map_natCast]

variable {E E' : Omega → ZMod (p ^ n)}
theorem isUniform_truncMod_comp (h : j ≤ n) (hE : IsUniform E) : IsUniform (truncMod p j ∘ E) := hE.comp (cardDiv_truncMod_zMod_pow h)
theorem isUniform_paired_truncMod_comp (h : i ≤ n) (h' : j ≤ n) (hE : IsUniform (paired E E')) : IsUniform (paired (truncMod p i ∘ E) (truncMod p j ∘ E')) :=
  isUniform_paired_iff_isUniform.2 ⟨isUniform_truncMod_comp h hE.aux165, isUniform_truncMod_comp h' hE.snd,
    hE.aux451.mono (fun _ _ => congrArg _) fun _ _ => congrArg _⟩
theorem truncMod_comp_eq_gt (h : j ≤ n) (E E' : Omega → ZMod (p ^ n)) :
    (truncMod p j ∘ fun ω => E ω + E' ω) = fun ω => (truncMod p j ∘ E) ω + (truncMod p j ∘ E') ω := funext fun _ => truncMod_add_eq_truncMod h _ _
theorem truncMod_comp_eq_gt_add_zMod_pow (h : j ≤ n) (E E' : Omega → ZMod (p ^ n)) :
    (truncMod p j ∘ fun ω => E ω + (p : ZMod (p ^ n)) * E' ω) =
      fun ω => (truncMod p j ∘ E) ω + (p : ZMod (p ^ j)) * (truncMod p j ∘ E') ω :=
  funext fun _ => by simp only [Function.comp_apply, truncMod_add_eq_truncMod h, truncMod_mul_eq_truncMod h, truncMod_zMod_pow_eq h]

variable {x y : OmegaImpZMod W j}
theorem eq313 (h : i ≤ j) (h' : j ≤ n) (x : OmegaImpZMod W i) : (x.up j).up n = x.up n :=
  funext fun _ => congrArg x (funext fun _ => truncMod_eq_truncMod h h' _)
theorem eq376 (h : j ≤ n) (x : OmegaImpZMod W j) (e : ∀ ω, (p : ZMod (p ^ n)) ^ j ∣ E ω - E' ω) : x.up n E = x.up n E' :=
  congrArg x (funext fun ω => (truncMod_eq_truncMod_iff h _ _).2 (e ω))
theorem eqvIs6 (h : j ≤ n) (hx : EqvIsUniformImp x) : EqvIsUniformImp (x.up n) :=
  ⟨hx.eqv.comp (cardDiv_truncMod_zMod_pow h), fun _ hE => hx.inPolar _ (isUniform_truncMod_comp h hE)⟩
theorem le_pow5 (h : j ≤ n) (le : Le x y) : Le (x.up n) (y.up n) := fun E E' hE => by
  rw [OmegaImpZMod.up, truncMod_comp_eq_gt h]
  exact le _ _ (isUniform_paired_truncMod_comp h h hE)
theorem eq_gt_mul_eq (h : j ≤ n) (hx : ∀ (β : (ZMod (p ^ j))ˣ) E, IsUniform E → x (fun ω => β * E ω) = x E)
    (β : (ZMod (p ^ n))ˣ) (hE : IsUniform E) : x.up n (fun ω => β * E ω) = x.up n E := by
  obtain ⟨β', hβ⟩ := isUnit_truncMod h β.isUnit
  simpa only [OmegaImpZMod.up, Function.comp_def, truncMod_mul_eq_truncMod h, hβ] using hx β' _ (isUniform_truncMod_comp h hE)
theorem eq_gt_add_mul_eq (h : j ≤ n)
    (hx : ∀ L L', IsUniform (paired L L') → x (fun ω => L ω + p * L' ω) ⊞₂ y L' = x L ⊞₂ y L') (hE : IsUniform (paired E E')) :
    x.up n (fun ω => E ω + p * E' ω) ⊞₂ y.up n E' = x.up n E ⊞₂ y.up n E' := by
  rw [OmegaImpZMod.up, truncMod_comp_eq_gt_add_zMod_pow h]
  exact hx _ _ (isUniform_paired_truncMod_comp h h hE)
theorem eq_truncMod_comp_truncMod (h : j ≤ n) (x y : OmegaImpZMod W j) (E₁ E₂ : Omega → ZMod (p ^ n)) :
    fn225 (x.up n) (y.up n) E₁ E₂ = fn225 x y (truncMod p j ∘ E₁) (truncMod p j ∘ E₂) := funext fun s => by
  induction s using OnePoint.rec with
  | infty => rfl
  | coe s =>
    refine congrArg (x · ⊞₂ _) (funext fun ω => ?_)
    simp only [absInftyEq, Function.comp_apply, truncMod_add_eq_truncMod h, truncMod_mul_eq_truncMod h, truncMod_zMod_pow_eq h]

variable [W.IsDense]
theorem eq_gt_smul_ofRV2 (h : j ≤ n) (hx : Eqv x) {ϱ : ℝ≥0} (le : Le x fun E => ϱ • ofRV W E) :
    Le (x.up n) fun E => ϱ • ofRV W E := fun E E' hE => by
  rw [OmegaImpZMod.up, truncMod_comp_eq_gt h]
  exact eq_gt_add_smul hx le (isUniform_truncMod_comp h hE.aux165) (hE.aux451.mono (fun _ _ => congrArg _) fun _ _ e => e) (truncMod p j)
theorem ofRV5 (h : j ≤ n) (hx : Eqv x) (le : Le x (ofRV W)) : Le (x.up n) (ofRV W) := by
  simpa only [one_smul] using eq_gt_smul_ofRV2 h hx (ϱ := 1) (by simpa only [one_smul] using le)
theorem aux_eq_aux_truncMod (h : j ≤ n) (hy : Eqv y) (c : ℝ≥0) (hE : IsUniform E) :
    aux28 W c (y.up n) E = aux28 W c y (truncMod p j ∘ E) :=
  aux_eq_gt_comp (surjective_mkTrunc_eq h) hy c hE
theorem condProj_smul_ofRV_eq {D : ImpGeZeroImpOmega W} {η l : ℝ} (h : Struct39 p η l) {G : OmegaImpZMod W j} (hG : And3 D η l j G) (hn : j + 1 ≤ n)
    {c ϱ : ℝ≥0} (h6 : c ≤ ϱ) (hE : IsUniform (paired E E')) :
    condProj E (c • ofRV W (fun ω => E ω + p * E' ω) ⊞₂ ϱ • G.up n E') = c • (ofRVPDigitZero G).up n E := by
  have hj := j.le_succ.trans hn
  have u := isUniform_paired_truncMod_comp hn hj hE
  have maps : ∀ x, mk'TruncModTheorem hj x = 0 → mk'TruncModTheorem hn (AddMonoidHom.mulLeft (p : ZMod (p ^ n)) x) = 0 := fun x hx => by
    rw [mkTrunc_eq_zero_iff] at hx ⊢
    rw [pow_succ']
    exact mul_dvd_mul_left _ hx
  have field49 : ∀ y, mk'TruncModTheorem hn y = 0 → ∃ x, mk'TruncModTheorem hj x = 0 ∧ AddMonoidHom.mulLeft (p : ZMod (p ^ n)) x = y :=
    fun y hy => by
      obtain ⟨t, rfl⟩ := (mkTrunc_eq_zero_iff hn y).1 hy
      exact ⟨p ^ j * t, (mkTrunc_eq_zero_iff hj _).2 (dvd_mul_right _ _), by rw [pow_succ', mul_assoc]; rfl⟩
  have fix : DependsOnRV (mk'TruncModTheorem hj ∘ E') (ϱ • G.up n E') := (zeroZero_abs_dependsOnRV_and _).1.smul ϱ _ (hG.eqvIsEqvIsEqvIs.eqv.dependsOnRV u.snd)
  have low : (fun ω => mk'TruncModTheorem hn (E ω + AddMonoidHom.mulLeft (p : ZMod (p ^ n)) (E' ω))) =
      fun ω => (truncMod p (j + 1) ∘ E) ω + up p j ((truncMod p j ∘ E') ω) := funext fun ω => by
    rw [Function.comp_apply, Function.comp_apply, ← truncMod_eq_truncMod j.le_succ hn, truncMod_eq_mul]
    exact congrFun (truncMod_comp_eq_gt_add_zMod_pow hn E E') ω
  have drop := condProj_smul_ofRV_eq_gt_add_eq (surjective_mkTrunc_eq hn) (surjective_mkTrunc_eq hj) maps field49 hE c fix
  rw [low] at drop
  exact drop.trans (hG.condProj_smul_ofRV_eq_gt_add_smul h h6 u)

end CoreLib.ModP.NSAux15
