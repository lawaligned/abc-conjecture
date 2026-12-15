module

public import Arithmetic.CoreLib.ModP.ExistsFinSystemLift

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace CoreLib.ModP.NSAux15
open MetricCone Convexity
variable {Γ Δ Θ : Type} [AddCommGroup Γ] [AddCommGroup Δ] [AddCommGroup Θ]

private theorem aux238 (φ : Γ →+ Δ) (hφ : Function.Surjective φ) : ∃ (s : Δ → Γ) (ψ : Γ → φ.ker),
    (∀ x, s (φ x) + ψ x = x) ∧ (∀ x (k : φ.ker), ψ (x + k) = k + ψ x) ∧ Function.Bijective fun x => (ψ x, φ x) := by
  obtain ⟨s, hs⟩ := hφ.hasRightInverse
  have ker : ∀ k : φ.ker, φ k = 0 := fun k => k.2
  refine ⟨s, fun x => ⟨x - s (φ x), by simp [hs _]⟩, fun x => by simp, fun x k => Subtype.ext ?_,
    fun x y e => ?_, fun ⟨k, a⟩ => ⟨k + s a, ?_⟩⟩
  · simp only [map_add, ker, add_zero, AddSubgroup.coe_add]
    abel
  · obtain ⟨e₁, e₂⟩ := Prod.ext_iff.1 e
    exact sub_left_injective ((congrArg Subtype.val e₁).trans (congrArg (y - s ·) e₂.symm))
  · simp [ker, hs _]

variable [Fintype Γ] [Fintype Δ] [Fintype Θ] {E E' : Omega → Γ}
omit [AddCommGroup Γ] [AddCommGroup Δ] [AddCommGroup Θ] in
private theorem isUniform_comp_and_indep (hE : IsUniform E) {ψ : Γ → Θ} {φ : Γ → Δ} (bij : Function.Bijective fun x => (ψ x, φ x))
    {Λ : Type} {Z : Omega → Λ} (h : Indep Z E) : IsUniform (ψ ∘ E) ∧ Indep (ψ ∘ E) (paired Z (φ ∘ E)) := by
  have parts : IsUniform (paired (ψ ∘ E) (φ ∘ E)) := hE.comp (cardDiv (Equiv.ofBijective _ bij))
  exact ⟨parts.aux165, ((h.mono (fun _ _ e => e) fun _ _ e => congrArg (fun x => (ψ x, φ x)) e).eq520 parts.aux451).2⟩

variable {K : Type} [Field K] {W : FieldSystem K} [W.IsDense]
theorem condProj_smul_ofRV_eq_gt_add_eq {φ : Γ →+ Δ} (hφ : Function.Surjective φ) {χ : Γ →+ Θ} (hχ : Function.Surjective χ) {μ : Γ →+ Γ}
    (maps : ∀ x, χ x = 0 → φ (μ x) = 0) (field49 : ∀ y, φ y = 0 → ∃ x, χ x = 0 ∧ μ x = y) (hE : IsUniform (paired E E'))
    (c : ℝ≥0) {y : W.M.F} (hy : DependsOnRV (χ ∘ E') y) : condProj E (c • ofRV W (fun ω => E ω + μ (E' ω)) ⊞₂ y) =
      condProj (φ ∘ E) (c • ofRV W (fun ω => φ (E ω + μ (E' ω))) ⊞₂ y) := by
  classical
  obtain ⟨s, ψ, -, add, bij⟩ := aux238 φ hφ
  obtain ⟨s', ψ', sum, -, x2⟩ := aux238 χ hχ
  let μ' : χ.ker →+ φ.ker := (μ.comp χ.ker.subtype).codRestrict φ.ker fun x => maps x x.2
  have h6 : Function.Surjective μ' := fun y =>
    let ⟨x, hx, e⟩ := field49 y y.2
    ⟨⟨x, hx⟩, Subtype.ext e⟩
  obtain ⟨u', x3⟩ := isUniform_comp_and_indep hE.snd x2 hE.aux451
  have high : Indep (fun ω => ψ (E ω + μ (E' ω))) (paired E (χ ∘ E')) := by
    convert ((x3.mono (fun _ _ e => congrArg μ' e) fun _ _ e => e).eq_gt (u'.comp (cardDiv2 μ' h6))
      fun a => Equiv.addRight (ψ (a.1 + μ (s' a.2)))).2 using 2 with ω
    conv_lhs => rw [← sum (E' ω), map_add, ← add_assoc]
    exact add _ (μ' (ψ' (E' ω)))
  have low : FactorsThru (fun ω => φ (E ω + μ (E' ω))) (paired (χ ∘ E') (φ ∘ E)) := fun ω ω' e => by
    obtain ⟨e₁, e₂⟩ := Prod.ext_iff.1 e
    have := maps (E' ω - E' ω') (by rw [map_sub]; exact sub_eq_zero.2 e₁)
    rw [map_sub, map_sub, sub_eq_zero] at this
    simp only [map_add, this]
    exact congrArg (· + _) e₂
  have f3 : FactorsThru (paired (χ ∘ E') (φ ∘ E)) (paired E (χ ∘ E')) := fun _ _ e =>
    congrArg (fun a => (a.2, φ a.1)) e
  have split : ofRV W (fun ω => E ω + μ (E' ω)) =
      ofRV W (fun ω => ψ (E ω + μ (E' ω))) ⊞₂ ofRV W fun ω => φ (E ω + μ (E' ω)) := by
    rw [← (ofRV_paired_eq_ofRV (high.mono (fun _ _ e => e) fun _ _ e => low _ _ (f3 _ _ e))).1]
    exact ofRV_eq_ofRV3 (fun _ _ e => bij.1 e) fun _ _ e => congrArg (fun x => (ψ x, φ x)) e
  have ind := (isUniform_comp_and_indep hE.aux165 bij (hE.aux451.symm.mono (fun _ _ e => congrArg χ e) fun _ _ e => e)).2
  have x4 := (zeroZero_abs_dependsOnRV_and _).1.smul c _ ((dependsOnRV_ofRV (W := W) (ind.2.1.aux405 low)).mono low)
  have d4 : DependsOnRV (paired (χ ∘ E') (φ ∘ E)) y := hy.mono fun _ _ e => congrArg Prod.fst e
  have fix := (zeroZero_abs_dependsOnRV_and _).1.box _ x4 _ d4
  have inPolar := (inPolar_ofRV3 (W := W) high.1).smul c
  have fix' := (zeroZero_abs_dependsOnRV_and _).1.smul c _ (dependsOnRV_ofRV (W := W) high.1)
  have zero : InPolar (0 : W.M.F) := fun u _ => (inner__zero_eq_zero4 u).le
  have drop := condProj_paired_eq_condProj (Z := φ ∘ E) ind (fun _ _ e => congrArg Prod.snd e) zero (zeroZero_abs_dependsOnRV_and _).1.zero fix
  rw [zero_eq10, zero_eq10] at drop
  rw [split, smul_eq_smul, ← (dist_eq_dist_and_eq high inPolar fix' (DependsOnRV.mono x4 f3) (d4.mono f3)).2,
    condProj_eq_condProj4 high (fun _ _ e => congrArg Prod.fst e) inPolar fix' (DependsOnRV.mono fix f3), ← drop]
  exact condProj_eq_condProj (fun _ _ e => bij.1 e) (fun _ _ e => congrArg (fun x => (ψ x, φ x)) e) _

theorem aux_eq_gt_comp {φ : Γ →+ Δ} (hφ : Function.Surjective φ) {y : (Omega → Δ) → W.M.F} (hy : Eqv y) (c : ℝ≥0)
    (hE : IsUniform E) : aux28 W c (fun E => y (φ ∘ E)) E = aux28 W c y (φ ∘ E) := by
  obtain ⟨E', x2, ind⟩ := isUniform_and_indep_of_exists_omega Γ hE.1
  have bal := cardDiv2 φ hφ
  have u : IsUniform (paired E E') := isUniform_paired_iff_isUniform.2 ⟨hE, x2, ind.symm⟩
  have u' : IsUniform (paired (φ ∘ E) (φ ∘ E')) := isUniform_paired_iff_isUniform.2 ⟨hE.comp bal, x2.comp bal,
    ind.symm.mono (fun _ _ e => congrArg φ e) fun _ _ e => congrArg φ e⟩
  have := condProj_smul_ofRV_eq_gt_add_eq (μ := AddMonoidHom.id Γ) hφ hφ (fun _ e => e) (fun y e => ⟨y, e, rfl⟩) u c (hy.dependsOnRV u'.snd)
  rw [aux_eq_condProj_smul (hy.comp bal) c u, aux_eq_condProj_smul hy c u', eq70, eq70 (y _)]
  simpa only [AddMonoidHom.id_apply, map_add, Function.comp_apply] using this

end CoreLib.ModP.NSAux15
