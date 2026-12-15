import Arithmetic.ExplicitBounds.OmegaImpVariable
import Arithmetic.CoreLib.ModP.ToInt
import Arithmetic.CoreLib.ModP.LeBinEntropyPrOfEq
import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
import Mathlib.MeasureTheory.Measure.Real

open MeasureTheory
noncomputable section
namespace ExplicitBounds2
open CoreLib CoreLib.NSAbsFinEq

def FintypeImpOne : Prop := ∀ {σ : Type} [Fintype σ] (Z : σ → omegaImpVariable) (z : σ → ℝ)
  (π : ℝ), LocAndISupMapEqEq Z z π → ∀ Q : σ → ℕ, (∀ α, 1 ≤ Q α) →
  ISupMapEq Z Q (π + ∑ α, if Q α = 1 then 0 else 2 * (Q α : ℝ) / Real.exp (z α))

def FintypeDecidableEqNeZeroImpLoc : Prop := ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (q : ℕ) [NeZero q]
  (Z : σ → omegaImpVariable) (π : ℝ), (∀ α, Loc (Z α)) → ISupMapEq Z (fun _ => q) π →
  ∃ E, IsUniformEqGt q Z E π

def FintypeDecidableEqNeZero : Prop := ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (q : ℕ) [NeZero q]
  (Z : σ → omegaImpVariable) (I K : Finset CoordIdx) (π : ℝ), (∀ α, DependsOn (Z α) (I : Set CoordIdx)) →
  ISupMapEq Z (fun _ => q) π →
  ∃ (E : σ → Omega → ZMod q) (I' : Finset CoordIdx), Disjoint K I' ∧
    (∀ α, DependsOn (E α) ((I : Set CoordIdx) ∪ I')) ∧ IsUniformEqGt q Z E π

def FintypeDecidableEqNeZero6 : Prop := ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (q : ℕ) [NeZero q]
  (Z Z' : σ → omegaImpVariable) (E : σ → Omega → ZMod q) (p π : ℝ), IsUniformEqGt q Z E p → Pred48 Z Z' π →
  IsUniformEqGt q Z' E (p + π)

def FintypeDecidableEqNeZero5 : Prop := ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (q : ℕ) [NeZero q]
  (Z : σ → omegaImpVariable) (E : σ → Omega → ZMod q) (p : ℝ), IsUniformEqGt q Z E p → (∀ α, Loc (Z α)) →
  ∀ g : RenamingGroup, IsUniformEqGt q (permuteDefUpdateEq g Z) (fun α => permute g (E α)) p

def FintypeDecidableEqFintypeDecidableEqNeZero : Prop := ∀ {σ τ : Type} [Fintype σ] [DecidableEq σ] [Fintype τ]
  [DecidableEq τ] (q : ℕ) [NeZero q] (Z : σ → omegaImpVariable) (E : σ → Omega → ZMod q) (p : ℝ)
  (Y : τ → omegaImpVariable) (Φ : (σ → ZMod q) →+ (τ → ZMod q)),
  IsUniformEqGt q Z E p → Function.Surjective Φ →
  (∀ ω, Φ (fun α => (Z α ω : ZMod q)) = fun β => (Y β ω : ZMod q)) →
  IsUniformEqGt q Y (fun β ω => Φ (fun α => E α ω) β) p

def FintypeDecidableEqNeZero2 : Prop := ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (q : ℕ) [NeZero q]
  (Z : σ → omegaImpVariable) (E : σ → Omega → ZMod q) (p : ℝ) (α γ : σ) (β χ : ℤ),
  IsUniformEqGt q Z E p → α ≠ γ → IsUnit (β : ZMod q) →
  IsUniformEqGt q (updateEqGt Z α γ β χ)
    (Function.update E α fun ω => (β : ZMod q) * E α ω + (χ : ZMod q) * E γ ω) p

def FintypeDecidableEqNeZeroImpOmega : Prop := ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (q : ℕ) [NeZero q]
  (Z : σ → omegaImpVariable) (E' : σ → Omega → ZMod q) (p : ℝ) (α γ : σ) (β χ : ℤ), α ≠ γ →
  IsUnit (β : ZMod q) → IsUniformEqGt q (updateEqGt Z α γ β χ) E' p →
  ∃ E, IsUniformEqGt q Z E p ∧
    E' = Function.update E α fun ω => (β : ZMod q) * E α ω + (χ : ZMod q) * E γ ω

def FintypeDecidableEqFintype9 : Prop := ∀ {σ τ : Type} [Fintype σ] [DecidableEq σ] [Fintype τ] [DecidableEq τ]
  (q : ℕ) [NeZero q] (Z : σ → omegaImpVariable) (E : σ → Omega → ZMod q) (p : ℝ), IsUniformEqGt q Z E p →
  ∀ e : τ ↪ σ, IsUniformEqGt q (Z ∘ e) (E ∘ e) p

def FintypeDecidableEqNeZero4 : Prop := ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (q : ℕ) [NeZero q]
  (Z : σ → omegaImpVariable) (E E' : σ → Omega → ZMod q) (p p' : ℝ), IsUniformEqGt q Z E p → IsUniformEqGt q Z E' p' →
  p + p' ≤ 1 / 2 → ∀ α,
  ModP.H (fun ω => E α ω - E' α ω) ≤ Real.binEntropy (p + p') + (p + p') * Real.log q

theorem fintypeImp18 : FintypeImpOne := by
  intro σ _ Z z π ⟨hl, ht⟩ Q hQ
  refine (NSPred7.iSup_map_eq_gt2 hl (fun α => (Q α : ℤ)) (fun α => by exact_mod_cast hQ α)
    (Measure.pi fun α => fn34 (z α))).trans (add_le_add ht ?_)
  refine (iSup_eq_gt_map z Q hQ).trans (Finset.sum_le_sum fun α _ => ?_)
  split_ifs with h1
  · simp only [h1, Nat.cast_one, map_eq_gt_mod, iSup_eq_zero2, le_refl]
  · exact iSup_map_eq_gt_mod_uniformOn_le (z α) (hQ α)

theorem fintypeDecidable26 : FintypeDecidableEqNeZeroImpLoc := by
  intro σ _ _ q _ Z π hl hR
  obtain ⟨E, hU, hp⟩ := NSPred7.zMod_isUniform_eq_gt_of_exists (q := q) hl
  exact ⟨E, hU, hp.trans hR⟩

theorem fintypeDecidable45 : FintypeDecidableEqNeZero := by
  intro σ _ _ q _ Z I K π eqGt5 hR
  obtain ⟨E₀, J, hd, h8, tendstoAtTop⟩ := ModP.disjoint_and_isUniform_and_oneEq (σ → ZMod q) (I ∪ K)
  have d4 : DependsOn E₀ ((I ∪ J : Finset CoordIdx) : Set CoordIdx) :=
    (ModP.NSImpFinSize.dependsOn_set_coordIdx tendstoAtTop).mono (by simp)
  have hZc : DependsOn (fun ω α => (Z α ω : ZMod q)) ((I ∪ J : Finset CoordIdx) : Set CoordIdx) :=
    fun ω ω' e => funext fun α =>
      congrArg (fun z : ℤ => (z : ZMod q)) (eqGt5 α fun i hi => e i (by simp [hi]))
  have h9 : Loc fun ω α => Z α ω % (q : ℤ) :=
    (ModP.Loc.piProd fun α => ⟨I, eqGt5 α⟩).comp fun x α => x α % (q : ℤ)
  have lv : Loc fun ω α => ((E₀ ω α).val : ℤ) := h8.1.comp fun x α => ((x α).val : ℤ)
  obtain ⟨g, hg, hgp⟩ := ModP.renaming_one_and_prOf d4 hZc
    (ε := iSupSetAbs (eqGt12.map fun ω α => Z α ω % (q : ℤ)) (Measure.pi fun _ => uniformOnIcoZero q)) fun A => by
      rw [← NSPred7.map_eq_gt_eq_gt_uniformOn h8, iSup_eq_iSup6]
      have h := (abs_sub_le_iff.1 (abs_real_sub_real (eqGt12.map fun ω α => ((E₀ ω α).val : ℤ))
        (eqGt12.map fun ω α => Z α ω % (q : ℤ)) {c | (fun α => (c α : ZMod q)) ∈ A})).1
      rw [map_measureReal_apply (measurable2 lv) MeasurableSet.of_discrete,
        map_measureReal_apply (measurable2 h9) MeasurableSet.of_discrete] at h
      simpa [prOf] using h
  have fn94 := ModP.NSImpFinSize.dependsOn_permute_set_coordIdx hg d4
  refine ⟨fun α ω => permute g E₀ ω α, J,
    Finset.disjoint_left.2 fun a ha haJ =>
      Finset.disjoint_left.1 hd (Finset.mem_union_right _ ha) haJ,
    fun α ω ω' e => congrFun (fn94 fun i hi => e i (by simpa using hi)) α,
    h8.permute g, (NSPred7.prOf_le_prOf fun ω hω => Function.ne_iff.2 hω).trans (hgp.trans hR)⟩

private theorem prOf_eq_gt_or_le_prOf_add (A B : Omega → Prop) : prOf (fun ω => A ω ∨ B ω) ≤ prOf A + prOf B :=
  (measureReal_mono fun _ h => h).trans (measureReal_union_le {ω | A ω} {ω | B ω})

theorem fintypeDecidable31 : FintypeDecidableEqNeZero6 := by
  intro σ _ _ q _ Z Z' E p π h eqGt5
  refine ⟨h.1, (NSPred7.prOf_le_prOf fun ω ⟨α, hα⟩ => ?_).trans
    ((prOf_eq_gt_or_le_prOf_add _ _).trans (add_le_add h.2 eqGt5))⟩
  by_cases hz : Z α ω = Z' α ω
  · exact Or.inl ⟨α, hz ▸ hα⟩
  · exact Or.inr ⟨α, hz⟩

theorem fintypeDecidable18 : FintypeDecidableEqNeZero5 := by
  intro σ _ _ q _ Z E p h hl g
  have hA : Loc fun ω => ∃ α, E α ω ≠ (Z α ω : ZMod q) :=
    (h.1.1.paired (ModP.Loc.piProd hl)).comp
      fun x : (σ → ZMod q) × (σ → ℤ) => ∃ α, x.1 α ≠ (x.2 α : ZMod q)
  exact ⟨h.1.permute g, (ModP.prOf_permute_eq_prOf g hA).le.trans h.2⟩

theorem fintypeDecidable27 : FintypeDecidableEqFintypeDecidableEqNeZero := by
  intro σ τ _ _ _ _ q _ Z E p Y Φ h hs eqGt5
  refine ⟨h.1.comp (ModP.cardDiv2 Φ hs),
    (NSPred7.prOf_le_prOf fun ω ⟨β, hβ⟩ => ?_).trans h.2⟩
  by_contra hcon
  push Not at hcon
  exact hβ (congrFun ((congrArg Φ (funext hcon)).trans (eqGt5 ω)) β)

theorem fintypeDecidable30 : FintypeDecidableEqNeZero2 := by
  intro σ _ _ q _ Z E p α γ β χ h h6 hu
  have eqGt5 : ∀ ω, NSPred7.fn31 α γ (β : ZMod q) (χ : ZMod q)
      (fun δ => (Z δ ω : ZMod q)) = fun δ => (updateEqGt Z α γ β χ δ ω : ZMod q) := fun ω => by
    funext δ
    by_cases hδ : δ = α
    · subst hδ; simp [NSPred7.fn31, updateEqGt]
    · simp [NSPred7.fn31, updateEqGt, hδ]
  have hE : (Function.update E α fun ω => (β : ZMod q) * E α ω + (χ : ZMod q) * E γ ω) =
      fun δ ω => NSPred7.fn31 α γ (β : ZMod q) (χ : ZMod q) (fun δ' => E δ' ω) δ := by
    funext δ ω
    by_cases hδ : δ = α
    · subst hδ; simp [NSPred7.fn31]
    · simp [NSPred7.fn31, hδ]
  rw [hE]
  exact fintypeDecidable27 q Z E p _ _ h (NSPred7.surjective3 h6 hu _) eqGt5

theorem fintypeDecidable32 : FintypeDecidableEqNeZeroImpOmega := by
  intro σ _ _ q _ Z E' p α γ β χ h6 hu h
  obtain ⟨b', hb'⟩ := hu.exists_right_inv
  have h8 : IsUnit b' := IsUnit.of_mul_eq_one_right _ hb'
  have eqGt5 : ∀ ω, NSPred7.fn31 α γ b' (-(b' * (χ : ZMod q)))
      (fun δ => (updateEqGt Z α γ β χ δ ω : ZMod q)) = fun δ => (Z δ ω : ZMod q) := fun ω => by
    funext δ
    by_cases hδ : δ = α
    · subst hδ
      simp [NSPred7.fn31, updateEqGt, Function.update_apply, h6.symm]
      linear_combination (Z δ ω : ZMod q) * hb'
    · simp [NSPred7.fn31, updateEqGt, hδ]
  refine ⟨fun δ ω => NSPred7.fn31 α γ b' (-(b' * (χ : ZMod q))) (fun δ' => E' δ' ω) δ,
    fintypeDecidable27 q _ E' p Z _ h (NSPred7.surjective3 h6 h8 _) eqGt5, ?_⟩
  funext δ ω
  by_cases hδ : δ = α
  · subst hδ
    simp [NSPred7.fn31, Function.update_apply, h6.symm]
    linear_combination ((χ : ZMod q) * E' γ ω - E' δ ω) * hb'
  · simp [NSPred7.fn31, hδ]

theorem fintypeDecidable6 : FintypeDecidableEqFintype9 := by
  intro σ τ _ _ _ _ q _ Z E p h e
  let Φ : (σ → ZMod q) →+ (τ → ZMod q) := AddMonoidHom.mk' (fun x => x ∘ e) fun _ _ => rfl
  have hs : Function.Surjective Φ := fun y =>
    ⟨Function.extend e y 0, funext fun t => e.injective.extend_apply y 0 t⟩
  exact fintypeDecidable27 q Z E p (Z ∘ e) Φ h hs fun ω => rfl

theorem fintypeDecidable19 : FintypeDecidableEqNeZero4 := by
  intro σ _ _ q _ Z E E' p p' hE h8 hpp α
  have hloc : Loc fun ω => E α ω - E' α ω :=
    ((hE.1.1.comp fun v => v α).paired (h8.1.1.comp fun v => v α)).comp fun x => x.1 - x.2
  have field119 := ModP.le_binEntropy_prOf_eq hloc 0
  rw [ZMod.card] at field119
  set r := prOf fun ω => E α ω - E' α ω ≠ 0
  have hr0 : 0 ≤ r := measureReal_nonneg
  have hr : r ≤ p + p' := by
    refine (NSPred7.prOf_le_prOf fun ω hω => ?_).trans
      ((prOf_eq_gt_or_le_prOf_add _ _).trans (add_le_add hE.2 h8.2))
    by_contra hn
    push Not at hn
    exact hω (by rw [hn.1 α, hn.2 α, sub_self])
  have h9 : Real.binEntropy r ≤ Real.binEntropy (p + p') :=
    Real.binEntropy_strictMonoOn.monotoneOn ⟨hr0, by norm_num; linarith⟩
      ⟨hr0.trans hr, by norm_num; linarith⟩ hr
  have h10 : 0 ≤ Real.log q := Real.log_nonneg (by exact_mod_cast NeZero.one_le)
  nlinarith [mul_le_mul_of_nonneg_right hr h10]

end ExplicitBounds2
