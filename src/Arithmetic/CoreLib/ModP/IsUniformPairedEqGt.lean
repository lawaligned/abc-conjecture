module

public import Arithmetic.CoreLib.ModP.SpanZModLeFirstCoords
public import Arithmetic.CoreLib.MetricCone.BigSumMem

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace CoreLib.ModP
open MetricCone Convexity
variable {p : ℕ} [Fact p.Prime] {W : ModPSystem p} {j : ℕ} 

section IsUniform
variable {Γ Δ : Type} [Fintype Γ] [Fintype Δ] {E E₀ : Omega → Γ} {E' f3 : Omega → Δ}
theorem IsUniform.conj (h₀ : IsUniform E₀) (h : IsUniform E) : ∃ g : Ren, ModP.permute g E₀ = E :=
  conj' h₀.1 h.1 fun c => (h₀.2 c).trans (h.2 c).symm
theorem IsUniform.permute_eq_and_permute_eq (h₀ : IsUniform (paired E₀ f3)) (h : IsUniform (paired E E')) :
    ∃ g : Ren, ModP.permute g E₀ = E ∧ ModP.permute g f3 = E' :=
  let ⟨g, hg⟩ := h₀.conj h
  ⟨g, funext fun ω => congrArg Prod.fst (congrFun hg ω), funext fun ω => congrArg Prod.snd (congrFun hg ω)⟩
theorem IsUniform.aux165 (h : IsUniform (paired E E')) : IsUniform E := (isUniform_paired_iff_isUniform.1 h).1
theorem IsUniform.snd (h : IsUniform (paired E E')) : IsUniform E' := (isUniform_paired_iff_isUniform.1 h).2.1
theorem IsUniform.aux451 (h : IsUniform (paired E E')) : Indep E E' := (isUniform_paired_iff_isUniform.1 h).2.2
theorem IsUniform.swap (h : IsUniform (paired E E')) : IsUniform (paired E' E) := h.comp (cardDiv (Equiv.prodComm Γ Δ))
theorem IsUniform.eq_gt (h : IsUniform (paired E E')) (e : Δ → Γ ≃ Γ) : IsUniform (paired (fun ω => e (E' ω) (E ω)) E') :=
  h.comp (cardDiv (Equiv.prodCongrLeft e))
theorem IsUniform.isUniform_paired_eq_gt2 [AddCommGroup Γ] (h : IsUniform (paired E E')) (κ : Δ → Γ) :
    IsUniform (paired (fun ω => E ω + κ (E' ω)) E') := h.eq_gt fun c => Equiv.addRight (κ c)
theorem IsUniform.isUniform_eq_gt2 {E' : Omega → Γ} (h : IsUniform (paired E E')) : IsUniform fun ω α => ![E, E'] α ω := by
  convert h.comp (cardDiv (finTwoArrowEquiv Γ).symm) using 1
  ext ω α
  fin_cases α <;> rfl
theorem IsUniform.aux324 (h : IsUniform E) : ∃ B : Struct4, B.Is E := by
  obtain ⟨Z, -, ind⟩ := isUniform_and_indep_of_exists_omega Unit h.1
  exact (h.aux426 ind.symm).imp fun _ hB => hB.1

variable {K : Type} [Field K] {W : FieldSystem K} {x y : (Omega → Γ) → W.M.F}
theorem Eqv.inner__eq (hx : Eqv x) (hy : Eqv y) (h₀ : IsUniform E₀) (h : IsUniform E) : inner_ (x E) (y E) = inner_ (x E₀) (y E₀) := by
  obtain ⟨g, rfl⟩ := h₀.conj h
  rw [← hx g _ h₀, ← hy g _ h₀, inner_SmulEqInner_]
theorem Eqv.smul (hx : Eqv x) (c : ℝ≥0) : Eqv fun E => c • x E := fun g E hE => by
  rw [smul_comm, hx g E hE]
theorem Eqv.box (hx : Eqv x) (hy : Eqv y) : Eqv fun E => x E ⊞₂ y E := fun g E hE => by
  rw [smulEqSmul, hx g E hE, hy g E hE]
theorem Le.smul_smul2 [AddCommGroup Γ] (hx : Le x x) {ϱ arg38 : ℝ≥0} (h6 : ϱ ≤ arg38) :
    Le (fun E => ϱ • x E) fun E => arg38 • x E := fun E E' hE => by
  obtain ⟨δ, rfl⟩ := exists_add_of_le h6
  rw [← smul_eq_add_smul6, ← smul_eq_add_smul6, hx.smul ϱ E E' hE]
end IsUniform

open NSAbsEqEq
namespace NSAbsEqZero
theorem pDigit_zero_eq_castHom (x : ZMod (p ^ (j + 1))) :
    pDigit p 0 x = ZMod.castHom (dvd_pow_self p j.succ_ne_zero) (ZMod p) x := by
  simp [pDigit, ZMod.natCast_val]
theorem mapRange_basisVec_vecPow_ne_zero (i : ℕ) : mapRangePDigitZero (basisVec i : VecPow p j) ≠ 0 := by simp [mapRange_basisVec_vecPow_eq_single_one]
theorem isUniform_linForm_absEq4 (g : fn85 p j) (i : ℕ) : IsUniform (linFormEvensAbbrev (absEqGt g i)) := isUniform_linForm2 (mapRange_absEq_ne_zero g i)
theorem isUniform_linForm_basisVec_vecPow (i : ℕ) : IsUniform (linFormEvensAbbrev (basisVec i : VecPow p j)) := isUniform_linForm2 (mapRange_basisVec_vecPow_ne_zero i)
theorem isUniform_paired_linForm_absEq_zero_linForm (g : fn85 p j) : IsUniform (paired (linFormEvensAbbrev (absEqGt g 0)) (linFormEvensAbbrev (absEqGt g 1))) :=
  (isUniform_eq_gt_linForm_absEq g Fin.valEmbedding).comp (cardDiv (finTwoArrowEquiv _))
theorem absEq_zero_eq_and {a b : VecPow p j} (h : LinearIndependent (ZMod p) ![mapRangePDigitZero a, mapRangePDigitZero b]) :
    ∃ g : fn85 p j, absEqGt g 0 = a ∧ absEqGt g 1 = b := by
  have e : (fun i => mapRangePDigitZero (![a, b] i)) = ![mapRangePDigitZero a, mapRangePDigitZero b] := by
    funext i
    fin_cases i <;> rfl
  exact (eq339 ![a, b] (e ▸ h) Fin.valEmbedding).imp fun _ hg => ⟨hg 0, hg 1⟩
end NSAbsEqZero
open NSAbsEqZero
theorem Eqv.evens_smul_linForm_eq {x : OmegaImpZMod W (j + 1)} (hx : Eqv x) (g : fn85 p j) {a : VecPow p j} (ha : mapRangePDigitZero a ≠ 0) :
    fn258 _ evens g • x (linFormEvensAbbrev a) = x (linFormEvensAbbrev (g.1 a)) := by
  rw [hx _ _ (isUniform_linForm2 ha), permute_linForm_eq_linForm_one _ le_pow_add_one2]
theorem Eqv.coordIdx_evens_pred_linForm [W.IsDense] {x : OmegaImpZMod W (j + 1)} (hx : Eqv x) (g : fn85 p j) {i i' : ℕ} (h : i ≠ i') :
    (coordIdxPowAdd evens g i).Pred49 W (x (linFormEvensAbbrev (absEqGt g i'))) := by
  rw [Struct4.Pred49, ← hx.evens_smul_linForm_eq g (mapRange_basisVec_vecPow_ne_zero i'), coordIdxPowAdd, inv_smul_smul]
  refine ((hx.dependsOnRV (isUniform_linForm_basisVec_vecPow i')).supportedIn5 (I := {coordIdx (p ^ (j + 1)) (evens i')}) ?_).offPart ?_
  · rw [linFormEvensAbbrev, linForm_single_one_eq]
    intro ω ω' e
    rw [coordOf, coordOf, e _ (by simp)]
  · rw [Finset.disjoint_singleton]
    exact fun e => h (evens.injective (congrArg Prod.snd e))

namespace NSAbsEqZero
theorem bigSum_eq {X σ : Type} [MetricSpace X] [MetricCone X] [Convexity X] [DecidableEq σ] {a b : σ}
    (hab : a ≠ b) {s : Finset σ} (hs : s ⊆ {a, b}) {u : σ → X} (hu : ∀ i ∉ s, u i = 0) :
    bigSum s u = u a ⊞₂ u b := by
  by_cases ha : a ∈ s <;> by_cases hb : b ∈ s
  · have perm := Finset.toList_insert (s := {b}) (Finset.notMem_singleton.2 hab)
    rw [Finset.toList_singleton, List.perm_pair] at perm
    rw [show s = {a, b} by grind, bigSum]
    rcases perm with e | e <;> simp [e, eq70 (u a)]
  · rw [show s = {a} by grind, bigSum_eq4, hu b hb, zero_eq]
  · rw [show s = {b} by grind, bigSum_eq4, hu a ha, zero_eq10]
  · rw [show s = ∅ by grind, bigSum_empty_eq_zero, hu a ha, hu b hb, zero_eq]
theorem eq_smul3 {X : Type} [MetricSpace X] [MetricCone X] [Convexity X] (n n' : X) (c : ℝ≥0) : fn162 n n' c = c • n := by
  simp [fn162, Real.toNNReal_of_nonpos]
theorem evens_single_add_single_eq (g : fn85 p j) (a b : ℝ≥0) : fn151 W evens g (Finsupp.single 0 (a : ℝ) + Finsupp.single 1 (b : ℝ)) =
    a • ofRV W (linFormEvensAbbrev (absEqGt g 0)) ⊞₂ b • ofRV W (linFormEvensAbbrev (absEqGt g 1)) := by
  rw [fn151, bigSum_eq zero_ne_one, (coordIdx_evens_linForm_absEq g 0).top, (coordIdx_evens_linForm_absEq g 1).top]
  · simp [eq_smul3]
  · exact Finsupp.support_add.trans
      (Finset.union_subset_union Finsupp.support_single_subset Finsupp.support_single_subset)
  · intro i hi
    rw [Finsupp.notMem_support_iff.1 hi]
    exact (eq_smul3 _ _ 0).trans (MetricCone.zero_ge_zero_smul _)
theorem evens_single_zero_eq (g : fn85 p j) (a : ℝ≥0) : fn151 W evens g (Finsupp.single 0 (a : ℝ)) = a • ofRV W (linFormEvensAbbrev (absEqGt g 0)) := by
  simpa using evens_single_add_single_eq (W := W) g a 0
theorem evens_single_sub_eq_coordIdx_evens (g : fn85 p j) (i : ℕ) : fn151 W evens g (Finsupp.single i (-1)) = (coordIdxPowAdd evens g i).sub6 W := by
  rw [fn151, Finsupp.support_single _ (by norm_num), bigSum_eq4]
  simp [fn162, Real.toNNReal_of_nonpos]
end NSAbsEqZero
theorem AtTopAndInner_.mem61 {G : OmegaImpZMod W j} {g : fn85 p j} {β} {u : W.M.F} (hu : AtTopAndInner_ G g β u) : u ∈ closureAbsExistsTheoremModPSystem G g :=
  subset_closure ⟨β, hu⟩

end CoreLib.ModP
