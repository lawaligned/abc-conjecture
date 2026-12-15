module

public import Arithmetic.CoreLib.ModP.ZModSymmComp
public import Arithmetic.CoreLib.ModP.DistUnitEqDist

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace CoreLib.ModP.NSFn2
open MetricCone Convexity
variable {p : ℕ} [Fact p.Prime] {W : ModPSystem p} {j : ℕ}

theorem le_pow_add_one2 (p j : ℕ) [Fact p.Prime] : 2 ≤ p ^ (j + 1) :=
  (Fact.out : p.Prime).two_le.trans (Nat.le_self_pow (Nat.succ_ne_zero j) p)

theorem isUniform_mulSum {R : Type} [CommRing R] [Fintype R] {E₁ E₂ : Omega → R} (h : IsUniform (paired E₁ E₂))
    {g : Matrix (Fin 2) (Fin 2) R} (hg : IsUnit g) : IsUniform (paired (mulSum (g 0) ![E₁, E₂]) (mulSum (g 1) ![E₁, E₂])) := by
  have bij : Function.Bijective g.mulVec :=
    Finite.injective_iff_bijective.1 (Matrix.mulVec_injective_of_isUnit hg)
  exact (isUniform_comp (isUniform_fin_eq_gt h) bij).comp (cardDiv (finTwoArrowEquiv R))

section Struct7
variable [W.IsDense] (D : ImpGeZeroImpOmega W) {E₁ E₂ : Omega → ZMod (p ^ (j + 1))}
theorem bigSum_add_one_bigSum_add_one_add (hp : 3 ≤ p) (h : IsUniform (paired E₁ E₂)) {g : Matrix (Fin 2) (Fin 2) (ZMod (p ^ (j + 1)))}
    (hg : IsUnit g) {γ γ' : ℕ → ℝ → ℝ≥0} (hγ : ∀ i, AdmissibleWt p (γ i)) (hγ' : ∀ i, AdmissibleWt p (γ' i)) :
    Eq7 (bigSumRangeEq2 W (j + 1) E₁ ⊞₂ bigSumRangeEq2 W (j + 1) E₂)
      (fn244 D (j + 1) γ (mulSum (g 0) ![E₁, E₂]) ⊞₂ fn244 D (j + 1) γ' (mulSum (g 1) ![E₁, E₂]))
      (fn244 D (j + 1) γ (smulSmulTheorem (pDigit p 0 (g 0 0)) (pDigit p 0 (g 0 1)) E₁ E₂) ⊞₂
        fn244 D (j + 1) γ' (smulSmulTheorem (pDigit p 0 (g 1 0)) (pDigit p 0 (g 1 1)) E₁ E₂)) := by
  obtain ⟨u, u', -⟩ := isUniform_paired_iff_isUniform.1 (isUniform_mulSum h hg)
  have field44 : ∀ α i, AdmissibleWt p (![γ, γ'] α i) := Fin.forall_fin_two.2 ⟨hγ, hγ'⟩
  have := fn282 (D := D) (isUniform_fin_eq_gt h) g hg ![γ, γ'] field44
    (fun α => fn244 D (j + 1) (![γ, γ'] α) (mulSum (g α) ![E₁, E₂]))
    (fun α => (eqvIs4 (field44 α)).eqv.dependsOnRV ((Fin.forall_fin_two (p := fun α => IsUniform (mulSum (g α) ![E₁, E₂]))).2
      ⟨u, u'⟩ α)) (fun _ => aux441 _ _) hp
  rw [bigSumUnivEq, bigSum_univ_eq, bigSum_univ_eq, bigSum_univ_eq] at this
  have e : ∀ α (γ : ℕ → ℝ → ℝ≥0), (bigSum (Finset.range (j + 1)) fun i => D.field118 (γ i) (eqGtPDigit i (g α) ![E₁, E₂])) =
      fn244 D (j + 1) γ (smulSmulTheorem (pDigit p 0 (g α 0)) (pDigit p 0 (g α 1)) E₁ E₂) := fun α γ => bigSum_eq_bigSum4 fun i hi => by
    rw [pDigit_comp_smulSmul_eq _ _ _ _ (Finset.mem_range.1 hi)]
    congr 1
    funext ω
    simp [eqGtPDigit, mulSum]
  rwa [e, e] at this

theorem bigSum_add_one_bigSum (hp : 3 ≤ p) (h : IsUniform (paired E₁ E₂)) : Eq7 (bigSumRangeEq2 W (j + 1) E₁ ⊞₂ bigSumRangeEq2 W (j + 1) E₂)
    (ofRV W fun ω => E₁ ω + E₂ ω) (ofRV W (smulSmulTheorem 1 1 E₁ E₂)) := by
  obtain ⟨D⟩ := aux457 (W := W)
  have hg : IsUnit (!![1, 1; 0, 1] : Matrix (Fin 2) (Fin 2) (ZMod (p ^ (j + 1)))) := by
    rw [Matrix.isUnit_iff_isUnit_det]; simp
  have one : pDigit p 0 (1 : ZMod (p ^ (j + 1))) = 1 := by
    have : Fact (1 < p ^ (j + 1)) := ⟨le_pow_add_one2 p j⟩
    simp [pDigit, ZMod.val_one]
  have zero : pDigit p 0 (0 : ZMod (p ^ (j + 1))) = 0 := by simp [pDigit]
  obtain ⟨u, u', -⟩ := isUniform_paired_iff_isUniform.1 (isUniform_mulSum h hg)
  have := bigSum_add_one_bigSum_add_one_add D hp h hg (γ := fun _ => 1) (γ' := 0) (fun _ => AdmissibleWt.const 1) fun _ => AdmissibleWt.const 0
  have e : smulSmulTheorem 0 1 E₁ E₂ = E₂ := funext fun ω => by simp [smulSmulTheorem]
  simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    one, zero, e] at this
  rw [zero_eq_zero19 D u', zero_eq_zero19 D (isUniform_paired_iff_isUniform.1 h).2.1, zero_eq, zero_eq, eq_gt_one_eq_ofRV u,
    eq_gt_one_eq_ofRV (isUniform_paired_iff_isUniform.1 (isUniform_paired_smulSmul one_ne_zero 1 h)).1] at this
  convert this using 2
  funext ω
  simp [mulSum]
end Struct7

abbrev coordIdxPowAddOneEvens (p j l : ℕ) : CoordIdx := coordIdx (p ^ (j + 1)) (evens l)
abbrev basisVecVecPowDef (p j l : ℕ) : Omega → ZMod (p ^ (j + 1)) := linFormEvensAbbrev (basisVec l : VecPow p j)
def unionOmitFact (p j a b : ℕ) : Finset CoordIdx := {coordIdxPowAddOneEvens p j a} ∪ {coordIdxPowAddOneEvens p j b}

omit [Fact p.Prime] in
theorem coordIdx_eq_coordIdx_iff {a b : ℕ} : coordIdxPowAddOneEvens p j a = coordIdxPowAddOneEvens p j b ↔ a = b :=
  ⟨fun h => evens.injective (congrArg Prod.snd h), fun h => h ▸ rfl⟩
omit [Fact p.Prime] in
theorem basisVec_eq_coordOf_evens (l : ℕ) : basisVecVecPowDef p j l = coordOf _ (evens l) := linForm_single_one_eq _ l
theorem mapRange_basisVec_vecPow_eq_single_one (l : ℕ) : mapRangePDigitZero (basisVec l : VecPow p j) = Finsupp.single l 1 := by
  have : Fact (1 < p ^ (j + 1)) := ⟨le_pow_add_one2 p j⟩
  simp [mapRangePDigitZero, pDigit, ZMod.val_one]
theorem mapRange_basisVec_vecPow_ne_zero (l : ℕ) : mapRangePDigitZero (basisVec l : VecPow p j) ≠ 0 := by simp [mapRange_basisVec_vecPow_eq_single_one]
theorem generalPosition_coordIdx_basisVec (l : ℕ) : GeneralPosition {coordIdxPowAddOneEvens p j l} (basisVecVecPowDef p j l) :=
  ⟨isUniform_linForm2 (mapRange_basisVec_vecPow_ne_zero l), basisVec_eq_coordOf_evens (p := p) (j := j) l ▸ oneEq_coordIdx_coordOf (le_pow_add_one2 p j) _⟩
theorem generalPosition_unionOmit_paired_basisVec {a b : ℕ} (h : a ≠ b) : GeneralPosition (unionOmitFact p j a b) (paired (basisVecVecPowDef p j a) (basisVecVecPowDef p j b)) :=
  (generalPosition_coordIdx_basisVec a).paired (generalPosition_coordIdx_basisVec b) (by simpa [coordIdx_eq_coordIdx_iff] using h)
omit [Fact p.Prime] in
theorem disjoint_unionOmit {a b c d : ℕ} (h : a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d) : Disjoint (unionOmitFact p j a b) (unionOmitFact p j c d) := by
  simp only [unionOmitFact, Finset.disjoint_union_left, Finset.disjoint_union_right, Finset.disjoint_singleton, ne_eq, coordIdx_eq_coordIdx_iff]
  tauto

structure Inner_ (W : ModPSystem p) (j d : ℕ) (Ξ f3 : W.M.F) : Prop where
  opposite2 : RFiltration.Opposite Ξ f3
  inv : ∀ x : W.M.F, RenSmulEq x → RFiltration.Pred64 Ξ f3 x ∧ inner_ Ξ x = 0
  two : ∀ a < d, ∀ b < d, a ≠ b → ∀ x y : W.M.F, SupportedIn (unionOmitFact p j a b) x → SupportedIn (unionOmitFact p j a b) y →
    iInfGeZero Ξ x y = iInfGeZero (bigSumRangeEq2 W (j + 1) (basisVecVecPowDef p j a) ⊞₂ bigSumRangeEq2 W (j + 1) (basisVecVecPowDef p j b)) x y
  pDigit : ∀ (D : ImpGeZeroImpOmega W) (γ : ℕ → ℝ → ℝ≥0), (∀ i, AdmissibleWt p (γ i)) → ∀ L, IsUniform L →
    (∀ i < j + 1, FactorsThru (pDigit p i ∘ L) fun ω (α : Fin d) => pDigit p i (basisVecVecPowDef p j α ω)) →
    RFiltration.Pred64 Ξ f3 (fn244 D (j + 1) γ L)
  neg : ∀ I ⊆ rangeImageEq (p ^ (j + 1)) evens d, RFiltration.Pred64 Ξ f3 (leSubTopDef W I)

variable [W.IsDense]
theorem inPolar_bigSum_and_dependsOnRV_bigSum {n : ℕ} {E : Omega → ZMod (p ^ n)} (hE : IsUniform E) : InPolar (bigSumRangeEq2 W n E) ∧ DependsOnRV E (bigSumRangeEq2 W n E) := by
  obtain ⟨D⟩ := aux457 (W := W)
  obtain ⟨E', -, i⟩ := isUniform_and_indep_of_exists_omega Unit hE.1
  obtain ⟨B, hB, -⟩ := hE.aux426 i.symm
  exact (pred_bigSum_of_opposite_bigSum (D := D) hE hB).2.1

theorem inner2 (W : ModPSystem p) [W.IsDense] (j d : ℕ) : ∃ Ξ f3, Inner_ W j d Ξ f3 := by
  have hE : IsUniform fun ω (α : Fin d) => basisVecVecPowDef p j α ω := isUniform_eq_gt_linForm_absEq (1 : fn85 p j) Fin.valEmbedding
  have hB : (Struct4.oneEq (rangeImageEq (p ^ (j + 1)) evens d)).Is fun ω (α : Fin d) => basisVecVecPowDef p j α ω := by
    simpa only [basisVec_eq_coordOf_evens] using oneEq_rangeImage_fin_eq evens (le_pow_add_one2 p j) d
  obtain ⟨f3, opposite2, h6, h8, -, pDigit⟩ := pred_bigSum2 (W := W) hE hB
  have fn165 : ∀ l, InPolar (bigSumRangeEq2 W (j + 1) (basisVecVecPowDef p j l)) ∧ DependsOnRV (basisVecVecPowDef p j l) (bigSumRangeEq2 W (j + 1) (basisVecVecPowDef p j l)) := fun l =>
    inPolar_bigSum_and_dependsOnRV_bigSum (generalPosition_coordIdx_basisVec l).isUniform
  have h9 : ∀ (D : ImpGeZeroImpOmega W) (γ : ℕ → ℝ → ℝ≥0), (∀ i, AdmissibleWt p (γ i)) → ∀ L, IsUniform L →
      (∀ i < j + 1, FactorsThru (ModP.pDigit p i ∘ L) fun ω (α : Fin d) => ModP.pDigit p i (basisVecVecPowDef p j α ω)) →
      RFiltration.Pred64 (bigSumUnivEq W (j + 1) fun α : Fin d => basisVecVecPowDef p j α) f3 (fn244 D (j + 1) γ L) := fun D γ hγ L hL h =>
    (zeroZero_abs_pred opposite2).bigSum fun i hi => pDigit i (Finset.mem_range.1 hi) _
      (((D.eqv _ (hγ i)).dependsOnRV (hL.comp (cardDiv_pDigit_zMod_pow (Finset.mem_range.1 hi)))).mono (h i (Finset.mem_range.1 hi)))
  refine ⟨_, f3, opposite2, fun x hx => ?_, fun a ha b hb hab x y hx hy => ?_, h9, fun I hI => ?_⟩
  · have := pred_and_inner__eq opposite2 ⟨h6.1, h6.2.existsSupported⟩ ⟨h8.1, h8.2.existsSupported⟩ hx
    exact ⟨this.1, this.2.1⟩
  · obtain ⟨𝒦, flat, mem, inPolar⟩ := zeroMem_and_mem_and_mem_inPolar (isUniform_eq_gt_iff.1 hE).2 fun α : Fin d => fn165 α
    let s : Finset (Fin d) := (Finset.univ.erase ⟨a, ha⟩).erase ⟨b, hb⟩
    have cone : ZeroZero 𝒦 := ⟨flat.zero, flat.smul, flat.box⟩
    have h10 : (⟨b, hb⟩ : Fin d) ≠ ⟨a, ha⟩ := by simpa using hab.symm
    have e : Finset.univ = insert ⟨a, ha⟩ (insert ⟨b, hb⟩ s) := by
      rw [Finset.insert_erase (by simpa using h10), Finset.insert_erase (Finset.mem_univ _)]
    rw [bigSumUnivEq, e, bigSum_insert_eq_bigSum flat (by simp [s, h10.symm]) fun i _ => mem i,
      bigSum_insert_eq_bigSum flat (by simp [s]) fun i _ => mem i,
      ← flat.eq520 (mem _) (mem _) (cone.bigSum fun i _ => mem i)]
    refine iInf_eq_iInf12 (J := s.image fun α : Fin d => coordIdxPowAddOneEvens p j α) ?_ (inPolar _ (cone.bigSum fun i _ => mem i))
      ((zeroZero_abs_supportedIn_and _).1.bigSum fun α hα => ((generalPosition_coordIdx_basisVec α).supportedIn5 (fn165 α).2).mono
        (Finset.singleton_subset_iff.2 (Finset.mem_image_of_mem _ hα)))
      ((zeroZero_abs_supportedIn_and _).1.box _ (((generalPosition_coordIdx_basisVec a).supportedIn5 (fn165 a).2).mono Finset.subset_union_left) _
        (((generalPosition_coordIdx_basisVec b).supportedIn5 (fn165 b).2).mono Finset.subset_union_right)) hx hy
    simp +contextual [coordIdx_eq_coordIdx_iff, s, Fin.ext_iff]
  · obtain ⟨D⟩ := aux457 (W := W)
    have all : RFiltration.Pred64 _ f3 (leSubTopDef W (rangeImageEq (p ^ (j + 1)) evens d)) := (opposite2.eq_pred_iff _).2 (by
      rw [← oneEq_sub_eq_leSub, ← MetricCone.Struct39.inner__eq_inner__add_inner_2 (sub_top_eq_zero _) (struct_top_sub2 h6.2).symm (struct_top_sub2 h8.2).symm, opposite2,
        inner__zero_eq_zero3])
    have step : ∀ J ⊆ rangeImageEq (p ^ (j + 1)) evens d, Disjoint I J →
        RFiltration.Pred64 (bigSumUnivEq W (j + 1) fun α : Fin d => basisVecVecPowDef p j α) f3 (leSubTopDef W (I ∪ J)) →
        RFiltration.Pred64 (bigSumUnivEq W (j + 1) fun α : Fin d => basisVecVecPowDef p j α) f3 (leSubTopDef W I) := fun J => by
      induction J using Finset.induction_on with
      | empty => simp
      | insert n J hn ih =>
        intro sub hd h
        obtain ⟨l, hl, rfl⟩ := Finset.mem_image.1 (sub (Finset.mem_insert_self _ _))
        rw [Finset.disjoint_insert_right] at hd
        refine ih ((Finset.subset_insert _ _).trans sub) hd.2 ?_
        rw [(generalPosition_coordIdx_basisVec (p := p) (j := j) l).leSub_eq_ofRV_leSub_union (by simp [hn, hd.1]), ← eq_gt_one_eq_ofRV (D := D) (generalPosition_coordIdx_basisVec l).isUniform]
        refine (zeroZero_abs_pred opposite2).box _ (h9 D _ (fun _ => AdmissibleWt.const 1) _ (generalPosition_coordIdx_basisVec l).isUniform
          fun i _ _ _ e => congrFun e ⟨l, Finset.mem_range.1 hl⟩) _ ?_
        rwa [Finset.union_assoc, Finset.union_comm J, ← Finset.insert_eq]
    exact step (_ \ I) Finset.sdiff_subset Finset.disjoint_sdiff (by rwa [Finset.union_sdiff_of_subset hI])

end CoreLib.ModP.NSFn2
