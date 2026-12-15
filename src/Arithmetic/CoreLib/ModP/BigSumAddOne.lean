module

public import Arithmetic.CoreLib.ModP.BasisVecVecPowDef

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace CoreLib.ModP.NSFn2
open MetricCone Convexity
variable {p : ℕ} [Fact p.Prime] {W : ModPSystem p} {j : ℕ}

abbrev fn280 (p j a b : ℕ) : Omega → ZMod (p ^ (j + 1)) × ZMod (p ^ (j + 1)) := paired (basisVecVecPowDef p j a) (basisVecVecPowDef p j b)
def mapZModAdd (p j a b : ℕ) [Fact p.Prime] : Omega → (Fin (j + 1) → ZMod p) × (Fin (j + 1) → ZMod p) :=
  Prod.map (zMod p (j + 1)) (zMod p (j + 1)) ∘ fn280 p j a b
def ofRVUnionOmitZero (W : ModPSystem p) (j m m' : ℕ) : W.M.F :=
  ofRVEqGt W (unionOmitFact p j 0 1 ∪ unionOmitFact p j m m') (fn280 p j 0 1) (fn280 p j m m')
def unionOmitZeroOne (W : ModPSystem p) (j m m' : ℕ) : W.M.F :=
  ofRVEqGt W (unionOmitFact p j 0 1 ∪ unionOmitFact p j m m') (mapZModAdd p j 0 1) (mapZModAdd p j m m')
def smulMulAdd (j : ℕ) (θ : ℝ≥0) (u : W.M.F) (i : ℕ) : W.M.F := u ⊞₂ θ • ofRVUnionOmitZero W j (2 * i + 2) (2 * i + 3)
def bigSumAddOne (W : ModPSystem p) (j : ℕ) : W.M.F := bigSumRangeEq2 W (j + 1) (basisVecVecPowDef p j 0) ⊞₂ bigSumRangeEq2 W (j + 1) (basisVecVecPowDef p j 1)

theorem generalPosition_unionOmit_mapZ {a b : ℕ} (h : a ≠ b) : GeneralPosition (unionOmitFact p j a b) (mapZModAdd p j a b) :=
  (generalPosition_unionOmit_paired_basisVec h).generalPosition_comp ((zMod p (j + 1)).prodCongr (zMod p (j + 1))).bijective
theorem zMod_mapZ_eq_add (D : ImpGeZeroImpOmega W) (γ γ' : ℕ → ℝ → ℝ≥0) (a b : ℕ) : fn169 (zModSymmComp D γ) (zModSymmComp D γ') (mapZModAdd p j a b) =
    fn244 D (j + 1) γ (basisVecVecPowDef p j a) ⊞₂ fn244 D (j + 1) γ' (basisVecVecPowDef p j b) := by
  rw [fn169, zModSymmComp, zModSymmComp]
  congr 2 <;> exact funext fun ω => (zMod p (j + 1)).symm_apply_apply _
omit [Fact p.Prime] in
theorem unionOmit_subset_rangeImage_pow {a b d : ℕ} (ha : a < d) (hb : b < d) : unionOmitFact p j a b ⊆ rangeImageEq (p ^ (j + 1)) evens d :=
  Finset.union_subset (Finset.singleton_subset_iff.2 (Finset.mem_image_of_mem _ (Finset.mem_range.2 ha)))
    (Finset.singleton_subset_iff.2 (Finset.mem_image_of_mem _ (Finset.mem_range.2 hb)))
theorem isUniform_paired_eq_gt_add2 {Γ : Type} [Fintype Γ] [AddCommGroup Γ] {e e' : Omega → Γ} (h : IsUniform (paired e e')) :
    IsUniform (paired (fun ω => e ω + e' ω) e') :=
  let ⟨u, u', i⟩ := isUniform_paired_iff_isUniform.1 h
  have sh := Indep.eq_gt u i fun z => Equiv.addRight z
  isUniform_paired_iff_isUniform.2 ⟨sh.1, u', sh.2⟩

variable [W.IsDense] {d : ℕ} {Ξ f3 : W.M.F}
theorem Inner_.pred_ofRV_smulSmul_one (R : Inner_ W j d Ξ f3) {a b : ℕ} (ha : a < d) (hb : b < d) (hab : a ≠ b) :
    RFiltration.Pred64 Ξ f3 (ofRV W (smulSmulTheorem 1 1 (basisVecVecPowDef p j a) (basisVecVecPowDef p j b))) := by
  obtain ⟨D⟩ := aux457 (W := W)
  have u := (isUniform_paired_iff_isUniform.1 (isUniform_paired_smulSmul one_ne_zero 1 (generalPosition_unionOmit_paired_basisVec (p := p) (j := j) hab).isUniform)).1
  rw [← eq_gt_one_eq_ofRV (D := D) u]
  refine R.pDigit D _ (fun _ => AdmissibleWt.const 1) _ u fun i hi ω ω' e => ?_
  rw [pDigit_comp_smulSmul_eq _ _ _ _ hi]
  exact congrArg₂ (fun x y => 1 * x + 1 * y) (congrFun e ⟨a, ha⟩) (congrFun e ⟨b, hb⟩)

omit [W.IsDense] in
theorem Inner_.pred_add_one_basisVec (R : Inner_ W j d Ξ f3) (D : ImpGeZeroImpOmega W) {γ : ℕ → ℝ → ℝ≥0} (hγ : ∀ i, AdmissibleWt p (γ i)) {a : ℕ}
    (ha : a < d) : RFiltration.Pred64 Ξ f3 (fn244 D (j + 1) γ (basisVecVecPowDef p j a)) :=
  R.pDigit D γ hγ _ (generalPosition_coordIdx_basisVec a).isUniform fun _ _ _ _ e => congrFun e ⟨a, ha⟩

theorem Inner_.ofRV_eq_gt_basisVec (R : Inner_ W j d Ξ f3) (hp : 3 ≤ p) {a b : ℕ} (ha : a < d) (hb : b < d) (hab : a ≠ b) :
    Eq7 Ξ (ofRV W fun ω => basisVecVecPowDef p j a ω + basisVecVecPowDef p j b ω) (ofRV W (smulSmulTheorem 1 1 (basisVecVecPowDef p j a) (basisVecVecPowDef p j b))) := by
  have g := generalPosition_unionOmit_paired_basisVec (p := p) (j := j) hab
  have on : ∀ {Z : Omega → ZMod (p ^ (j + 1))}, FactorsThru Z (fn280 p j a b) → SupportedIn (unionOmitFact p j a b) (ofRV W Z) := fun f =>
    g.supportedIn5 ((dependsOnRV_ofRV (g.isUniform.1.aux405 f)).mono f)
  exact (R.two a ha b hb hab _ _ (on (factorsThru (fn280 p j a b) fun x => x.1 + x.2))
    (on (factorsThru (fn280 p j a b) fun x => (zMod p _).symm (1 • zMod p _ x.1 + 1 • zMod p _ x.2)))).trans
    (bigSum_add_one_bigSum hp g.isUniform)

theorem Inner_.smul_ofRV_smul_unionOmit (R : Inner_ W j d Ξ f3) (hp : 3 ≤ p) {m m' : ℕ} (hm : 2 ≤ m ∧ 2 ≤ m' ∧ m ≠ m') (hd : m < d ∧ m' < d)
    {u b : W.M.F} (hu : DependsOnRV (fn280 p j 0 1) u) (hb : DependsOnRV (fn280 p j 0 1) b) (p3 : RFiltration.Pred64 Ξ f3 b)
    (imp2 : Eq7 (bigSumAddOne W j) u b) (θ : ℝ≥0) :
    Eq7 Ξ (u ⊞₂ θ • ofRVUnionOmitZero W j m m') (b ⊞₂ θ • unionOmitZeroOne W j m m') ∧ RFiltration.Pred64 Ξ f3 (b ⊞₂ θ • unionOmitZeroOne W j m m') := by
  have g₀ := generalPosition_unionOmit_paired_basisVec (p := p) (j := j) zero_ne_one
  have g₁ := generalPosition_unionOmit_paired_basisVec (p := p) (j := j) hm.2.2
  have field101 : Disjoint (unionOmitFact p j 0 1) (unionOmitFact p j m m') := disjoint_unionOmit (by omega)
  have g := g₀.paired g₁ field101
  have cone := zeroZero_abs_pred R.opposite2
  let A : Omega → _ := fun ω => fn280 p j 0 1 ω + fn280 p j m m' ω
  let A' : Omega → _ := fun ω => mapZModAdd p j 0 1 ω + mapZModAdd p j m m' ω
  obtain ⟨h6, -, iA⟩ := isUniform_paired_iff_isUniform.1 (isUniform_paired_eq_gt_add2 (isUniform_paired4 g.isUniform))
  obtain ⟨h8, -, h9⟩ := isUniform_paired_iff_isUniform.1 (isUniform_paired_eq_gt_add2 (isUniform_paired4 ((generalPosition_unionOmit_mapZ zero_ne_one).paired (generalPosition_unionOmit_mapZ hm.2.2) field101).isUniform))
  simp only [add_comm (fn280 p j m m' _)] at h6 iA
  simp only [add_comm (mapZModAdd p j m m' _)] at h8 h9
  replace h9 : Indep A' (fn280 p j 0 1) := h9.mono (fun _ _ e => e) fun _ _ e =>
    ((zMod p (j + 1)).prodCongr (zMod p (j + 1))).injective e
  have eA := ofRV_paired_eq_ofRV (W := W) (isUniform_comp_and_isUniform h6).2.2
  have i1 : IsUniform (paired (smulSmulTheorem 1 1 (basisVecVecPowDef p j 0) (basisVecVecPowDef p j m)) (smulSmulTheorem 1 1 (basisVecVecPowDef p j 1) (basisVecVecPowDef p j m'))) := by
    convert h8.comp (cardDiv ((zMod p (j + 1)).symm.prodCongr (zMod p (j + 1)).symm)) using 1
    funext ω
    simp [smulSmulTheorem, mapZModAdd]
  have eB := ofRV_paired_eq_ofRV (W := W) (isUniform_paired_iff_isUniform.1 i1).2.2
  have h10 : ofRV W A' = ofRV W (smulSmulTheorem 1 1 (basisVecVecPowDef p j 0) (basisVecVecPowDef p j m)) ⊞₂ ofRV W (smulSmulTheorem 1 1 (basisVecVecPowDef p j 1) (basisVecVecPowDef p j m')) := by
    rw [← eB.1]
    refine ofRV_eq_ofRV3 (fun ω ω' e => ?_) fun ω ω' e => ?_ <;> simpa [A', smulSmulTheorem, mapZModAdd] using e
  have k₀ := R.pred_ofRV_smulSmul_one (a := 0) (by omega) hd.1 (by omega)
  have k₁ := R.pred_ofRV_smulSmul_one (a := 1) (by omega) hd.2 (by omega)
  have mulPowMulAddOne : RFiltration.Pred64 Ξ f3 (θ • ofRV W A') := cone.smul θ _ (h10 ▸ cone.box _ k₀ _ k₁)
  have n746359 : Eq7 Ξ (ofRV W A) (ofRV W A') := by
    rw [h10, show ofRV W A = _ from eA.1]
    exact (inner__le_inner__and_inner__le_inner_ R.opposite2 k₀ k₁ (R.ofRV_eq_gt_basisVec hp (by omega) hd.1 (by omega)) (R.ofRV_eq_gt_basisVec hp (by omega) hd.2 (by omega))).2
      (eB.2.trans eA.2.symm).le
  have nu : Eq7 Ξ u b := by
    rw [Eq7, R.two 0 (by omega) 1 (by omega) zero_ne_one _ _ (g₀.supportedIn5 hu) (g₀.supportedIn5 hb)]
    exact imp2
  have n₁ : Eq7 Ξ (u ⊞₂ θ • ofRV W A) (b ⊞₂ θ • ofRV W A') := (inner__le_inner__and_inner__le_inner_ R.opposite2 p3 mulPowMulAddOne nu (smul9 n746359 θ)).2 (by
    rw [inner__smul_eq_mul_inner_2, inner__smul_eq_mul_inner_2, inner__eq_inner_, inner__eq_inner_ u, inner__eq_zero8 iA (inPolar_ofRV3 h6.1) (dependsOnRV_ofRV h6.1) hu,
      inner__eq_zero8 h9 (inPolar_ofRV3 h8.1) (dependsOnRV_ofRV h8.1) hb])
  set B := Struct4.oneEq (unionOmitFact p j 0 1 ∪ unionOmitFact p j m m')
  have f4 : FactorsThru A (paired (fn280 p j 0 1) (fn280 p j m m')) := factorsThru (paired _ _) fun x => x.1 + x.2
  have f5 : FactorsThru A' (paired (fn280 p j 0 1) (fn280 p j m m')) :=
    factorsThru (paired _ _) fun x => Prod.map (zMod p _) (zMod p _) x.1 + Prod.map (zMod p _) (zMod p _) x.2
  have ou : B.Supported u := supported5 g.is (hu.mono (factorsThru_paired3 _ _))
  have s3 : B.Supported b := supported5 g.is (hb.mono (factorsThru_paired3 _ _))
  have s4 : B.Supported (ofRV W A) := supported5 g.is ((dependsOnRV_ofRV h6.1).mono f4)
  have s5 : B.Supported (ofRV W A') := supported5 g.is ((dependsOnRV_ofRV h8.1).mono f5)
  have p4 : RFiltration.Pred64 Ξ f3 (B.sub6 W) := by
    rw [oneEq_sub_eq_leSub]
    exact R.neg _ (Finset.union_subset (unionOmit_subset_rangeImage_pow (by omega) (by omega)) (unionOmit_subset_rangeImage_pow hd.1 hd.2))
  have kt : RFiltration.Pred64 Ξ f3 (B.top W) := by
    obtain ⟨D⟩ := aux457 (W := W)
    have h11 : ∀ a < d, RFiltration.Pred64 Ξ f3 (ofRV W (basisVecVecPowDef p j a)) := fun a ha =>
      eq_gt_one_eq_ofRV (D := D) (generalPosition_coordIdx_basisVec (p := p) (j := j) a).isUniform ▸ R.pred_add_one_basisVec D (fun _ => AdmissibleWt.const 1) ha
    rw [g.is.top, (ofRV_paired_eq_ofRV (g₀.aux451 g₁ field101)).1, (ofRV_paired_eq_ofRV (isUniform_paired_iff_isUniform.1 g₀.isUniform).2.2).1,
      (ofRV_paired_eq_ofRV (isUniform_paired_iff_isUniform.1 g₁.isUniform).2.2).1]
    exact cone.box _ (cone.box _ (h11 0 (by omega)) _ (h11 1 (by omega))) _ (cone.box _ (h11 m hd.1) _ (h11 m' hd.2))
  have k₂ := cone.box _ p3 _ mulPowMulAddOne
  rw [ofRVUnionOmitZero, unionOmitZeroOne, ofRVEqGt, ofRVEqGt, ← oneEq_sub_eq_leSub, smul_sub_eq_smul ou s4, smul_sub_eq_smul s3 s5]
  refine ⟨(inner__le_inner__and_inner__le_inner_ R.opposite2 k₂ (cone.smul θ _ p4) n₁ (aux441 _ _)).2 ?_, cone.box _ k₂ _ (cone.smul θ _ p4)⟩
  have h₁ := inner__le_inner__add_iInf_mul_nrm (x := u ⊞₂ θ • ofRV W A) R.opposite2 k₂ kt
  have h₂ : _ + _ = _ := struct_top_sub2 ((zeroZero_abs_supported_and B).1.box _ ou _ ((zeroZero_abs_supported_and B).1.smul θ _ s4))
  have h₃ : _ + _ = _ := struct_top_sub2 ((zeroZero_abs_supported_and B).1.box _ s3 _ ((zeroZero_abs_supported_and B).1.smul θ _ s5))
  rw [n₁, zero_mul, add_zero] at h₁
  rw [inner__smul_eq_mul_inner_2, inner__smul_eq_mul_inner_2]
  exact mul_le_mul_of_nonneg_left (by linarith) θ.2

omit [W.IsDense] in
theorem supportedIn_unionOmit_zero_one {u : W.M.F} (hu : DependsOnRV (fn280 p j 0 1) u) (θ : ℝ≥0) (i : ℕ) :
    SupportedIn (unionOmitFact p j 0 1 ∪ unionOmitFact p j (2 * i + 2) (2 * i + 3)) (smulMulAdd j θ u i) :=
  (zeroZero_abs_supportedIn_and _).1.box _ (((generalPosition_unionOmit_paired_basisVec zero_ne_one).supportedIn5 hu).mono Finset.subset_union_left) _
    ((zeroZero_abs_supportedIn_and _).1.smul θ _
      (supportedIn_union_ofRV_union (generalPosition_unionOmit_paired_basisVec zero_ne_one) (generalPosition_unionOmit_paired_basisVec (by omega)) (disjoint_unionOmit (by omega))))

theorem aux33 (D : ImpGeZeroImpOmega W) (hp : 3 ≤ p) {γ γ' : ℕ → ℝ → ℝ≥0} (hγ : ∀ i, AdmissibleWt p (γ i)) (hγ' : ∀ i, AdmissibleWt p (γ' i))
    (θ : ℝ≥0) {u ξ : W.M.F} (hu : DependsOnRV (fn280 p j 0 1) u)
    (imp2 : Eq7 (bigSumAddOne W j) u (fn244 D (j + 1) γ (basisVecVecPowDef p j 0) ⊞₂ fn244 D (j + 1) γ' (basisVecVecPowDef p j 1)))
    (hξ : ξ = fn244 D (j + 1) (γ - fun _ _ => θ) (basisVecVecPowDef p j 0) ⊞₂ fn244 D (j + 1) (γ' - fun _ _ => θ) (basisVecVecPowDef p j 1)) :
    ∃ C : ℝ, ∀ m N : ℕ, ∃ r, 0 ≤ r ∧ nrm (inclOf (fun i => smulMulAdd j θ u (m + i)) N) ^ 2 + r ^ 2 ≤ nrm ξ ^ 2 + C / (N + 1) ∧
      ∀ x, SupportedIn (unionOmitFact p j 0 1) x →
        iInfGeZero (bigSumAddOne W j) x ξ ≤ dist x (inclOf (fun i => smulMulAdd j θ u (m + i)) N) + r + √(C / (N + 1)) := by
  have g₀ := generalPosition_unionOmit_paired_basisVec (p := p) (j := j) zero_ne_one
  obtain ⟨u₀, u₁, -⟩ := isUniform_paired_iff_isUniform.1 g₀.isUniform
  have data := (eqvIs_zMod_eq_gt (n := j + 1) D hγ θ).fn169 (eqvIs_zMod_eq_gt (n := j + 1) D hγ' θ)
  have pos : ∀ {γ : ℕ → ℝ → ℝ≥0}, (∀ i, AdmissibleWt p (γ i)) → ∀ i, AdmissibleWt p ((γ - fun _ _ => θ : ℕ → ℝ → ℝ≥0) i) :=
    fun hγ i => (hγ i).aux36 measurable_const
  have low : ∀ {γ : ℕ → ℝ → ℝ≥0}, (∀ i, AdmissibleWt p (γ i)) → ∀ i, AdmissibleWt p ((γ ⊓ fun _ _ => θ) i) :=
    fun hγ i => (hγ i).min measurable_const
  have split : ∀ γ : ℕ → ℝ → ℝ≥0, (γ - fun _ _ => θ) + (γ ⊓ fun _ _ => θ) = γ := fun γ => by
    funext i μ
    exact tsub_add_min
  have d4 : DependsOnRV (fn280 p j 0 1) ξ := hξ ▸ dependsOnRV_paired (eqvIs4 (pos hγ)).eqv (eqvIs4 (pos hγ')).eqv g₀.isUniform
  have mulSubEq := (add_eq_and_inner__eq_inner__add D (pos hγ) (pos hγ') (low hγ) (low hγ') g₀.isUniform).1
  rw [split, split, ← hξ, ← zMod_mapZ_eq_add D (γ ⊓ _)] at mulSubEq
  have hip : θ * inner_ ξ (ofRV W (mapZModAdd p j 0 1)) ≤
      inner_ ξ (fn169 (zModSymmComp D (γ ⊓ fun _ _ => θ)) (zModSymmComp D (γ' ⊓ fun _ _ => θ)) (mapZModAdd p j 0 1)) := by
    have one : ∀ {γ : ℕ → ℝ → ℝ≥0}, (∀ i, AdmissibleWt p (γ i)) → ∀ {L : Omega → ZMod (p ^ (j + 1))}, IsUniform L →
        inner_ (fn244 D _ (γ - fun _ _ => θ) L) (fn244 D _ (fun _ _ => θ) L) =
          inner_ (fn244 D _ (γ - fun _ _ => θ) L) (fn244 D _ (γ ⊓ fun _ _ => θ) L) := fun {γ} hγ L hL => by
      rw [(add_eq_and_smul (pos hγ) (fun _ => AdmissibleWt.const θ) 1 hL).2.2, (add_eq_and_smul (pos hγ) (low hγ) 1 hL).2.2]
      refine Finset.sum_congr rfl fun i _ => congrArg _ (funext fun μ => ?_)
      rcases le_total (γ i μ) θ with h | h <;> simp [h, tsub_eq_zero_of_le]
    rw [← inner__smul_eq_mul_inner_2, ofRV_eq_ofRV3 (Z := mapZModAdd p j 0 1) (Z' := fn280 p j 0 1) (factorsThru _ _) fun _ _ e =>
        ((zMod p (j + 1)).prodCongr (zMod p (j + 1))).injective e,
      (ofRV_paired_eq_ofRV (isUniform_paired_iff_isUniform.1 g₀.isUniform).2.2).1, smul_eq_smul, ← eq_gt_eq_smul D θ u₀, ← eq_gt_eq_smul D θ u₁, zMod_mapZ_eq_add, hξ,
      (add_eq_and_inner__eq_inner__add D (pos hγ) (pos hγ') (low hγ) (low hγ') g₀.isUniform).2,
      (add_eq_and_inner__eq_inner__add D (pos hγ) (pos hγ') (fun _ => AdmissibleWt.const θ) (fun _ => AdmissibleWt.const θ) g₀.isUniform).2,
      one hγ u₀, one hγ' u₁]
  refine ⟨nrm (fn169 (zModSymmComp D ((fun _ _ => θ) - γ)) (zModSymmComp D ((fun _ _ => θ) - γ')) (mapZModAdd p j 0 1)) ^ 2, fun m N => ?_⟩
  obtain ⟨Ξ, f3, R⟩ := inner2 W j (2 * (m + N) + 4)
  obtain ⟨b₁, b₂⟩ := data.inclOf (generalPosition_unionOmit_mapZ zero_ne_one) (J := fun i => unionOmitFact p j (2 * (m + i) + 2) (2 * (m + i) + 3))
    (fun i => generalPosition_unionOmit_mapZ (by omega)) (fun i => disjoint_unionOmit (by omega)) (fun i i' h => disjoint_unionOmit (by omega))
    (d4.mono fun _ _ e => ((zMod p (j + 1)).prodCongr (zMod p (j + 1))).injective e) hip N
  rw [← mulSubEq] at b₁ b₂
  have cone := zeroZero_abs_pred R.opposite2
  have step := fun i => R.smul_ofRV_smul_unionOmit hp (m := 2 * (m + min i N) + 2) (m' := 2 * (m + min i N) + 3) (by omega)
    (by omega) hu (dependsOnRV_paired (eqvIs4 hγ).eqv (eqvIs4 hγ').eqv g₀.isUniform)
    (cone.box _ (R.pred_add_one_basisVec D hγ (by omega)) _ (R.pred_add_one_basisVec D hγ' (by omega))) imp2 θ
  have d3 := nrm_inclOf_pow_add R.opposite2 (fun i => (step i).2) (fun i => (step i).1) N
  rw [inclOf_eq_inclOf (v := fun i => smulMulAdd j θ u (m + i)) fun i hi => by rw [min_eq_left hi, smulMulAdd],
    inclOf_eq_inclOf (u := fun i => _ ⊞₂ θ • unionOmitZeroOne W j _ _) fun i hi => by rw [min_eq_left hi]] at d3
  refine ⟨_, zero_le_iInf _ _ _, d3.trans b₁, fun x hx => ?_⟩
  rw [bigSumAddOne, ← R.two 0 (by omega) 1 (by omega) zero_ne_one _ _ hx (g₀.supportedIn5 d4), add_assoc]
  exact (iInf_le_iInf_add_iInf _ _ _ _).trans (add_le_add (iInf_le_dist3 _ _ _) ((iInf_le_iInf_add_iInf _ _ _ _).trans
    (add_le_add le_rfl ((iInf_le_dist3 _ _ _).trans (Real.le_sqrt_of_sq_le b₂)))))

end CoreLib.ModP.NSFn2
