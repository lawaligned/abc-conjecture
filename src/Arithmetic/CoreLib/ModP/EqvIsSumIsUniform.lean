module

public import Arithmetic.CoreLib.ModP.InnerEqInner

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace CoreLib.ModP.NSFn2
open MetricCone Convexity
variable {K : Type} [Field K] {W : FieldSystem K} {Γ Δ Θ : Type}

theorem isUniform_comp [Fintype Γ] [Fintype Δ] {E : Omega → Γ} (h : IsUniform E) {f : Γ → Δ} (hf : Function.Bijective f) :
    IsUniform (f ∘ E) := h.comp (cardDiv (Equiv.ofBijective f hf))
theorem factorsThru (Z : Omega → Γ) (f : Γ → Δ) : FactorsThru (f ∘ Z) Z := fun _ _ e => congrArg f e
theorem factorsThru_paired3 (Z : Omega → Γ) (Z' : Omega → Δ) : FactorsThru Z (paired Z Z') := fun _ _ e => congrArg Prod.fst e
theorem factorsThru_paired (Z : Omega → Γ) (Z' : Omega → Δ) : FactorsThru Z' (paired Z Z') := fun _ _ e => congrArg Prod.snd e
theorem comp3 {B : Struct4} {Z : Omega → Γ} (h : B.Is Z) {f : Γ → Δ} (hf : Function.Injective f) : B.Is (f ∘ Z) := by
  rw [Struct4.Is, ← h]
  exact Setoid.ext fun _ _ => hf.eq_iff
theorem leKer {B : Struct4} {Z : Omega → Γ} {Z' : Omega → Δ} (h : B.Is Z) (h' : FactorsThru Z' Z) : B.LeKerDef Z' := by
  rw [Struct4.LeKerDef, ← h]
  exact fun a b e => h' a b e
theorem supported5 {B : Struct4} {Z : Omega → Γ} (h : B.Is Z) {y : W.M.F} (hy : DependsOnRV Z y) : B.Supported y :=
  hy.on (leKer h fun _ _ e => e)

structure GeneralPosition [Fintype Γ] (I : Finset CoordIdx) (e : Omega → Γ) : Prop where
  isUniform : IsUniform e
  is : (Struct4.oneEq I).Is e

namespace GeneralPosition
variable [Fintype Γ] [Fintype Δ] {I J : Finset CoordIdx} {e : Omega → Γ} {w : Omega → Δ}
theorem fn24 (h : GeneralPosition I e) : DependsOn e (I : Set CoordIdx) := dependsOn_set_coordIdx_iff.2 h.is.ge
theorem aux451 (h : GeneralPosition I e) (h' : GeneralPosition J w) (hd : Disjoint I J) : Indep e w := indep11 h.fn24 h'.fn24 hd
theorem paired (h : GeneralPosition I e) (h' : GeneralPosition J w) (hd : Disjoint I J) : GeneralPosition (I ∪ J) (paired e w) :=
  ⟨isUniform_paired_iff_isUniform.2 ⟨h.isUniform, h'.isUniform, h.aux451 h' hd⟩, by
    rw [Struct4.Is, ker_paired_eq_ker, h.is, h'.is]; exact (ofCoords_union_eq_ofCoords I J).symm⟩
theorem generalPosition_comp (h : GeneralPosition I e) {f : Γ → Δ} (hf : Function.Bijective f) : GeneralPosition I (f ∘ e) :=
  ⟨isUniform_comp h.isUniform hf, comp3 h.is hf.1⟩
theorem supportedIn5 (h : GeneralPosition I e) {y : W.M.F} (hy : DependsOnRV e y) : SupportedIn I y := hy.supportedIn5 h.fn24
theorem leSub_eq_ofRV_leSub_union (h' : GeneralPosition J w) (hd : Disjoint I J) : leSubTopDef W I = ofRV W w ⊞₂ leSubTopDef W (I ∪ J) := by
  have := (union_struct 1 hd).fn156 (W := W) |>.2.2
  rwa [← Struct4.oneEq, ← Struct4.oneEq, ← Struct4.oneEq, oneEq_sub_eq_leSub, oneEq_sub_eq_leSub, h'.is.top] at this
end GeneralPosition

variable [W.IsDense]
theorem ofRV_sub_eq_ofRV {B : Struct4} {z : Omega → Γ} {z' : Omega → Δ} (h : Indep z z') (hz : B.LeKerDef z) (hz' : B.LeKerDef z') :
    ofRV W z ⊞₂ (ofRV W z' ⊞₂ B.sub6 W) = ofRV W (paired z z') ⊞₂ B.sub6 W := by
  rw [(ofRV_paired_eq_ofRV h).1, MetricCone.Struct39.eq520 (sub_top_eq_zero B) (struct_top_sub2 ((dependsOnRV_ofRV h.1).on hz)).symm
    (struct_top_sub2 ((dependsOnRV_ofRV h.2.1).on hz')).symm]

theorem smul_sub_eq_smul {B : Struct4} {x y : W.M.F} (hx : B.Supported x) (hy : B.Supported y) (θ : ℝ≥0) :
    x ⊞₂ θ • (y ⊞₂ B.sub6 W) = (x ⊞₂ θ • y) ⊞₂ θ • B.sub6 W := by
  rw [smul_eq_smul, MetricCone.Struct39.eq520 (smul_zero2 (sub_top_eq_zero B) θ) ((struct_top_sub2 hx).symm.smul8 θ)
    ((struct_top_sub2 ((zeroZero_abs_supported_and B).1.smul θ _ hy)).symm.smul8 θ)]

variable [Fintype Γ] [AddCommGroup Γ]
structure EqvIsSumIsUniform (θ : ℝ≥0) (M P : (Omega → Γ) → W.M.F) : Prop where
  eqvIs2 : EqvIsUniformImp M
  fn98 : EqvIsUniformImp P
  sum : ∀ e, IsUniform e → P e ⊞₂ M e = θ • ofRV W e
  le : Le M fun e => θ • ofRV W e
  neg : ∀ e, IsUniform e → M (fun ω => -e ω) = M e

def ofRVEqGt (W : FieldSystem K) (I : Finset CoordIdx) (e w : Omega → Γ) : W.M.F :=
  ofRV W (fun ω => e ω + w ω) ⊞₂ leSubTopDef W I

variable {θ : ℝ≥0} {M P : (Omega → Γ) → W.M.F} {I J J' : Finset CoordIdx} {e w w' : Omega → Γ}

omit [W.IsDense] in
theorem exists_struct_and_sub (he : GeneralPosition I e) (hw : GeneralPosition J w) (hd : Disjoint I J) :
    (∃ B : Struct4, B.Is e ∧ B.sub6 W = ofRVEqGt W (I ∪ J) e w) ∧ ∃ B : Struct4, B.Is w ∧ B.sub6 W = ofRVEqGt W (I ∪ J) e w := by
  have g₁ := (he.paired hw hd).generalPosition_comp (f := fun x => (x.1, x.1 + x.2))
    (Finite.injective_iff_bijective.1 fun x y h => by
      obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1 h
      exact Prod.ext h₁ (add_left_cancel (h₂.trans (congrArg (· + y.2) h₁.symm))))
  have g₂ := (he.paired hw hd).generalPosition_comp (f := fun x => (x.2, x.1 + x.2))
    (Finite.injective_iff_bijective.1 fun x y h => by
      obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1 h
      exact Prod.ext (add_right_cancel (h₂.trans (congrArg _ h₁.symm))) h₁)
  obtain ⟨B₁, B₂, s, b₁, b₂⟩ := Struct4.aux238 (E := e) (E' := fun ω => e ω + w ω) g₁.is g₁.isUniform
  obtain ⟨B₃, B₄, s', b₃, b₄⟩ := Struct4.aux238 (E := w) (E' := fun ω => e ω + w ω) g₂.is g₂.isUniform
  exact ⟨⟨B₁, b₁, by rw [s.fn156.2.2, b₂.top, oneEq_sub_eq_leSub, ofRVEqGt]⟩, B₃, b₃, by
    rw [s'.fn156.2.2, b₄.top, oneEq_sub_eq_leSub, ofRVEqGt]⟩

omit [W.IsDense] in
theorem supportedIn_union_ofRV_union (he : GeneralPosition I e) (hw : GeneralPosition J w) (hd : Disjoint I J) :
    SupportedIn (I ∪ J) (ofRVEqGt W (I ∪ J) e w) := by
  have g := he.paired hw hd
  have f : FactorsThru (fun ω => e ω + w ω) (paired e w) := factorsThru (paired e w) fun x => x.1 + x.2
  refine (zeroZero_abs_supportedIn_and _).1.box _ (g.supportedIn5 ((dependsOnRV_ofRV (g.isUniform.1.aux405 f)).mono f)) _ ?_
  rw [← oneEq_sub_eq_leSub]
  exact oneEq_supported_iff_supportedIn2.1 (Struct4.supported_top _).2

theorem EqvIsSumIsUniform.swap (h : EqvIsSumIsUniform θ M P) (he : GeneralPosition I e) (hw : GeneralPosition J w) (hd : Disjoint I J) :
    M e ⊞₂ θ • ofRVEqGt W (I ∪ J) e w = M w ⊞₂ θ • ofRVEqGt W (I ∪ J) e w := by
  have g := he.paired hw hd
  have f : FactorsThru (fun ω => e ω + w ω) (paired e w) := factorsThru (paired e w) fun x => x.1 + x.2
  have u := isUniform_paired_iff_isUniform.1 (isUniform_comp g.isUniform (f := fun x => (-x.2, x.1 + x.2))
    (Finite.injective_iff_bijective.1 fun x y h => by
      obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1 h
      have h₁ : x.2 = y.2 := neg_injective h₁
      exact Prod.ext (add_right_cancel (h₂.trans (congrArg _ h₁.symm))) h₁) :
    IsUniform (paired (fun ω => -w ω) fun ω => e ω + w ω))
  have lamInvPow := eq_gt_add_smul h.eqvIs2.eqv h.le u.1 u.2.2 id
  have on := supported5 g.is ((dependsOnRV_ofRV (W := W) u.2.1.1).mono f)
  simp only [id, neg_add_cancel_comm_assoc] at lamInvPow
  rw [ofRVEqGt, ← oneEq_sub_eq_leSub, smul_sub_eq_smul (supported5 g.is ((h.eqvIs2.eqv.dependsOnRV he.isUniform).mono (factorsThru_paired3 e w))) on,
    smul_sub_eq_smul (supported5 g.is ((h.eqvIs2.eqv.dependsOnRV hw.isUniform).mono (factorsThru_paired e w))) on, ← h.neg w hw.isUniform, ← lamInvPow]

theorem EqvIsSumIsUniform.opposite2 (h : EqvIsSumIsUniform θ M P) (hw : IsUniform w) {B : Struct4} (hB : B.Is w) :
    (M w ⊞₂ θ • B.sub6 W) ⊞₂ P w = 0 ∧ InPolar (M w ⊞₂ θ • B.sub6 W) ∧ B.Supported (M w ⊞₂ θ • B.sub6 W) := by
  have x2 := supported5 hB (h.eqvIs2.eqv.dependsOnRV hw)
  have x3 := supported5 hB (h.fn98.eqv.dependsOnRV hw)
  refine ⟨?_, (inPolar_smul_and_inPolar B.opposite2 ⟨B.inPolar.1, B.supported_top.1.existsSupported⟩ ⟨B.inPolar.2, B.supported_top.2.existsSupported⟩ (h.eqvIs2.inPolar w hw)
    (Struct4.pred_top_sub2 x2) θ).2, (zeroZero_abs_supported_and B).1.box _ x2 _ ((zeroZero_abs_supported_and B).1.smul θ _ B.supported_top.2)⟩
  rw [eq70, ← MetricCone.Struct39.eq520 (smul_zero2 (sub_top_eq_zero B) θ) ((struct_top_sub2 x3).symm.smul8 θ)
    ((struct_top_sub2 x2).symm.smul8 θ), h.sum w hw, ← hB.top]
  exact smul_zero2 B.opposite2 θ

theorem EqvIsSumIsUniform.neImpImp (h : EqvIsSumIsUniform θ M P) (he : GeneralPosition I e) (hw : GeneralPosition J w) (hw' : GeneralPosition J' w') (hd : Disjoint I J)
    (hd' : Disjoint I J') (tendstoAtTop : Disjoint J J') :
    inner_ (M e ⊞₂ θ • ofRVEqGt W (I ∪ J') e w') (M e ⊞₂ θ • ofRVEqGt W (I ∪ J) e w) = 0 ∧
      inner_ (M e ⊞₂ θ • ofRVEqGt W (I ∪ J') e w') (P w) = 0 := by
  have d₃ : Disjoint (I ∪ J) J' := Finset.disjoint_union_left.2 ⟨hd', tendstoAtTop⟩
  have d4 : Disjoint (I ∪ J') J := Finset.disjoint_union_left.2 ⟨hd, tendstoAtTop.symm⟩
  constructor
  · let x : Omega → Γ := fun ω => e ω + w ω + w' ω
    have g : GeneralPosition (I ∪ J ∪ J') (paired w (paired w' x)) := ((he.paired hw hd).paired hw' d₃).generalPosition_comp
      (f := fun y => (y.1.2, y.2, y.1.1 + y.1.2 + y.2)) (Function.bijective_iff_has_inverse.2
        ⟨fun y => ((y.2.2 - y.2.1 - y.1, y.1), y.2.1), fun y => by simp, fun y => by simp⟩)
    obtain ⟨mulSub, x2, h6⟩ := isUniform_paired_iff_isUniform.1 g.isUniform
    obtain ⟨B₁, B₂, s, b₁, b₂⟩ := Struct4.aux238 g.is g.isUniform
    obtain ⟨B₃, B₄, s', b₃, b₄⟩ := Struct4.aux238 b₂ x2
    have prodFinAdd := factorsThru_paired3 w (paired w' x)
    have fw' : FactorsThru w' (paired w (paired w' x)) := factorsThru (paired w (paired w' x)) fun y => y.2.1
    have fx : FactorsThru x (paired w (paired w' x)) := factorsThru (paired w (paired w' x)) fun y => y.2.2
    have fn162 : ∀ {J J' : Finset CoordIdx} {w w' : Omega → Γ}, GeneralPosition J w → GeneralPosition J' w' → Disjoint I J → Disjoint (I ∪ J) J' →
        ofRVEqGt W (I ∪ J) e w = ofRV W (paired (fun ω => e ω + w ω + w' ω) w') ⊞₂ leSubTopDef W (I ∪ J ∪ J') := by
      intro J J' w w' hw hw' hd d₃
      have g := (he.paired hw hd).paired hw' d₃
      have f : FactorsThru (fun ω => e ω + w ω) (paired e w) := factorsThru (paired e w) fun x => x.1 + x.2
      rw [ofRVEqGt, hw'.leSub_eq_ofRV_leSub_union d₃, ← oneEq_sub_eq_leSub, ofRV_sub_eq_ofRV (((he.paired hw hd).aux451 hw' d₃).mono f fun _ _ e => e)
        (leKer g.is fun a b e => f a b (factorsThru_paired3 _ _ a b e)) (leKer g.is (factorsThru_paired _ _))]
      congr 1
      refine ofRV_eq_ofRV3 (fun a b h => ?_) fun a b h => ?_ <;> obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1 h
      · exact Prod.ext (add_right_cancel (h₁.trans (congrArg _ h₂.symm))) h₂
      · exact Prod.ext (congrArg₂ (· + ·) h₁ h₂) h₂
    have n₁ : B₁.sub6 W = ofRVEqGt W (I ∪ J) e w := by
      rw [s.fn156.2.2, b₂.top, oneEq_sub_eq_leSub, fn162 hw hw' hd d₃]
      congr 1
      exact ofRV_eq_ofRV3 (factorsThru _ Prod.swap) (factorsThru _ Prod.swap)
    have n₃ : B₃.sub6 W = ofRVEqGt W (I ∪ J') e w' := by
      rw [s'.fn156.2.2, b₄.top, s.symm.fn156.2.2, b₁.top,
        ofRV_sub_eq_ofRV (h6.symm.mono (factorsThru_paired w' x) fun _ _ e => e) (leKer g.is fx) (leKer g.is prodFinAdd),
        fn162 hw' hw hd' d4, oneEq_sub_eq_leSub, Finset.union_right_comm]
      simp only [x, add_right_comm]
    rw [h.swap he hw hd, h.swap he hw' hd', ← n₁, ← n₃, inner__eq_inner_]
    exact inner__eq_zero20 (h.opposite2 mulSub b₁).2.1 (h.opposite2 mulSub b₁).2.2 (s.pred71 (s'.on (h.opposite2 hw'.isUniform b₃).2.2))
  · rw [inner__eq_inner_]
    exact inner__eq_zero22 d4.symm (h.fn98.inPolar w hw.isUniform) (hw.supportedIn5 (h.fn98.eqv.dependsOnRV hw.isUniform))
      ((zeroZero_abs_supportedIn_and _).1.box _ ((he.supportedIn5 (h.eqvIs2.eqv.dependsOnRV he.isUniform)).mono Finset.subset_union_left) _
        ((zeroZero_abs_supportedIn_and _).1.smul θ _ (supportedIn_union_ofRV_union he hw' hd')))

theorem EqvIsSumIsUniform.inclOf (h : EqvIsSumIsUniform θ M P) (he : GeneralPosition I e) {J : ℕ → Finset CoordIdx} {w : ℕ → Omega → Γ}
    (hw : ∀ i, GeneralPosition (J i) (w i)) (hd : ∀ i, Disjoint I (J i)) (tendstoAtTop : ∀ i i', i ≠ i' → Disjoint (J i) (J i'))
    {ξ : W.M.F} (hξ : DependsOnRV e ξ) (hip : θ * inner_ ξ (ofRV W e) ≤ inner_ ξ (M e)) (n : ℕ) :
    nrm (inclOf (fun i => (ξ ⊞₂ M e) ⊞₂ θ • ofRVEqGt W (I ∪ J i) e (w i)) n) ^ 2 ≤ nrm ξ ^ 2 + nrm (P e) ^ 2 / (n + 1) ∧
      dist (inclOf (fun i => (ξ ⊞₂ M e) ⊞₂ θ • ofRVEqGt W (I ∪ J i) e (w i)) n) ξ ^ 2 ≤ nrm (P e) ^ 2 / (n + 1) := by
  have par : ∀ i {y : W.M.F}, DependsOnRV e y → MetricCone.Struct39 (ofRVEqGt W (I ∪ J i) e (w i)) (ofRV W e) y ∧
      ofRVEqGt W (I ∪ J i) e (w i) ⊞₂ ofRV W e = 0 := fun i y hy => by
    obtain ⟨B, hB, n⟩ := (exists_struct_and_sub (W := W) he (hw i) (hd i)).1
    rw [← n, ← hB.top]
    exact ⟨(struct_top_sub2 (supported5 hB hy)).symm, sub_top_eq_zero B⟩
  have opposite2 : ∀ i, (M e ⊞₂ θ • ofRVEqGt W (I ∪ J i) e (w i)) ⊞₂ P (w i) = 0 := fun i => by
    obtain ⟨B, hB, n⟩ := (exists_struct_and_sub (W := W) he (hw i) (hd i)).2
    rw [h.swap he (hw i) (hd i), ← n]
    exact (h.opposite2 (hw i).isUniform hB).1
  have assoc : ∀ i, (ξ ⊞₂ M e) ⊞₂ θ • ofRVEqGt W (I ∪ J i) e (w i) = ξ ⊞₂ (M e ⊞₂ θ • ofRVEqGt W (I ∪ J i) e (w i)) :=
    fun i => MetricCone.Struct39.eq520 (smul_zero2 (par i hξ).2 θ) ((par i hξ).1.smul8 θ)
      ((par i (h.eqvIs2.eqv.dependsOnRV he.isUniform)).1.smul8 θ)
  simp only [assoc]
  refine nrm_inclOf_eq_gt opposite2 (fun i => ?_) (fun i i' hi => h.neImpImp he (hw i) (hw i') (hd i) (hd i') (tendstoAtTop i i' hi.symm))
    (fun i => ?_) n
  · have h₁ : inner_ ξ (P (w i)) = 0 := by
      rw [inner__eq_inner_]
      exact inner__eq_zero8 ((hw i).aux451 he (hd i).symm) (h.fn98.inPolar _ (hw i).isUniform) (h.fn98.eqv.dependsOnRV (hw i).isUniform) hξ
    have h₂ := inner__add_inner__le (opposite2 i) ξ
    have h₃ := inner__add_inner__inner_ ξ (M e) (θ • ofRVEqGt W (I ∪ J i) e (w i))
    have h₄ : _ + _ = _ := (par i hξ).1
    rw [inner__smul_eq_mul_inner_2] at h₃
    exact ⟨le_antisymm (by linarith) (by nlinarith), h₁⟩
  · obtain ⟨g, hg⟩ := conj' he.isUniform.1 (hw i).isUniform.1 fun c => (he.isUniform.2 c).trans ((hw i).isUniform.2 c).symm
    rw [← (nrm_eq_nrm_and (opposite2 i)).1, ← hg, ← h.fn98.eqv g e he.isUniform, ← inner__eq_nrm_pow2, inner_SmulEqInner_, inner__eq_nrm_pow2]

end CoreLib.ModP.NSFn2
