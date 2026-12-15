module

public import Arithmetic.CoreLib.Networks.EqGtZeroElim
public import Arithmetic.CoreLib.Networks.FintypeImpHyperfilterDefFilter
public import Arithmetic.CoreLib.Networks.GaussianRealLeOneSub

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace CoreLib.Networks.NSAux5

variable {F F' : Flat} {I : Finset BitIdx} {x : VarPath BitIdx} {r : FintypeImpTagNamespace (Pred30 I) (Pred30 I)}

theorem FintypeImpHyperfilterDefFilter.map_comp_map_comp_eq_map_eq {r₀ : FintypeImpTagNamespace (VarPath BitIdx) (VarPath BitIdx)} (h : FintypeImpHyperfilterDefFilter F F' I r) (h₀ : FinsetBitIdxFintype F r₀)
    {ι κ : Type} [Fintype ι] [Fintype κ] (b : κ → Tag (VarPath BitIdx)) (a : ι → Tag (VarPath BitIdx)) (m : Matrix κ ι ℚ)
    (hb : ∀ k, field45 I (b k).c) (ha : ∀ i, field45 I (a i).c) :
    r.N (Tag.map (fn18 I) ∘ b) (Tag.map (fn18 I) ∘ a) m = r₀.N b a m := by
  refine NNReal.coe_injective (tendsto_nhds_unique (h _ _ m) (((h₀ I b a m hb ha).comp tendsto_abbrevHyperfilter_eq_gt2).congr
    fun z => eqGt_eq_eqGt6 one_pos (fun k => ?_) (fun i => ?_) m))
  · simp only [Function.comp, Tag.map, eq_eqOption (hb k), one_mul]
    exact eqv10 _
  · simp only [Function.comp, Tag.map, one_mul]
    exact eqv8 (eqv4 (auxTheorem_eqv_eqOption (ha i) z)) _

theorem FintypeImpHyperfilterDefFilter.fintypeImp5 (hF : F.Pred35) (h : FintypeImpHyperfilterDefFilter F F' I r) (p : VarPathBitIdxDiv I) :
    r.FintypeImpTag4 (.inr p) (fn18 I VarPath.trivObj) :=
  FintypeImpTag5.fintypeImp5 F one_pos @h tendstoEq_hyperfilterDef_filter2 (Eventually.of_forall fun z => (aux500 z).2) (inr_mul_le_zero hF p)

theorem FintypeImpHyperfilterDefFilter.fintypeImpTrivObj (hm : StructPlaneEq F F') (hF' : F'.Pred35) (h : FintypeImpHyperfilterDefFilter F F' I r) (p : VarPathBitIdxDiv I) :
    r.FintypeImpTag3 (.inr p) (fn18 I VarPath.trivObj) :=
  FintypeImpMatrix.FintypeImpTag4.fintypeImp30 (FintypeImpHyperfilterDefFilter.fintypeImp5 hF' (FintypeImpHyperfilterDefFilter.aux27 hm @h) p)

theorem FintypeImpHyperfilterDefFilter.tendsto_eq_gt3 (h : FintypeImpHyperfilterDefFilter F F' I r) (p : VarPathBitIdxDiv I) (hx : field45 I x) :
    Tendsto (fun z : ℕ × AbbrevHyperfilterDefUltrafilter => (paired 1 (eq37 F I (.inr p) z) (eqOptionExistsMemAbbrev I z.2.2.2 x)).ex F 1) hyperfilterDefTheoremImp
      (𝓝 (r.one_one ⟨.inr p, 0⟩ ⟨fn18 I x, 0⟩)) :=
  (FintypeImpTag5.one_one F @h _ _).congr fun z => paired_eq_paired one_pos (eqv10 _) (auxTheorem_eqv_eqOption hx z)

theorem lt_pow_one_add {ϑ p : ℝ} (hp : p < ϑ) : ∀ᶠ n : ℕ in atTop, p < ϑ ^ (1 + (1 / (n + 1) : ℝ)) := by
  have h6 : Tendsto (fun n : ℕ => 1 + (1 / (n + 1) : ℝ)) atTop (𝓝 1) := by
    simpa using tendsto_one_div_add_atTop_nhds_zero_nat.const_add (1 : ℝ)
  have hlim := (tendsto_const_nhds (x := ϑ)).rpow h6 (Or.inr one_pos)
  rw [Real.rpow_one] at hlim
  exact hlim.eventually_const_lt hp

theorem FintypeImpHyperfilterDefFilter.target (hF : F.Pred35) (h : FintypeImpHyperfilterDefFilter F F' I r) (hx : field45 I x) (hσ : 0 < field41 I x)
    (fn94 : OneGeZero F I x) (b : ℝ) :
    Struct37 r (fn18 I VarPath.trivObj) (fun y => fn18 I (aux48 x y)) (field41 I x) b (andZeroLt I x b) := by
  rw [andZero_eq_inr hx hσ]
  refine ⟨FintypeImpHyperfilterDefFilter.fintypeImp5 hF @h _, fun y hy => le_of_forall_gt_imp_ge_of_dense fun p hp => ?_,
    le_of_forall_lt_imp_le_of_dense fun p hp => ?_⟩
  · exact le_of_tendsto (FintypeImpHyperfilterDefFilter.tendsto_eq_gt3 @h _ (hx.aux48 y)) (aux491 fun m =>
      Eventually.of_forall fun n => paired_one_eqEq_rescaleBy hF hx hσ fn94 (one_div_add_one_mem_ioc_zero n).1 (one_div_add_one_mem_ioc_zero m) hy hp)
  · rw [aux_zero_eq_trivObj]
    refine ge_of_tendsto (FintypeImpHyperfilterDefFilter.tendsto_eq_gt3 @h _ (field_trivObj2 I)) (aux491 fun m =>
      (lt_pow_one_add hp).mono fun n hn => ?_)
    filter_upwards [le_paired_one_eqEq hF hx hσ fn94 (one_div_add_one_mem_ioc_zero n).1 (one_div_add_one_mem_ioc_zero m) hn] with Ξ x2
    filter_upwards [x2] with j hj
    exact hj.trans_eq (paired_eq_paired one_pos (eqv10 _) (eqv4 eqOption_trivObj_eqvEq))

theorem struct33 {C R : Type} {r : FintypeImpTagNamespace C R} {c₀ u : C} {pr : ℝ → R} {σ b : ℝ} (hσ : 0 < σ)
    (h : Struct37 r.aux27 c₀ pr σ (-b) u) : Struct32 r c₀ pr σ b u where
  below := FintypeImpMatrix.FintypeImpTag4.fintypeImp30 h.below
  kill y hy := by simpa only [oneOne_zero_eq_oneOne, mul_neg] using h.kill y hy
  mass := (gaussianReal_le_one_sub hσ b).trans (h.mass.trans_eq (oneOne_zero_eq_oneOne r _ _))

def absNoneEqGtEqEq (F : Flat) (I : Finset BitIdx) : Option (VarPathBitIdxDiv I) → ∀ σ : AbbrevHyperfilterDefUltrafilter, LabelledNetwork (CMFieldProperties I σ.2.2)
  | none, _ => LabelledNetwork.eqEq8 _
  | some p, σ => (eqEqOneDiv F I p σ).aux27

def elimTrivObjInr (I : Finset BitIdx) (o : Option (VarPathBitIdxDiv I)) : Pred30 I := o.elim (fn18 I VarPath.trivObj) .inr

theorem nonempty_cMFieldProperties (I : Finset BitIdx) : ∀ᶠ σ in (hyperfilterDefAbbrevHyperfilterDef : Filter AbbrevHyperfilterDefUltrafilter), Nonempty (CMFieldProperties I σ.2.2) :=
  (tendsto_abbrevHyperfilter_eq_gt_hyperfilterDef.eventually (eventually_ge_atTop #I)).mono fun _ => CMFieldProperties.nonempty6

theorem existsLe_hyperfilterDef_filter2 : ExistsLeDef (hyperfilterDefAbbrevHyperfilterDef : Filter AbbrevHyperfilterDefUltrafilter) (absNoneEqGtEqEq F I)
  | none => ⟨0, Eventually.of_forall fun _ => by simp [absNoneEqGtEqEq, LabelledNetwork.field23, LabelledNetwork.eqEq8]⟩
  | some p => by simpa only [absNoneEqGtEqEq, LabelledNetwork.field_eq_field5] using existsLe_hyperfilterDef_filter p

theorem existsMem_hyperfilterDef_filter (hm : StructPlaneEq F F') (hF' : F'.Pred35) :
    ExistsMemIoc F (hyperfilterDefAbbrevHyperfilterDef : Filter AbbrevHyperfilterDefUltrafilter) (absNoneEqGtEqEq F' I) fun (_ : Unit) σ => LabelledNetwork.eqEq8 (CMFieldProperties I σ.2.2) := by
  refine fun c _ => ⟨1, fun η hη => ?_⟩
  filter_upwards [tendsto_abbrevHyperfilter_eq_gt_hyperfilterDef.eventually (eventually_ge_atTop #I)] with σ hσ
  have := CMFieldProperties.nonempty6 hσ
  rcases c with _ | p
  · exact (paired_eq_paired one_pos (LabelledNetwork.rescaleBy_eqvEq2 η) (LabelledNetwork.rescaleBy_eqvEq2 η)).trans_le (paired_eqEq_eq_one F zero_le_one 1).le
  · rw [absNoneEqGtEqEq, ← rescaleBy_aux_eq_rescaleBy, paired_aux_eq_paired hm]
    refine (paired_le_paired_eqEq one_pos (eqEq_rescaleBy_mul_eq hF' hη.1.le _ hσ).le _).trans ?_
    exact (paired_eq_paired one_pos (eqv10 _) (eqvEq3 (LabelledNetwork.rescaleBy_eqvEq2 η))).trans_le
      (paired_eqEq_eq_one F' zero_le_one 1).le

theorem auxTheorem_elimTriv_eqv_rescaleBy (c : Option (VarPathBitIdxDiv I)) (z : ℕ × AbbrevHyperfilterDefUltrafilter) :
    (auxTheoremField F I (elimTrivObjInr I c) z).Eqv (rescaleByOneDiv (absNoneEqGtEqEq F I) c z) := by
  rcases c with _ | p
  · exact eqv3 (auxTheorem_trivObj_eqvEq z) (eqv4 (LabelledNetwork.rescaleBy_eqvEq2 _))
  · rw [rescaleByOneDiv, absNoneEqGtEqEq, ← rescaleBy_aux_eq_rescaleBy]
    exact eqv10 _

theorem FintypeImpHyperfilterDefFilter.aux52 (hm : StructPlaneEq F F') (hF : F.Pred35) (hF' : F'.Pred35) (h : FintypeImpHyperfilterDefFilter F F' I r)
    {ι ρ : Type} [Fintype ι] [Fintype ρ] [DecidableEq ρ] (a : ι → Pred30 I) (v : Matrix ρ ι ℚ) {c : ℝ} (hc : 0 ≤ c)
    (ha : ∀ i, ∃ o, elimTrivObjInr I o = a i) :
    (r.N (fun _ : ρ => ⟨fn18 I VarPath.trivObj, 0⟩) (Sum.elim (fun i => ⟨a i, c⟩) fun _ : ρ => ⟨fn18 I VarPath.trivObj, 0⟩)
        (Matrix.fromCols v 1) : ℝ) =
      (Real.exp c - 1) * r.N (fun _ : ρ => ⟨fn18 I VarPath.trivObj, 0⟩) (fun i => ⟨a i, 0⟩) v + Fintype.card ρ := by
  choose o ho using ha
  obtain rfl : a = fun i => elimTrivObjInr I (o i) := funext fun i => (ho i).symm
  set r' : FintypeImpTagNamespace (Option (VarPathBitIdxDiv I)) Unit :=
    r.pull (Tag.eq30 (elimTrivObjInr I)) (Tag.eq30 fun _ => fn18 I VarPath.trivObj) with hr'
  have hrk : FintypeImpTag5 F (A := fun z : ℕ × AbbrevHyperfilterDefUltrafilter => CMFieldProperties I z.2.2.2) hyperfilterDefTheoremImp 1 (rescaleByOneDiv (absNoneEqGtEqEq F' I))
      (fun _ _ => LabelledNetwork.eqEq8 _) r' :=
    FintypeImpTag5.congr F one_pos (FintypeImpTag5.pull F @h (elimTrivObjInr I) fun _ : Unit => fn18 I VarPath.trivObj)
      (fun c => Eventually.of_forall (auxTheorem_elimTriv_eqv_rescaleBy c)) fun _ => Eventually.of_forall aux500
  have hbelow : ∀ c, r'.FintypeImpTag3 c none := by
    rintro (_ | p) ι κ _ _ b a m t
    · exact le_rfl
    · have e : ∀ c, Tag.eq30 (elimTrivObjInr I) ∘ (fun o : Option ι => o.elim ⟨c, t⟩ a) =
          fun o => o.elim ⟨elimTrivObjInr I c, t⟩ (Tag.map (elimTrivObjInr I) ∘ a) := fun c => funext fun o => by cases o <;> rfl
      simp only [hr', FintypeImpMatrix.pull, e]
      exact FintypeImpHyperfilterDefFilter.fintypeImpTrivObj hm hF' @h p _ _ m t
  have hpure := eq_gt_zero_elim hF (nonempty_cMFieldProperties I) existsLe_hyperfilterDef_filter2 (existsMem_hyperfilterDef_filter hm hF') (c₀ := none)
    (Eventually.of_forall fun _ => eqv10 _) @hrk hbelow o v hc
  simp only [hr', FintypeImpMatrix.pull, Sum.comp_elim] at hpure
  exact hpure

theorem elim_eq_gt_sub {C R κ ρ : Type} [Fintype κ] [Fintype ρ] [DecidableEq ρ] {r : FintypeImpTagNamespace C R} {c₀ : C} {r₀ : R}
    {b : κ → R} {v : Matrix κ ρ ℚ} {c : ℝ}
    (h : (r.aux27.N (fun _ : ρ => ⟨c₀, 0⟩) (Sum.elim (fun k => ⟨b k, c⟩) fun _ : ρ => ⟨r₀, 0⟩)
        (Matrix.fromCols v.transpose 1) : ℝ) =
      (Real.exp c - 1) * r.aux27.N (fun _ : ρ => ⟨c₀, 0⟩) (fun k => ⟨b k, 0⟩) v.transpose + Fintype.card ρ) :
    (r.N (Sum.elim (fun k => ⟨b k, -c⟩) fun _ : ρ => ⟨r₀, 0⟩) (fun _ : ρ => ⟨c₀, 0⟩) (Matrix.fromRows v 1) : ℝ) =
      (Real.exp c - 1) * r.N (fun k => ⟨b k, 0⟩) (fun _ : ρ => ⟨c₀, 0⟩) v + Fintype.card ρ := by
  rw [r.eq_sub_comp_sub_comp_transpose, r.eq_sub_comp_sub_comp_transpose, Sum.comp_elim, Matrix.transpose_fromCols, Matrix.transpose_transpose,
    Matrix.transpose_one] at h
  simpa only [Function.comp_def, Tag.sub6, neg_zero] using h

theorem elimTriv_eq {c : Pred30 I} {g : ℝ → ℝ}
    (h : c = fn18 I VarPath.trivObj ∨ ∃ x b, field45 I x ∧ 0 < field41 I x ∧ c = andZeroLt I x (g b)) : ∃ o, elimTrivObjInr I o = c := by
  rcases h with rfl | ⟨x, b, hx, hσ, rfl⟩
  · exact ⟨none, rfl⟩
  · exact ⟨some ⟨(x, g b), hx, hσ⟩, (andZero_eq_inr hx hσ _).symm⟩

structure ImpImp5 (F F' : Flat) (r₀ : FintypeImpTagNamespace (VarPath BitIdx) (VarPath BitIdx)) : Prop where
  mirror : StructPlaneEq F F'
  fn14 : F.Pred35
  pred2 : F'.Pred35
  finsetBit : FinsetBitIdxFintype F r₀
  field113 : MoveFintypeImp r₀

variable {r₀ : FintypeImpTagNamespace (VarPath BitIdx) (VarPath BitIdx)} (S : ImpImp5 F F' r₀) (h : FintypeImpHyperfilterDefFilter F F' I r)
include S h

theorem ImpImp5.fn184 (x : VarPath BitIdx) (b : ℝ) (hx : field45 I x) (hσ : 0 < field41 I x) :
    Struct32 r (fn18 I VarPath.trivObj) (fun y => fn18 I (aux48 x y)) (field41 I x) b (andZeroLt I x (-b)) :=
  struct33 hσ (FintypeImpHyperfilterDefFilter.target S.pred2 (FintypeImpHyperfilterDefFilter.aux27 S.mirror @h) hx hσ
    (oneGe3 S.mirror S.finsetBit S.field113 hx) (-b))

theorem ImpImp5.target (x : VarPath BitIdx) (b : ℝ) (hx : field45 I x) (hσ : 0 < field41 I x) :
    Struct37 r (fn18 I VarPath.trivObj) (fun y => fn18 I (aux48 x y)) (field41 I x) b (andZeroLt I x b) :=
  FintypeImpHyperfilterDefFilter.target S.fn14 @h hx hσ (oneGe2 S.finsetBit S.field113 hx) b

omit S h in
def ImpImp5.eqPredEq (S : ImpImp5 F F' r₀) (h : FintypeImpHyperfilterDefFilter F F' I r) (hs : r.Struct55) : VarPathBitIdxImp r₀ I where
  C := Pred30 I
  R := Pred30 I
  r := r
  pc := fn18 I
  pr := fn18 I
  field146 x b := andZeroLt I x (-b)
  sτ := andZeroLt I
  struct := hs
  agree := FintypeImpHyperfilterDefFilter.map_comp_map_comp_eq_map_eq @h S.finsetBit
  source := S.fn184 @h
  target := S.target @h
  aux52 a v _ hc ha := FintypeImpHyperfilterDefFilter.aux52 S.mirror S.fn14 S.pred2 @h a v hc fun i => elimTriv_eq (ha i)
  field59 b v _ hc hb := elim_eq_gt_sub (FintypeImpHyperfilterDefFilter.aux52 S.mirror.symm S.pred2 S.fn14 (FintypeImpHyperfilterDefFilter.aux27 S.mirror @h)
    b v.transpose hc fun k => elimTriv_eq (g := id) (hb k))

end CoreLib.Networks.NSAux5
