module

public import Arithmetic.CoreLib.Networks.EqEqRescaleByMulEq
public import Arithmetic.CoreLib.Networks.PairedEqPaired

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace CoreLib.Networks.NSAux5

abbrev VarPathBitIdxDivFieldAbbrev (I : Finset BitIdx) : Type := {x : VarPath BitIdx // field45 I x}
abbrev VarPathBitIdxDiv (I : Finset BitIdx) : Type := {p : VarPath BitIdx × ℝ // field45 I p.1 ∧ 0 < field41 I p.1}
abbrev Pred30 (I : Finset BitIdx) : Type := VarPathBitIdxDivFieldAbbrev I ⊕ VarPathBitIdxDiv I

open Classical in
def fn18 (I : Finset BitIdx) (x : VarPath BitIdx) : Pred30 I := .inl (if h : field45 I x then ⟨x, h⟩ else ⟨VarPath.trivObj, field_trivObj2 I⟩)

open Classical in
def andZeroLt (I : Finset BitIdx) (x : VarPath BitIdx) (b : ℝ) : Pred30 I :=
  if h : field45 I x ∧ 0 < field41 I x then .inr ⟨(x, b), h⟩ else fn18 I VarPath.trivObj

variable {F F' : Flat} {I : Finset BitIdx} {x : VarPath BitIdx}

theorem eq_inl (hx : field45 I x) : fn18 I x = .inl ⟨x, hx⟩ := by rw [fn18, dite_eq_left hx]

theorem andZero_eq_inr (hx : field45 I x) (hσ : 0 < field41 I x) (b : ℝ) : andZeroLt I x b = .inr ⟨(x, b), hx, hσ⟩ :=
  dite_eq_left (And.intro hx hσ)

abbrev AbbrevHyperfilterDefUltrafilter : Type := ℕ × ℕ × ℕ
abbrev hyperfilterDefAbbrevHyperfilterDef : Ultrafilter AbbrevHyperfilterDefUltrafilter := fn213 hyperfilterDefFinsetBit (fn213 hyperfilterDefFinsetBit hyperfilterDefFinsetBit)
abbrev hyperfilterDefTheoremImp : Ultrafilter (ℕ × AbbrevHyperfilterDefUltrafilter) := fn213 hyperfilterDefFinsetBit hyperfilterDefAbbrevHyperfilterDef

theorem aux424 {p : AbbrevHyperfilterDefUltrafilter → Prop}
    (h : ∀ᶠ n in atTop, ∀ᶠ Ξ in atTop, ∀ᶠ j in (hyperfilterDefFinsetBit : Filter ℕ), p (n, Ξ, j)) : ∀ᶠ σ in (hyperfilterDefAbbrevHyperfilterDef : Filter AbbrevHyperfilterDefUltrafilter), p σ :=
  filter_iff_filter.2 ((h.filter_mono hyperfilterDef_filter_le_atTop2).mono fun _ hn => filter_iff_filter.2 (hn.filter_mono hyperfilterDef_filter_le_atTop2))

theorem aux491 {p : ℕ × AbbrevHyperfilterDefUltrafilter → Prop}
    (h : ∀ m, ∀ᶠ n in atTop, ∀ᶠ Ξ in atTop, ∀ᶠ j in (hyperfilterDefFinsetBit : Filter ℕ), p (m, n, Ξ, j)) :
    ∀ᶠ z in (hyperfilterDefTheoremImp : Filter (ℕ × AbbrevHyperfilterDefUltrafilter)), p z :=
  filter_iff_filter.2 (Eventually.of_forall fun m => aux424 (h m))

theorem tendsto_abbrevHyperfilter_eq_gt3 : Tendsto (fun σ : AbbrevHyperfilterDefUltrafilter => σ.2.2) hyperfilterDefAbbrevHyperfilterDef hyperfilterDefFinsetBit :=
  (tendsto_filter2 hyperfilterDefFinsetBit hyperfilterDefFinsetBit).comp (tendsto_filter2 hyperfilterDefFinsetBit (fn213 hyperfilterDefFinsetBit hyperfilterDefFinsetBit))

theorem tendsto_abbrevHyperfilter_eq_gt2 : Tendsto (fun z : ℕ × AbbrevHyperfilterDefUltrafilter => z.2.2.2) hyperfilterDefTheoremImp hyperfilterDefFinsetBit :=
  tendsto_abbrevHyperfilter_eq_gt3.comp (tendsto_filter2 hyperfilterDefFinsetBit hyperfilterDefAbbrevHyperfilterDef)

theorem tendsto_abbrevHyperfilter_eq_gt_hyperfilterDef : Tendsto (fun σ : AbbrevHyperfilterDefUltrafilter => σ.2.2) hyperfilterDefAbbrevHyperfilterDef atTop := tendsto_abbrevHyperfilter_eq_gt3.mono_right hyperfilterDef_filter_le_atTop2

theorem tendsto_abbrevHyperfilter_eq_gt : Tendsto (fun z : ℕ × AbbrevHyperfilterDefUltrafilter => z.2.2.2) hyperfilterDefTheoremImp atTop :=
  tendsto_abbrevHyperfilter_eq_gt2.mono_right hyperfilterDef_filter_le_atTop2

theorem le124 (I : Finset BitIdx) : ∀ᶠ z in (hyperfilterDefTheoremImp : Filter (ℕ × AbbrevHyperfilterDefUltrafilter)), #I ≤ z.2.2.2 :=
  tendsto_abbrevHyperfilter_eq_gt.eventually (eventually_ge_atTop #I)

theorem one_div_add_one_mem_ioc_zero (m : ℕ) : (1 / (m + 1) : ℝ) ∈ Set.Ioc (0 : ℝ) 1 :=
  ⟨Nat.one_div_pos_of_nat, div_le_one_of_le₀ (le_add_of_nonneg_left m.cast_nonneg) (by positivity)⟩

def eqEqOneDiv (F : Flat) (I : Finset BitIdx) (p : VarPathBitIdxDiv I) (σ : AbbrevHyperfilterDefUltrafilter) : LabelledNetwork (CMFieldProperties I σ.2.2) :=
  eqEqBoolRescaleBy F I p.1.1 p.1.2 (1 / (σ.1 + 1)) σ.2.1 σ.2.2

def eq37 (F : Flat) (I : Finset BitIdx) : Pred30 I → ∀ z : ℕ × AbbrevHyperfilterDefUltrafilter, LabelledNetwork (CMFieldProperties I z.2.2.2)
  | .inl y, z => eqOptionExistsMemAbbrev I z.2.2.2 y
  | .inr p, z => rescaleByOneDiv (eqEqOneDiv F I) p z

def auxTheoremField (F : Flat) (I : Finset BitIdx) (c : Pred30 I) (z : ℕ × AbbrevHyperfilterDefUltrafilter) : LabelledNetwork (CMFieldProperties I z.2.2.2) := (eq37 F I c z).aux27

theorem eq_eqOption (hx : field45 I x) (z : ℕ × AbbrevHyperfilterDefUltrafilter) : eq37 F I (fn18 I x) z = eqOptionExistsMemAbbrev I z.2.2.2 x := by
  rw [eq_inl hx, eq37]

theorem auxTheorem_eqv_eqOption (hx : field45 I x) (z : ℕ × AbbrevHyperfilterDefUltrafilter) : (auxTheoremField F I (fn18 I x) z).Eqv (eqOptionExistsMemAbbrev I z.2.2.2 x) := by
  rw [auxTheoremField, eq_eqOption hx]
  exact eqOption_eqv_eqOption

theorem aux500 (z : ℕ × AbbrevHyperfilterDefUltrafilter) : (eq37 F I (fn18 I VarPath.trivObj) z).EqvEqEqLabelledNetwork := by
  rw [eq_eqOption (field_trivObj2 I)]
  exact eqOption_trivObj_eqvEq

theorem auxTheorem_trivObj_eqvEq (z : ℕ × AbbrevHyperfilterDefUltrafilter) : (auxTheoremField F I (fn18 I VarPath.trivObj) z).EqvEqEqLabelledNetwork := eqvEq3 (aux500 z)

theorem auxTheorem_aux_eq (c : Pred30 I) (z : ℕ × AbbrevHyperfilterDefUltrafilter) : (auxTheoremField F I c z).aux27 = eq37 F I c z := aux_eq8 _

theorem existsLe_hyperfilterDef_filter : ExistsLeDef (hyperfilterDefAbbrevHyperfilterDef : Filter AbbrevHyperfilterDefUltrafilter) (eqEqOneDiv F I) := fun p =>
  ⟨3, aux424 (Eventually.of_forall fun n => Eventually.of_forall fun Ξ =>
    ((eqEq_field_le_add (one_div_add_one_mem_ioc_zero n).1.le Ξ).filter_mono hyperfilterDef_filter_le_atTop2).mono fun _ hj =>
      hj.trans (by linarith [(one_div_add_one_mem_ioc_zero n).2]))⟩

theorem tendstoEq_hyperfilterDef_filter2 : TendstoEqGt (hyperfilterDefTheoremImp : Filter (ℕ × AbbrevHyperfilterDefUltrafilter)) (eq37 F I)
  | .inl y => (tendsto_eq_gt_eqOption_field_atTop_zero I y).comp tendsto_abbrevHyperfilter_eq_gt
  | .inr p => existsLe_hyperfilterDef_filter.tendstoEq_eq_gt_hyperfilterDef p

theorem tendstoEq_hyperfilterDef_filter : TendstoEqGt (hyperfilterDefTheoremImp : Filter (ℕ × AbbrevHyperfilterDefUltrafilter)) (auxTheoremField F I) := fun c => by
  simpa only [auxTheoremField, LabelledNetwork.field_eq_field5] using tendstoEq_hyperfilterDef_filter2 c

theorem inr_mul_le_zero (hF : F.Pred35) (p : VarPathBitIdxDiv I) :
    ∀ᶠ z in (hyperfilterDefTheoremImp : Filter (ℕ × AbbrevHyperfilterDefUltrafilter)), (eq37 F I (.inr p) z).mul2 F ≤ 0 :=
  (le124 I).mono fun z hz => (eqEq_rescaleBy_mul_eq hF (one_div_add_one_mem_ioc_zero z.1).1.le _ hz).le

theorem field_and_hyperfilterDef_filter (hF : F.Pred35) (k : Pred30 I) : ∃ y, field45 I y ∧ ∀ᶠ z in (hyperfilterDefTheoremImp : Filter (ℕ × AbbrevHyperfilterDefUltrafilter)),
    ∀ u, (paired 1 (eq37 F I k z) u).ex F 1 ≤ (paired 1 (eqOptionExistsMemAbbrev I z.2.2.2 y) u).ex F 1 := by
  rcases k with y | p
  · exact ⟨y, y.2, Eventually.of_forall fun _ _ => le_rfl⟩
  · refine ⟨VarPath.trivObj, field_trivObj2 I, (inr_mul_le_zero hF p).mono fun z hz u => (paired_le_paired_eqEq one_pos hz u).trans ?_⟩
    exact (paired_eq_paired one_pos eqOption_trivObj_eqvEq (eqv10 u)).ge

theorem paired_one_auxTheorem_one (hm : StructPlaneEq F F') (hF : F.Pred35) (hF' : F'.Pred35) (c k : Pred30 I) :
    ∃ B : ℝ, ∀ᶠ z in (hyperfilterDefTheoremImp : Filter (ℕ × AbbrevHyperfilterDefUltrafilter)), (paired 1 (eq37 F I k z) (auxTheoremField F' I c z)).ex F 1 ≤ B := by
  obtain ⟨y, hy, hk⟩ := field_and_hyperfilterDef_filter hF k
  obtain ⟨x, hx, hc⟩ := field_and_hyperfilterDef_filter hF' c
  obtain ⟨B, hB⟩ := paired_eqOption_le F' hy hx one_pos
  refine ⟨B, ?_⟩
  filter_upwards [hk, hc, tendsto_abbrevHyperfilter_eq_gt.eventually hB] with z hk hc hB
  calc (paired 1 (eq37 F I k z) (auxTheoremField F' I c z)).ex F 1
      ≤ (paired 1 (eqOptionExistsMemAbbrev I z.2.2.2 y) (eq37 F' I c z).aux27).ex F 1 := hk _
    _ = (paired 1 (eq37 F' I c z) (eqOptionExistsMemAbbrev I z.2.2.2 y).aux27).ex F' 1 := paired_aux_eq_paired hm _ _
    _ ≤ (paired 1 (eqOptionExistsMemAbbrev I z.2.2.2 x) (eqOptionExistsMemAbbrev I z.2.2.2 y).aux27).ex F' 1 := hc _
    _ = (paired 1 (eqOptionExistsMemAbbrev I z.2.2.2 x) (eqOptionExistsMemAbbrev I z.2.2.2 y)).ex F' 1 := paired_eq_paired one_pos (eqv10 _) eqOption_eqv_eqOption
    _ ≤ B := hB

abbrev FintypeImpHyperfilterDefFilter (F F' : Flat) (I : Finset BitIdx) (r : FintypeImpTagNamespace (Pred30 I) (Pred30 I)) : Prop :=
  FintypeImpTag5 F (hyperfilterDefTheoremImp : Filter (ℕ × AbbrevHyperfilterDefUltrafilter)) 1 (auxTheoremField F' I) (eq37 F I) r

theorem fintypeImp_and_struct4 (hm : StructPlaneEq F F') (hF : F.Pred35) (hF' : F'.Pred35) (I : Finset BitIdx) :
    ∃ r, FintypeImpHyperfilterDefFilter F F' I r ∧ r.Struct55 :=
  fintypeImp_and_struct2 F hyperfilterDefTheoremImp one_pos _ _ tendstoEq_hyperfilterDef_filter tendstoEq_hyperfilterDef_filter2 (paired_one_auxTheorem_one hm hF hF')

theorem FintypeImpHyperfilterDefFilter.aux27 (hm : StructPlaneEq F F') {r : FintypeImpTagNamespace (Pred30 I) (Pred30 I)} (h : FintypeImpHyperfilterDefFilter F F' I r) :
    FintypeImpHyperfilterDefFilter F' F I r.aux27 := by
  have h' : FintypeImpTag5 F' (hyperfilterDefTheoremImp : Filter (ℕ × AbbrevHyperfilterDefUltrafilter)) 1 (auxTheoremField F I) (fun c z => (auxTheoremField F' I c z).aux27) r.aux27 :=
    FintypeImpTag5.aux27 hm @h
  rwa [funext₂ auxTheorem_aux_eq] at h'

end CoreLib.Networks.NSAux5
