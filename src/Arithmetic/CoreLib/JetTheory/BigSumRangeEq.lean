module
public import Arithmetic.CoreLib.JetTheory.InnerExistsFinEqIntegralMulMulLogbRelBot
public import Arithmetic.CoreLib.JetTheory.StructEqGtSpan
import Arithmetic.CoreLib.JetTheory.SupportedInRangeImagePowAddOneExistsFin
import Arithmetic.CoreLib.ModP.FlatZeroMemAdmissibleWt

@[expose] public section
open Filter
open scoped NNReal BigOperators
noncomputable section
namespace CoreLib.JetTheory
open MetricCone ModP
variable {p m : ℕ} [Fact p.Prime] {W : ModPSystem p} {D : ImpGeZeroImpOmega W}

structure IsValid (p : ℕ) [Fact p.Prime] (γ : ℝ → ℝ≥0) (lam : ℝ≥0) : Prop where
  pf : AdmissibleWtAndNot_mem p γ
  le : ∀ μ, γ μ ≤ lam
  pos : 0 < integralMulRestrictIco p γ γ

namespace ImpImp4
variable (S : ImpImp4 D) (γ : ℝ → ℝ≥0) (lam : ℝ≥0) (ι : ℕ ↪ ℕ)

def bigSumRangeEq (m d : ℕ) : W.M.F :=
  bigSum (Finset.range d) (fun l => S.co γ lam (m + 1) (linFormDefOneDef ι (basisVec l : VecPow p m))) ⊞₂
    lam • leSubTopDef W (rangeImageEq (p ^ (m + 1)) ι d)

open Classical in
def existsFinExistsLe (N : Struct50 p m) : W.M.F :=
  if N.FG then S.existsFinImpLeAdd γ ι N else
    if h : ∃ d, ∀ l, d ≤ l → basisVec l ∈ N then S.existsFinImpLeAdd γ ι (N ⊓ low p m h.choose) ⊞₂ S.bigSumRangeEq γ lam ι m h.choose else 0

variable {γ lam ι} {N C : Struct50 p m} {d : ℕ}
theorem existsFin_lam_eq_existsFin2 (h : N.FG) : S.existsFinExistsLe γ lam ι N = S.existsFinImpLeAdd γ ι N := ite_eq_left h

variable [W.IsDense] (ok : IsValid p γ lam)
include ok

open NSExistsSetZero NSAux29

omit ok in
private theorem inPolar_bigSum_range_eq (hγ : AdmissibleWtAndNot_mem p γ) (m d : ℕ) :
    InPolar (bigSum (Finset.range d) fun l => S.co γ lam (m + 1) (linFormDefOneDef ι (basisVec l : VecPow p m))) ∧
      DependsOnRV (coordsOn (rangeImageEq (p ^ (m + 1)) ι d)) (bigSum (Finset.range d) fun l => S.co γ lam (m + 1) (linFormDefOneDef ι (basisVec l : VecPow p m))) :=
  inPolar_bigSum_range_and (fun l => aux261 S hγ (isUniform_linForm_basisVec_vecPow l) lam) d

private theorem pred_existsFin_low_bigSum_of_opposite_existsFin (m d : ℕ) : RFiltration.Opposite (S.existsFinImpLeAdd γ ι (low p m d)) (S.bigSumRangeEq γ lam ι m d) ∧
    InPolar (S.bigSumRangeEq γ lam ι m d) ∧ SupportedIn (rangeImageEq (p ^ (m + 1)) ι d) (S.bigSumRangeEq γ lam ι m d) ∧
    ∀ u, SupportedIn (rangeImageEq (p ^ (m + 1)) ι d) u → lam * inner_ u (ofRV W (coordsOn (rangeImageEq (p ^ (m + 1)) ι d))) ≤
      inner_ u (S.existsFinImpLeAdd γ ι (low p m d)) +
        inner_ u (bigSum (Finset.range d) fun l => S.co γ lam (m + 1) (linFormDefOneDef ι (basisVec l : VecPow p m))) →
      RFiltration.Pred64 (S.existsFinImpLeAdd γ ι (low p m d)) (S.bigSumRangeEq γ lam ι m d) u := by
  obtain ⟨cN, cF⟩ := S.inPolar_bigSum_range_eq (lam := lam) (ι := ι) ok.pf m d
  have := pred_field_smul_sub (B := .oneEq (rangeImageEq (p ^ (m + 1)) ι d)) ⟨cN, oneEq_supported_iff_supportedIn.2 (cF.supportedIn5 (dependsOn_coordsOn_set_coordIdx _))⟩
    (oneEq_supported_iff_supportedIn.2 (supportedIn_rangeImage_pow_add_one_existsFin S ok.pf le_rfl)) (existsFin_low_bigSum_range S ok.pf ok.le d)
  simpa only [bigSumRangeEq, oneEq_sub_eq_leSub2, oneEq_supported_iff_supportedIn, oneEq_top_eq_ofRV] using this

theorem opposite_existsFin_low_bigSum (m d : ℕ) : RFiltration.Opposite (S.existsFinImpLeAdd γ ι (low p m d)) (S.bigSumRangeEq γ lam ι m d) ∧ InPolar (S.bigSumRangeEq γ lam ι m d) ∧
    SupportedIn (rangeImageEq (p ^ (m + 1)) ι d) (S.bigSumRangeEq γ lam ι m d) :=
  (S.pred_existsFin_low_bigSum_of_opposite_existsFin ok m d).imp_right fun h => h.imp_right And.left

theorem pred_existsFin_low_bigSum_lam_existsFin (h : N ≤ low p m d) :
    RFiltration.Pred64 (S.existsFinImpLeAdd γ ι (low p m d)) (S.bigSumRangeEq γ lam ι m d) (S.existsFinImpLeAdd γ ι N) := by
  refine (S.pred_existsFin_low_bigSum_of_opposite_existsFin ok m d).2.2.2 _ (supportedIn_rangeImage_pow_add_one_existsFin S ok.pf h) ?_
  rw [inner__eq_inner_, S.inner__ofRV_coordsOn_rangeImage_pow_add_one ok.pf h, S.inner__existsFin_low_eq ok.pf ok.pf h, ← mul_assoc, ← integralMul_add_integralMul_lam ok.pf ok.le, add_mul]
  exact add_le_add_right (integralMul_lam_smul_iooDiv S ok.pf h) _

private theorem existsFin_low_add_one (h : basisVec d ∈ C) : S.existsFinImpLeAdd γ ι (C ⊓ low p m (d + 1)) ⊞₂ S.bigSumRangeEq γ lam ι m (d + 1) =
    S.existsFinImpLeAdd γ ι (C ⊓ low p m d) ⊞₂ S.bigSumRangeEq γ lam ι m d := by
  have x3 := inPolar_lam S ok.pf ok.le (isUniform_linForm_basisVec_vecPow (ι := ι) (m := m) d)
  have f₁ := dependsOnRV_coordsOn_rangeImage_pow_add_one (ι := ι) S ok.pf (inf_le_right : C ⊓ low p m d ≤ _)
  have f₂ := (S.inPolar_bigSum_range_eq (lam := lam) (ι := ι) ok.pf m d).2
  have h6 := supportedIn_rangeImage_pow_add_one_existsFin (ι := ι) S ok.pf (inf_le_right : C ⊓ low p m (d + 1) ≤ _)
  have x4 := (S.inPolar_bigSum_range_eq (lam := lam) (ι := ι) ok.pf m (d + 1)).2.supportedIn5 (dependsOn_coordsOn_set_coordIdx _)
  have flat : ExistsSetZeroMem (insert d (Finset.range d)) fun l => S.co γ lam (m + 1) (linFormDefOneDef ι (basisVec l : VecPow p m)) :=
    existsSet (Z := fun l => linFormDefOneDef ι (basisVec l : VecPow p m)) (locAnd_eq_gt_linForm _) fun l _ => aux261 S ok.pf (isUniform_linForm_basisVec_vecPow l) lam
  have x5 := (((zeroZero_abs_dependsOnRV_and _).1.box _ f₁ _ f₂).supportedIn5 (dependsOn_coordsOn_set_coordIdx _)).mono
    ((rangeImage_add_one_eq _ d).ge.trans' Finset.subset_union_left)
  have x6 := ((zeroZero_abs_supportedIn_and _).1.smul lam _ ((dependsOnRV_ofRV (W := W) ⟨_, dependsOn_coordsOn_set_coordIdx _⟩).supportedIn5 (dependsOn_coordsOn_set_coordIdx _))).mono
    ((rangeImage_add_one_eq (ι := ι) (p ^ (m + 1)) d).ge.trans' Finset.subset_union_right)
  rw [bigSumRangeEq, bigSumRangeEq, smul_leSub_eq_smul h6 x4, smul_leSub_eq_smul (f₁.supportedIn5 (dependsOn_coordsOn_set_coordIdx _)) (f₂.supportedIn5 (dependsOn_coordsOn_set_coordIdx _)),
    low_add_one_eq h, existsFin_span_basisVec_eq S ok.pf inf_le_right, Finset.range_add_one, flat.insert2 Finset.notMem_range_self,
    (dist_pow_eq_dist4 (indep_linForm_basisVec_vecPow d) x3.inPolar x3.inPolar2 x3.box x3.fix x3.fix' f₁ f₂).2.2,
    S.lam_eq_lam_smul ok.pf ok.le (isUniform_linForm_basisVec_vecPow d), ofRV_linForm_basisVec_vecPow, eq70 (lam • ofRV W _), ← smul_leSub_eq_smul x5 x6, ← smul_eq_smul,
    rangeImage_add_one_eq, ← leSub_eq_ofRV_leSub_union (disjoint_rangeImage_imageEq _ d)]

private theorem existsFin_low_bigSum_lam (h : ∀ l, d ≤ l → basisVec l ∈ C) {d' : ℕ} (hd : d ≤ d') :
    S.existsFinImpLeAdd γ ι (C ⊓ low p m d') ⊞₂ S.bigSumRangeEq γ lam ι m d' = S.existsFinImpLeAdd γ ι (C ⊓ low p m d) ⊞₂ S.bigSumRangeEq γ lam ι m d := by
  induction d', hd using Nat.le_induction with
  | base => rfl
  | succ d' hd ih => rw [S.existsFin_low_add_one ok (h d' hd), ih]

theorem existsFin_lam_eq_existsFin_low_bigSum_lam (h : ∀ l, d ≤ l → basisVec l ∈ C) :
    S.existsFinExistsLe γ lam ι C = S.existsFinImpLeAdd γ ι (C ⊓ low p m d) ⊞₂ S.bigSumRangeEq γ lam ι m d := by
  have ex : ∃ d, ∀ l, d ≤ l → basisVec l ∈ C := ⟨d, h⟩
  rw [existsFinExistsLe, ite_eq_right (AtTopBasisVecMem.not2 (eventually_atTop.2 ex)), dite_eq_left ex,
    ← S.existsFin_low_bigSum_lam ok ex.choose_spec (le_max_left _ d), S.existsFin_low_bigSum_lam ok h (le_max_right _ d)]

theorem inPolar_existsFin_lam_and (h : OrAtTopDef N) :
    InPolar (S.existsFinExistsLe γ lam ι N) ∧ ∃ d, SupportedIn (rangeImageEq (p ^ (m + 1)) ι d) (S.existsFinExistsLe γ lam ι N) := by
  rcases h with h | h
  · obtain ⟨d, hd⟩ := iff_exists_le_low.1 h
    rw [S.existsFin_lam_eq_existsFin2 h]
    exact ⟨(S.inPolar_existsFin_and_dependsOnRV ok.pf h).1, d, supportedIn_rangeImage_pow_add_one_existsFin S ok.pf hd⟩
  · obtain ⟨d, hd⟩ := eventually_atTop.1 h
    obtain ⟨opposite2, inPolar, on⟩ := S.opposite_existsFin_low_bigSum (ι := ι) ok m d
    rw [S.existsFin_lam_eq_existsFin_low_bigSum_lam ok hd]
    refine ⟨?_, d, (zeroZero_abs_supportedIn_and _).1.box _ (supportedIn_rangeImage_pow_add_one_existsFin S ok.pf inf_le_right) _ on⟩
    simpa using (inPolar_smul_and_inPolar opposite2 ⟨(S.inPolar_existsFin_and_dependsOnRV ok.pf (low2 d)).1, _, supportedIn_rangeImage_pow_add_one_existsFin S ok.pf le_rfl⟩ ⟨inPolar, _, on⟩
      (S.inPolar_existsFin_and_dependsOnRV ok.pf (aux372 (low2 d) inf_le_right)).1 (S.pred_existsFin_low_bigSum_lam_existsFin ok inf_le_right) 1).2

private theorem eq_zero108 (m d : ℕ) : S.bigSumRangeEq γ lam ι m d ⊞₂ S.existsFinImpLeAdd γ ι (low p m d) = 0 := (S.opposite_existsFin_low_bigSum ok m d).1.symm

private theorem struct_bigSum_lam_existsFin (h : N ≤ low p m d) :
    MetricCone.Struct39 (S.bigSumRangeEq γ lam ι m d) (S.existsFinImpLeAdd γ ι (low p m d)) (S.existsFinImpLeAdd γ ι N) :=
  ((S.opposite_existsFin_low_bigSum ok m d).1.pred_iff_struct.1 (S.pred_existsFin_low_bigSum_lam_existsFin ok h)).symm

private theorem inner__existsFin_bigSum_lam (h : N ≤ low p m d) : inner_ (S.existsFinImpLeAdd γ ι N) (S.bigSumRangeEq γ lam ι m d) = -(integralMulRestrictIco p γ γ * logbRelIndexToAddSubgroup N ⊥) := by
  rw [← S.inner__existsFin_low_eq ok.pf ok.pf h]
  exact eq_neg_of_add_eq_zero_left (S.struct_bigSum_lam_existsFin ok h)

omit ok [W.IsDense] in
private theorem basisVec_mem (hN : N.FG) (hC : AtTopBasisVecMem C) : ∃ d, N ≤ low p m d ∧ ∀ l, d ≤ l → basisVec l ∈ C := by
  obtain ⟨d, hd⟩ := iff_exists_le_low.1 hN
  obtain ⟨d', hd'⟩ := eventually_atTop.1 hC
  exact ⟨max d d', hd.trans (low_le_low (le_max_left _ _)), fun l hl => hd' l (le_of_max_le_right hl)⟩

omit ok [Fact p.Prime] [W.IsDense] in
private theorem basisVec_mem_of_exists_le {C' : Struct50 p m} (hC : AtTopBasisVecMem C) (hC' : AtTopBasisVecMem C') :
    ∃ d, (∀ l, d ≤ l → basisVec l ∈ C) ∧ ∀ l, d ≤ l → basisVec l ∈ C' :=
  (eventually_atTop.1 (hC.and hC')).imp fun _ hd => ⟨fun l hl => (hd l hl).1, fun l hl => (hd l hl).2⟩

private theorem existsFin_lam_existsFin_lam (hN : N.FG) (hC : AtTopBasisVecMem C) :
    S.existsFinExistsLe γ lam ι N ⊞₂ S.existsFinExistsLe γ lam ι C = S.existsFinExistsLe γ lam ι (N ⊔ C) ⊞₂ S.existsFinExistsLe γ lam ι (N ⊓ C) := by
  obtain ⟨d, hd, field35⟩ := basisVec_mem hN hC
  have inf : N ⊓ (C ⊓ low p m d) = N ⊓ C := by rw [← inf_assoc, inf_eq_left.2 (inf_le_left.trans hd)]
  have sup : N ⊔ C ⊓ low p m d ≤ low p m d := sup_le hd inf_le_right
  rw [S.existsFin_lam_eq_existsFin2 hN, S.existsFin_lam_eq_existsFin2 (aux372 hN inf_le_left), S.existsFin_lam_eq_existsFin_low_bigSum_lam ok field35,
    S.existsFin_lam_eq_existsFin_low_bigSum_lam ok fun l hl => Submodule.mem_sup_right (field35 l hl), sup_inf_assoc_of_le _ hd,
    ← MetricCone.Struct39.eq520 (S.eq_zero108 ok m d) (S.struct_bigSum_lam_existsFin ok hd) (S.struct_bigSum_lam_existsFin ok inf_le_right),
    S.existsFin_eq_existsFin ok.pf hN (aux372 (low2 d) inf_le_right), inf, eq70 (S.existsFinImpLeAdd γ ι (N ⊔ _)),
    MetricCone.Struct39.eq520 (S.eq_zero108 ok m d) (S.struct_bigSum_lam_existsFin ok (inf_le_left.trans hd)) (S.struct_bigSum_lam_existsFin ok sup), eq70]

private theorem existsFin_lam_existsFin_lam_eq_existsFin_lam {C' : Struct50 p m} (hC : AtTopBasisVecMem C) (hC' : AtTopBasisVecMem C') :
    S.existsFinExistsLe γ lam ι C ⊞₂ S.existsFinExistsLe γ lam ι C' = S.existsFinExistsLe γ lam ι (C ⊔ C') ⊞₂ S.existsFinExistsLe γ lam ι (C ⊓ C') := by
  obtain ⟨d, field35, x2⟩ := basisVec_mem_of_exists_le hC hC'
  have opposite2 := S.eq_zero108 (ι := ι) ok m d
  have two : ∀ {A A' : Struct50 p m}, A ≤ low p m d → A' ≤ low p m d →
      (S.existsFinImpLeAdd γ ι A ⊞₂ S.bigSumRangeEq γ lam ι m d) ⊞₂ (S.existsFinImpLeAdd γ ι A' ⊞₂ S.bigSumRangeEq γ lam ι m d) =
        (S.existsFinImpLeAdd γ ι A ⊞₂ S.existsFinImpLeAdd γ ι A') ⊞₂ (S.bigSumRangeEq γ lam ι m d ⊞₂ S.bigSumRangeEq γ lam ι m d) := fun hA hA' =>
    (NSCondProjCoords.eq424 opposite2 opposite2 (S.struct_bigSum_lam_existsFin ok hA) (S.struct_bigSum_lam_existsFin ok hA') (S.struct_bigSum_lam_existsFin ok hA) (S.struct_bigSum_lam_existsFin ok hA')
      (struct50 opposite2)).symm
  rw [S.existsFin_lam_eq_existsFin_low_bigSum_lam ok field35, S.existsFin_lam_eq_existsFin_low_bigSum_lam ok x2, S.existsFin_lam_eq_existsFin_low_bigSum_lam ok fun l hl => Submodule.mem_sup_left (field35 l hl),
    S.existsFin_lam_eq_existsFin_low_bigSum_lam ok fun l hl => Submodule.mem_inf.2 ⟨field35 l hl, x2 l hl⟩, two inf_le_right inf_le_right,
    two inf_le_right inf_le_right, low_eq_low field35 x2, inf_inf_distrib_right,
    S.existsFin_eq_existsFin ok.pf (aux372 (low2 d) inf_le_right) (aux372 (low2 d) inf_le_right)]

private theorem inner_2 (hN : N.FG) (hC : AtTopBasisVecMem C) :
    inner_ (S.existsFinExistsLe γ lam ι N) (S.existsFinExistsLe γ lam ι C) = -(integralMulRestrictIco p γ γ * logbRelIndexToAddSubgroup N C) := by
  obtain ⟨d, hd, field35⟩ := basisVec_mem hN hC
  rw [S.existsFin_lam_eq_existsFin2 hN, S.existsFin_lam_eq_existsFin_low_bigSum_lam ok field35,
    MetricCone.Struct39.inner__add_inner__inner_ (S.eq_zero108 ok m d) (S.struct_bigSum_lam_existsFin ok inf_le_right) (S.struct_bigSum_lam_existsFin ok hd), S.inner__existsFin_bigSum_lam ok hd,
    S.inner__existsFin_eq_integralMul_mul_logbRel_bot ok.pf hN (aux372 (low2 d) inf_le_right), logbRel_eq_logbRel_bot_sub_logbRel_bot hN C, ← inf_assoc,
    inf_eq_left.2 (inf_le_left.trans hd)]
  ring

private theorem field168 {C' : Struct50 p m} (hC : AtTopBasisVecMem C) (hC' : AtTopBasisVecMem C') :
    inner_ (S.existsFinExistsLe γ lam ι C) (S.existsFinExistsLe γ lam ι C') = integralMulRestrictIco p γ γ * logbRelIndexToAddSubgroup ⊤ (C ⊔ C') := by
  obtain ⟨d, field35, x2⟩ := basisVec_mem_of_exists_le hC hC'
  have opposite2 := S.eq_zero108 (ι := ι) ok m d
  have fg : ∀ A : Struct50 p m, (A ⊓ low p m d).FG := fun _ => aux372 (low2 d) inf_le_right
  have par : ∀ A : Struct50 p m, MetricCone.Struct39 (S.bigSumRangeEq γ lam ι m d) (S.existsFinImpLeAdd γ ι (low p m d)) (S.existsFinImpLeAdd γ ι (A ⊓ low p m d)) :=
    fun _ => S.struct_bigSum_lam_existsFin ok inf_le_right
  have self : inner_ (S.bigSumRangeEq γ lam ι m d) (S.bigSumRangeEq γ lam ι m d) = integralMulRestrictIco p γ γ * logbRelIndexToAddSubgroup (low p m d) ⊥ := by
    rw [eq_neg_of_add_eq_zero_left (struct50 opposite2), inner__eq_inner_, S.inner__existsFin_bigSum_lam ok le_rfl, neg_neg]
  rw [S.existsFin_lam_eq_existsFin_low_bigSum_lam ok field35, S.existsFin_lam_eq_existsFin_low_bigSum_lam ok x2, MetricCone.Struct39.inner__add_inner__inner_ opposite2 (par C') ((par C).box opposite2 (struct50 opposite2)),
    inner__eq_inner_, inner__eq_inner_ (_ ⊞₂ _), MetricCone.Struct39.inner__add_inner__inner_ opposite2 (par C) (par C'), MetricCone.Struct39.inner__add_inner__inner_ opposite2 (par C) (struct50 opposite2),
    self, inner__eq_inner_ (S.bigSumRangeEq γ lam ι m d), S.inner__existsFin_bigSum_lam ok inf_le_right, S.inner__existsFin_bigSum_lam ok inf_le_right,
    S.inner__existsFin_eq_integralMul_mul_logbRel_bot ok.pf (fg C') (fg C), logbRel_top_eq_logbRel fun l hl => Submodule.mem_sup_left (field35 l hl), low_eq_low field35 x2,
    inf_comm (C' ⊓ _), eq_sub_of_add_eq (logbRel_bot_add_logbRel (fg C) (fg C'))]
  ring

theorem massTotal_integralMul_existsFin_lam : MassTotalOfEq m (integralMulRestrictIco p γ γ) (S.existsFinExistsLe γ lam ι) where
  mass := W.mass
  pos := ok.pos
  bot := (S.existsFin_lam_eq_existsFin2 Submodule.fg_bot).trans (S.existsFin_bot_struct_eq ok.pf)
  top := by
    rw [S.existsFin_lam_eq_existsFin_low_bigSum_lam ok (d := 0) fun _ _ => Submodule.mem_top, top_inf_eq]
    exact (S.opposite_existsFin_low_bigSum ok m 0).1
  mod N N' hN hN' := by
    rcases hN with hN | hN <;> rcases hN' with hN' | hN'
    · rw [S.existsFin_lam_eq_existsFin2 hN, S.existsFin_lam_eq_existsFin2 hN', S.existsFin_lam_eq_existsFin2 (hN.sup hN'), S.existsFin_lam_eq_existsFin2 (aux372 hN inf_le_left), S.existsFin_eq_existsFin ok.pf hN hN']
    · exact S.existsFin_lam_existsFin_lam ok hN hN'
    · rw [eq70, sup_comm, inf_comm, S.existsFin_lam_existsFin_lam ok hN' hN]
    · exact S.existsFin_lam_existsFin_lam_eq_existsFin_lam ok hN hN'
  structImpInner_ N N' hN hN' := by rw [S.existsFin_lam_eq_existsFin2 hN, S.existsFin_lam_eq_existsFin2 hN', S.inner__existsFin_eq_integralMul_mul_logbRel_bot ok.pf hN hN']
  inner_2 N C hN hC := S.inner_2 ok hN hC
  field168 C C' hC hC' := S.field168 ok hC hC'

end ImpImp4
end CoreLib.JetTheory
