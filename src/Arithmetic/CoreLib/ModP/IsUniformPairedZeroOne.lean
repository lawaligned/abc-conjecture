module

public import Arithmetic.CoreLib.ModP.MemClosureAbs
public import Arithmetic.CoreLib.ModP.AdmissibleWtMemIco
public import Arithmetic.CoreLib.ModP.BigSumAddOneEqGt

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace CoreLib.ModP.NSFn2
open MetricCone Convexity
variable {p : ℕ} [Fact p.Prime] {W : ModPSystem p} {j : ℕ} {η l : ℝ}

theorem pDigit_zero_zMod_pow_add_one_eq (c : ZMod p) : pDigit p 0 ((c.val : ℕ) : ZMod (p ^ (j + 1))) = c := by
  have : c.val < p ^ (j + 1) := (ZMod.val_lt c).trans_le (Nat.le_self_pow (Nat.succ_ne_zero j) p)
  rw [pDigit, ZMod.val_cast_of_lt this, pow_zero, Nat.div_one, ZMod.natCast_zmod_val]
theorem pDigit_zero_one_zMod_pow_add_one : pDigit p 0 (1 : ZMod (p ^ (j + 1))) = 1 := by
  simpa [ZMod.val_one] using pDigit_zero_zMod_pow_add_one_eq (p := p) (j := j) 1
theorem mapRange_add_eq_mapRange_add_mapRange (a b : VecPow p j) : mapRangePDigitZero (a + b) = mapRangePDigitZero a + mapRangePDigitZero b := Finsupp.ext fun l => pDigit_zero_add_eq (a l) (b l)
theorem mapRange_smul_eq_pDigit_zero_smul_mapRange (c : ZMod (p ^ (j + 1))) (a : VecPow p j) : mapRangePDigitZero (c • a) = pDigit p 0 c • mapRangePDigitZero a :=
  Finsupp.ext fun l => pDigit_zero_mul_eq c (a l)
theorem absEq_absEq (g : fn85 p j) {a b : ℕ} (h : a ≠ b) : LinearIndependent (ZMod p) ![mapRangePDigitZero (absEqGt g a), mapRangePDigitZero (absEqGt g b)] := by
  obtain ⟨c, -, hc, -⟩ := eq_and_within (p := p) (n := j)
  have := (linearIndependent_zMod_single_one_vec_single (p := p) h).map' (c g).1.toLinearMap (LinearEquiv.ker _)
  convert this using 1
  funext i
  fin_cases i <;> simp [← hc, mapRange_basisVec_vecPow_eq_single_one]
theorem mapRange_absEq_ne_zero (g : fn85 p j) (a : ℕ) : mapRangePDigitZero (absEqGt g a) ≠ 0 := (absEq_absEq g a.succ_ne_self.symm).ne_zero 0
omit [Fact p.Prime] in
theorem factorsThru_linForm_paired_linForm {g : fn85 p j} {a b : ℕ} {x : VecPow p j} (h : x ∈ Struct14 g {a, b}) :
    FactorsThru (linFormEvensAbbrev x) (paired (linFormEvensAbbrev (absEqGt g a)) (linFormEvensAbbrev (absEqGt g b))) := by
  rw [Struct14, Finset.coe_pair, Set.image_pair, Submodule.mem_span_pair] at h
  obtain ⟨c, c', rfl⟩ := h
  rw [linFormEvensAbbrev, linForm_add_eq_linForm_add_linForm, linForm_smul_eq_gt, linForm_smul_eq_gt]
  exact factorsThru (paired (linFormEvensAbbrev (absEqGt g a)) (linFormEvensAbbrev (absEqGt g b))) fun y => c * y.1 + c' * y.2

abbrev fn197 (j : ℕ) (s : ZMod p) : ZMod (p ^ (j + 1)) := (s.val : ℕ)
def oneZModOne (p j : ℕ) [Fact p.Prime] : Matrix (Fin 2) (Fin 2) (ZMod (p ^ (j + 1))) :=
  !![1, fn197 j (6 : ZMod p); 1, fn197 j (2 : ZMod p)]
theorem isUnit_zMod_sub_zMod (h : Struct39 p η l) : IsUnit (fn197 j (6 : ZMod p) - fn197 j (2 : ZMod p)) := by
  rw [isUnit_iff_pDigit_zero]
  intro e
  have := pDigit_zero_add_eq (fn197 j (6 : ZMod p) - fn197 j (2 : ZMod p)) (fn197 j (2 : ZMod p))
  rw [e, sub_add_cancel, pDigit_zero_zMod_pow_add_one_eq, pDigit_zero_zMod_pow_add_one_eq] at this
  exact zMod_ne_zero2 h (by linear_combination this)
theorem isUnit_oneZ (h : Struct39 p η l) : IsUnit (oneZModOne p j) := by
  rw [Matrix.isUnit_iff_isUnit_det, oneZModOne, Matrix.det_fin_two_of]
  simpa using (isUnit_zMod_sub_zMod h).neg

structure Base (g : fn85 p j) : Prop where
  absEqZeroAdd : absEqGt g 0 + fn197 j (6 : ZMod p) • absEqGt g 1 = basisVec 0
  two : absEqGt g 0 + fn197 j (2 : ZMod p) • absEqGt g 1 = basisVec 1
  sp : Struct14 g {0, 1} = Struct14 1 {0, 1}

theorem aux284 (h : Struct39 p η l) : ∃ g : fn85 p j, Base g := by
  obtain ⟨k, hk⟩ := eq339 (p := p) (n := j)
    ![basisVec 0 + fn197 j (6 : ZMod p) • basisVec 1, basisVec 0 + fn197 j (2 : ZMod p) • basisVec 1] (by
      have : LinearIndependent (ZMod p) ![(Finsupp.single 0 1 : Vec p) + (6 : ZMod p) • Finsupp.single 1 1,
          Finsupp.single 0 1 + (2 : ZMod p) • Finsupp.single 1 1] := by
        rw [LinearIndependent.pair_iff]
        intro s t e
        have e₀ : s + t = 0 := by simpa using DFunLike.congr_fun e 0
        have e₁ : s * 6 + t * 2 = 0 := by simpa using DFunLike.congr_fun e 1
        have : s = 0 := (mul_eq_zero.1 (by linear_combination e₁ - 2 * e₀ : 4 * s = 0)).resolve_left (zMod_ne_zero2 h)
        exact ⟨this, by simpa [this] using e₀⟩
      convert this using 1
      funext i
      fin_cases i <;> simp only [mapRange_add_eq_mapRange_add_mapRange, mapRange_smul_eq_pDigit_zero_smul_mapRange, mapRange_basisVec_vecPow_eq_single_one, pDigit_zero_zMod_pow_add_one_eq, Fin.zero_eta, Fin.mk_one,
        Matrix.cons_val_zero, Matrix.cons_val_one]) Fin.valEmbedding
  have absEqZeroAdd : absEqGt k⁻¹ 0 + fn197 j (6 : ZMod p) • absEqGt k⁻¹ 1 = basisVec 0 := by
    rw [← _root_.map_smul, ← map_add]
    exact k.1.symm_apply_eq.2 (hk 0).symm
  have two : absEqGt k⁻¹ 0 + fn197 j (2 : ZMod p) • absEqGt k⁻¹ 1 = basisVec 1 := by
    rw [← _root_.map_smul, ← map_add]
    exact k.1.symm_apply_eq.2 (hk 1).symm
  refine ⟨k⁻¹, absEqZeroAdd, two, struct_eq_struct ?_ ?_⟩
  · obtain ⟨u, hu⟩ := isUnit_zMod_sub_zMod (j := j) h
    have m₁ : absEqGt k⁻¹ 1 ∈ Struct14 (1 : fn85 p j) {0, 1} := by
      have : absEqGt k⁻¹ 1 = (u⁻¹ : (ZMod (p ^ (j + 1)))ˣ).1 • (basisVec 0 - basisVec 1) := by
        rw [← absEqZeroAdd, ← two, add_sub_add_left_eq_sub, ← sub_smul, ← hu, smul_smul, Units.inv_mul, one_smul]
      rw [this]
      exact Submodule.smul_mem _ _ (sub_mem (mem38 1 (l := 0) (by simp)) (mem38 1 (l := 1) (by simp)))
    simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]
    exact ⟨eq_sub_of_add_eq absEqZeroAdd ▸ sub_mem (mem38 1 (l := 0) (by simp)) (Submodule.smul_mem _ _ m₁), m₁⟩
  · simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]
    exact ⟨show basisVec 0 ∈ _ from absEqZeroAdd ▸ add_mem (mem38 _ (by simp)) (Submodule.smul_mem _ _ (mem38 _ (by simp))),
      show basisVec 1 ∈ _ from two ▸ add_mem (mem38 _ (by simp)) (Submodule.smul_mem _ _ (mem38 _ (by simp)))⟩

namespace Base
variable {g : fn85 p j} (hg : Base g)
include hg
theorem basisVec_zero_eq_gt : basisVecVecPowDef p j 0 = fun ω => linFormEvensAbbrev (absEqGt g 0) ω + fn197 j (6 : ZMod p) * linFormEvensAbbrev (absEqGt g 1) ω := by
  rw [basisVecVecPowDef, ← hg.absEqZeroAdd, linFormEvensAbbrev, linForm_add_eq_linForm_add_linForm, linForm_smul_eq_gt]
theorem basisVec_one_eq_gt : basisVecVecPowDef p j 1 = fun ω => linFormEvensAbbrev (absEqGt g 0) ω + fn197 j (2 : ZMod p) * linFormEvensAbbrev (absEqGt g 1) ω := by
  rw [basisVecVecPowDef, ← hg.two, linFormEvensAbbrev, linForm_add_eq_linForm_add_linForm, linForm_smul_eq_gt]
theorem mulSum_zero_zero : mulSum (oneZModOne p j 0) ![linFormEvensAbbrev (absEqGt g 0), linFormEvensAbbrev (absEqGt g 1)] = basisVecVecPowDef p j 0 := by
  rw [hg.basisVec_zero_eq_gt]; funext ω; simp [mulSum, oneZModOne]
theorem mulSum_oneZ_one_linForm : mulSum (oneZModOne p j 1) ![linFormEvensAbbrev (absEqGt g 0), linFormEvensAbbrev (absEqGt g 1)] = basisVecVecPowDef p j 1 := by
  rw [hg.basisVec_one_eq_gt]; funext ω; simp [mulSum, oneZModOne]
theorem aux405 : FactorsThru (paired (linFormEvensAbbrev (absEqGt g 0)) (linFormEvensAbbrev (absEqGt g 1))) (fn280 p j 0 1) := fun a b e =>
  Prod.ext (factorsThru_linForm_paired_linForm (g := 1) (hg.sp ▸ mem38 g (by simp)) a b e) (factorsThru_linForm_paired_linForm (g := 1) (hg.sp ▸ mem38 g (by simp)) a b e)
theorem absInfty_mapRange_absEq_zero_mapRange_absEq_one : absInftyEq3 p (mapRangePDigitZero (absEqGt g 0)) (mapRangePDigitZero (absEqGt g 1)) (6 : ZMod p) = Finsupp.single 0 1 := by
  rw [← mapRange_basisVec_vecPow_eq_single_one (j := j), ← hg.absEqZeroAdd, mapRange_add_eq_mapRange_add_mapRange, mapRange_smul_eq_pDigit_zero_smul_mapRange, pDigit_zero_zMod_pow_add_one_eq]; rfl
theorem absInfty_mapRange_absEq_zero : absInftyEq3 p (mapRangePDigitZero (absEqGt g 0)) (mapRangePDigitZero (absEqGt g 1)) (2 : ZMod p) = Finsupp.single 1 1 := by
  rw [← mapRange_basisVec_vecPow_eq_single_one (j := j), ← hg.two, mapRange_add_eq_mapRange_add_mapRange, mapRange_smul_eq_pDigit_zero_smul_mapRange, pDigit_zero_zMod_pow_add_one_eq]; rfl
end Base

section Shift
variable {Γ Δ Θ : Type} [Fintype Γ] [Fintype Δ] [Fintype Θ]
theorem isUniform_paired {a : Omega → Γ} {b : Omega → Δ} {c : Omega → Θ} (h : IsUniform (paired (paired a b) c)) : IsUniform (paired b (paired a c)) :=
  isUniform_comp h (f := fun x => (x.1.2, x.1.1, x.2))
    (Function.bijective_iff_has_inverse.2 ⟨fun x => ((x.2.1, x.1), x.2.2), fun _ => rfl, fun _ => rfl⟩)

theorem eq_gt_add_smul_ofRV_eq_smul [W.IsDense] [AddCommGroup Γ] {x : (Omega → Γ) → W.M.F} (hx : Eqv x) {ϱ : ℝ≥0}
    (hle : Le x fun E => ϱ • ofRV W E) {L A : Omega → Γ} {Y : Omega → Δ} (h : IsUniform (paired (paired L Y) A)) {y : W.M.F}
    (hN : InPolar y) (hy : DependsOnRV Y y) :
    (y ⊞₂ x fun ω => L ω + A ω) ⊞₂ ϱ • ofRV W A = (y ⊞₂ x L) ⊞₂ ϱ • ofRV W A := by
  obtain ⟨-, u, i⟩ := isUniform_paired_iff_isUniform.1 (isUniform_paired h)
  obtain ⟨x2, h6, -⟩ := isUniform_paired_iff_isUniform.1 u
  have d4 : DependsOnRV (paired L A) (ϱ • ofRV W A) := ((zeroZero_abs_dependsOnRV_and A).1.smul ϱ _ (dependsOnRV_ofRV h6.1)).mono (factorsThru_paired L A)
  rw [← (dist_eq_dist_and_eq i hN hy ((hx.dependsOnRV (isUniform_paired_iff_isUniform.1 (isUniform_paired_eq_gt_add2 u)).1).mono
      (factorsThru (paired L A) fun x => x.1 + x.2)) d4).2,
    ← (dist_eq_dist_and_eq i hN hy ((hx.dependsOnRV x2).mono (factorsThru_paired3 L A)) d4).2, hle L A u]
end Shift

variable {D : ImpGeZeroImpOmega W} {G : OmegaImpZMod W j}
structure Struct21 (O : FinSystemVecNe D η l G) (c : ℝ≥0) (a a' : ℝ → ℝ≥0) (u : W.M.F) : Prop where
  fix : DependsOnRV (fn280 p j 0 1) u
  atTop2 : AtTopAndInner_ G 1 (sumMemSingle {0, 1} c) u
  eq53 : O.eq53 u = c • (O.G' (basisVec 0) ⊞₂ O.G' (basisVec 1)) ⊞₂ (O.Z.F a (Finsupp.single 0 1) ⊞₂ O.Z.F a' (Finsupp.single 1 1))
  imp2 : Eq7 (bigSumAddOne W j) u (fn179 D η l j c a (basisVecVecPowDef p j 0) ⊞₂ fn179 D η l j c a' (basisVecVecPowDef p j 1))
  shift : ∃ τ : Ren, permute τ (basisVecVecPowDef p j 0) = (fun ω => basisVecVecPowDef p j 0 ω + basisVecVecPowDef p j 2 ω) ∧
    permute τ (basisVecVecPowDef p j 1) = (fun ω => basisVecVecPowDef p j 1 ω + basisVecVecPowDef p j 2 ω) ∧ permute τ (basisVecVecPowDef p j 2) = basisVecVecPowDef p j 2 ∧
    τ • (c • ofRV W (basisVecVecPowDef p j 2) ⊞₂ u) = c • ofRV W (basisVecVecPowDef p j 2) ⊞₂ u

theorem isUniform_paired_zero_one : IsUniform (paired (fn280 p j 0 1) (basisVecVecPowDef p j 2)) :=
  ((generalPosition_unionOmit_paired_basisVec zero_ne_one).paired (generalPosition_coordIdx_basisVec 2) (by simp [unionOmitFact, coordIdx_eq_coordIdx_iff])).isUniform

variable [W.IsDense] (O : FinSystemVecNe D η l G) (h : Struct39 p η l) (hG : And3 D η l j G)
include h hG
theorem absEq_eq_bigSum (g : fn85 p j) {a b : ℕ} (hab : a ≠ b) : O.G' (absEqGt g a) ⊞₂ O.G' (absEqGt g b) = O.eq53 (bigSumEqGt G g {a, b}) := by
  rw [bigSumEqGt, bigSum_eq2 hab]
  exact (dist_unit_eq_dist3 h hG O.T (mem_closureAbs ((O.lift_one_zero_add h hG).atTop2 h hG g a))
    (mem_closureAbs ((O.lift_one_zero_add h hG).atTop2 h hG g b))).2.1.symm

variable {O}
theorem aux46 {h8 h9 : ℝ → ℝ≥0} (hb : AdmissibleWtMemIco p η l h8 h9) {S : Set ℝ} (hS : MeasurableSet S) {x : OmegaImpZMod W (j + 1)}
    (hx : O.Lift l.toNNReal (S.indicator fun _ => l.toNNReal) x) {g : fn85 p j} (hg : Base g) :
    Struct21 O (aux17 p l) (S.indicator h8) (S.indicator h9) (eqGtEq5 p (zeroFinsetZMod p)
      (fn225 x (fun E => l.toNNReal • G.up (j + 1) E) (linFormEvensAbbrev (absEqGt g 0)) (linFormEvensAbbrev (absEqGt g 1))) (6 : ZMod p)) := by
  have hE := isUniform_paired_linForm_linForm g zero_ne_one
  have ny := eqvIs_eq_gt_smul2 (O.lift_one_zero_add h hG).eqvIsEqvIsEqvIs l.toNNReal
  have fix : ∀ v : OnePoint (ZMod p), DependsOnRV (paired (linFormEvensAbbrev (absEqGt g 0)) (linFormEvensAbbrev (absEqGt g 1)))
      (fn225 x (fun E => l.toNNReal • G.up (j + 1) E) (linFormEvensAbbrev (absEqGt g 0)) (linFormEvensAbbrev (absEqGt g 1)) v) := fun v =>
    (dependsOnRV_paired hx.eqvIsEqvIsEqvIs.eqv ny.eqv (isUniform20 hE v).1).mono (isUniform20 hE v).2.1
  refine ⟨((coneClosed_abs_dependsOnRV _).fib _ _ _ fun v _ => fix v).mono hg.aux405, atTop_sumMem h hG hg.sp ?_, ?_, ?_, ?_⟩
  · have := AtTopAndInner_.eq20 h hG (zeroFinsetZMod p) (fun v _ => (hx.atTop_single_zero_add h hG g v).1) (6 : ZMod p)
    convert this using 1
    rw [sumMem_eq_single_add zero_ne_one, aux17, Finset.sum_const, smul_add, Finsupp.smul_single, Finsupp.smul_single]
    simp
  · rw [hx.eqGt_eq_gt2 h hG, hb.aux46 _ _ _ _ (absEq_absEq g zero_ne_one) S hS, hg.absInfty_mapRange_absEq_zero_mapRange_absEq_one, hg.absInfty_mapRange_absEq_zero,
      absEq_eq_bigSum O h hG g zero_ne_one, bigSum_eq_bigSum7 h hG g 1 _ _ hg.sp, ← absEq_eq_bigSum O h hG 1 zero_ne_one]
    rfl
  · have n₁ := (hx.bigSum_add_one_eqGt h hG hE (zeroFinsetZMod p) (zeroFinset_card_eq h).ge (zMod_onePoint_zMod_not_mem h)).1
    have n₂ := bigSum_add_one_bigSum_add_one_add D (by linarith [h.le20]) hE (isUnit_oneZ h)
      (admissibleWt_ltSmul (η := η) (l := l) (j := j) (ϱ := aux17 p l) (hb.hp.indicator2 hS))
      (admissibleWt_ltSmul (η := η) (l := l) (j := j) (ϱ := aux17 p l) (hb.hm.indicator2 hS))
    have e := (bigSum_eq_gt_mulSum (W := W) (isUniform_fin_eq_gt hE) _ (isUnit_oneZ h)).1
    rw [bigSumUnivEq, bigSumUnivEq, bigSum_univ_eq, bigSum_univ_eq, hg.mulSum_zero_zero, hg.mulSum_oneZ_one_linForm] at e
    rw [hb.aux8 D h hS _ hE, bigSumUnivEq, bigSum_univ_eq] at n₁
    rw [hg.mulSum_zero_zero, hg.mulSum_oneZ_one_linForm] at n₂
    simp only [oneZModOne, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, pDigit_zero_one_zMod_pow_add_one, pDigit_zero_zMod_pow_add_one_eq] at n₂
    rw [bigSumAddOne, e]
    exact aux359 n₁ (aux400 n₂)
  · obtain ⟨-, h6, iA⟩ := isUniform_paired_iff_isUniform.1 (isUniform_paired_zero_one (p := p) (j := j))
    have i := iA.mono hg.aux405 fun _ _ e => e
    have u₃ := isUniform_paired_iff_isUniform.2 ⟨hE, h6, i⟩
    obtain ⟨x3, -, iX⟩ := isUniform_paired_iff_isUniform.1 (u₃.comp (cardDiv (Equiv.prodAssoc _ _ _)) :
      IsUniform (paired (linFormEvensAbbrev (absEqGt g 0)) (paired (linFormEvensAbbrev (absEqGt g 1)) (basisVecVecPowDef p j 2))))
    obtain ⟨τ, t₁, t₂⟩ := eq_and_eq13 x3 iX fun z => Equiv.addRight z.2
    have tX : ∀ ω, linFormEvensAbbrev (absEqGt g 0) (τ.1.symm ω) = linFormEvensAbbrev (absEqGt g 0) ω + basisVecVecPowDef p j 2 ω := congrFun t₁
    have h10 : ∀ ω, linFormEvensAbbrev (absEqGt g 1) (τ.1.symm ω) = linFormEvensAbbrev (absEqGt g 1) ω := fun ω => congrArg Prod.fst (congrFun t₂ ω)
    have h11 : permute τ (basisVecVecPowDef p j 2) = basisVecVecPowDef p j 2 := funext fun ω => congrArg Prod.snd (congrFun t₂ ω)
    refine ⟨τ, ?_, ?_, h11, ?_⟩
    · rw [hg.basisVec_zero_eq_gt]; funext ω; simp only [Function.comp_apply, tX, h10]; ring
    · rw [hg.basisVec_one_eq_gt]; funext ω; simp only [Function.comp_apply, tX, h10]; ring
    rw [eq70, aux17, ← eqGt_eq_gt_smul_ofRV_eq_eqGt h6 i.symm _ _ fun v _ => fix v]
    refine (coneClosed_abs_mem_smul {τ}).fib _ _ _ (fun v fn94 _ e => ?_) τ rfl
    obtain ⟨s, -, rfl⟩ := Finset.mem_map.1 fn94
    obtain ⟨x2, fL, -⟩ := isUniform20 hE (s : OnePoint (ZMod p))
    obtain ⟨x4, x5, -⟩ := isUniform_paired_iff_isUniform.1 x2
    have h14 : permute τ (absInftyEq (linFormEvensAbbrev (absEqGt g 0)) (linFormEvensAbbrev (absEqGt g 1)) (s : OnePoint (ZMod p))) =
        fun ω => absInftyEq (linFormEvensAbbrev (absEqGt g 0)) (linFormEvensAbbrev (absEqGt g 1)) (s : OnePoint (ZMod p)) ω + basisVecVecPowDef p j 2 ω := by
      funext ω; simp only [absInftyEq, Function.comp_apply, tX, h10]; ring
    rw [e, Function.Embedding.coeFn_mk, fn225, smulEqSmul, smulEqSmul, hx.eqvIsEqvIsEqvIs.eqv τ _ x4, ny.eqv τ _ x5, smul_comm, smul_ofRV_eq_ofRV τ h6.1,
      h11, h14, show permute τ (absInftyEqGtAbs (linFormEvensAbbrev (absEqGt g 0)) (linFormEvensAbbrev (absEqGt g 1)) (s : OnePoint (ZMod p))) = _ from funext h10,
      eq70 (x _), eq70 (x _)]
    exact eq_gt_add_smul_ofRV_eq_smul hx.eqvIsEqvIsEqvIs.eqv hx.le (isUniform_paired_iff_isUniform.2 ⟨x2, h6, i.mono fL fun _ _ e => e⟩) (ny.inPolar _ x5)
      (ny.eqv.dependsOnRV x5)

end CoreLib.ModP.NSFn2
