module

public import Arithmetic.CoreLib.ModP.IsFin
public import Arithmetic.CoreLib.ModP.SpanZModLeFirstCoords
import Arithmetic.CoreLib.ModP.CoordIdxEvensSupported

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace CoreLib.ModP
open MetricCone Convexity
variable {p : ℕ} [Fact p.Prime] {W : ModPSystem p} {j : ℕ}
variable [W.IsDense] {D : ImpGeZeroImpOmega W} {η l : ℝ} {G : OmegaImpZMod W j}

namespace NSAbsEqEq
omit [W.IsDense] in
theorem sum_mem_inner__le_inner__eqGt {M : FinSystem.{0} (Fbar p)} (C : Finset (OnePoint (ZMod p))) (z : OnePoint (ZMod p) → M.F) (s) (u : M.F) :
    ∑ v ∈ C, inner_ (z v) u ≤ inner_ (eqGtEq5 p C z s) u := by
  refine le_trans (le_of_eq ?_) (sum_mem_inner__le2 p _ _ _ u)
  rw [Finset.sum_map]
  exact Finset.sum_congr rfl fun v _ => by rw [Function.leftInverse_invFun (ptEmb p).injective v]

omit [W.IsDense] in
theorem absInfty_zero_one_ne_zero (v : OnePoint (ZMod p)) : absInftyEq3 p (Finsupp.single 0 1) (Finsupp.single 1 1) v ≠ 0 := by
  obtain ⟨g, hg, -⟩ := absEq_zero_eq_absInfty_and_absEq_one (j := 0) v
  rw [← mapRange_absInfty_eq_absInfty (j := 0), ← hg]
  exact mapRange_absEq_ne_zero g 0

omit [W.IsDense] in
theorem nrmUniv_eq_nrm_eqGt {M : FinSystem.{0} (Fbar p)} (B : FinSystemZeroFbarMassTotalOf p M) (c : ℝ≥0) : B.nrmUnivEq c = nrm (eqGtEq5 p Finset.univ
    (fun v => B.F (c • 1) (absInftyEq3 p (Finsupp.single 0 1) (Finsupp.single 1 1) v)) OnePoint.infty) ^ 2 := by
  have one : AdmissibleWt p 1 := AdmissibleWt.const 1
  simp only [B.zModNeZeroImpSmul one c (absInfty_zero_one_ne_zero _), FinSystemZeroFbarMassTotalOf.nrmUnivEq]

omit [W.IsDense] in
theorem isUniform_paired_linForm_linForm : IsUniform (paired (linFormEvensAbbrev (basisVec 0 : VecPow p j)) (linFormEvensAbbrev (basisVec 1 : VecPow p j))) :=
  (isUniform_eq_gt_linForm_absEq (1 : fn85 p j) (Fin.valEmbedding (n := 2))).comp (cardDiv (piFinTwoEquiv fun _ => _))

theorem smul_eq_smul26 (c : ℝ≥0) {γ : ℝ → ℝ≥0} (hγ : AdmissibleWt p γ) {L : Omega → ZMod (p ^ (j + 1))} (hL : IsUniform L) :
    fn179 D η l j c (c • γ) L = c • fn179 D η l j 1 γ L := by
  have e : ltSmulWindowInd η l j c (c • γ) = c • ltSmulWindowInd η l j 1 γ := by
    funext i μ
    simp only [ltSmulWindowInd, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    split_ifs <;> simp [mul_add, mul_assoc]
  rw [fn179, e]
  have field44 := admissibleWt_ltSmul (η := η) (l := l) (j := j) (ϱ := 1) hγ
  exact (add_eq_and_smul field44 field44 c hL).2.1

def fn220 (G : OmegaImpZMod W j) (c : ℝ≥0) : OnePoint (ZMod p) → W.M.F :=
  fn225 (fun L => c • ofRVPDigitZero G L) (fun L => c • G.up (j + 1) L) (linFormEvensAbbrev (basisVec 0)) (linFormEvensAbbrev (basisVec 1))

omit [W.IsDense] in
theorem eq_smul_ofRVP_linForm (c : ℝ≥0) (v : OnePoint (ZMod p)) :
    fn220 G c v = c • ofRVPDigitZero G (linFormEvensAbbrev (absInftyEqGtBasisVec j v)) ⊞₂ c • G.up (j + 1) (linFormEvensAbbrev (absInftyEq4 j v)) := by
  rw [linForm_absInfty_eq_absInfty2, linForm_absInfty_eq_absInfty_linForm_basisVec]
  rfl

variable (h : Struct39 p η l) (hG : And3 D η l j G)
include h hG

theorem nrm_nrm (c : ℝ≥0) : nrm (eqGtEq5 p Finset.univ (fn220 G c) OnePoint.infty) ^ 2 ≤
    2 * ((Finset.univ : Finset (OnePoint (ZMod p))).card * c) ^ 2 * (j * logRatio η) + (D.B evens).nrmUnivEq c := by
  have one : AdmissibleWt p 1 := AdmissibleWt.const 1
  have eqv : ∀ {x : OmegaImpZMod W (j + 1)}, Eqv x → Eqv fun L => c • x L := fun hx g L hL => by
    rw [smul_comm, hx g L hL]
  have imp2 : ∀ {Ξ x y : W.M.F}, Eq7 Ξ x y → Eq7 Ξ (c • x) (c • y) := fun hn => by
    rw [Eq7, iInf_smul_eq_mul, hn, mul_zero]
  have zero : ∀ L, IsUniform L → fn179 D η l j c 0 L = c • fn179 D η l j 1 0 L := fun L hL => by
    rw [← smul_eq_smul26 (γ := 0) c (AdmissibleWt.const 0) hL, _root_.smul_zero]
  have := (nrm_eqGt_pow_le_mul_card_mul (D := D) h (one.smul c) (eqv (hG.eqvIs h).eqv) (eqv (eqvIs3 h hG).eqv)
    (fun L hL => smul_eq_smul26 (D := D) c one hL ▸ imp2 (hG.bigSum_add_one_ofRVP h hL).1)
    (fun L hL => zero L hL ▸ imp2 (hG.bigSum_add_one_ofRVP h hL).2)
    isUniform_paired_linForm_linForm Finset.univ OnePoint.infty).1
  rwa [nrmUniv_eq_nrm_eqGt, (nrm_eqGt_eq_gt_of_exists _).choose_spec.2.2 _ _ _ _ (linearIndependent_zMod_single_one_vec_single zero_ne_one) _ (one.smul c), D.eq67,
    D.eq_restrictIco (by linarith [h.le20])]

theorem atTop_single_smul_ofRVP (g : fn85 p j) (i : ℕ) (c : ℝ≥0) : AtTopAndInner_ G g (Finsupp.single i c) (c • ofRVPDigitZero G (linFormEvensAbbrev (absEqGt g i))) ∧
    AtTopAndInner_ G g (Finsupp.single i c) (c • G.up (j + 1) (linFormEvensAbbrev (absEqGt g i))) := by
  have eqv : ∀ {x : OmegaImpZMod W (j + 1)}, Eqv x → Eqv fun L => c • x L := fun hx g L hL => by
    rw [smul_comm, hx g L hL]
  refine ⟨atTop_single_linForm_absEq h hG g i (eqv (hG.eqvIs h).eqv) ((hG.ofRV2 h).smul c) fun L hL => ?_,
    atTop_single_linForm_absEq h hG g i (eqv (eqvIs3 h hG).eqv) ((hG.bigSum_eq_gt_lt h j.le_succ).2.2.1.smul c) fun L hL => ?_⟩
  · rw [inner__smul_eq_mul_inner_, (hG.inner__ofRVP_add_one h hL).1]
  · rw [inner__smul_eq_mul_inner_, inner__eq_nrm_pow2, OmegaImpZMod.up, hG.nrm_pow_eq h (hL.comp (cardDiv_truncMod_zMod_pow j.le_succ))]

theorem atTop_one_single_zero (c : ℝ≥0) (v : OnePoint (ZMod p)) :
    AtTopAndInner_ G 1 (Finsupp.single 0 (c : ℝ) + Finsupp.single 1 (c : ℝ)) (fn220 G c v) := by
  obtain ⟨g, h₀, h₁, span⟩ := absEq_zero_eq_absInfty_and_absEq_one (j := j) v
  have β : ∀ i, (Finsupp.single 0 (c : ℝ) + Finsupp.single 1 (c : ℝ) : ℕ →₀ ℝ) i =
      if i ∈ ({0, 1} : Finset ℕ) then (c : ℝ) else 0 := fun i => by
    rcases i with _ | _ | i <;> simp
  rw [eq_smul_ofRVP_linForm, ← h₀, ← h₁]
  exact ((atTop_single_smul_ofRVP h hG g 0 c).1.box h hG (atTop_single_smul_ofRVP h hG g 1 c).2).congr h hG
    (evens_eq_evens h hG g 1 _ _ span c _ _ β β)
end NSAbsEqEq

namespace FinSystemVecNe
variable (O : FinSystemVecNe D η l G) (h : Struct39 p η l) (hG : And3 D η l j G)
open NSAbsEqEq
include h hG

omit h hG [W.IsDense] in
def smulAbsInftyTheorem (c : ℝ≥0) (v : OnePoint (ZMod p)) : O.T.N.F := c • (O.G' (absInftyEq4 j v) ⊞₂ O.G' (absInftyEqGtBasisVec j v))

theorem isFin_smulAbs_and_eq (c : ℝ≥0) (v : OnePoint (ZMod p)) : O.Z.IsFinCovecImpNe (O.smulAbsInftyTheorem c v) ∧ O.eq53 (fn220 G c v) =
    O.Z.F (c • 1) (absInftyEq3 p (Finsupp.single 0 1) (Finsupp.single 1 1) v) ⊞₂ O.smulAbsInftyTheorem c v := by
  obtain ⟨g, h₀, h₁, -⟩ := absEq_zero_eq_absInfty_and_absEq_one (j := j) v
  have one : AdmissibleWt p 1 := AdmissibleWt.const 1
  have k₀ := O.isFin3 h hG (mapRange_absEq_ne_zero g 0)
  have k₁ := O.isFin3 h hG (mapRange_absEq_ne_zero g 1)
  have cone := O.Z.coneClosed_abs_isFin.cone
  rw [O.Z.zModNeZeroImpSmul one c (absInfty_zero_one_ne_zero v), ← mapRange_absInfty_eq_absInfty (j := j), smulAbsInftyTheorem, eq_smul_ofRVP_linForm, ← h₀, ← h₁]
  refine ⟨cone.smul c _ (cone.box _ k₁ _ k₀), ?_⟩
  obtain ⟨φ, hφ, hd⟩ := eq88 (mapRange_absEq_ne_zero g 0)
  have opposite2 := O.Z.opposite2 one hφ hd
  rw [eq53, (dist_unit_eq_dist3 h hG O.T (subset_closure ⟨_, (atTop_single_smul_ofRVP h hG g 0 c).1⟩)
    (subset_closure ⟨_, (atTop_single_smul_ofRVP h hG g 1 c).2⟩)).2.1, O.T.smul_eq_smul30, O.T.smul_eq_smul30, ← smul_eq_smul, ← smul_eq_smul]
  congr 1
  rw [eq70, eq70 (O.Z.F _ _),
    Struct39.eq520 opposite2 ((opposite2.eq_pred_iff _).1 (k₁ _ φ hφ hd)) ((opposite2.eq_pred_iff _).1 (k₀ _ φ hφ hd)),
    ← O.ofRVP_linForm_eq_one h hG (mapRange_absEq_ne_zero g 0)]

theorem mul_card_mul_pow (c : ℝ≥0) (C : Finset (OnePoint (ZMod p))) (s) :
    2 * (C.card * c) ^ 2 * (j * logRatio η) ≤ nrm (eqGtEq5 p C (O.smulAbsInftyTheorem c) s) ^ 2 := by
  have h6 : nrm (O.eq53 (one8 G 2)) ^ 2 = 2 * (j * logRatio η) := by
    rw [O.nrm_eq_nrm4, ← inner__eq_nrm_pow2, inner__one_eq_mul h hG, Nat.cast_ofNat]
  have h8 : ∀ a : VecPow p j, mapRangePDigitZero a ≠ 0 → a.support ⊆ Finset.range 2 → j * logRatio η ≤ inner_ (O.eq53 (one8 G 2)) (O.G' a) :=
    fun a ha ha' => by
      refine le_trans (ge_of_eq ?_) (O.inner__le_inner_5 _ _)
      rw [← one_bot_eq_one h hG, inner__one_finOption_add h hG bot_le ha ha']
  have fn225 : ∀ v, c * nrm (O.eq53 (one8 G 2)) ^ 2 ≤ inner_ (O.smulAbsInftyTheorem c v) (O.eq53 (one8 G 2)) := fun v => by
    obtain ⟨g, h₀, h₁, -⟩ := absEq_zero_eq_absInfty_and_absEq_one (j := j) v
    have := inner__add_inner__inner_ (O.eq53 (one8 G 2)) (O.G' (absInftyEq4 j v)) (O.G' (absInftyEqGtBasisVec j v))
    have := h8 _ (h₀ ▸ mapRange_absEq_ne_zero g 0) (absInfty_support_subset_range v).1
    have := h8 _ (h₁ ▸ mapRange_absEq_ne_zero g 1) (absInfty_support_subset_range v).2
    rw [smulAbsInftyTheorem, inner__smul_eq_mul_inner_, inner__eq_inner_, h6]
    exact mul_le_mul_of_nonneg_left (by linarith) c.2
  have pos := (Finset.card_nsmul_le_sum C _ _ fun v _ => fn225 v).trans ((sum_mem_inner__le_inner__eqGt C _ s _).trans
    ((le_abs_self _).trans (abs_inner__abs_le_nrm_mul_nrm _ _)))
  rw [mul_right_comm, mul_assoc 2, mul_comm (j * logRatio η), ← mul_assoc, mul_right_comm, ← h6, mul_comm, ← mul_pow]
  refine pow_le_pow_left₀ (mul_nonneg (by positivity) (zero_le_nrm _)) ?_ 2
  rcases (zero_le_nrm (O.eq53 (one8 G 2))).eq_or_lt with e | e
  · rw [← e, mul_zero]
    exact zero_le_nrm _
  · refine le_of_mul_le_mul_right ?_ e
    rw [nsmul_eq_mul] at pos
    linarith

theorem nrmUniv_le_evens_nrmUniv (c : ℝ≥0) : O.Z.nrmUnivEq c ≤ (D.B evens).nrmUnivEq c := by
  have one : AdmissibleWt p 1 := AdmissibleWt.const 1
  have le := nrm_nrm h hG c
  obtain ⟨split, neImpImp⟩ := O.Z.eqGt_eq_gt_absInfty_eq_eqGt (linearIndependent_zMod_single_one_vec_single zero_ne_one) (one.smul c) Finset.univ (O.smulAbsInftyTheorem c)
    (fun v _ => (O.isFin_smulAbs_and_eq h hG c v).1) OnePoint.infty
  rw [← O.nrm_eq_nrm4, eq53, eqGt_eq_gt2 h hG O.T _ fun v _ => atTop_one_single_zero h hG c v, funext fun v => (O.isFin_smulAbs_and_eq h hG c v).2, split,
    nrm_pow_eq_nrm_pow_add_nrm, neImpImp, ← nrmUniv_eq_nrm_eqGt] at le
  linarith [O.mul_card_mul_pow h hG c Finset.univ OnePoint.infty]

theorem lawOn : O.Z.m = restrictIcoOne p := by
  rw [← D.eq_restrictIco (by linarith [h.le20]), ← D.eq67 evens]
  refine O.Z.eq371 _ ?_ (O.nrmUniv_le_evens_nrmUniv h hG)
  rw [← measureReal_eq_measureReal_iff, O.real_univ_eq_log h hG, D.eq67, D.isFiniteMeasure_and_ico_one.2.2]
end FinSystemVecNe

end CoreLib.ModP
