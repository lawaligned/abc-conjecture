module
public import Arithmetic.CoreLib.JetTheory.StructZModPowMul
public import Arithmetic.CoreLib.JetTheory.LinFormDefOneDef
import Arithmetic.CoreLib.JetTheory.InnerBigSumUnivEq
import Arithmetic.CoreLib.JetTheory.FactorsThruCoordsOnRangeImagePow

@[expose] public section
open scoped NNReal BigOperators
noncomputable section
namespace CoreLib.JetTheory
open MetricCone ModP
variable {p m : ℕ} [Fact p.Prime] {W : ModPSystem p} {D : ImpGeZeroImpOmega W}
namespace ImpImp4
variable (S : ImpImp4 D) (γ : ℝ → ℝ≥0) (ι : ℕ ↪ ℕ)

def bigSumUnivFin (g : fn85 p m) {d : ℕ} (j : Fin d → ℕ) : W.M.F :=
  bigSum Finset.univ fun l : Fin d => S.G γ (m + 1) (j l) (linFormDefOneDef ι (ModP.absEqGt g l))

open Classical in
def existsFinImpLeAdd (N : Struct50 p m) : W.M.F :=
  if h : ∃ q : fn85 p m × Σ d, Fin d → ℕ, (∀ l, q.2.2 l ≤ m + 1) ∧ N = fn264 q.1 q.2.2 then
    S.bigSumUnivFin γ ι h.choose.1 h.choose.2.2 else 0

variable {γ} {ι} [W.IsDense] (hγ : AdmissibleWtAndNot_mem p γ) {g : fn85 p m} {d : ℕ} {j : Fin d → ℕ} {N N' : Struct50 p m}
include hγ

private theorem bigSum_eq_bigSum_fin (hj : ∀ l, j l ≤ m + 1) {d' : ℕ} (h : d ≤ d') :
    S.bigSumUnivFin γ ι g j = S.bigSumUnivFin γ ι g fun l : Fin d' => if hl : (l : ℕ) < d then j ⟨l, hl⟩ else 0 := by
  refine Eq.symm ((NSBigSumUniv.bigSum_univ_eq_gt_eq_bigSum_univ S (isUniform_eq_gt_linForm3 g d') hγ (fun l => ?_) (Fin.castLEEmb h) fun l hl => ?_).trans
    (bigSum_eq_bigSum4 fun l _ => by simp))
  · split_ifs
    exacts [hj _, Nat.zero_le _]
  · exact dite_eq_right fun lt => hl ⟨⟨l, lt⟩, rfl⟩

theorem mul_integralMul_le_inner_ (hj : ∀ l, j l ≤ m + 1) {a : VecPow p m} (ha : ExistsAbsEqZero a) {i : ℕ} (hi : i ≤ m + 1)
    (h : addMul a i ≤ fn264 g j) : i * integralMulRestrictIco p γ γ ≤ inner_ (S.G γ (m + 1) i (linFormDefOneDef ι a)) (S.bigSumUnivFin γ ι g j) := by
  obtain ⟨d₀, hd₀⟩ := iff_exists_le_low.1 (Submodule.fg_span_singleton (g.1.symm a))
  have low : g.1.symm a ∈ low p m (max d d₀) := NSBigSumUniv.eq_zero_of_mem_low.2 fun l hl =>
    NSBigSumUniv.eq_zero_of_mem_low.1 (hd₀ (Submodule.mem_span_singleton_self _)) l ((le_max_right d d₀).trans hl)
  rw [eq_fin_eq_gt_lt_zero (le_max_left d d₀)] at h
  rw [S.bigSum_eq_bigSum_fin hγ hj (le_max_left d d₀)]
  have hj' : ∀ l : Fin (max d d₀), (if hl : (l : ℕ) < d then j ⟨l, hl⟩ else 0) ≤ m + 1 := fun l => by
    split_ifs
    exacts [hj _, Nat.zero_le _]
  have isUniform := isUniform_linForm (ι := ι) ha
  rw [NSBigSumUniv.linForm_eq_gt_sum low] at isUniform ⊢
  exact NSBigSumUniv.mul_integralMul_le_inner__eq_gt_sum S (isUniform_eq_gt_linForm3 g _) hγ hj' hi ((zMod_pow_add_one_of_addMul_le hj' hi).1 h).1 isUniform
theorem nrm_bigSum_pow_eq (hj : ∀ l, j l ≤ m + 1) : nrm (S.bigSumUnivFin γ ι g j) ^ 2 = integralMulRestrictIco p γ γ * logbRelIndexToAddSubgroup (fn264 g j) ⊥ := by
  rw [← inner__eq_nrm_pow2, logbRel_bot_eq_sum hj, bigSumUnivFin, NSBigSumUniv.inner__bigSum_univ_eq S (isUniform_eq_gt_linForm3 g d) hγ hγ hj hj]
  simp only [min_self]

private theorem integralMul_mul_logbRel_bot {g' : fn85 p m} {d' : ℕ} {j' : Fin d' → ℕ} (hj : ∀ l, j l ≤ m + 1)
    (hj' : ∀ l, j' l ≤ m + 1) (le : fn264 g j ≤ fn264 g' j') :
    integralMulRestrictIco p γ γ * logbRelIndexToAddSubgroup (fn264 g j) ⊥ ≤ inner_ (S.bigSumUnivFin γ ι g j) (S.bigSumUnivFin γ ι g' j') := by
  rw [inner__eq_inner_, logbRel_bot_eq_sum hj, mul_comm, Finset.sum_mul]
  refine le_trans (Finset.sum_le_sum fun l _ => ?_) (sum_mem_inner__inner__bigSum _ _ _)
  rw [inner__eq_inner_]
  exact S.mul_integralMul_le_inner_ hγ hj' (existsAbs_absEq g l) (hj l) ((le_iSup (fun l : Fin d => addMul (ModP.absEqGt g l) (j l)) l).trans le)

private theorem bigSum_eq_bigSum3 {g' : fn85 p m} {d' : ℕ} {j' : Fin d' → ℕ} (hj : ∀ l, j l ≤ m + 1)
    (hj' : ∀ l, j' l ≤ m + 1) (e : fn264 g j = fn264 g' j') : S.bigSumUnivFin γ ι g j = S.bigSumUnivFin γ ι g' j' := by
  refine dist_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm ?_ (sq_nonneg _)))
  rw [dist_pow_eq_pow_add, S.nrm_bigSum_pow_eq hγ hj, S.nrm_bigSum_pow_eq hγ hj', ← e]
  linarith [S.integralMul_mul_logbRel_bot (ι := ι) hγ hj hj' e.le]

theorem existsFin_eq_bigSum (hj : ∀ l, j l ≤ m + 1) : S.existsFinImpLeAdd γ ι (fn264 g j) = S.bigSumUnivFin γ ι g j := by
  have ex : ∃ q : fn85 p m × Σ d, Fin d → ℕ, (∀ l, q.2.2 l ≤ m + 1) ∧ fn264 g j = fn264 q.1 q.2.2 :=
    ⟨(g, ⟨d, j⟩), hj, rfl⟩
  rw [existsFinImpLeAdd, dite_eq_left ex]
  exact S.bigSum_eq_bigSum3 hγ ex.choose_spec.1 hj ex.choose_spec.2.symm
theorem existsFin_bot_struct_eq : S.existsFinImpLeAdd γ ι (⊥ : Struct50 p m) = 0 := by
  rw [show (⊥ : Struct50 p m) = fn264 1 (Fin.elim0 : Fin 0 → ℕ) from (iSup_of_empty _).symm,
    S.existsFin_eq_bigSum hγ fun l => l.elim0, bigSumUnivFin, Finset.univ_eq_empty, bigSum_empty_eq_zero]
theorem existsFin_addMul_eq_add {a : VecPow p m} (ha : ExistsAbsEqZero a) {i : ℕ} (hi : i ≤ m + 1) :
    S.existsFinImpLeAdd γ ι (addMul a i) = S.G γ (m + 1) i (linFormDefOneDef ι a) := by
  obtain ⟨g, rfl⟩ := ha
  have line : addMul (ModP.absEqGt g 0) i = fn264 g fun _ : Fin 1 => i :=
    (iSup_unique (f := fun l : Fin 1 => addMul (ModP.absEqGt g l) i)).symm
  rw [line, S.existsFin_eq_bigSum hγ fun _ => hi, bigSumUnivFin, Finset.univ_unique, bigSum_eq4]
  rfl
theorem inPolar_existsFin_and_dependsOnRV (h : N.FG) : InPolar (S.existsFinImpLeAdd γ ι N) ∧ DependsOnRV (oneDefEqMap ι N) (S.existsFinImpLeAdd γ ι N) ∧
    nrm (S.existsFinImpLeAdd γ ι N) ^ 2 = integralMulRestrictIco p γ γ * logbRelIndexToAddSubgroup N ⊥ := by
  obtain ⟨g, d, j, hj, rfl⟩ := NSBigSumUniv.le_add_one_and h
  rw [S.existsFin_eq_bigSum hγ hj]
  refine ⟨(NSBigSumUniv.inPolar_bigSum_univ_eq S (isUniform_eq_gt_linForm3 g d) hγ hj).1, (zeroZero_abs_dependsOnRV_and _).1.bigSum fun l _ => ?_, S.nrm_bigSum_pow_eq hγ hj⟩
  exact (S.dependsOnRV_truncMod_comp hγ (hj l) (isUniform_linForm (existsAbs_absEq g l))).mono fun ω ω' e =>
    congrFun ((factorsThru_oneDef_fin_eq hj).2 ω ω' e) l
theorem smul_existsFin_eq_existsFin (h : N.FG) (g : fn85 p m) : fn258 _ ι g • S.existsFinImpLeAdd γ ι N = S.existsFinImpLeAdd γ ι (eqEq9 g N) := by
  obtain ⟨g', d, j, hj, rfl⟩ := NSBigSumUniv.le_add_one_and h
  rw [eqEq_eq_mul2, S.existsFin_eq_bigSum hγ hj, S.existsFin_eq_bigSum hγ hj, bigSumUnivFin, smul_bigSum_eq_bigSum]
  refine bigSum_eq_bigSum4 fun l _ => ?_
  rw [(S.eqvIs3 hγ (hj l)).eqv _ _ (isUniform_linForm (existsAbs_absEq g' l)), permute_linForm_eq_linForm2]
  rfl
theorem integralMul_mul_logbRel_bot_le_inner__existsFin (h : N'.FG) (le : N ≤ N') : integralMulRestrictIco p γ γ * logbRelIndexToAddSubgroup N ⊥ ≤ inner_ (S.existsFinImpLeAdd γ ι N) (S.existsFinImpLeAdd γ ι N') := by
  obtain ⟨g, d, j, hj, rfl⟩ := NSBigSumUniv.le_add_one_and (aux372 h le)
  obtain ⟨g', d', j', hj', rfl⟩ := NSBigSumUniv.le_add_one_and h
  rw [S.existsFin_eq_bigSum hγ hj, S.existsFin_eq_bigSum hγ hj']
  exact S.integralMul_mul_logbRel_bot hγ hj hj' le
theorem inner__existsFin_low_eq {γ' : ℝ → ℝ≥0} (hγ' : AdmissibleWtAndNot_mem p γ') (le : N ≤ low p m d) :
    inner_ (S.existsFinImpLeAdd γ ι N) (S.existsFinImpLeAdd γ' ι (low p m d)) = integralMulRestrictIco p γ γ' * logbRelIndexToAddSubgroup N ⊥ := by
  obtain ⟨g, j, hg, hg', hj, rfl⟩ := of_exists8 le
  rw [NSBigSumUniv.low_eq_one_fin_eq_gt_add hg hg', S.existsFin_eq_bigSum hγ hj, S.existsFin_eq_bigSum hγ' fun _ => le_rfl, logbRel_bot_eq_sum hj, bigSumUnivFin, bigSumUnivFin,
    NSBigSumUniv.inner__bigSum_univ_eq S (isUniform_eq_gt_linForm3 g d) hγ hγ' hj fun _ => le_rfl]
  simp only [min_eq_left (hj _)]
theorem zero_le_inner__existsFin (h : N.FG) {u : W.M.F} (hu : ExistsDependsOnRVCoordsOn u) : 0 ≤ inner_ (S.existsFinImpLeAdd γ ι N) u := by
  obtain ⟨g, d, j, hj, rfl⟩ := NSBigSumUniv.le_add_one_and h
  rw [S.existsFin_eq_bigSum hγ hj, inner__eq_inner_]
  refine le_trans (Finset.sum_nonneg fun l _ => ?_) (sum_mem_inner__inner__bigSum _ _ _)
  rw [inner__eq_inner_]
  exact zero_le_inner_9 (S.eqvIs3 hγ (hj l)) (S.field126 hγ hγ le_rfl le_rfl (hj l)) (isUniform_linForm (existsAbs_absEq g l)) hu
theorem inner__ofRV_coordsOn_rangeImage_pow_add_one (h : N ≤ low p m d) :
    inner_ (ofRV W (coordsOn (rangeImageEq (p ^ (m + 1)) ι d))) (S.existsFinImpLeAdd γ ι N) = integralRestrictIcoDef p γ * logbRelIndexToAddSubgroup N ⊥ := by
  obtain ⟨g, j, hg, hg', hj, rfl⟩ := of_exists8 h
  rw [S.existsFin_eq_bigSum hγ hj, logbRel_bot_eq_sum hj, ofRV_eq_ofRV3 (NSBigSumUniv.factorsThru_coordsOn_rangeImage_pow hg hg').1 (NSBigSumUniv.factorsThru_coordsOn_rangeImage_pow hg hg').2, bigSumUnivFin,
    NSBigSumUniv.inner__ofRV_eq_gt S (isUniform_eq_gt_linForm3 g d) hγ hj]

end ImpImp4
end CoreLib.JetTheory
