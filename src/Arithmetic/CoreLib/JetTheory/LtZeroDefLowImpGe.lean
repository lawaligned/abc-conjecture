module
public import Arithmetic.CoreLib.JetTheory.AdmissibleWtAndNotMem
public import Arithmetic.CoreLib.ModP.IsUniformPairedEqGtAddMul
import Arithmetic.CoreLib.JetTheory.Lemmas
import Arithmetic.CoreLib.ModP.IsUniformTruncModComp
import all Arithmetic.CoreLib.ModP.LiftOneSmulWindowIndAndEq

@[expose] public section
open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace CoreLib.JetTheory.NSGeneralPosition
open MetricCone ModP
variable {p : ℕ} [Fact p.Prime] {W : ModPSystem p} {n j j' : ℕ} {η l η' l' η'' l'' : ℝ}

def ltZeroDefLowImpGe (γ : ℝ → ℝ≥0) (j : ℕ) : ℕ → ℝ → ℝ≥0 := fun i => if i < j then γ else 0
def low (D : ImpGeZeroImpOmega W) (n : ℕ) (γ : ℝ → ℝ≥0) (j : ℕ) : OmegaImpZMod W n := fn244 D n (ltZeroDefLowImpGe γ j)

theorem admissibleWt_ltZero {γ : ℝ → ℝ≥0} (h : AdmissibleWt p γ) (j i : ℕ) : AdmissibleWt p (ltZeroDefLowImpGe γ j i) := by
  unfold ltZeroDefLowImpGe
  split_ifs
  exacts [h, NSGeneralPosition2.admissibleWt_zero]

variable {D : ImpGeZeroImpOmega W} [W.IsDense] {E : Omega → ZMod (p ^ n)}

theorem inner__eq2 (hp : 7 ≤ p) (hE : IsUniform E) {γ γ' : ℝ → ℝ≥0} (h : AdmissibleWt p γ) (h' : AdmissibleWt p γ') (hj : j ≤ n) :
    inner_ (low D n γ j E) (low D n γ' j' E) = (min j j' : ℕ) * integralMulRestrictIco p γ γ' := by
  rw [low, low, (add_eq_and_smul (admissibleWt_ltZero h j) (admissibleWt_ltZero h' j') 1 hE).2.2, D.eq_restrictIco (by omega),
    ← Finset.sum_subset (Finset.range_mono ((min_le_left j j').trans hj)) fun i _ hi => ?_,
    Finset.sum_congr rfl (g := fun _ => integralMulRestrictIco p γ γ') fun i hi => ?_, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  · obtain ⟨h₁, h₂⟩ := lt_min_iff.1 (Finset.mem_range.1 hi)
    simp only [ltZeroDefLowImpGe, h₁, h₂, ite_true, integralMulRestrictIco]
  · rcases min_le_iff.1 (not_lt.1 (Finset.mem_range.not.1 hi)) with h₁ | h₁ <;> simp [ltZeroDefLowImpGe, h₁.not_gt]

theorem aux503 (D : ImpGeZeroImpOmega W) (hE : IsUniform E) :
    ∃ x2, RFiltration.Opposite (bigSumRangeEq2 W n E) x2 ∧ ∀ y ∈ NSGeneralPosition2.absExistsAdmissibleWtAndEq D E, RFiltration.Pred64 (bigSumRangeEq2 W n E) x2 y := by
  obtain ⟨E', -, ind⟩ := isUniform_and_indep_of_exists_omega Unit hE.1
  obtain ⟨B, hB, -⟩ := hE.aux426 ind.symm
  obtain ⟨opposite2, -, -, pred5, -⟩ := pred_bigSum_of_opposite_bigSum (D := D) hE hB
  refine ⟨_, opposite2, ?_⟩
  rintro _ ⟨γ, hγ, rfl⟩
  exact pred5 γ hγ

omit [W.IsDense] in
theorem low_mem {γ : ℝ → ℝ≥0} (h : AdmissibleWt p γ) (j : ℕ) : low D n γ j E ∈ NSGeneralPosition2.absExistsAdmissibleWtAndEq D E :=
  ⟨_, admissibleWt_ltZero h j, rfl⟩

section One
variable (h : ModP.Struct39 p η l) (L : Zero4 D η l)
include h
theorem bigSum_low_windowInd (hj : j ≤ n) (hE : IsUniform E) : Eq7 (bigSumRangeEq2 W n E) ((L.G j).up n E) (low D n (windowInd η l) j E) :=
  ((L.good j).bigSum_eq_gt_lt h hj).2.2.2.2.2 E hE
theorem nrm_pow_eq_mul2 (hj : j ≤ n) (hE : IsUniform E) : nrm ((L.G j).up n E) ^ 2 = j * logRatio η :=
  (L.good j).nrm_pow_eq h (NSAux15.isUniform_truncMod_comp hj hE)
theorem zero_le_inner_6 (hj : j ≤ n) (hE : IsUniform E) {u : W.M.F} (hu : DependsOnRV E u) : 0 ≤ inner_ ((L.G j).up n E) u :=
  zero_le_inner_9 ((L.good j).bigSum_eq_gt_lt h hj).1 ((L.good j).bigSum_eq_gt_lt h hj).2.1 hE (hu.existsDepends hE.1)
theorem mul_logRatio_le_inner_3 (hj : j ≤ n) (hE : IsUniform E) {y : OmegaImpZMod W n} (hy : Eqv y) (le : Le ((L.G j).up n) y) :
    j * logRatio η ≤ inner_ ((L.G j).up n E) (y E) := by
  obtain ⟨eqvIsEqvIsEqvIs, -, x3, -⟩ := (L.good j).bigSum_eq_gt_lt h hj
  have := nrm_comp_pow_sub (ϱ := 1) eqvIsEqvIsEqvIs (by simpa only [one_smul] using x3) hE.1 (f := id) hE (hy.dependsOnRV hE)
    (isUniform_of_isUniform_iff.1 (le_iff_le3.1 le) E hE)
  rwa [zero_mul, sub_zero, Function.id_comp, nrm_pow_eq_mul2 h L hj hE] at this
theorem struct_zMod_pow2 (i : Fin 2) (hj : j ≤ n) (hj' : j' ≤ n) (hi : j ≤ j' + i) :
    NSGeneralPosition2.Struct49 ((p : ZMod (p ^ n)) ^ (i : ℕ)) ((L.G j).up n) ((L.G j').up n) := by
  rcases le_or_gt j j' with hle | hlt
  · simpa using (NSGeneralPosition2.struct_one_iff.2 (L.le_pow5 h hle hj')).mul ((p : ZMod (p ^ n)) ^ (i : ℕ))
  · obtain rfl : i = 1 := by omega
    obtain rfl : j = j' + 1 := by omega
    obtain ⟨O, hG', -⟩ := L.step j'
    intro E E' hE
    simpa using NSAux15.eq_gt_add_mul_smul_eq_smul h (L.good j') hj hG' hE
end One

section Two
variable (h : ModP.Struct39 p η l) (h' : ModP.Struct39 p η' l') (L : Zero4 D η l) (L' : Zero4 D η' l')
include h h'
theorem inner__le_min_mul (hj : j ≤ n) (hj' : j' ≤ n) (hE : IsUniform E) :
    inner_ ((L.G j).up n E) ((L'.G j').up n E) ≤ (min j j' : ℕ) * integralMulRestrictIco p (windowInd η l) (windowInd η' l') := by
  obtain ⟨x2, opposite2, pred5⟩ := aux503 D hE
  rw [← inner__eq2 (D := D) h.le20 hE (admissibleWt_windowInd η l) (admissibleWt_windowInd η' l') hj]
  exact (inner__le_inner__and_inner__le_inner_ opposite2 (pred5 _ (low_mem (admissibleWt_windowInd η l) j)) (pred5 _ (low_mem (admissibleWt_windowInd η' l') j'))
    (bigSum_low_windowInd h L hj hE) (bigSum_low_windowInd h' L' hj' hE)).1
theorem mul_logRatio_le_inner_2 (sub : window η' l' ⊆ window η l) (hj : j ≤ j') (hj' : j' ≤ n) (hE : IsUniform E) :
    j * logRatio η' ≤ inner_ ((L'.G j).up n E) ((L.G j').up n E) := by
  have eqvIsEqvIsEqvIs := fun i (hi : i ≤ n) => NSAux15.eqvIs6 hi (L'.good i).eqvIsEqvIsEqvIs
  have top := (NSAux15.eqvIs6 hj' (L.good j').eqvIsEqvIsEqvIs).eqv
  exact mul_logRatio_le_inner_3 h' L' (hj.trans hj') hE top (Le.trans (eqvIsEqvIsEqvIs j (hj.trans hj')).eqv (eqvIsEqvIsEqvIs j' hj') top
    (L'.le_pow5 h' hj hj') (NSAux15.le_pow5 hj' (add_le_add6 h h' sub L L' j')))
end Two

omit [Fact p.Prime] in
theorem zero_lt12 (h : ModP.Struct39 p η l) : 0 < lo η l := mul_pos (by linarith [h.field51]) (by linarith [h.ltOneDiv])
omit [Fact p.Prime] in
theorem lt_upperEnd (h : ModP.Struct39 p η l) : lo η l < upperEnd η l := by rw [lo, upperEnd]; nlinarith [h.zeroLt6, h.field51]
omit [Fact p.Prime] in
theorem mul_upperEnd_lt_mul (h : ModP.Struct39 p η l) : 5 * upperEnd η l < 6 * lo η l := by rw [lo, upperEnd]; nlinarith [h.ltOneDiv, h.field51]
omit [Fact p.Prime] in
theorem logRatio_eq_log_upperEnd (h : ModP.Struct39 p η l) : logRatio η = Real.log (upperEnd η l) - Real.log (lo η l) := by
  have relAlgDef : l ≠ 0 := ne_of_gt (by linarith [h.field51])
  rw [← Real.log_div ((zero_lt12 h).trans (lt_upperEnd h)).ne' (zero_lt12 h).ne', lo, upperEnd, mul_div_mul_left _ _ relAlgDef, logRatio]

omit [Fact p.Prime] in
theorem windowInd_mul_windowInd_eq_ioo_max_min (η l η' l' μ : ℝ) : (windowInd η l μ * windowInd η' l' μ : ℝ) =
    (Set.Ioo (max (lo η l) (lo η' l')) (min (upperEnd η l) (upperEnd η' l'))).indicator 1 μ := by
  rw [← Set.Ioo_inter_Ioo, Set.inter_indicator_one]
  by_cases a : μ ∈ window η l <;> by_cases b : μ ∈ window η' l' <;> simp [windowInd, a, b, ← window.eq_1]
theorem integralMul_windowInd_eq_zero (h : min (upperEnd η l) (upperEnd η' l') ≤ max (lo η l) (lo η' l')) :
    integralMulRestrictIco p (windowInd η l) (windowInd η' l') = 0 := by
  simp [integralMulRestrictIco, windowInd_mul_windowInd_eq_ioo_max_min, Set.Ioo_eq_empty h.not_gt]
theorem integralMul_windowInd_eq_logRatio (h : ModP.Struct39 p η'' l'') (a : lo η'' l'' = max (lo η l) (lo η' l'))
    (b : upperEnd η'' l'' = min (upperEnd η l) (upperEnd η' l')) : integralMulRestrictIco p (windowInd η l) (windowInd η' l') = logRatio η'' := by
  rw [← h.integral_windowInd_eq_logRatio_integral.1, integralMulRestrictIco]
  refine integral_congr_ae (.of_forall fun μ => ?_)
  simp only [windowInd_mul_windowInd_eq_ioo_max_min, ← a, ← b]
  by_cases c : μ ∈ window η'' l'' <;> simp [windowInd, c, ← window.eq_1]

theorem eq307 (h : ModP.Struct39 p η l) (h' : ModP.Struct39 p η' l') (h'' : ModP.Struct39 p η'' l'') (L : Zero4 D η l)
    (L' : Zero4 D η' l') (L'' : Zero4 D η'' l'') (a : lo η' l' = lo η l) (b : upperEnd η' l' = lo η'' l'')
    (c : upperEnd η'' l'' = upperEnd η l) (hj : j ≤ n) (hE : IsUniform E) :
    (L.G j).up n E = (L'.G j).up n E ⊞₂ (L''.G j).up n E := by
  have sub' : window η' l' ⊆ window η l := Set.Ioo_subset_Ioo a.ge (by rw [b, ← c]; exact (lt_upperEnd h'').le)
  have h6 : window η'' l'' ⊆ window η l := Set.Ioo_subset_Ioo (by rw [← a, ← b]; exact (lt_upperEnd h').le) c.le
  have h₁ := mul_logRatio_le_inner_2 h h' L L' sub' le_rfl hj hE
  have h₂ := mul_logRatio_le_inner_2 h h'' L L'' h6 le_rfl hj hE
  have h₃ := inner__le_min_mul h' h'' L' L'' hj hj hE
  rw [integralMul_windowInd_eq_zero ((min_le_left _ _).trans (b.le.trans (le_max_right _ _))), mul_zero] at h₃
  have h₄ := inner__add_inner__inner_ ((L.G j).up n E) ((L'.G j).up n E) ((L''.G j).up n E)
  have add : logRatio η = logRatio η' + logRatio η'' := by rw [logRatio_eq_log_upperEnd h, logRatio_eq_log_upperEnd h', logRatio_eq_log_upperEnd h'', a, b, c]; ring
  refine dist_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm ?_ (sq_nonneg _)))
  rw [dist_pow_eq_pow_add, nrm_pow_eq_nrm_pow_add_nrm, nrm_pow_eq_mul2 h L hj hE, nrm_pow_eq_mul2 h' L' hj hE, nrm_pow_eq_mul2 h'' L'' hj hE, add]
  rw [inner__eq_inner_] at h₁ h₂
  linarith

variable (D) in
theorem struct_and_eq_and2 (h : ModP.Struct39 p η l) (hI : window η l ⊆ iooDivDef p) {a b : ℝ} (ha : lo η l ≤ a) (hab : a < b)
    (hb : b ≤ upperEnd η l) : ∃ η' l', ModP.Struct39 p η' l' ∧ lo η' l' = a ∧ upperEnd η' l' = b ∧ Nonempty (Zero4 D η' l') := by
  obtain ⟨h₁, h₂⟩ := (Set.Ioo_subset_Ioo_iff (lt_upperEnd h)).1 hI
  obtain ⟨η', l', h', e₁, e₂⟩ := struct_and_eq_and h.le20 (h₁.trans ha) hab (hb.trans h₂) (by linarith [mul_upperEnd_lt_mul h])
  exact ⟨η', l', h', e₁, e₂, zero_zero h'⟩

def Pred2 (L' : Zero4 D η' l') (L : Zero4 D η l) : Prop :=
  ∀ ⦃n j : ℕ⦄, j ≤ n → ∀ ⦃E : Omega → ZMod (p ^ n)⦄, IsUniform E → ∀ ⦃u : W.M.F⦄, DependsOnRV E u →
    inner_ u ((L'.G j).up n E) ≤ inner_ u ((L.G j).up n E)

theorem pred_and_pred (h : ModP.Struct39 p η l) (h' : ModP.Struct39 p η' l') (h'' : ModP.Struct39 p η'' l'') (L : Zero4 D η l)
    (L' : Zero4 D η' l') (L'' : Zero4 D η'' l'') (a : lo η' l' = lo η l) (b : upperEnd η' l' = lo η'' l'')
    (c : upperEnd η'' l'' = upperEnd η l) : Pred2 L' L ∧ Pred2 L'' L := by
  constructor <;> intro n j hj E hE u hu <;> rw [eq307 h h' h'' L L' L'' a b c hj hE] <;>
    refine le_trans ?_ (inner__add_inner__inner_ _ _ _)
  · exact le_add_of_nonneg_right (inner__eq_inner_ u _ ▸ zero_le_inner_6 h'' L'' hj hE hu)
  · exact le_add_of_nonneg_left (inner__eq_inner_ u _ ▸ zero_le_inner_6 h' L' hj hE hu)

theorem aux342 (h : ModP.Struct39 p η l) (hI : window η l ⊆ iooDivDef p) (L : Zero4 D η l) {a : ℝ} (ha : lo η l ≤ a)
    (hb : a < upperEnd η l) :
    ∃ η' l', ModP.Struct39 p η' l' ∧ lo η' l' = a ∧ upperEnd η' l' = upperEnd η l ∧ ∃ L' : Zero4 D η' l', Pred2 L' L := by
  rcases ha.eq_or_lt with e | lt
  · exact ⟨η, l, h, e, rfl, L, fun _ _ _ _ _ _ _ => le_rfl⟩
  · obtain ⟨η₁, l₁, h₁, a₁, b₁, ⟨L₁⟩⟩ := struct_and_eq_and2 D h hI le_rfl lt hb.le
    obtain ⟨η₂, l₂, h₂, a₂, b₂, ⟨L₂⟩⟩ := struct_and_eq_and2 D h hI ha hb le_rfl
    exact ⟨η₂, l₂, h₂, a₂, b₂, L₂, (pred_and_pred h h₁ h₂ L L₁ L₂ a₁ (b₁.trans a₂.symm) b₂).2⟩
theorem struct_and_eq_and_upperEnd_eq_and (h : ModP.Struct39 p η l) (hI : window η l ⊆ iooDivDef p) (L : Zero4 D η l) {b : ℝ} (ha : lo η l < b)
    (hb : b ≤ upperEnd η l) :
    ∃ η' l', ModP.Struct39 p η' l' ∧ lo η' l' = lo η l ∧ upperEnd η' l' = b ∧ ∃ L' : Zero4 D η' l', Pred2 L' L := by
  rcases hb.eq_or_lt with e | lt
  · exact ⟨η, l, h, rfl, e.symm, L, fun _ _ _ _ _ _ _ => le_rfl⟩
  · obtain ⟨η₁, l₁, h₁, a₁, b₁, ⟨L₁⟩⟩ := struct_and_eq_and2 D h hI le_rfl ha hb
    obtain ⟨η₂, l₂, h₂, a₂, b₂, ⟨L₂⟩⟩ := struct_and_eq_and2 D h hI ha.le lt le_rfl
    exact ⟨η₁, l₁, h₁, a₁, b₁, L₁, (pred_and_pred h h₁ h₂ L L₁ L₂ a₁ (b₁.trans a₂.symm) b₂).1⟩

theorem mul_integralMul_windowInd_le (h : ModP.Struct39 p η l) (h' : ModP.Struct39 p η' l') (hI : window η l ⊆ iooDivDef p) (L : Zero4 D η l)
    (L' : Zero4 D η' l') (hj : j ≤ j') (hj' : j' ≤ n) (hE : IsUniform E) :
    j * integralMulRestrictIco p (windowInd η l) (windowInd η' l') ≤ inner_ ((L.G j).up n E) ((L'.G j').up n E) := by
  have fix := (NSAux15.eqvIs6 hj' (L'.good j').eqvIsEqvIsEqvIs).eqv.dependsOnRV hE
  rcases le_or_gt (min (upperEnd η l) (upperEnd η' l')) (max (lo η l) (lo η' l')) with h6 | lt
  · rw [integralMul_windowInd_eq_zero h6, mul_zero]
    exact zero_le_inner_6 h L (hj.trans hj') hE fix
  obtain ⟨η₁, l₁, h₁, a₁, b₁, L₁, x3⟩ := aux342 h hI L (le_max_left _ (lo η' l'))
    (lt.trans_le (min_le_left _ _))
  have hI₁ : window η₁ l₁ ⊆ iooDivDef p := (Set.Ioo_subset_Ioo (a₁ ▸ le_max_left _ _) b₁.le).trans hI
  obtain ⟨η₂, l₂, h₂, a₂, b₂, L₂, x4⟩ := struct_and_eq_and_upperEnd_eq_and h₁ hI₁ L₁ (a₁ ▸ lt) (b₁ ▸ min_le_left _ _)
  have sub : window η₂ l₂ ⊆ window η' l' :=
    Set.Ioo_subset_Ioo (by rw [a₂, a₁]; exact le_max_right _ _) (b₂ ▸ min_le_right _ _)
  rw [integralMul_windowInd_eq_logRatio h₂ (a₂.trans a₁) b₂, inner__eq_inner_]
  exact ((mul_logRatio_le_inner_2 h' h₂ L' L₂ sub hj hj' hE).trans_eq (inner__eq_inner_ _ _)).trans
    ((x4 (hj.trans hj') hE fix).trans (x3 (hj.trans hj') hE fix))

omit [W.IsDense] in
theorem integralMul_eq_integralMul (γ γ' : ℝ → ℝ≥0) : integralMulRestrictIco p γ γ' = integralMulRestrictIco p γ' γ := by simp only [integralMulRestrictIco, mul_comm]

theorem inner__eq_min_mul (h : ModP.Struct39 p η l) (h' : ModP.Struct39 p η' l') (hI : window η l ⊆ iooDivDef p) (hI' : window η' l' ⊆ iooDivDef p)
    (L : Zero4 D η l) (L' : Zero4 D η' l') (hj : j ≤ n) (hj' : j' ≤ n) (hE : IsUniform E) :
    inner_ ((L.G j).up n E) ((L'.G j').up n E) = (min j j' : ℕ) * integralMulRestrictIco p (windowInd η l) (windowInd η' l') := by
  refine le_antisymm (inner__le_min_mul h h' L L' hj hj' hE) ?_
  rcases le_total j j' with le | le
  · rw [min_eq_left le]
    exact mul_integralMul_windowInd_le h h' hI L L' le hj' hE
  · rw [min_eq_right le, integralMul_eq_integralMul, inner__eq_inner_]
    exact mul_integralMul_windowInd_le h' h hI' L' L le hj hE

end CoreLib.JetTheory.NSGeneralPosition
