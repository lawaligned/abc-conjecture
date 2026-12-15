module
public import Arithmetic.CoreLib.JetTheory.OneVariableModPSystem
import all Arithmetic.CoreLib.ModP.StructAndNN
import all Arithmetic.CoreLib.ModP.EqMulSubCardAbsNe

@[expose] public section
open scoped NNReal BigOperators
noncomputable section
namespace CoreLib.JetTheory.NSPlane
open MetricCone Convexity ModP NSLineZeroEq
variable {p : ℕ} [Fact p.Prime] {W : ModPSystem p} {j : ℕ} {D : ImpGeZeroImpOmega W} {η l : ℝ} {G : OmegaImpZMod W j} [W.IsDense]
  {O : FinSystemVecNe D η l G} (h : ModP.Struct39 p η l) (hG : And3 D η l j G) {c : ℝ≥0} {γ : ℝ → ℝ≥0} {q : OmegaImpZMod W (j + 1)}

abbrev linFormAbsEqOne (p j : ℕ) : Omega → ZMod (p ^ (j + 1)) := linFormEvensAbbrev (absEqGt (1 : fn85 p j) 0)
abbrev fn17 (p j : ℕ) : Omega → ZMod (p ^ (j + 1)) := linFormEvensAbbrev (absEqGt (1 : fn85 p j) 1)

theorem absInfty_zero_zMod_onePoint_zMod_eq (X Y : Omega → ZMod (p ^ (j + 1))) : absInftyEq X Y ((0 : ZMod p) : OnePoint (ZMod p)) = X := by
  simp [absInftyEq]
theorem absInfty_one_zMod_onePoint_zMod_eq_gt (X Y : Omega → ZMod (p ^ (j + 1))) :
    absInftyEq X Y ((1 : ZMod p) : OnePoint (ZMod p)) = fun ω => X ω + Y ω := by
  simp [absInftyEq, ZMod.val_one]
theorem oneVariable_zero_zMod_onePoint : oneVariableModPSystem j ((0 : ZMod p) : OnePoint (ZMod p)) = mapRangePDigitZero (absEqGt (1 : fn85 p j) 0) := by simp [oneVariableModPSystem, NSLineZeroEq.fn300, absInftyEq3]

include h hG
theorem aux470 (hq : O.Lift c γ q) {s : OnePoint (Fbar p)} (hs : s ∉ zeroFbarOnePoint p ∨ ∃ t, ptEmb p t = s) :
    let z := eqZeroFbar (q (linFormAbsEqOne p j)) (q (fun ω => linFormAbsEqOne p j ω + fn17 p j ω) ⊞₂ c • G.up (j + 1) (fn17 p j)) (q (fn17 p j))
    frobLimit p (zeroFbarOnePoint p) z s ∈ closureAbsExistsTheoremModPSystem G 1 ∧ O.eq53 (frobLimit p (zeroFbarOnePoint p) z s) = frobLimitEqGt O γ s ⊞₂ (c + c) • V' O 1 := by
  have mid := pred_oneVariable_eq_gt h hG hq (g := 1) rfl (1 : ZMod p)
  rw [fn220, fn225, absInfty_one_zMod_onePoint_zMod_eq_gt] at mid
  exact aux46 h hG hq.field44 rfl (oneVariable_zero_zMod_onePoint (p := p) ▸ pred_mapRange_absEq_zero h hG hq 1) mid (pred_mapRange_absEq_one h hG hq 1) (add_zero _)
    (by rw [zero_add]) hs

theorem aux468 (hq : O.Lift c γ q) {s : OnePoint (Fbar p)} (hs : s ∉ zeroFbarOnePoint p ∨ ∃ t, ptEmb p t = s) :
    let z := eqZeroFbar (q (linFormAbsEqOne p j) ⊞₂ c • G.up (j + 1) (fn17 p j)) (q fun ω => linFormAbsEqOne p j ω + fn17 p j ω) (q (fn17 p j))
    frobLimit p (zeroFbarOnePoint p) z s ∈ closureAbsExistsTheoremModPSystem G 1 ∧ O.eq53 (frobLimit p (zeroFbarOnePoint p) z s) = frobLimitEqGt O γ s ⊞₂ (c + c) • V' O 1 := by
  obtain ⟨g, f⟩ := lineZero (1 : fn85 p j) (1 : ZMod p)
  have mid := pred_oneVariable_eq_gt h hG hq (g := g) f.span (0 : ZMod p)
  have fst := pred_mapRange_absEq_zero h hG hq g
  have snd := pred_mapRange_absEq_one h hG hq g
  rw [fn220, fn225, absInfty_zero_zMod_onePoint_zMod_eq] at mid
  rw [f.line, f.mapRangeAbsEqZero, absInfty_one_zMod_onePoint_zMod_eq_gt] at fst
  rw [f.linFormAbsEqOneEqAbsInfty, f.mapRangeAbsEqOne] at snd
  exact aux46 h hG hq.field44 f.span mid fst snd (add_zero _) (by rw [add_zero]) hs

theorem aux364 (hq : O.Lift c γ q) (s : ZMod p) :
    let u := (q (linFormAbsEqOne p j) ⊞₂ q (fn17 p j)) ⊞₂ fn220 q (fun E => c • G.up (j + 1) E) 1 s
    u ∈ closureAbsExistsTheoremModPSystem G 1 ∧
      O.eq53 u = O.Z.F (γ + γ) (oneVariableModPSystem j s) ⊞₂ O.Z.F γ (oneVariableModPSystem j OnePoint.infty) ⊞₂ (c + c) • V' O 1 := by
  have flat : fn220 q q 1 (s : OnePoint (ZMod p)) = q (linFormAbsEqOne p j) ⊞₂ q (fn17 p j) := by
    simpa only [nsmul_eq_mul, fn220, fn225, absInftyEq, absInftyEqGtAbs] using
      (hq.mono h hG hq le_rfl fun _ _ => le_rfl).smul_mul2 hq.eqvIsEqvIsEqvIs.eqv hq.eqvIsEqvIsEqvIs.eqv s.val (isUniform_paired_linForm_absEq_zero_linForm 1)
  obtain ⟨mem, eq53⟩ := atTop_singleZero_and_eq h hG hq hq 1 (s : OnePoint (ZMod p))
  obtain ⟨mem', x2⟩ := atTop_singleZero_eq_gt h hG hq 1 (s : OnePoint (ZMod p))
  have ind := linearIndependent_zMod_absInfty_zeroEq (absEq_absEq (1 : fn85 p j)) (s : OnePoint (ZMod p))
  have d₀ := ind.ne_zero 0
  have d₁ := ind.ne_zero 1
  have F₀ := O.andInner h hG 1 hq.field44 d₀
  have aux39 := (dist_pow_eq_dist6 (zeroZero_abs_exists_admissibleWt_and_eq O.Z d₀) (zeroZero_abs_exists_admissibleWt_and_eq O.Z d₁)
    (by rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩; exact O.Z.inner__eq_zero13 ha hb ind)
    ⟨γ, hq.field44, rfl⟩ ⟨γ, hq.field44, rfl⟩ ⟨γ, hq.field44, rfl⟩ (zeroZero_abs_exists_admissibleWt_and_eq O.Z d₁).zero).2.2
  have prod := (O.aux360 h hG ((O.zeroZero_abs_andInner h hG 1).box _ F₀ _ (O.andInner h hG 1 hq.field44 d₁)) F₀ c c c c).2
  rw [zero_eq, zero_eq, ← O.Z.add_eq15 hq.field44 hq.field44 d₀] at aux39
  rw [← smul_eq_smul, smul_eq_add_smul5] at prod
  rw [← flat]
  refine ⟨AtTopAndInner_.mem_closureAbs2 (mem.box h hG mem'), ?_⟩
  rw [O.eq527 h hG (AtTopAndInner_.mem_closureAbs2 mem) (AtTopAndInner_.mem_closureAbs2 mem'), eq53, x2, eq70 _ (c • V' O 1), eq70 _ (c • V' O 1)]
  exact prod.trans ((eq70 _ _).trans (congrArg (· ⊞₂ _) aux39))

theorem aux316 (s : ZMod p) :
    let γ := (lo η l).toNNReal • windowInd η l
    dist (fn126 O γ 1 (zeroZModOnePoint p) s) (O.Z.F (γ + γ) (oneVariableModPSystem j s) ⊞₂ O.Z.F γ (oneVariableModPSystem j OnePoint.infty)) ^ 2 ≤
      2 * (η * l) ^ 2 * logRatio η := by
  intro γ
  have hγ : AdmissibleWt p γ := (admissibleWt_windowInd η l).smul _
  have eγ : ∀ μ, (γ μ : ℝ) = lo η l * (1 : ℝ≥0) * windowInd η l μ := fun μ => by
    simp [γ, Real.coe_toNNReal _ (zero_lt12 h).le]
  have three : 2 * Real.exp (logRatio η) ≤ (zeroZModOnePoint p).card * ((1 : ℝ≥0) : ℝ) := by
    rw [zeroZ_card_eq]
    push_cast
    linarith [h.logRatio_le.2.2, h.ltOneDiv]
  have field44 := eq_zero_or_mul h le_rfl three eγ
  have ind := linearIndependent_zMod_absInfty_zeroEq (absEq_absEq (1 : fn85 p j)) (s : OnePoint (ZMod p))
  have on := admissibleWt_mulSub hγ (zeroZModOnePoint p).card
  have off := admissibleWt_absNe hγ
  have size : 0 ≤ η * l := mul_nonneg h.zeroLt6.le (by linarith [h.field51])
  have field7 : 0 ≤ logRatio η := by linarith [h.logRatio_le.1, h.zeroLt6]
  have imp2 : ∀ μ, |(μ - lo η l) * windowInd η l μ| ≤ η * l * windowInd η l μ := fun μ => by
    by_cases hw : μ ∈ window η l
    · rw [windowInd_eq_one hw, NNReal.coe_one, mul_one, mul_one, abs_of_nonneg (sub_nonneg.2 hw.1.le)]
      have := hw.2
      rw [upperEnd] at this
      rw [lo]
      linarith
    · simp [windowInd_eq_zero hw]
  have b₀ := dist_le_sqrt O.Z (O.lawOn h hG) h (ind.ne_zero 0) on (hγ.add hγ) size fun μ _ => by
    refine (imp2 μ).trans_eq' ((abs_neg _).symm.trans (congrArg _ ?_))
    rw [(field44 μ).2.1, Pi.add_apply, NNReal.coe_add, eγ, zeroZ_card_eq]
    push_cast
    ring
  have b₁ := dist_le_sqrt O.Z (O.lawOn h hG) h (ind.ne_zero 1) off hγ size fun μ _ => by
    refine (imp2 μ).trans_eq' (congrArg _ ?_)
    rw [(field44 μ).2.2, eγ]
    push_cast
    ring
  rw [eq_mulSub_card_absNe hγ 1 _ (fun μ _ => (field44 μ).1)]
  refine (dist_pow_eq_dist O.Z ind on off (hγ.add hγ) hγ).trans_le
    ((add_le_add (pow_le_pow_left₀ dist_nonneg b₀ 2) (pow_le_pow_left₀ dist_nonneg b₁ 2)).trans_eq ?_)
  rw [mul_pow, Real.sq_sqrt field7]
  ring

theorem omegaImp_add_one2 (hq : O.Lift (lo η l).toNNReal ((lo η l).toNNReal • windowInd η l) q) (s : ZMod p) :
    let y : OmegaImpZMod W (j + 1) := fun E => (lo η l).toNNReal • G.up (j + 1) E
    dist (frobLimit p (zeroFbarOnePoint p) (eqZeroFbar (q (linFormAbsEqOne p j)) (q (fun ω => linFormAbsEqOne p j ω + fn17 p j ω) ⊞₂ y (fn17 p j)) (q (fn17 p j)))
      (ptEmb p s)) ((q (linFormAbsEqOne p j) ⊞₂ q (fn17 p j)) ⊞₂ fn220 q y 1 s) ^ 2 ≤ 2 * (η * l) ^ 2 * logRatio η := by
  obtain ⟨mem, eq53⟩ := aux470 h hG hq (.inr ⟨(s : OnePoint (ZMod p)), rfl⟩)
  obtain ⟨mem', x2⟩ := aux364 h hG hq s
  have T := one_one2 O h hG 1
  intro y
  rw [← O.dist_eq_dist11 h hG mem mem', eq53, x2, frobLimit_ptEmb_eq_one, T.dist_dist2 (pred68 h hG hq.field44 1 _ _)
    (T.structAnd_n₀'_n₁' (pred74 O h hG 1 (hq.field44.add hq.field44) (ne_zero44 _ _)) (pred74 O h hG 1 hq.field44 (ne_zero44 _ _)))]
  exact aux316 h hG s

end CoreLib.JetTheory.NSPlane
