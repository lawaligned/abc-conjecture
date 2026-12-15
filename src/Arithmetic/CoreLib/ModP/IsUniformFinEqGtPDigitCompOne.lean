module

public import Arithmetic.CoreLib.ModP.LiftOneZeroAdd

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace CoreLib.ModP
open MetricCone Convexity
variable {p : ℕ} [Fact p.Prime] {W : ModPSystem p} {j : ℕ} {D : ImpGeZeroImpOmega W} {η l : ℝ} {G : OmegaImpZMod W j}

theorem IsUniform.isUniform_fin_eq_gt_pDigit_comp_one {n : ℕ} {L L' : Omega → ZMod (p ^ n)} (h : IsUniform (paired L L')) :
    IsUniform fun ω (a : Fin 2 × Fin n) => (pDigit p a.2 ∘ ![L, L'] a.1) ω := by
  have bij : Function.Bijective fun (x : Fin 2 → ZMod (p ^ n)) (a : Fin 2 × Fin n) => pDigit p a.2 (x a.1) :=
    (Equiv.curry _ _ _).symm.bijective.comp (bijective_zMod_pow_fin_eq_gt_pDigit n).comp_left
  exact h.isUniform_eq_gt2.comp (cardDiv (Equiv.ofBijective _ bij))
theorem NSAbsEqZero.mulSum_eq_gt_zero {R : Type} [CommRing R] (a : Fin 2 → R) (E₁ E₂ : Omega → R) :
    mulSum a ![E₁, E₂] = fun ω => a 0 * E₁ ω + a 1 * E₂ ω := by
  funext ω
  simp [mulSum]

namespace FinSystemVecNe
open NSAbsEqEq NSAbsEqZero
variable [W.IsDense] {O : FinSystemVecNe D η l G} (h : Struct39 p η l) (hG : And3 D η l j G)
  {ϱ arg38 : ℝ≥0} {γ γ' : ℝ → ℝ≥0} {q q' : OmegaImpZMod W (j + 1)}
include h hG
private theorem Lift.aux38 (hq : O.Lift ϱ γ q) (hq' : O.Lift arg38 γ' q') (g : fn85 p j) :
    AtTopAndInner_ G g (Finsupp.single 0 (ϱ : ℝ) + Finsupp.single 1 (arg38 : ℝ)) (q (linFormEvensAbbrev (absEqGt g 0)) ⊞₂ q' (linFormEvensAbbrev (absEqGt g 1))) ∧
    O.eq53 (q (linFormEvensAbbrev (absEqGt g 0)) ⊞₂ q' (linFormEvensAbbrev (absEqGt g 1))) =
      O.eq53 (ϱ • G.up (j + 1) (linFormEvensAbbrev (absEqGt g 0)) ⊞₂ arg38 • G.up (j + 1) (linFormEvensAbbrev (absEqGt g 1))) ⊞₂
        (O.Z.F γ (mapRangePDigitZero (absEqGt g 0)) ⊞₂ O.Z.F γ' (mapRangePDigitZero (absEqGt g 1))) := by
  have mem : ∀ (c : ℝ≥0) i, c • G.up (j + 1) (linFormEvensAbbrev (absEqGt g i)) ∈ closureAbsExistsTheoremModPSystem G g := fun c i => ((atTop_single_one_ge h hG g i).smul h hG c).mem61
  refine ⟨(hq.atTop2 h hG g 0).box h hG (hq'.atTop2 h hG g 1), ?_⟩
  rw [O.eq527 h hG (hq.atTop2 h hG g 0).mem61 (hq'.atTop2 h hG g 1).mem61, hq.linForm_eq_smul_mapRange h hG (mapRange_absEq_ne_zero g 0),
    hq'.linForm_eq_smul_mapRange h hG (mapRange_absEq_ne_zero g 1), O.eq527 h hG (mem ϱ 0) (mem arg38 1), O.smul_eq_smul30, O.smul_eq_smul30,
    O.smul_absEq_zero_smul h hG (O.andInner h hG g hq.field44 (mapRange_absEq_ne_zero g 0)) (O.andInner h hG g hq'.field44 (mapRange_absEq_ne_zero g 1))]
private theorem Lift.eq_gt (hq : O.Lift ϱ γ q) (hq' : O.Lift arg38 γ' q') (h6 : ϱ ≤ arg38) (m : ℕ)
    (aux39 : O.Z.F γ (Finsupp.single 0 1 + (m : ZMod p) • Finsupp.single 1 1) ⊞₂ O.Z.F γ' (Finsupp.single 1 1) =
      O.Z.F γ (Finsupp.single 0 1) ⊞₂ O.Z.F γ' (Finsupp.single 1 1)) {L L'} (hL : IsUniform (paired L L')) :
    q (fun ω => L ω + m • L' ω) ⊞₂ q' L' = q L ⊞₂ q' L' := by
  have h₀ := isUniform_paired_linForm_absEq_zero_linForm (1 : fn85 p j)
  obtain ⟨σ, rfl, rfl⟩ := h₀.permute_eq_and_permute_eq hL
  rw [← hq.eqvIsEqvIsEqvIs.eqv σ _ h₀.aux165, ← hq'.eqvIsEqvIsEqvIs.eqv σ _ h₀.snd, ← smulEqSmul]
  refine (congrArg (· ⊞₂ _) (hq.eqvIsEqvIsEqvIs.eqv σ _ (h₀.isUniform_paired_eq_gt2 (m • ·)).aux165).symm).trans
    ((smulEqSmul _ _ _).symm.trans (congrArg (σ • ·) ?_))
  have inclOf : mapRangePDigitZero (basisVec 0 + (m : ZMod (p ^ (j + 1))) • basisVec 1 : VecPow p j) =
      Finsupp.single 0 1 + (m : ZMod p) • Finsupp.single 1 1 := by
    rw [mapRange_add_eq_mapRange_add_mapRange, mapRange_smul_eq_pDigit_zero_smul_mapRange, mapRange_basisVec_vecPow_eq_single_one, mapRange_basisVec_vecPow_eq_single_one, pDigit_zero_eq_castHom, map_natCast]
  obtain ⟨g, g₀, g₁⟩ := absEq_zero_eq_and (a := basisVec 0 + (m : ZMod (p ^ (j + 1))) • basisVec 1) (b := (basisVec 1 : VecPow p j))
    (by rw [inclOf, mapRange_basisVec_vecPow_eq_single_one]; exact linearIndependent_zMod_single_zero _)
  have h8 : linFormEvensAbbrev (absEqGt g 0) = fun ω => linFormEvensAbbrev (absEqGt 1 0) ω + m • linFormEvensAbbrev (absEqGt 1 1) ω := by
    simp only [g₀, linFormEvensAbbrev, linForm_add_eq_linForm_add_linForm, linForm_smul_eq_gt, nsmul_eq_mul]
    rfl
  have h9 : linFormEvensAbbrev (absEqGt g 1) = linFormEvensAbbrev (absEqGt 1 1) := congrArg linFormEvensAbbrev g₁
  have flat : ∀ {x : OmegaImpZMod W (j + 1)}, Eqv x → Le x x →
      ϱ • x (linFormEvensAbbrev (absEqGt g 0)) ⊞₂ arg38 • x (linFormEvensAbbrev (absEqGt g 1)) = ϱ • x (linFormEvensAbbrev (absEqGt 1 0)) ⊞₂ arg38 • x (linFormEvensAbbrev (absEqGt 1 1)) := fun hx le => by
    rw [h8, h9]
    exact (le.smul_smul2 h6).smul_mul2 (hx.smul ϱ) (hx.smul arg38) m h₀
  obtain ⟨atTop2, eq53⟩ := hq.aux38 h hG hq' g
  obtain ⟨h10, h11⟩ := hq.aux38 h hG hq' 1
  have up := hG.bigSum_eq_gt_lt h j.le_succ
  rw [flat up.1.eqv up.2.1, g₀, g₁, inclOf, mapRange_basisVec_vecPow_eq_single_one, aux39, ← mapRange_basisVec_vecPow_eq_single_one (j := j), ← mapRange_basisVec_vecPow_eq_single_one (j := j), ← g₀] at eq53
  rw [← h8]
  rw [g₁] at atTop2
  exact O.eq314 h hG (atTop2.congr h hG (by rw [evens_single_add_single_eq, evens_single_add_single_eq, flat eqv_ofRV_omega_imp ofRV_omega_imp_ofRV])).mem61 h10.mem61
    (eq53.trans h11.symm)
theorem Lift.mono (hq : O.Lift ϱ γ q) (hq' : O.Lift arg38 γ' q') (h6 : ϱ ≤ arg38)
    (hγ : ∀ μ ∈ Set.Ico (1 : ℝ) p, γ μ ≤ γ' μ) : Le q q' := fun _ _ hE => by
  simpa using hq.eq_gt h hG hq' h6 1 (by simpa using O.Z.single_zero_one_add hq.field44 hq'.field44 hγ) hE
theorem lift_zero_eq_gt_smul_add_one (O : FinSystemVecNe D η l G) (ϱ : ℝ≥0) : O.Lift ϱ 0 fun E => ϱ • G.up (j + 1) E := by
  simpa using (O.lift_one_zero_add h hG).smul h hG ϱ
theorem Lift.shift (hq : O.Lift ϱ γ q) (h6 : ϱ ≤ arg38) {L L'} (hL : IsUniform (paired L L')) :
    q (fun ω => L ω + p * L' ω) ⊞₂ arg38 • G.up (j + 1) L' = q L ⊞₂ arg38 • G.up (j + 1) L' := by
  simpa using hq.eq_gt h hG (O.lift_zero_eq_gt_smul_add_one h hG arg38) h6 p (by simp) hL
private theorem Lift.mulSum_zero_smul_add (hq : O.Lift ϱ γ q) {E₁ E₂} (hE : IsUniform (paired E₁ E₂))
    (g : Matrix (Fin 2) (Fin 2) (ZMod (p ^ (j + 1)))) (hg : IsUnit g) (hs : pDigit p 0 (g 0 1) = 0) :
    q (mulSum (g 0) ![E₁, E₂]) ⊞₂ ϱ • G.up (j + 1) (mulSum (g 1) ![E₁, E₂]) = q E₁ ⊞₂ ϱ • G.up (j + 1) E₂ := by
  have hy := O.lift_zero_eq_gt_smul_add_one h hG ϱ
  have le : Le (fun E => ϱ • G.up (j + 1) E) q := hy.mono h hG hq le_rfl fun _ _ => zero_le
  have smul : ∀ (c : ZMod (p ^ (j + 1))) a, mulSum (c • a) ![E₁, E₂] = fun ω => c * mulSum a ![E₁, E₂] ω := fun c a => by
    simp [mulSum_eq_gt_zero, mul_add, mul_assoc]
  have add : ∀ a b, mulSum (a + b) ![E₁, E₂] = fun ω => mulSum a ![E₁, E₂] ω + mulSum b ![E₁, E₂] ω := fun a b => by
    funext ω
    simp only [mulSum_eq_gt_zero, Pi.add_apply]
    ring
  refine (aux337 {0} (fun g => IsUniform (paired (mulSum (g 0) ![E₁, E₂]) (mulSum (g 1) ![E₁, E₂])) ∧
    q (mulSum (g 0) ![E₁, E₂]) ⊞₂ ϱ • G.up (j + 1) (mulSum (g 1) ![E₁, E₂]) = q E₁ ⊞₂ ϱ • G.up (j + 1) E₂)
    ?_ ?_ ?_ ?_ g hg (by simpa [Fin.forall_fin_two] using hs)).2
  · simpa [mulSum_eq_gt_zero] using hE
  · simp only [Fin.forall_fin_two, Matrix.updateRow_self, Matrix.updateRow_ne zero_ne_one,
      Matrix.updateRow_ne one_ne_zero, smul]
    refine fun g => ⟨fun β ⟨u, e⟩ => ⟨u.eq_gt fun _ => β.mulLeft, ?_⟩,
      fun β ⟨u, e⟩ => ⟨(u.swap.eq_gt fun _ => β.mulLeft).swap, ?_⟩⟩
    · rw [hq.twistBy h hG β u.aux165, e]
    · rw [← e]
      exact congrArg _ (hy.twistBy h hG β u.snd)
  · rintro g l l' ne mem ⟨u, e⟩
    obtain ⟨rfl, rfl⟩ : l = 1 ∧ l' = 0 := by revert l l'; decide
    rw [Matrix.updateRow_self, Matrix.updateRow_ne zero_ne_one, add]
    refine ⟨(u.swap.isUniform_paired_eq_gt2 id).swap, ?_⟩
    rw [← e, eq70, eq70 (q _)]
    exact le _ _ u.swap
  · rintro g l l' ne ⟨u, e⟩
    obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ : l = 0 ∧ l' = 1 ∨ l = 1 ∧ l' = 0 := by revert l l'; decide
    · rw [Matrix.updateRow_self, Matrix.updateRow_ne one_ne_zero, add, smul]
      exact ⟨u.isUniform_paired_eq_gt2 (p * ·), (hq.shift h hG le_rfl u).trans e⟩
    · rw [Matrix.updateRow_self, Matrix.updateRow_ne zero_ne_one, add, smul]
      refine ⟨(u.swap.isUniform_paired_eq_gt2 (p * ·)).swap, ?_⟩
      rw [← e, eq70, eq70 (q _)]
      simpa using le.smul_mul2 hy.eqvIsEqvIsEqvIs.eqv hq.eqvIsEqvIsEqvIs.eqv p u.swap
theorem Lift.smul11 (hq : O.Lift ϱ γ q) {E₁ E₂} (hE : IsUniform (paired E₁ E₂))
    (g : Matrix (Fin 2) (Fin 2) (ZMod (p ^ (j + 1)))) (hg : IsUnit g) (s : OnePoint (ZMod p))
    (hs : match s with
      | OnePoint.infty => pDigit p 0 (g 0 0) = 0
      | (s : ZMod p) => pDigit p 0 (g 0 1) = s * pDigit p 0 (g 0 0)) :
    q (mulSum (g 0) ![E₁, E₂]) ⊞₂ ϱ • G.up (j + 1) (mulSum (g 1) ![E₁, E₂]) =
      fn225 q (fun E => ϱ • G.up (j + 1) E) E₁ E₂ s := by
  suffices key : ∃ g' : Matrix (Fin 2) (Fin 2) (ZMod (p ^ (j + 1))), IsUnit g'.det ∧ pDigit p 0 (g' 0 1) = 0 ∧
      ∀ i, mulSum (g i) ![E₁, E₂] = mulSum (g' i) ![absInftyEq E₁ E₂ s, absInftyEqGtAbs E₁ E₂ s] by
    obtain ⟨g', unit, line, e⟩ := key
    rw [e, e]
    exact hq.mulSum_zero_smul_add h hG (isUniform20 hE s).1 g' ((Matrix.isUnit_iff_isUnit_det _).2 unit) line
  rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_fin_two] at hg
  induction s using OnePoint.rec with
  | infty =>
    refine ⟨Matrix.of fun i => ![g i 1, g i 0], ?_, hs, fun i => ?_⟩
    · convert hg.neg using 1
      simp [Matrix.det_fin_two]
    · simp [mulSum_eq_gt_zero, absInftyEq, absInftyEqGtAbs, add_comm]
  | coe s =>
    refine ⟨Matrix.of fun i => ![g i 0, g i 1 - s.val * g i 0], ?_, ?_, fun i => ?_⟩
    · convert hg using 1
      simp [Matrix.det_fin_two]
      ring
    · change pDigit p 0 (g 0 1 - (s.val : ZMod (p ^ (j + 1))) * g 0 0) = 0
      simp only [pDigit_zero_eq_castHom] at hs ⊢
      rw [map_sub, map_mul, map_natCast, ZMod.natCast_zmod_val, hs, sub_self]
    · funext ω
      simp [mulSum_eq_gt_zero, absInftyEq, absInftyEqGtAbs]
      ring
set_option linter.unusedSectionVars false in
theorem Lift.pred_pred_pred_pred (hq : O.Lift ϱ γ q) (hq' : O.Lift arg38 γ' q') {L L'} (hL : IsUniform (paired L L')) :
    Pred42 (q L) ∧ Pred42 (q L ⊞₂ q' L') := by
  have hp : 3 ≤ p := by have := h.le20; omega
  refine ⟨(Eq7.pDigit hL.aux165 hp (admissibleWt_ltSmul hq.field44) (hq.imp2 L hL.aux165)).2, ?_⟩
  have one : ∀ α, mulSum ((1 : Matrix (Fin 2) (Fin 2) (ZMod (p ^ (j + 1)))) α) ![L, L'] = ![L, L'] α := by
    simp [Fin.forall_fin_two, mulSum_eq_gt_zero]
  have digit : ∀ α i, eqGtPDigit i ((1 : Matrix (Fin 2) (Fin 2) (ZMod (p ^ (j + 1)))) α) ![L, L'] =
      pDigit p i ∘ ![L, L'] α := by
    simp [Fin.forall_fin_two, eqGtPDigit, mulSum, pDigit_zero_eq_castHom, funext_iff]
  set c : Fin 2 → ℕ → ℝ → ℝ≥0 := ![ltSmulWindowInd η l j ϱ γ, ltSmulWindowInd η l j arg38 γ']
  have field44 : ∀ α i, AdmissibleWt p (c α i) := Fin.forall_fin_two.2 ⟨admissibleWt_ltSmul hq.field44, admissibleWt_ltSmul hq'.field44⟩
  have imp2 := fn282 (D := D) hL.isUniform_eq_gt2 1 isUnit_one c field44 ![q L, q' L']
    (by simpa only [one] using Fin.forall_fin_two.2 ⟨hq.eqvIsEqvIsEqvIs.eqv.dependsOnRV hL.aux165, hq'.eqvIsEqvIsEqvIs.eqv.dependsOnRV hL.snd⟩)
    (by simpa only [one] using Fin.forall_fin_two.2 ⟨hq.imp2 L hL.aux165, hq'.imp2 L' hL.snd⟩) hp
  obtain ⟨𝒦, flat, mem, -⟩ := D.flat hL.isUniform_fin_eq_gt_pDigit_comp_one
  have tail := D.pred_pred_pred_pred hp hL.isUniform_fin_eq_gt_pDigit_comp_one (fun a => c a.1 a.2) fun a => field44 a.1 a.2
  rw [flat.bigSum_univ_eq_bigSum_univ_eq_gt fun a => mem _ a (field44 _ _)] at tail
  rw [bigSum_eq zero_ne_one (u := ![q L, q' L']) (by decide) (by simp)] at imp2
  simp only [digit, fun α => flat.bigSum_range_eq_bigSum2 (w := fun i => D.field118 (c α i) (pDigit p i ∘ ![L, L'] α))
    fun i hi => mem _ (α, ⟨i, hi⟩) (field44 α i)] at imp2
  obtain ⟨law, norm, -⟩ := imp2.lawOn
  change Pred42 (![q L, q' L'] 0 ⊞₂ ![q L, q' L'] 1)
  rw [Pred42, law, norm]
  exact tail
end FinSystemVecNe

end CoreLib.ModP
