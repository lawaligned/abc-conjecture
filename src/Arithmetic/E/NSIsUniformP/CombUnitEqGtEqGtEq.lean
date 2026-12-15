import Arithmetic.CoreLib.JetTheory.SumMemUpperEndPowSub
import Arithmetic.CoreLib.ModP.FieldEqToNNReal
import Arithmetic.CoreLib.ModP.Lemmas7
import Arithmetic.CoreLib.ModP.IsUniformTruncModComp

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.E.NSIsUniformP
open CoreLib CoreLib.JetTheory MetricCone ModP

private def tower2 {p : ℕ} [Fact p.Prime] [NeZero p] {W : ModPSystem p} [W.IsDense] {D : ImpGeZeroImpOmega W} {n : ℕ} {η l : ℝ}
    (T : Zero3 D n η l) (h : ModP.Struct39 p η l) : TowerConstants2 W n l η where
  G := T.G
  q := T.q
  f := T.f
  zeroEqZero E _ := T.zeroEqZero E
  eqvIs3 := T.eqvIs3
  le15 j hj := T.field126 j j le_rfl hj
  leIsUniformImp j hj E hE := by simpa using T.field121 j hj (-1) E hE
  le26 j hj E E' _ _ := T.le26 j hj E E'
  field126 := T.ofRV3
  leIsUniformImpNrmPow j hj E hE := ⟨(T.inner_OfRV j hj E hE).2, EqEq.pred55 T (by linarith [h.le20]) hj hE⟩
  field142 j hj α hα := by
    simpa only [EqEq.field_eq_toNNReal _ _ hα.1] using (T.field142 j hj _ (Real.toNNReal_le_one.2 hα.2)).1
  ltMemIcc j hj α hα := by
    simpa only [EqEq.field_eq_toNNReal _ _ hα.1] using (T.field142 j hj _ (Real.toNNReal_le_one.2 hα.2)).2.1
  one15 _ hj _ hα _ hE := EqEq.one15 T hj h hα hE
  ltEqvIs := T.ltEqvIs
  field141 := T.field141
  ltIsUniformImpNrmLe := T.ltIsUniformImpNrmLe
  eqvIs := T.eqvIs
  ltOfRV := T.ofRV2
  ltIsUniformImpNrmPow := T.ltIsUniformImpNrmPow
  ltIsUniformPairedImpPred j hj E₁ E₂ hE := (T.pred_pred_pred_pred j hj 1 le_rfl E₁ E₂ hE).2.2.2
  ltIsUniformPaired j hj _ _ _ _ hE hs := EqEq.IsUniformPairedImpEqGt.addMul_eq_addMul (y := OmegaImpZMod.mul (upperEndToNNRealDef η l) (T.G j)) (T.ltIsUniformPaired2 j hj) hE hs
  field163 _ hj _ hr _ _ hE := EqEq.field163 T hj hE h.le20 hr
  ltGeZeroOneLe j hj ρ hρ E hE := ⟨(T.field166 j hj ρ hρ).1.inPolar E hE, (T.field166 j hj ρ hρ).2 E hE⟩
  ltGeZero j hj ϱ x2 E E' hE := by
    have line : ModP.addMul E E' p = fun ω => E ω + p * E' ω := funext fun ω => by rw [ModP.addMul, Int.cast_natCast]
    exact line ▸ T.ltGeZeroLeImp j hj _ ϱ (Real.toNNReal_le_iff_le_coe.2 x2) E E' hE
  field107 _ hj _ _ s _ _ _ hk hc hα hα₁ hE := EqEq.field107 T hj hE hk hc h hα hα₁ s
  field109 _ hj _ _ s _ _ hk hc hE := EqEq.field109 T hj hE hk hc s


variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : ModPSystem p} {n : ℕ} {η : ℝ} {Λ : Finset ℝ}
def ExistsImpGeZero {l : ℝ} (S : Struct63 W n l η) : Prop :=
  ∃ (D : ImpGeZeroImpOmega S.W) (L : Zero4 D η l), ∀ j, S.T.G j = (L.G j).up n

private def eq57 (η : ℝ) (Λ : Finset ℝ) : Set ℝ := ⋃ l ∈ Λ, window η l

private theorem isOpen : IsOpen (eq57 η Λ) := isOpen_biUnion fun _ _ => isOpen_Ioo

omit [Fact p.Prime] [NeZero p] in
private theorem subset_iooDiv (hI : ∀ l ∈ Λ, window η l ⊆ iooDivDef p) : eq57 η Λ ⊆ iooDivDef p := Set.iUnion₂_subset hI

omit [Fact p.Prime] [NeZero p] in
private theorem zero_lt_sumMem (h : NSGeneralPosition2.ParMemStruct p η Λ) (h6 : Λ.Nonempty) : 0 < sumMemUpperEndPowSub η Λ := by
  refine Finset.sum_pos (fun l hl => ?_) h6
  obtain ⟨-, zeroLt6, ltOneDiv, field51, -⟩ := h.par l hl
  have zero_lt12 : 0 < lo η l := mul_pos (by linarith) (by linarith)
  have h8 : lo η l < upperEnd η l := by rw [lo, upperEnd]; nlinarith
  nlinarith

omit [NeZero p] in
private theorem isValid (h : NSGeneralPosition2.ParMemStruct p η Λ) (h6 : Λ.Nonempty) (hI : ∀ l ∈ Λ, window η l ⊆ iooDivDef p) {lam : ℝ≥0}
    (hl : ∀ l ∈ Λ, upperEnd η l ≤ lam) : IsValid p (fn231 (eq57 η Λ)) lam where
  pf := admissibleWt6 isOpen.measurableSet (subset_iooDiv hI)
  le μ := by
    refine Set.indicator_apply_le' (fun hμ => ?_) fun _ => zero_le
    obtain ⟨l, x2, hμ⟩ := Set.mem_iUnion₂.1 hμ
    exact Real.toNNReal_le_iff_le_coe.2 (hμ.2.le.trans (hl l x2))
  pos := (integralMul_mem_window_mem h hl).1 ▸ zero_lt_sumMem h h6

open Classical in
private theorem nonemptyImp [W.IsDense] {D : ImpGeZeroImpOmega W} (S : ImpImp4 D) (h : NSGeneralPosition2.ParMemStruct p η Λ)
    (L : ∀ l : Λ, Zero4 D η l) (𝒥 : CombFintypeImp W n η Λ) (e : ∀ (l : Λ) (j : Fin n) E, IsUniform E →
      𝒥.comb (fun _ : Unit => E) (fun q => if q.2 = (l, j) then 1 else 0) = ((L l).G (j + 1)).up n E) :
    NonemptyImpMem 𝒥 := by
  intro h6 hI lam hl
  have ok := isValid h h6 hI hl
  obtain ⟨pow2, sumMemInvPowMulLogRatio, imp2⟩ := integralMul_mem_window_mem h hl
  have zeta := S.addFintype (n := n) ok.pf ok.le
  have exact := S.exact isOpen (subset_iooDiv hI) ok n
  rw [eq57, pow2] at zeta exact
  rw [sumMemInvPowMulLogRatio] at zeta
  refine ⟨_, zeta, exact, fun E a hE => ?_⟩
  have link : ∀ (l : Λ) (j : Fin n) E, IsUniform E → 𝒥.comb (fun _ : Unit => E)
      (fun q => if q.2 = (l, j) then 1 else 0) = S.G (windowInd η l) n (j + 1) E := fun l j E hE => by
    rw [e l j E hE]
    exact (S.link η l (h.par l l.2) (hI l l.2) (L l) _ _ (NSAux15.isUniform_truncMod_comp j.2 hE)).symm
  have steps : AdmissibleWtAndNot_mem p (∑ l ∈ Λ, (lo η l).toNNReal • windowInd η l) := AdmissibleWtAndNot_mem.aux16 fun l hl => (admissibleWt_windowInd3 (hI l hl)).smul _
  rw [S.eq_eqGt_sum_mem hI 𝒥 link hE a]
  exact (S.dist_eqGt_pow_le ok.pf steps hE a).trans (mul_le_mul_of_nonneg_left imp2 (by positivity))

private theorem nonemptyImp2 (c : Core W) {𝒥 : CombFintypeImp c.W' n η Λ} (h : NonemptyImpMem 𝒥) {c3 : CombFintypeImp W n η Λ}
    (e : ∀ {σ : Type} [Fintype σ] (E : σ → Omega → ZMod (p ^ n)) a, c3.comb E a = c.fn271 (𝒥.comb E a)) :
    NonemptyImpMem c3 := by
  intro h6 hI lam hl
  obtain ⟨ζ, zeta, exact, imp2⟩ := h h6 hI lam hl
  refine ⟨omitNeZeroTheorem c ζ, addFintype_omitNe c zeta, exact.fn271 c, fun E a hE => ?_⟩
  have eq21 : NSAbsFinEq.eq21 c3 E a = c.fn271 (NSAbsFinEq.eq21 𝒥 E a) := e _ _
  rw [eq21]
  exact (congrArg (· ^ 2) (c.isometry3.dist_eq _ _)).trans_le (imp2 E a hE)

open Classical in
theorem comb_unit_eq_gt_eq_gt_eq (W : ModPSystem p) (n : ℕ) (η : ℝ) (Λ : Finset ℝ) (h0 : 0 < η) (h4 : η < 1 / 4)
    (hl : ∀ l ∈ Λ, 2 ≤ l ∧ 2 * l ≤ p) (hd : ∀ l ∈ Λ, ∀ l' ∈ Λ, l < l' → upperEnd η l ≤ lo η l') (hp : 7 ≤ p) :
    ∃ 𝒥 : CombFintypeImp W n η Λ, (𝒥.FinOmegaImp ∧ NonemptyImpMem 𝒥) ∧ ∀ l : Λ, ∃ S : Struct63 W n l η, ExistsImpGeZero S ∧ ∀ (j : Fin n) E, IsUniform E →
      𝒥.comb (fun _ : Unit => E) (fun q => if q.2 = (l, j) then 1 else 0) = S.fn271 (S.T.G (j + 1) E) := by
  obtain ⟨c⟩ := nonempty_core (ne_zero_and_ne p) W
  obtain ⟨D⟩ := aux457 (W := c.W')
  obtain ⟨S⟩ := aux304 D hp
  have h : ∀ l ∈ Λ, ModP.Struct39 p η l := fun l h => ⟨hp, h0, h4, (hl l h).1, (hl l h).2⟩
  have L : ∀ l : Λ, Zero4 D η l := fun l => (zero_zero (h l l.2)).some
  choose T hT using fun l : Λ => eq353 (h l l.2) (L l) n
  obtain ⟨𝒥, hK, e⟩ := comb_unit_eq_gt h hd T hp ⟨h0, h4⟩
  obtain ⟨c3, hK', e'⟩ := c.finOmega_and_fintype_imp 𝒥 hK
  have ex : NonemptyImpMem 𝒥 := nonemptyImp S ⟨h, hd⟩ L 𝒥 fun l j E hE => by rw [e l j E hE, hT]
  exact ⟨c3, ⟨hK', nonemptyImp2 c ex e'⟩, fun l => ⟨⟨c.W', c.φ, c.dimOf Unit, c.g, c.F, tower2 (T l) (h l l.2)⟩,
    ⟨D, L l, hT l⟩, fun j E hE => (e' _ _).trans (congrArg c.fn271 (e l j E hE))⟩⟩

end Arithmetic2.E.NSIsUniformP
