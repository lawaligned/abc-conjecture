module
public import Arithmetic.CoreLib.JetTheory.EqGtAddZModPow
public import Arithmetic.CoreLib.JetTheory.BigSumRangeEq
import Arithmetic.CoreLib.JetTheory.NrmZeroZeroFbarEqZeroSpanAbsZeroSpan
import Arithmetic.CoreLib.JetTheory.ZeroZeroFbarEqZeroEq
import Arithmetic.CoreLib.MetricCone.BigSumUnivEqZero

@[expose] public section
open scoped NNReal BigOperators
noncomputable section
namespace CoreLib.JetTheory
open MetricCone ModP
variable {p m : ℕ} [Fact p.Prime]

theorem MassTotalOfEq.nrm_nrm {M : FinSystem.{0} (Fbar p)} {κ : ℝ} {ζ : Struct50 p m → M.F} (h : MassTotalOfEq m κ ζ) (g : fn85 p m) :
    nrm (zero7 p (zeroFbarOnePoint p) (eqZeroFbar (ζ (.span _ {ModP.absEqGt g 0})) (ζ (spanAbsEqZero g 1)) (ζ (.span _ {ModP.absEqGt g 1})))) ^ 2 ≤
      (8 * m + 5) * κ ∧
    nrm (zero7 p (zeroFbarOnePoint p) (eqZeroFbar (ζ (spanAbsEqZero g 0)) (ζ (.span _ {ModP.absEqGt g 0 + ModP.absEqGt g 1})) (ζ (.span _ {ModP.absEqGt g 1})))) ^ 2 ≤
      (8 * m + 5) * κ ∧
    ∀ s, nrm (ζ (.span _ {ModP.absEqGt g 0, ModP.absEqGt g 1}) ⊞₂ ζ (spanAbsEqZero g s)) ^ 2 = (8 * m + 5) * κ :=
  ⟨NSAddEq2.nrm_zero_zeroFbar_eqZero_span_absEq_zero g h, NSAddEq2.nrm_zero_zeroFbar_eqZero_spanAbs_zero_span g h, NSAddEq2.nrm_aux_spanAbs_pow g h⟩

variable {W : ModPSystem p} {D : ImpGeZeroImpOmega W} [W.IsDense] (S : ImpImp4 D) {U : Set ℝ} (hU : IsOpen U) (hI : U ⊆ iooDivDef p)
include hU hI

theorem ImpImp4.aux392 {X Y : Omega → ZMod (p ^ (m + 1))} (hE : IsUniform (paired X Y)) (s : ZMod p) :
    let x := S.G (fn231 U) (m + 1) (m + 1)
    let y := S.G (fn231 U) (m + 1) m
    let h := zero7 p (zeroFbarOnePoint p) (eqZeroEqGt x y X Y)
    let h' := zero7 p (zeroFbarOnePoint p) (eqGtAddDefEqGt x y X Y)
    ∀ ξ, ξ = h ∨ ξ = h' ∨ ξ = Convexity.mid h h' →
      (8 * m + 5) * integralMulRestrictIco p (fn231 U) (fn231 U) ≤ inner_ (ProjLine.DefEqEq.eq20 ξ (ptEmb p s)) (eqGtAddZModPow x y X Y s) := by
  intro x y h h' ξ hξ
  refine NSAddEq2.mul_add_mul_integralMul hE S s hU hI fun η l par sub => ?_
  obtain ⟨first, second⟩ := NSAddEq2.nrm_zero_zeroFbar_eqZero_pow_le_inner_ S hE ((admissibleWt_windowInd3 (sub.trans hI)).smul _) (admissibleWt6 hU.measurableSet hI)
    (NSAddEq2.le238 sub)
  rw [← (NSAddEq2.zero_zeroFbar_eqZero_eq hE S par (sub.trans hI)).1] at second
  rcases hξ with rfl | rfl | rfl
  exacts [first, second, NSAddEq2.le_inner__mid first second]

omit hU hI in
private theorem ImpImp4.existsFin_span_eq_add {γ : ℝ → ℝ≥0} (hγ : AdmissibleWtAndNot_mem p γ) (lam : ℝ≥0) (ι : ℕ ↪ ℕ) {a : VecPow p m} (ha : ExistsAbsEqZero a) :
    S.existsFinExistsLe γ lam ι (.span _ {a}) = S.G γ (m + 1) (m + 1) (linFormDefOneDef ι a) := by
  rw [← addMul_add_one_eq, S.existsFin_lam_eq_existsFin2 (addMul4 _ _), S.existsFin_addMul_eq_add hγ ha le_rfl]

omit hU hI in
private theorem ImpImp4.existsFin_add_one_eq {γ : ℝ → ℝ≥0} (hγ : AdmissibleWtAndNot_mem p γ) (lam : ℝ≥0) (ι : ℕ ↪ ℕ) (g : fn85 p m) {j : ℕ}
    (hj : j ≤ m + 1) : S.existsFinExistsLe γ lam ι (fn264 g ![m + 1, j]) =
      S.G γ (m + 1) (m + 1) (linFormDefOneDef ι (ModP.absEqGt g 0)) ⊞₂ S.G γ (m + 1) j (linFormDefOneDef ι (ModP.absEqGt g 1)) := by
  rw [S.existsFin_lam_eq_existsFin2 (aux318 _ _), S.existsFin_eq_bigSum hγ (Fin.forall_fin_two.2 ⟨le_rfl, hj⟩), ImpImp4.bigSumUnivFin, bigSum_univ_eq_zero]
  rfl

omit hU hI in
private theorem ImpImp4.existsFin_spanAbs_eq_add {γ : ℝ → ℝ≥0} (hγ : AdmissibleWtAndNot_mem p γ) (lam : ℝ≥0) (ι : ℕ ↪ ℕ) (g : fn85 p m)
    (s : ZMod (p ^ (m + 1))) :
    S.existsFinExistsLe γ lam ι (spanAbsEqZero g s) = S.G γ (m + 1) (m + 1) (fun ω => linFormDefOneDef ι (ModP.absEqGt g 0) ω + s * linFormDefOneDef ι (ModP.absEqGt g 1) ω) ⊞₂
      S.G γ (m + 1) m (linFormDefOneDef ι (ModP.absEqGt g 1)) ∧
    S.existsFinExistsLe γ lam ι (.span _ {ModP.absEqGt g 0 + s • ModP.absEqGt g 1}) =
      S.G γ (m + 1) (m + 1) fun ω => linFormDefOneDef ι (ModP.absEqGt g 0) ω + s * linFormDefOneDef ι (ModP.absEqGt g 1) ω := by
  obtain ⟨g', e₀, e, diag⟩ := absEq_zero_eq_absEq g s
  have form : linFormDefOneDef ι (ModP.absEqGt g 0 + s • ModP.absEqGt g 1) = fun ω => linFormDefOneDef ι (ModP.absEqGt g 0) ω + s * linFormDefOneDef ι (ModP.absEqGt g 1) ω := by
    rw [linFormDefOneDef, linForm_add_eq_linForm_add_linForm, linForm_smul_eq_gt]
  exact ⟨by rw [diag, S.existsFin_add_one_eq hγ lam ι g' m.le_succ, e₀, e 1 one_ne_zero, form],
    by rw [S.existsFin_span_eq_add hγ lam ι ⟨g', e₀⟩, form]⟩

theorem ImpImp4.eqEq16 {lam : ℝ≥0} {ι : ℕ ↪ ℕ} (ok : IsValid p (fn231 U) lam) (g : fn85 p m) :
    let ζ := S.existsFinExistsLe (m := m) (fn231 U) lam ι
    zero7 p (zeroFbarOnePoint p) (eqZeroFbar (ζ (.span _ {ModP.absEqGt g 0})) (ζ (spanAbsEqZero g 1)) (ζ (.span _ {ModP.absEqGt g 1}))) =
      zero7 p (zeroFbarOnePoint p) (eqZeroFbar (ζ (spanAbsEqZero g 0)) (ζ (.span _ {ModP.absEqGt g 0 + ModP.absEqGt g 1})) (ζ (.span _ {ModP.absEqGt g 1}))) ∧
    ∀ s : ZMod p,
      frobLimit p (zeroFbarOnePoint p) (eqZeroFbar (ζ (.span _ {ModP.absEqGt g 0})) (ζ (spanAbsEqZero g 1)) (ζ (.span _ {ModP.absEqGt g 1}))) (ptEmb p s) =
        ζ (.span _ {ModP.absEqGt g 0, ModP.absEqGt g 1}) ⊞₂ ζ (spanAbsEqZero g s.val) := by
  intro ζ
  obtain ⟨first, second, norm⟩ := (S.massTotal_integralMul_existsFin_lam (m := m) (ι := ι) ok).nrm_nrm g
  have hE : IsUniform (paired (linFormDefOneDef ι (ModP.absEqGt g 0)) (linFormDefOneDef ι (ModP.absEqGt g 1))) :=
    (isUniform_eq_gt_linForm3 g 2).comp (cardDiv (finTwoArrowEquiv _))
  have test := S.aux392 hU hI hE
  have one := S.existsFin_spanAbs_eq_add ok.pf lam ι g 1
  have zero := (S.existsFin_spanAbs_eq_add ok.pf lam ι g 0).1
  simp only [one_mul, one_smul] at one
  simp only [zero_mul, add_zero] at zero
  have eA : eqZeroFbar (ζ (.span _ {ModP.absEqGt g 0})) (ζ (spanAbsEqZero g 1)) (ζ (.span _ {ModP.absEqGt g 1})) =
      NSAddEq2.eqZeroAddOne S (fn231 U) (linFormDefOneDef ι (ModP.absEqGt g 0)) (linFormDefOneDef ι (ModP.absEqGt g 1)) := by
    simp only [ζ, S.existsFin_span_eq_add ok.pf lam ι (existsAbs_absEq g _), one.1, NSAddEq2.eqZeroAddOne, eqZeroEqGt]
  have eB : eqZeroFbar (ζ (spanAbsEqZero g 0)) (ζ (.span _ {ModP.absEqGt g 0 + ModP.absEqGt g 1})) (ζ (.span _ {ModP.absEqGt g 1})) =
      NSAddEq2.one9 S (fn231 U) (linFormDefOneDef ι (ModP.absEqGt g 0)) (linFormDefOneDef ι (ModP.absEqGt g 1)) := by
    simp only [ζ, S.existsFin_span_eq_add ok.pf lam ι (existsAbs_absEq g _), one.2, zero, NSAddEq2.one9, eqGtAddDefEqGt]
  have h6 : ∀ s : ZMod p, ζ (.span _ {ModP.absEqGt g 0, ModP.absEqGt g 1}) ⊞₂ ζ (spanAbsEqZero g s.val) =
      NSAddEq2.eqGtAddOne S (fn231 U) (linFormDefOneDef ι (ModP.absEqGt g 0)) (linFormDefOneDef ι (ModP.absEqGt g 1)) s := fun s => by
    simp only [ζ, span_absEq_zero_absEq, S.existsFin_add_one_eq ok.pf lam ι g le_rfl, (S.existsFin_spanAbs_eq_add ok.pf lam ι g _).1, NSAddEq2.eqGtAddOne, eqGtAddZModPow]
  rw [eA] at first ⊢
  rw [eB] at second ⊢
  have fib : ∀ {ξ : CurveReduction p W.M} (s : ZMod p), nrm ξ ^ 2 ≤ (8 * m + 5) * integralMulRestrictIco p (fn231 U) (fn231 U) →
      (8 * m + 5) * integralMulRestrictIco p (fn231 U) (fn231 U) ≤
        inner_ (ξ.eq20 (ptEmb p s)) (NSAddEq2.eqGtAddOne S (fn231 U) (linFormDefOneDef ι (ModP.absEqGt g 0)) (linFormDefOneDef ι (ModP.absEqGt g 1)) s) →
      ξ.eq20 (ptEmb p s) = NSAddEq2.eqGtAddOne S (fn231 U) (linFormDefOneDef ι (ModP.absEqGt g 0)) (linFormDefOneDef ι (ModP.absEqGt g 1)) s := fun s short le =>
    NSAddEq2.eq244 (by rwa [ProjLine.DefEqEq.nrm_eq_nrm14, NSAddEq2.nrm_eqGt_pow_eq S hE ok.pf]) (by rwa [NSAddEq2.nrm_eqGt_pow_eq S hE ok.pf])
  refine ⟨NSAddEq2.eq284 first second ?_, fun s => ?_⟩
  · rw [← ProjLine.DefEqEq.nrm_eq_nrm14 _ (ptEmb p (0 : ZMod p)),
      fib 0 (NSAddEq2.nrm_mid_pow_le first second) (test 0 _ (.inr (.inr rfl))), NSAddEq2.nrm_eqGt_pow_eq S hE ok.pf]
  · rw [h6, ← zero_eq_frobLimit, fib s first (test s _ (.inl rfl))]

end CoreLib.JetTheory
