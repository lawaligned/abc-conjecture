import Arithmetic.ExplicitBounds.Curves.PredAndCoeffNeAddMulAndEvalDefAdd
import Arithmetic.ExplicitBounds.Curves.PredAndCoeffNeMulAdd
import Arithmetic.ExplicitBounds.Curves.IsWeightedHomogeneousOneDefMulAnd
import Arithmetic.ExplicitBounds.Curves.DerivativeCoeffEqZero
import Arithmetic.ExplicitBounds.Curves.PderivOneEvalOneEq
import Arithmetic.ExplicitBounds.Curves.IsWeightedHomogeneousEqZeroMulMulPow
import Arithmetic.ExplicitBounds.Curves.MemSpanInclOfDefField
import Arithmetic.ExplicitBounds.Curves.FactPrime3

noncomputable section
namespace ExplicitBounds2.Curves
open Polynomial CoreLib.JetTheory.Jet
open CoreLib.ModP (Fbar)

private theorem wtLE2 {p : ℕ} {K : Type} [CommRing K] {ω : Fin 5 → ℝ} {x y : ℝ} (h : x ≤ y) :
    wtLE p defFieldFact K ω x ≤ wtLE p defFieldFact K ω y :=
  MvPolynomial.restrictSupport_mono K fun _ hu => le_trans hu h

private theorem mul_mulPow_mul_sub {a N : ℕ} (ha : 1 ≤ a) (hN : 2 ≤ N) :
    2 * mulPowDefEqMul a N * (a * N * (N - 1)) + 3 * mulPowMulAdd a N + 2 +
        (mulPowDefEqMul a N * (a * N * (N - 1)) + mulPowMulAdd a N) ≤
      addMulPow a N := by
  obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
  simp only [addMulPow, mulPowMulAdd, mulPowDefEqMul, Nat.add_sub_cancel]
  have h1 : a * (M + 1) ^ 2 ≤ a ^ 2 * (M + 1) ^ 4 := by
    calc a * (M + 1) ^ 2 ≤ (a * (M + 1) ^ 2) * (a * (M + 1) ^ 2) :=
          Nat.le_mul_of_pos_right _ (by positivity)
      _ = a ^ 2 * (M + 1) ^ 4 := by ring
  nlinarith [Nat.mul_le_mul_left a (show M ≤ (M + 1) ^ 2 by nlinarith)]

private theorem renameEq_rename_zero_fin {K : Type} [CommRing K]
    (f : MvPolynomial (Fin 2) K) :
    renameEqGt K (fn146 K (MvPolynomial.rename ![(0 : Fin 3), 2] f)) =
      MvPolynomial.aeval
        ![MvPolynomial.X (isLtDefRenameEq 0 0), MvPolynomial.X (isLtDefRenameEq 2 0)] f := by
  have h : (renameEqGt K).comp ((fn146 K).comp (MvPolynomial.rename ![(0 : Fin 3), 2])) =
      MvPolynomial.aeval
        ![MvPolynomial.X (isLtDefRenameEq 0 0), MvPolynomial.X (isLtDefRenameEq 2 0)] := by
    refine MvPolynomial.algHom_ext fun i => ?_
    fin_cases i <;> simp [renameEqGt, fn146, zeroOneDef]
  exact DFunLike.congr_fun h f

theorem factPrime11 (h : FactPrimeFieldIsAlgClosedCharP) : FactPrimeLtImpMvPolynomial := by
  intro a N p _ hp G m0 ζ α β lam hG hD x2 hΔ hx hm hrel
  have ha : 1 ≤ a := hD.one_le
  have hN : 2 ≤ N := hD.two_le
  have h12 : 12 * a * N ^ 2 < p := by
    refine lt_of_le_of_lt ?_ hp
    simp only [addMulPow, mulPowMulAdd, mulPowDefEqMul]
    nlinarith [Nat.zero_le (a * N ^ 2 * (a * N)), Nat.zero_le (a * (N - 1)),
      Nat.zero_le (a ^ 2 * N ^ 4)]
  set ImpEq := G.map (MvPolynomial.map (field10 (p := p) (K := Fbar p)))
  set Δ := Arithmetic2.D.eq52 ImpEq (derivative ImpEq)
  set ξ := oneCoeffDef ζ
  have hw := isWeightedHomogeneous_oneDef_mul hG
  obtain ⟨C0, x3, hc0, hc1, x4⟩ := isWeightedHomogeneous_oneDef_mul_and (p := p) (K := Fbar p) hw
  have hL : MonicNatExistsLam p (Fbar p) a N G C0 := ⟨hG, ⟨α, β, lam, hD⟩, x2, x3, hc1, x4⟩
  obtain ⟨b, hA⟩ := oneLe_aevalOne_map_field hL
  have h6 : Δ.IsHomogeneous (a * N * (N - 1)) := by
    have := isHomogeneous_mul hD.covec
      (derivative_coeff_isHomogeneous_mul hD.covec)
      (fun _ hi => derivative_coeff_eq_zero hD.covec hi)
    rwa [show N * (a * (N - 1)) = a * N * (N - 1) by ring] at this
  have hW : eval₂MapEqGt p (Fbar p) G 0 = fn146 (Fbar p) (fn53 ImpEq) := by
    rw [eval₂MapEqGt, hc0, map_eq_map4]
  have h8 : MvPolynomial.eval ξ (fn146 (Fbar p) (fn53 ImpEq)) = 0 := by
    rw [← hW]; exact eval_oneCoeff_eval₂MapEqGt_eq G m0 ζ (hrel 0) 0 (by norm_num)
  have x5 := eval_oneCoeff_eval₂MapEqGt_eq G m0 ζ (hrel 0) 1 (by norm_num)
  have hx' : ξ (0, 0) ≠ 0 := hx
  have h9 : MvPolynomial.eval ![ξ (0, 0), ξ (2, 0)] Δ ≠ 0 := hΔ
  obtain ⟨x6, x7, x8, x9, x10⟩ := pderivOne_eval₂MapEqGt_one_eq hL hw hA h6 ξ
  obtain ⟨hat, x11, hg⟩ := x10 h8 hx' h9
  obtain ⟨q, qs, x12, R, R', x13, h10, x14⟩ := pred_and_coeffNe_addMul_and_evalDef_add hA h12 hat x11
    (t1 := MvPolynomial.eval ξ (zeroPowMul p) / ξ (0, 0) ^ (2 * p))
  have c3 : CoeffNeMulSub p a N 0 R R' :=
    ⟨h10.1.mono (by omega), h10.2.mono (by omega)⟩
  obtain ⟨q', x15, x16, x17, hq', x18, x19⟩ := pred_and_coeffNe_mulAdd hA h12 x13 c3
  obtain ⟨x20, x21, x22⟩ :=
    h p (Fbar p) a N G C0 b hL h12 hA q' x15 x16 R R' x17 h10 hq' x18 x19
  have x23 := x22 ξ h8 x5 hx' h9 x14
  have hg0 : pderivOneFin p (Fbar p) (fn146 (Fbar p) (fn53 ImpEq)) ≠ 0 := by
    intro h0; apply hg; rw [h0, map_zero]
  obtain ⟨P, A, x24, x25, x26, h11, x27, x28, x29, x30⟩ :=
    isWeightedHomogeneous_eqZero_mul_mulPow ha (by omega) hg0 x6 x7 x8 x9 x20 h6 x21
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have h14 := renameEq_mem_wtLE_defField_oneAbbrev_div_and ha x26
  rw [Nat.cast_mul, mul_div_cancel_left₀ _ hp0.ne'] at h14
  have h15 : ∀ (e : ℕ) (E : mvPolynomialFinDefEqGtCommRing (Fbar p)), E.IsWeightedHomogeneous (eqZeroOneMulOne a p) e →
      e ≤ p * (mulPowDefEqMul a N * (a * N * (N - 1)) + mulPowMulAdd a N) →
      renameEqGt (Fbar p) E ∈ wtLE p defFieldFact (Fbar p) 1
        ((mulPowDefEqMul a N * (a * N * (N - 1)) + mulPowMulAdd a N : ℕ) : ℝ) := by
    intro e E hE he
    refine wtLE2 ?_ (renameEq_mem_wtLE_defField_oneAbbrev_div_and ha hE).2
    rw [div_le_iff₀ hp0, mul_comm]
    exact_mod_cast he
  have heq := congrArg (renameEqGt (Fbar p)) x27
  simp only [map_mul, map_pow, map_add] at heq
  rw [renameEq_rename_zero_fin, ← hW, renameEq_eval₂MapEqGt_eq_eval₂MapGenPt G m0,
    renameEq_eval₂MapEqGt_eq_eval₂MapGenPt G m0, pow_mul (renameEqGt (Fbar p) (MvPolynomial.X (0, 0))),
    ← inclOf_defField_zero_eq] at heq
  have x31 := mem_span_inclOf_defField hm (eval₂MapGenPt_one_coeff_zero G m0) h6 x2
    h14.2 (h15 _ A x28 (Nat.sub_le _ _)) (h15 _ x24 x29 (Nat.sub_le _ _))
    (h15 _ x25 x30 (Nat.sub_le _ _)) heq (k := addMulPow a N)
    (by unfold addMulPow; omega) (mul_mulPow_mul_sub ha hN)
  refine ⟨renameEqGt (Fbar p) P, wtLE2 ?_ h14.2, h14.1, x31, ?_⟩
  · exact_mod_cast (by unfold addMulPow; omega : mulPowMulAdd a N ≤ _)
  · rw [defField_renameEq_eq_eval, h11 _ h8]
    exact mul_ne_zero (pow_ne_zero _ hg) (pow_ne_zero _ x23)

end ExplicitBounds2.Curves
