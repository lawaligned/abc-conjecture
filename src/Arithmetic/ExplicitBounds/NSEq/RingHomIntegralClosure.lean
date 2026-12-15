import Arithmetic.ExplicitBounds.NSEq.MvPolynomialFinAbbrev

section

noncomputable section
namespace ExplicitBounds2.NSEq

private theorem le_mul4 {X : ℕ} (hX : 2 ≤ X) {r : ℝ} (hr : 1 ≤ r) :
    2 ≤ (X : ℝ) * r := by
  have : (2 : ℝ) ≤ X := by exact_mod_cast hX
  nlinarith

private theorem eq_aeval_eq_gt {σ A : Type} [CommRing A] (f : MvPolynomial σ ℤ →+* A)
    (P : MvPolynomial σ ℤ) : f P = MvPolynomial.aeval (fun i => f (MvPolynomial.X i)) P :=
  DFunLike.congr_fun (MvPolynomial.aeval_unique f.toIntAlgHom) P

private theorem norm_aeval_norm_le {ι : Type} (P : MvPolynomial ι ℤ) (z : ι → ℂ) {R : ℝ}
    {a : ℕ} (hR : 1 ≤ R) (hz : ∀ i, ‖z i‖ ≤ R) (hP : P.totalDegree ≤ a) :
    ‖MvPolynomial.aeval z P‖ ≤ (sumMemSupportCoeffNatAbs P : ℝ) * R ^ a := by
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq, sumMemSupportCoeffNatAbs, Nat.cast_sum, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun d hd => ?_)
  rw [norm_mul, norm_prod, eq_intCast, Complex.norm_intCast, Nat.cast_natAbs, Int.cast_abs]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  calc ∏ i ∈ d.support, ‖z i ^ d i‖ = ∏ i ∈ d.support, ‖z i‖ ^ d i := by simp [norm_pow]
    _ ≤ ∏ i ∈ d.support, R ^ d i := by gcongr with i; exact hz i
    _ = R ^ ∑ i ∈ d.support, d i := Finset.prod_pow_eq_pow_sum _ _ _
    _ ≤ R ^ a := pow_le_pow_right₀ hR ((MvPolynomial.le_totalDegree hd).trans hP)

namespace RingHomOneLe
variable {X a b s : ℕ} {y y' : integralClosureMvPolynomialAlgebraicClosure s}

theorem mono (h : RingHomOneLe X a y) (hX : 2 ≤ X) (hab : a ≤ b) : RingHomOneLe X b y := by
  intro χ r hr ht
  exact (h χ r hr ht).trans (pow_le_pow_right₀ (by linarith [le_mul4 hX hr]) hab)

theorem sub6 (h : RingHomOneLe X b y) : RingHomOneLe X b (-y) := by
  intro χ r hr ht
  simpa using h χ r hr ht

theorem add (h : RingHomOneLe X a y) (h' : RingHomOneLe X b y') (hX : 2 ≤ X) : RingHomOneLe X (max a b + 1)
    (y + y') := by
  intro χ r hr ht
  have h2 := le_mul4 hX hr
  have h1 : 1 ≤ (X : ℝ) * r := by linarith
  have e1 := (h χ r hr ht).trans (pow_le_pow_right₀ h1 (le_max_left a b))
  have e2 := (h' χ r hr ht).trans (pow_le_pow_right₀ h1 (le_max_right a b))
  have x2 := mul_le_mul_of_nonneg_left h2 (pow_nonneg (by linarith : (0 : ℝ) ≤ X * r) (max a b))
  rw [map_add, pow_succ]
  linarith [norm_add_le (χ y) (χ y')]

theorem mul (h : RingHomOneLe X a y) (h' : RingHomOneLe X b y') : RingHomOneLe X (a + b) (y * y') := by
  intro χ r hr ht
  rw [map_mul, norm_mul, pow_add]
  exact mul_le_mul (h χ r hr ht) (h' χ r hr ht) (norm_nonneg _)
    (pow_nonneg (mul_nonneg (Nat.cast_nonneg X) (by linarith)) _)

theorem ringHom_algebraMap (hX : 2 ≤ X) {P : mvPolynomialFinAbbrev s} (hP : Pred11 X b P) : RingHomOneLe X b (algebraMapMvPolynomialDef P) := by
  intro χ r hr ht
  rw [show χ (algebraMapMvPolynomialDef P) = _ from eq_aeval_eq_gt (χ.comp algebraMapMvPolynomialDef) P]
  refine (norm_aeval_norm_le P _ hr ht hP.1).trans ?_
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hP.2) (pow_nonneg (by linarith) _)

theorem ringHom_add_mul_aeval (hX : 2 ≤ X) {ι : Type} {P : MvPolynomial ι ℤ} {v : ι → integralClosureMvPolynomialAlgebraicClosure s}
    (hP : Pred11 X a P)
    (fn94 : ∀ i, RingHomOneLe X b (v i)) : RingHomOneLe X (a + a * b) (MvPolynomial.aeval v P) := by
  intro χ r hr ht
  have h1 : 1 ≤ (X : ℝ) * r := by linarith [le_mul4 hX hr]
  have e : χ (MvPolynomial.aeval v P) = MvPolynomial.aeval (fun i => χ (v i)) P := by
    simpa using eq_aeval_eq_gt (χ.comp (MvPolynomial.aeval v).toRingHom) P
  rw [e]
  refine (norm_aeval_norm_le P _ (one_le_pow₀ h1) (fun i => fn94 i χ r hr ht) hP.1).trans ?_
  rw [pow_add, ← pow_mul, mul_comm b a]
  have h6 : (sumMemSupportCoeffNatAbs P : ℝ) ≤ ((X : ℝ) * r) ^ a :=
    (by exact_mod_cast hP.2 : (sumMemSupportCoeffNatAbs P : ℝ) ≤ (X : ℝ) ^ a).trans
      (pow_le_pow_left₀ (Nat.cast_nonneg _) (le_mul_of_one_le_right (Nat.cast_nonneg _) hr) a)
  exact mul_le_mul_of_nonneg_right h6 (pow_nonneg (by linarith) _)

theorem ringHom_integralClosure3 (h : RingHomOneLe X b y) (φ : algebraicClosureFractionRingAbbrev s ≃ₐ[fractionRingMvPolynomialAbbrev s] algebraicClosureFractionRingAbbrev s) (hφ : IsIntegral
    (mvPolynomialFinAbbrev s) (φ y)) :
    RingHomOneLe X b (⟨φ y, hφ⟩ : integralClosureMvPolynomialAlgebraicClosure s) := by
  intro χ r hr ht
  let φ' := (φ : algebraicClosureFractionRingAbbrev s →ₐ[fractionRingMvPolynomialAbbrev s] algebraicClosureFractionRingAbbrev s).restrictScalars (mvPolynomialFinAbbrev s)
  let ψ : integralClosureMvPolynomialAlgebraicClosure s →ₐ[mvPolynomialFinAbbrev s] integralClosureMvPolynomialAlgebraicClosure s :=
    (φ'.comp (integralClosure (mvPolynomialFinAbbrev s) (algebraicClosureFractionRingAbbrev s)).val).codRestrict _ fun w => w.2.map φ'
  refine h (χ.comp (ψ : integralClosureMvPolynomialAlgebraicClosure s →+* integralClosureMvPolynomialAlgebraicClosure s)) r hr fun i => ?_
  change ‖χ (ψ (algebraMapMvPolynomialDef (MvPolynomial.X i)))‖ ≤ r
  rw [ψ.commutes]
  exact ht i

end RingHomOneLe

theorem leImp14 : LeImpRingHomImpLe := by
  intro s X a b y y' hX
  exact ⟨fun h hab => h.mono hX hab, fun h => h.sub6, fun h h' => h.add h' hX, fun h h' => h.mul h',
    fun P hP => RingHomOneLe.ringHom_algebraMap hX hP, fun ι P v hP fn94 => RingHomOneLe.ringHom_add_mul_aeval hX hP fn94,
    fun φ hφ h => h.ringHom_integralClosure3 φ hφ⟩

end ExplicitBounds2.NSEq
