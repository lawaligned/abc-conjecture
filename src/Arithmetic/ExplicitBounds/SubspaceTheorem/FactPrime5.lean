import Arithmetic.ExplicitBounds.SubspaceTheorem.SumMapRingHomAlgFin
import Arithmetic.ExplicitBounds.SubspaceTheorem.TruncateAddOneMapFinEqGt
import Arithmetic.CoreLib.JetTheory.TruncateDepMapDep
import Arithmetic.CoreLib.JetTheory.TheoremVarTDep
import Support.NSAux.Eq.TeichmullerMulCoeffEqPowMulCoeff
section

noncomputable section
namespace ExplicitBounds2.SubspaceTheorem2
open CoreLib.JetTheory.Jet MvPolynomial

def weightVarTEqGtOne (p : ℕ) {ι : Type} {dep : ι → ℕ} (s : ι → ℕ) (a : Mon dep) : ℕ :=
  Finsupp.weight (fun v : VarT dep => s v.1.1 * p ^ v.1.2) a

abbrev PolynomialAlgFin (K : Type) [Field K] (m N : ℕ) : Type := Polynomial (Alg K fun _ : Fin N => m + 1)

abbrev AlgPolynomialAlgFin (K : Type) [Field K] (m N : ℕ) : Type := Alg (PolynomialAlgFin K m N) fun _ : Fin N => m + 1

section
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K]

def teichmullerPowSingle (m N : ℕ) (j : Fin N) : WittPt p (Fin N) (PolynomialAlgFin K m N) := fun l =>
  WittVector.teichmuller p (Polynomial.X : PolynomialAlgFin K m N) ^ (Pi.single j 1 : Fin N → ℕ) l *
    WittPt.map ((Polynomial.CAlgHom : (Alg K fun _ : Fin N => m + 1) →ₐ[K] PolynomialAlgFin K m N) :
      (Alg K fun _ : Fin N => m + 1) →+* PolynomialAlgFin K m N) (genPt p (fun _ : Fin N => m + 1) K) l

theorem eq_gt_teichmuller_pow {ι : Type} {dep : ι → ℕ} {B : Type} [CommRing B] [Algebra
    K B]
    (τ : B) (s : ι → ℕ) (V : WittPt p ι B) (a : Mon dep) :
    ev K dep (fun l => WittVector.teichmuller p τ ^ s l * V l) (monomial a 1) =
      τ ^ weightVarTEqGtOne p s a * ev K dep V (monomial a 1) := by
  induction a using Finsupp.induction_linear with
  | zero => simp [weightVarTEqGtOne]
  | add a b ha hb =>
    have h : (monomial (a + b) 1 : Alg K dep) = monomial a 1 * monomial b 1 := by
        rw [monomial_mul_monomial, one_mul]
    have hw : weightVarTEqGtOne p s (a + b) = weightVarTEqGtOne p s a + weightVarTEqGtOne p s b := map_add _ _ _
    rw [h, map_mul, map_mul, ha, hb, hw, pow_add]
    ring
  | single v k =>
    rw [← X_pow_eq_monomial]
    simp only [map_pow, eq_one_coeff_one]
    rw [show WittVector.teichmuller p τ ^ s v.1.1 = WittVector.teichmuller p (τ ^ s v.1.1) from
      (map_pow _ _ _).symm, NSAux32.teichmuller_mul_coeff_eq_pow_mul_coeff]
    simp only [weightVarTEqGtOne, Finsupp.weight_single, smul_eq_mul]
    ring

omit [Fact p.Prime] in
theorem genPt_monomial_one_eq_monomial_one {ι : Type} {dep : ι → ℕ} {B : Type} [CommRing B] [Algebra K B] (a : Mon
    dep) :
    ev K dep (genPt p dep B) (monomial a 1 : Alg K dep) = monomial a 1 := by
  induction a using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb =>
    have hK : (monomial (a + b) 1 : Alg K dep) = monomial a 1 * monomial b 1 := by
        rw [monomial_mul_monomial, one_mul]
    have h : (monomial (a + b) 1 : Alg B dep) = monomial a 1 * monomial b 1 := by
        rw [monomial_mul_monomial, one_mul]
    rw [hK, h, map_mul, ha, hb]
  | single v k =>
    rw [← X_pow_eq_monomial, ← X_pow_eq_monomial, map_pow, eq_one_coeff_one, NSEq13.genPt_one_coeff_one_eq]

theorem weightVar_eq_wdeg_eq {ι : Type} {m : ℕ} (s : ι → ℕ) (a : Mon fun _ : ι => m + 1) :
    (weightVarTEqGtOne p s a : ℝ) = wdeg p (fun l => (s l : ℝ)) a * (p : ℝ) ^ m := by
  have hp : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  induction a using Finsupp.induction_linear with
  | zero => simp [weightVarTEqGtOne, wdeg]
  | add a b ha hb =>
    have h1 : weightVarTEqGtOne p s (a + b) = weightVarTEqGtOne p s a + weightVarTEqGtOne p s b := map_add _ _ _
    have h2 : wdeg p (fun l => (s l : ℝ)) (a + b) = wdeg p (fun l => (s l : ℝ)) a + wdeg p (fun l =>
        (s l : ℝ)) b :=
      map_add _ _ _
    rw [h1, h2, Nat.cast_add, ha, hb]
    ring
  | single v k =>
    simp only [weightVarTEqGtOne, wdeg, Finsupp.weight_single, smul_eq_mul, nsmul_eq_mul, varWt]
    push_cast
    field_simp
    ring

theorem teichmullerPow_eq_monomial_eq {m N : ℕ} (j : Fin N) (b : Mon fun _ : Fin N => m + 1) (r : K) :
    ev K _ (teichmullerPowSingle (p := p) (K := K) m N j) (monomial b r) =
      Polynomial.C (monomial b r) * Polynomial.X ^ weightVarTEqGtOne p (Pi.single j 1 : Fin N →
          ℕ) b := by
  have h1 : (monomial b r : Alg K fun _ : Fin N => m + 1) = C r * monomial b 1 := by
      rw [C_mul_monomial, mul_one]
  have h2 : ev K _ (teichmullerPowSingle (p := p) (K := K) m N j) (monomial b 1) =
      Polynomial.X ^ weightVarTEqGtOne p (Pi.single j 1 : Fin N → ℕ) b *
        ev K _ (WittPt.map ((Polynomial.CAlgHom : (Alg K fun _ : Fin N => m + 1) →ₐ[K] PolynomialAlgFin K m N) :
          (Alg K fun _ : Fin N => m + 1) →+* PolynomialAlgFin K m N) (genPt p (fun _ : Fin N => m + 1)
              K)) (monomial b 1) :=
    eq_gt_teichmuller_pow _ _ _ _
  have h3 : ev K _ (teichmullerPowSingle (p := p) (K := K) m N j) (C r) = algebraMap K (PolynomialAlgFin K m N) r :=
    (ev K (fun _ : Fin N => m + 1) _).commutes r
  rw [h1, map_mul, h2, h3, ← eq_map_ringHom, genPt_eq, Polynomial.algebraMap_apply,
      MvPolynomial.algebraMap_eq,
    Polynomial.CAlgHom_apply, Polynomial.C_mul]
  ring

theorem coeff_teichmullerPow_eq_weightVar {m N : ℕ} (j : Fin N) (R : Alg K fun _ : Fin N => m + 1)
    (a : Mon fun _ : Fin N => m + 1) :
    (Polynomial.coeff (ev K _ (teichmullerPowSingle (p := p) (K := K) m N j) R)
      (weightVarTEqGtOne p (Pi.single j 1 : Fin N → ℕ) a)).coeff a = R.coeff a := by
  conv_lhs => rw [R.as_sum]
  rw [map_sum, Polynomial.finsetSum_coeff, coeff_sum]
  simp only [teichmullerPow_eq_monomial_eq, Polynomial.coeff_C_mul_X_pow]
  rw [Finset.sum_eq_single a]
  · simp [coeff_monomial]
  · intro b _ hba
    split_ifs <;> simp [coeff_monomial, hba]
  · intro ha
    simp [notMem_support_iff.1 ha]

end

theorem factPrime32 : FactPrimeField22 := by
  intro p _ K _ _ N m fn221 P δ c x2 hP I hI j
  have hp : (0 : ℝ) < (p : ℝ) ^ m := pow_pos (by exact_mod_cast (Fact.out : p.Prime).pos) m
  have hsj : (fun l => ((Pi.single j 1 : Fin N → ℕ) l : ℝ)) = indWt {j} := by
    funext l
    simp only [indWt, Finset.mem_singleton, Pi.single_apply]
    split_ifs <;> simp
  have h1f : (fun _ : Fin N => ((1 : ℕ) : ℝ)) = 1 := by
    funext l
    simp
  set k := ⌈δ * (p : ℝ) ^ m⌉₊ with hk
  set ι₂ : PolynomialAlgFin K m N →ₐ[K] AlgPolynomialAlgFin K m N := IsScalarTower.toAlgHom K _ _ with hι₂
  have h6 : ∀ b, ι₂ b = C b := fun b => rfl
  set x3 : AlgPolynomialAlgFin K m N := C Polynomial.X with h8
  set τ : WittVector p (AlgPolynomialAlgFin K m N) := WittVector.teichmuller p x3 with hτ
  set x4 : WittPt p (Fin N) (AlgPolynomialAlgFin K m N) :=
    WittPt.map (ι₂ : PolynomialAlgFin K m N →+* AlgPolynomialAlgFin K m N) (teichmullerPowSingle (p := p) (K := K) m N
        j) with hxE
  set centralizerRangeEq : Matrix (Fin N) (Fin N) (WittVector p (AlgPolynomialAlgFin K m N)) :=
    fn221.map (WittVector.map (algebraMap K (AlgPolynomialAlgFin K m N))) with h9
  set ε : WittPt p (Fin N) (AlgPolynomialAlgFin K m N) := genPt p (fun _ : Fin N => m + 1) (PolynomialAlgFin K m N) with hε
  set ε' : Fin N → WittVector p (AlgPolynomialAlgFin K m N) := Matrix.mulVec centralizerRangeEq⁻¹ ε with hε'
  set η : WittPt p (Fin N) (AlgPolynomialAlgFin K m N) := fun l => τ * ε l with hη
  set h10 : WittPt p (Fin N) (AlgPolynomialAlgFin K m N) :=
    WittPt.map (ev K (fun _ : Fin N => m + 1) x4 : (Alg K fun _ : Fin N => m + 1) →+* AlgPolynomialAlgFin K m N)
      (sumMapRingHomAlgFin p K m N fn221) with h11
  set V : WittPt p (Fin N) (AlgPolynomialAlgFin K m N) := fun l =>
    WittVector.map (ι₂ : PolynomialAlgFin K m N →+* AlgPolynomialAlgFin K m N)
        (WittPt.map ((Polynomial.CAlgHom : (Alg K fun _ : Fin N => m + 1) →ₐ[K] PolynomialAlgFin K m N) :
          (Alg K fun _ : Fin N => m + 1) →+* PolynomialAlgFin K m N) (genPt p (fun _ : Fin N => m + 1) K) l) +
      (if l = j then 1 else τ) * ε' l with hV
  set W : WittPt p (Fin N) (AlgPolynomialAlgFin K m N) := fun l => τ ^ (Pi.single j 1 : Fin N →
      ℕ) l * V l with hW
  have hWx : ∀ l, W l = x4 l + τ * ε' l := by
    intro l
    simp only [hW, hV, hxE, WittPt.map, teichmullerPowSingle, map_mul, map_pow, WittVector.map_teichmuller,
      RingHom.coe_coe, h6, Pi.single_apply]
    split_ifs <;> ring
  have hunit : IsUnit centralizerRangeEq.det := by
    have h : centralizerRangeEq.det = WittVector.map (algebraMap K (AlgPolynomialAlgFin K m
        N)) fn221.det := (RingHom.map_det _ fn221).symm
    rw [h]
    exact (WittVector.isUnit_of_coeff_zero_ne_zero _ x2).map _
  have hinv : ∀ i, ∑ j', centralizerRangeEq i j' * ε' j' = ε i := by
    intro i
    have h : Matrix.mulVec centralizerRangeEq ε' = ε := by
      rw [hε', Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hunit, Matrix.one_mulVec]
    exact congrFun h i
  have h14 : ∀ i, WittVector.truncate (m + 1)
      (WittPt.map (ev K (fun _ : Fin N => m + 1) W : (Alg K fun _ : Fin N => m + 1) →+* AlgPolynomialAlgFin K m N)
        (sumMapRingHomAlgFin p K m N fn221) i) = WittVector.truncate (m + 1) ((h10 + η) i) := by
    intro i
    rw [Pi.add_apply, map_add, h11, truncate_add_one_map_fin_eq_gt, truncate_add_one_map_fin_eq_gt, ← map_add]
    congr 1
    simp only [hWx, mul_add, Finset.sum_add_distrib]
    congr 1
    rw [hη]
    beta_reduce
    rw [← hinv i, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j' _ => ?_
    rw [h9, Matrix.map_apply]
    ring
  have hG : ev K _ W (ev K _ (sumMapRingHomAlgFin p K m N fn221) P) = ev K (fun _ : Fin N => m + 1) (h10 +
      η) P := by
    rw [eq_map_ringHom]
    exact DFunLike.congr_fun (eq152 h14) P
  have h15 : ev K _ W (ev K _ (sumMapRingHomAlgFin p K m N fn221) P) ∈ Ideal.span {x3 ^ k} := by
    set Q := ev K (fun _ : Fin N => m + 1) (sumMapRingHomAlgFin p K m N fn221) P with hQ
    rw [Q.as_sum, map_sum]
    refine Ideal.sum_mem _ fun a ha => ?_
    have hka : k ≤ weightVarTEqGtOne p (Pi.single j 1 : Fin N → ℕ) a := by
      have h1 : δ ≤ wdeg p (indWt {j}) a := by
        have h := hP j
        rw [wtGE, mem_restrictSupport_iff] at h
        exact h (Finset.mem_coe.2 ha)
      have h2 := weightVar_eq_wdeg_eq (p := p) (Pi.single j 1 : Fin N → ℕ) a
      rw [hsj] at h2
      exact Nat.ceil_le.2 (by rw [h2]; exact mul_le_mul_of_nonneg_right h1 hp.le)
    have h16 : ev K _ W (monomial a 1) = x3 ^ weightVarTEqGtOne p (Pi.single j 1 : Fin N →
        ℕ) a * ev K _ V (monomial a 1) :=
      eq_gt_teichmuller_pow x3 _ V a
    rw [show (monomial a (Q.coeff a) : Alg K fun _ : Fin N => m + 1) = C (Q.coeff a) * monomial a 1 by
      rw [C_mul_monomial, mul_one], map_mul, h16, ← Nat.add_sub_cancel' hka, pow_add]
    exact Ideal.mul_mem_left _ _ (Ideal.mul_mem_right _ _ (Ideal.mul_mem_right _ _
        (Ideal.mem_span_singleton_self _)))
  have arg18 : ∀ J, ev K (fun _ : Fin N => m + 1) h10 (D p K J P) * ev K _ η (monomial J 1) =
      monomial J (ev K _ (teichmullerPowSingle (p := p) (K := K) m N j) (ev K _ (sumMapRingHomAlgFin p K m N fn221) (D p
          K J P)) *
        Polynomial.X ^ weightVarTEqGtOne p (fun _ : Fin N => 1) J) := by
    intro J
    have h17 : ev K _ η (monomial J 1) = x3 ^ weightVarTEqGtOne p (fun _ : Fin N =>
        1) J * ev K _ ε (monomial J 1) := by
      have h := eq_gt_teichmuller_pow (p := p) (K := K) x3 (fun _ : Fin N => 1) ε J
      simpa only [pow_one] using h
    rw [h11, ← eq_map_ringHom, hxE, ← eq_map_ringHom, h17, hε, genPt_monomial_one_eq_monomial_one, h6, h8, ← C_pow, ← mul_assoc, ←
        C_mul,
      C_mul_monomial, mul_one]
  have h18 : (ev K (fun _ : Fin N => m + 1) (h10 + η) P).coeff I =
      ev K _ (teichmullerPowSingle (p := p) (K := K) m N j) (ev K _ (sumMapRingHomAlgFin p K m N fn221) (D p K I P)) *
        Polynomial.X ^ weightVarTEqGtOne p (fun _ : Fin N => 1) I := by
    rw [mul_mul h10 η P (Finset.subset_insert I _), coeff_sum]
    simp only [arg18, coeff_monomial, Finset.sum_ite_eq', Finset.mem_insert_self, ite_true]
  obtain ⟨G, h19⟩ := Ideal.mem_span_singleton.1 (hG ▸ h15)
  have h20 : ev K _ (teichmullerPowSingle (p := p) (K := K) m N j) (ev K _ (sumMapRingHomAlgFin p K m N fn221) (D p K
      I P)) *
      Polynomial.X ^ weightVarTEqGtOne p (fun _ : Fin N => 1) I = Polynomial.X ^ k * G.coeff I := by
    rw [← h18, h19, h8, ← C_pow, coeff_C_mul]
  rw [wtGE, mem_restrictSupport_iff]
  intro a ha
  have ha' : (ev K _ (sumMapRingHomAlgFin p K m N fn221) (D p K I P)).coeff a ≠ 0 := mem_support_iff.1
      (Finset.mem_coe.1 ha)
  have h22 : k ≤ weightVarTEqGtOne p (Pi.single j 1 : Fin N → ℕ) a + weightVarTEqGtOne p (fun _ : Fin N =>
      1) I := by
    by_contra hlt
    have h := congrArg (fun f => Polynomial.coeff f
      (weightVarTEqGtOne p (Pi.single j 1 : Fin N → ℕ) a + weightVarTEqGtOne p (fun _ : Fin N => 1) I)) h20
    simp only at h
    rw [Polynomial.coeff_mul_X_pow, mul_comm (Polynomial.X ^ k), Polynomial.coeff_mul_X_pow',
      if_neg hlt] at h
    apply ha'
    rw [← coeff_teichmullerPow_eq_weightVar (p := p) j, h]
    simp
  have h3 := weightVar_eq_wdeg_eq (p := p) (Pi.single j 1 : Fin N → ℕ) a
  have h4 := weightVar_eq_wdeg_eq (p := p) (fun _ : Fin N => 1) I
  rw [hsj] at h3
  rw [h1f] at h4
  have h5 : δ * (p : ℝ) ^ m ≤ k := Nat.le_ceil _
  have h24 : (k : ℝ) ≤ (wdeg p (indWt {j}) a + wdeg p 1 I) * (p : ℝ) ^ m := by
    have h := (Nat.cast_le (α := ℝ)).2 h22
    rw [Nat.cast_add, h3, h4] at h
    linarith
  have h7 : δ ≤ wdeg p (indWt {j}) a + wdeg p 1 I := le_of_mul_le_mul_right (h5.trans h24) hp
  change δ - c ≤ wdeg p (indWt {j}) a
  linarith

end ExplicitBounds2.SubspaceTheorem2
