import Arithmetic.ExplicitBounds.Curves.MapAlgebraMapAbbrev

noncomputable section

namespace ExplicitBounds2.Curves

open Polynomial CoreLib Arithmetic2 Arithmetic2.D

section
variable {K : Type} [Field K]

def aevalMulZeroSubMul (m j : K) : mvPolynomialFinSection K →ₐ[K] mvPolynomialFinSection K :=
  MvPolynomial.aeval ![MvPolynomial.C m * (MvPolynomial.X 0 - MvPolynomial.C j * MvPolynomial.X 1),
    MvPolynomial.C m * MvPolynomial.X 1]

def aevalInvMul (m j : K) : mvPolynomialFinSection K →ₐ[K] mvPolynomialFinSection K :=
  MvPolynomial.aeval
    ![MvPolynomial.C m⁻¹ * (MvPolynomial.X 0 + MvPolynomial.C j * MvPolynomial.X 1),
      MvPolynomial.C m⁻¹ * MvPolynomial.X 1]

@[simp] theorem aevalMul_zero_eq_mul (m j : K) :
    aevalMulZeroSubMul m j (MvPolynomial.X 0) =
      MvPolynomial.C m * (MvPolynomial.X 0 - MvPolynomial.C j * MvPolynomial.X 1) := by
  simp [aevalMulZeroSubMul]

@[simp] theorem aevalMul_one_eq_mul (m j : K) :
    aevalMulZeroSubMul m j (MvPolynomial.X 1) = MvPolynomial.C m * MvPolynomial.X 1 := by
  simp [aevalMulZeroSubMul]

@[simp] theorem aevalMul_eq (m j c : K) :
    aevalMulZeroSubMul m j (MvPolynomial.C c) = MvPolynomial.C c := by
  simp [aevalMulZeroSubMul]

def ofAlgHomAevalMulAevalInv {m : K} (hm : m ≠ 0) (j : K) : mvPolynomialFinSection K ≃ₐ[K] mvPolynomialFinSection K :=
  AlgEquiv.ofAlgHom (aevalMulZeroSubMul m j) (aevalInvMul m j)
    (by
      have h : MvPolynomial.C m * MvPolynomial.C m⁻¹ = (1 : mvPolynomialFinSection K) := by
        rw [← map_mul, mul_inv_cancel₀ hm, map_one]
      apply MvPolynomial.algHom_ext
      intro i
      fin_cases i
      · simp only [aevalInvMul, AlgHom.coe_comp, Function.comp_apply, MvPolynomial.aeval_X,
          AlgHom.coe_id, id_eq]
        simp only [Fin.zero_eta, Matrix.cons_val_zero, map_mul, map_add, aevalMul_eq,
          aevalMul_zero_eq_mul, aevalMul_one_eq_mul]
        linear_combination (MvPolynomial.X 0 : mvPolynomialFinSection K) * h
      · simp only [aevalInvMul, AlgHom.coe_comp, Function.comp_apply, MvPolynomial.aeval_X,
          AlgHom.coe_id, id_eq]
        simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero, map_mul, aevalMul_eq,
          aevalMul_one_eq_mul]
        linear_combination (MvPolynomial.X 1 : mvPolynomialFinSection K) * h)
    (by
      have h : MvPolynomial.C m⁻¹ * MvPolynomial.C m = (1 : mvPolynomialFinSection K) := by
        rw [← map_mul, inv_mul_cancel₀ hm, map_one]
      apply MvPolynomial.algHom_ext
      intro i
      fin_cases i
      · simp only [AlgHom.coe_comp, Function.comp_apply, Fin.zero_eta, aevalMul_zero_eq_mul,
          AlgHom.coe_id, id_eq]
        simp only [aevalInvMul, map_mul, map_sub, MvPolynomial.aeval_C, MvPolynomial.aeval_X,
          MvPolynomial.algebraMap_eq, Matrix.cons_val_zero, Matrix.cons_val_one]
        linear_combination (MvPolynomial.X 0 : mvPolynomialFinSection K) * h
      · simp only [AlgHom.coe_comp, Function.comp_apply, Fin.mk_one, aevalMul_one_eq_mul,
          AlgHom.coe_id, id_eq]
        simp only [aevalInvMul, map_mul, MvPolynomial.aeval_C, MvPolynomial.aeval_X,
          MvPolynomial.algebraMap_eq, Matrix.cons_val_one, Matrix.cons_val_zero]
        linear_combination (MvPolynomial.X 1 : mvPolynomialFinSection K) * h)

private theorem ofAlg_eq_aevalMul {m : K} (hm : m ≠ 0) (j : K) (p : mvPolynomialFinSection K) :
    ofAlgHomAevalMulAevalInv hm j p = aevalMulZeroSubMul m j p := rfl

private theorem aevalMul_isHomogeneous_one (m j : K) (i : Fin 2) :
    (aevalMulZeroSubMul m j (MvPolynomial.X i)).IsHomogeneous 1 := by
  have hX : ∀ i : Fin 2, (MvPolynomial.X i : mvPolynomialFinSection K).IsHomogeneous 1 :=
    MvPolynomial.isHomogeneous_X K
  fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, aevalMul_zero_eq_mul, aevalMul_one_eq_mul]
  · exact ((hX 0).sub ((hX 1).C_mul j)).C_mul m
  · exact (hX 1).C_mul m

private theorem aevalMul_isHomogeneous (m j : K) {p : mvPolynomialFinSection K} {n : ℕ} (hp : p.IsHomogeneous n) :
    (aevalMulZeroSubMul m j p).IsHomogeneous n := by
  have h := hp.aeval _ fun i => by simpa [aevalMulZeroSubMul] using aevalMul_isHomogeneous_one m j i
  rwa [one_mul] at h

private theorem aevalMul_totalDegree_le_totalDegree (m j : K) (p : mvPolynomialFinSection K) :
    (aevalMulZeroSubMul m j p).totalDegree ≤ p.totalDegree := by
  conv_lhs => rw [← p.sum_homogeneousComponent, map_sum]
  refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun i hi => ?_)
  exact (aevalMul_isHomogeneous m j
    (MvPolynomial.homogeneousComponent_isHomogeneous i p)).totalDegree_le.trans
    (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))

private theorem map_comp_aevalMul_mvPolynomial {L : Type} [Field L] (φ : K →+* L) (m j : K) :
    (MvPolynomial.map φ).comp (aevalMulZeroSubMul m j : mvPolynomialFinSection K →+* mvPolynomialFinSection K) =
      (aevalMulZeroSubMul (φ m) (φ j) : mvPolynomialFinSection L →+* mvPolynomialFinSection L).comp (MvPolynomial.map φ) := by
  refine MvPolynomial.ringHom_ext (fun c => ?_) (fun i => ?_)
  · simp
  · fin_cases i <;> simp

private theorem pderiv_zero_aevalMul_eq (m j : K) (p : mvPolynomialFinSection K) :
    MvPolynomial.pderiv 0 (aevalMulZeroSubMul m j p) =
        MvPolynomial.C m * aevalMulZeroSubMul m j (MvPolynomial.pderiv 0 p) ∧
      MvPolynomial.pderiv 1 (aevalMulZeroSubMul m j p) =
        MvPolynomial.C m * aevalMulZeroSubMul m j (MvPolynomial.pderiv 1 p) -
          MvPolynomial.C (m * j) * aevalMulZeroSubMul m j (MvPolynomial.pderiv 0 p) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq =>
    simp only [map_add, hp.1, hp.2, hq.1, hq.2]
    constructor <;> ring
  | mul_X p i ih =>
    fin_cases i <;>
    · simp [Derivation.leibniz, ih.1, ih.2]
      constructor <;> ring

private theorem mulVar_map_aevalMul_mvPolynomial (G : (mvPolynomialFinSection K)[X]) (α β m j : K) (lam : mvPolynomialFinSection K) :
    mulVarWtZero (G.map (aevalMulZeroSubMul m j : mvPolynomialFinSection K →+* mvPolynomialFinSection K)) (m * (α + j * β)) (m * β)
             (MvPolynomial.C (m ^ 2) * aevalMulZeroSubMul m j lam) =
      C (MvPolynomial.C (m ^ 2)) * (mulVarWtZero G α β lam).map (aevalMulZeroSubMul m j : mvPolynomialFinSection K →+* mvPolynomialFinSection K) := by
  ext1 n
  simp only [mulVarWtZero, coeff_add, coeff_C_mul, varWt_coeff_eq_pderiv_coeff2, coeff_map, coeff_derivative, RingHom.coe_coe,
    (pderiv_zero_aevalMul_eq m j _).1, (pderiv_zero_aevalMul_eq m j _).2]
  simp only [map_mul, map_add, map_pow, aevalMul_eq, map_natCast, map_one]
  ring

private theorem dvd_norm_mul_iff {R : Type} [CommRing R] {G H : R[X]} {u : R} (hu : IsUnit u)
    (h : R) :
    h ∣ Algebra.norm R (AdjoinRoot.mk G (C u * H)) ↔ h ∣ Algebra.norm R (AdjoinRoot.mk G H) := by
  rw [map_mul, AdjoinRoot.mk_C, map_mul]
  exact ((hu.map (AdjoinRoot.of G)).map (Algebra.norm R)).dvd_mul_left

theorem eval_aevalMul_eq_eval (m j : K) (x z : K) (p : mvPolynomialFinSection K) :
    MvPolynomial.eval ![x, z] (aevalMulZeroSubMul m j p) =
      MvPolynomial.eval ![m * (x - j * z), m * z] p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i ih => fin_cases i <;> simp [ih]

theorem map_aevalMul_mvPolynomial_ringHom_mvPolynomial {G : (mvPolynomialFinSection K)[X]} (hG : G.Monic) (m j : K) :
    eq52 (G.map (aevalMulZeroSubMul m j : mvPolynomialFinSection K →+* mvPolynomialFinSection K))
            (derivative (G.map (aevalMulZeroSubMul m j : mvPolynomialFinSection K →+* mvPolynomialFinSection K))) =
      aevalMulZeroSubMul m j (eq52 G (derivative G)) := by
  rw [derivative_map, eq52, eq52]
  exact (ExplicitBounds2.norm_eq_norm_map (aevalMulZeroSubMul m j : mvPolynomialFinSection K →+* mvPolynomialFinSection K) hG (derivative G)).symm

theorem data2_map_aevalMul_mvPolynomial {a N : ℕ} {G : (mvPolynomialFinSection K)[X]} {α β : K} {lam : mvPolynomialFinSection K}
    (hD : Data2 a N G α β lam) {m : K} (hm : m ≠ 0) (j : K) :
    Data2 a N (G.map (aevalMulZeroSubMul m j : mvPolynomialFinSection K →+* mvPolynomialFinSection K)) (m * (α + j * β)) (m * β)
      (MvPolynomial.C (m ^ 2) * aevalMulZeroSubMul m j lam) where
  a1 := hD.a1
  N2 := hD.N2
  form := ⟨hD.form.monic.map _, by rw [hD.form.monic.natDegree_map, hD.form.deg], fun i hi => by
    rw [coeff_map]
    exact aevalMul_isHomogeneous m j (hD.form.hom i hi)⟩
  isHomogeneousSubOne2 := (aevalMul_isHomogeneous m j hD.isHomogeneousSubOne2).C_mul _
  irreducibleMapAlgebraMapAlgebraicClosure := by
    let ι := algebraMap K (AlgebraicClosure K)
    rw [Polynomial.map_map, map_comp_aevalMul_mvPolynomial, ← Polynomial.map_map]
    exact (MulEquiv.irreducible_iff (Polynomial.mapEquiv
      (ofAlgHomAevalMulAevalInv ((map_ne_zero ι).2 hm) (ι j)).toRingEquiv).toMulEquiv).2 hD.irreducibleMapAlgebraMapAlgebraicClosure
  R := by
    intro h h1 h2
    let e := ofAlgHomAevalMulAevalInv hm j
    have hu : IsUnit (MvPolynomial.C (m ^ 2) : mvPolynomialFinSection K) := (pow_ne_zero 2 hm).isUnit.map _
    rw [map_aevalMul_mvPolynomial_ringHom_mvPolynomial hD.form.monic] at h1
    rw [mulVar_map_aevalMul_mvPolynomial, eq52, dvd_norm_mul_iff hu,
      ← ExplicitBounds2.norm_eq_norm_map (aevalMulZeroSubMul m j : mvPolynomialFinSection K →+* mvPolynomialFinSection K) hD.form.monic] at h2
    have h6 : e.symm h ∣ eq52 G (derivative G) := by
      have := map_dvd e.symm h1
      rwa [← ofAlg_eq_aevalMul hm j, AlgEquiv.symm_apply_apply] at this
    have h8 : e.symm h ∣ eq52 G (mulVarWtZero G α β lam) := by
      have := map_dvd e.symm h2
      rwa [RingHom.coe_coe, ← ofAlg_eq_aevalMul hm j, AlgEquiv.symm_apply_apply] at this
    have h9 : h.totalDegree ≤ (e.symm h).totalDegree := by
      simpa [e, ← ofAlg_eq_aevalMul hm j] using aevalMul_totalDegree_le_totalDegree m j (e.symm h)
    have := hD.R _ h6 h8
    omega

theorem map_aevalMul_mvPolynomial_ringHom {a N : ℕ} {G : (mvPolynomialFinSection K)[X]} (hG : Covec a N G) (m j s t : K)
    (h6 : 1 + j * t ≠ 0) :
    (G.map (aevalMulZeroSubMul m j : mvPolynomialFinSection K →+* mvPolynomialFinSection K)).eval₂ (MvPolynomial.eval ![1, t / (1 + j * t)])
        ((m / (1 + j * t)) ^ a * s) =
      (m / (1 + j * t)) ^ (a * N) * G.eval₂ (MvPolynomial.eval ![1, t]) s := by
  have hf : (MvPolynomial.eval ![1, t / (1 + j * t)]).comp (aevalMulZeroSubMul m j : mvPolynomialFinSection K →+* mvPolynomialFinSection K) =
      MvPolynomial.eval ![m / (1 + j * t) * 1, m / (1 + j * t) * t] := by
    refine RingHom.ext fun p => ?_
    rw [RingHom.comp_apply, RingHom.coe_coe, eval_aevalMul_eq_eval]
    congr 2
    ext i
    fin_cases i
    · simp
      field_simp
      ring
    · simp
      field_simp
  rw [eval₂_map, hf, eval₂_eval_mul_pow hG]

end

end ExplicitBounds2.Curves
