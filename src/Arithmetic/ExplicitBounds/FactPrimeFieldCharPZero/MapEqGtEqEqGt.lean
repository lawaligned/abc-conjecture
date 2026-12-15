import Arithmetic.ExplicitBounds.MonotoneEqAbsEq
import Support.NSAux.NSAddOnePow.VerschiebungEqPow
import Arithmetic.ExplicitBounds.NSEq.MvPolynomialFinDef

noncomputable section

namespace ExplicitBounds2.FactPrimeFieldCharPZero

open MvPolynomial NSAux32

theorem map_eqGt_eq_eqGt3 (p : ℕ) [Fact p.Prime] {A B : Type} [CommRing A] [CommRing B] (g : A →+* B)
    {m : ℕ} (x₀ : A) (y : Fin m → A) :
    WittVector.map g (NSEq.eqGtAbs p x₀ y) = NSEq.eqGtAbs p (g x₀)
        (fun j => g (y j)) := by
  ext (_ | j)
  · simp [NSEq.eqGtAbs]
  · simp only [WittVector.map_coeff, NSEq.eqGtAbs, WittVector.coeff_mk]
    split_ifs <;> simp

variable (p : ℕ) [Fact p.Prime]

private def eqGtOneEqGtPow {A : Type} [CommRing A] {s m : ℕ} (y : Fin s × Fin m → A) (n : ℕ)
    (i₀ i : Fin s) : WittVector p A :=
  NSEq.eqGtAbs p 1 (fun j => y (i₀, j)) ^ n *
    (if i = i₀ then 1 else NSEq.eqGtAbs p 1 fun j => y (i, j))

private theorem map_eqGt_eq_eqGt2 {A B : Type} [CommRing A] [CommRing B] (g : A →+* B) {s m : ℕ}
    (y : Fin s × Fin m → A) (n : ℕ) (i₀ i : Fin s) :
    WittVector.map g (eqGtOneEqGtPow p y n i₀ i) = eqGtOneEqGtPow p (fun v => g (y v)) n i₀ i := by
  unfold eqGtOneEqGtPow
  split_ifs <;> simp [map_eqGt_eq_eqGt3]

private def eqGtFinImp (R : Type) [CommRing R] {s : ℕ} (m : ℕ) (e : Fin s → ℤ) (i₀ : Fin s)
    (v : Fin s × Fin m) : NSEq.mvPolynomialFinDef R s m :=
  (eqGtOneEqGtPow p (X : Fin s × Fin m → NSEq.mvPolynomialFinDef R s m) (e v.1 % (p : ℤ) ^ m).toNat
      i₀ v.1).coeff (v.2 + 1)

private theorem aevalEq_eq_aeval_eqGt (R : Type) [CommRing R] {s : ℕ} (m : ℕ) (e : Fin s → ℤ)
    (i₀ : Fin s) :
    NSEq.aevalEqGtEqGtEq p R m e i₀ = aeval (eqGtFinImp p R m e i₀) :=
  rfl

omit [Fact p.Prime] in
private theorem leCoeff_eqAbs_eq_addOne_eq_zero_eqGt {R : Type} [CommRing R] {s m : ℕ} (i : Fin s) :
    LeCoeffMemAddMul (eqAbsOne (R := R) (NSEq.addOneMul p (s := s) (m := m))) 0 m
      (NSEq.eqGtAbs p (A := NSEq.mvPolynomialFinDef R s m) 1
        fun j => X (i, j)) := by
  rintro (_ | j) _
  · simpa [NSEq.eqGtAbs] using
      (eqAbsOne (R := R) (NSEq.addOneMul p (s := s) (m := m))).one
  · simp only [NSEq.eqGtAbs, WittVector.coeff_mk]
    split_ifs with h
    · refine monotone_eqAbs_eq2 _ (le_of_eq ?_)
        (mvPolynomial_mem_abs (R := R) (NSEq.addOneMul p (s := s) (m := m)) (i, ⟨j, h⟩))
      simp only [NSEq.addOneMul]
      push_cast
      ring
    · exact zero_mem _

private theorem eqGt_fin_imp_mvPolynomial {R : Type} [CommRing R] {s m : ℕ}
    [CharP (NSEq.mvPolynomialFinDef R s m) p] (n : ℕ) (i₀ : Fin s) (v : Fin s × Fin m) :
    (eqGtOneEqGtPow p (X : Fin s × Fin m → NSEq.mvPolynomialFinDef R s m) n i₀ v.1).coeff (v.2 + 1) ∈
      abs2 (NSEq.addOneMul p) (NSEq.addOneMul p v : ℤ) := by
  have hm := monotone_eqAbs_eq2 (R := R) (NSEq.addOneMul p (s := s) (m := m))
  have h1 : LeCoeffMemAddMul (eqAbsOne (R := R) (NSEq.addOneMul p (s := s) (m := m))) 0 m
      (if v.1 = i₀ then 1 else NSEq.eqGtAbs p (A := NSEq.mvPolynomialFinDef R s m) 1
          fun j => X (v.1, j)) := by
    split_ifs
    · exact LeCoeffMemMulPow.toR hm LeCoeffMemMulPow.one_one
    · exact leCoeff_eqAbs_eq_addOne_eq_zero_eqGt p v.1
  have h : LeCoeffMemAddMul (eqAbsOne (R := R) (NSEq.addOneMul p (s := s) (m := m))) 0 m
      (eqGtOneEqGtPow p (X : Fin s × Fin m → NSEq.mvPolynomialFinDef R s m) n i₀ v.1) := by
    rw [eqGtOneEqGtPow]
    simpa only [add_zero] using LeCoeffMemAddMul.mul hm (LeCoeffMemAddMul.pow hm (leCoeff_eqAbs_eq_addOne_eq_zero_eqGt p i₀) n) h1
  refine hm (le_of_eq ?_) (h ((v.2 : ℕ) + 1) (by omega))
  simp only [NSEq.addOneMul]
  push_cast
  ring

theorem pred_addOne_imp_pred (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p]
    (s m : ℕ) (R : Type) [CommRing R] [Algebra K R] (e : Fin s → ℤ) (i₀ : Fin s)
    (Q : NSEq.mvPolynomialFinDef R s m) :
    (∀ N, Pred19 (NSEq.addOneMul p) N Q →
        Pred19 (NSEq.addOneMul p) N (NSEq.aevalEqGtEqGtEq p R m e i₀ Q)) ∧
      (∀ V : Submodule K R, (∀ b, Q.coeff b ∈ V) →
        ∀ b, (NSEq.aevalEqGtEqGtEq p R m e i₀ Q).coeff b ∈ V) ∧
      ∀ (A : Type) [CommRing A] (f : R →+* A) (v' : Fin s × Fin m → A),
        eval₂ f v' (NSEq.aevalEqGtEqGtEq p R m e i₀ Q) =
          eval₂ f (fun v => ((NSEq.eqGtAbs p 1 (fun j => v' (i₀, j)) ^
              (e v.1 % (p : ℤ) ^ m).toNat *
            (if v.1 = i₀ then 1 else NSEq.eqGtAbs p 1
                fun j => v' (v.1, j)) : WittVector p A)).coeff
              ((v.2 : ℕ) + 1)) Q := by
  classical
  refine ⟨fun N hQ => ?_, fun V hQ b => ?_, fun A _ f v' => ?_⟩
  · rcases subsingleton_or_nontrivial R with hR | hR
    · intro b hb
      exact absurd (Subsingleton.elim _ _) (mem_support_iff.mp hb)
    have : CharP (NSEq.mvPolynomialFinDef R s m) p :=
      charP_of_injective_algebraMap (algebraMap K (NSEq.mvPolynomialFinDef R s m)).injective p
    rw [← mem_abs_iff_pred] at hQ ⊢
    rw [aevalEq_eq_aeval_eqGt]
    exact aeval_mem_abs _ _ _ (fun v => eqGt_fin_imp_mvPolynomial p _ i₀ v) hQ
  · have hφ (v : Fin s × Fin m) :
        eqGtFinImp p R m e i₀ v ∈ (MvPolynomial.map (σ := Fin s × Fin m) (algebraMap K R)).range :=
      ⟨eqGtFinImp p K m e i₀ v, by
        rw [eqGtFinImp, eqGtFinImp, ← WittVector.map_coeff, map_eqGt_eq_eqGt2]
        simp [map_X]⟩
    rw [aevalEq_eq_aeval_eqGt, Q.as_sum, map_sum, coeff_sum]
    refine Submodule.sum_mem _ fun c _ => ?_
    rw [aeval_monomial, algebraMap_eq, coeff_C_mul]
    obtain ⟨P, hP⟩ := prod_mem (fun v _ => pow_mem (hφ v) _ :
      ∀ v ∈ c.support, eqGtFinImp p R m e i₀ v ^ c v ∈ _)
    rw [Finsupp.prod, ← hP, coeff_map, mul_comm, ← Algebra.smul_def]
    exact V.smul_mem _ (hQ c)
  · have hk : (eval₂Hom f v').comp (algebraMap R (NSEq.mvPolynomialFinDef R s m)) = f :=
      RingHom.ext fun r => by simp
    change eval₂Hom f v' (NSEq.aevalEqGtEqGtEq p R m e i₀ Q) = _
    rw [aevalEq_eq_aeval_eqGt, aeval_def, eval₂_comp_left, hk]
    congr 1
    funext v
    rw [Function.comp_apply, eqGtFinImp, ← WittVector.map_coeff, map_eqGt_eq_eqGt2]
    simp [eqGtOneEqGtPow]

end ExplicitBounds2.FactPrimeFieldCharPZero
