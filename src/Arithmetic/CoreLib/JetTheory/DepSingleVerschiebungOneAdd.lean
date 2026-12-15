module
public import Arithmetic.CoreLib.JetTheory.CoeffEqSumMem

@[expose] public section

noncomputable section
namespace CoreLib.JetTheory.Jet.ImpEndImp
open MvPolynomial NSAux32.NSAddOnePow

variable {p : ℕ} [Fact p.Prime] {ι : Type} [DecidableEq ι] {dep : ι → ℕ} {A : Type} [CommRing A]

def aevalEqGtEqZero (v : VarT dep) : Alg A dep →ₐ[A] Polynomial A := aeval fun u => if u = v then Polynomial.X else 0

theorem aevalEq_coeff_eq_coeff (v : VarT dep) (T : Alg A dep) (s : ℕ) : (aevalEqGtEqZero v T).coeff s = T.coeff (Finsupp.single v s) := by
  induction T using MvPolynomial.induction_on generalizing s with
  | C a =>
    rw [aevalEqGtEqZero, aeval_C, coeff_C, Polynomial.algebraMap_apply, Polynomial.coeff_C]
    simp [eq_comm]
  | add P Q hP hQ => simp [hP, hQ]
  | mul_X P u hP =>
    rw [map_mul, coeff_mul_X', aevalEqGtEqZero, aeval_X, ← aevalEqGtEqZero]
    by_cases hu : u = v
    · subst hu
      cases s with
      | zero => simp
      | succ s => simp [hP, Finsupp.single_add]
    · simp [hu]

def singleVerschiebungEqTheorem (p : ℕ) [Fact p.Prime] {S : Type} [CommRing S] (l : ι) (i : ℕ) (τ : S) : WittPt p ι S := Pi.single l (verschiebungEqPow p i τ)

theorem singleVerschiebung_coeff_eq_and {S : Type} [CommRing S] (l l' : ι) (i j : ℕ) (τ : S) :
    (singleVerschiebungEqTheorem p l i τ l').coeff j = if l' = l ∧ j = i then τ else 0 := by
  unfold singleVerschiebungEqTheorem
  by_cases h : l' = l
  · subst h
    simp [verschiebungEq_coeff_eq_zero]
  · simp [h]

theorem smul_singleVerschiebung_eq_singleVerschiebung {S : Type} [CommRing S] [CharP S p] (l : ι) (i : ℕ) (τ : S) :
    p • singleVerschiebungEqTheorem p l i τ = singleVerschiebungEqTheorem p l (i + 1) (τ ^ p) := by
  funext l'
  rw [Pi.smul_apply, nsmul_eq_mul, mul_comm]
  ext j
  cases j with
  | zero => simp [WittVector.mul_charP_coeff_zero, singleVerschiebung_coeff_eq_and]
  | succ j =>
    rw [WittVector.mul_charP_coeff_succ, singleVerschiebung_coeff_eq_and, singleVerschiebung_coeff_eq_and]
    simp [(Fact.out : p.Prime).ne_zero]

theorem dep_singleVerschiebung_one_pow (v : VarT dep) (m : ℕ) (T : Alg A dep) :
    ev A dep (singleVerschiebungEqTheorem p v.1.1 v.1.2 (Polynomial.X ^ m : Polynomial A)) T = Polynomial.expand A m (aevalEqGtEqZero v T) := by
  have : ev A dep (singleVerschiebungEqTheorem p v.1.1 v.1.2 (Polynomial.X ^ m : Polynomial A)) =
      (Polynomial.expand A m).comp (aevalEqGtEqZero v) := by
    refine algHom_ext fun u => ?_
    have hu : (u.1.1 = v.1.1 ∧ u.1.2 = v.1.2) ↔ u = v := by
      rw [← Prod.ext_iff]
      exact Subtype.ext_iff.symm
    rw [eq_one_coeff_one, singleVerschiebung_coeff_eq_and, AlgHom.comp_apply, aevalEqGtEqZero, aeval_X]
    simp only [hu]
    split_ifs <;> simp
  rw [this, AlgHom.comp_apply]

omit [DecidableEq ι] in
theorem dep_smul_eq_dep {S : Type} [CommRing S] [Algebra A S] {T : Alg A dep} (h0 : constantCoeff T = 1)
    (h : ∀ x y : WittPt p ι S, ev A dep (x + y) T = ev A dep x T * ev A dep y T) (x : WittPt p ι S) (k : ℕ) :
    ev A dep (k • x) T = ev A dep x T ^ k := by
  induction k with
  | zero => rw [zero_smul, dep_zero_wittPt_eq, h0, map_one, pow_zero]
  | succ k ih => rw [succ_nsmul, h, ih, pow_succ]

theorem dep_singleVerschiebung_one_add [CharP A p] {T : Alg A dep} (h0 : constantCoeff T = 1)
    (h : ∀ x y : WittPt p ι (Polynomial A), ev A dep (x + y) T = ev A dep x T * ev A dep y T) (v : VarT dep) (s : ℕ) :
    (ev A dep (singleVerschiebungEqTheorem p v.1.1 (v.1.2 + 1) (Polynomial.X ^ p : Polynomial A)) T).coeff (s * p) =
      T.coeff (Finsupp.single v s) ^ p := by
  have h1 := dep_singleVerschiebung_one_pow (p := p) v 1 T
  rw [pow_one, Polynomial.expand_one] at h1
  rw [← smul_singleVerschiebung_eq_singleVerschiebung, dep_smul_eq_dep h0 h, h1, ← Polynomial.map_frobenius_expand, Polynomial.coeff_map,
    Polynomial.coeff_expand_mul (Fact.out : p.Prime).pos, aevalEq_coeff_eq_coeff, frobenius_def]

theorem dep_singleVerschiebung_dep_eq {S : Type} [CommRing S] [Algebra A S] (l : ι) (τ : S) (T : Alg A dep) :
    ev A dep (singleVerschiebungEqTheorem p l (dep l) τ) T = algebraMap A S (constantCoeff T) := by
  have : ev A dep (singleVerschiebungEqTheorem p l (dep l) τ) = ev A dep (0 : WittPt p ι S) := by
    refine algHom_ext fun u => ?_
    rw [eq_one_coeff_one, eq_one_coeff_one, singleVerschiebung_coeff_eq_and, ite_eq_right]
    · simp
    · rintro ⟨rfl, h⟩
      exact u.2.ne h
  rw [this, dep_zero_wittPt_eq]

end CoreLib.JetTheory.Jet.ImpEndImp
