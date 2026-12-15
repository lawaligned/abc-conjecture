module
public import Arithmetic.CoreLib.JetTheory.ZeroConstantCoeffEq
import Arithmetic.CoreLib.JetTheory.ConjPowEqPow

@[expose] public section

noncomputable section
namespace CoreLib.JetTheory.Jet
open MvPolynomial

variable {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ} {K : Type} [Field K]

variable (p) in
def spanAbsExistsMonDep (c : ℝ) (Q : Alg K dep) : Ideal (Alg K dep) := Ideal.span {x | ∃ I : Mon dep, wdeg p 1 I ≤ c ∧ x = D p K I Q}

theorem ne_zero_and_mem_wtEq_dep_one [CharP K p] [Infinite K] {y : VarT dep} (hy : y.1.2 + 1 = dep y.1.1) (hy0 : y.1.2 ≠ 0)
    {Q : Alg K dep} {γ : ℝ} (hQ : Q ≠ 0) (hγ : Q ∈ wtEq p dep K 1 γ) (hp : γ < p) :
    ∃ Q₁ γ₁, Q₁ ≠ 0 ∧ Q₁ ∈ wtEq p dep K 1 γ₁ ∧ γ₁ ≤ (γ + 1) * γ ∧ Q₁ ∈ spanAbsExistsMonDep p 1 Q ∧
      Q₁ ∈ supported K {u : VarT dep | u ≠ y} := by
  obtain ⟨x, hx, hxp⟩ := NSPred8.varWt_mul_eq_one (p := p) (K := K) hy hy0
  set E := D p K (Finsupp.single x 1) with hE
  set f := NSPred8.θ K y Q with hf
  have h6 : f ≠ 0 := fun h => hQ (by rw [← NSPred8.eq175 (y := y) Q, ← hf, h, map_zero])
  have hdy : (1 : ι → ℝ) y.1.1 * varWt p y = 1 := by rw [NSPred8.varWt_eq_one hy, Pi.one_apply, one_mul]
  have hdx : wdeg p 1 (Finsupp.single x 1) = varWt p x := by
    rw [NSPred8.wdeg_single_eq_mul_one_mul_varWt, Pi.one_apply, Nat.cast_one, one_mul, one_mul]
  have hd : (f.natDegree : ℝ) ≤ γ := by
    have h0 : (f.coeff f.natDegree : Alg K dep) ≠ 0 := fun h =>
      h6 (Polynomial.leadingCoeff_eq_zero.1 (Subtype.ext h))
    obtain ⟨a, ha⟩ := support_nonempty.2 h0
    have h1 := mem_wtEq_dep_iff.1 (NSPred8.coeff_alg_dep_mem hγ f.natDegree) a ha
    have h2 := zero_le36 (p := p) (ω := 1) (fun _ => zero_le_one) a
    rw [h1, hdy] at h2
    linarith
  have h8 : f.natDegree < p := by exact_mod_cast hd.trans_lt hp
  have : CharP (NSPred8.Pred49 K y) p := charP_of_injective_algebraMap (algebraMap K (NSPred8.Pred49 K y)).injective p
  have s3 : NSPred8.Struct6 (NSPred8.conj K y E) := NSPred8.struct_conj_single_one hy x
  have x2 (g : Polynomial (NSPred8.Pred49 K y)) : (NSPred8.conj K y E)^[p] g = Polynomial.derivative g := by
    rw [← NSPred8.eq95 g, NSPred8.conj_pow_eq_pow, hxp, NSPred8.pderiv_eq_derivative]
  set M := Matrix.of fun i k : Fin (f.natDegree + 1) => ((NSPred8.conj K y E)^[i] f).coeff k with hM
  refine ⟨(M.det : NSPred8.Pred49 K y), ∑ i : Fin (f.natDegree + 1), (γ - i * varWt p x - i), ?_, ?_, ?_, ?_, M.det.2⟩
  · exact fun h => s3.aux213 x2 h6 h8 (Subtype.ext h)
  · have h9 : ((M.det : NSPred8.Pred49 K y) : Alg K dep) = ((NSPred8.Pred49 K y).val.mapMatrix M).det :=
      AlgHom.map_det (NSPred8.Pred49 K y).val M
    rw [h9]
    refine NSPred8.det_mem_wtEq_dep (c := fun k => (k : ℝ)) fun i k => ?_
    have := NSPred8.coeff_alg_dep_mem (y := y) (NSPred8.pow_mem_wtEq_dep_sub_mul_wdeg hγ (Finsupp.single x 1) i) k
    rwa [hdy, hdx, mul_one, ← NSPred8.conj_pow_eq_pow] at this
  · have h10 : 0 ≤ γ := (Nat.cast_nonneg _).trans hd
    calc ∑ i : Fin (f.natDegree + 1), (γ - i * varWt p x - i) ≤ ∑ _i : Fin (f.natDegree + 1), γ :=
          Finset.sum_le_sum fun i _ => by
            have h1 : (0 : ℝ) ≤ (i : ℕ) := Nat.cast_nonneg _
            have h2 := mul_nonneg h1 (zero_lt_varWt (p := p) x).le
            linarith
      _ = (f.natDegree + 1) * γ := by simp
      _ ≤ (γ + 1) * γ := by gcongr
  · obtain ⟨g, hg⟩ := NSPred8.fin_add_one_eq fun i : Fin (f.natDegree + 1) => s3.pow_natDegree_le_natDegree f i
    rw [← NSPred8.eq156, hM, hg, map_sum]
    refine Submodule.sum_mem _ fun i _ => ?_
    rw [map_smul, NSPred8.conj_pow_eq_pow, NSPred8.eq175]
    refine Ideal.mul_mem_left _ _ (NSPred8.pow_mem_span_abs _ _ ?_ Q)
    have hi : ((i : ℕ) : ℝ) ≤ p := Nat.cast_le.2 (Nat.lt_succ_iff.1 i.2 |>.trans h8.le)
    rw [hdx, ← hx, mul_comm]
    exact mul_le_mul_of_nonneg_left hi (zero_lt_varWt x).le

end CoreLib.JetTheory.Jet
