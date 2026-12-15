module

public import Arithmetic.CoreLib.JetTheory.Fpbar
public import Arithmetic.CoreLib.JetTheory.WittVectorImpLabelledNetwork

@[expose] public section

open scoped BigOperators
noncomputable section
namespace CoreLib.JetTheory.TransferProp

variable {B : Type} [DecidableEq B] {p : ℕ} [Fact p.Prime] {j : B → ℕ}

section Algebra
variable {A : Type} [Ring A] [Algebra (Fpbar p) A]

variable (p j A) in
def carrierEqAbsExistsMon (w : B → ℤ) : AddSubmonoid (Jet.WittPt p B (Fpbar p) → A) where
  carrier := {F | ∃ co : Jet.Mon (oneAddOne j) →₀ A, (∀ I ∈ co.support, ∀ β, (Jet.pdeg p I β : ℤ) = w β) ∧ ∀ ξ, F ξ = fn219 co ξ}
  zero_mem' := ⟨0, by simp, fun ξ => by simp [Jet.val]⟩
  add_mem' := by
    classical
    rintro F F' ⟨co, hw, hF⟩ ⟨imp9, hw', hF'⟩
    refine ⟨co + imp9, fun I hI => (Finset.mem_union.1 (Finsupp.support_add hI)).elim (hw I) (hw' I), fun ξ => ?_⟩
    rw [Pi.add_apply, hF, hF']
    exact (Finsupp.sum_add_index' (fun _ => smul_zero _) fun _ _ _ => smul_add _ _ _).symm

theorem eq_gt_fpbar_oneAdd {w : B → ℤ} {I : Jet.Mon (oneAddOne j)} (hI : ∀ β, (Jet.pdeg p I β : ℤ) = w β) (a : A) :
    (fun ξ => Jet.ev (Fpbar p) (oneAddOne j) ξ (MvPolynomial.monomial I 1) • a) ∈ carrierEqAbsExistsMon p j A w := by
  refine ⟨Finsupp.single I a, fun J tendstoAtTop => ?_, fun ξ => ?_⟩
  · rwa [Finset.mem_singleton.1 (Finsupp.support_single_subset tendstoAtTop)]
  · rw [fn219, Jet.val, Finsupp.sum_single_index (by exact smul_zero _)]

theorem one_mem_carrierEq_zero : 1 ∈ carrierEqAbsExistsMon p j A 0 := by
  have := eq_gt_fpbar_oneAdd (p := p) (j := j) (w := 0) (I := 0) (fun β => by simp [Jet.pdeg]) (1 : A)
  simpa [Pi.one_def] using this

theorem mul_mem_carrierEq_add {w w' : B → ℤ} {F F' : Jet.WittPt p B (Fpbar p) → A} (h : F ∈ carrierEqAbsExistsMon p j A w) (h' : F' ∈ carrierEqAbsExistsMon p j A w') :
    F * F' ∈ carrierEqAbsExistsMon p j A (w + w') := by
  obtain ⟨co, hw, hF⟩ := h
  obtain ⟨imp9, hw', hF'⟩ := h'
  have expand : F * F' = ∑ I ∈ co.support, ∑ J ∈ imp9.support,
      fun ξ => Jet.ev (Fpbar p) (oneAddOne j) ξ (MvPolynomial.monomial (I + J) 1) • (co I * imp9 J) := by
    ext ξ
    simp only [Pi.mul_apply, hF, hF', Jet.val, Finsupp.sum, Finset.sum_mul_sum, Finset.sum_apply, smul_mul_smul_comm,
      ← map_mul, MvPolynomial.monomial_mul_monomial, mul_one]
  rw [expand]
  refine sum_mem fun I hI => sum_mem fun J tendstoAtTop => eq_gt_fpbar_oneAdd (fun β => ?_) _
  rw [Pi.add_apply, ← hw I hI, ← hw' J tendstoAtTop, Jet.pdeg, map_add, Nat.cast_add]
  rfl

theorem eq_gt_map_eq_gt_prod_mem {w : B → B → ℤ} {F : B → Jet.WittPt p B (Fpbar p) → A} (h : ∀ β, F β ∈ carrierEqAbsExistsMon p j A (w β))
    (l : List B) : (fun ξ => (l.map fun β => F β ξ).prod) ∈ carrierEqAbsExistsMon p j A (l.map w).sum := by
  induction l with
  | nil => exact one_mem_carrierEq_zero
  | cons β l ih => exact mul_mem_carrierEq_add (h β) ih
end Algebra

def variableDefFin (β : B) (i : Fin (j β + 1)) : Jet.VarT (oneAddOne j) := ⟨(β, i), i.2⟩

variable (p) in
def sumSingleVariableDef (β : B) (I : Fin (j β + 1) →₀ ℕ) : Jet.Mon (oneAddOne j) :=
  ∑ i, Finsupp.single (variableDefFin β i) (p ^ (j β - i) * I i)

omit [DecidableEq B] in
theorem fpbar_oneAdd_monomial_sumSingle (ξ : Jet.WittPt p B (Fpbar p)) (β : B) (I : Fin (j β + 1) →₀ ℕ) :
    Jet.ev (Fpbar p) (oneAddOne j) ξ (MvPolynomial.monomial (sumSingleVariableDef p β I) 1) = prodFinCoeff (ξ β) I := by
  rw [sumSingleVariableDef, MvPolynomial.monomial_sum_one, map_prod, prodFinCoeff]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [← MvPolynomial.X_pow_eq_monomial, map_pow, Jet.ev, MvPolynomial.aeval_X, pow_mul]
  rfl

omit [Fact p.Prime] in
theorem pdeg_sumSingle_eq_sum (β β' : B) (I : Fin (j β + 1) →₀ ℕ) :
    Jet.pdeg p (sumSingleVariableDef p β I) β' = if β = β' then (∑ i, I i) * p ^ j β else 0 := by
  have term : ∀ (i : Fin (j β + 1)) (m : ℕ),
      Jet.pdeg p (Finsupp.single (variableDefFin β i) m) β' = m * if β = β' then p ^ (i : ℕ) else 0 :=
    fun i m => Finsupp.weight_single _ _ _
  rw [Jet.pdeg, sumSingleVariableDef, map_sum]
  simp only [← Jet.pdeg.eq_1, term]
  split_ifs
  · rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_right_comm, ← pow_add, Nat.sub_add_cancel (Nat.le_of_lt_succ i.2), mul_comm]
  · simp

theorem _root_.CoreLib.JetTheory.Pred3.eq_gt_prOf_mul {M : FinSystem.{0} (Fpbar p)} {β : B} {N : Struct66 M} {D : ℕ}
    {f : WittVector p (Fpbar p) → LabelledNetwork M} {co : (Fin (j β + 1) →₀ ℕ) → LabelledNetwork M} (h : Pred3 N D f co) (a b : ℤ) :
    (fun ξ => N.prOf p D a * f (ξ β) * N.prOf p D b) ∈ carrierEqAbsExistsMon p j (LabelledNetwork M) (Pi.single β ((b - a) * p ^ j β)) := by
  rcases lt_or_ge b a with hab | hab
  · simp only [h.up _ a b hab]
    exact zero_mem _
  obtain ⟨k, rfl⟩ := Int.le.dest hab
  simp only [h.poly, ← fpbar_oneAdd_monomial_sumSingle]
  rw [← Finset.sum_fn]
  refine sum_mem fun I hI => eq_gt_fpbar_oneAdd (fun β' => ?_) _
  rw [pdeg_sumSingle_eq_sum, (Finset.mem_finsuppAntidiag.1 hI).1]
  by_cases e : β = β'
  · subst e
    simp
  · simp [e]

end CoreLib.JetTheory.TransferProp
