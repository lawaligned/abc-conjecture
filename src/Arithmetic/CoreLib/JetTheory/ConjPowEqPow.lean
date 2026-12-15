module
public import Arithmetic.CoreLib.JetTheory.CoeffAlgDepMem

@[expose] public section

noncomputable section
namespace CoreLib.JetTheory.Jet.NSPred8
open MvPolynomial

variable {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ}

section ring
variable {K : Type} [CommRing K] {y : VarT dep}

theorem single_one_mul_eq_single_one_mul (x : VarT dep) (Q R : Alg K dep) :
    D p K (Finsupp.single x 1) (Q * R) = Q * D p K (Finsupp.single x 1) R + R * D p K (Finsupp.single x 1) Q := by
  rw [single_one_eq_sum x (Q * R), single_one_eq_sum x Q, single_one_eq_sum x R, Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [pderiv_mul]
  ring

omit [Fintype ι] in
theorem single_one_mem_pred2 (hy : y.1.2 + 1 = dep y.1.1) (x u : VarT dep) :
    D p K (Finsupp.single x 1) (X u) ∈ Pred49 K y := by
  refine supported_mono ?_ (eq_imp_single_one x u).2.2
  rintro t ⟨h1, h2⟩ rfl
  have := u.2
  rw [← h1] at this
  omega

theorem single_one_mem_pred (hy : y.1.2 + 1 = dep y.1.1) (x : VarT dep) {a : Alg K dep} (ha : a ∈ Pred49 K y) :
    D p K (Finsupp.single x 1) a ∈ Pred49 K y := by
  induction ha using Algebra.adjoin_induction with
  | mem a ha => obtain ⟨u, -, rfl⟩ := ha; exact single_one_mem_pred2 hy x u
  | algebraMap c =>
    rw [single_one_eq_sum]
    exact sum_mem fun u _ => by rw [algebraMap_eq, pderiv_C, mul_zero]; exact zero_mem _
  | add a b _ _ ha hb => rw [map_add]; exact add_mem ha hb
  | mul a b ha' hb' ha hb => rw [single_one_mul_eq_single_one_mul]; exact add_mem (mul_mem ha' hb) (mul_mem hb' ha)

theorem single_one_eq_pderiv (hy : y.1.2 + 1 = dep y.1.1) (Q : Alg K dep) : D p K (Finsupp.single y 1) Q = pderiv y Q := by
  rw [single_one_eq_sum, Finset.sum_eq_single y, (eq_imp_single_one y y).1 rfl, one_mul]
  · intro u _ hu
    rw [(eq_imp_single_one y u).2.1, zero_mul]
    by_contra h
    obtain ⟨h1, h2⟩ := not_or.1 h
    have h1 : u.1.1 = y.1.1 := not_not.1 h1
    have := u.2
    rw [h1] at this
    exact hu (Subtype.ext (Prod.ext h1 (by omega)))
  · simp

variable (K y) in
def conj (E : Module.End K (Alg K dep)) : Polynomial (Pred49 K y) →+ Polynomial (Pred49 K y) :=
  AddMonoidHom.mk' (fun f => θ K y (E (ε K y f))) fun f g => by rw [map_add, map_add, map_add]

omit [Fintype ι] in
theorem conj_eq (E : Module.End K (Alg K dep)) (f : Polynomial (Pred49 K y)) :
    conj K y E f = θ K y (E (ε K y f)) := rfl

omit [Fintype ι] in
theorem conj_pow_eq_pow (E : Module.End K (Alg K dep)) (i : ℕ) (Q : Alg K dep) :
    (conj K y E)^[i] (θ K y Q) = θ K y ((E ^ i) Q) := by
  induction i with
  | zero => rfl
  | succ i ih => rw [Function.iterate_succ_apply', ih, conj_eq, eq175, pow_succ', Module.End.mul_apply]

theorem struct_conj_single_one (hy : y.1.2 + 1 = dep y.1.1) (x : VarT dep) : Struct6 (conj K y (D p K (Finsupp.single x 1))) where
  mul f g := by
    rw [conj_eq, conj_eq, conj_eq, map_mul, single_one_mul_eq_single_one_mul, map_add, map_mul, map_mul, eq95, eq95]
  const a := ⟨⟨_, single_one_mem_pred hy x a.2⟩, by rw [conj_eq, eq156]; exact eq115 ⟨_, single_one_mem_pred hy x a.2⟩⟩
  var := ⟨⟨_, single_one_mem_pred2 hy x y⟩, by rw [conj_eq, eq186]; exact eq115 ⟨_, single_one_mem_pred2 hy x y⟩⟩

theorem pow_mem_wtEq_dep_sub_mul_wdeg {ω : ι → ℝ} {γ : ℝ} {Q : Alg K dep} (h : Q ∈ wtEq p dep K ω γ) (I : Mon dep) (i : ℕ) :
    (D p K I ^ i) Q ∈ wtEq p dep K ω (γ - i * wdeg p ω I) := by
  induction i with
  | zero => simpa using h
  | succ i ih =>
    rw [pow_succ', Module.End.mul_apply, Nat.cast_succ, add_mul, one_mul, ← sub_sub]
    exact mem_wtEq_dep_sub I ih

omit [Fintype ι] [DecidableEq ι] in
theorem varWt_eq_one (hy : y.1.2 + 1 = dep y.1.1) : varWt p y = 1 := by
  rw [varWt, hy, div_self (pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero))]

theorem wdeg_eq_mul_wdeg {ω : ι → ℝ} {I J : Mon dep} {k : ℕ} (h : pdeg p J = k • pdeg p I) :
    wdeg p ω J = k * wdeg p ω I := by
  rw [wdeg_eq_sum_pdeg_div, wdeg_eq_sum_pdeg_div, h, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Pi.smul_apply, smul_eq_mul, Nat.cast_mul]
  ring
end ring

variable {K : Type} [Field K] [Infinite K]

theorem pow_mem_span_abs (I : Mon dep) (i : ℕ) {c : ℝ} (h : i * wdeg p 1 I ≤ c) (Q : Alg K dep) :
    (D p K I ^ i) Q ∈ Ideal.span {x | ∃ J : Mon dep, wdeg p 1 J ≤ c ∧ x = D p K J Q} := by
  have hE := pow_mem_span_pow_mon (p := p) (K := K) I i
  generalize D p K I ^ i = E at hE
  induction hE using Submodule.span_induction with
  | mem E hE =>
    obtain ⟨J, tendstoAtTop, rfl⟩ := hE
    exact Ideal.subset_span ⟨J, (wdeg_eq_mul_wdeg tendstoAtTop).trans_le h, rfl⟩
  | zero => exact zero_mem _
  | add E E' _ _ hE h6 => exact add_mem hE h6
  | smul a E _ hE =>
    rw [LinearMap.smul_apply, smul_eq_C_mul]
    exact Ideal.mul_mem_left _ _ hE

theorem varWt_mul_eq_one [CharP K p] {y : VarT dep} (hy : y.1.2 + 1 = dep y.1.1) (hy0 : y.1.2 ≠ 0) :
    ∃ x : VarT dep, varWt p x * p = 1 ∧ ∀ Q : Alg K dep, (D p K (Finsupp.single x 1) ^ p) Q = pderiv y Q := by
  obtain ⟨⟨l, j⟩, hj⟩ := y
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hy0
  refine ⟨⟨(l, j), by dsimp only at hj ⊢; omega⟩, ?_, fun Q => ?_⟩
  · have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
    have hy' : j + 1 + 1 = dep l := hy
    change (p : ℝ) ^ (j + 1) / (p : ℝ) ^ dep l * p = 1
    rw [← hy', div_mul_eq_mul_div, ← pow_succ, div_self (pow_ne_zero _ hp)]
  · rw [single_dsimp_only_omega l j 1 hj]
    exact single_one_eq_pderiv hy Q

end CoreLib.JetTheory.Jet.NSPred8
