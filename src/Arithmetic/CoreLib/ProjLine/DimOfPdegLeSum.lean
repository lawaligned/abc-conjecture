module

public import Arithmetic.CoreLib.ModP.MapPtEmbDef
public import Arithmetic.CoreLib.ProjLine.IInfPullbackSelMat
public import Arithmetic.CoreLib.ProjLine.PowCoeffTheorem

@[expose] public section

open Polynomial
open scoped BigOperators
noncomputable section
namespace CoreLib.ProjLine
namespace NSMemEqGt
open LatticeSystem.Sub FinSystem
variable {K : Type} [Field K] {M : FinSystem.{0} K} {ι κ : Type} [Fintype ι] [Fintype κ]

theorem actOn_mem_boxProd_eq (t : Matrix κ ι K) {S : M.Sub Unit} {x : ι → M.W} (hx : x ∈ (boxProd fun _ : ι => S).1) :
    actOn M.W t x ∈ (boxProd fun _ : κ => S).1 := by
  refine (mem_boxProd_one_iff_eq_gt_mem _ _).2 fun k => ?_
  have e : (fun _ : Unit => actOn M.W t x k) = ∑ i, t k i • fun _ : Unit => x i := by
    funext; simp [actOn_eq_sum_smul]
  rw [e]
  exact S.1.sum_mem fun i _ => S.1.smul_mem _ ((mem_boxProd_one_iff_eq_gt_mem _ _).1 hx i)

theorem mem_boxProd_eq_gt_one [DecidableEq ι] {t : Matrix ι ι K} (ht : t.det ≠ 0) {S : M.Sub Unit} {x : ι → M.W}
    (hx : actOn M.W t x ∈ (boxProd fun _ : ι => S).1) : x ∈ (boxProd fun _ : ι => S).1 := by
  have := actOn_mem_boxProd_eq t⁻¹ hx
  rwa [actOn_eq_actOn_mul, Matrix.nonsing_inv_mul t ht.isUnit, actOn_one_matrix_eq2] at this

theorem dimOf_eq_map_le_dimOf (t : Matrix κ ι K) (A : M.Sub ι) : dimOf (M := M) (A.map t) ≤ dimOf A := by
  rw [dimOf_eq_dimOf_map t A]
  exact le_add_of_nonneg_right (zero_le_dimOf _)

theorem dimOf_le_dimOf_eq (t : Matrix κ ι K) {A : M.Sub ι} {B Z : M.Sub κ} (h : A.map t ≤ B ⊔ Z) :
    dimOf A ≤ dimOf (M := M) (A ⊓ Z.pullback t) + dimOf B := by
  have h₁ := dimOf_eq_dimOf_map t A
  have h₂ := dimOf_eq_dimOf_map t (A ⊓ Z.pullback t)
  have h₃ := dimOf_add_dimOf_eq_dimOf_add_dimOf (M := M) (A.map t) Z
  have h₄ := dimOf_add_dimOf_eq_dimOf_add_dimOf B Z
  have h₅ := dimOf_le_dimOf2 (M := M) (sup_le h le_sup_right)
  have h₆ := zero_le_dimOf (B ⊓ Z)
  rw [pullback_map_eq_map, inf_assoc, inf_eq_right.2 (aux293 t (bot_le : ⊥ ≤ Z))] at h₂
  linarith

theorem le231 {g g' : Matrix (Fin 2) (Fin 2) K} (hg' : g'.det ≠ 0) {c : K} (h : g 0 = c • g' 0)
    {A : ℕ → M.Sub Unit} (hA : Monotone A) (e : ℕ) : ExistsFinFintypeEq.fn236 g A e ≤ ExistsFinFintypeEq.fn236 g' A e := by
  have hl : linFactor g 0 = C c * linFactor g' 0 := by simp [linFactor, h, mul_add, mul_assoc]
  have := ExistsFinFintypeEq.map_powCoeff_le2 g hg' LinearMap.id (e := e) (e' := e) id (fun _ _ hr => hA hr) fun i hi =>
    ⟨C c ^ i * linFactor g 1 ^ (e - 1 - i), ExistsFinFintypeEq.mul_degree_lt (m := 0) (by rw [← C_pow, natDegree_C]) (ExistsFinFintypeEq.linFactor_one_pow_sub g hi) le_rfl, by
      simp only [ExistsFinFintypeEq.linFactorZeroPowMulLinFactor, hl, mul_pow, LinearMap.id_apply, id]; ring⟩
  rwa [ExistsFinFintypeEq.powCoeff_linearMap_eq_one, LatticeSystem.Sub.map_one_matrix_eq] at this

theorem dimOf_le_sum_mem_dimOf_eq {a : fn2 M} {p : K × K} (hp : p ≠ 0)
    (h : ∀ e, (a (e + 1)).pullback (eqAddOne p.2 (-p.1) e) ≤ a e) (e : ℕ) :
    dimOf (a e) ≤ ∑ r ∈ Finset.range e, dimOf (M := M) ((a (r + 1)).map (binaryMonomials p (r + 1))) := by
  induction e with
  | zero => rw [eq250 (a 0) ⊥, dimOf_bot_sub_eq, Finset.sum_range_zero]
  | succ e ih =>
    rw [Finset.sum_range_succ, dimOf_eq_dimOf_map (binaryMonomials p (e + 1)), pullback_eq_tov747052_binaryMonomials hp, inf_comm, ← pullback_map_eq]
    linarith [dimOf_eq_map_le_dimOf (eqAddOne p.2 (-p.1) e) ((a (e + 1)).pullback (eqAddOne p.2 (-p.1) e)), dimOf_le_dimOf2 (h e)]

theorem binaryMonomials_mul_mulMatrix_eq_smul (s : K) {q : K[X]} {e e' : ℕ} (h : e + q.natDegree ≤ e') :
    binaryMonomials (s, 1) e' * mulMatrix q e e' = q.eval s • binaryMonomials (s, 1) e := by
  ext _ i
  have hd : (q * X ^ (i : ℕ)).natDegree < e' :=
    (natDegree_mul_le.trans (add_le_add le_rfl (natDegree_X_pow_le i))).trans_lt (by omega)
  have := eval_eq_sum_range' hd s
  rw [eval_mul, eval_pow, eval_X, Finset.sum_range] at this
  simp [Matrix.mul_apply, binaryMonomials, mulMatrix, this, mul_comm]

variable {k : ℕ} (D : Data2 M k)

def prodLinFactorZero (i : ℕ) : K[X] := ∏ v, linFactor (D.g v) 0 ^ i

theorem prod_mem_linFactor_zero (s : Finset (Fin k)) (i : ℕ) : (∏ v ∈ s, linFactor (D.g v) 0 ^ i).natDegree ≤ s.card * i :=
  (Polynomial.natDegree_prod_le _ _).trans
    ((Finset.sum_le_card_nsmul _ _ i fun _ _ => ExistsFinFintypeEq.linFactor_pow_natDegree_le _ 0 i).trans_eq (smul_eq_mul ..))

theorem prodLin_natDegree_le_mul (i : ℕ) : (prodLinFactorZero D i).natDegree ≤ k * i := by
  simpa [prodLinFactorZero] using prod_mem_linFactor_zero D Finset.univ i

def pdeg (S : M.Sub Unit) (i : ℕ) : fn2 M := fun e =>
  (D.fn138 (k * i + e) ⊓ boxProd fun _ => S).pullback (mulMatrix (prodLinFactorZero D i) e (k * i + e))

theorem mem_pdeg_one {S : M.Sub Unit} {i e : ℕ} {x : Fin e → M.W} (hS : x ∈ (boxProd fun _ => S).1)
    (hx : ∀ v, x ∈ (ExistsFinFintypeEq.fn236 (D.g v) (fun r => (D.z v).step (D.R v - (i + r : ℕ))) e).1) : x ∈ (pdeg D S i e).1 := by
  refine mem_pullback_one_iff_actOn_mem_one.2 ⟨NSDegNatDegree.mem_iInf_one_iff_mem_one.2 fun v => ?_, actOn_mem_boxProd_eq _ hS⟩
  refine ExistsFinFintypeEq.map_powCoeff_le2 (D.g v) (D.det v) (A' := fun r => (D.z v).step (D.R v - r))
    (LinearMap.mulLeft K (prodLinFactorZero D i)) (fun r => i + r) (fun r r' hr => (D.z v).anti ?_) (fun r hr => ?_)
    ⟨x, hx v, rfl⟩
  · exact sub_le_sub_left (by exact_mod_cast hr) _
  · have hd := prod_mem_linFactor_zero D (Finset.univ.erase v) i
    rw [Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ, Fintype.card_fin] at hd
    obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by have := v.2; omega⟩
    refine ⟨_, ExistsFinFintypeEq.mul_degree_lt hd (ExistsFinFintypeEq.linFactor_one_pow_sub (D.g v) hr) (by simp only [add_mul, add_tsub_cancel_right]; omega), ?_⟩
    rw [LinearMap.mulLeft_apply, prodLinFactorZero, ← Finset.mul_prod_erase _ _ (Finset.mem_univ v), ExistsFinFintypeEq.linFactorZeroPowMulLinFactor]
    ring

variable [Infinite K]

theorem aux194 : ∃ s : K, ∀ v, (linFactor (D.g v) 0).eval s ≠ 0 := by
  have h : ∏ v, linFactor (D.g v) 0 ≠ 0 := Finset.prod_ne_zero_iff.2 fun v _ h => D.det v (by
    have h₀ := congrArg (coeff · 0) h
    have h₁ := congrArg (coeff · 1) h
    simp only [linFactor, coeff_add, coeff_C_mul, coeff_X_zero, coeff_X_one, coeff_C_zero, coeff_zero, coeff_C_succ,
      mul_zero, zero_add, mul_one, add_zero] at h₀ h₁
    simp [Matrix.det_fin_two, h₀, h₁])
  obtain ⟨s, hs⟩ := (finite_setOfPred_isRoot h).exists_notMem
  rw [Set.mem_ofPred_eq, IsRoot, eval_prod] at hs
  exact ⟨s, fun v => Finset.prod_ne_zero_iff.1 hs v (Finset.mem_univ v)⟩

theorem dimOf_pdeg_le_sum (S : M.Sub Unit) (i : ℕ) {p : K × K} (hp : p ≠ 0) (e : ℕ) :
    dimOf (pdeg D S i e) ≤ ∑ r ∈ Finset.range e, dimOf (M := M) (S ⊓ (D.eqGtTheoremPred.eq20 p).step (D.eq_add - (k * i + r : ℕ))) := by
  obtain ⟨s, hs⟩ := aux194 D
  have hs₀ : ((s, 1) : K × K) ≠ 0 := by simp
  have hoff : D.Pred49 (-s, -1) := ⟨by simp, fun v h => hs v (by
    simp only [Data2.mulSum] at h
    simp only [linFactor, eval_add, eval_mul, eval_C, eval_X]
    linear_combination -h)⟩
  have hd := prodLin_natDegree_le_mul D i
  refine (dimOf_le_sum_mem_dimOf_eq hs₀ (fun e => ?_) e).trans (Finset.sum_le_sum fun r _ => ?_)
  · have comm : mulMatrix (prodLinFactorZero D i) (e + 1) (k * i + e + 1) * eqAddOne 1 (-s) e =
        eqAddOne 1 (-s) (k * i + e) * mulMatrix (prodLinFactorZero D i) e (k * i + e) := by
      have h₁ : (C (1 : K) * X + C (-s)).natDegree ≤ 1 := natDegree_linear_le
      simp only [eqAdd_eq_mulMatrix_mul, ExistsFinFintypeEq.mulMatrix_eq_powCoeff_mulLeft]
      rw [ExistsFinFintypeEq.powCoeff_mul_powCoeff_eq _ _ _ fun j hj => ExistsFinFintypeEq.mul_degree_lt h₁ (ExistsFinFintypeEq.pow_degree_lt hj) le_rfl,
        ExistsFinFintypeEq.powCoeff_mul_powCoeff_eq _ _ _ fun j hj => ExistsFinFintypeEq.mul_degree_lt hd (ExistsFinFintypeEq.pow_degree_lt hj) (by omega),
        ← LinearMap.mulLeft_mul, ← LinearMap.mulLeft_mul, mul_comm (prodLinFactorZero D i)]
    intro x hx
    have hx' : actOn M.W (eqAddOne 1 (-s) (k * i + e)) (actOn M.W (mulMatrix (prodLinFactorZero D i) e (k * i + e)) x) ∈
        (D.fn138 (k * i + e + 1) ⊓ boxProd fun _ => S).1 := by
      rw [actOn_eq_actOn_mul, ← comm, ← actOn_eq_actOn_mul]
      exact hx
    exact ⟨(D.add_one_pullback_eqAdd2 (α := 1) (β := -s) hoff _).le hx'.1, (fn2.isSaturated_eq_gt_boxProd_fin_eq_gt S 1 (-s) _ (by simp)).le hx'.2⟩
  · let 𝔟 := (D.theoremPredEq (k * i + r + 1)).aux41 (SatIsSaturatedNamespace.const S)
    have h₁ : (pdeg D S i (r + 1)).map (binaryMonomials (s, 1) (r + 1)) ≤ 𝔟.eq20 (s, 1) := by
      have hc : (prodLinFactorZero D i).eval s ≠ 0 := by
        rw [prodLinFactorZero, eval_prod]
        exact Finset.prod_ne_zero_iff.2 fun v _ => by rw [eval_pow]; exact pow_ne_zero _ (hs v)
      rw [← map_smul_eq_map2 hc.isUnit, ← binaryMonomials_mul_mulMatrix_eq_smul s (e' := k * i + (r + 1)) (by omega), ← LatticeSystem.Sub.map_eq_map_mul]
      refine le_iSup_of_le (k * i + r + 1) (map_le_map2 _ ((pullback_map_le _ _).trans ?_))
      exact inf_le_inf_right _ (D.le_add16 le_rfl)
    have h₂ : 𝔟.eq20 p ≤ S ⊓ (D.eqGtTheoremPred.eq20 p).step (D.eq_add - (k * i + r : ℕ)) := by
      refine le_inf ((SatIsSaturatedNamespace.le244 (fun _ => inf_le_right) p).trans_eq (SatIsSaturatedNamespace.const_eq S p)) ?_
      have : D.fn248 (D.eq_add - (k * i + r : ℕ)) = k * i + r + 1 := by
        rw [Data2.fn248, Int.ceil_sub_natCast, Int.ceil_natCast]
        omega
      rw [Data2.step_eq_theoremPred, this]
      exact SatIsSaturatedNamespace.le244 (fun _ => inf_le_left) p
    exact (dimOf_le_dimOf2 h₁).trans (((𝔟.dimOf_eq3 hs₀).trans (𝔟.dimOf_eq3 hp).symm).trans_le (dimOf_le_dimOf2 h₂))

end NSMemEqGt
end CoreLib.ProjLine
