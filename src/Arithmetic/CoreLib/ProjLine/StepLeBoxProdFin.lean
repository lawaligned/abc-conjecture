module

public import Arithmetic.CoreLib.ProjLine.MapEndLeAndAdd
public import Arithmetic.CoreLib.ProjLine.PowCoeffTheorem
import Arithmetic.CoreLib.ProjLine.EqIInfEqGt

@[expose] public section

open Polynomial
open scoped NNReal BigOperators
noncomputable section
namespace CoreLib
namespace ProjLine
namespace ExistsFinFintypeEq
variable {K : Type} [Field K] {M : FinSystem.{0} K} {k : ℕ}

theorem hasseDeriv_add_one_mul (j : ℕ) (f : K[X]) :
    hasseDeriv (j + 1) (X * f) = X * hasseDeriv (j + 1) f + hasseDeriv j f := by
  ext n
  rcases n with _ | n
  · simp [hasseDeriv_coeff]
  · rw [coeff_add, coeff_X_mul, hasseDeriv_coeff, hasseDeriv_coeff, hasseDeriv_coeff, ← add_assoc, coeff_X_mul,
      Nat.choose_succ_succ' (n + 1 + j) j, show n + (j + 1) = n + 1 + j by ring, Nat.cast_add]
    ring

theorem hasseDeriv_add_one_mul_add_mul_eq (α β : K) (j : ℕ) (f : K[X]) : hasseDeriv (j + 1) ((C α * X + C β) * f) =
    (C α * X + C β) * hasseDeriv (j + 1) f + C α * hasseDeriv j f := by
  rw [add_mul, mul_assoc, map_add, ← smul_eq_C_mul, ← smul_eq_C_mul, map_smul, map_smul, hasseDeriv_add_one_mul,
    smul_eq_C_mul, smul_eq_C_mul]
  ring

theorem mul_add_pow_dvd (α β : K) (i j : ℕ) (f : K[X]) :
    (C α * X + C β) ^ i ∣ (C α * X + C β) ^ j * hasseDeriv j ((C α * X + C β) ^ i * f) := by
  induction i generalizing j with
  | zero => simp
  | succ i ih =>
    rcases j with _ | j
    · simp
    rw [pow_succ' _ i, mul_assoc, hasseDeriv_add_one_mul_add_mul_eq, mul_add]
    refine dvd_add ?_ ?_
    · rw [mul_left_comm]
      exact mul_dvd_mul_left _ (ih (j + 1))
    · rw [pow_succ' _ j, mul_assoc, mul_left_comm _ (C α)]
      exact mul_dvd_mul_left _ (dvd_mul_of_dvd_right (ih j) _)

def mulLeftProdMem (D : Data2 M k) (v₀ : Fin k) (j : ℕ) : K[X] →ₗ[K] K[X] :=
  LinearMap.mulLeft K ((∏ v ∈ Finset.univ.erase v₀, linFactor (D.g v) 0) ^ j) ∘ₗ hasseDeriv j

theorem mulLeft_eq_prod_mem (D : Data2 M k) (v₀ : Fin k) (j : ℕ) (f : K[X]) :
    mulLeftProdMem D v₀ j f = (∏ v ∈ Finset.univ.erase v₀, linFactor (D.g v) 0) ^ j * hasseDeriv j f := rfl

theorem mulLeft_degree_lt_add (D : Data2 M k) (hk : 2 ≤ k) (v₀ : Fin k) (j : ℕ) {f : K[X]} {e : ℕ} (hf : f.degree < e) :
    (mulLeftProdMem D v₀ j f).degree < (e + j * (k - 2) : ℕ) := degree_lt2 fun h6 => by
  have h₀ : hasseDeriv j f ≠ 0 := right_ne_zero_of_mul h6
  have h₁ : j ≤ f.natDegree := not_lt.1 fun h => h₀ (hasseDeriv_eq_zero_of_lt_natDegree f j h)
  have h₂ : f.natDegree < e := (natDegree_lt_iff_degree_lt (by rintro rfl; simp at h₀)).2 hf
  have h₃ : (∏ v ∈ Finset.univ.erase v₀, linFactor (D.g v) 0).natDegree ≤ k - 2 + 1 := by
    refine (natDegree_prod_le _ _).trans ((Finset.sum_le_card_nsmul _ _ 1 fun v _ => linFactor_natDegree_le_one _ 0).trans ?_)
    simp only [Finset.card_erase_of_mem (Finset.mem_univ v₀), Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    omega
  have h₄ := natDegree_pow_le_of_le j h₃
  have h₅ := natDegree_hasseDeriv_le f j
  refine natDegree_mul_le.trans_lt ?_
  rw [mul_add] at h₄
  omega

section Normal
variable (D : Data2 M k) (hk : 2 ≤ k) {v₀ : Fin k} (h₀ : D.g v₀ 0 0 = 0)
include hk h₀

theorem map_powCoeff_mulLeft_add (j e : ℕ) :
    (D.fn138 e).map (powCoeffTheorem (mulLeftProdMem D v₀ j) e (e + j * (k - 2))) ≤ D.fn138 (e + j * (k - 2)) := by
  rw [eq_iInf_eq_gt, eq_iInf_eq_gt]
  refine le_iInf fun v => (LatticeSystem.Sub.map_le_map2 _ (iInf_le _ v)).trans (map_powCoeff_le2 _ (D.det v) _ id
    (fun i r h => (D.z v).anti (sub_le_sub_left (Nat.cast_le.2 h) _)) fun i hi => ?_)
  rcases eq_or_ne v v₀ with rfl | fn94
  · refine ⟨mulLeftProdMem D v j (linFactor (D.g v) 1 ^ (e - 1 - i)),
      (mulLeft_degree_lt_add D hk v j (linFactor_one_pow_sub _ hi)).trans_le (Nat.cast_le.2 (by simp only [id]; omega)), ?_⟩
    rw [linFactorZeroPowMulLinFactor, linFactor, h₀, C_0, zero_mul, zero_add, ← C_pow, id, ← smul_eq_C_mul, map_smul, smul_eq_C_mul, C_pow]
  · have ha : D.g v 0 0 ≠ 0 := fun h => D.field16 fn94 (by rw [h, h₀, zero_mul, mul_zero])
    obtain ⟨f, hf⟩ : linFactor (D.g v) 0 ^ i ∣ mulLeftProdMem D v₀ j (linFactorZeroPowMulLinFactor (D.g v) e i) :=
      (mul_add_pow_dvd _ _ i j _).trans (mul_dvd_mul_right
        (pow_dvd_pow_of_dvd (Finset.dvd_prod_of_mem _ (Finset.mem_erase.2 ⟨fn94, Finset.mem_univ v⟩)) j) _)
    refine ⟨f, degree_lt2 fun h6 => ?_, hf⟩
    have deg : (linFactor (D.g v) 0).natDegree = 1 := natDegree_linear ha
    have hl : linFactor (D.g v) 0 ^ i ≠ 0 := pow_ne_zero i (by rintro h; simp [h] at deg)
    have := (natDegree_lt_iff_degree_lt (hf ▸ mul_ne_zero hl h6)).2 (mulLeft_degree_lt_add D hk v₀ j (linFactor_degree_lt (D.g v) hi))
    rw [hf, natDegree_mul hl h6, natDegree_pow, deg] at this
    simp only [id]
    omega

theorem le_boxProd_fin_eq_gt (hoff : D.Pred49 (0, 1)) (e : ℕ) :
    D.fn138 e ≤ boxProd fun j : Fin e => (D.fn138 (e + j * (k - 2))).map (binaryMonomials (0, 1) _) := by
  intro x hx
  refine (mem_boxProd_one_iff_eq_gt_mem _ _).2 fun j => ?_
  have hc : (∏ v ∈ Finset.univ.erase v₀, D.g v 0 1) ^ (j : ℕ) ≠ 0 :=
    pow_ne_zero _ (Finset.prod_ne_zero_iff.2 fun v _ => by simpa [Data2.mulSum] using hoff.2 v)
  have hpos : 0 < e + j * (k - 2) := by have := j.2; omega
  refine (Submodule.smul_mem_iff _ hc).1 ⟨_, map_powCoeff_mulLeft_add D hk h₀ j e ⟨x, hx, rfl⟩, funext fun _ => ?_⟩
  rw [actOn_eq_sum_smul, Finset.sum_eq_single ⟨0, hpos⟩ (fun r _ h => ?_) (by simp), actOn_eq_sum_smul,
    Finset.sum_eq_single j (fun i _ h => ?_) (by simp)]
  · rw [powCoeffTheorem, mulLeft_eq_prod_mem, mul_coeff_zero, hasseDeriv_coeff, coeff_zero_eq_eval_zero]
    simp [binaryMonomials, eval_prod, linFactor]
  · simp [powCoeffTheorem, mulLeft_eq_prod_mem, hasseDeriv_coeff, coeff_X_pow, Fin.val_inj, h.symm]
  · have : (r : ℕ) ≠ 0 := fun h' => h (Fin.ext h')
    simp [binaryMonomials, this]
end Normal

theorem addOne_le (D : Data2 M k) {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) (h₁ : g 0 1 = 0)
    {A : ℕ → M.Sub Unit} (hA : Monotone A) {e e' : ℕ} (he : e ≤ e') (h : D.fn138 e ≤ boxProd fun j : Fin e => A j) :
    D.addOne e e' ≤ fn236 g A e' := by
  have hc : g 0 0 ≠ 0 := fun h0 => hg (by simp [Matrix.det_fin_two, h0, h₁])
  refine iSup_le fun i => (LatticeSystem.Sub.map_le_map2 _ (h.trans_eq (one_eq_boxProd_fin A e).symm)).trans ?_
  refine map_powCoeff_le2 1 hg (LinearMap.mulLeft K (X ^ (i : ℕ))) id (fun _ _ h => hA h) fun r hr =>
    ⟨((g 0 0)⁻¹ ^ r) • X ^ (i : ℕ), (degree_smul_le _ _).trans_lt (pow_degree_lt ?_), ?_⟩
  · have := i.2
    simp only [id]
    omega
  · have : (C (g 0 0) : K[X]) ^ r * C (g 0 0)⁻¹ ^ r = 1 := by rw [← mul_pow, ← C_mul, mul_inv_cancel₀ hc, C_1, one_pow]
    simp only [LinearMap.mulLeft_apply, linFactorZeroPowMulLinFactor, linFactor, h₁, id, smul_eq_C_mul, C_pow]
    simp only [Matrix.one_apply_eq, C_1, one_mul, ne_eq, zero_ne_one, not_false_eq_true, Matrix.one_apply_ne, C_0,
      add_zero, one_ne_zero, zero_mul, zero_add, one_pow, mul_one, mul_pow]
    linear_combination (-X ^ r * X ^ (i : ℕ)) * this

theorem map_truncMul_le_boxProd {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) (A : ℕ → M.Sub Unit) {q e : ℕ} (h : q ≤ e) :
    (fn236 g A e).map (truncMulInv g q e) ≤ boxProd fun j : Fin q => A j := by
  have : truncMulInv g q e * linFactorZeroPow g e = trunc K q e :=
    Matrix.nonsing_inv_mul_cancel_right _ _ (linFactor_det_ne_zero hg e).isUnit
  rw [fn236, LatticeSystem.Sub.map_eq_map_mul, this]
  rintro _ ⟨x, hx, rfl⟩
  refine (mem_boxProd_one_iff_eq_gt_mem _ _).2 fun j => ?_
  rw [actOn_eq_sum_smul, Finset.sum_eq_single (j.castLE h) (fun i _ h => ?_) (by simp)]
  · simpa [trunc] using (mem_boxProd_one_iff_eq_gt_mem _ _).1 hx (j.castLE h)
  · rw [trunc, ite_eq_right fun h' => h (Fin.ext h'.symm), zero_smul]

theorem sub_eq_add2 (D : Data2 M k) {β : ℝ} (h : D.fn248 β ≠ 0) (n : ℕ) : D.fn248 (β - n) = D.fn248 β + n := by
  simp only [Data2.fn248, Int.ceil_sub_natCast] at h ⊢
  omega

variable [Infinite K]
theorem step_le_boxProd_fin_eq_gt_zero (D : Data2 M k) (hk : 2 ≤ k) {v₀ : Fin k} (h₀ : D.g v₀ 0 0 = 0) (hoff : D.Pred49 (0, 1))
    {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) (h₁ : g 0 1 = 0) (β : ℝ) (q : ℕ) : (D.eqGtTheoremPred.step β).fn125 g q ≤
      boxProd fun j : Fin q => (D.eqGtTheoremPred.eq20 (0, 1)).step (β - (j : ℕ) * (k - 2 : ℝ)) := by
  have hc : g 0 0 ≠ 0 := fun h0 => hg (by simp [Matrix.det_fin_two, h0, h₁])
  have p3 : D.Pred49 (subZeroOne g) :=
    ⟨by simp [subZeroOne, hc], fun v => by simpa [Data2.mulSum, subZeroOne, h₁, hc] using hoff.2 v⟩
  refine (D.addOne_add_map_truncMul hg p3 (D.fn248 β) q q le_rfl).ge.trans ?_
  rcases eq_or_ne (D.fn248 β) 0 with h | h
  · rw [h, LatticeSystem.Sub.map_le_iff_le_pullback]
    refine iSup_le fun i => ?_
    rintro _ ⟨x, -, rfl⟩
    rw [Subsingleton.elim x 0, map_zero]
    exact zero_mem _
  have mono : Monotone fun j : ℕ => (D.fn138 (D.fn248 β + j * (k - 2))).map (binaryMonomials (0, 1) _) := fun i j h =>
    D.monotone_eq_gt_map_binaryMonomials hoff.1 (Nat.add_le_add_left (Nat.mul_le_mul_right _ h) _)
  refine (LatticeSystem.Sub.map_le_map2 _ (addOne_le D hg h₁ mono (Nat.le_add_right _ q) (le_boxProd_fin_eq_gt D hk h₀ hoff _))).trans
    ((map_truncMul_le_boxProd hg _ (Nat.le_add_left q _)).trans (boxProd_le_boxProd fun j => ?_))
  rw [Data2.step_eq_theoremPred, D.theoremPred_eq_map_binaryMonomials2 _ hoff, ← sub_eq_add2 D h, Nat.cast_mul, Nat.cast_sub hk, Nat.cast_ofNat]

theorem step_le_boxProd_fin (D : Data2 M k) (hk : 2 ≤ k) {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0)
    (hoff : D.Pred49 (subZeroOne g)) (β : ℝ) (q : ℕ) : (D.eqGtTheoremPred.step β).fn125 g q ≤
      boxProd fun j : Fin q => (D.eqGtTheoremPred.eq20 (subZeroOne g)).step (β - (j : ℕ) * (k - 2 : ℝ)) := by
  let v₀ : Fin k := ⟨0, by omega⟩
  let γ : Matrix (Fin 2) (Fin 2) K := !![D.g v₀ 0 1, -g 0 1; -D.g v₀ 0 0, g 0 0]
  have row : ∀ (a : Matrix (Fin 2) (Fin 2) K) j, (a * γ) 0 j = a 0 0 * γ 0 j + a 0 1 * γ 1 j := fun a j => by
    rw [Matrix.mul_apply, Fin.sum_univ_two]
  have hγ : γ.det ≠ 0 := fun h => hoff.2 v₀ (by
    simp only [γ, Matrix.det_fin_two_of] at h
    simp only [Data2.mulSum, subZeroOne]
    linear_combination h)
  have field16 : Pairwise fun v w => (D.g v * γ) 0 0 * (D.g w * γ) 0 1 ≠ (D.g v * γ) 0 1 * (D.g w * γ) 0 0 :=
    fun v w h e => D.field16 h (mul_right_cancel₀ hγ (by
      simp only [row] at e
      rw [Matrix.det_fin_two]
      linear_combination e))
  let E : Data2 M k := ⟨fun v => D.g v * γ, fun v => by rw [Matrix.det_mul]; exact mul_ne_zero (D.det v) hγ, field16,
    D.z, D.R, D.int⟩
  have fib : E.eqGtTheoremPred.eq20 (0, 1) = D.eqGtTheoremPred.eq20 (subZeroOne g) := by
    rw [eq_zero_mul_one D E γ hγ (fun _ => rfl) rfl]
    simp [γ, subZeroOne]
  have fn125 : (E.eqGtTheoremPred.step β).fn125 (g * γ) q = (D.eqGtTheoremPred.step β).fn125 g q := by
    rw [step_eq_step10 D E (Matrix.GeneralLinearGroup.mkOfDetNeZero γ hγ) (fun _ => rfl) rfl]
    exact SatIsSaturatedNamespace.mul_eq15 _ _ g q
  rw [← fib, ← fn125]
  refine step_le_boxProd_fin_eq_gt_zero E hk (v₀ := v₀) ?_ ⟨by simp, fun v => ?_⟩
    (by rw [Matrix.det_mul]; exact mul_ne_zero hg hγ) ?_ β q
  · simp [E, row, γ, mul_comm]
  · simpa [E, row, γ, Data2.mulSum, subZeroOne] using hoff.2 v
  · simp [row, γ, mul_comm]

end ExistsFinFintypeEq
end ProjLine
end CoreLib
