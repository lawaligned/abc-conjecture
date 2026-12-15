module

public import Arithmetic.CoreLib.ProjLine.MapEqAddLe

@[expose] public section

open Polynomial
open scoped BigOperators
noncomputable section
namespace CoreLib
namespace ProjLine
namespace ExistsFinFintypeEq
variable {K : Type} [Field K] {M : FinSystem.{0} K}

theorem degree_lt {f : K[X]} {e : ℕ} (h : f.natDegree < e) : f.degree < e :=
  degree_le_natDegree.trans_lt (by exact_mod_cast h)

theorem degree_lt2 {f : K[X]} {e : ℕ} (h : f ≠ 0 → f.natDegree < e) : f.degree < e := by
  rcases eq_or_ne f 0 with rfl | hf
  · exact WithBot.bot_lt_coe e
  · exact degree_lt (h hf)

theorem mul_degree_lt {u f : K[X]} {e m e' : ℕ} (hu : u.natDegree ≤ m) (hf : f.degree < e) (h : e + m ≤ e') :
    (u * f).degree < e' := degree_lt2 fun x2 => by
  have := (natDegree_lt_iff_degree_lt (right_ne_zero_of_mul x2)).2 hf
  have := natDegree_mul_le (p := u) (q := f)
  omega

theorem pow_degree_lt {i e : ℕ} (h : i < e) : (X ^ i : K[X]).degree < e := degree_lt (by simpa using h)

theorem linFactor_natDegree_le_one (g : Matrix (Fin 2) (Fin 2) K) (i : Fin 2) : (linFactor g i).natDegree ≤ 1 := natDegree_linear_le

theorem linFactor_pow_natDegree_le (g : Matrix (Fin 2) (Fin 2) K) (i : Fin 2) (n : ℕ) : (linFactor g i ^ n).natDegree ≤ n := by
  simpa using natDegree_pow_le_of_le n (linFactor_natDegree_le_one g i)

def linFactorZeroPowMulLinFactor (g : Matrix (Fin 2) (Fin 2) K) (e j : ℕ) : K[X] := linFactor g 0 ^ j * linFactor g 1 ^ (e - 1 - j)

theorem linFactor_one_pow_sub (g : Matrix (Fin 2) (Fin 2) K) {e j : ℕ} (h : j < e) : (linFactor g 1 ^ (e - 1 - j)).degree < (e - j : ℕ) :=
  degree_lt (by have := linFactor_pow_natDegree_le g 1 (e - 1 - j); omega)

theorem linFactor_degree_lt (g : Matrix (Fin 2) (Fin 2) K) {e j : ℕ} (h : j < e) : (linFactorZeroPowMulLinFactor g e j).degree < e :=
  mul_degree_lt (linFactor_pow_natDegree_le g 0 j) (linFactor_one_pow_sub g h) (by omega)

theorem eq_sum_smul_linFactor {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) {e : ℕ} {f : K[X]} (hf : f.degree < e) :
    ∃ c : Fin e → K, f = ∑ j, c j • linFactorZeroPowMulLinFactor g e j := by
  have hu : IsUnit (linFactorZeroPow g e).det := (linFactor_det_ne_zero hg e).isUnit
  refine ⟨(linFactorZeroPow g e)⁻¹.mulVec fun i => f.coeff i, ?_⟩
  ext n
  rw [finsetSum_coeff]
  rcases lt_or_ge n e with hn | hn
  · have : (linFactorZeroPow g e).mulVec ((linFactorZeroPow g e)⁻¹.mulVec fun i => f.coeff i) ⟨n, hn⟩ = f.coeff n := by
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hu, Matrix.one_mulVec]
    rw [← this, Matrix.mulVec, dotProduct]
    exact Finset.sum_congr rfl fun j _ => by simp [linFactorZeroPow, linFactorZeroPowMulLinFactor, mul_comm]
  · rw [(degree_lt_iff_coeff_zero f e).1 hf n hn]
    exact (Finset.sum_eq_zero fun j _ => by
      rw [coeff_smul, (degree_lt_iff_coeff_zero _ e).1 (linFactor_degree_lt g j.2) n hn, smul_zero]).symm

def fn118 (e : ℕ) (f : K[X]) (w : M.W) : Fin e → M.W := fun r => f.coeff r • w
def powCoeffTheorem (T : K[X] →ₗ[K] K[X]) (e e' : ℕ) : Matrix (Fin e') (Fin e) K := fun r i => (T (X ^ (i : ℕ))).coeff r

theorem smul_eq_smul13 (e : ℕ) (c : K) (f : K[X]) (w : M.W) : fn118 e (c • f) w = c • fn118 e f w := by
  funext r; simp [fn118, mul_smul]
theorem sum_mem_eq_sum5 {J : Type*} (s : Finset J) (e : ℕ) (f : J → K[X]) (w : M.W) :
    fn118 e (∑ j ∈ s, f j) w = ∑ j ∈ s, fn118 e (f j) w := by
  funext r; simp [fn118, finsetSum_coeff, Finset.sum_smul]

theorem mulMatrix_eq_powCoeff_mulLeft (u : K[X]) (e e' : ℕ) : mulMatrix u e e' = powCoeffTheorem (LinearMap.mulLeft K u) e e' := rfl

theorem sum_fin_pow_coeff (T : K[X] →ₗ[K] K[X]) {e : ℕ} {f : K[X]} (hf : f.degree < e) (r : ℕ) :
    ∑ i : Fin e, (T (X ^ (i : ℕ))).coeff r * f.coeff i = (T f).coeff r := by
  have : f = ∑ i : Fin e, f.coeff i • X ^ (i : ℕ) := by
    rw [sum_fin (fun i a => a • (X : K[X]) ^ i) (by simp) hf]
    simpa only [smul_eq_C_mul] using (sum_C_mul_X_pow_eq f).symm
  conv_rhs => rw [this]
  simp [finsetSum_coeff, mul_comm]

theorem actOn_powCoeff_eq (T : K[X] →ₗ[K] K[X]) {e : ℕ} (e' : ℕ) {f : K[X]} (hf : f.degree < e) (w : M.W) :
    actOn M.W (powCoeffTheorem T e e') (fn118 e f w) = fn118 e' (T f) w := by
  funext r
  simp only [actOn_eq_sum_smul, powCoeffTheorem, fn118, ← mul_smul, ← Finset.sum_smul, sum_fin_pow_coeff T hf]

theorem powCoeff_mul_powCoeff_eq (S T : K[X] →ₗ[K] K[X]) {e e' : ℕ} (e'' : ℕ) (h : ∀ i < e, (T (X ^ i)).degree < e') :
    powCoeffTheorem S e' e'' * powCoeffTheorem T e e' = powCoeffTheorem (S ∘ₗ T) e e'' := by
  ext r i
  exact sum_fin_pow_coeff S (h i i.2) r

theorem map_powCoeff_map_powCoeff (S T : K[X] →ₗ[K] K[X]) {e e' : ℕ} (e'' : ℕ) (h : ∀ i < e, (T (X ^ i)).degree < e')
    (A : M.Sub (Fin e)) : (A.map (powCoeffTheorem T e e')).map (powCoeffTheorem S e' e'') = A.map (powCoeffTheorem (S ∘ₗ T) e e'') := by
  rw [LatticeSystem.Sub.map_eq_map_mul, powCoeff_mul_powCoeff_eq S T e'' h]

theorem map_mulMatrix_map_mulMatrix (u v : K[X]) {e e' : ℕ} (e'' : ℕ) (h : e + u.natDegree ≤ e') (A : M.Sub (Fin e)) :
    (A.map (mulMatrix u e e')).map (mulMatrix v e' e'') = A.map (mulMatrix (v * u) e e'') := by
  rw [mulMatrix_eq_powCoeff_mulLeft, mulMatrix_eq_powCoeff_mulLeft, mulMatrix_eq_powCoeff_mulLeft, map_powCoeff_map_powCoeff _ _ _ fun i hi => mul_degree_lt le_rfl (pow_degree_lt hi) h,
    LinearMap.mulLeft_mul]

theorem powCoeff_linearMap_eq_one (e : ℕ) : powCoeffTheorem (LinearMap.id : K[X] →ₗ[K] K[X]) e e = 1 := by
  ext r i
  simp [powCoeffTheorem, coeff_X_pow, Matrix.one_apply, Fin.val_inj]

theorem powCoeff_sum_mem_eq {J : Type*} (s : Finset J) (T : J → K[X] →ₗ[K] K[X]) (e e' : ℕ) :
    powCoeffTheorem (∑ j ∈ s, T j) e e' = ∑ j ∈ s, powCoeffTheorem (T j) e e' := by
  ext r i
  simp [powCoeffTheorem, finsetSum_coeff, Matrix.sum_apply]

theorem actOn_sum_mem_eq_sum_mem_actOn {ι κ J : Type} [Fintype ι] (s : Finset J) (t : J → Matrix κ ι K) (x : ι → M.W) :
    actOn M.W (∑ j ∈ s, t j) x = ∑ j ∈ s, actOn M.W (t j) x := by
  funext r
  simp only [actOn_eq_sum_smul, Matrix.sum_apply, Finset.sum_smul, Finset.sum_apply]
  exact Finset.sum_comm

theorem actOn_linFactor_eq_sum (g : Matrix (Fin 2) (Fin 2) K) (e : ℕ) (x : Fin e → M.W) :
    actOn M.W (linFactorZeroPow g e) x = ∑ i : Fin e, fn118 e (linFactorZeroPowMulLinFactor g e i) (x i) := by
  funext r
  simp only [actOn_eq_sum_smul, Finset.sum_apply]
  rfl

def fn236 (g : Matrix (Fin 2) (Fin 2) K) (A : ℕ → M.Sub Unit) (e : ℕ) : M.Sub (Fin e) :=
  (boxProd fun j : Fin e => A j).map (linFactorZeroPow g e)

theorem one_eq_boxProd_fin (A : ℕ → M.Sub Unit) (e : ℕ) : fn236 1 A e = boxProd fun j : Fin e => A j := by
  rw [fn236, linFactor_one_matrix_fin_eq_one, LatticeSystem.Sub.map_one_matrix_eq]

theorem linFactor_mem_one (g : Matrix (Fin 2) (Fin 2) K) (A : ℕ → M.Sub Unit) {e j : ℕ} (hj : j < e) {w : M.W}
    (hw : (fun _ => w) ∈ (A j).1) : fn118 e (linFactorZeroPowMulLinFactor g e j) w ∈ (fn236 g A e).1 := by
  refine ⟨Pi.single ⟨j, hj⟩ w, (mem_boxProd_one_iff_eq_gt_mem _ _).2 fun i => ?_, ?_⟩
  · by_cases h : i = ⟨j, hj⟩
    · simpa [h] using hw
    · rw [Pi.single_eq_of_ne h]; exact (A i).1.zero_mem
  · rw [actOn_linFactor_eq_sum, Finset.sum_eq_single ⟨j, hj⟩ (fun i _ h => ?_) (by simp), Pi.single_eq_same]
    funext r; simp [fn118, h]

theorem linFactor_zero_pow_mul_mem_one {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) (A : ℕ → M.Sub Unit) {e i : ℕ} {w : M.W}
    (hw : ∀ r, i ≤ r → (fun _ => w) ∈ (A r).1) {f : K[X]} (hf : f.degree < (e - i : ℕ)) :
    fn118 e (linFactor g 0 ^ i * f) w ∈ (fn236 g A e).1 := by
  obtain ⟨c, rfl⟩ := eq_sum_smul_linFactor hg hf
  rw [Finset.mul_sum, sum_mem_eq_sum5]
  refine Submodule.sum_mem _ fun j _ => ?_
  have hj := j.2
  have : linFactor g 0 ^ i * linFactorZeroPowMulLinFactor g (e - i) j = linFactorZeroPowMulLinFactor g e (i + j) := by
    rw [linFactorZeroPowMulLinFactor, linFactorZeroPowMulLinFactor, pow_add, mul_assoc, show e - i - 1 - j = e - 1 - (i + j) by omega]
  rw [mul_smul_comm, smul_eq_smul13, this]
  exact Submodule.smul_mem _ _ (linFactor_mem_one g A (by omega) (hw _ (by omega)))

theorem map_powCoeff_le (g : Matrix (Fin 2) (Fin 2) K) (A : ℕ → M.Sub Unit) (T : K[X] →ₗ[K] K[X]) {e e' : ℕ}
    {B : M.Sub (Fin e')} (h : ∀ i < e, ∀ w, (fun _ => w) ∈ (A i).1 → fn118 e' (T (linFactorZeroPowMulLinFactor g e i)) w ∈ B.1) :
    (fn236 g A e).map (powCoeffTheorem T e e') ≤ B := by
  rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
  rw [actOn_linFactor_eq_sum, map_sum]
  refine Submodule.sum_mem _ fun i _ => ?_
  rw [actOn_powCoeff_eq T e' (linFactor_degree_lt g i.2)]
  exact h i i.2 _ ((mem_boxProd_one_iff_eq_gt_mem _ _).1 hx i)

theorem map_powCoeff_le2 (g : Matrix (Fin 2) (Fin 2) K) {g' : Matrix (Fin 2) (Fin 2) K} (hg' : g'.det ≠ 0)
    {A A' : ℕ → M.Sub Unit} (T : K[X] →ₗ[K] K[X]) {e e' : ℕ} (σ : ℕ → ℕ) (hA : ∀ i r, σ i ≤ r → A i ≤ A' r)
    (h : ∀ i < e, ∃ f : K[X], f.degree < (e' - σ i : ℕ) ∧ T (linFactorZeroPowMulLinFactor g e i) = linFactor g' 0 ^ σ i * f) :
    (fn236 g A e).map (powCoeffTheorem T e e') ≤ fn236 g' A' e' := by
  refine map_powCoeff_le g A T fun i hi w hw => ?_
  obtain ⟨f, hf, e⟩ := h i hi
  rw [e]
  exact linFactor_zero_pow_mul_mem_one hg' A' (fun r hr => hA i r hr hw) hf

theorem map_mulMatrix_one_le {a : fn2 M} (h : a.MapEqAddLe) {e e' : ℕ} (he : e ≤ e') : (a e).map (mulMatrix 1 e e') ≤ a e' := by
  induction e', he using Nat.le_induction with
  | base => rw [mulMatrix_eq_powCoeff_mulLeft, LinearMap.mulLeft_one, powCoeff_linearMap_eq_one, LatticeSystem.Sub.map_one_matrix_eq]
  | succ n hn ih =>
    have := (LatticeSystem.Sub.map_le_map2 _ ih).trans (h 0 1 n)
    rw [eqAdd_eq_mulMatrix_mul, map_mulMatrix_map_mulMatrix _ _ _ (by simpa using hn)] at this
    simpa using this

theorem map_mulMatrix_pow_le {a : fn2 M} (h : a.MapEqAddLe) (i : ℕ) {e e' : ℕ} (he : e + i ≤ e') :
    (a e).map (mulMatrix (X ^ i) e e') ≤ a e' := by
  induction i generalizing e with
  | zero => simpa using map_mulMatrix_one_le h he
  | succ i ih =>
    have := (LatticeSystem.Sub.map_le_map2 _ (h 1 0 e)).trans (ih (e := e + 1) (by omega))
    rw [eqAdd_eq_mulMatrix_mul, map_mulMatrix_map_mulMatrix _ _ _ (by simp)] at this
    simpa [pow_succ] using this

theorem map_mulMatrix_le2 {a : fn2 M} (h : a.MapEqAddLe) {u : K[X]} {e e' : ℕ} (he : e + u.natDegree ≤ e') :
    (a e).map (mulMatrix u e e') ≤ a e' := by
  have : mulMatrix u e e' = ∑ i ∈ Finset.range (u.natDegree + 1), u.coeff i • mulMatrix (X ^ i) e e' := by
    ext r j
    conv_lhs => rw [mulMatrix, u.as_sum_range_C_mul_X_pow, Finset.sum_mul, finsetSum_coeff]
    simp [Matrix.sum_apply, mulMatrix, mul_assoc]
  rintro _ ⟨x, hx, rfl⟩
  rw [this, actOn_sum_mem_eq_sum_mem_actOn]
  refine Submodule.sum_mem _ fun i hi => ?_
  rw [smul_eq_smul40]
  exact Submodule.smul_mem _ _ (map_mulMatrix_pow_le h i (by have := Finset.mem_range.1 hi; omega) ⟨x, hx, rfl⟩)

end ExistsFinFintypeEq
end ProjLine
end CoreLib
