module

public import Arithmetic.CoreLib.ProjLine.PowCoeffTheorem

@[expose] public section

open Polynomial
open scoped BigOperators
noncomputable section
namespace CoreLib
namespace ProjLine
namespace ExistsFinFintypeEq
variable {K : Type} [Field K] {M : FinSystem.{0} K} {q : ℕ}

def basisMonomialsConstrEq (K : Type) [Field K] (q r : ℕ) : K[X] →ₗ[K] K[X] :=
  (basisMonomials K).constr K fun i => if i % q = r then X ^ (i / q) else 0
def mulLeftPowComp (K : Type) [Field K] (q r : ℕ) : K[X] →ₗ[K] K[X] :=
  LinearMap.mulLeft K (X ^ r) ∘ₗ (expand K q).toLinearMap

theorem mulLeft_eq_pow_mul (r : ℕ) (f : K[X]) : mulLeftPowComp K q r f = X ^ r * expand K q f := rfl

theorem basisMonomials_pow_eq_mod (r i : ℕ) : basisMonomialsConstrEq K q r (X ^ i) = if i % q = r then X ^ (i / q) else 0 := by
  have := (basisMonomials K).constr_basis K (fun i => if i % q = r then (X : K[X]) ^ (i / q) else 0) i
  simpa only [basisMonomialsConstrEq, coe_basisMonomials, monomial_one_right_eq_X_pow] using this

theorem eq132 {S T : K[X] →ₗ[K] K[X]} (h : ∀ i, S (X ^ i) = T (X ^ i)) : S = T :=
  (basisMonomials K).ext fun i => by simpa only [coe_basisMonomials, monomial_one_right_eq_X_pow] using h i

theorem eq_mul_add_iff {r : ℕ} (hr : r < q) (i j : ℕ) : i = q * j + r ↔ i % q = r ∧ j = i / q := by
  constructor
  · rintro rfl
    rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hr, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hr]
    exact ⟨rfl, rfl⟩
  · rintro ⟨rfl, rfl⟩
    exact (Nat.div_add_mod i q).symm

theorem basisMonomials_coeff_eq_coeff {r : ℕ} (hr : r < q) (f : K[X]) (j : ℕ) : (basisMonomialsConstrEq K q r f).coeff j = f.coeff (q * j + r) := by
  have : lcoeff K j ∘ₗ basisMonomialsConstrEq K q r = lcoeff K (q * j + r) := (basisMonomials K).ext fun i => by
    simp only [coe_basisMonomials, monomial_one_right_eq_X_pow, LinearMap.comp_apply, lcoeff_apply, basisMonomials_pow_eq_mod,
      coeff_X_pow, eq_comm (a := q * j + r), eq_mul_add_iff hr]
    split_ifs with h <;> simp_all [coeff_X_pow]
  exact LinearMap.congr_fun this f

theorem zero_eq_powCoeff_basisMonomials {r : ℕ} (hr : r < q) (e : ℕ) : zero4 K q r e = powCoeffTheorem (basisMonomialsConstrEq K q r) e _ := by
  ext j i
  simp [zero4, powCoeffTheorem, basisMonomials_coeff_eq_coeff hr, coeff_X_pow, eq_comm]

theorem lt_add_sub_one {r : ℕ} (hr : r < q) (e j : ℕ) : j < (e + q - 1 - r) / q ↔ q * j + r < e := by
  rw [Nat.lt_iff_add_one_le, Nat.le_div_iff_mul_le (by omega), add_mul, mul_comm j q]
  omega

theorem basisMonomials_degree_lt {r : ℕ} (hr : r < q) {f : K[X]} {e e' : ℕ} (hf : f.degree < e) (h : ∀ j, q * j + r < e → j < e') :
    (basisMonomialsConstrEq K q r f).degree < e' :=
  (degree_lt_iff_coeff_zero _ _).2 fun j hj => by
    rw [basisMonomials_coeff_eq_coeff hr]
    exact (degree_lt_iff_coeff_zero _ _).1 hf _ (not_lt.1 fun h' => (h j h').not_ge hj)

theorem basisMonomials_expand_mul_eq (hq : 0 < q) (r : ℕ) (a f : K[X]) : basisMonomialsConstrEq K q r (expand K q a * f) = a * basisMonomialsConstrEq K q r f := by
  induction a using Polynomial.induction_on' with
  | add a b ha hb => simp only [map_add, add_mul, ha, hb]
  | monomial n c =>
    have : basisMonomialsConstrEq K q r ∘ₗ LinearMap.mulLeft K (X ^ (q * n)) = LinearMap.mulLeft K (X ^ n) ∘ₗ basisMonomialsConstrEq K q r :=
      eq132 fun i => by
        simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply, ← pow_add, basisMonomials_pow_eq_mod, Nat.mul_add_mod,
          Nat.mul_add_div hq, mul_ite, mul_zero]
    have := LinearMap.congr_fun this f
    simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply] at this
    rw [← C_mul_X_pow_eq_monomial, map_mul (expand K q), map_pow (expand K q), expand_C, expand_X,
      ← pow_mul, mul_assoc, mul_assoc, ← smul_eq_C_mul, ← smul_eq_C_mul, map_smul, this]

theorem sum_fin_mulLeft_comp (hq : 0 < q) : ∑ r : Fin q, mulLeftPowComp K q r ∘ₗ basisMonomialsConstrEq K q r = LinearMap.id :=
  eq132 fun i => by
    rw [LinearMap.sum_apply, Finset.sum_eq_single ⟨i % q, Nat.mod_lt i hq⟩ (fun r _ h => ?_) (by simp)]
    · simp [basisMonomials_pow_eq_mod, mulLeft_eq_pow_mul, ← pow_mul, ← pow_add, Nat.mod_add_div]
    · rw [LinearMap.comp_apply, basisMonomials_pow_eq_mod, ite_eq_right fun h' => h (Fin.ext h'.symm), map_zero]

theorem mem_pull_one_iff {a : fn2 M} {e : ℕ} {x : Fin e → M.W} :
    x ∈ (a.pull q e).1 ↔ ∀ r : Fin q, actOn M.W (zero4 K q r e) x ∈ (a _).1 := by
  refine ⟨fun h r => (iInf_le (fun r : Fin q => (a _).pullback (zero4 K q r e)) r :) h, fun h => ?_⟩
  rw [fn2.pull, ← Finset.inf_univ_eq_iInf]
  exact (LatticeSystem.Sub.inf_one_eq_inf _ _).ge (Submodule.mem_finsetInf.2 fun r _ => h r)

theorem powCoeff_eq_sum_fin (hq : 0 < q) (T : K[X] →ₗ[K] K[X]) (e e' : ℕ) :
    powCoeffTheorem T e e' = ∑ r : Fin q, powCoeffTheorem (T ∘ₗ mulLeftPowComp K q r) ((e + q - 1 - r) / q) e' * zero4 K q r e := by
  have : T = ∑ r : Fin q, (T ∘ₗ mulLeftPowComp K q r) ∘ₗ basisMonomialsConstrEq K q r := LinearMap.ext fun f => by
    conv_lhs => rw [← LinearMap.id_apply (R := K) f, ← sum_fin_mulLeft_comp hq, LinearMap.sum_apply, map_sum]
    rw [LinearMap.sum_apply]; rfl
  conv_lhs => rw [this, powCoeff_sum_mem_eq]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [zero_eq_powCoeff_basisMonomials r.2, powCoeff_mul_powCoeff_eq _ _ _ fun i hi => basisMonomials_degree_lt r.2 (pow_degree_lt hi) fun j => (lt_add_sub_one r.2 e j).2]

theorem pull_map_le (hq : 0 < q) {a : fn2 M} (T : K[X] →ₗ[K] K[X]) {e e' : ℕ} {B : M.Sub (Fin e')}
    (h : ∀ r < q, (a ((e + q - 1 - r) / q)).map (powCoeffTheorem (T ∘ₗ mulLeftPowComp K q r) _ e') ≤ B) :
    (a.pull q e).map (powCoeffTheorem T e e') ≤ B := by
  rintro _ ⟨x, hx, rfl⟩
  rw [powCoeff_eq_sum_fin hq, actOn_sum_mem_eq_sum_mem_actOn]
  refine Submodule.sum_mem _ fun r _ => ?_
  rw [actOn_mul_eq_actOn2]
  exact h r r.2 ⟨_, mem_pull_one_iff.1 hx r, rfl⟩

theorem pull2 {a : fn2 M} {e : ℕ} {B : M.Sub (Fin e)}
    (h : ∀ r < q, B.map (powCoeffTheorem (basisMonomialsConstrEq K q r) e _) ≤ a ((e + q - 1 - r) / q)) : B ≤ a.pull q e :=
  le_iInf fun r => by rw [zero_eq_powCoeff_basisMonomials r.2]; exact LatticeSystem.Sub.map_le_iff_le_pullback.1 (h r r.2)

theorem pull_le_pull {a b : fn2 M} {e : ℕ} (h : ∀ r < q, a ((e + q - 1 - r) / q) ≤ b _) : a.pull q e ≤ b.pull q e :=
  iInf_mono fun r => LatticeSystem.Sub.aux293 _ (h r r.2)

theorem pull_map_mulMatrix_le (hq : 0 < q) {a : fn2 M} (h : a.MapEqAddLe) {u : K[X]} {e e' : ℕ} (he : e + u.natDegree ≤ e') :
    (a.pull q e).map (mulMatrix u e e') ≤ a.pull q e' := by
  refine pull2 fun r hr => ?_
  rw [mulMatrix_eq_powCoeff_mulLeft, map_powCoeff_map_powCoeff _ _ _ fun i hi => mul_degree_lt le_rfl (pow_degree_lt hi) he]
  refine pull_map_le hq _ fun s hs => ?_
  have op : (basisMonomialsConstrEq K q r ∘ₗ LinearMap.mulLeft K u) ∘ₗ mulLeftPowComp K q s =
      LinearMap.mulLeft K (basisMonomialsConstrEq K q r (u * X ^ s)) := LinearMap.ext fun f => by
    simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply, mulLeft_eq_pow_mul]
    rw [← mul_assoc, mul_comm, basisMonomials_expand_mul_eq hq, mul_comm]
  rw [op, ← mulMatrix_eq_powCoeff_mulLeft]
  rcases eq_or_ne (basisMonomialsConstrEq K q r (u * X ^ s)) 0 with h0 | h0
  · rintro _ ⟨x, -, rfl⟩
    rw [h0, show mulMatrix (0 : K[X]) _ _ = 0 by ext; simp [mulMatrix], actOn_zero_eq_zero]
    exact zero_mem _
  obtain ⟨n, hn⟩ : ∃ n, n = (e + q - 1 - s) / q := ⟨_, rfl⟩
  rcases n with _ | n
  · rw [← hn]
    rintro _ ⟨x, -, rfl⟩
    rw [Subsingleton.elim x 0, map_zero]
    exact zero_mem _
  refine map_mulMatrix_le2 h ?_
  have h₁ : q * n + s < e := (lt_add_sub_one hs e n).1 (by omega)
  have h₂ : q * (basisMonomialsConstrEq K q r (u * X ^ s)).natDegree + r ≤ u.natDegree + s := by
    have := leadingCoeff_ne_zero.2 h0
    rw [leadingCoeff, basisMonomials_coeff_eq_coeff hr] at this
    exact (le_natDegree_of_ne_zero this).trans (natDegree_mul_le.trans (by simp))
  have := (lt_add_sub_one hr e' (n + (basisMonomialsConstrEq K q r (u * X ^ s)).natDegree)).2 (by rw [mul_add]; omega)
  omega

def ZeroLtAndMulAdd (K : Type) [Field K] (q : ℕ) : Prop :=
  0 < q ∧ ∀ α β : K, (C α * X + C β) ^ q = expand K q (C (α ^ q) * X + C (β ^ q))

theorem pull_isSaturated (hq : ZeroLtAndMulAdd K q) {a : fn2 M} (h : a.IsSaturated) (hm : a.MapEqAddLe) : (a.pull q).IsSaturated := by
  intro α β e x2
  rw [eqAdd_eq_mulMatrix_mul]
  refine le_antisymm (pull2 fun r hr => ?_)
    (LatticeSystem.Sub.map_le_iff_le_pullback.1 (pull_map_mulMatrix_le hq.1 hm (Nat.add_le_add_left natDegree_linear_le e)))
  have hne' : (α ^ q, β ^ q) ≠ 0 := fun h0 => x2 (by
    rw [Prod.ext_iff] at h0 ⊢
    exact ⟨pow_eq_zero_iff hq.1.ne' |>.1 h0.1, pow_eq_zero_iff hq.1.ne' |>.1 h0.2⟩)
  have idx : (e + q - 1 - r) / q + 1 = (e + q + q - 1 - r) / q := by
    rw [show e + q + q - 1 - r = e + q - 1 - r + q by omega, Nat.add_div_right _ hq.1]
  have lin : (C α * X + C β).natDegree ≤ 1 := natDegree_linear_le
  rw [← h _ _ _ hne', ← LatticeSystem.Sub.map_le_iff_le_pullback, eqAdd_eq_mulMatrix_mul, mulMatrix_eq_powCoeff_mulLeft (C (α ^ q) * X + C (β ^ q)), idx,
    map_powCoeff_map_powCoeff _ _ _ fun i hi => basisMonomials_degree_lt hr (pow_degree_lt hi) fun j => (lt_add_sub_one hr e j).2]
  have op : LinearMap.mulLeft K (C (α ^ q) * X + C (β ^ q)) ∘ₗ basisMonomialsConstrEq K q r =
      basisMonomialsConstrEq K q r ∘ₗ LinearMap.mulLeft K ((C α * X + C β) ^ (q - 1) * (C α * X + C β)) := LinearMap.ext fun f => by
    simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply]
    rw [← pow_succ, Nat.sub_add_cancel hq.1, hq.2, basisMonomials_expand_mul_eq hq.1]
  have deg : ((C α * X + C β) ^ (q - 1)).natDegree ≤ q - 1 := by simpa using natDegree_pow_le_of_le (q - 1) lin
  have x3 := natDegree_mul_le (p := (C α * X + C β) ^ (q - 1)) (q := C α * X + C β)
  rw [op, ← map_powCoeff_map_powCoeff _ _ _ fun i hi => mul_degree_lt le_rfl (pow_degree_lt hi) (show _ ≤ e + q by omega), ← mulMatrix_eq_powCoeff_mulLeft,
    ← map_mulMatrix_map_mulMatrix _ _ (e' := e + 1) _ (by omega), ← zero_eq_powCoeff_basisMonomials hr, LatticeSystem.Sub.map_le_iff_le_pullback]
  refine le_trans ?_ (iInf_le (fun r : Fin q => (a _).pullback (zero4 K q r (e + q))) ⟨r, hr⟩)
  exact (LatticeSystem.Sub.map_le_map2 _ (LatticeSystem.Sub.map_le_iff_le_pullback.2 le_rfl)).trans (pull_map_mulMatrix_le hq.1 hm (by omega))

theorem pull_map_binaryMonomials_le (hq : 0 < q) {a : fn2 M} (p : K × K) (e : ℕ) {S : M.Sub Unit}
    (h : ∀ n, (a n).map (binaryMonomials (p.1 ^ q, p.2 ^ q) n) ≤ S) : (a.pull q e).map (binaryMonomials p e) ≤ S := by
  have : binaryMonomials p e = ∑ r : Fin q, (p.1 ^ (r : ℕ) * p.2 ^ (e - 1 - r - q * ((e + q - 1 - r) / q - 1))) •
      (binaryMonomials (p.1 ^ q, p.2 ^ q) ((e + q - 1 - r) / q) * zero4 K q r e) := by
    ext _ i
    have hr := Nat.mod_lt i hq
    have hi := (Nat.div_add_mod i q).symm
    have hj := (lt_add_sub_one hr e (i / q)).2 (hi ▸ i.2)
    rw [Matrix.sum_apply, Finset.sum_eq_single ⟨i % q, hr⟩ (fun r _ h => ?_) (by simp), Matrix.smul_apply,
      Matrix.mul_apply, Finset.sum_eq_single ⟨i / q, hj⟩ (fun j _ h => ?_) (by simp)]
    · obtain ⟨n, hn⟩ := Nat.exists_eq_add_of_lt hj
      have := (lt_add_sub_one hr e (i / q + n)).1 (by omega)
      simp only [binaryMonomials, zero4, ← hi, ite_true, mul_one, smul_eq_mul, ← pow_mul, hn]
      rw [mul_mul_mul_comm, ← pow_add, ← pow_add]
      rw [mul_add] at this
      congr 2
      · omega
      · rw [show (i : ℕ) / q + n + 1 - 1 - i / q = n by omega, Nat.add_sub_cancel, mul_add]; omega
    · rw [zero4, ite_eq_right fun h' => h (Fin.ext ((eq_mul_add_iff hr _ _).1 h').2), mul_zero]
    · rw [Matrix.smul_apply, Matrix.mul_apply, Finset.sum_eq_zero fun j _ => ?_, smul_zero]
      rw [zero4, ite_eq_right fun h' => h (Fin.ext ((eq_mul_add_iff r.2 _ _).1 h').1.symm), mul_zero]
  rintro _ ⟨x, hx, rfl⟩
  rw [this, actOn_sum_mem_eq_sum_mem_actOn]
  refine Submodule.sum_mem _ fun r _ => ?_
  rw [smul_eq_smul40, actOn_mul_eq_actOn2]
  exact Submodule.smul_mem _ _ (h _ ⟨_, mem_pull_one_iff.1 hx r, rfl⟩)

theorem eq_gt_div_eq (hq : 0 < q) {g g' : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) (hg' : g'.det ≠ 0)
    (hl : linFactor g' 0 ^ q = expand K q (linFactor g 0)) {A : ℕ → M.Sub Unit} (hA : Monotone A) (e : ℕ) :
    fn236 g' (fun j => A (j / q)) e = fn2.pull q (fn236 g A) e := by
  refine le_antisymm (pull2 fun r hr => ?_) ?_
  · refine map_powCoeff_le2 g' hg _ (· / q) (fun i s h => hA h) fun i hi => ?_
    have hi' := Nat.div_add_mod i q
    refine ⟨basisMonomialsConstrEq K q r (linFactor g' 0 ^ (i % q) * linFactor g' 1 ^ (e - 1 - i)),
      basisMonomials_degree_lt hr (mul_degree_lt (linFactor_pow_natDegree_le g' 0 _) (linFactor_one_pow_sub g' hi) le_rfl) fun j hj => ?_, ?_⟩
    · have := (lt_add_sub_one hr e (j + i / q)).2 (by rw [mul_add]; omega)
      omega
    · rw [← basisMonomials_expand_mul_eq hq, map_pow, ← hl, ← pow_mul, ← mul_assoc, ← pow_add, hi', linFactorZeroPowMulLinFactor]
  · rw [← LatticeSystem.Sub.map_one_matrix_eq (fn2.pull q (fn236 g A) e), ← powCoeff_linearMap_eq_one]
    refine pull_map_le hq _ fun r hr => ?_
    refine map_powCoeff_le2 g hg' _ (q * ·) (fun i s h => hA ((Nat.le_div_iff_mul_le hq).2 (by rwa [mul_comm])))
      fun i hi => ⟨X ^ r * expand K q (linFactor g 1 ^ ((e + q - 1 - r) / q - 1 - i)), degree_lt ?_, ?_⟩
    · obtain ⟨n, hn⟩ := Nat.exists_eq_add_of_lt hi
      have h₁ := (lt_add_sub_one hr e (i + n)).1 (by omega)
      have h₂ := Nat.mul_le_mul_right q (linFactor_pow_natDegree_le g 1 n)
      rw [show (e + q - 1 - r) / q - 1 - i = n by omega]
      refine natDegree_mul_le.trans_lt ?_
      rw [natDegree_X_pow, natDegree_expand, mul_add] at *
      rw [mul_comm n q] at h₂
      omega
    · rw [LinearMap.id_comp, mulLeft_eq_pow_mul, linFactorZeroPowMulLinFactor, map_mul, map_pow, ← hl, pow_mul]
      ring

end ExistsFinFintypeEq
end ProjLine
end CoreLib
