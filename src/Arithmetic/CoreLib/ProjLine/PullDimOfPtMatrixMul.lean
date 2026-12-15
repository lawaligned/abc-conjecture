module

public import Arithmetic.CoreLib.ProjLine.DimOfEqBoxProd

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace CoreLib
open MetricCone Convexity
namespace ProjLine
variable {K : Type} [Field K] {M : FinSystem.{0} K}
open LatticeSystem LatticeSystem.Sub

section Imp8
variable {u : Matrix (Fin 2) (Fin 2) K}

private def fn110 (u : Matrix (Fin 2) (Fin 2) K) (q e : ℕ) : Matrix (Fin q) (Fin q) K := fun i j =>
  (linFactor u 0 ^ (j : ℕ) * linFactor u 1 ^ (e - 1 - j)).coeff i

private theorem linFactor_zero_pow_mul2 (hu : u 0 1 = 0) (i j n : ℕ) : (linFactor u 0 ^ j * linFactor u 1 ^ n).coeff i =
    if j ≤ i then u 0 0 ^ j * (linFactor u 1 ^ n).coeff (i - j) else 0 := by
  rw [linFactor, hu, C_0, add_zero, mul_pow, ← C_pow, mul_assoc, coeff_C_mul, coeff_X_pow_mul', mul_ite, mul_zero]

private theorem trunc_mul_linFactor_eq_mul_trunc (hu : u 0 1 = 0) {q e : ℕ} (h : q ≤ e) :
    trunc K q e * linFactorZeroPow u e = fn110 u q e * trunc K q e := by
  ext i j
  rw [Matrix.mul_apply, Matrix.mul_apply, Finset.sum_eq_single ⟨i, i.2.trans_le h⟩
    (fun k _ hk => by rw [trunc, ite_eq_right fun e' => hk (Fin.ext e'.symm), zero_mul]) (by simp)]
  by_cases hj : (j : ℕ) < q
  · rw [Finset.sum_eq_single ⟨j, hj⟩
      (fun k _ hk => by rw [trunc, ite_eq_right fun e' => hk (Fin.ext e'), mul_zero]) (by simp)]
    simp [trunc, linFactorZeroPow, fn110]
  · rw [Finset.sum_eq_zero fun k _ => by
      rw [trunc, ite_eq_right fun e' : (k : ℕ) = j => hj (e' ▸ k.2), mul_zero]]
    rw [linFactorZeroPow, linFactor_zero_pow_mul2 hu, ite_eq_right (by have := i.2; simp only; omega), mul_zero]

private theorem det_ne_zero2 (hu : u 0 1 = 0) (hd : u.det ≠ 0) (q e : ℕ) : (fn110 u q e).det ≠ 0 := by
  rw [Matrix.det_fin_two, hu, zero_mul, sub_zero] at hd
  rw [Matrix.det_of_isLowerTriangular _ fun i j hij => by
    rw [fn110, linFactor_zero_pow_mul2 hu, ite_eq_right (not_le.2 (show (i : ℕ) < j from hij))]]
  refine Finset.prod_ne_zero_iff.2 fun i _ => ?_
  rw [fn110, linFactor_zero_pow_mul2 hu, ite_eq_left le_rfl, Nat.sub_self, coeff_zero_eq_eval_zero, eval_pow]
  simpa [linFactor] using ⟨fun h => absurd h (left_ne_zero_of_mul hd), fun h => absurd h (right_ne_zero_of_mul hd)⟩

private theorem boxProd_fin_eq_gt_map_le_boxProd (hu : u 0 1 = 0) (q e : ℕ) {X : ℕ → M.Sub Unit} (hX : Monotone X) :
    (boxProd fun i : Fin q => X i).map (fn110 u q e) ≤ boxProd fun i : Fin q => X i := by
  rintro _ ⟨x, hx, rfl⟩
  refine (mem_boxProd_one_iff_eq_gt_mem _ _).2 fun i => ?_
  have sum : (fun _ : Unit => actOn M.W (fn110 u q e) x i) = ∑ j, fn110 u q e i j • fun _ : Unit => x j := by
    funext _
    simp [actOn_eq_sum_smul]
  rw [sum]
  refine Submodule.sum_mem _ fun j _ => ?_
  by_cases hj : (j : ℕ) ≤ i
  · exact Submodule.smul_mem _ _ (hX hj ((mem_boxProd_one_iff_eq_gt_mem _ _).1 hx j))
  · rw [fn110, linFactor_zero_pow_mul2 hu, ite_eq_right hj, zero_smul]
    exact Submodule.zero_mem _

private theorem dimOf_mul_le_dimOf (𝔟 : SatIsSaturatedNamespace M) {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) (hu : u 0 1 = 0)
    (hd : u.det ≠ 0) (q : ℕ) {X : ℕ → M.Sub Unit} (hX : Monotone X) : 𝔟.dimOfEqBoxProd (u * g) q X ≤ 𝔟.dimOfEqBoxProd g q X := by
  have hg' : (u * g).det ≠ 0 := by rw [Matrix.det_mul]; exact mul_ne_zero hd hg
  have mono := 𝔟.monotone_eq_gt_pullback hg' q
  rw [SatIsSaturatedNamespace.dimOfEqBoxProd, inf_comm, SatIsSaturatedNamespace.fn125, ValLattice.iSup_eq_iSup3 mono.directed_le]
  refine (ValLattice.isLUB_range_eq_gt_iSup (monotone_const.inf mono).directed_le).2 ?_
  rintro _ ⟨e, rfl⟩
  refine (ModularVal.le79 (inf_le_inf_left _ (mono (le_max_left e q)))).trans ?_
  have ker : LatticeSystem.Sub.pullback (M := M.toLatticeSystem) (fn110 u q (max e q)) ⊥ = ⊥ :=
    pullback_bot_sub_eq2 (Matrix.nonsing_inv_mul _ (det_ne_zero2 hu hd q _).isUnit)
  rw [FinSystem.eq_dimOf, ← FinSystem.dimOf_eq_map_eq_dimOf ker, SatIsSaturatedNamespace.dimOfEqBoxProd, inf_comm (𝔟.fn125 g q)]
  refine ModularVal.le79 ((map_le_map _ _ _).trans (inf_le_inf (boxProd_fin_eq_gt_map_le_boxProd hu q _ hX) ?_))
  refine le_iSup_of_le (max e q) ?_
  rw [Sub.map_eq_map_mul, ← trunc_mul_linFactor_eq_mul_trunc hu (le_max_right e q), ← Sub.map_eq_map_mul, linFactor_mul_eq_linFactor_mul_linFactor, ← Sub.pullback_eq_pullback_mul]
  exact Sub.map_le_map2 _ (pullback_map_le _ _)

private theorem dimOf_le_dimOf (𝔟 : SatIsSaturatedNamespace M) {g g' : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) (hg' : g'.det ≠ 0)
    {a : K} (h : g' 0 = a • g 0) (q : ℕ) {X : ℕ → M.Sub Unit} (hX : Monotone X) :
    𝔟.dimOfEqBoxProd g' q X ≤ 𝔟.dimOfEqBoxProd g q X := by
  have e : g' = g' * g⁻¹ * g := (Matrix.nonsing_inv_mul_cancel_right _ _ hg.isUnit).symm
  have hu : (g' * g⁻¹) 0 1 = 0 := by
    have := congrFun (congrFun (Matrix.mul_nonsing_inv g hg.isUnit) 0) 1
    rw [Matrix.mul_apply] at this ⊢
    simp only [h, Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum, this]
    simp
  have hd : (g' * g⁻¹).det ≠ 0 := fun h0 => hg' (by rw [e, Matrix.det_mul, h0, zero_mul])
  rw [e]
  exact dimOf_mul_le_dimOf 𝔟 hg hu hd q hX

theorem SatIsSaturatedNamespace.dimOf_eq_dimOf (𝔟 : SatIsSaturatedNamespace M) {g g' : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) (hg' : g'.det ≠ 0)
    {a : K} (h : g' 0 = a • g 0) (q : ℕ) {X : ℕ → M.Sub Unit} (hX : Monotone X) :
    𝔟.dimOfEqBoxProd g' q X = 𝔟.dimOfEqBoxProd g q X := by
  have ha : a ≠ 0 := by
    rintro rfl
    exact hg' (Matrix.det_eq_zero_of_row_eq_zero 0 fun j => by rw [h, zero_smul, Pi.zero_apply])
  exact le_antisymm (dimOf_le_dimOf 𝔟 hg hg' h q hX)
    (dimOf_le_dimOf 𝔟 hg' hg (a := a⁻¹) (by rw [h, inv_smul_smul₀ ha]) q hX)
end Imp8

theorem app_boxProd_eq_boxProd_eq_gt_app {N : FinSystem.{0} K} (φ : M.toLatticeSystem.Hom N.toLatticeSystem) {J : Type} [Fintype J] (A : J → M.Sub Unit) :
    φ.app J (boxProd A) = boxProd (M := N) fun j => φ.app Unit (A j) := by
  simp only [boxProd, ← Finset.inf_univ_eq_iInf, φ.app_inf_eq_inf]
  exact congrArg _ (funext fun j => φ.fintypeMatrix3 _ _)

theorem SatIsSaturatedNamespace.dimOf_eq_gt_app (𝔟 : SatIsSaturatedNamespace M) {N : FinSystem.{0} K} (φ : M.toLatticeSystem.Hom N.toLatticeSystem)
    (hφ : ∀ A : M.Sub Unit, FinSystem.dimOf (M := N) (φ.app Unit A) = FinSystem.dimOf A) (g : Matrix (Fin 2) (Fin 2) K) (q : ℕ)
    (X : ℕ → M.Sub Unit) : (𝔟.hom φ).dimOfEqBoxProd g q (fun i => φ.app Unit (X i)) = 𝔟.dimOfEqBoxProd g q X := by
  rw [SatIsSaturatedNamespace.dimOfEqBoxProd, SatIsSaturatedNamespace.dimOfEqBoxProd, 𝔟.eq_app_fin φ hφ, ← app_boxProd_eq_boxProd_eq_gt_app φ fun i : Fin q => X i, ← φ.app_eq_app, dimOf_eq_app_eq_dimOf φ hφ]

private theorem mul_add_lt_mul {p m : ℕ} (j : Fin m) (r : Fin p) : p * j + r < p * m :=
  (Nat.add_lt_add_left r.2 _).trans_le (Nat.mul_le_mul_left p j.2)

private theorem mem_pull_one_iff {p m : ℕ} (a : fn2 M) (x : Fin (p * m) → M.W) :
    x ∈ (a.pull p (p * m)).1 ↔ ∀ r : Fin p, (fun j : Fin m => x ⟨p * j + r, mul_add_lt_mul j r⟩) ∈ (a m).1 := by
  rw [fn2.pull, FinSystem.mem_iInf_one_iff]
  refine forall_congr' fun r => ?_
  have count : (p * m + p - 1 - r) / p = m := by
    have := r.2
    rw [show p * m + p - 1 - r = p - 1 - r + p * m by omega, Nat.add_mul_div_left _ _ r.pos,
      Nat.div_eq_of_lt (by omega), zero_add]
  have cast : ∀ k (hk : k = m) (t : Matrix (Fin k) (Fin (p * m)) K),
      (∀ j i, t j i = if (i : ℕ) = p * j + r then 1 else 0) →
      (actOn M.W t x ∈ (a k).1 ↔ (fun j : Fin m => x ⟨p * j + r, mul_add_lt_mul j r⟩) ∈ (a m).1) := by
    rintro k rfl t ht
    rw [actOn_eq_gt (fun j => ⟨p * j + r, mul_add_lt_mul j r⟩) t (fun j => by simp [ht])
      fun j i hi => by rw [ht, ite_eq_right fun e => hi (Fin.ext e)]]
  exact cast _ count _ fun _ _ => rfl

theorem SatIsSaturatedNamespace.pull_dimOf_ptMatrix_mul (𝔟 : SatIsSaturatedNamespace M) (Λ : Struct34 K) (s : OnePoint K) (m : ℕ) (X : ℕ → M.Sub Unit) :
    (𝔟.pull Λ).dimOfEqBoxProd (ptMatrix s) (Λ.q * m) X =
      ∑ r : Fin Λ.q, 𝔟.dimOfEqBoxProd (ptMatrix (Λ.up 1 s)) m fun j => X (Λ.q * j + r) := by
  let e : Fin m × Fin Λ.q ≃ Fin (Λ.q * m) := finProdFinEquiv.trans (finCongr (mul_comm _ _))
  have he : ∀ j r, e (j, r) = ⟨Λ.q * j + r, mul_add_lt_mul j r⟩ := fun j r => Fin.ext (by simp [e, add_comm])
  simp only [SatIsSaturatedNamespace.dimOfEqBoxProd]
  rw [← FinSystem.dimOf_piProd_sub_eq, ← FinSystem.dimOf_eq_pullback_eq_dimOf e, 𝔟.pull_eq_pull2]
  congr 1
  refine eq213 fun x => ?_
  rw [mem_pullback_selMat_one, Sub.mem_piProd_one_iff_eq_gt]
  simp only [Sub.mem_one_iff_mem_one_and_mem, mem_pull_one_iff, mem_boxProd_one_iff_eq_gt_mem, Function.comp_apply, he, forall_and]
  refine and_congr_right fun _ => ⟨fun h r j => h ⟨_, mul_add_lt_mul j r⟩, fun h i => ?_⟩
  obtain ⟨⟨j, r⟩, rfl⟩ := e.surjective i
  rw [he]
  exact h r j

end ProjLine
end CoreLib
