module

public import Arithmetic.CoreLib.ProjLine.StepEqTheoremPred
public import Arithmetic.CoreLib.CastMat
public import Arithmetic.CoreLib.FinSystem.FintypeSubImpImports

@[expose] public section

open Polynomial
open scoped BigOperators
noncomputable section
namespace CoreLib
namespace NSStruct
open ProjLine LatticeSystem.Sub

section Ring
variable {A : Type} [CommRing A] {g : Matrix (Fin 2) (Fin 2) A} {e : ℕ}

theorem zero_one_pow_sub (i j : Fin e) : g 0 1 ^ ((j : ℕ) - i) ∣ linFactorZeroPow g e i j := by
  rw [linFactorZeroPow, coeff_mul]
  refine Finset.dvd_sum fun p hp => Dvd.dvd.mul_right ?_ _
  have hp : p.1 ≤ i := Nat.le.intro (by simpa using hp)
  rw [linFactor, add_pow, finsetSum_coeff]
  refine Finset.dvd_sum fun m _ => ?_
  rw [mul_pow, ← C_pow, ← C_pow, ← C_eq_natCast, coeff_mul_C, coeff_mul_C, coeff_C_mul, coeff_X_pow]
  split_ifs with h
  · exact ((pow_dvd_pow _ (by omega)).mul_left _).mul_right _
  · simp

theorem linFactor_eq_zero (h : g 0 1 = 0) {i j : Fin e} (hij : i < j) : linFactorZeroPow g e i j = 0 := by
  have := zero_one_pow_sub (g := g) i j
  rwa [h, zero_pow (Nat.sub_ne_zero_of_lt hij), zero_dvd_iff] at this

theorem linFactor_one_zero_eq (a c : A) (j i : Fin e) :
    linFactorZeroPow !![1, a; 0, c] e j i = a ^ ((i : ℕ) - j) * (i : ℕ).choose j * c ^ (e - 1 - i) := by
  have l : linFactor !![1, a; 0, c] 0 = X + C a := by simp [linFactor]
  have l' : linFactor !![1, a; 0, c] 1 = C c := by simp [linFactor]
  rw [linFactorZeroPow, l, l', ← C_pow, coeff_mul_C, coeff_X_add_C_pow]

def mul_mul (a c : A) (q e : ℕ) : Matrix (Fin q) (Fin e) A := trunc A q e * linFactorZeroPow !![1, a; 0, c] e

theorem trunc_mul_eq_castLE {q : ℕ} (h : q ≤ e) {ι : Type} (t : Matrix (Fin e) ι A) (j : Fin q) (i : ι) :
    (trunc A q e * t) j i = t (j.castLE h) i := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (j.castLE h) (fun k _ hk => ?_) (by simp)]
  · simp [trunc]
  · rw [trunc, ite_eq_right fun e => hk (Fin.ext e.symm), zero_mul]

theorem mulMul_eq_pow_one {q : ℕ} (h : q ≤ e) (a c : A) (j : Fin q) (i : Fin e) :
    mul_mul a c q e j i = a ^ (i.1 - j.1) * i.1.choose j * c ^ (e - 1 - i) := by
  rw [mul_mul, trunc_mul_eq_castLE h, linFactor_one_zero_eq]
  rfl

theorem castMat_mulMul_eq_mulMul {q : ℕ} (h : q ≤ e) (a c : ℕ) : castMat ℚ (mul_mul (a : ℤ) c q e) = mul_mul (a : ℚ) c q e := by
  ext j i
  simp [mulMul_eq_pow_one h]

theorem zero_mul_add_zero_one_mul_pow {q : ℕ} (h : q ≤ e) (a c : A) (j : Fin q) (i : Fin e) :
    (g 0 0 * a + g 0 1 * c) ^ (i.1 - j.1) ∣ (mul_mul a c q e * linFactorZeroPow g e) j i := by
  rw [mul_mul, Matrix.mul_assoc, ← linFactor_mul_eq_linFactor_mul_linFactor, trunc_mul_eq_castLE h]
  simpa [Matrix.mul_apply] using zero_one_pow_sub (g := g * !![1, a; 0, c]) (j.castLE h) i
end Ring

variable {K : Type} [Field K] {M : FinSystem.{0} K} {ι κ : Type} [Fintype ι] [Fintype κ]

theorem boxProd_map_le_boxProd2 {t : Matrix κ ι K} {U : ι → M.Sub Unit} {V : κ → M.Sub Unit}
    (h : ∀ k i, t k i ≠ 0 → U i ≤ V k) : (boxProd U).map t ≤ boxProd V := by
  rintro _ ⟨x, hx, rfl⟩
  refine (mem_boxProd_one_iff_eq_gt_mem _ _).2 fun k => ?_
  have : (fun _ : Unit => actOn M.W t x k) = ∑ i, t k i • fun _ : Unit => x i := by
    funext; simp [actOn_eq_sum_smul]
  rw [this]
  refine (V k).1.sum_mem fun i _ => ?_
  by_cases hi : t k i = 0
  · rw [hi, zero_smul]; exact (V k).1.zero_mem
  · exact (V k).1.smul_mem _ (h k i hi ((mem_boxProd_one_iff_eq_gt_mem _ _).1 hx i))

def boxProdFinEq (z : M.F) (R e : ℕ) : M.Sub (Fin e) := boxProd fun j : Fin e => z.step (R - j)
def fn144 (g : Matrix (Fin 2) (Fin 2) K) (z : M.F) (R e : ℕ) : M.Sub (Fin e) := (boxProdFinEq z R e).map (linFactorZeroPow g e)

variable {g g' γ : Matrix (Fin 2) (Fin 2) K} {z : M.F} {R e : ℕ}

theorem one_eq_boxProd : fn144 1 z R e = boxProdFinEq z R e := by rw [fn144, linFactor_one_matrix_fin_eq_one, LatticeSystem.Sub.map_one_matrix_eq]

theorem le88 (hg : g.det ≠ 0) (h : g' 0 0 * g 0 1 = g' 0 1 * g 0 0) : fn144 g' z R e ≤ fn144 g z R e := by
  have e₁ : g' = g' * g⁻¹ * g := (Matrix.nonsing_inv_mul_cancel_right g g' hg.isUnit).symm
  have e₂ : (g' * g⁻¹) 0 1 = 0 := by
    rw [Matrix.inv_def, Matrix.adjugate_fin_two, Matrix.mul_smul]
    simp [Matrix.mul_apply, h]
  rw [fn144, e₁, linFactor_mul_eq_linFactor_mul_linFactor, ← LatticeSystem.Sub.map_eq_map_mul]
  refine map_le_map2 _ (boxProd_map_le_boxProd2 fun k i hk => z.anti (sub_le_sub_left ?_ _))
  exact_mod_cast not_lt.1 fun hlt => hk (linFactor_eq_zero e₂ hlt)

theorem eq495 (hg : g.det ≠ 0) (hg' : g'.det ≠ 0) (h : g' 0 0 * g 0 1 = g' 0 1 * g 0 0) :
    fn144 g' z R e = fn144 g z R e :=
  le_antisymm (le88 hg h) (le88 hg' (by linear_combination -h))

theorem mul_pullback_linFactor_eq (hγ : γ.det ≠ 0) : (fn144 (g * γ) z R e).pullback (linFactorZeroPow γ e) = fn144 g z R e := by
  rw [fn144, linFactor_mul_eq_linFactor_mul_linFactor, ← LatticeSystem.Sub.map_eq_map_mul, map_pullback_eq2,
    pullback_bot_sub_eq2 (Matrix.nonsing_inv_mul _ (linFactor_det_ne_zero hγ e).isUnit), sup_bot_eq, fn144]

theorem boxProd_eq_boxProd_pullback (hz : IntegralIn z R) (he : 2 * R ≤ e) : boxProdFinEq z R e = (boxProdFinMulEqGt z R).pullback (trunc K (2 * R) e) := by
  have actOn_trunc_eq : ∀ x : Fin e → M.W, actOn M.W (trunc K (2 * R) e) x = fun j => x (j.castLE he) := fun x =>
    actOn_eq_gt _ _ (fun j => by simp [trunc]) (fun j i h => by simpa [trunc] using fun e => h (Fin.ext e.symm)) x
  refine eq213 fun x => ?_
  rw [mem_pullback_one_iff_actOn_mem_one, actOn_trunc_eq, boxProdFinEq, boxProdFinMulEqGt, mem_boxProd_one_iff_eq_gt_mem, mem_boxProd_one_iff_eq_gt_mem]
  refine ⟨fun h j => h (j.castLE he), fun h j => ?_⟩
  rcases lt_or_ge (j : ℕ) (2 * R) with hj | hj
  · exact h ⟨j, hj⟩
  · have hj : 2 * (R : ℝ) ≤ (j : ℕ) := by exact_mod_cast hj
    rw [top_le_iff.1 (hz.2.1.ge.trans (z.anti (show (R : ℝ) - (j : ℕ) ≤ -R by linarith)))]
    exact mem_top_sub_one _

theorem eq_boxProd_pullback_mulMul {a c : K} (hc : c ≠ 0) (hg : g.det ≠ 0) (h : g 0 = ![c, -a]) (hz : IntegralIn z R)
    (he : 2 * R ≤ e) : fn144 g z R e = (boxProdFinMulEqGt z R).pullback (mul_mul a c (2 * R) e) := by
  have hγ : (!![1, a; 0, c] : Matrix (Fin 2) (Fin 2) K).det ≠ 0 := by simpa using hc
  rw [← mul_pullback_linFactor_eq hγ, mul_mul, ← pullback_eq_pullback_mul, ← boxProd_eq_boxProd_pullback hz he, ← one_eq_boxProd,
    eq495 (g := 1) (by simp) (by rw [Matrix.det_mul]; exact mul_ne_zero hg hγ)]
  simp [Matrix.mul_apply, h, mul_comm]

variable {k : ℕ} {D D' : Data2 M k}

theorem eq554 (D : Data2 M k) (e : ℕ) : D.fn138 e = ⨅ v, fn144 (D.g v) (D.z v) (D.R v) e := rfl

theorem eq341 (hg : ∀ v, D'.g v 0 = D.g v 0) (hz : D'.z = D.z) (hR : D'.R = D.R) (e : ℕ) :
    D'.fn138 e = D.fn138 e := by
  rw [eq554, eq554, hz, hR]
  exact iInf_congr fun v => eq495 (D.det v) (D'.det v) (by rw [hg, mul_comm])

theorem pred_and_eq (hg : ∀ v, D'.g v 0 = D.g v 0) (hz : D'.z = D.z) (hR : D'.R = D.R) {p : K × K} (hp : D.Pred49 p) :
    D'.Pred49 p ∧ D'.eq20 p = D.eq20 p := by
  have hp' : D'.Pred49 p := ⟨hp.1, fun v => by rw [Data2.mulSum, hg]; exact hp.2 v⟩
  refine ⟨hp', RFiltration.ext (funext fun a => ?_)⟩
  have idx : D'.fn248 a = D.fn248 a := by rw [Data2.fn248, Data2.eq_add, hR]; rfl
  rw [D'.step_eq_map_binaryMonomials hp', D.step_eq_map_binaryMonomials hp, eq341 hg hz hR, idx]

theorem eq_last (D : Data2 M (k + 1)) (D₀ : Data2 M k) (hg : ∀ v, D₀.g v 0 = D.g v.castSucc 0)
    (hz : ∀ v, D₀.z v = D.z v.castSucc) (hR : ∀ v, D₀.R v = D.R v.castSucc) (e : ℕ) :
    D.fn138 e = D₀.fn138 e ⊓ fn144 (D.g (Fin.last k)) (D.z (Fin.last k)) (D.R (Fin.last k)) e := by
  have statement_eq : ∀ v, fn144 (D₀.g v) (D₀.z v) (D₀.R v) e = fn144 (D.g v.castSucc) (D.z v.castSucc) (D.R v.castSucc) e :=
    fun v => by rw [hz, hR]; exact eq495 (D.det _) (D₀.det v) (by rw [hg, mul_comm])
  rw [eq554, eq554]
  simp only [statement_eq]
  refine le_antisymm (le_inf (le_iInf fun v => iInf_le _ _) (iInf_le _ _)) (le_iInf fun v => ?_)
  cases v using Fin.lastCases
  exacts [inf_le_right, inf_le_left.trans (iInf_le _ _)]

theorem dimOf_eq_sub_mul (D : Data2 M k) (he : 2 * D.eq_add ≤ e) :
    FinSystem.dimOf (D.fn138 e) = (e - 2 * D.eq_add) * M.totalOf + ∑ v, ((D.z v).average + D.R v * M.totalOf) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' he
  rw [D.dimOf_add_mul_eqAdd]
  push_cast
  ring

theorem dimOf_boxProd_eq_average (hz : IntegralIn z R) : FinSystem.dimOf (boxProdFinMulEqGt z R) = z.average + R * M.totalOf := by
  rw [boxProdFinMulEqGt, dimOf_boxProd_eq_sum_dimOf, hz.average_eq2, ← Fin.sum_univ_eq_sum_range fun i => FinSystem.dimOf (z.step (R - i))]

end NSStruct
end CoreLib
