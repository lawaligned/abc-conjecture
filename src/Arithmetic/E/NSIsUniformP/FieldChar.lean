import Arithmetic.E.NSIsUniformP.MulPowMulToNNRealDef
import Arithmetic.CoreLib.ModP.UpdateEq
import Arithmetic.CoreLib.ModP.OneAverageEqSum

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.E.NSIsUniformP
open CoreLib CoreLib.ModP MetricCone Finset

namespace FieldCharZeroFinSystem

variable {K : Type} [Field K] {M : FinSystem.{0} K} {k : ℕ}

theorem dist_le_nrm_add [Infinite K] (D D' : ProjLine.Data2 M k) (b : Fin k) (hg : ∀ a ≠ b, D.g a = D'.g a)
    (hz : ∀ a ≠ b, D.z a = D'.z a) {p : K × K} (hp : p ≠ 0) :
    dist (D.eqGtTheoremPred.eq20 p) (D'.eqGtTheoremPred.eq20 p) ≤ nrm (D.z b) + nrm (D'.z b) := by
  classical
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by have := b.pos; omega⟩
  let drop : ProjLine.Data2 M (j + 1) → ProjLine.Data2 M (j + 1) := fun E =>
    { E with z := Function.update E.z b 0, R := Function.update E.R b 0,
             int := fun a => by
               by_cases h : a = b
               · subst h; simpa using NSAbsAverageAbs.integralIn_zero
               · simpa [Function.update_of_ne h] using E.int a }
  let Pred41 : ProjLine.Data2 M j :=
    { g := D.g ∘ b.succAbove, det := fun v => D.det _,
      field16 := fun v w h => D.field16 (b.succAbove_right_injective.ne h),
      z := D.z ∘ b.succAbove, R := D.R ∘ b.succAbove, int := fun v => D.int _ }
  have imp2 : ∀ E : ProjLine.Data2 M (j + 1), dist (E.eqGtTheoremPred.eq20 p) ((drop E).eqGtTheoremPred.eq20 p) ≤ nrm (E.z b) := fun E => by
    refine (ProjLine.dist_le_sum_dist4 E (drop E) rfl p hp).trans_eq ?_
    rw [Finset.sum_eq_single b (fun a _ ha => by simp [drop, Function.update_of_ne ha]) (by simp)]
    simp [drop, nrm]
  have left : ∀ E : ProjLine.Data2 M (j + 1), (∀ a ≠ b, E.g a = D.g a) → (∀ a ≠ b, E.z a = D.z a) →
      (drop E).eqGtTheoremPred.eq20 p = Pred41.eqGtTheoremPred.eq20 p := fun E hE h6 => by
    have := ProjLine.smul_eq_aux_sum Pred41 (drop E) b.succAboveEmb 0
      (fun v => ⟨1, by simp [drop, Pred41, hE _ (b.succAbove_ne v)]⟩)
      (fun v => by simp [drop, Pred41, h6 _ (b.succAbove_ne v)])
      (fun w hw => by
        obtain rfl : w = b := by simpa using hw
        simp [drop]) p 1 one_ne_zero
    simpa using this
  have e₁ := left D (fun _ _ => rfl) (fun _ _ => rfl)
  have e₂ := left D' (fun a ha => (hg a ha).symm) (fun a ha => (hz a ha).symm)
  have n₁ := imp2 D
  have n₂ := imp2 D'
  rw [e₁] at n₁
  rw [e₂] at n₂
  linarith [dist_triangle_right (D.eqGtTheoremPred.eq20 p) (D'.eqGtTheoremPred.eq20 p) (Pred41.eqGtTheoremPred.eq20 p)]


def fn144 {m' : ℕ} (σ : Fin k → Fin m') (a : Fin k) : ℕ := (finProdFinEquiv (a, σ a) : ℕ) + 1

theorem injective_eq {m' : ℕ} (σ : Fin k → Fin m') : Function.Injective (fn144 σ) := fun _ _ h =>
  (Prod.mk.inj (finProdFinEquiv.injective (Fin.ext (Nat.succ_injective h)))).1

theorem aux277 {m' : ℕ} (σ : Fin k → Fin m') (a : Fin k) : 1 ≤ fn144 σ a ∧ fn144 σ a ≤ k * m' :=
  ⟨Nat.le_add_left 1 _, (finProdFinEquiv (a, σ a)).2⟩

theorem update_eq_finProdFinEquiv_add {m' : ℕ} (σ : Fin k → Fin m') (b : Fin k) (i : Fin m') :
    fn144 (Function.update σ b i) b = (finProdFinEquiv (b, i) : ℕ) + 1 := by
  simp [fn144]

theorem update_eq2 {m' : ℕ} (σ : Fin k → Fin m') {a b : Fin k} (h : a ≠ b) (i : Fin m') :
    fn144 (Function.update σ b i) a = fn144 σ a := by
  simp [fn144, Function.update_of_ne h]

variable [CharZero K]

def eq42 (z : ℕ → M.F) {R : ℕ} (hz : ∀ s, ProjLine.IntegralIn (z s) R) (x : Fin k → ℕ) (hx : Function.Injective x) :
    ProjLine.Data2 M k where
  g a := castMat K !![1, -(x a : ℤ); 0, 1]
  det a := by simp [Matrix.det_fin_two]
  field16 a b h := by simpa [castMat] using (hx.ne h).symm
  z a := z (x a)
  R _ := R
  int a := hz _

theorem limUnder_eqGt_le_sum (z : ℕ → M.F) {R : ℕ} (hz : ∀ s, ProjLine.IntegralIn (z s) R) (x : Fin k → ℕ)
    (hx : Function.Injective x) :
    (eq42 z hz x hx).eqGtTheoremPred.limUnderCofiniteEq (eq42 z hz x hx).eqGtTheoremPred ≤
      ∑ a, inner_ (z (x a)) ((eq42 z hz x hx).eqGtTheoremPred.eq20 ((x a : K), 1)) := by
  rw [← ProjLine.Data2.sum_eqGt_eq_limUnder, ProjLine.Data2.sum3]
  have dg := NSAbsAverageAbs.zero_le55 (eq42 z hz x hx).eqGtTheoremPred
  have h6 : ∀ a, (eq42 z hz x hx).eqGtTheoremPred.sub3 ((eq42 z hz x hx).g a) ((eq42 z hz x hx).z a)
      ((eq42 z hz x hx).R a) ≤ inner_ (z (x a)) ((eq42 z hz x hx).eqGtTheoremPred.eq20 ((x a : K), 1)) := fun a => by
    have := (ProjLine.limUnder_cofinite_eq_gt ((eq42 z hz x hx).det a) (eq42 z hz x hx).eqGtTheoremPred _ _
      ((eq42 z hz x hx).int a)).2
    have e : (-(eq42 z hz x hx).g a 0 1, (eq42 z hz x hx).g a 0 0) = ((x a : K), 1) := by
      simp [eq42, castMat]
    rwa [e] at this
  linarith [Finset.sum_le_sum fun a (_ : a ∈ univ) => h6 a]

theorem pow_add_inv_pow {k G E r : ℝ} (hk : 0 < k) (h : G - k * E ≤ k * (2 * r ^ 2)) :
    r ^ 2 + k⁻¹ ^ 2 * G - 2 * k⁻¹ * E ≤ r ^ 2 - k⁻¹ ^ 2 * G + 4 * r ^ 2 * k⁻¹ := by
  have rescaleByOneDiv := mul_le_mul_of_nonneg_left h (sq_nonneg k⁻¹)
  have e₁ : k⁻¹ ^ 2 * (G - k * E) = k⁻¹ ^ 2 * G - k⁻¹ * E := by field_simp
  have e₂ : k⁻¹ ^ 2 * (k * (2 * r ^ 2)) = 2 * r ^ 2 * k⁻¹ := by field_simp
  linarith

end FieldCharZeroFinSystem

open FieldCharZeroFinSystem in
theorem fieldChar9 : FieldCharZeroFinSystem := by
  intro K _ _ M k m' R z r hk hm hz hr
  classical
  have : NeZero m' := ⟨by omega⟩
  let D : (Fin k → Fin m') → ProjLine.Data2 M k := fun σ => eq42 z hz (fn144 σ) (injective_eq σ)
  let h : (Fin k → Fin m') → ℕ → M.F := fun σ x => (D σ).eqGtTheoremPred.eq20 ((x : K), 1)
  let G : (Fin k → Fin m') → ℝ := fun σ => (D σ).eqGtTheoremPred.limUnderCofiniteEq (D σ).eqGtTheoremPred
  let f : Fin k → (Fin k → Fin m') → ℝ := fun b σ => inner_ (z (fn144 σ b)) (h σ (fn144 σ b))
  let q : (Fin k → Fin m') → Fin k → Fin m' → ℝ := fun σ b i =>
    inner_ (z (fn144 (Function.update σ b i) b)) (h σ (fn144 (Function.update σ b i) b))
  have h6 : 0 ≤ r := hr 0 ▸ dist_nonneg
  have deg : ∀ σ, G σ ≤ ∑ b, f b σ := fun σ => limUnder_eqGt_le_sum z hz (fn144 σ) (injective_eq σ)
  have move : ∀ σ b i, f b (Function.update σ b i) - q σ b i ≤ 2 * r ^ 2 := fun σ b i => by
    refine (inner__sub_inner__le_nrm_mul_dist _ _ _).trans ?_
    have imp2 : dist (h (Function.update σ b i) (fn144 (Function.update σ b i) b))
        (h σ (fn144 (Function.update σ b i) b)) ≤ r + r :=
      (dist_le_nrm_add (D (Function.update σ b i)) (D σ) b
        (fun a ha => by simp [D, eq42, update_eq2 σ ha])
        (fun a ha => by simp [D, eq42, update_eq2 σ ha]) (NSAbsAverageAbs.ne_zero34 (K := K) _)).trans_eq
        (congrArg₂ (· + ·) (hr _) (hr _))
    rw [hr]
    nlinarith
  have avg : ∀ σ, (k : ℝ) * (𝔼 s : Fin (k * m'), inner_ (z (s + 1)) (h σ (s + 1))) = ∑ b, 𝔼 i, q σ b i := fun σ => by
    rw [← Fintype.expect_equiv finProdFinEquiv (fun p => inner_ (z (finProdFinEquiv p + 1)) (h σ (finProdFinEquiv p + 1)))
      _ (fun _ => rfl), ← univ_product_univ, expect_product]
    have := Fintype.card_mul_expect fun b : Fin k => 𝔼 i, q σ b i
    rw [Fintype.card_fin] at this
    rw [← this]
    simp only [q, update_eq_finProdFinEquiv_add]
  have swap : 𝔼 σ, ∑ b, 𝔼 i, f b (Function.update σ b i) = 𝔼 σ, ∑ b, f b σ := by
    rw [expect_sum_comm, expect_sum_comm]
    exact sum_congr rfl fun b _ => NSAbsAverageAbs.update_eq (f b) b
  have bound : ∀ σ, ∑ b, 𝔼 i, f b (Function.update σ b i) - ∑ b, 𝔼 i, q σ b i ≤ k * (2 * r ^ 2) := fun σ => by
    rw [← sum_sub_distrib]
    calc _ ≤ ∑ _b : Fin k, 2 * r ^ 2 := sum_le_sum fun b _ => by
          rw [← expect_sub_distrib]
          exact expect_le univ_nonempty fun i _ => move σ b i
      _ = k * (2 * r ^ 2) := by simp
  have mean : 𝔼 σ, (G σ - k * 𝔼 s : Fin (k * m'), inner_ (z (s + 1)) (h σ (s + 1))) ≤ k * (2 * r ^ 2) := by
    have le : 𝔼 σ, (G σ - k * 𝔼 s : Fin (k * m'), inner_ (z (s + 1)) (h σ (s + 1))) ≤
        𝔼 σ, ((∑ b, f b σ - ∑ b, 𝔼 i, f b (Function.update σ b i)) +
          (∑ b, 𝔼 i, f b (Function.update σ b i) - ∑ b, 𝔼 i, q σ b i)) :=
      expect_le_expect fun σ _ => by rw [avg]; linarith [deg σ]
    have e : 𝔼 σ, (∑ b, f b σ - ∑ b, 𝔼 i, f b (Function.update σ b i)) = 0 := by
      rw [expect_sub_distrib, swap, sub_self]
    rw [expect_add_distrib, e, zero_add] at le
    exact le.trans (expect_le univ_nonempty fun σ _ => bound σ)
  obtain ⟨σ, -, hσ⟩ := exists_le_of_expect_le univ_nonempty mean
  refine ⟨fn144 σ, D σ, aux277 σ, fun a => rfl, fun a => rfl, fun a => rfl, ?_⟩
  have norm : ∀ x : ℕ, nrm (h σ x) ^ 2 = G σ := fun x => ((D σ).eqGtTheoremPred.limUnder_eq_nrm_pow (NSAbsAverageAbs.ne_zero34 _)).symm
  have term : ∀ s : Fin (k * m'), dist (z (s + 1)) ((k : ℝ≥0)⁻¹ • h σ (s + 1)) ^ 2 =
      r ^ 2 + (k : ℝ)⁻¹ ^ 2 * G σ - 2 * (k : ℝ)⁻¹ * inner_ (z (s + 1)) (h σ (s + 1)) := fun s => by
    rw [dist_pow_eq_pow_add, nrm_smul_eq_mul_nrm, inner__smul_eq_mul_inner_2, hr, mul_pow, norm]
    push_cast
    ring
  have zero : nrm ((k : ℝ≥0)⁻¹ • (D σ).eqGtTheoremPred.eq20 (0, 1)) ^ 2 = (k : ℝ)⁻¹ ^ 2 * G σ := by
    rw [nrm_smul_eq_mul_nrm, mul_pow, ← (D σ).eqGtTheoremPred.limUnder_eq_nrm_pow (NSAbsAverageAbs.ne_zero34 _)]
    push_cast
    rfl
  have : NeZero (k * m') := ⟨Nat.mul_ne_zero hk.ne' hm.ne'⟩
  change 𝔼 s : Fin (k * m'), dist (z (s + 1)) ((k : ℝ≥0)⁻¹ • h σ (s + 1)) ^ 2 ≤ _
  rw [expect_congr rfl fun s _ => term s, zero, expect_sub_distrib, expect_add_distrib, ← mul_expect,
    ← mul_expect, Fintype.expect_const, Fintype.expect_const, div_eq_mul_inv]
  exact pow_add_inv_pow (by exact_mod_cast hk) hσ

end Arithmetic2.E.NSIsUniformP
