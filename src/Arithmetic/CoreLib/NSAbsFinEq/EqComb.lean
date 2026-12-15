module

public import Arithmetic.CoreLib.NSAbsFinEq.AlgebraMapZModAlgebraicClosure

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section

namespace CoreLib.NSAbsFinEq.NSAddFintype
open MetricCone ModP

section Windows
variable {η x : ℝ}

theorem zero_lt12 (hη : η < 1 / 4) (hx : 0 < x) : 0 < lo η x := mul_pos hx (by linarith)

theorem le_upperEnd (hη : 0 < η) (hx : 0 < x) : lo η x ≤ upperEnd η x := mul_le_mul_of_nonneg_left (by linarith) hx.le

theorem zero_le_logRatio (hη : 0 < η) (h6 : η < 1 / 4) : 0 ≤ logRatio η :=
  Real.log_nonneg ((one_le_div (by linarith)).2 (by linarith))

theorem exp_logRatio_le_one (hη : 0 < η) (h6 : η < 1 / 4) : Real.exp (logRatio η) ≤ 1 + η := by
  rw [logRatio, Real.exp_log (div_pos (by linarith) (by linarith)), div_le_iff₀ (by linarith)]
  nlinarith

theorem logRatio_le_one (hη : 0 < η) (h6 : η < 1 / 4) : logRatio η ≤ 1 := by
  linarith [Real.add_one_le_exp (logRatio η), exp_logRatio_le_one hη h6]

theorem upperEnd_sub_le_one (hη : 0 < η) (h6 : η < 1 / 4) (hx : 0 < x) :
    upperEnd η x - lo η x ≤ (1 + η) * lo η x * logRatio η := by
  have hl := zero_lt12 h6 hx
  have hw := zero_le_logRatio hη h6
  have ratio : upperEnd η x = lo η x * Real.exp (logRatio η) := by
    rw [logRatio, Real.exp_log (div_pos (by linarith) (by linarith)), lo, upperEnd, mul_assoc,
      mul_div_cancel₀ _ (by linarith)]
  have conv : Real.exp (logRatio η) - 1 ≤ Real.exp (logRatio η) * logRatio η := by
    have h := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-logRatio η)) (Real.exp_pos (logRatio η)).le
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at h
    linarith
  have := mul_le_mul_of_nonneg_right (exp_logRatio_le_one hη h6) hw
  rw [ratio]
  nlinarith
end Windows

theorem mul_dist_aux_pow {L : Type*} [ValLattice L] (x : RFiltration L) (A : ℝ≥0)
    (int : Integrable (fun t : ℝ => t ^ (2 * 2)) x.lawOn) :
    (A * dist x (x.aux11 A)) ^ 2 ≤ ∫ t, t ^ (2 * 2) ∂x.lawOn := by
  rw [mul_pow, RFiltration.dist_aux_pow_eq_integral_max_abs, ← integral_const_mul]
  refine integral_mono_of_nonneg (ae_of_all _ fun t => by positivity) int (ae_of_all _ fun t => ?_)
  have hA : (0 : ℝ) ≤ A := A.2
  have h : A * max (|t| - A) 0 ≤ t ^ 2 := by
    rw [← sq_abs]
    rcases le_total (|t| - A) 0 with h | h
    · rw [max_eq_right h, mul_zero]
      positivity
    · rw [max_eq_left h]
      nlinarith [abs_nonneg t]
  have h0 : 0 ≤ A * max (|t| - A) 0 := by positivity
  dsimp only
  rw [← mul_pow, pow_mul]
  exact pow_le_pow_left₀ h0 h 2

variable {n : ℕ} {η : ℝ} {Λ : Finset ℝ} {σ : Type}

def eq48 (η : ℝ) (Λ : Finset ℝ) (a : σ × Fin n → ℝ≥0) (q : σ × Λ × Fin n) : ℝ≥0 :=
  a (q.1, q.2.2) * (lo η q.2.1).toNNReal

theorem add_eq_add6 (a b : σ × Fin n → ℝ≥0) : eq48 η Λ (a + b) = eq48 η Λ a + eq48 η Λ b :=
  funext fun _ => add_mul _ _ _

theorem smul_eq_smul14 (t : ℝ≥0) (a : σ × Fin n → ℝ≥0) : eq48 η Λ (t • a) = t • eq48 η Λ a :=
  funext fun _ => mul_assoc _ _ _

theorem eq_gt_eq_gt_mul_toNNReal (a : σ × Fin n → ℝ≥0) (α : σ) (l : Λ) (m : ℕ) :
    fn162 (fun j => eq48 η Λ a (α, l, j)) m = fn162 (fun j => a (α, j)) m * (lo η l).toNNReal := by
  simp only [fn162, eq48, Finset.sum_mul, ite_mul, zero_mul]

theorem toNNReal_eq (hη : η < 1 / 4) (hl : ∀ x ∈ Λ, 0 < x) (l : Λ) : ((lo η l).toNNReal : ℝ) = lo η l :=
  Real.coe_toNNReal _ (zero_lt12 hη (hl l l.2)).le

theorem sum_le_mul_sum {l : ℝ≥0} (hη : 0 < η) (hl : ∀ x ∈ Λ, 0 < x ∧ upperEnd η x ≤ l) (a : σ × Fin n → ℝ≥0) (α : σ)
    (x : Λ) : ∑ j, eq48 η Λ a (α, x, j) ≤ l * ∑ j, a (α, j) := by
  have : (lo η x).toNNReal ≤ l := Real.toNNReal_le_iff_le_coe.2 ((le_upperEnd hη (hl x x.2).1).trans (hl x x.2).2)
  simp only [eq48, ← Finset.sum_mul]
  rw [mul_comm]
  exact mul_le_mul_left this _

theorem sum_fin_sum_fin_mul_min_add [Fintype σ] [DecidableEq σ] (hη : η < 1 / 4) (hl : ∀ x ∈ Λ, 0 < x) (a b : σ × Fin n → ℝ≥0) :
    ∑ α, ∑ l : Λ, ∑ j : Fin n, ∑ j' : Fin n,
      (eq48 η Λ a (α, l, j) * eq48 η Λ b (α, l, j') : ℝ) * (min (j : ℕ) j' + 1) * logRatio η =
    ∑ x, ∑ y, (a x : ℝ) * eqMin σ n (∑ x ∈ Λ, lo η x ^ 2 * logRatio η) x y * b y := by
  simp only [Fintype.sum_prod_type, eqMin, mul_ite, ite_mul, mul_zero, zero_mul]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_comm, Finset.sum_comm (s := Finset.univ (α := σ))]
  refine Finset.sum_congr rfl fun j' _ => ?_
  rw [Finset.sum_ite_eq, ite_eq_left (Finset.mem_univ _), ← Finset.sum_coe_sort Λ, Finset.mul_sum, Finset.mul_sum,
    Finset.sum_mul]
  refine Finset.sum_congr rfl fun l _ => ?_
  simp only [eq48, NNReal.coe_mul, toNNReal_eq hη hl]
  ring

theorem sum_fin_mul_add (hη : η < 1 / 4) (hl : ∀ x ∈ Λ, 0 < x) (a : Unit × Fin n → ℝ≥0) :
    ∑ l : Λ, ∑ j : Fin n, (eq48 η Λ a ((), l, j) : ℝ) * (j + 1) * logRatio η =
      totalOf n (∑ x ∈ Λ, lo η x * logRatio η) fun j => a ((), j) := by
  rw [Finset.sum_comm, totalOf]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.sum_coe_sort Λ, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  simp only [eq48, NNReal.coe_mul, toNNReal_eq hη hl]
  ring

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : ModP.ModPSystem p}

theorem eq_comb2 [Fintype σ] (𝒥 : ModP.CombFintypeImp W n η Λ) (E : σ → Omega → ZMod (p ^ n)) (a : σ × Fin n → ℝ≥0) :
    eq21 𝒥 E a = 𝒥.comb E (eq48 η Λ a) := rfl

theorem addFintype (𝒥 : ModP.CombFintypeImp W n η Λ) (l : ℝ≥0) (hη : 0 < η ∧ η < 1 / 4) (hl : ∀ x ∈ Λ, 0 < x ∧ upperEnd η x ≤ l) :
    AddFintypeDecidableEq (eq21 𝒥) (∑ x ∈ Λ, lo η x ^ 2 * logRatio η) (∑ x ∈ Λ, lo η x * logRatio η) l where
  add E a b hE := by rw [eq_comb2, add_eq_add6, 𝒥.add_eq_add E _ _ hE]; rfl
  smul E t a hE := by rw [eq_comb2, smul_eq_smul14, 𝒥.smulEq2 E _ _ hE]; rfl
  gram E a b hE := (𝒥.gram E _ _ hE).trans (sum_fin_sum_fin_mul_min_add hη.2 (fun x hx => (hl x hx).1) a b)
  sub E i a hE h := 𝒥.sub E i _ hE fun q hq => by rw [h (q.1, q.2.2) hq, zero_mul]
  field157 E a g hE := 𝒥.field157 E _ g hE
  eq_gt E a α γ β χ x2 hβ hE h := by
    obtain ⟨β, rfl⟩ := hβ
    have := 𝒥.eq_gt E (eq48 η Λ a) α γ β χ 0 x2 hE fun x m => by
      have := mul_le_mul_left (h m) (lo η x).toNNReal
      rwa [← eq_gt_eq_gt_mul_toNNReal, ← eq_gt_eq_gt_mul_toNNReal] at this
    simpa [eq_comb2] using this
  omegaImpZModPowOmega E Z f a hE eqGt5 h := 𝒥.omegaImpZModPowOmega E Z f _ l hE eqGt5 fun x =>
    (sum_le_mul_sum hη.1 hl a () x).trans (mul_le_of_le_one_right' h)
  mod E E' a hE x3 := 𝒥.omegaImpZModPowGe E E' (eq48 η Λ a) _ hE x3 (sum_le_mul_sum hη.1 hl a ())
  omegaImpZMod E Z a hE eqGt5 := by
    rw [fn225, one_smul]
    exact (𝒥.omegaImpZMod2 E Z _ hE eqGt5).trans (sum_fin_mul_add hη.2 (fun x hx => (hl x hx).1) a)
  fintypeDecidableEqImpOmegaImp2 E a hE := 𝒥.fintypeDecidableEqImpOmegaImp2 E _ hE
  prod E Z a b y y' hE eqGt5 hy hy' := 𝒥.prod E Z _ _ y y' hE eqGt5 hy hy'
  mean E a hE := 𝒥.mean E _ hE
  tail E a A hE := by
    obtain ⟨int, bound⟩ := 𝒥.moment E (eq48 η Λ a) 2 hE
    refine (mul_dist_aux_pow _ A int).trans (bound.trans_eq ?_)
    norm_num [eq_comb2, Nat.doubleFactorial]

end CoreLib.NSAbsFinEq.NSAddFintype
