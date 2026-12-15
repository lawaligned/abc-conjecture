import Arithmetic.E.Lifting.Lifts

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.E.Lifting
open CoreLib CoreLib.ModP MetricCone
open CoreLib.ModP.NSImpImp2 (fn144)

namespace FactPrimeImpFactPrime13

variable {X : Type*} [MetricSpace X] [MetricCone X]

theorem nrm_le_nrm_add_dist (x y : X) : nrm x ≤ nrm y + dist x y := by
  unfold nrm
  linarith [dist_triangle x y 0]

theorem inner__le_nrm_mul (x y : X) : inner_ x y ≤ nrm x * nrm y := by
  have h₁ := nrm_le_nrm_add_dist x y
  have h₂ := nrm_le_nrm_add_dist y x
  rw [dist_comm] at h₂
  have h₃ : 0 ≤ (dist x y - (nrm x - nrm y)) * (dist x y + (nrm x - nrm y)) :=
    mul_nonneg (by linarith) (by linarith)
  unfold inner_
  nlinarith

end FactPrimeImpFactPrime13

open FactPrimeImpFactPrime13 in
theorem factPrime53 : FactPrimeImpFactPrime13 := by
  intro hT hH p _ _ V n t η l ν r e r₀ q y a σ hR hν hq he fn94
  obtain ⟨γ, μ, hγ⟩ := hT hR (by linarith) hq
  have h6 : (0 : ℝ) < t := by linarith [hR.le24]
  have h8 : 3 / t ≤ 1 := by rw [div_le_one h6]; linarith [hR.le24]
  have h9 : 0 ≤ 3 / t := by positivity
  have hμ : ν - 3 / t ≤ μ := by
    have h := nrm_le_nrm_add_dist (q σ) (γ σ)
    rw [(hq σ).1, (hγ σ).1, dist_comm] at h
    linarith [(hγ σ).2.1]
  have h10 : 0 < μ := by linarith
  have hS : ∑ v, (μ - dist (a v) (γ (fn144 _ v))) - mulUpperEndSub η l / (ν - 1) ≤
      nrm (eqGt5 p (fn144 _) a σ) := by
    have h := ((hγ σ).2.2 a fun v => (fn94 v).2.2.1).trans (inner__le_nrm_mul _ _)
    rw [(hγ σ).1, mul_comm (nrm _)] at h
    exact le_of_mul_le_mul_left h h10
  have elimEqGtNodeAbbrev : ∀ v, nrm (a v) - μ + dist (a v) (γ (fn144 _ v)) ≤
      if (v : ℕ) < 2 then 2 * e + 2 * r₀ else e ^ 2 / ν + 2 * r₀ := by
    intro v
    obtain ⟨hy, x2, -, ha⟩ := fn94 v
    obtain ⟨h11, x3, -⟩ := hγ (fn144 _ v)
    have h14 := (hq (fn144 _ v)).1
    have h15 : dist (y v) (γ (fn144 _ v)) ≤ e - 1 + 3 / t := by
      linarith [dist_triangle (y v) (q (fn144 _ v)) (γ (fn144 _ v)), dist_comm (q (fn144 _ v)) (γ (fn144 _ v))]
    have hay := nrm_le_nrm_add_dist (a v) (fn71 v • y v)
    have h16 := dist_triangle (a v) (fn71 v • y v) (γ (fn144 _ v))
    unfold fn71 at hay h16 ha
    split_ifs at hay h16 ha ⊢ with h17
    · rw [one_smul] at hay h16 ha
      have hr := nrm_le_nrm_add_dist (y v) (q (fn144 _ v))
      rw [hy, h14] at hr
      rw [hy] at hay
      linarith
    · have h18 := hH (γ (fn144 _ v)) (y v) e ν (by linarith) (by linarith) (by rw [h11]; linarith)
      rw [MetricCone.nrm_smul_eq_mul_nrm, hy] at hay
      rw [hy] at h18
      push_cast at hay h18
      linarith
  have hsum : ∑ v : Fin (fn122 t + 2), (nrm (a v) - μ + dist (a v) (γ (fn144 _ v))) ≤
      2 * (2 * e + 2 * r₀) + fn122 t * (e ^ 2 / ν + 2 * r₀) := by
    refine (Finset.sum_le_sum fun v _ => elimEqGtNodeAbbrev v).trans (le_of_eq ?_)
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
    simp only [Fin.val_zero, Fin.val_succ]
    simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    ring
  have hsplit : ∑ v, nrm (a v) - ∑ v, (μ - dist (a v) (γ (fn144 _ v))) =
      ∑ v, (nrm (a v) - μ + dist (a v) (γ (fn144 _ v))) := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun v _ => by ring
  have h19 : mulUpperDivSub t η l ν e (2 * r₀) =
      mulUpperEndSub η l / (ν - 1) + (2 * (2 * e + 2 * r₀) + fn122 t * (e ^ 2 / ν + 2 * r₀)) := by
    unfold mulUpperDivSub
    ring
  rw [h19]
  linarith

end Arithmetic2.E.Lifting
