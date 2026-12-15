import Arithmetic.E.Lifting.Lifts
import Arithmetic.CoreLib.NSAbsFinEq.SumMemNrmFrobLimit
import Arithmetic.CoreLib.ModP.InjectiveEqGtZeroDefAlgebraicClosureZMod
import Arithmetic.CoreLib.ModP.DistGeZeroMul

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.E.Lifting
open CoreLib CoreLib.ModP MetricCone
open CoreLib.ModP.NSImpImp2 (fn144)

section Sec129
variable {K : Type} [Field K] {M : FinSystem.{0} K} {k : ℕ} {c : Fin k → ℤ}

open Classical in
private def imageEqGt (K : Type) [Field K] (c : Fin k → ℤ) : Finset (OnePoint K) :=
  Finset.univ.image fun i => ((c i : K) : OnePoint K)

open Classical in
private def existsOnePointEq (c : Fin k → ℤ) (z : Fin k → M.F) (v : OnePoint K) : M.F :=
  if h : ∃ i, ((c i : K) : OnePoint K) = v then z h.choose else 0

private theorem eqGt_eq_frobLimit_imageEq [Infinite K] (p : ℕ) [Fact p.Prime] [CharP K p] [PerfectRing K p] (z : Fin k → M.F)
    (s : ℤ) : eqGt5 p c z s = frobLimit p (imageEqGt K c) (existsOnePointEq c z) ((s : K) : OnePoint K) := rfl

private theorem existsOne_average_eq_zero {z : Fin k → M.F} (hz : ∀ i, (z i).average = 0) (v : OnePoint K) :
    (existsOnePointEq c z v).average = 0 := by
  unfold existsOnePointEq
  split_ifs
  · exact hz _
  · exact RFiltration.zero_average_eq_zero

variable (hc : Function.Injective fun i => (c i : K))
include hc

private theorem existsOne_onePoint_eq (z : Fin k → M.F) (i : Fin k) : existsOnePointEq c z ((c i : K) : OnePoint K) = z i := by
  have h : ∃ i', ((c i' : K) : OnePoint K) = ((c i : K) : OnePoint K) := ⟨i, rfl⟩
  rw [existsOnePointEq, dite_eq_left h, hc (OnePoint.coe_injective h.choose_spec)]

private theorem sum_mem_imageEq_eq {A : Type} [AddCommMonoid A] (f : OnePoint K → A) :
    ∑ v ∈ imageEqGt K c, f v = ∑ i, f ((c i : K) : OnePoint K) := by
  classical
  exact Finset.sum_image fun _ _ _ _ e => hc (OnePoint.coe_injective e)

private theorem imageEq_card_eq : (imageEqGt K c).card = k := by
  classical
  rw [imageEqGt, Finset.card_image_of_injective _ fun _ _ e => hc (OnePoint.coe_injective e), Finset.card_univ,
    Fintype.card_fin]
end Sec129

private theorem ne9 {K : Type} [Ring K] {p : ℕ} [CharP K p] {a b : ℤ} (h0 : a < b) (hp : b - a < p) :
    (a : K) ≠ b := by
  intro e
  have h : ((b - a : ℤ) : K) = 0 := by rw [Int.cast_sub, e, sub_self]
  rw [CharP.intCast_eq_zero_iff K p] at h
  obtain ⟨m, hm⟩ := h
  rcases lt_trichotomy m 0 with hm0 | rfl | hm0
  · nlinarith
  · omega
  · nlinarith

private theorem injective_fin_eq_gt_add_one_and (K : Type) [Field K] {p k h : ℕ} [CharP K p] (hp : h + 1 + k < p) :
    (Function.Injective fun i : Fin k => ((((i : ℕ) : ℤ) + 1 : ℤ) : K)) ∧
      (Function.Injective fun v : Fin (h + 2) => ((fn144 (h + 2) v : ℤ) : K)) ∧
      ∀ (i : Fin k) (v : Fin (h + 2)), ((((i : ℕ) : ℤ) + 1 : ℤ) : K) ≠ ((fn144 (h + 2) v : ℤ) : K) := by
  refine ⟨fun i j e => ?_, NSImpImp2.injective_eq K p (by omega), fun i v e => ?_⟩
  · rcases lt_trichotomy (i : ℕ) j with hij | hij | hij
    · exact absurd e (ne9 (by omega) (by omega))
    · exact Fin.ext hij
    · exact absurd e.symm (ne9 (by omega) (by omega))
  · refine ne9 (p := p) ?_ ?_ e.symm
    · simp only [fn144]; omega
    · simp only [fn144]; omega

theorem factPrime129 : FactPrimeNeZeroModPSystemImp := by
  intro p _ _ V n t η l ν q le_mul_pow_mul_and hν eq37
  unfold NrmEqAnd at eq37
  have t0 : 0 < t := by linarith [le_mul_pow_mul_and.le24]
  have t1 : 1 ≤ t := by linarith [le_mul_pow_mul_and.le24]
  have hl : l ≤ ⌈l⌉₊ := Nat.le_ceil l
  have h6 : (⌈l⌉₊ : ℝ) < l + 1 := Nat.ceil_lt_add_one (by linarith [le_mul_pow_mul_and.par.field51])
  have h8 : t ^ 7 + 3 ≤ l := by
    have a : t ≤ t ^ 7 := le_self_pow₀ t1 (by norm_num)
    have b : t ≤ t ^ 13 := le_self_pow₀ t1 (by norm_num)
    have : t ^ 7 * t ≤ t ^ 7 * t ^ 13 := mul_le_mul_of_nonneg_left b (by positivity)
    nlinarith [le_mul_pow_mul_and.pow, pow_add t 7 13, le_mul_pow_mul_and.le24]
  have hh : (fn122 t : ℝ) < t ^ 7 + 1 := Nat.ceil_lt_add_one (by positivity)
  generalize hk : ⌈l⌉₊ = k at eq37 hl h6
  generalize hH : fn122 t = h at hh ⊢
  have hp : h + 1 + k < p := by
    have : (h : ℝ) + 1 + k < p := by linarith [le_mul_pow_mul_and.par.lp]
    exact_mod_cast this
  have h9 : 3 ≤ k := by
    have : (3 : ℝ) ≤ k := by linarith [pow_pos t0 7]
    exact_mod_cast this
  obtain ⟨hc', hc, hd⟩ := injective_fin_eq_gt_add_one_and (AlgebraicClosure (ZMod p)) hp
  have h10 : (0 : ℝ) < k := by positivity
  set c' : Fin k → ℤ := fun i => ((i : ℕ) : ℤ) + 1
  set z : Fin k → V.M.F := fun i => q (c' i)
  set g : ℤ → V.M.F := eqGt5 p c' z
  have hz : ∑ i, nrm (z i) = k * ν := by simp [z, fun σ => (eq37 σ).1]
  have h11 : ∀ σ, nrm (g σ) = nrm (g 0) := fun σ => by
    simp only [g, eqGt_eq_frobLimit_imageEq]
    exact nrm_frobLimit_eq_nrm_frobLimit p _ _ _ _
  refine ⟨fun σ => (k : ℝ≥0)⁻¹ • g σ, (k : ℝ)⁻¹ * nrm (g 0), fun σ => ?_⟩
  obtain ⟨hq, -, hg⟩ := eq37 σ
  obtain ⟨low, imp2⟩ := hg (g σ) rfl
  have h14 : nrm ((k : ℝ≥0)⁻¹ • g σ) = (k : ℝ)⁻¹ * nrm (g σ) := by rw [nrm_smul_eq_mul_nrm]; simp
  have hdist : dist ((k : ℝ≥0)⁻¹ • g σ) (q σ) ≤ 3 / t := by
    have e : q σ = (k : ℝ≥0)⁻¹ • ((k : ℝ≥0) • q σ) := by
      rw [smul_smul, inv_mul_cancel₀ (by positivity), one_smul]
    rw [e, MetricCone.dist_smul_eq_mul_dist]
    calc ((k : ℝ≥0)⁻¹ : ℝ) * dist (g σ) ((k : ℝ≥0) • q σ) ≤ (k : ℝ)⁻¹ * (3 * l / t) := by
          push_cast; gcongr
      _ = 3 / t * (l / k) := by ring
      _ ≤ 3 / t := mul_le_of_le_one_right (by positivity) ((div_le_one h10).2 hl)
  refine ⟨by rw [h14, h11], hdist, fun a ha => ?_⟩
  set G := nrm (g σ) with hG
  have h15 : 0 ≤ G := zero_le_nrm _
  rw [← h11 σ, ← hG]
  have key : k * ν - G ≤ mulUpperEndSub η l / (ν - 1) := by
    have h16 : 0 ≤ k * ν - G := by linarith [(nrm_eqGt_le_sum p hc' z σ).trans_eq hz]
    have distFrobIterInv : ν - (k : ℝ)⁻¹ * G ≤ 3 / t := by
      have := NSImpImp2.abs_nrm_sub_nrm (q σ) ((k : ℝ≥0)⁻¹ • g σ)
      rw [hq, h14, dist_comm] at this
      exact (le_abs_self _).trans (this.trans hdist)
    have h17 : 3 / t ≤ 2 := by rw [div_le_iff₀ t0]; linarith [le_mul_pow_mul_and.le24]
    have h18 : k * (ν - 2) ≤ G := by
      have : k * (ν - (k : ℝ)⁻¹ * G) ≤ k * 2 := mul_le_mul_of_nonneg_left (by linarith) h10.le
      rw [mul_sub, ← mul_assoc, mul_inv_cancel₀ h10.ne', one_mul] at this
      linarith
    rw [le_div_iff₀ (by linarith)]
    have : 2 * k * ((k * ν - G) * (ν - 1)) ≤ 2 * k * mulUpperEndSub η l := by
      nlinarith [mul_le_mul_of_nonneg_left (show 2 * k * (ν - 1) ≤ k * ν + G by linarith) h16]
    exact le_of_mul_le_mul_left this (by positivity)
  have field101 : Disjoint (imageEqGt (AlgebraicClosure (ZMod p)) (fn144 (h + 2))) (imageEqGt _ c') := by
    rw [Finset.disjoint_left]
    intro x hx hx'
    simp only [imageEqGt, Finset.mem_image, Finset.mem_univ, true_and] at hx hx'
    obtain ⟨v, rfl⟩ := hx
    obtain ⟨i, e⟩ := hx'
    exact hd i v (OnePoint.coe_injective e)
  have test := NSAbsFinEq.sum_mem_nrm_frobLimit p V.mass _ _ field101 (by rw [imageEq_card_eq hc']; exact h9) (existsOnePointEq (fn144 (h + 2)) a)
    (fun _ => 0) (existsOnePointEq c' z)
    (fun v => ⟨existsOne_average_eq_zero ha v, RFiltration.zero_average_eq_zero, existsOne_average_eq_zero (fun i => (eq37 _).2.1) v⟩) (k : ℝ≥0)
    (by rw [imageEq_card_eq hc']; simp) ((σ : AlgebraicClosure (ZMod p)) : OnePoint _)
  have hz' : ∑ v ∈ imageEqGt _ c', nrm (existsOnePointEq c' z v) = k * ν := by
    rw [sum_mem_imageEq_eq hc', ← hz]
    exact Finset.sum_congr rfl fun i _ => congrArg nrm (existsOne_onePoint_eq hc' z i)
  simp only [zero_eq, inner__zero_eq_zero3, Finset.sum_const_zero, add_zero, sum_mem_imageEq_eq hc, existsOne_onePoint_eq hc, hz',
    ← eqGt_eq_frobLimit_imageEq] at test
  change ∑ v, (G ^ 2 / ((k : ℝ≥0) : ℝ) - dist (a v) ((k : ℝ≥0)⁻¹ • g (fn144 (h + 2) v)) * G) - G * (k * ν - G) ≤
    inner_ (eqGt5 p (fn144 (h + 2)) a σ) (g σ) at test
  change _ ≤ inner_ (eqGt5 p (fn144 (h + 2)) a σ) ((k : ℝ≥0)⁻¹ • g σ)
  rw [inner__smul_eq_mul_inner_2]
  have e : ∑ v, (G ^ 2 / ((k : ℝ≥0) : ℝ) - dist (a v) ((k : ℝ≥0)⁻¹ • g (fn144 (h + 2) v)) * G) =
      G * ∑ v, ((k : ℝ)⁻¹ * G - dist (a v) ((k : ℝ≥0)⁻¹ • g (fn144 (h + 2) v))) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by push_cast; ring
  rw [e] at test
  have main : G * (∑ v, ((k : ℝ)⁻¹ * G - dist (a v) ((k : ℝ≥0)⁻¹ • g (fn144 (h + 2) v))) - mulUpperEndSub η l / (ν - 1))
      ≤ inner_ (eqGt5 p (fn144 (h + 2)) a σ) (g σ) := by
    nlinarith [mul_le_mul_of_nonneg_left key h15]
  push_cast
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left main (by positivity)

end Arithmetic2.E.Lifting
