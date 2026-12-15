import Arithmetic.ExplicitBounds.CurveHeights.Value
import Arithmetic.ExplicitBounds.AevalOneMapEqAevalOneMap

noncomputable section
namespace ExplicitBounds2.CurveHeights2.NSAevalOneEval
open Arithmetic2
open D Polynomial

variable {F : Type} [Field F]

private theorem aevalOne_eval_eq_eval_one {K : Type} [Field K] (P : mvPolynomialFinSection K) (s : K) :
    (aevalOne P).eval s = MvPolynomial.eval ![1, s] P := by
  have key : (Polynomial.evalRingHom s).comp aevalOne = MvPolynomial.eval ![1, s] := by
    apply MvPolynomial.ringHom_ext
    · intro r
      simp [aevalOne]
    · intro i
      fin_cases i <;> simp [aevalOne]
  exact RingHom.congr_fun key P

private theorem eval_aeval_eq_eval_eq_gt_eval {K : Type} [Field K] (g : Fin 2 → mvPolynomialFinSection K) (v : Fin 2 → K) (P : mvPolynomialFinSection K) :
    MvPolynomial.eval v (MvPolynomial.aeval g P) =
        MvPolynomial.eval (fun i => MvPolynomial.eval v (g i)) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i hp => simp only [map_mul, MvPolynomial.aeval_X, MvPolynomial.eval_X, hp]

theorem totalDegree_eq_zero {D : ℕ} {Δ Φ : mvPolynomialFinSection F} (hΔ : Δ.IsHomogeneous D) (h6 : Δ ≠ 0)
    (hz : ∀ x z : AlgebraicClosure F, x ≠ 0 ∨ z ≠ 0 →
      MvPolynomial.eval ![x, z] (MvPolynomial.map (algebraMap F _) Δ) = 0 →
        MvPolynomial.eval ![x, z] (MvPolynomial.map (algebraMap F _) Φ) ≠ 0)
    {h : mvPolynomialFinSection F} (h1 : h ∣ Δ) (h2 : h ∣ Φ) : h.totalDegree = 0 := by
  by_contra h8
  have hinj : Function.Injective (MvPolynomial.map (σ := Fin 2)
      (algebraMap F (AlgebraicClosure F))) :=
    MvPolynomial.map_injective _ (algebraMap F (AlgebraicClosure F)).injective
  set Δ' := MvPolynomial.map (algebraMap F (AlgebraicClosure F)) Δ with h9
  set Φ' := MvPolynomial.map (algebraMap F (AlgebraicClosure F)) Φ with h10
  set h' := MvPolynomial.map (algebraMap F (AlgebraicClosure F)) h with hh'
  have h11 : Δ' ≠ 0 := fun h0 => h6 (hinj (by rw [← h9, h0, map_zero]))
  have h14 : Δ'.IsHomogeneous D := hΔ.map _
  have h15 : aevalOne Δ' ≠ 0 := fun h0 =>
    h11 (eq268 h14 (MvPolynomial.isHomogeneous_zero _ _ D) (by rw [h0, map_zero]))
  obtain ⟨c, hc⟩ : ∃ c, (aevalOne Δ').eval c ≠ 0 := by
    by_contra hc
    push Not at hc
    exact h15 (Polynomial.funext fun r => by simp [hc r])
  rw [aevalOne_eval_eq_eval_one] at hc
  set g : Fin 2 → mvPolynomialFinSection (AlgebraicClosure F) :=
    ![MvPolynomial.X 1, MvPolynomial.X 0 + MvPolynomial.C c * MvPolynomial.X 1] with hg
  have h16 : ∀ P : mvPolynomialFinSection (AlgebraicClosure F),
      MvPolynomial.aeval ![MvPolynomial.X 1 - MvPolynomial.C c * MvPolynomial.X 0, MvPolynomial.X 0]
        (MvPolynomial.aeval g P) = P := by
    intro P
    rw [← AlgHom.comp_apply, MvPolynomial.comp_aeval]
    conv_rhs => rw [← MvPolynomial.aeval_X_left_apply P]
    congr 2
    funext i
    fin_cases i <;> simp [hg]
  have hgh : ∀ i, (g i).IsHomogeneous 1 := by
    intro i
    fin_cases i
    · exact MvPolynomial.isHomogeneous_X _ _
    · exact (MvPolynomial.isHomogeneous_X _ _).add (MvPolynomial.isHomogeneous_C_mul_X _ _)
  have h17 : (MvPolynomial.aeval g Δ').IsHomogeneous (1 * D) := h14.aeval g hgh
  have h18 : MvPolynomial.eval ![0, 1] (MvPolynomial.aeval g Δ') ≠ 0 := by
    have h19 : (fun i => MvPolynomial.eval ![0, 1] (g i)) = ![1, c] := by
      funext i
      fin_cases i <;> simp [hg]
    rw [eval_aeval_eq_eval_eq_gt_eval, h19]
    exact hc
  have hdvd : MvPolynomial.aeval g h' ∣ MvPolynomial.aeval g Δ' :=
    map_dvd _ (map_dvd (MvPolynomial.map (algebraMap F (AlgebraicClosure F))) h1)
  have hpos : (MvPolynomial.aeval g h').totalDegree ≠ 0 := by
    intro h0
    rw [MvPolynomial.totalDegree_eq_zero_iff_eq_C] at h0
    have h20 : h' = MvPolynomial.C ((MvPolynomial.aeval g h').coeff 0) := by
      rw [← h16 h', h0]
      simp
    have hC : h = MvPolynomial.C (h.coeff 0) := hinj (by
      rw [← hh', h20, MvPolynomial.map_C]
      congr 1
      simpa [hh', MvPolynomial.coeff_map] using
          (congrArg (fun p : mvPolynomialFinSection (AlgebraicClosure F) => p.coeff 0) h20).symm)
    exact h8 (by rw [hC, MvPolynomial.totalDegree_C])
  have hle := totalDegree_le_aevalOne_natDegree h17 h18 hdvd
  obtain ⟨t, ht⟩ := IsAlgClosed.exists_root (aevalOne (MvPolynomial.aeval g h')) (fun hd => by
    have h0 := Polynomial.natDegree_eq_zero_iff_degree_le_zero.2 hd.le
    omega)
  have h22 : (fun i => MvPolynomial.eval ![1, t] (g i)) = ![t, 1 + c * t] := by
    funext i
    fin_cases i <;> simp [hg]
  have h24 : MvPolynomial.eval ![t, 1 + c * t] h' = 0 := by
    rw [← h22, ← eval_aeval_eq_eval_eq_gt_eval, ← aevalOne_eval_eq_eval_one]
    exact ht
  have hnz : t ≠ 0 ∨ 1 + c * t ≠ 0 := by
    by_cases h25 : t = 0
    · right
      simp [h25]
    · exact Or.inl h25
  obtain ⟨q, hq⟩ := h1
  obtain ⟨r, hr⟩ := h2
  refine hz t (1 + c * t) hnz ?_ ?_
  · rw [h9, hq, map_mul, map_mul, ← hh', h24, zero_mul]
  · rw [h10, hr, map_mul, map_mul, ← hh', h24, zero_mul]

end ExplicitBounds2.CurveHeights2.NSAevalOneEval
