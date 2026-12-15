import Arithmetic.ExplicitBounds.SubspaceTheorem.FieldKappaMulMulAdd
import Arithmetic.Roth.Subspace.Kappa2
import Arithmetic.NSFactPrimeField.CoeffZeroNeZero

noncomputable section
namespace ExplicitBounds2.SubspaceTheorem2.NSLeCoeffEq
open Arithmetic2 Arithmetic2.Roth2 Arithmetic2.Roth2.Subspace2
open CoreLib CoreLib.JetTheory.Jet MvPolynomial _root_.NumberField Arithmetic2

theorem leImp_eq_gt_add {B cF : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ}
    (hO : ∀ N q d t u, 2 ≤ N → 1 ≤ d → FieldCriterion d (FinSubOneFinSub N q d) (FinSubOne N q d) (mulAddPowMul N q t + 1) (d + 1)
      (5 * addMulAddAddMulAddAdd N q d t u ^ 2) (B N q d t u) (B N q d t u))
    (hW : FintypeZeroLtImpFieldCriterion) (hP : LeImpOne11) (hD : FieldNumberFieldFinImpMatrix) (hF : LeImpField7 cF) (hA : LeImpOne4) :
    LeImpFieldNumberFieldFinrank fun N q d t u => (B N q d t u + 1) * (cF N q d t u + 1) := by
  intro N q d t u hN F _ _ hd x2 hB T x3 x4 y hy c a J hc x5 x6 x7 x8 x9 x10 x11 hvol tendstoAtTop
      hT ξ hξ x12
  by_contra hcon
  push_neg at hcon
  have h6 : 1 ≤ d := by rw [← hd]; exact Module.finrank_pos
  obtain ⟨x13, hcR, hdk, x14, hgk, x15⟩ := hP N q d t u hN h6
  obtain ⟨hD0, hD1⟩ := hD F q N x2
  have h8 : 0 < addMulAddAddMulAddAdd N q d t u := by omega
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = B N q d t u := ⟨_, rfl⟩
  obtain ⟨o, ho⟩ : ∃ o : ℝ, o = (cF N q d t u : ℝ) * oneAddLog x2 := ⟨_, rfl⟩
  have h9 : (0 : ℝ) ≤ Q := Nat.cast_nonneg _
  have hc0 : (0 : ℝ) ≤ cF N q d t u := Nat.cast_nonneg _
  have h10 : (1 : ℝ) ≤ oneAddLog x2 := by linarith
  have hJ' : ((Q : ℝ) + 1) * ((cF N q d t u : ℝ) + 1) * oneAddLog x2 ≤ J := by
    simp only [← hQ] at tendstoAtTop
    push_cast at tendstoAtTop
    exact tendstoAtTop
  have e1 : ((Q : ℝ) + 1) * ((cF N q d t u : ℝ) + 1) * oneAddLog x2 =
      Q * o + Q * oneAddLog x2 + o + oneAddLog x2 := by rw [ho]; ring
  have h11 : 0 ≤ o := by rw [ho]; positivity
  have h14 : (Q : ℝ) ≤ Q * oneAddLog x2 := le_mul_of_one_le_right h9 h10
  have h15 : (Q : ℝ) * (1 + Real.log |(discr F : ℝ)|) ≤ Q * oneAddLog x2 :=
      mul_le_mul_of_nonneg_left hD1 h9
  have hsum : (Q : ℝ) * o + Q * oneAddLog x2 + o + oneAddLog x2 ≤ J := e1 ▸ hJ'
  have h16 : 0 ≤ (Q : ℝ) * oneAddLog x2 := mul_nonneg h9 (by linarith only [h10])
  have h17 : 0 ≤ (Q : ℝ) * o := mul_nonneg h9 h11
  have h18 : (Q : ℝ) * o ≤ J := by linarith only [hsum, h16, h11, h10]
  have h19 : (Q : ℝ) ≤ J := by linarith only [hsum, h14, h17, h11, h10]
  have h20 : (Q : ℝ) * (1 + Real.log |(discr F : ℝ)|) ≤ J := by
    linarith only [hsum, h15, h17, h11, h10]
  have h22 : o ≤ J := by linarith only [hsum, h17, h16, h10]
  obtain ⟨z, arg47, M, M₀, x16, j₁, j₂, c', h', fd⟩ :=
    hF N q d t u hN F hd x2 hB T x3 x4 y hy c a J hc x5 x6 x7 x8 x9 x10 x11 hvol
        (ho ▸ h22) hT ξ hξ x12 hcon
  rw [← ho] at fd
  have h24 := hO N q d t u hN h6
  rw [← hQ] at h24
  obtain ⟨p, hp, σ, x17, hkp, hσ, x18⟩ := hW d (FinSubOneFinSub N q d) (FinSubOne N q d) (mulAddPowMul N q t + 1) (d + 1)
      (addMulAddAddMulAddAdd N q d t u) Q Q
    h8 h24 F hd J z (fieldKappaMulMulAdd N q d t (𝓞 F) x2 arg47 M M₀ x16 j₁ j₂) absZeroEq19 (absZeroEq13 N q d t u)
    (absInlEq12 N q d t c' h') (absZeroEq24 N q d t u h') (normMulNorm2 z x2 M M₀) h19 h20
        (fun l => ⟨fd.size l, fd.weight l⟩)
    (fun i => ⟨x15 _ _ _ _ _ _ _ _ i,
      fun a => (mul_le_mul_of_nonneg_left (fd.coeff i a) h9).trans h18, fd.rel i⟩)
    (fun j hj => ⟨hgk j (by omega), (fd.field20 j (by omega)).1, (fd.field20 j (by omega)).2.1,
      (fd.field20 j (by omega)).2.2⟩) fd.ne fd.small
  have h25 : ∀ {x : ℤ}, (p : ℤ) ∣ x → (x ∣ normMulNorm2 z x2 M M₀) → False := fun h1 h2 => x17 (h1.trans h2)
  have h26 : ¬ (p : ℤ) ∣ M := fun h => h25 h ((dvd_mul_left _ _).mul_right _ |>.mul_right _)
  have h27 : ¬ (p : ℤ) ∣ M₀ := fun h => h25 h ((dvd_mul_left _ _).mul_right _)
  have h28 : ∀ i f, (σ i (x2 f).det).coeff 0 ≠ 0 := fun i f =>
    NSFactPrimeField.coeff_zero_ne_zero2 (hσ (x2 f).det) (fun h => h25 h (Dvd.dvd.mul_left (Finset.dvd_prod_of_mem _
      (Finset.mem_univ f)) _)) i
  obtain ⟨ex, hmem⟩ := hA N q d t u hN h6 p hkp
      (𝓞 F) σ x2 arg47 M M₀ x16 j₁ j₂ fd.le25 fd.ne6 h26 h27 h28
    c' h' fd.fn222 fd.hb
  have hz := x18 _ hmem
  have up := NSFactPrimeField.coeff_zero_ne_zero2 (hσ (z FinSubOneFinSub.fn235)) (fun h => h25 h
    (((((dvd_mul_right _ _).mul_right _).mul_right _).mul_right _).mul_right _))
  have x19 := NSFactPrimeField.coeff_zero_ne_zero2 (hσ (z FinSubOneFinSub.g)) (fun h => h25 h
    (((((dvd_mul_left _ _).mul_right _).mul_right _).mul_right _).mul_right _))
  have finPowAddOneImp := NSFactPrimeField.coeff_zero_ne_zero2 (hσ (z FinSubOneFinSub.fn145)) (fun h => h25 h
    ((((dvd_mul_left _ _).mul_right _).mul_right _).mul_right _))
  simp only [map_prod, map_mul, map_pow, NSFactPrimeField.eq_gt_add_one_inclOf_eq_gt] at hz
  exact Finset.prod_ne_zero_iff.2 (fun i _ =>
      mul_ne_zero (mul_ne_zero (pow_ne_zero _ (pow_ne_zero _ (up i)))
    (pow_ne_zero _ (pow_ne_zero _ (x19 i)))) (pow_ne_zero _ (pow_ne_zero _ (finPowAddOneImp i)))) hz

end ExplicitBounds2.SubspaceTheorem2.NSLeCoeffEq
