import Arithmetic.ExplicitBounds.SubspaceTheorem.AbsInlKappa13KappaMul
import Arithmetic.Roth.Subspace.Kappa2
import Arithmetic.NSFactPrimeField.CoeffZeroNeZero
section

noncomputable section
namespace ExplicitBounds2.SubspaceTheorem2
open Arithmetic2 Arithmetic2.Roth2 Arithmetic2.Roth2.Subspace2
open CoreLib CoreLib.JetTheory.Jet MvPolynomial _root_.NumberField Arithmetic2

def kappa29 (B : ℕ → ℕ) (cF : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) (N q d t u : ℕ) : ℕ :=
  (B (5 * kappa22 N q d t u ^ 2) + 1) * (cF N q d t u + 1)

theorem leImp_eq_gt_add_one_mul_add {B cF : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ}
    (hO : ∀ N q d t u, 2 ≤ N → 1 ≤ d → FieldCriterion d (FinSubOne3 N q d (kappa5 N t)) (FinSubOne2 N q d (kappa5 N t))
      (kappa10 N q t + 1) (d + 1) (5 * kappa22 N q d t u ^ 2) (B N q d t u) (B N q d t u))
    (hW : FintypeZeroLtImpFieldCriterion) (hP : LeImpOne15) (hD : FieldNumberFieldFinImpMatrix) (hF : LeImpField2 cF) (hA : LeImpOne8) :
    LeImpField8 fun N q d t u => (B N q d t u + 1) * (cF N q d t u + 1) := by
  intro N q d t u hN F _ _ hd x2 hB T x3 x4 y hy c a J hc x5 x6 x7 x8 x9 x10 x11 hvol tendstoAtTop
      ξ hξ x12
  by_contra hcon
  push_neg at hcon
  have h8 : 1 ≤ d := by rw [← hd]; exact Module.finrank_pos
  obtain ⟨x13, hcR, hdk, x14, hgk, x15⟩ := hP N q d t u hN h8
  obtain ⟨hD0, hD1⟩ := hD F q N x2
  have h9 : 0 < kappa22 N q d t u := by omega
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = B N q d t u := ⟨_, rfl⟩
  obtain ⟨o, ho⟩ : ∃ o : ℝ, o = (cF N q d t u : ℝ) * oneAddLog x2 := ⟨_, rfl⟩
  have h10 : (0 : ℝ) ≤ Q := Nat.cast_nonneg _
  have hc0 : (0 : ℝ) ≤ cF N q d t u := Nat.cast_nonneg _
  have h11 : (1 : ℝ) ≤ oneAddLog x2 := by linarith
  have hJ' : ((Q : ℝ) + 1) * ((cF N q d t u : ℝ) + 1) * oneAddLog x2 ≤ J := by
    simp only [← hQ] at tendstoAtTop
    push_cast at tendstoAtTop
    exact tendstoAtTop
  have e1 : ((Q : ℝ) + 1) * ((cF N q d t u : ℝ) + 1) * oneAddLog x2 =
      Q * o + Q * oneAddLog x2 + o + oneAddLog x2 := by rw [ho]; ring
  have h14 : 0 ≤ o := by rw [ho]; positivity
  have h15 : (Q : ℝ) ≤ Q * oneAddLog x2 := le_mul_of_one_le_right h10 h11
  have h16 : (Q : ℝ) * (1 + Real.log |(discr F : ℝ)|) ≤ Q * oneAddLog x2 := mul_le_mul_of_nonneg_left
      hD1 h10
  have hsum : (Q : ℝ) * o + Q * oneAddLog x2 + o + oneAddLog x2 ≤ J := e1 ▸ hJ'
  have h17 : 0 ≤ (Q : ℝ) * oneAddLog x2 := mul_nonneg h10 (by linarith only [h11])
  have h18 : 0 ≤ (Q : ℝ) * o := mul_nonneg h10 h14
  have h19 : (Q : ℝ) * o ≤ J := by linarith only [hsum, h17, h14, h11]
  have h20 : (Q : ℝ) ≤ J := by linarith only [hsum, h15, h18, h14, h11]
  have h22 : (Q : ℝ) * (1 + Real.log |(discr F : ℝ)|) ≤ J := by
      linarith only [hsum, h16, h18, h14, h11]
  have h24 : o ≤ J := by linarith only [hsum, h18, h17, h11]
  obtain ⟨z, arg47, M, M₀, x16, j₁, j₂, c', h', fd⟩ :=
    hF N q d t u hN F hd x2 hB T x3 x4 y hy c a J hc x5 x6 x7 x8 x9 x10 x11 hvol (ho ▸
        h24) ξ hξ x12 hcon
  rw [← ho] at fd
  have h6 := hO N q d t u hN h8
  rw [← hQ] at h6
  obtain ⟨p, hp, σ, x17, hkp, hσ, x18⟩ := hW d (FinSubOne3 N q d (kappa5 N t)) (FinSubOne2 N q d (kappa5 N
      t)) (kappa10 N q t + 1) (d + 1) (kappa22 N q d t u) Q Q
    h9 h6 F hd J z (absInlKappa13KappaMul N q d t (𝓞 F) x2 arg47 M M₀ x16 j₁ j₂) absZeroEq18 (absZeroEqGtKappa12 N q d t u)
    (absInlEq15 N q d t c' h') (absZeroEqGtMul N q d t u h') (normMulNorm z x2 M M₀) h20 h22 (fun l => ⟨fd.size l,
        fd.weight l⟩)
    (fun i => ⟨x15 _ _ _ _ _ _ _ _ i,
      fun a => (mul_le_mul_of_nonneg_left (fd.coeff i a) h10).trans h19, fd.rel i⟩)
    (fun j hj => ⟨hgk j (by omega), (fd.field20 j (by omega)).1, (fd.field20 j (by omega)).2.1,
      (fd.field20 j (by omega)).2.2⟩) fd.ne fd.small
  have h25 : ∀ {x : ℤ}, (p : ℤ) ∣ x → (x ∣ normMulNorm z x2 M M₀) → False := fun h1 h2 => x17 (h1.trans h2)
  have h26 : ¬ (p : ℤ) ∣ M := fun h => h25 h ((dvd_mul_left _ _).mul_right _ |>.mul_right _)
  have h27 : ¬ (p : ℤ) ∣ M₀ := fun h => h25 h ((dvd_mul_left _ _).mul_right _)
  have h28 : ∀ i f, (σ i (x2 f).det).coeff 0 ≠ 0 := fun i f =>
    NSFactPrimeField.coeff_zero_ne_zero2 (hσ (x2 f).det) (fun h => h25 h (Dvd.dvd.mul_left (Finset.dvd_prod_of_mem _
      (Finset.mem_univ f)) _)) i
  obtain ⟨ex, hmem⟩ := hA N q d t u hN h8 p hkp (𝓞 F) σ x2 arg47 M M₀ x16 j₁ j₂ fd.le25 fd.ne6 h26
      h27 h28
    c' h' fd.fn222 fd.hb
  have hz := x18 _ hmem
  have up := NSFactPrimeField.coeff_zero_ne_zero2 (hσ (z FinSubOne3.fn235)) (fun h => h25 h
    (((((dvd_mul_right _ _).mul_right _).mul_right _).mul_right _).mul_right _))
  have x19 := NSFactPrimeField.coeff_zero_ne_zero2 (hσ (z FinSubOne3.g)) (fun h => h25 h
    (((((dvd_mul_left _ _).mul_right _).mul_right _).mul_right _).mul_right _))
  have finPowAddOneImp := NSFactPrimeField.coeff_zero_ne_zero2 (hσ (z FinSubOne3.fn145)) (fun h => h25 h
    ((((dvd_mul_left _ _).mul_right _).mul_right _).mul_right _))
  simp only [map_prod, map_mul, map_pow, NSFactPrimeField.eq_gt_add_one_inclOf_eq_gt] at hz
  exact Finset.prod_ne_zero_iff.2 (fun i _ => mul_ne_zero (mul_ne_zero (pow_ne_zero _
      (pow_ne_zero _ (up i)))
    (pow_ne_zero _ (pow_ne_zero _ (x19 i)))) (pow_ne_zero _ (pow_ne_zero _ (finPowAddOneImp i)))) hz

theorem leImp_kappa29 {B : ℕ → ℕ} {cF : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ} (hO : FintypeCardLe6 B)
    (hW : FintypeZeroLtImpFieldCriterion) (hP : LeImpOne15) (hD : FieldNumberFieldFinImpMatrix) (hF : LeImpField2 cF) (hA : LeImpOne8) :
    LeImpField8 (kappa29 B cF) := by
  refine leImp_eq_gt_add_one_mul_add (fun N q d t u hN hd => ?_) hW hP hD hF hA
  obtain ⟨hL, hR, hd, hm, -⟩ := hP N q d t u hN hd
  have h : kappa22 N q d t u ≤ 5 * kappa22 N q d t u ^ 2 :=
    (Nat.le_self_pow (by norm_num) _).trans (Nat.le_mul_of_pos_left _ (by norm_num))
  exact hO d _ _ _ _ _ (hL.trans h) (hR.trans h) (by omega) (Nat.succ_pos _) (hm.trans h)
    (hd.trans h)

theorem leImp_kappa30_kappa29 {B : ℕ → ℕ} {cF : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ} (hO : FintypeCardLe6 B) (hW : FintypeZeroLtImpFieldCriterion)
    (hP : LeImpOne15) (hD : FieldNumberFieldFinImpMatrix) (hF : LeImpField2 cF) (hA : LeImpOne8) (hR : ImpLeImpImpLeImpKappa30) :
    LeImpField (kappa30 (kappa29 B cF)) :=
  hR _ (leImp_kappa29 hO hW hP hD hF hA)

theorem leImp_kappa30_kappa29_kappa31 {B f3 : ℕ → ℕ} {cF : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ} (hB : FintypeCardLe2 B) (hO :
    PowLeAnd f3)
    (h6 : ImpFintypeCardImp) (hW : FintypeZeroLtImpFieldCriterion) (hP : LeImpOne15) (hD : FieldNumberFieldFinImpMatrix) (hF : LeImpField2 cF)
    (hA : LeImpOne8) (hR : ImpLeImpImpLeImpKappa30) : LeImpField (kappa30 (kappa29 (kappa31 B f3) cF)) :=
  leImp_kappa30_kappa29 (h6 B f3 hB hO) hW hP hD hF hA hR

end ExplicitBounds2.SubspaceTheorem2
