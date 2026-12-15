import Arithmetic.CoreLib.JetTheory.InclOfDepMemWtEq
import Arithmetic.ExplicitBounds.MulAddEqGtLogMax

section

noncomputable section
namespace Arithmetic2.NSFactPrimeField
open CoreLib CoreLib.JetTheory.Jet MvPolynomial NumberField

theorem eq_gt_add_one_inclOf_eq_gt {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {ι : Type} {m : ℕ} (ζ : WittPt p ι K) (x : ι) :
    ev K (fun _ : ι => m + 1) ζ (inclOf p (fun _ : ι => m + 1) K (X x)) = (ζ x).coeff 0 ^ p ^ m := by
  have : (genPt p (fun _ : ι => m + 1) K x).coeff 0 = X ⟨(x, 0), Nat.succ_pos m⟩ := by
    simp [genPt, WittVector.coeff_mk]
  rw [inclOf, aeval_X, this, map_pow]
  exact congrArg (· ^ p ^ m) (eq_one_coeff_one (K := K) (dep := fun _ : ι => m + 1) ζ ⟨(x, 0), Nat.succ_pos m⟩)

theorem coeff_zero_ne_zero2 {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p] {d : ℕ} {a : Fin d → WittVector p K}
    {N : ℤ} (h : ∏ i, a i = (N : WittVector p K)) (hN : ¬ (p : ℤ) ∣ N) (i : Fin d) : (a i).coeff 0 ≠ 0 := by
  have h1 := congrArg (WittVector.constantCoeff (p := p) (R := K)) h
  rw [map_prod, map_intCast] at h1
  have h2 : (N : K) ≠ 0 := mt (CharP.intCast_eq_zero_iff K p _).1 hN
  rw [← h1] at h2
  exact Finset.prod_ne_zero_iff.1 h2 i (Finset.mem_univ i)

variable {F : Type} [Field F] [NumberField F]

theorem RelAevalRel.field32 {s m κ d t : ℕ} {h o : ℝ} {z : FinPowAddOneNamespace (mulAddMulPowAdd d t) → 𝓞 F} (hd : 1 ≤ d)
    (fd : RelAevalRel d (mulAddMulPowAdd d t) (1 / (t + 2) / 2 ^ (d + 2)) h o z) (ho : 0 ≤ o) (hr : mulAddMulPowAdd d t * o ≤ h) (j : ℕ) :
    fn231 d (mulAddMulPowAdd d t) s (eq24 s d t) m κ (fun x => logMaxOne (z x)) j + h ≤
      absZeroEq26 d s (eq24 s d t) m κ j * logPlus (Algebra.norm ℤ (z (field20 (mulAddMulPowAdd d t) j))) := by
  exact ExplicitBounds2.mulAdd_eq_gt_logMax hd fd ho hr j

theorem fn43 : ImpFieldNumberImp := by
  intro cF hF hA s m κ d t J₀ Q hd hc hO F _ _ x2 x h0 h1
  by_contra hcon
  have hL := ExplicitBounds2.one_le_oneAdd3 F
  have hN := zero_le_logarithmicRadical x
  have ht : (0 : ℝ) ≤ t := Nat.cast_nonneg _
  have hd' : (1 : ℝ) ≤ d := Nat.one_le_cast.2 hd
  have hr := le_mulAdd4 d t
  have hr' : (2 : ℝ) ≤ mulAddMulPowAdd d t := by exact_mod_cast hr
  have hlt : (1 + 1 / (t + 1)) * AbcStatement2.logarithmicRadical x +
      (mulAddMulPowAdd d t * (cF d (mulAddMulPowAdd d t) * oneAddLog4 F) + J₀ * oneAddLog4 F + Q * oneAddLog4 F + oneAddLog4 F) < AbcStatement2.ht x := by
    refine lt_of_eq_of_lt ?_ (not_le.1 hcon)
    simp only [mulAddMulMulAdd, oneAddLog4]
    push_cast
    ring
  obtain ⟨o, ho⟩ : ∃ o : ℝ, o = cF d (mulAddMulPowAdd d t) * oneAddLog4 F := ⟨_, rfl⟩
  rw [← ho] at hlt
  have h6 : 0 ≤ o := by rw [ho]; positivity
  have h8 : (J₀ : ℝ) ≤ J₀ * oneAddLog4 F := le_mul_of_one_le_right (Nat.cast_nonneg _) hL
  have h9 : (Q : ℝ) ≤ Q * oneAddLog4 F := le_mul_of_one_le_right (Nat.cast_nonneg _) hL
  have h10 : (0 : ℝ) ≤ J₀ := Nat.cast_nonneg _
  have h11 : (0 : ℝ) ≤ Q := Nat.cast_nonneg _
  have hro : 2 * o ≤ mulAddMulPowAdd d t * o := mul_le_mul_of_nonneg_right hr' h6
  have hN' : 0 ≤ (1 + 1 / (t + 1)) * AbcStatement2.logarithmicRadical x := by positivity
  have hδ : AbcStatement2.logarithmicRadical x ≤ (1 - 1 / (t + 2)) * AbcStatement2.ht x := by
    have e : (1 - 1 / (t + 2) : ℝ) = (1 + 1 / (t + 1) : ℝ)⁻¹ := by field_simp; ring
    rw [e, le_inv_mul_iff₀ (by positivity)]
    linarith
  obtain ⟨h, z, hh, fd⟩ := hF F d (mulAddMulPowAdd d t) x2 hr (1 / (t + 2)) x (by positivity)
    ((div_le_one (by positivity)).2 (by linarith)) h0 h1 hδ (by rw [← ho]; linarith)
  rw [← ho] at fd
  have h14 : 1 ≤ h := by linarith
  have h15 : h ≤ d * h := le_mul_of_one_le_left (by linarith) hd'
  obtain ⟨J, tendstoAtTop⟩ : ∃ J : ℝ, J = 50 * (d * h) := ⟨_, rfl⟩
  have h16 : 0 < J := by linarith
  obtain ⟨x3, h17, x4⟩ := ExplicitBounds2.mul_pow_le_mulPow_and_mul_le s (eq24 s d t) m κ hd hr
  have h18 : (50 * d : ℝ) ≤ mulPowMulAddOne d (mulAddMulPowAdd d t) s (eq24 s d t) m κ := by exact_mod_cast h17
  have h19 : ∀ y, 0 ≤ logMaxOne (z y) / J := fun y => div_nonneg (ExplicitBounds2.zero_le_logMax2 _) h16.le
  have h20 : ∀ y, logPlus (Algebra.norm ℤ (z y)) ≤ d * logMaxOne (z y) := fun y => x2 ▸ ExplicitBounds2.logPlus_norm_le_finrank (z y)
  have field82 : logPlus (Algebra.norm ℤ (z FinPowAddOneNamespace.c)) ≤ 2 * (d * h) := by
    have := mul_le_mul_of_nonneg_left (show logMaxOne (z FinPowAddOneNamespace.c) ≤ 2 * h by linarith [fd.le24 FinPowAddOneNamespace.c (by simp)])
      (by linarith : (0 : ℝ) ≤ d)
    linarith [h20 FinPowAddOneNamespace.c]
  have nm : logPlus (Algebra.norm ℤ (z FinPowAddOneNamespace.m)) ≤ d * h :=
    (h20 FinPowAddOneNamespace.m).trans (mul_le_mul_of_nonneg_left (by linarith [fd.small]) (by linarith))
  obtain ⟨p, hp, σ, x5, hkp, hσ, h22⟩ := hO F x2 J z
    (fun i => MvPolynomial.map (algebraMap ℤ (𝓞 F)) (rel (mulAddMulPowAdd d t) i)) (field20 _) (absZeroEq26 d s (eq24 s d t) m κ)
    (fun y => logMaxOne (z y) / J) (fn231 d (mulAddMulPowAdd d t) s (eq24 s d t) m κ fun y => logMaxOne (z y) / J)
    (Algebra.norm ℤ (z FinPowAddOneNamespace.c) * Algebra.norm ℤ (z FinPowAddOneNamespace.m)) (by linarith) (by change Q * oneAddLog4 F ≤ J; linarith)
    (fun y => ⟨(div_mul_cancel₀ _ h16.ne').ge, by
      rw [div_le_iff₀ h16]
      linarith [fd.all y]⟩)
    (fun i => ⟨(Finset.sup_mono (support_map_subset _ _)).trans ((ExplicitBounds2.totalDegree_rel_mul_pow hr i).1.trans x3), fun a => by
      have := mul_le_mul_of_nonneg_left (ExplicitBounds2.logMax_le3 (F := F) ((ExplicitBounds2.totalDegree_rel_mul_pow hr i).2 a)) h11
      rw [coeff_map, eq_intCast]
      change Q * logMaxOne _ ≤ J
      linarith, by rw [eval_map, ← aeval_def]; exact fd.rel i⟩)
    (fun j hj => ⟨x4 j hj, by
      cases j with
      | zero => have := fd.hi; simp only [field20]; linarith
      | succ j => simp only [field20]; linarith, ExplicitBounds2.zero_le64 hd _ _ _ _ _ h19 j, by
      have h2 := fd.field32 (s := s) (m := m) (κ := κ) hd h6 (by linarith) j
      have h3 : 1 / (mulPowMulAddOne d (mulAddMulPowAdd d t) s (eq24 s d t) m κ : ℝ) ≤ h / J := by
        rw [div_le_div_iff₀ (by linarith) h16]
        nlinarith
      rw [ExplicitBounds2.eq_gt_div_eq_div _ _ _ _ _ _ _ h16, ← mul_div_assoc]
      refine (add_le_add le_rfl h3).trans ?_
      rw [← add_div]
      exact div_le_div_of_nonneg_right h2 h16.le⟩)
    (mul_ne_zero (Algebra.norm_ne_zero_iff.2 fd.ne.1) (Algebra.norm_ne_zero_iff.2 fd.ne.2))
    ((ExplicitBounds2.logPlus_mul_le_logPlus2 _ _).trans (by nlinarith))
  obtain ⟨e, e', hmem⟩ := hA s (eq24 s d t) m κ d (mulAddMulPowAdd d t) _ hc hd hr (ExplicitBounds2.mul_add_one_le4 s d t) le_rfl p hkp _ h19
  have h24 : ∀ (q : Fin 7 × Fin d) (f : MvPolynomial (FinPowAddOneNamespace (mulAddMulPowAdd d t)) ℤ),
      eval₂ ((WittVector.map C).comp (σ q.2))
        (fun y => genPt p (fun _ : FinPowAddOneNamespace (mulAddMulPowAdd d t) × Fin d => m + 1) (ModP.Fbar p) (y, q.2))
        (MvPolynomial.map (algebraMap ℤ (𝓞 F)) f) =
      aeval (fun y => genPt p (fun _ : FinPowAddOneNamespace (mulAddMulPowAdd d t) × Fin d => m + 1) (ModP.Fbar p) (y, q.2)) f := fun q f => by
    rw [eval₂_map, aeval_def]
    congr 1
    exact RingHom.ext_int _ _
  simp only [h24] at h22
  have hz := h22 _ hmem
  have finPowAddOneImp := coeff_zero_ne_zero2 (hσ (z FinPowAddOneNamespace.c)) fun hdvd => x5 (hdvd.mul_right _)
  have x6 := coeff_zero_ne_zero2 (hσ (z FinPowAddOneNamespace.m)) fun hdvd => x5 (hdvd.mul_left _)
  simp only [map_prod, map_mul, map_pow, eq_gt_add_one_inclOf_eq_gt] at hz
  exact Finset.prod_ne_zero_iff.2 (fun i _ => mul_ne_zero (pow_ne_zero _ (pow_ne_zero _ (finPowAddOneImp i)))
    (pow_ne_zero _ (pow_ne_zero _ (x6 i)))) hz

theorem zero_le_logPlus2 (x : ℤ) : 0 ≤ logPlus x := Real.log_nonneg (le_max_left _ _)

end Arithmetic2.NSFactPrimeField
