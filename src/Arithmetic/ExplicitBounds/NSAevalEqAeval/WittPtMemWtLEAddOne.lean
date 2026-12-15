import Arithmetic.ExplicitBounds.NSAevalEqAeval.AddOneAbbrev
import Arithmetic.ExplicitBounds.Jet.InclOfDepMemWtLE
import Arithmetic.CoreLib.JetTheory.InvPowMonomialOneMem
import Arithmetic.CoreLib.JetTheory.TheoremVarTDep

section

noncomputable section

namespace ExplicitBounds2.NSAevalEqAeval

open CoreLib.JetTheory.Jet MvPolynomial ExplicitBounds2.Jet
open CoreLib.ModP (Fbar)
open CoreLib.JetTheory (sig)

section Division

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K]

private theorem aeval_eq_aeval_eq_gt {A B ι : Type} [CommRing A] [CommRing B] (φ : A →+* B) (u : ι → A)
    (f : MvPolynomial ι ℤ) : φ (aeval u f) = aeval (fun i => φ (u i)) f := by
  induction f using MvPolynomial.induction_on with
  | C a => simp
  | add f g hf hg => simp [hf, hg]
  | mul_X f i hf => simp [hf]

private theorem eq_gt_eq_gt9 {ι κ S : Type} [CommRing S] [Algebra K S] {n : ℕ} (z : WittPt p ι S)
    (f : κ → MvPolynomial ι ℤ) (Q : Alg K fun _ : κ => n) :
    ev K (fun _ : ι => n) z
        (ev K (fun _ : κ => n) (fun k => aeval (genPt p (fun _ : ι => n) K) (f k)) Q) =
      ev K (fun _ : κ => n) (fun k => aeval z (f k)) Q := by
  rw [eq_map_ringHom]
  refine DFunLike.congr_fun (eq152 fun k => ?_) Q
  rw [WittPt.map, aeval_eq_aeval_eq_gt, aeval_eq_aeval_eq_gt, aeval_eq_aeval_eq_gt]
  congr 2
  funext i
  exact truncate_dep_map_dep (K := K) (dep := fun _ : ι => n) z i

private theorem le77 {ι : Type} {dep : ι → ℕ} {A : Alg K dep} {v : VarT dep} {M : ℕ}
    (h : X v ^ M ∣ A) {a : Mon dep} (ha : a ∈ A.support) : M ≤ a v := by
  classical
  obtain ⟨B, rfl⟩ := h
  obtain ⟨b, hb, c, -, rfl⟩ := eq_add2 ha
  rw [X_pow_eq_monomial] at hb
  rw [Finset.mem_singleton.1 (support_monomial_subset hb)]
  simp

private theorem single_add_mem_pow_mul_support {ι : Type} {dep : ι → ℕ} {Q : Alg K dep}
    (v : VarT dep) (k : ℕ) {a : Mon dep} (ha : a ∈ Q.support) :
    Finsupp.single v k + a ∈ (X v ^ k * Q).support := by
  rw [mem_support_iff, X_pow_eq_monomial, coeff_monomial_mul, one_mul]
  exact mem_support_iff.1 ha

private theorem one_coeff_zero_pow_dvd_constDep_add {S : Type} [CommRing S] [Algebra K S] {m e M : ℕ} {v : Fin 3}
    {g : ℝ} (z : WittPt p (Fin 3) S) {Q : Alg K (constDep 2 (m + 1))}
    (hQ : ev K _ (sigGenPtConstDep p K m v e) Q ∈ restrictSupportAbsLeOneZeroDiv p K m g) (hM : (M : ℝ) ≤ g * (p : ℝ) ^ m) :
    (z 1).coeff 0 ^ M ∣ ev K (constDep 2 (m + 1)) (fun k => sig v e z (NSEq30.field15 k)) Q := by
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have h1 : X (oneZeroSucc_pos m) ^ M ∣ ev K _ (sigGenPtConstDep p K m v e) Q := NSEq30.pow_dvd fun a ha => by
    have h2 : g ≤ (a (oneZeroSucc_pos m) : ℝ) / (p : ℝ) ^ m := hQ ha
    rw [le_div_iff₀ (by positivity)] at h2
    exact_mod_cast hM.trans h2
  have h2 := map_dvd (ev K (constDep 3 (m + 1)) z) h1
  have key : ∀ {A : Type} [CommRing A] (y : Fin 3 → A) (k : Fin 2),
      aeval y (sig v e (X : Fin 3 → MvPolynomial (Fin 3) ℤ) (NSEq30.field15 k)) =
        sig v e y (NSEq30.field15 k) := by
    intro A _ y k
    simpa using NSEq30.sig_eq_sig v e (aeval y : MvPolynomial (Fin 3) ℤ →ₐ[ℤ] A).toRingHom X k
  have h3 : sigGenPtConstDep p K m v e = fun k => aeval (genPt p (constDep 3 (m + 1)) K)
      (sig v e (X : Fin 3 → MvPolynomial (Fin 3) ℤ) (NSEq30.field15 k)) := by
    funext k
    rw [key]
    fin_cases k <;> rfl
  rw [map_pow, eq_one_coeff_one, h3, eq_gt_eq_gt9] at h2
  simp only [key] at h2
  exact h2

private theorem eq_gt_sig_zero {A : Type} [CommRing A] (e : ℕ) (x y z : A) :
    (fun k => sig 0 e ![x, y, z] (NSEq30.field15 k)) = ![y ^ e * z, x] ∧
      (fun k => sig 1 e ![x, y, z] (NSEq30.field15 k)) = ![x, y ^ e * z] := by
  refine ⟨?_, ?_⟩ <;> funext k <;> fin_cases k <;> rfl

variable {r m : ℕ}

omit [Fact p.Prime] in
private theorem genPt_coeff_zero_eq (y : Arithmetic2.NSFactPrimeField.FinPowAddOneNamespace r) :
    (genPt p (addOneAbbrev r m) K y).coeff 0 = X (zeroSucc_posDefOneLeMon y) := by
  simp [genPt, WittVector.coeff_mk, zeroSucc_posDefOneLeMon]

omit [Fact p.Prime] in
private theorem inclOf_eq_zeroSucc_pow (y : Arithmetic2.NSFactPrimeField.FinPowAddOneNamespace r) :
    inclOfSectionVariable p K r m y = X (zeroSucc_posDefOneLeMon y) ^ p ^ m := by
  rw [inclOfSectionVariable, inclOf, aeval_X, genPt_coeff_zero_eq]
  rfl

private theorem zeroSucc_eq_inlZero_finPow :
    (zeroSucc_posDefOneLeMon (m := m) (Arithmetic2.NSFactPrimeField.FinPowAddOneNamespace.inlZeroAbbrev : Arithmetic2.NSFactPrimeField.FinPowAddOneNamespace r)) ≠ zeroSucc_posDefOneLeMon
        Arithmetic2.NSFactPrimeField.FinPowAddOneNamespace.inlOneAbbrev := by
  intro h
  have := congrArg (fun v : VarT (addOneAbbrev r m) => v.1.1) h
  simp [zeroSucc_posDefOneLeMon] at this

private theorem zeroSucc_inlZero_pow_dvd {M : ℕ} {g : ℝ} {P : Alg K (constDep 2 (m + 1))}
    (fn94 : P ∈ iInfMonConstDep p K m 0 r g) (hM : (M : ℝ) ≤ g * (p : ℝ) ^ m) :
    X (zeroSucc_posDefOneLeMon Arithmetic2.NSFactPrimeField.FinPowAddOneNamespace.inlZeroAbbrev) ^ M ∣ ev K (constDep 2 (m + 1)) (genPtPowMul p K r m) P := by
  have h0 := mem_iInf_iff_sigGen.1 fn94 0
  have hd : wdeg p (1 : Fin 2 → ℝ) (0 : Mon (constDep 2 (m + 1))) = 0 := map_zero _
  rw [zero_eq8, Module.End.one_apply, hd, mul_zero, sub_zero] at h0
  have h := one_coeff_zero_pow_dvd_constDep_add (![genPtPowMul p K r m 1, genPt p (addOneAbbrev r m) K
      Arithmetic2.NSFactPrimeField.FinPowAddOneNamespace.inlZeroAbbrev,
    genPt p (addOneAbbrev r m) K Arithmetic2.NSFactPrimeField.FinPowAddOneNamespace.inlAbbrevInlAbbrev] : WittPt p (Fin 3) (Alg K (addOneAbbrev r m))) h0 hM
  rw [(eq_gt_sig_zero r _ _ _).1] at h
  rw [← genPt_coeff_zero_eq (p := p) (K := K)]
  exact h

private theorem zeroSucc_inlOne_pow_dvd {M : ℕ} {g : ℝ} {P : Alg K (constDep 2 (m + 1))}
    (fn94 : P ∈ iInfMonConstDep p K m 1 r g) (hM : (M : ℝ) ≤ g * (p : ℝ) ^ m) :
    X (zeroSucc_posDefOneLeMon Arithmetic2.NSFactPrimeField.FinPowAddOneNamespace.inlOneAbbrev) ^ M ∣ ev K (constDep 2 (m + 1)) (genPtPowMul p K r m) P := by
  have h0 := mem_iInf_iff_sigGen.1 fn94 0
  have hd : wdeg p (1 : Fin 2 → ℝ) (0 : Mon (constDep 2 (m + 1))) = 0 := map_zero _
  rw [zero_eq8, Module.End.one_apply, hd, mul_zero, sub_zero] at h0
  have h := one_coeff_zero_pow_dvd_constDep_add (![genPtPowMul p K r m 0, genPt p (addOneAbbrev r m) K
      Arithmetic2.NSFactPrimeField.FinPowAddOneNamespace.inlOneAbbrev,
    genPt p (addOneAbbrev r m) K Arithmetic2.NSFactPrimeField.FinPowAddOneNamespace.inlAbbrevFinPow] : WittPt p (Fin 3) (Alg K (addOneAbbrev r m))) h0 hM
  rw [(eq_gt_sig_zero r _ _ _).2] at h
  rw [← genPt_coeff_zero_eq (p := p) (K := K)]
  exact h

private theorem leCoeff4 (U : Finset (Arithmetic2.NSFactPrimeField.FinPowAddOneNamespace r)) (y : Arithmetic2.NSFactPrimeField.FinPowAddOneNamespace r) :
    NSAux32.LeCoeffMemMulPow (eq59 p (addOneAbbrev r m) K (m + 1) U) (if y ∈ U then 1 else 0) m
      (genPt p (addOneAbbrev r m) K y) := by
  simpa [addOneAbbrev] using
    leCoeff_dep_mem_pow (p := p) (dep := addOneAbbrev r m) (K := K) (n := m + 1) U y m

private theorem leCoeff_addOne_add_one_mul_mem_one (U : Finset (Arithmetic2.NSFactPrimeField.FinPowAddOneNamespace r)) (y y' : Arithmetic2.NSFactPrimeField.FinPowAddOneNamespace r) :
    NSAux32.LeCoeffMemMulPow (eq59 p (addOneAbbrev r m) K (m + 1) U)
      ((r : ℤ) * (if y ∈ U then 1 else 0) + (if y' ∈ U then 1 else 0)) m
      (genPt p (addOneAbbrev r m) K y ^ r * genPt p (addOneAbbrev r m) K y') :=
  ((leCoeff4 U y).pow r).mul (leCoeff4 U y')

private theorem constDep_add_one_genPt_mem_wtLE_addOne (U : Finset (Arithmetic2.NSFactPrimeField.FinPowAddOneNamespace r)) (c0 c1 : ℕ)
    (h0 : NSAux32.LeCoeffMemMulPow (eq59 p (addOneAbbrev r m) K (m + 1) U) (c0 : ℤ) m (genPtPowMul p K r m 0))
    (h1 : NSAux32.LeCoeffMemMulPow (eq59 p (addOneAbbrev r m) K (m + 1) U) (c1 : ℤ) m (genPtPowMul p K r m 1))
    {B : ℝ} {P : Alg K (constDep 2 (m + 1))} (hP : ∀ i : Fin 2, P ∈ wtLE p _ K (indWt {i}) B) :
    ev K (constDep 2 (m + 1)) (genPtPowMul p K r m) P ∈
      wtLE p (addOneAbbrev r m) K (indWt U) (((c0 + c1 : ℕ) : ℝ) * B) := by
  classical
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hc : ∀ i : Fin 2, NSAux32.LeCoeffMemMulPow (eq59 p (addOneAbbrev r m) K (m + 1) U)
      ((![(c0 : ℤ), (c1 : ℤ)] : Fin 2 → ℤ) i) m (genPtPowMul p K r m i) := by
    intro i
    fin_cases i
    · exact h0
    · exact h1
  have h6 : ∀ a ∈ P.support, ∀ i : Fin 2, (pdeg p a i : ℝ) ≤ B * (p : ℝ) ^ m := by
    intro a ha i
    have h := mem_wtLE_dep_iff.1 (hP i) a ha
    rw [wdeg_eq_sum_pdeg_div, Finset.sum_eq_single i (fun b _ hb => by simp [indWt, hb]) (by simp)] at h
    simp only [indWt, Finset.mem_singleton_self, ↓reduceIte, one_mul, constDep] at h
    rw [div_le_iff₀ (pow_pos hp _), pow_succ] at h
    nlinarith
  have x2 := dep_mem (Q := P) (eq59 p (addOneAbbrev r m) K (m + 1) U)
    NSEq30.monotone17 NSEq30.algebraMap_alg_dep_mem (z := genPtPowMul p K r m)
    (g := ![(c0 : ℤ), (c1 : ℤ)]) (fun l j hj => hc l j (Nat.lt_succ_iff.1 hj))
    (x := ⌊((c0 + c1 : ℕ) : ℝ) * B * (p : ℝ) ^ m⌋) fun a ha => by
      rw [Int.le_floor, Fin.sum_univ_two]
      have x3 := mul_le_mul_of_nonneg_left (h6 a ha 0) (Nat.cast_nonneg (α := ℝ) c0)
      have f1 := mul_le_mul_of_nonneg_left (h6 a ha 1) (Nat.cast_nonneg (α := ℝ) c1)
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      push_cast
      nlinarith
  have h3 := NSEq30.mem_wtLE_dep_indWt_mul_div_pow (fun _ => le_refl _) x2
  refine mem_wtLE_dep_iff.2 fun a ha => (mem_wtLE_dep_iff.1 h3 a ha).trans ?_
  have hfl := mul_le_mul_of_nonneg_right (Int.floor_le (((c0 + c1 : ℕ) : ℝ) * B * (p : ℝ) ^ m))
    hp.le
  rw [div_le_iff₀ (pow_pos hp _), pow_succ]
  nlinarith

private theorem wdeg_single_zeroSucc_eq (ω : Arithmetic2.NSFactPrimeField.FinPowAddOneNamespace r → ℝ) (y : Arithmetic2.NSFactPrimeField.FinPowAddOneNamespace r) (g : ℕ) :
    wdeg p ω (Finsupp.single (zeroSucc_posDefOneLeMon (m := m) y) (p ^ m * g)) = ω y * g := by
  have hp : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  rw [NSEq30.wdeg_single_eq_mul_one_mul_varWt, varWt]
  simp only [zeroSucc_posDefOneLeMon, addOneAbbrev, zero_add, pow_one]
  push_cast
  field_simp
  ring

end Division

theorem eq_fbar_constDep_add (p : ℕ) [Fact p.Prime] (r s l m : ℕ)
    (P : Alg (Fbar p) (constDep 2 (m + 1))) (hr : 2 ≤ r) (hl : 2 * s + 1 ≤ l) (hp : r ^ 2 < p)
    (hP : P ∈ fn163 p (Fbar p) m (r ^ 2) l ((8 * (m + 1) ^ 2 : ℕ) : ℝ) s) :
    ∃ WittPt : Alg (Fbar p) (addOneAbbrev r m),
      ev (p := p) (Fbar p) (constDep 2 (m + 1)) (genPtPowMul p (Fbar p) r m) P =
      (inclOfSectionVariable p _ r m Arithmetic2.NSFactPrimeField.FinPowAddOneNamespace.inlZeroAbbrev * inclOfSectionVariable p _ r m Arithmetic2.NSFactPrimeField.FinPowAddOneNamespace.inlOneAbbrev) ^ mulAddMulSub
          r s l m * WittPt ∧
      WittPt ∈ wtLE p (addOneAbbrev r m) _ (indWt {Arithmetic2.NSFactPrimeField.FinPowAddOneNamespace.inlAbbrevInlAbbrev}) ((Arithmetic2.NSFactPrimeField.mulAddOne4 m * (l + s)
          : ℕ) : ℝ) ∧
      WittPt ∈ wtLE p (addOneAbbrev r m) _ (indWt {Arithmetic2.NSFactPrimeField.FinPowAddOneNamespace.inlAbbrevFinPow}) ((Arithmetic2.NSFactPrimeField.mulAddOne4 m * (l + s)
          : ℕ) : ℝ) ∧
      WittPt ∈ wtLE p (addOneAbbrev r m) _ (indWt {Arithmetic2.NSFactPrimeField.FinPowAddOneNamespace.inlZeroAbbrev}) ((Arithmetic2.NSFactPrimeField.mulAddOne4 m * (l + 2 * s
          * r) : ℕ) : ℝ) ∧
      WittPt ∈ wtLE p (addOneAbbrev r m) _ (indWt {Arithmetic2.NSFactPrimeField.FinPowAddOneNamespace.inlOneAbbrev}) ((Arithmetic2.NSFactPrimeField.mulAddOne4 m * (l + 2 * s *
          r) : ℕ) : ℝ) ∧
      WittPt ∈ wtLE p (addOneAbbrev r m) _ (indWt ({Arithmetic2.NSFactPrimeField.FinPowAddOneNamespace.inlAbbrevInlAbbrev, Arithmetic2.NSFactPrimeField.FinPowAddOneNamespace.inlAbbrevFinPow,
          Arithmetic2.NSFactPrimeField.FinPowAddOneNamespace.inlZeroAbbrev, Arithmetic2.NSFactPrimeField.FinPowAddOneNamespace.inlOneAbbrev}ᶜ)) 0 := by
  classical
  obtain ⟨hPi, fn94⟩ := mem_iInf_mul_sub.1 hP
  have hr1 : 1 ≤ r := by omega
  have hle : s * r ≤ (r - 1) * l := by
    obtain ⟨k, rfl⟩ : ∃ k, r = k + 2 := ⟨r - 2, by omega⟩
    rw [show k + 2 - 1 = k + 1 by omega]
    nlinarith [Nat.mul_le_mul_left (k + 1) hl]
  set g := mulAddMulSub r s l m
  have hg : ((8 * (m + 1) ^ 2 : ℕ) : ℝ) * (((r : ℝ) - 1) * (l : ℝ) - (s : ℝ) * (r : ℝ)) = g := by
    simp only [g, mulAddMulSub, Arithmetic2.NSFactPrimeField.mulAddOne4]
    push_cast [Nat.cast_sub hle, Nat.cast_sub hr1]
    ring
  have h6 := fn94 0 r hr1 (by nlinarith)
  have hv1 := fn94 1 r hr1 (by nlinarith)
  rw [hg] at h6 hv1
  have hM : ((p ^ m * g : ℕ) : ℝ) ≤ (g : ℝ) * (p : ℝ) ^ m := by
    push_cast
    rw [mul_comm]
  obtain ⟨F, hF⟩ := zeroSucc_inlZero_pow_dvd h6 hM
  have h8 : ∀ b ∈ F.support, p ^ m * g ≤ b (zeroSucc_posDefOneLeMon Arithmetic2.NSFactPrimeField.FinPowAddOneNamespace.inlOneAbbrev) := by
    intro b hb
    have h := le77 (zeroSucc_inlOne_pow_dvd hv1 hM)
      (by rw [hF]; exact single_add_mem_pow_mul_support _ _ hb)
    simpa [Finsupp.single_apply, zeroSucc_eq_inlZero_finPow] using h
  obtain ⟨WittPt, h9⟩ := NSEq30.pow_dvd h8
  rw [h9] at hF
  have hB : ∀ (U : Finset (Arithmetic2.NSFactPrimeField.FinPowAddOneNamespace r)) (c0 c1 : ℕ),
      NSAux32.LeCoeffMemMulPow (eq59 p (addOneAbbrev r m) (Fbar p) (m + 1) U) (c0 : ℤ) m
        (genPtPowMul p (Fbar p) r m 0) →
      NSAux32.LeCoeffMemMulPow (eq59 p (addOneAbbrev r m) (Fbar p) (m + 1) U) (c1 : ℤ) m
        (genPtPowMul p (Fbar p) r m 1) →
      ∀ b ∈ WittPt.support, indWt U Arithmetic2.NSFactPrimeField.FinPowAddOneNamespace.inlZeroAbbrev * (g : ℝ) + (indWt U Arithmetic2.NSFactPrimeField.FinPowAddOneNamespace.inlOneAbbrev * (g : ℝ) +
          wdeg p (indWt U) b) ≤
        ((c0 + c1 : ℕ) : ℝ) * (((8 * (m + 1) ^ 2 : ℕ) : ℝ) * ((l : ℝ) + (s : ℝ))) := by
    intro U c0 c1 h0 h1 b hb
    have h := mem_wtLE_dep_iff.1 (constDep_add_one_genPt_mem_wtLE_addOne U c0 c1 h0 h1 hPi) _ (by
      rw [hF]
      exact single_add_mem_pow_mul_support _ _ (single_add_mem_pow_mul_support _ _ hb))
    rwa [wdeg_add_eq_wdeg_add_wdeg, wdeg_add_eq_wdeg_add_wdeg, wdeg_single_zeroSucc_eq, wdeg_single_zeroSucc_eq] at h
  have eT : ∀ x : ℕ, ((Arithmetic2.NSFactPrimeField.mulAddOne4 m * x : ℕ) : ℝ) = ((8 * (m + 1) ^ 2 : ℕ) : ℝ) * (x : ℝ) :=
      by
    intro x; rw [Arithmetic2.NSFactPrimeField.mulAddOne4, Nat.cast_mul]
  refine ⟨WittPt, by rw [hF, inclOf_eq_zeroSucc_pow, inclOf_eq_zeroSucc_pow, mul_pow, ← pow_mul, ← pow_mul, mul_assoc],
    ?_, ?_, ?_, ?_, ?_⟩
  · refine mem_wtLE_dep_iff.2 fun b hb => ?_
    have h := hB {Arithmetic2.NSFactPrimeField.FinPowAddOneNamespace.inlAbbrevInlAbbrev} 1 0 ((leCoeff_addOne_add_one_mul_mem_one _ Arithmetic2.NSFactPrimeField.FinPowAddOneNamespace.inlZeroAbbrev
        Arithmetic2.NSFactPrimeField.FinPowAddOneNamespace.inlAbbrevInlAbbrev).aux409 (by simp))
      ((leCoeff_addOne_add_one_mul_mem_one _ Arithmetic2.NSFactPrimeField.FinPowAddOneNamespace.inlOneAbbrev Arithmetic2.NSFactPrimeField.FinPowAddOneNamespace.inlAbbrevFinPow).aux409 (by simp)) b hb
    have oneLe7 : indWt ({Arithmetic2.NSFactPrimeField.FinPowAddOneNamespace.inlAbbrevInlAbbrev} : Finset (Arithmetic2.NSFactPrimeField.FinPowAddOneNamespace r)) Arithmetic2.NSFactPrimeField.FinPowAddOneNamespace.inlZeroAbbrev = 0 :=
        by simp [indWt]
    have addLePow : indWt ({Arithmetic2.NSFactPrimeField.FinPowAddOneNamespace.inlAbbrevInlAbbrev} : Finset (Arithmetic2.NSFactPrimeField.FinPowAddOneNamespace r)) Arithmetic2.NSFactPrimeField.FinPowAddOneNamespace.inlOneAbbrev = 0 :=
        by simp [indWt]
    rw [oneLe7, addLePow] at h
    rw [eT]
    push_cast at h ⊢
    linarith
  · refine mem_wtLE_dep_iff.2 fun b hb => ?_
    have h := hB {Arithmetic2.NSFactPrimeField.FinPowAddOneNamespace.inlAbbrevFinPow} 0 1 ((leCoeff_addOne_add_one_mul_mem_one _ Arithmetic2.NSFactPrimeField.FinPowAddOneNamespace.inlZeroAbbrev
        Arithmetic2.NSFactPrimeField.FinPowAddOneNamespace.inlAbbrevInlAbbrev).aux409 (by simp))
      ((leCoeff_addOne_add_one_mul_mem_one _ Arithmetic2.NSFactPrimeField.FinPowAddOneNamespace.inlOneAbbrev Arithmetic2.NSFactPrimeField.FinPowAddOneNamespace.inlAbbrevFinPow).aux409 (by simp)) b hb
    have oneLe7 : indWt ({Arithmetic2.NSFactPrimeField.FinPowAddOneNamespace.inlAbbrevFinPow} : Finset (Arithmetic2.NSFactPrimeField.FinPowAddOneNamespace r)) Arithmetic2.NSFactPrimeField.FinPowAddOneNamespace.inlZeroAbbrev = 0 :=
        by simp [indWt]
    have addLePow : indWt ({Arithmetic2.NSFactPrimeField.FinPowAddOneNamespace.inlAbbrevFinPow} : Finset (Arithmetic2.NSFactPrimeField.FinPowAddOneNamespace r)) Arithmetic2.NSFactPrimeField.FinPowAddOneNamespace.inlOneAbbrev = 0 :=
        by simp [indWt]
    rw [oneLe7, addLePow] at h
    rw [eT]
    push_cast at h ⊢
    linarith
  · refine mem_wtLE_dep_iff.2 fun b hb => ?_
    have h := hB {Arithmetic2.NSFactPrimeField.FinPowAddOneNamespace.inlZeroAbbrev} r 0 ((leCoeff_addOne_add_one_mul_mem_one _ Arithmetic2.NSFactPrimeField.FinPowAddOneNamespace.inlZeroAbbrev
        Arithmetic2.NSFactPrimeField.FinPowAddOneNamespace.inlAbbrevInlAbbrev).aux409 (by simp))
      ((leCoeff_addOne_add_one_mul_mem_one _ Arithmetic2.NSFactPrimeField.FinPowAddOneNamespace.inlOneAbbrev Arithmetic2.NSFactPrimeField.FinPowAddOneNamespace.inlAbbrevFinPow).aux409 (by simp)) b hb
    have oneLe7 : indWt ({Arithmetic2.NSFactPrimeField.FinPowAddOneNamespace.inlZeroAbbrev} : Finset (Arithmetic2.NSFactPrimeField.FinPowAddOneNamespace r)) Arithmetic2.NSFactPrimeField.FinPowAddOneNamespace.inlZeroAbbrev = 1 :=
        by simp [indWt]
    have addLePow : indWt ({Arithmetic2.NSFactPrimeField.FinPowAddOneNamespace.inlZeroAbbrev} : Finset (Arithmetic2.NSFactPrimeField.FinPowAddOneNamespace r)) Arithmetic2.NSFactPrimeField.FinPowAddOneNamespace.inlOneAbbrev = 0 :=
        by simp [indWt]
    rw [oneLe7, addLePow, ← hg] at h
    rw [eT]
    push_cast at h ⊢
    nlinarith
  · refine mem_wtLE_dep_iff.2 fun b hb => ?_
    have h := hB {Arithmetic2.NSFactPrimeField.FinPowAddOneNamespace.inlOneAbbrev} 0 r ((leCoeff_addOne_add_one_mul_mem_one _ Arithmetic2.NSFactPrimeField.FinPowAddOneNamespace.inlZeroAbbrev
        Arithmetic2.NSFactPrimeField.FinPowAddOneNamespace.inlAbbrevInlAbbrev).aux409 (by simp))
      ((leCoeff_addOne_add_one_mul_mem_one _ Arithmetic2.NSFactPrimeField.FinPowAddOneNamespace.inlOneAbbrev Arithmetic2.NSFactPrimeField.FinPowAddOneNamespace.inlAbbrevFinPow).aux409 (by simp)) b hb
    have oneLe7 : indWt ({Arithmetic2.NSFactPrimeField.FinPowAddOneNamespace.inlOneAbbrev} : Finset (Arithmetic2.NSFactPrimeField.FinPowAddOneNamespace r)) Arithmetic2.NSFactPrimeField.FinPowAddOneNamespace.inlZeroAbbrev = 0 :=
        by simp [indWt]
    have addLePow : indWt ({Arithmetic2.NSFactPrimeField.FinPowAddOneNamespace.inlOneAbbrev} : Finset (Arithmetic2.NSFactPrimeField.FinPowAddOneNamespace r)) Arithmetic2.NSFactPrimeField.FinPowAddOneNamespace.inlOneAbbrev = 1 :=
        by simp [indWt]
    rw [oneLe7, addLePow, ← hg] at h
    rw [eT]
    push_cast at h ⊢
    nlinarith
  · refine mem_wtLE_dep_iff.2 fun b hb => ?_
    have h := hB {Arithmetic2.NSFactPrimeField.FinPowAddOneNamespace.inlAbbrevInlAbbrev, Arithmetic2.NSFactPrimeField.FinPowAddOneNamespace.inlAbbrevFinPow, Arithmetic2.NSFactPrimeField.FinPowAddOneNamespace.inlZeroAbbrev, Arithmetic2.NSFactPrimeField.FinPowAddOneNamespace.inlOneAbbrev}ᶜ
        0 0 ((leCoeff_addOne_add_one_mul_mem_one _ Arithmetic2.NSFactPrimeField.FinPowAddOneNamespace.inlZeroAbbrev Arithmetic2.NSFactPrimeField.FinPowAddOneNamespace.inlAbbrevInlAbbrev).aux409 (by simp))
      ((leCoeff_addOne_add_one_mul_mem_one _ Arithmetic2.NSFactPrimeField.FinPowAddOneNamespace.inlOneAbbrev Arithmetic2.NSFactPrimeField.FinPowAddOneNamespace.inlAbbrevFinPow).aux409 (by simp)) b hb
    have oneLe7 : indWt ({Arithmetic2.NSFactPrimeField.FinPowAddOneNamespace.inlAbbrevInlAbbrev, Arithmetic2.NSFactPrimeField.FinPowAddOneNamespace.inlAbbrevFinPow, Arithmetic2.NSFactPrimeField.FinPowAddOneNamespace.inlZeroAbbrev,
        Arithmetic2.NSFactPrimeField.FinPowAddOneNamespace.inlOneAbbrev}ᶜ : Finset (Arithmetic2.NSFactPrimeField.FinPowAddOneNamespace r)) Arithmetic2.NSFactPrimeField.FinPowAddOneNamespace.inlZeroAbbrev = 0 := by simp [indWt]
    have addLePow : indWt ({Arithmetic2.NSFactPrimeField.FinPowAddOneNamespace.inlAbbrevInlAbbrev, Arithmetic2.NSFactPrimeField.FinPowAddOneNamespace.inlAbbrevFinPow, Arithmetic2.NSFactPrimeField.FinPowAddOneNamespace.inlZeroAbbrev,
        Arithmetic2.NSFactPrimeField.FinPowAddOneNamespace.inlOneAbbrev}ᶜ : Finset (Arithmetic2.NSFactPrimeField.FinPowAddOneNamespace r)) Arithmetic2.NSFactPrimeField.FinPowAddOneNamespace.inlOneAbbrev = 0 := by simp [indWt]
    rw [oneLe7, addLePow] at h
    push_cast at h
    linarith

theorem wittPt_eq (p : ℕ) [Fact p.Prime] (r m g : ℕ)
    (WittPt a4 : Alg (Fbar p) (addOneAbbrev r m))
    (h : (inclOfSectionVariable p _ r m Arithmetic2.NSFactPrimeField.FinPowAddOneNamespace.inlZeroAbbrev * inclOfSectionVariable p _ r m Arithmetic2.NSFactPrimeField.FinPowAddOneNamespace.inlOneAbbrev) ^ g * WittPt =
      (inclOfSectionVariable p _ r m Arithmetic2.NSFactPrimeField.FinPowAddOneNamespace.inlZeroAbbrev * inclOfSectionVariable p _ r m Arithmetic2.NSFactPrimeField.FinPowAddOneNamespace.inlOneAbbrev) ^ g * a4) : WittPt
          = a4 := by
  refine mul_left_cancel₀ (pow_ne_zero _ (mul_ne_zero ?_ ?_)) h <;>
    simp [inclOf_eq_zeroSucc_pow, X_ne_zero]

private theorem one_finPow_imp_le {r : ℕ} (y : Arithmetic2.NSFactPrimeField.FinPowAddOneNamespace r) :
    (1 : Arithmetic2.NSFactPrimeField.FinPowAddOneNamespace r → ℝ) y ≤ indWt {Arithmetic2.NSFactPrimeField.FinPowAddOneNamespace.inlAbbrevInlAbbrev} y + indWt {Arithmetic2.NSFactPrimeField.FinPowAddOneNamespace.inlAbbrevFinPow} y + indWt
        {Arithmetic2.NSFactPrimeField.FinPowAddOneNamespace.inlZeroAbbrev} y + indWt {Arithmetic2.NSFactPrimeField.FinPowAddOneNamespace.inlOneAbbrev} y +
      indWt ({Arithmetic2.NSFactPrimeField.FinPowAddOneNamespace.inlAbbrevInlAbbrev, Arithmetic2.NSFactPrimeField.FinPowAddOneNamespace.inlAbbrevFinPow, Arithmetic2.NSFactPrimeField.FinPowAddOneNamespace.inlZeroAbbrev, Arithmetic2.NSFactPrimeField.FinPowAddOneNamespace.inlOneAbbrev}ᶜ) y :=
          by
  simp only [indWt, Pi.one_apply, Finset.mem_compl, Finset.mem_insert, Finset.mem_singleton]
  split_ifs <;> simp_all

private theorem indWt_inlAbbrev_finset_finPow {r : ℕ} (y : Arithmetic2.NSFactPrimeField.FinPowAddOneNamespace r) :
    indWt ({Arithmetic2.NSFactPrimeField.FinPowAddOneNamespace.inlAbbrevInlAbbrev, Arithmetic2.NSFactPrimeField.FinPowAddOneNamespace.inlAbbrevFinPow} : Finset (Arithmetic2.NSFactPrimeField.FinPowAddOneNamespace r)) y ≤ indWt
        {Arithmetic2.NSFactPrimeField.FinPowAddOneNamespace.inlAbbrevInlAbbrev} y + indWt {Arithmetic2.NSFactPrimeField.FinPowAddOneNamespace.inlAbbrevFinPow} y := by
  simp only [indWt, Finset.mem_insert, Finset.mem_singleton]
  split_ifs <;> simp_all

private theorem wdeg_add_eq_wdeg {p : ℕ} {ι : Type} {dep : ι → ℕ} (ω₁ ω₂ : ι → ℝ) (a : Mon dep) :
    wdeg p (ω₁ + ω₂) a = wdeg p ω₁ a + wdeg p ω₂ a := by
  simp only [wdeg, Finsupp.weight_apply, Finsupp.sum, nsmul_eq_mul, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun v _ => by simp only [Pi.add_apply]; ring

theorem wittPt_mem_wtLE_addOne (p : ℕ) [Fact p.Prime] (r s l m : ℕ)
    (WittPt : Alg (Fbar p) (addOneAbbrev r m)) (hr : 2 ≤ r) (hl : 2 * s + 1 ≤ l)
    (h₁ : WittPt ∈ wtLE p (addOneAbbrev r m) _ (indWt {Arithmetic2.NSFactPrimeField.FinPowAddOneNamespace.inlAbbrevInlAbbrev}) ((Arithmetic2.NSFactPrimeField.mulAddOne4 m * (l +
        s) : ℕ) : ℝ))
    (h₂ : WittPt ∈ wtLE p (addOneAbbrev r m) _ (indWt {Arithmetic2.NSFactPrimeField.FinPowAddOneNamespace.inlAbbrevFinPow}) ((Arithmetic2.NSFactPrimeField.mulAddOne4 m * (l +
        s) : ℕ) : ℝ))
    (h₃ : WittPt ∈ wtLE p (addOneAbbrev r m) _ (indWt {Arithmetic2.NSFactPrimeField.FinPowAddOneNamespace.inlZeroAbbrev}) ((Arithmetic2.NSFactPrimeField.mulAddOne4 m * (l + 2
        * s * r) : ℕ) : ℝ))
    (h₄ : WittPt ∈ wtLE p (addOneAbbrev r m) _ (indWt {Arithmetic2.NSFactPrimeField.FinPowAddOneNamespace.inlOneAbbrev}) ((Arithmetic2.NSFactPrimeField.mulAddOne4 m * (l + 2 *
        s * r) : ℕ) : ℝ))
    (h₅ : WittPt ∈ wtLE p (addOneAbbrev r m) _ (indWt ({Arithmetic2.NSFactPrimeField.FinPowAddOneNamespace.inlAbbrevInlAbbrev, Arithmetic2.NSFactPrimeField.FinPowAddOneNamespace.inlAbbrevFinPow,
        Arithmetic2.NSFactPrimeField.FinPowAddOneNamespace.inlZeroAbbrev, Arithmetic2.NSFactPrimeField.FinPowAddOneNamespace.inlOneAbbrev}ᶜ)) 0) :
    WittPt ∈ wtLE p (addOneAbbrev r m) _ 1 (((r + 1) * (2 * Arithmetic2.NSFactPrimeField.mulAddOne4 m * (l + s)) : ℕ) : ℝ) ∧
      WittPt ∈ wtLE p (addOneAbbrev r m) _ (indWt {Arithmetic2.NSFactPrimeField.FinPowAddOneNamespace.inlAbbrevInlAbbrev, Arithmetic2.NSFactPrimeField.FinPowAddOneNamespace.inlAbbrevFinPow}) ((2 *
          Arithmetic2.NSFactPrimeField.mulAddOne4 m * (l + s) : ℕ) : ℝ) := by
  have hA : Arithmetic2.NSFactPrimeField.mulAddOne4 m * (l + s) + Arithmetic2.NSFactPrimeField.mulAddOne4 m * (l + s) + Arithmetic2.NSFactPrimeField.mulAddOne4 m * (l
      + 2 * s * r) + Arithmetic2.NSFactPrimeField.mulAddOne4 m * (l + 2 * s * r) ≤
      (r + 1) * (2 * Arithmetic2.NSFactPrimeField.mulAddOne4 m * (l + s)) := by
    obtain ⟨r', rfl⟩ := Nat.exists_eq_add_of_le hr
    obtain ⟨l', rfl⟩ := Nat.exists_eq_add_of_le hl
    have key : 2 * s + 1 + l' + 2 * s * (2 + r') ≤ (2 + r') * (2 * s + 1 + l') + (2 + r') * s := by
      ring_nf; nlinarith
    nlinarith [Nat.mul_le_mul_left (2 * Arithmetic2.NSFactPrimeField.mulAddOne4 m) key]
  refine ⟨mem_wtLE_dep_iff.2 fun a ha => ?_, mem_wtLE_dep_iff.2 fun a ha => ?_⟩
  · have hm := wdeg_le_wdeg2 (p := p) one_finPow_imp_le a
    simp only [← Pi.add_def, wdeg_add_eq_wdeg] at hm
    have hA' : ((Arithmetic2.NSFactPrimeField.mulAddOne4 m * (l + s) : ℕ) : ℝ) + ((Arithmetic2.NSFactPrimeField.mulAddOne4 m * (l + s) : ℕ) : ℝ)
        +
        ((Arithmetic2.NSFactPrimeField.mulAddOne4 m * (l + 2 * s * r) : ℕ) : ℝ) + ((Arithmetic2.NSFactPrimeField.mulAddOne4 m * (l + 2 * s * r)
            : ℕ) : ℝ) ≤
        (((r + 1) * (2 * Arithmetic2.NSFactPrimeField.mulAddOne4 m * (l + s)) : ℕ) : ℝ) := by exact_mod_cast hA
    linarith [mem_wtLE_dep_iff.1 h₁ a ha, mem_wtLE_dep_iff.1 h₂ a ha, mem_wtLE_dep_iff.1 h₃ a ha, mem_wtLE_dep_iff.1 h₄ a ha,
      mem_wtLE_dep_iff.1 h₅ a ha]
  · have hm := wdeg_le_wdeg2 (p := p) indWt_inlAbbrev_finset_finPow a
    simp only [← Pi.add_def, wdeg_add_eq_wdeg] at hm
    have hA' : ((Arithmetic2.NSFactPrimeField.mulAddOne4 m * (l + s) : ℕ) : ℝ) + ((Arithmetic2.NSFactPrimeField.mulAddOne4 m * (l + s) : ℕ) : ℝ)
        =
        ((2 * Arithmetic2.NSFactPrimeField.mulAddOne4 m * (l + s) : ℕ) : ℝ) := by push_cast; ring
    linarith [mem_wtLE_dep_iff.1 h₁ a ha, mem_wtLE_dep_iff.1 h₂ a ha]

end ExplicitBounds2.NSAevalEqAeval
