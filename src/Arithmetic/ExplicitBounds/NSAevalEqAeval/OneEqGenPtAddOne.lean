import Arithmetic.ExplicitBounds.NSAevalEqAeval.AddOneAbbrev
import Arithmetic.ExplicitBounds.Jet.InclOfDepMemWtLE
import Arithmetic.CoreLib.JetTheory.InvPowMonomialOneMem
import Arithmetic.CoreLib.JetTheory.ConstDep

section

noncomputable section

namespace ExplicitBounds2.NSAevalEqAeval

open CoreLib.JetTheory.Jet MvPolynomial ExplicitBounds2.Jet
open CoreLib.ModP (Fbar)
open CoreLib.JetTheory (sig)
open CoreLib.JetTheory.NSCoprime (ex one_le_and_le_pow)

private theorem aeval_eq_aeval_eq2 {A B ι : Type} [CommRing A] [CommRing B] (φ : A →+* B) (u : ι → A)
    (f : MvPolynomial ι ℤ) : φ (aeval u f) = aeval (fun i => φ (u i)) f :=
  comp_aeval_apply u φ.toIntAlgHom f

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K]

private theorem eq_gt_eq_gt_eq_gt_aeval {ι κ S : Type} [CommRing S] [Algebra K S] {n : ℕ}
    (z : WittPt p ι S) (f : κ → MvPolynomial ι ℤ) (Q : Alg K fun _ : κ => n) :
    ev K (fun _ : ι => n) z
        (ev K (fun _ : κ => n) (fun k => aeval (genPt p (fun _ : ι => n) K) (f k)) Q) =
      ev K (fun _ : κ => n) (fun k => aeval z (f k)) Q := by
  rw [eq_map_ringHom]
  refine DFunLike.congr_fun (eq152 fun k => ?_) Q
  rw [WittPt.map, aeval_eq_aeval_eq2, aeval_eq_aeval_eq2, aeval_eq_aeval_eq2]
  congr 2
  funext i
  exact truncate_dep_map_dep (K := K) (dep := fun _ : ι => n) z i

private theorem le77 {ι : Type} {dep : ι → ℕ} {A : Alg K dep} {v : VarT dep} {M : ℕ}
    (h : X v ^ M ∣ A) {a : Mon dep} (ha : a ∈ A.support) : M ≤ a v := by
  classical
  obtain ⟨B, rfl⟩ := h
  obtain ⟨b, hb, c, -, rfl⟩ := eq_add2 ha
  rw [X_pow_eq_monomial] at hb
  simp [Finset.mem_singleton.1 (support_monomial_subset hb)]

private theorem single_add_mem_pow_mul_support {ι : Type} {dep : ι → ℕ} {Q : Alg K dep}
    (v : VarT dep) (k : ℕ) {a : Mon dep} (ha : a ∈ Q.support) :
    Finsupp.single v k + a ∈ (X v ^ k * Q).support := by
  rwa [mem_support_iff, X_pow_eq_monomial, coeff_monomial_mul, one_mul, ← mem_support_iff]

private theorem one_coeff_zero_pow {S : Type} [CommRing S] [Algebra K S] {m e M : ℕ} {v : Fin 3}
    {g : ℝ} (z : WittPt p (Fin 3) S) {Q : Alg K (constDep 2 (m + 1))}
    (hQ : ev K _ (sigGenPtConstDep p K m v e) Q ∈ restrictSupportAbsLeOneZeroDiv p K m g) (hM : (M : ℝ) ≤ g * (p : ℝ) ^ m) :
    (z 1).coeff 0 ^ M ∣ ev K (constDep 2 (m + 1)) (fun k => sig v e z (NSEq30.field15 k)) Q := by
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have h1 : X (oneZeroSucc_pos m) ^ M ∣ ev K _ (sigGenPtConstDep p K m v e) Q := NSEq30.pow_dvd fun a ha => by
    have h2 : g ≤ (a (oneZeroSucc_pos m) : ℝ) / (p : ℝ) ^ m := hQ ha
    rw [le_div_iff₀ (by positivity)] at h2
    exact_mod_cast hM.trans h2
  have key : ∀ {A : Type} [CommRing A] (y : Fin 3 → A) (k : Fin 2),
      aeval y (sig v e (X : Fin 3 → MvPolynomial (Fin 3) ℤ) (NSEq30.field15 k)) =
        sig v e y (NSEq30.field15 k) := fun y k => by
    simpa using NSEq30.sig_eq_sig v e (aeval y : MvPolynomial (Fin 3) ℤ →ₐ[ℤ] _).toRingHom X k
  have h3 : sigGenPtConstDep p K m v e = fun k => aeval (genPt p (constDep 3 (m + 1)) K)
      (sig v e (X : Fin 3 → MvPolynomial (Fin 3) ℤ) (NSEq30.field15 k)) := by
    funext k
    rw [key]
    fin_cases k <;> rfl
  have h2 := map_dvd (ev K (constDep 3 (m + 1)) z) h1
  rw [map_pow, eq_one_coeff_one, h3, eq_gt_eq_gt_eq_gt_aeval] at h2
  simp only [key] at h2
  exact h2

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

private theorem eqGt_zeroSucc_eq_zeroSucc {y : Arithmetic2.NSFactPrimeField.FinPowAddOneNamespace r} (h0 : y ≠ Arithmetic2.NSFactPrimeField.FinPowAddOneNamespace.inlAbbrevInlAbbrev) (h1
    : y ≠ Arithmetic2.NSFactPrimeField.FinPowAddOneNamespace.inlAbbrevFinPow) :
    eqGtEqGenPtAdd p K r m (X (zeroSucc_posDefOneLeMon y)) = X (zeroSucc_posDefOneLeMon y) := by
  rw [eqGtEqGenPtAdd, eq_one_coeff_one]
  change (if y = Arithmetic2.NSFactPrimeField.FinPowAddOneNamespace.inlAbbrevInlAbbrev then _ else if y = Arithmetic2.NSFactPrimeField.FinPowAddOneNamespace.inlAbbrevFinPow then _ else genPt p
      (addOneAbbrev r m) K y).coeff 0 =
    _
  simp only [h0, h1, ↓reduceIte, genPt_coeff_zero_eq]

variable (p K r m) in
private def genPtAevalGenPt : WittPt p (Fin 2) (Alg K (addOneAbbrev r m)) :=
  ![genPt p (addOneAbbrev r m) K Arithmetic2.NSFactPrimeField.FinPowAddOneNamespace.inlZeroAbbrev ^ r * aeval (genPt p (addOneAbbrev r m) K)
      (powerOfZeroMul r),
    genPt p (addOneAbbrev r m) K Arithmetic2.NSFactPrimeField.FinPowAddOneNamespace.inlOneAbbrev ^ r * aeval (genPt p (addOneAbbrev r m) K) (powerOfOneMul
            r)]

private theorem eqGt_constDep_add_one (P : Alg K (constDep 2 (m + 1))) :
    eqGtEqGenPtAdd p K r m (ev K (constDep 2 (m + 1)) (genPtPowMul p K r m) P) =
      ev K (constDep 2 (m + 1)) (genPtAevalGenPt p K r m + genPtPowMul p K r m) P := by
  have h1 : genPtPowMul p K r m = fun k => aeval (genPt p (addOneAbbrev r m) K)
      ((![X Arithmetic2.NSFactPrimeField.FinPowAddOneNamespace.inlZeroAbbrev ^ r * X Arithmetic2.NSFactPrimeField.FinPowAddOneNamespace.inlAbbrevInlAbbrev, X Arithmetic2.NSFactPrimeField.FinPowAddOneNamespace.inlOneAbbrev ^ r * X
          Arithmetic2.NSFactPrimeField.FinPowAddOneNamespace.inlAbbrevFinPow] : Fin 2 → MvPolynomial (Arithmetic2.NSFactPrimeField.FinPowAddOneNamespace r) ℤ) k) := by
    funext k
    fin_cases k <;> simp [genPtPowMul]
  conv_lhs => rw [h1, eqGtEqGenPtAdd, eq_gt_eq_gt_eq_gt_aeval]
  congr 2
  funext k
  fin_cases k <;> simp [genPtAevalGenPt, genPtPowMul] <;> ring

private theorem leCoeff_addOne_add_one2 (k : Fin 2) :
    NSAux32.LeCoeffMemMulPow (eqEqCarrierVarT (addOneAbbrev r m) K (m + 1) {Arithmetic2.NSFactPrimeField.FinPowAddOneNamespace.inlAbbrevInlAbbrev, Arithmetic2.NSFactPrimeField.FinPowAddOneNamespace.inlAbbrevFinPow} (0 :
        WittPt p (Arithmetic2.NSFactPrimeField.FinPowAddOneNamespace r) K)) (-1) m
      (genPtPowMul p K r m k) := by
  have h : ∀ y : Arithmetic2.NSFactPrimeField.FinPowAddOneNamespace r, NSAux32.LeCoeffMemMulPow (eqEqCarrierVarT (addOneAbbrev r m) K (m + 1) {Arithmetic2.NSFactPrimeField.FinPowAddOneNamespace.inlAbbrevInlAbbrev,
      Arithmetic2.NSFactPrimeField.FinPowAddOneNamespace.inlAbbrevFinPow}
      (0 : WittPt p (Arithmetic2.NSFactPrimeField.FinPowAddOneNamespace r) K)) (if y ∈ ({Arithmetic2.NSFactPrimeField.FinPowAddOneNamespace.inlAbbrevInlAbbrev, Arithmetic2.NSFactPrimeField.FinPowAddOneNamespace.inlAbbrevFinPow} : Finset
          (Arithmetic2.NSFactPrimeField.FinPowAddOneNamespace r)) then -1 else 0) m
      (genPt p (addOneAbbrev r m) K y) := fun y => by
    simpa [WittPt.map] using leCoeff_eqEq_dep_mem (dep := addOneAbbrev r m) (K := K) (n := m + 1)
      {Arithmetic2.NSFactPrimeField.FinPowAddOneNamespace.inlAbbrevInlAbbrev, Arithmetic2.NSFactPrimeField.FinPowAddOneNamespace.inlAbbrevFinPow} (0 : WittPt p (Arithmetic2.NSFactPrimeField.FinPowAddOneNamespace r) K) y (Nat.lt_succ_self
          m)
  fin_cases k
  · exact (((h Arithmetic2.NSFactPrimeField.FinPowAddOneNamespace.inlZeroAbbrev).pow r).mul (h Arithmetic2.NSFactPrimeField.FinPowAddOneNamespace.inlAbbrevInlAbbrev)).aux409 (by simp)
  · exact (((h Arithmetic2.NSFactPrimeField.FinPowAddOneNamespace.inlOneAbbrev).pow r).mul (h Arithmetic2.NSFactPrimeField.FinPowAddOneNamespace.inlAbbrevFinPow)).aux409 (by simp)

private theorem one_eq_genPt_addOne (v : Fin 3) (j : Fin (r ^ 2 + 1)) :
    ∃ z : WittPt p (Fin 3) (Alg K (addOneAbbrev r m)), z 1 = genPt p (addOneAbbrev r m) K
        (Arithmetic2.NSFactPrimeField.FinPowAddOneNamespace.u v j) ∧
      genPtAevalGenPt p K r m = fun k => sig v (ex r j) z (NSEq30.field15 k) := by
  set w := genPt p (addOneAbbrev r m) K
  obtain ⟨c, hc⟩ : ∃ c, aeval w (Arithmetic2.NSFactPrimeField.powerOf r v) = w (Arithmetic2.NSFactPrimeField.FinPowAddOneNamespace.u v j) ^ ex r j * c := by
    rw [Arithmetic2.NSFactPrimeField.powerOf, ← Finset.mul_prod_erase _ _ (Finset.mem_univ j), map_mul, map_pow, aeval_X]
    exact ⟨_, rfl⟩
  have fieldMulEqProdFinPow : aeval w (powerOfZeroMul r) = aeval w (Arithmetic2.NSFactPrimeField.powerOf r 0) *
      (aeval w (Arithmetic2.NSFactPrimeField.powerOf r 2) * w (Arithmetic2.NSFactPrimeField.FinPowAddOneNamespace.q 1) + w Arithmetic2.NSFactPrimeField.FinPowAddOneNamespace.inlOneAbbrev ^ r * aeval w
          (Arithmetic2.NSFactPrimeField.powerOf r 1) * w (Arithmetic2.NSFactPrimeField.FinPowAddOneNamespace.q 2)) := by
    simp [powerOfZeroMul]
  have mulSubEq : aeval w (powerOfOneMul r) = aeval w (Arithmetic2.NSFactPrimeField.powerOf r 1) *
      (aeval w (Arithmetic2.NSFactPrimeField.powerOf r 2) * w (Arithmetic2.NSFactPrimeField.FinPowAddOneNamespace.q 0) - w Arithmetic2.NSFactPrimeField.FinPowAddOneNamespace.inlZeroAbbrev ^ r * aeval w
          (Arithmetic2.NSFactPrimeField.powerOf r 0) * w (Arithmetic2.NSFactPrimeField.FinPowAddOneNamespace.q 2)) := by
    simp [powerOfOneMul]
  have sig_eq : ∀ (e : ℕ) (x y z : WittVector p (Alg K (addOneAbbrev r m))),
      (fun k => sig 0 e ![x, y, z] (NSEq30.field15 k)) = ![y ^ e * z, x] ∧
      (fun k => sig 1 e ![x, y, z] (NSEq30.field15 k)) = ![x, y ^ e * z] ∧
      (fun k => sig 2 e ![x, y, z] (NSEq30.field15 k)) = ![y ^ e * z - x, x] := fun _ _ _ _ =>
    ⟨by funext k; fin_cases k <;> rfl, by funext k; fin_cases k <;> rfl,
      by funext k; fin_cases k <;> rfl⟩
  obtain rfl | rfl | rfl : v = 0 ∨ v = 1 ∨ v = 2 := by omega
  · refine ⟨![w Arithmetic2.NSFactPrimeField.FinPowAddOneNamespace.inlOneAbbrev ^ r * aeval w (powerOfOneMul r), w (Arithmetic2.NSFactPrimeField.FinPowAddOneNamespace.u 0 j), c * w
      Arithmetic2.NSFactPrimeField.FinPowAddOneNamespace.inlZeroAbbrev ^ r *
      (aeval w (Arithmetic2.NSFactPrimeField.powerOf r 2) * w (Arithmetic2.NSFactPrimeField.FinPowAddOneNamespace.q 1) + w Arithmetic2.NSFactPrimeField.FinPowAddOneNamespace.inlOneAbbrev ^ r * aeval w
          (Arithmetic2.NSFactPrimeField.powerOf r 1) * w (Arithmetic2.NSFactPrimeField.FinPowAddOneNamespace.q 2))], rfl, ?_⟩
    rw [(sig_eq _ _ _ _).1, genPtAevalGenPt, fieldMulEqProdFinPow, hc]
    refine congrArg₂ Matrix.vecCons ?_ rfl
    ring
  · refine ⟨![w Arithmetic2.NSFactPrimeField.FinPowAddOneNamespace.inlZeroAbbrev ^ r * aeval w (powerOfZeroMul r), w (Arithmetic2.NSFactPrimeField.FinPowAddOneNamespace.u 1 j), c *
      w Arithmetic2.NSFactPrimeField.FinPowAddOneNamespace.inlOneAbbrev ^ r *
      (aeval w (Arithmetic2.NSFactPrimeField.powerOf r 2) * w (Arithmetic2.NSFactPrimeField.FinPowAddOneNamespace.q 0) - w Arithmetic2.NSFactPrimeField.FinPowAddOneNamespace.inlZeroAbbrev ^ r * aeval w
          (Arithmetic2.NSFactPrimeField.powerOf r 0) * w (Arithmetic2.NSFactPrimeField.FinPowAddOneNamespace.q 2))], rfl, ?_⟩
    rw [(sig_eq _ _ _ _).2.1, genPtAevalGenPt, mulSubEq, hc]
    refine congrArg₂ Matrix.vecCons rfl (congrArg₂ Matrix.vecCons ?_ rfl)
    ring
  · refine ⟨![w Arithmetic2.NSFactPrimeField.FinPowAddOneNamespace.inlOneAbbrev ^ r * aeval w (powerOfOneMul r), w (Arithmetic2.NSFactPrimeField.FinPowAddOneNamespace.u 2 j), c *
      (w Arithmetic2.NSFactPrimeField.FinPowAddOneNamespace.inlZeroAbbrev ^ r * aeval w (Arithmetic2.NSFactPrimeField.powerOf r 0) * w (Arithmetic2.NSFactPrimeField.FinPowAddOneNamespace.q 1) + w
          Arithmetic2.NSFactPrimeField.FinPowAddOneNamespace.inlOneAbbrev ^ r * aeval w (Arithmetic2.NSFactPrimeField.powerOf r 1) *
        w (Arithmetic2.NSFactPrimeField.FinPowAddOneNamespace.q 0))], rfl, ?_⟩
    rw [(sig_eq _ _ _ _).2.2, genPtAevalGenPt, fieldMulEqProdFinPow, mulSubEq, hc]
    refine congrArg₂ Matrix.vecCons ?_ rfl
    ring

private theorem sub_one_mul_sub_mul_add_one {T e l s m x : ℝ} (hT : T = 8 * (m + 1) ^ 2) (he : 2 ≤ e) (hs : 0 ≤ s)
    (hm : 0 ≤ m) (hx : x ≤ 1) :
    (e - 1) * (T * (l - (2 * s + 1))) ≤ T * ((e - 1) * l - s * e) - (e + m + 1) * x := by
  have h1 : (e + m + 1) * x ≤ e + m + 1 := mul_le_of_le_one_right (by linarith) hx
  have h2 : 8 * m + 8 ≤ T := by nlinarith
  have h3 : (8 * m + 8) * (e - 1) ≤ T * (e - 1) := mul_le_mul_of_nonneg_right h2 (by linarith)
  have h4 : 0 ≤ T * (s * (e - 2)) := mul_nonneg (by linarith) (mul_nonneg hs (by linarith))
  have h5 : 0 ≤ m * (e - 2) := mul_nonneg hm (by linarith)
  nlinarith

private theorem OneLeWdeg.oneLe14 {s l : ℕ} {y : Arithmetic2.NSFactPrimeField.FinPowAddOneNamespace r}
    (h0 : y ∉ ({Arithmetic2.NSFactPrimeField.FinPowAddOneNamespace.inlAbbrevInlAbbrev, Arithmetic2.NSFactPrimeField.FinPowAddOneNamespace.inlAbbrevFinPow} : Finset (Arithmetic2.NSFactPrimeField.FinPowAddOneNamespace r))) (h1 : ∀ v j,
        y ≠ Arithmetic2.NSFactPrimeField.FinPowAddOneNamespace.u v j) {N : ℕ}
    {a : Mon (addOneAbbrev r m)}
    (h : OneLeWdeg p r s l m (Finsupp.single (zeroSucc_posDefOneLeMon y) N + a)) :
    OneLeWdeg p r s l m a := by
  refine h.imp (fun h => ?_) fun h v j hj => ?_
  · have e : wdeg p (indWt ({Arithmetic2.NSFactPrimeField.FinPowAddOneNamespace.inlAbbrevInlAbbrev, Arithmetic2.NSFactPrimeField.FinPowAddOneNamespace.inlAbbrevFinPow} : Finset (Arithmetic2.NSFactPrimeField.FinPowAddOneNamespace r)))
        (Finsupp.single (zeroSucc_posDefOneLeMon (m := m) y) N) = 0 := by
      rw [wdeg, Finsupp.weight_single]
      change N • (indWt _ y * _) = 0
      simp [indWt, h0]
    rwa [wdeg_add_eq_wdeg_add_wdeg, e, zero_add] at h
  · have ne : zeroSucc_posDefOneLeMon (m := m) (Arithmetic2.NSFactPrimeField.FinPowAddOneNamespace.u v j) ≠ zeroSucc_posDefOneLeMon y :=
      fun e => h1 v j (congrArg (fun x => x.1.1) e).symm
    simpa [Finsupp.single_eq_of_ne ne] using h v j hj

theorem oneLe13 (p : ℕ) [Fact p.Prime] (r s l m : ℕ)
    (P : Alg (Fbar p) (constDep 2 (m + 1))) (WittPt : Alg (Fbar p) (addOneAbbrev r m)) (hr : 2 ≤ r)
    (hl : 2 * s + 1 ≤ l) (hp : r ^ 2 < p) (hP : P ∈ fn163 p (Fbar p) m (r ^ 2) l ((8 * (m + 1) ^ 2 : ℕ)
        : ℝ) s)
    (hE : ev (p := p) (Fbar p) (constDep 2 (m + 1)) (genPtPowMul p (Fbar p) r m) P =
      (inclOfSectionVariable p _ r m Arithmetic2.NSFactPrimeField.FinPowAddOneNamespace.inlZeroAbbrev * inclOfSectionVariable p _ r m Arithmetic2.NSFactPrimeField.FinPowAddOneNamespace.inlOneAbbrev) ^ mulAddMulSub
          r s l m * WittPt) :
    ∀ a ∈ (eqGtEqGenPtAdd p (Fbar p) r m WittPt).support, OneLeWdeg p r s l m a := by
  classical
  intro a ha
  have h1 := congrArg (eqGtEqGenPtAdd p (Fbar p) r m) hE
  rw [eqGt_constDep_add_one, mul_mul _ _ P subset_rfl, inclOf_eq_zeroSucc_pow, inclOf_eq_zeroSucc_pow, map_mul,
    map_pow, map_mul, map_pow, map_pow, eqGt_zeroSucc_eq_zeroSucc (by simp) (by simp),
    eqGt_zeroSucc_eq_zeroSucc (by simp) (by simp), mul_pow, ← pow_mul, ← pow_mul,
    mul_assoc] at h1
  have h2 := single_add_mem_pow_mul_support (zeroSucc_posDefOneLeMon Arithmetic2.NSFactPrimeField.FinPowAddOneNamespace.inlZeroAbbrev)
    (p ^ m * mulAddMulSub r s l m)
    (single_add_mem_pow_mul_support (zeroSucc_posDefOneLeMon Arithmetic2.NSFactPrimeField.FinPowAddOneNamespace.inlOneAbbrev) (p ^ m * mulAddMulSub r s
        l m) ha)
  rw [← h1] at h2
  refine .oneLe14 (y := Arithmetic2.NSFactPrimeField.FinPowAddOneNamespace.inlOneAbbrev) (N := p ^ m * mulAddMulSub r s l m)
      (by simp) (by simp)
    (.oneLe14 (y := Arithmetic2.NSFactPrimeField.FinPowAddOneNamespace.inlZeroAbbrev) (N := p ^ m * mulAddMulSub r s l m)
        (by simp) (by simp) ?_)
  generalize Finsupp.single _ _ + (Finsupp.single _ _ + a) = a' at h2 ⊢
  obtain ⟨I, -, hI⟩ := Finset.mem_biUnion.1 (support_sum h2)
  by_cases hd : 1 ≤ wdeg p 1 I
  · left
    obtain ⟨b, -, c, hc, rfl⟩ := eq_add2 hI
    have h3 := NSEq30.translate_dep_monomial_one (dep := addOneAbbrev r m) (fun _ => le_rfl)
      (leCoeff_addOne_add_one2 (p := p) (K := Fbar p) (r := r) (m := m)) I
    rw [translate_dep_zero_wittPt, AlgHom.id_apply] at h3
    have h4 := mem_wtGE_dep_iff.1 h3 c hc
    have h5 := zero_le36 (p := p) (NSEq30.zero_le_indWt ({Arithmetic2.NSFactPrimeField.FinPowAddOneNamespace.inlAbbrevInlAbbrev,
        Arithmetic2.NSFactPrimeField.FinPowAddOneNamespace.inlAbbrevFinPow} : Finset (Arithmetic2.NSFactPrimeField.FinPowAddOneNamespace r))) b
    rw [wdeg_add_eq_wdeg_add_wdeg]
    linarith
  · right
    intro v j hj
    obtain ⟨z, hz, hb⟩ := one_eq_genPt_addOne (p := p) (K := Fbar p) (m := m) v j
    have h3 := mem_iInf_iff_sigGen.1 ((mem_iInf_mul_sub.1 hP).2 v (ex r j) (by omega) (one_le_and_le_pow (by omega) j).2) I
    have h4 := one_coeff_zero_pow
      (M := (ex r j - 1) * (Arithmetic2.NSFactPrimeField.mulAddOne4 m * (l - (2 * s + 1))) * p ^ m) z h3 (by
      rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by omega),
        Nat.cast_sub hl]
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      have := sub_one_mul_sub_mul_add_one (T := Arithmetic2.NSFactPrimeField.mulAddOne4 m) (e := ex r j) (l := l) (s := s) (m := m) (x :=
          wdeg p 1 I)
        (by rw [Arithmetic2.NSFactPrimeField.mulAddOne4]; push_cast; ring) (by exact_mod_cast hj) (Nat.cast_nonneg _)
        (Nat.cast_nonneg _) (not_le.1 hd).le
      rw [Arithmetic2.NSFactPrimeField.mulAddOne4] at this ⊢
      push_cast at this ⊢
      linarith)
    rw [hz, genPt_coeff_zero_eq, ← hb] at h4
    exact le77 (h4.mul_right _) hI

end ExplicitBounds2.NSAevalEqAeval
