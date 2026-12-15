import Arithmetic.ExplicitBounds.NSAevalEqAeval.AddOneAbbrev
import Arithmetic.ExplicitBounds.Jet.InclOfDepMemWtLE
import Arithmetic.CoreLib.JetTheory.OneVariableImp
import Arithmetic.CoreLib.JetTheory.TheoremVarTDep
import Arithmetic.ExplicitBounds.TotalDegreeRelMulPow

section

noncomputable section

namespace ExplicitBounds2.NSAevalEqAeval

open CoreLib.JetTheory.Jet MvPolynomial ExplicitBounds2.Jet
open CoreLib.ModP (Fbar)

section Sec69

variable {p : ℕ} [Fact p.Prime] {S : Type} [CommRing S] {Φ : NSAux32.RFiltration S} {m : ℕ}

private theorem leCoeff_zero_wittVector (c : ℤ) : NSAux32.LeCoeffMemMulPow Φ 0 m (c : WittVector p S) := by
  induction c using Int.induction_on with
  | zero => simpa using NSAux32.LeCoeffMemMulPow.trivObj
  | succ i ih => push_cast; exact ih.add NSAux32.LeCoeffMemMulPow.one_one
  | pred i ih => simpa [sub_eq_add_neg] using ih.add NSAux32.LeCoeffMemMulPow.one_one.sub6

private theorem leCoeff_mem_prod_mem {ι : Type} (t : Finset ι) {c : ι → WittVector p S} {γ : ι → ℤ}
    (h : ∀ i ∈ t, NSAux32.LeCoeffMemMulPow Φ (γ i) m (c i)) : NSAux32.LeCoeffMemMulPow Φ (∑ i ∈ t, γ i) m (∏ i ∈ t, c i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using NSAux32.LeCoeffMemMulPow.one_one
  | insert i t hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).mul (ih fun l hl => h l (Finset.mem_insert_of_mem hl))

private theorem leCoeff_mul_aeval (hm : Monotone Φ.F) {σ : Type} {U : σ → WittVector p S} {e : ℤ}
    (he : 0 ≤ e) (hU : ∀ s, NSAux32.LeCoeffMemMulPow Φ e m (U s)) (f : MvPolynomial σ ℤ) :
    NSAux32.LeCoeffMemMulPow Φ (f.totalDegree * e) m (aeval U f) := by
  classical
  rw [show aeval U f = ∑ a ∈ f.support, aeval U (monomial a (f.coeff a)) by
    conv_lhs => rw [f.as_sum]
    rw [map_sum]]
  refine NSAux32.LeCoeffMemMulPow.aux16 fun a ha => ?_
  rw [aeval_monomial]
  have h1 : NSAux32.LeCoeffMemMulPow Φ (∑ n ∈ a.support, ((a n : ℕ) : ℤ) * e) m (∏ n ∈ a.support, U n ^ a n) :=
    leCoeff_mem_prod_mem _ fun n _ => (hU n).pow (a n)
  have h2 := (leCoeff_zero_wittVector (Φ := Φ) (p := p) (m := m) (f.coeff a)).mul h1
  rw [zero_add] at h2
  have h3 : ∑ n ∈ a.support, ((a n : ℕ) : ℤ) * e ≤ f.totalDegree * e := by
    rw [← Finset.sum_mul]
    refine mul_le_mul_of_nonneg_right ?_ he
    have := le_totalDegree ha
    simp only [Finsupp.sum] at this
    exact_mod_cast this
  exact NSAux32.LeCoeffMemMulPow.mono hm (by simpa [algebraMap_int_eq, Finsupp.prod] using h2) h3

end Sec69

private theorem aeval_eq_aeval_eq_gt {σ A B : Type} [CommRing A] [CommRing B] (φ : A →+* B) (g : σ → A)
    (f : MvPolynomial σ ℤ) : φ (aeval g f) = aeval (fun s => φ (g s)) f :=
  AlgHom.congr_fun (comp_aeval g φ.toIntAlgHom) f

section Points

variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (r m : ℕ)

private def genPtAevalGenPt : WittPt p (Arithmetic2.NSFactPrimeField.FinPowAddOneNamespace r) (Alg K (addOneAbbrev r m)) := fun y =>
  if y = Arithmetic2.NSFactPrimeField.FinPowAddOneNamespace.inlAbbrevInlAbbrev then
    genPt p (addOneAbbrev r m) K Arithmetic2.NSFactPrimeField.FinPowAddOneNamespace.inlAbbrevInlAbbrev + aeval (genPt p (addOneAbbrev r m) K) (powerOfZeroMul
            r)
  else if y = Arithmetic2.NSFactPrimeField.FinPowAddOneNamespace.inlAbbrevFinPow then
    genPt p (addOneAbbrev r m) K Arithmetic2.NSFactPrimeField.FinPowAddOneNamespace.inlAbbrevFinPow + aeval (genPt p (addOneAbbrev r m) K) (powerOfOneMul
            r)
  else genPt p (addOneAbbrev r m) K y

private def eqGenPtSub : WittPt p (Arithmetic2.NSFactPrimeField.FinPowAddOneNamespace r) (Alg K (addOneAbbrev r m)) := fun y =>
  if y = Arithmetic2.NSFactPrimeField.FinPowAddOneNamespace.inlAbbrevInlAbbrev then
    genPt p (addOneAbbrev r m) K Arithmetic2.NSFactPrimeField.FinPowAddOneNamespace.inlAbbrevInlAbbrev - aeval (genPt p (addOneAbbrev r m) K) (powerOfZeroMul
            r)
  else if y = Arithmetic2.NSFactPrimeField.FinPowAddOneNamespace.inlAbbrevFinPow then
    genPt p (addOneAbbrev r m) K Arithmetic2.NSFactPrimeField.FinPowAddOneNamespace.inlAbbrevFinPow - aeval (genPt p (addOneAbbrev r m) K) (powerOfOneMul
            r)
  else genPt p (addOneAbbrev r m) K y

private theorem eqGt_eq_addOne_genPt :
    eqGtEqGenPtAdd p K r m = ev (p := p) K (addOneAbbrev r m) (genPtAevalGenPt p K r m) := rfl

private theorem eqGt_eq_addOne_eqGen :
    eqGtEqGenPtSub p K r m = ev (p := p) K (addOneAbbrev r m) (eqGenPtSub p K r m) := rfl

end Points

private theorem rel_zero_eq_inlAbbrev (r : ℕ) : Arithmetic2.NSFactPrimeField.rel r 0 = X Arithmetic2.NSFactPrimeField.FinPowAddOneNamespace.inlAbbrevInlAbbrev - powerOfZeroMul r := rfl

private theorem rel_eq2 (r : ℕ) : Arithmetic2.NSFactPrimeField.rel r 1 = X Arithmetic2.NSFactPrimeField.FinPowAddOneNamespace.inlAbbrevFinPow - powerOfOneMul r := rfl

private theorem aeval_powerOf_eq_aeval {r : ℕ} {A : Type} [CommRing A] {f f' : Arithmetic2.NSFactPrimeField.FinPowAddOneNamespace r → A}
    (h : ∀ y, y ≠ Arithmetic2.NSFactPrimeField.FinPowAddOneNamespace.inlAbbrevInlAbbrev → y ≠ Arithmetic2.NSFactPrimeField.FinPowAddOneNamespace.inlAbbrevFinPow → f y = f' y) :
    aeval f (powerOfZeroMul r) = aeval f' (powerOfZeroMul r) ∧
      aeval f (powerOfOneMul r) = aeval f' (powerOfOneMul r) := by
  have hu : ∀ v j, f (Arithmetic2.NSFactPrimeField.FinPowAddOneNamespace.u v j) = f' (Arithmetic2.NSFactPrimeField.FinPowAddOneNamespace.u v j) :=
      fun v j => h _ (by simp) (by simp)
  have hq : ∀ i, f (Arithmetic2.NSFactPrimeField.FinPowAddOneNamespace.q i) = f' (Arithmetic2.NSFactPrimeField.FinPowAddOneNamespace.q i) :=
      fun i => h _ (by simp) (by simp)
  have h6 : f Arithmetic2.NSFactPrimeField.FinPowAddOneNamespace.inlZeroAbbrev = f' Arithmetic2.NSFactPrimeField.FinPowAddOneNamespace.inlZeroAbbrev := h _ (by simp) (by simp)
  have hbe : f Arithmetic2.NSFactPrimeField.FinPowAddOneNamespace.inlOneAbbrev = f' Arithmetic2.NSFactPrimeField.FinPowAddOneNamespace.inlOneAbbrev := h _ (by simp) (by simp)
  constructor <;> simp [powerOfZeroMul, powerOfOneMul, Arithmetic2.NSFactPrimeField.powerOf, map_prod, hu, hq, h6, hbe]

section Points

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {r m : ℕ}

private theorem genPt_eq_genPt_addOne {y : Arithmetic2.NSFactPrimeField.FinPowAddOneNamespace r} (ha : y ≠ Arithmetic2.NSFactPrimeField.FinPowAddOneNamespace.inlAbbrevInlAbbrev) (hb : y ≠
    Arithmetic2.NSFactPrimeField.FinPowAddOneNamespace.inlAbbrevFinPow) :
    genPtAevalGenPt p K r m y = genPt p (addOneAbbrev r m) K y ∧
      eqGenPtSub p K r m y = genPt p (addOneAbbrev r m) K y := by
  simp [genPtAevalGenPt, eqGenPtSub, ha, hb]

private theorem eqGen_inlAbbrev_eq_relPt_zero :
    eqGenPtSub p K r m Arithmetic2.NSFactPrimeField.FinPowAddOneNamespace.inlAbbrevInlAbbrev = relPt p K r m 0 := by
  simp [eqGenPtSub, relPt, rel_zero_eq_inlAbbrev, map_sub]

private theorem eqGen_inlAbbrev_eq_relPt :
    eqGenPtSub p K r m Arithmetic2.NSFactPrimeField.FinPowAddOneNamespace.inlAbbrevFinPow = relPt p K r m 1 := by
  simp [eqGenPtSub, relPt, rel_eq2, map_sub]

end Points

theorem eqGt_fbar_eqGt_fbar (p : ℕ) [Fact p.Prime] (r m : ℕ) (Q : Alg (Fbar p) (addOneAbbrev r m)) :
    eqGtEqGenPtSub p (Fbar p) r m (eqGtEqGenPtAdd p (Fbar p) r m Q) = Q := by
  set K := Fbar p
  set φ : Alg K (addOneAbbrev r m) →+* Alg K (addOneAbbrev r m) := (eqGtEqGenPtSub p K r m).toRingHom
  set U := genPt p (addOneAbbrev r m) K
  set z := eqGenPtSub p K r m
  have hT : ∀ l, WittVector.truncate (m + 1) (WittVector.map φ (U l)) =
      WittVector.truncate (m + 1) (z l) := truncate_dep_map_dep (K := K) z
  have hR : ∀ R : MvPolynomial (Arithmetic2.NSFactPrimeField.FinPowAddOneNamespace r) ℤ, aeval z R = aeval U R →
      WittVector.truncate (m + 1) (WittVector.map φ (aeval U R)) =
        WittVector.truncate (m + 1) (aeval U R) := by
    intro R x2
    rw [aeval_eq_aeval_eq_gt, aeval_eq_aeval_eq_gt (WittVector.truncate (m + 1))]
    simp only [hT]
    rw [← aeval_eq_aeval_eq_gt (WittVector.truncate (m + 1)) z R, x2]
  have hc := aeval_powerOf_eq_aeval (f := z) (f' := U) fun y ha hb =>
    (genPt_eq_genPt_addOne ha hb).2
  have h : ∀ l, WittVector.truncate (addOneAbbrev r m l) (WittPt.map φ (genPtAevalGenPt p K r m) l) =
      WittVector.truncate (addOneAbbrev r m l) (U l) := by
    intro l
    change WittVector.truncate (m + 1) (WittVector.map φ (genPtAevalGenPt p K r m l)) = _
    by_cases ha : l = Arithmetic2.NSFactPrimeField.FinPowAddOneNamespace.inlAbbrevInlAbbrev
    · subst ha
      rw [show genPtAevalGenPt p K r m Arithmetic2.NSFactPrimeField.FinPowAddOneNamespace.inlAbbrevInlAbbrev = U Arithmetic2.NSFactPrimeField.FinPowAddOneNamespace.inlAbbrevInlAbbrev + aeval U
          (powerOfZeroMul r) by simp [genPtAevalGenPt, U],
        map_add, map_add, hR _ hc.1, hT,
        show z Arithmetic2.NSFactPrimeField.FinPowAddOneNamespace.inlAbbrevInlAbbrev = U Arithmetic2.NSFactPrimeField.FinPowAddOneNamespace.inlAbbrevInlAbbrev - aeval U (powerOfZeroMul r)
            by simp [z, eqGenPtSub, U],
        map_sub, sub_add_cancel]
    by_cases hb : l = Arithmetic2.NSFactPrimeField.FinPowAddOneNamespace.inlAbbrevFinPow
    · subst hb
      rw [show genPtAevalGenPt p K r m Arithmetic2.NSFactPrimeField.FinPowAddOneNamespace.inlAbbrevFinPow = U Arithmetic2.NSFactPrimeField.FinPowAddOneNamespace.inlAbbrevFinPow + aeval U
          (powerOfOneMul r) by
          simp [genPtAevalGenPt, U],
        map_add, map_add, hR _ hc.2, hT,
        show z Arithmetic2.NSFactPrimeField.FinPowAddOneNamespace.inlAbbrevFinPow = U Arithmetic2.NSFactPrimeField.FinPowAddOneNamespace.inlAbbrevFinPow - aeval U (powerOfOneMul r)
            by simp [z, eqGenPtSub, U],
        map_sub, sub_add_cancel]
    rw [(genPt_eq_genPt_addOne ha hb).1, hT]
    exact congrArg _ (genPt_eq_genPt_addOne ha hb).2
  calc eqGtEqGenPtSub p K r m (eqGtEqGenPtAdd p K r m Q)
      = ev K (addOneAbbrev r m) (WittPt.map φ (genPtAevalGenPt p K r m)) Q := by
        rw [eqGt_eq_addOne_genPt]; exact eq_map_ringHom _ _ _
    _ = ev K (addOneAbbrev r m) U Q := by rw [eq152 h]
    _ = Q := genPt_eq Q

theorem eqGt_fbar_inlAbbrev_eq_relPt_zero_coeff (p : ℕ) [Fact p.Prime] (r m j : ℕ) (hj : j < m + 1) :
    eqGtEqGenPtSub p (Fbar p) r m (X ⟨(Arithmetic2.NSFactPrimeField.FinPowAddOneNamespace.inlAbbrevInlAbbrev, j), hj⟩) = (relPt p _ r m 0).coeff
        j := by
  refine (eq_one_coeff_one (p := p) (K := Fbar p) (dep := addOneAbbrev r m) _ ⟨(Arithmetic2.NSFactPrimeField.FinPowAddOneNamespace.inlAbbrevInlAbbrev, j),
      hj⟩).trans ?_
  change (eqGenPtSub p (Fbar p) r m Arithmetic2.NSFactPrimeField.FinPowAddOneNamespace.inlAbbrevInlAbbrev).coeff j = _
  rw [eqGen_inlAbbrev_eq_relPt_zero]

theorem eqGt_fbar_inlAbbrev_eq (p : ℕ) [Fact p.Prime] (r m j : ℕ) (hj : j < m + 1) :
    eqGtEqGenPtSub p (Fbar p) r m (X ⟨(Arithmetic2.NSFactPrimeField.FinPowAddOneNamespace.inlAbbrevFinPow, j), hj⟩) = (relPt p _ r m 1).coeff
        j := by
  refine (eq_one_coeff_one (p := p) (K := Fbar p) (dep := addOneAbbrev r m) _ ⟨(Arithmetic2.NSFactPrimeField.FinPowAddOneNamespace.inlAbbrevFinPow, j),
      hj⟩).trans ?_
  change (eqGenPtSub p (Fbar p) r m Arithmetic2.NSFactPrimeField.FinPowAddOneNamespace.inlAbbrevFinPow).coeff j = _
  rw [eqGen_inlAbbrev_eq_relPt]

theorem eqGt_fbar_eq (p : ℕ) [Fact p.Prime] (r m : ℕ) (y : Arithmetic2.NSFactPrimeField.FinPowAddOneNamespace r) (j : ℕ) (hj : j <
    m + 1)
    (ha : y ≠ Arithmetic2.NSFactPrimeField.FinPowAddOneNamespace.inlAbbrevInlAbbrev) (hb : y ≠ Arithmetic2.NSFactPrimeField.FinPowAddOneNamespace.inlAbbrevFinPow) :
    eqGtEqGenPtSub p (Fbar p) r m (X ⟨(y, j), hj⟩) = X ⟨(y, j), hj⟩ := by
  refine (eq_one_coeff_one (p := p) (K := Fbar p) (dep := addOneAbbrev r m) _ ⟨(y, j), hj⟩).trans ?_
  change (eqGenPtSub p (Fbar p) r m y).coeff j = _
  rw [(genPt_eq_genPt_addOne ha hb).2]
  exact NSEq13.genPt_dep_coeff_eq (p := p) (K := Fbar p) (dep := addOneAbbrev r m) (l := y) hj

section Degrees

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {r m : ℕ}

private theorem eq_addOne_mem_wtLE {T : Finset (Arithmetic2.NSFactPrimeField.FinPowAddOneNamespace r)} {g : Arithmetic2.NSFactPrimeField.FinPowAddOneNamespace r → ℕ}
    {z : WittPt p (Arithmetic2.NSFactPrimeField.FinPowAddOneNamespace r) (Alg K (addOneAbbrev r m))}
    (hz : ∀ l, NSAux32.LeCoeffMemMulPow (eq59 p (addOneAbbrev r m) K (m + 1) T) (g l) m (z l))
    {A : Alg K (addOneAbbrev r m)} {γ : ℝ}
    (hA : A ∈ wtLE p (addOneAbbrev r m) K (fun l => (g l : ℝ)) γ) :
    ev (p := p) K (addOneAbbrev r m) z A ∈ wtLE p (addOneAbbrev r m) K (indWt T) γ := by
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have h1 := dep_mem (Q := A) (eq59 p (addOneAbbrev r m) K (m + 1) T)
    NSEq30.monotone17 NSEq30.algebraMap_alg_dep_mem (z := z) (g := fun l => (g l : ℤ))
    (fun l j hj => hz l j (Nat.lt_succ_iff.1 hj)) (x := ⌊γ * (p : ℝ) ^ (m + 1) / p⌋)
    fun a ha => by
      have h2 := mem_wtLE_dep_iff.1 hA a ha
      rw [wdeg_eq_sum_pdeg_div] at h2
      have e : ∑ l, (g l : ℝ) * ((pdeg p a l : ℝ) * p / (p : ℝ) ^ (addOneAbbrev r m l)) =
          (∑ l, (g l : ℝ) * (pdeg p a l : ℝ)) * p / (p : ℝ) ^ (m + 1) := by
        rw [Finset.sum_mul, Finset.sum_div]
        exact Finset.sum_congr rfl fun l _ => by ring
      rw [e, div_le_iff₀ (by positivity)] at h2
      rw [Int.le_floor, le_div_iff₀ hp]
      push_cast
      linarith
  refine mem_wtLE_dep_iff.2 fun a ha =>
    (mem_wtLE_dep_iff.1 (NSEq30.mem_wtLE_dep_indWt_mul_div_pow (fun _ => le_rfl) h1) a ha).trans ?_
  rw [div_le_iff₀ (by positivity), ← le_div_iff₀ hp]
  exact Int.floor_le _

private theorem leCoeff6 (T : Finset (Arithmetic2.NSFactPrimeField.FinPowAddOneNamespace r)) (l : Arithmetic2.NSFactPrimeField.FinPowAddOneNamespace r) :
    NSAux32.LeCoeffMemMulPow (eq59 p (addOneAbbrev r m) K (m + 1) T) (if l ∈ T then 1 else 0) m
      (genPt p (addOneAbbrev r m) K l) :=
  (leCoeff_dep_mem_pow (p := p) (K := K) T l m).aux409 (by split_ifs <;> simp)

private theorem leCoeff_addOne_add_one (l : Arithmetic2.NSFactPrimeField.FinPowAddOneNamespace r) :
    NSAux32.LeCoeffMemMulPow (eq59 p (addOneAbbrev r m) K (m + 1) Finset.univ) 1 m
      (genPt p (addOneAbbrev r m) K l) := by
  simpa using leCoeff6 (p := p) (K := K) (m := m) Finset.univ l

private theorem leCoeff_addOne_add_one_univ_aeval_genPt (f : MvPolynomial (Arithmetic2.NSFactPrimeField.FinPowAddOneNamespace r) ℤ) {c : ℕ} (hf : f.totalDegree ≤ c)
    :
    NSAux32.LeCoeffMemMulPow (eq59 p (addOneAbbrev r m) K (m + 1) Finset.univ) c m
      (aeval (genPt p (addOneAbbrev r m) K) f) :=
  (leCoeff_mul_aeval NSEq30.monotone17 zero_le_one leCoeff_addOne_add_one f).mono
    NSEq30.monotone17 (by rw [mul_one]; exact_mod_cast hf)

private theorem powerOf_totalDegree_le_mul (hr : 2 ≤ r) :
    (powerOfZeroMul r).totalDegree ≤ 6 * r ^ 4 ∧ (powerOfOneMul r).totalDegree ≤ 6 * r ^ 4 := by
  have h1 : 1 ≤ 6 * r ^ 4 := by have := Nat.one_le_pow 4 r (by omega); omega
  have hX (y : Arithmetic2.NSFactPrimeField.FinPowAddOneNamespace r) := (totalDegree_X (R := ℤ) y).trans_le h1
  constructor
  · rw [show powerOfZeroMul r = X Arithmetic2.NSFactPrimeField.FinPowAddOneNamespace.inlAbbrevInlAbbrev - Arithmetic2.NSFactPrimeField.rel r 0 by rw [rel_zero_eq_inlAbbrev]; ring]
    exact (totalDegree_sub _ _).trans (max_le (hX _) (totalDegree_rel_mul_pow hr 0).1)
  · rw [show powerOfOneMul r = X Arithmetic2.NSFactPrimeField.FinPowAddOneNamespace.inlAbbrevFinPow - Arithmetic2.NSFactPrimeField.rel r 1 by rw [rel_eq2]; ring]
    exact (totalDegree_sub _ _).trans (max_le (hX _) (totalDegree_rel_mul_pow hr 1).1)

end Degrees

theorem eqGt_fbar_mem_wtLE (p : ℕ) [Fact p.Prime] (r m : ℕ) (hr : 2 ≤ r) (x : ℝ)
    (Q : Alg (Fbar p) (addOneAbbrev r m)) (hQ : Q ∈ wtLE p (addOneAbbrev r m) _ 1 x) :
    eqGtEqGenPtSub p (Fbar p) r m Q ∈ wtLE p (addOneAbbrev r m) _ 1 (6 * r ^ 4 * x) := by
  have h1 : (1 : ℤ) ≤ ((6 * r ^ 4 : ℕ) : ℤ) := by
    exact_mod_cast (show 1 ≤ 6 * r ^ 4 by have := Nat.one_le_pow 4 r (by omega); omega)
  have hz : ∀ l, NSAux32.LeCoeffMemMulPow (eq59 p (addOneAbbrev r m) (Fbar p) (m + 1) Finset.univ)
      ((6 * r ^ 4 : ℕ) : ℤ) m (eqGenPtSub p (Fbar p) r m l) := by
    intro l
    by_cases ha : l = Arithmetic2.NSFactPrimeField.FinPowAddOneNamespace.inlAbbrevInlAbbrev
    · subst ha; rw [eqGen_inlAbbrev_eq_relPt_zero]; exact leCoeff_addOne_add_one_univ_aeval_genPt _ (totalDegree_rel_mul_pow hr 0).1
    by_cases hb : l = Arithmetic2.NSFactPrimeField.FinPowAddOneNamespace.inlAbbrevFinPow
    · subst hb; rw [eqGen_inlAbbrev_eq_relPt]; exact leCoeff_addOne_add_one_univ_aeval_genPt _ (totalDegree_rel_mul_pow hr 1).1
    rw [(genPt_eq_genPt_addOne ha hb).2]
    exact leCoeff_addOne_add_one l |>.mono NSEq30.monotone17 h1
  have := NSEq30.mem_wtLE_dep_mul2 (fun _ => le_rfl) hz hQ
  rw [eqGt_eq_addOne_eqGen]
  convert this using 2
  push_cast; ring

theorem eqGt_fbar_mem_wtLE_addOne_one_add (p : ℕ) [Fact p.Prime] (r m : ℕ) (hr : 2 ≤ r) (x y : ℝ)
    (Q : Alg (Fbar p) (addOneAbbrev r m)) (hy : 0 ≤ y) (hx : Q ∈ wtLE p (addOneAbbrev r m) _ 1 x)
    (hQ : Q ∈ wtLE p (addOneAbbrev r m) _ (indWt {Arithmetic2.NSFactPrimeField.FinPowAddOneNamespace.inlAbbrevInlAbbrev, Arithmetic2.NSFactPrimeField.FinPowAddOneNamespace.inlAbbrevFinPow}) y) :
    eqGtEqGenPtAdd p (Fbar p) r m Q ∈ wtLE p (addOneAbbrev r m) _ 1 (x + 6 * r ^ 4 * y) ∧
      eqGtEqGenPtAdd p (Fbar p) r m Q ∈ wtLE p (addOneAbbrev r m) _ (indWt {Arithmetic2.NSFactPrimeField.FinPowAddOneNamespace.inlAbbrevInlAbbrev,
          Arithmetic2.NSFactPrimeField.FinPowAddOneNamespace.inlAbbrevFinPow}) y := by
  set K := Fbar p
  set T : Finset (Arithmetic2.NSFactPrimeField.FinPowAddOneNamespace r) := {Arithmetic2.NSFactPrimeField.FinPowAddOneNamespace.inlAbbrevInlAbbrev, Arithmetic2.NSFactPrimeField.FinPowAddOneNamespace.inlAbbrevFinPow}
  set U := genPt p (addOneAbbrev r m) K
  set z := genPtAevalGenPt p K r m
  obtain ⟨hA, hB⟩ := powerOf_totalDegree_le_mul hr
  rw [eqGt_eq_addOne_genPt]
  constructor
  ·
    set g : Arithmetic2.NSFactPrimeField.FinPowAddOneNamespace r → ℕ := fun l => if l ∈ T then 1 + 6 * r ^ 4 else 1
    have hz : ∀ l, NSAux32.LeCoeffMemMulPow (eq59 p (addOneAbbrev r m) K (m + 1) Finset.univ) (g l) m (z l) := by
      intro l
      have hU := leCoeff_addOne_add_one (p := p) (K := K) (m := m) l
      by_cases ha : l = Arithmetic2.NSFactPrimeField.FinPowAddOneNamespace.inlAbbrevInlAbbrev
      · subst ha
        simp only [g, z, genPtAevalGenPt, T, Finset.mem_insert_self, ↓reduceIte]
        push_cast
        exact (hU.mono NSEq30.monotone17 (by simp)).add
          ((leCoeff_addOne_add_one_univ_aeval_genPt _ hA).mono NSEq30.monotone17 (by simp))
      by_cases hb : l = Arithmetic2.NSFactPrimeField.FinPowAddOneNamespace.inlAbbrevFinPow
      · subst hb
        simp only [g, z, genPtAevalGenPt, T, ha, Finset.mem_insert, Finset.mem_singleton, or_true,
          ↓reduceIte]
        push_cast
        exact (hU.mono NSEq30.monotone17 (by simp)).add
          ((leCoeff_addOne_add_one_univ_aeval_genPt _ hB).mono NSEq30.monotone17 (by simp))
      simpa [g, z, T, ha, hb, (genPt_eq_genPt_addOne ha hb).1] using hU
    have hg : Q ∈ wtLE p (addOneAbbrev r m) K (fun l => (g l : ℝ)) (x + 6 * r ^ 4 * y) := by
      refine mem_wtLE_dep_iff.2 fun a ha => ?_
      have e : wdeg p (fun l => (g l : ℝ)) a = wdeg p 1 a + 6 * (r : ℝ) ^ 4 * wdeg p (indWt T) a := by
        rw [wdeg_eq_sum_pdeg_div, wdeg_eq_sum_pdeg_div, wdeg_eq_sum_pdeg_div, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun l _ => ?_
        by_cases hl : l ∈ T
        · simp [g, indWt, hl]; ring
        · simp [g, indWt, hl]
      rw [e]
      have := mem_wtLE_dep_iff.1 hx a ha
      have := mem_wtLE_dep_iff.1 hQ a ha
      have : (0 : ℝ) ≤ 6 * (r : ℝ) ^ 4 := by positivity
      nlinarith
    simpa [NSEq30.indWt_univ_finset_eq_one] using eq_addOne_mem_wtLE hz hg
  ·
    set U' : Arithmetic2.NSFactPrimeField.FinPowAddOneNamespace r → WittVector p (Alg K (addOneAbbrev r m)) :=
        fun s => if s ∈ T then 0 else U s
    have hU' : ∀ s, NSAux32.LeCoeffMemMulPow (eq59 p (addOneAbbrev r m) K (m + 1) T) 0 m (U' s) := by
      intro s
      by_cases hs : s ∈ T
      · simpa [U', hs] using NSAux32.LeCoeffMemMulPow.trivObj
      · simpa [U', hs] using leCoeff6 (p := p) (K := K) (m := m) T s
    have hc := aeval_powerOf_eq_aeval (f := U) (f' := U') fun s ha hb => by simp [U', T, ha, hb]
    have h0 : ∀ R : MvPolynomial (Arithmetic2.NSFactPrimeField.FinPowAddOneNamespace r) ℤ, aeval U R = aeval U' R →
        NSAux32.LeCoeffMemMulPow (eq59 p (addOneAbbrev r m) K (m + 1) T) 1 m (aeval U R) := by
      intro R hR
      rw [hR]
      exact (leCoeff_mul_aeval NSEq30.monotone17 le_rfl hU' R).mono NSEq30.monotone17 (by simp)
    set w : Arithmetic2.NSFactPrimeField.FinPowAddOneNamespace r → ℕ := fun l => if l ∈ T then 1 else 0
    have hz : ∀ l, NSAux32.LeCoeffMemMulPow (eq59 p (addOneAbbrev r m) K (m + 1) T) (w l) m (z l) := by
      intro l
      by_cases ha : l = Arithmetic2.NSFactPrimeField.FinPowAddOneNamespace.inlAbbrevInlAbbrev
      · subst ha
        simpa [w, z, genPtAevalGenPt, T] using
          (leCoeff6 (p := p) (K := K) (m := m) T Arithmetic2.NSFactPrimeField.FinPowAddOneNamespace.inlAbbrevInlAbbrev).add (h0 _ hc.1)
      by_cases hb : l = Arithmetic2.NSFactPrimeField.FinPowAddOneNamespace.inlAbbrevFinPow
      · subst hb
        simpa [w, z, genPtAevalGenPt, T, ha] using
          (leCoeff6 (p := p) (K := K) (m := m) T Arithmetic2.NSFactPrimeField.FinPowAddOneNamespace.inlAbbrevFinPow).add (h0 _ hc.2)
      simpa [w, z, (genPt_eq_genPt_addOne ha hb).1] using leCoeff6 (p := p) (K := K) (m := m) T l
    refine eq_addOne_mem_wtLE (g := w) hz ?_
    convert hQ using 2
    funext l
    simp only [w, indWt]
    split_ifs <;> simp

end ExplicitBounds2.NSAevalEqAeval
