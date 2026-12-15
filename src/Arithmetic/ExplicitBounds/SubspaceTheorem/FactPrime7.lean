import Arithmetic.ExplicitBounds.SubspaceTheorem.FactPrimeField
import Arithmetic.CoreLib.JetTheory.MemWtLEDepIff
import Arithmetic.CoreLib.JetTheory.TruncateDepMapDep
import Arithmetic.CoreLib.JetTheory.OneVariableImp
import Support.NSAux.Eq.TeichmullerMulCoeffEqPowMulCoeff

noncomputable section
namespace ExplicitBounds2.SubspaceTheorem2.NSLeCoeffEq
open Arithmetic2 Arithmetic2.Roth2 Arithmetic2.Roth2.Subspace2
open CoreLib CoreLib.JetTheory.Jet MvPolynomial Arithmetic2

section Sec49
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K]

private theorem leCoeff_map_ringHom {ι : Type} {dep : ι → ℕ} (Φ : NSAux32.RFiltration (Alg K dep))
    (hΦ : ∀ c : K, C c ∈ Φ.F 0) (m : ℕ)
    (c : WittVector p K) : NSAux32.LeCoeffMemMulPow Φ 0 m (WittVector.map (C : K →+* Alg K dep) c) := fun j _ => by
  rw [WittVector.map_coeff, zero_mul]
  exact hΦ _

variable {ι : Type} [Fintype ι] [DecidableEq ι]

private theorem leCoeff_eq_gt_add_one_add_one (m : ℕ) (l : ι) :
    NSAux32.LeCoeffMemMulPow (eq59 p (fun _ : ι => m + 1) K (m + 1) Finset.univ) 1 m
        (genPt p (fun _ : ι => m + 1) K l) :=
  (leCoeff_dep_mem_pow (p := p) (dep := fun _ : ι => m + 1) (K := K) Finset.univ l m).aux409 (by simp)

private theorem mem_wtLE_eq_gt_add_one2 {m : ℕ} {P : Alg K fun _ : ι => m + 1} {x : ℤ} {γ : ℝ}
    (hP : P ∈ (eq59 p (fun _ : ι => m + 1) K (m + 1) Finset.univ).F x)
    (hx : (x : ℝ) * p / (p : ℝ) ^ (m + 1) ≤ γ) :
    P ∈ wtLE p (fun _ : ι => m + 1) K 1 γ := by
  have h := NSEq30.mem_wtLE_dep_indWt_mul_div_pow (p := p) (fun _ => le_rfl) hP
  simp only [NSEq30.indWt_univ_finset_eq_one] at h
  exact mem_wtLE_dep_iff.2 fun a ha => (mem_wtLE_dep_iff.1 h a ha).trans hx

private theorem mem_eq_gt_add {m l : ℕ} {P : Alg K fun _ : ι => m + 1}
    (hP : P ∈ wtLE p (fun _ : ι => m + 1) K 1 ((p : ℝ) ^ (l + 1) / (p : ℝ) ^ (m + 1))) :
    P ∈ (eq59 p (fun _ : ι => m + 1) K (m + 1) Finset.univ).F (1 * (p : ℤ) ^ l) := by
  have hp : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
  refine NSAux32.mem_eqCarrier_iff_mem_support_weight_le.2 fun a ha => ?_
  rw [NSAux32.weight_eq_eq_weight, one_mul]
  have h1 := weight_oneMem_mul_eq (p := p) (dep := fun _ : ι => m + 1) (n := m + 1)
      (fun _ => le_rfl) Finset.univ a
  simp only [NSEq30.indWt_univ_finset_eq_one] at h1
  have h2 : wdeg p 1 a ≤ (p : ℝ) ^ (l + 1) / (p : ℝ) ^ (m + 1) := mem_wtLE_dep_iff.1 hP a ha
  have h4 : (Finsupp.weight (oneMemPow p (m + 1) Finset.univ) a : ℝ) * p ≤ (p : ℝ) ^ l * p := by
    rw [h1, ← pow_succ]
    calc wdeg p 1 a * (p : ℝ) ^ (m + 1) ≤ (p : ℝ) ^ (l + 1) / (p : ℝ) ^ (m + 1) * (p :
          ℝ) ^ (m + 1) :=
          mul_le_mul_of_nonneg_right h2 (by positivity)
      _ = (p : ℝ) ^ (l + 1) := div_mul_cancel₀ _ (by positivity)
  have h3 : (Finsupp.weight (oneMemPow p (m + 1) Finset.univ) a : ℝ) ≤ (p : ℝ) ^ l :=
      le_of_mul_le_mul_right h4 hp
  exact_mod_cast h3

private theorem eq_gt_add_one_mem_wtLE_eq {ι' : Type} [Fintype ι'] [DecidableEq ι'] {m : ℕ}
    (z : WittPt p ι (Alg K fun _ : ι' => m + 1)) (c : ℕ)
    (hz : ∀ l, NSAux32.LeCoeffMemMulPow (eq59 p (fun _ : ι' => m + 1) K (m + 1) Finset.univ) (c : ℤ) m (z l))
    {Q : Alg K fun _ : ι => m + 1} {γ : ℝ} (hQ : Q ∈ wtLE p (fun _ : ι => m + 1) K 1 γ) :
    ev K (fun _ : ι => m + 1) z Q ∈ wtLE p (fun _ : ι' => m + 1) K 1 (c * γ) := by
  have hp : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
  have hmem : ev K (fun _ : ι => m + 1) z Q ∈
      (eq59 p (fun _ : ι' => m + 1) K (m + 1) Finset.univ).F ((c : ℤ) * ⌊γ * (p : ℝ) ^ m⌋) := by
    show aeval (fun v : VarT (fun _ : ι => m + 1) => (z v.1.1).coeff v.1.2) Q ∈ _
    refine NSAux32.RFiltration.aeval_mem3 _ NSEq30.monotone17 (fun c' => NSEq30.algebraMap_alg_dep_mem c')
      (fun v : VarT (fun _ : ι => m + 1) => (c : ℤ) * (oneMemPow p (m + 1) Finset.univ v : ℤ)) _ _ Q
      (fun v _ => ?_) (fun a ha => ?_)
    · have h := hz v.1.1 v.1.2 (Nat.le_of_lt_succ v.2)
      have hw : (oneMemPow p (m + 1) Finset.univ v : ℤ) = (p : ℤ) ^ v.1.2 := by simp [oneMemPow]
      rw [hw]
      exact h
    · have h1 := weight_oneMem_mul_eq (p := p) (dep := fun _ : ι => m + 1) (n := m + 1)
          (fun _ => le_rfl) Finset.univ a
      simp only [NSEq30.indWt_univ_finset_eq_one] at h1
      have h2 : wdeg p 1 a ≤ γ := mem_wtLE_dep_iff.1 hQ a ha
      have h3 : (Finsupp.weight (oneMemPow p (m + 1) Finset.univ) a : ℝ) ≤ γ * (p : ℝ) ^ m := by
        have h4 : (Finsupp.weight (oneMemPow p (m + 1) Finset.univ) a : ℝ) * p ≤ γ * (p : ℝ) ^ m * p := by
          rw [h1, mul_assoc, ← pow_succ]
          exact mul_le_mul_of_nonneg_right h2 (by positivity)
        exact le_of_mul_le_mul_right h4 hp
      have h5 : (Finsupp.weight (oneMemPow p (m + 1) Finset.univ) a : ℤ) ≤ ⌊γ * (p : ℝ) ^ m⌋ :=
        Int.le_floor.2 (by exact_mod_cast h3)
      have h8 : Finsupp.weight (fun v : VarT (fun _ : ι => m + 1) =>
          (c : ℤ) * (oneMemPow p (m + 1) Finset.univ v : ℤ)) a =
          (c : ℤ) * (Finsupp.weight (oneMemPow p (m + 1) Finset.univ) a : ℤ) := by
        simp [Finsupp.weight_apply, Finsupp.sum, Finset.mul_sum, Nat.cast_sum, mul_left_comm]
      rw [h8]
      exact mul_le_mul_of_nonneg_left h5 (by positivity)
  refine mem_wtLE_eq_gt_add_one2 hmem ?_
  have hf := Int.floor_le (γ * (p : ℝ) ^ m)
  push_cast
  calc (c : ℝ) * ⌊γ * (p : ℝ) ^ m⌋ * p / (p : ℝ) ^ (m + 1) ≤
        c * (γ * (p : ℝ) ^ m) * p / (p : ℝ) ^ (m + 1) := by
        gcongr
    _ = c * γ := by field_simp; ring

private theorem monomial_mem_wtLE_one {κ : Type} {dep : κ → ℕ} (b : Mon dep) (x : K) :
    monomial b x ∈ wtLE p dep K 1 (wdeg p 1 b) :=
  mem_wtLE_dep_iff.2 fun a ha => by rw [Finset.mem_singleton.1 (support_monomial_subset ha)]

omit [Fintype ι] [DecidableEq ι] in
private theorem prod_mem_pow_mem_wtLE_one {m : ℕ} {κ : Type} (s : Finset κ) (f : κ → Alg K fun _ : ι => m + 1)
    (e : κ → ℕ)
    (g : κ → ℝ) (hf : ∀ k ∈ s, f k ^ e k ∈ wtLE p (fun _ : ι => m + 1) K 1 (g k)) :
    ∏ k ∈ s, f k ^ e k ∈ wtLE p (fun _ : ι => m + 1) K 1 (∑ k ∈ s, g k) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty, Finset.sum_empty]
    refine mem_wtLE_dep_iff.2 fun a ha => ?_
    have ha' : a ∈ (monomial (0 : Mon fun _ : ι => m + 1) (1 : K)).support := ha
    rw [Finset.mem_singleton.1 (support_monomial_subset ha')]
    exact le_of_eq (map_zero _)
  | insert k s hk ih =>
    rw [Finset.prod_insert hk, Finset.sum_insert hk]
    exact mul_mem_wtLE_dep_add (hf k (Finset.mem_insert_self k s))
        (ih fun l hl => hf l (Finset.mem_insert_of_mem hl))
end Sec49

section Struct7
variable (p : ℕ) [Fact p.Prime] {K : Type} [Field K] {ι : Type} [Fintype ι] [DecidableEq ι]

private def zeroOmit (m : ℕ) (l : ι) : VarT fun _ : ι => m + 1 := ⟨(l, 0), Nat.succ_pos m⟩

omit [Fintype ι] [DecidableEq ι] in
private theorem genPt_eq_gt_add2 (m : ℕ) (l : ι) (e : ℕ) :
    (genPt p (fun _ : ι => m + 1) K l).coeff 0 ^ e ∈
      wtLE p (fun _ : ι => m + 1) K 1 ((e : ℝ) * p / (p : ℝ) ^ (m + 1)) := by
  rw [show (genPt p (fun _ : ι => m + 1) K l).coeff 0 =
      X (zeroOmit m l) by simp [genPt, zeroOmit], X_pow_eq_monomial]
  refine mem_wtLE_dep_iff.2 fun a ha => ?_
  rw [Finset.mem_singleton.1 (support_monomial_subset ha), wdeg, Finsupp.weight_single, nsmul_eq_mul]
  exact le_of_eq
      (by simp only [varWt, zeroOmit, Pi.one_apply, one_mul, zero_add, pow_one, mul_div_assoc])

private theorem leCoeff_eq_gt_add2 (r m : ℕ) (l : ι) :
    NSAux32.LeCoeffMemMulPow (eq59 p (fun _ : ι => m + 1) K (m + 1) Finset.univ) (m : ℤ) m
      (sumMemRange3 p r m (genPt p (fun _ : ι => m + 1) K l)) := by
  have hU := leCoeff_eq_gt_add_one_add_one (p := p) (K := K) m l
  have ht : NSAux32.LeCoeffMemMulPow (eq59 p (fun _ : ι => m + 1) K (m + 1) Finset.univ) 1 m
      (WittVector.teichmuller p ((genPt p (fun _ : ι => m + 1) K l).coeff 0)) :=
    NSAux32.LeCoeffMemMulPow.leCoeff_teichmuller (by simpa using hU 0 (Nat.zero_le m))
  have hs : NSAux32.LeCoeffMemMulPow (eq59 p (fun _ : ι => m + 1) K (m + 1) Finset.univ) 1 m
      (genPt p (fun _ : ι => m + 1) K l - WittVector.teichmuller p
          ((genPt p (fun _ : ι => m + 1) K l).coeff 0)) := by
    rw [sub_eq_add_neg]
    exact hU.add ht.sub6
  refine NSAux32.LeCoeffMemMulPow.aux16 fun i hi => ?_
  have hi' : i ≤ m := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
  have hC : NSAux32.LeCoeffMemMulPow (eq59 p (fun _ : ι => m + 1) K (m + 1) Finset.univ) 0 m
      ((r.choose i : ℕ) : WittVector p (Alg K fun _ : ι => m + 1)) := by
    rw [← map_natCast (WittVector.map (C : K →+* Alg K fun _ : ι => m + 1))]
    exact leCoeff_map_ringHom _ (fun c => NSAux32.mem_eqCarrier_zero3 _ c) m _
  exact ((hC.mul (ht.pow (m - i))).mul (hs.pow i)).aux409 (by rw [Nat.cast_sub hi']; ring)

private theorem genPt_eq_gt_add_one_pow_mul [CharP K p] (hS : FactPrimeCommRing) {m r : ℕ} (h6 : m ≤ r) (l : ι)
    (W : WittVector p (Alg K fun _ : ι => m + 1)) {j : ℕ} (hj : j ≤ m) :
    (genPt p (fun _ : ι => m + 1) K l ^ r * W).coeff j =
      (genPt p (fun _ : ι => m + 1) K l).coeff 0 ^ ((r - m) * p ^ j) *
        (sumMemRange3 p r m (genPt p (fun _ : ι => m + 1) K l) * W).coeff j := by
  have h := hS p (Alg K fun _ : ι => m + 1) r m h6 (genPt p (fun _ : ι => m + 1) K l)
  have ht := NSAux32.truncate_eq_truncate_iff_lt_coeff_eq.2 h
  have ht' : WittVector.truncate (m + 1) (genPt p (fun _ : ι => m + 1) K l ^ r * W) =
      WittVector.truncate (m + 1) (WittVector.teichmuller p
          ((genPt p (fun _ : ι => m + 1) K l).coeff 0 ^ (r - m)) *
        (sumMemRange3 p r m (genPt p (fun _ : ι => m + 1) K l) * W)) := by
    rw [map_pow (WittVector.teichmuller p), ← mul_assoc, map_mul, map_mul, ht]
  rw [NSAux32.truncate_eq_truncate_iff_lt_coeff_eq.1 ht' j hj, NSAux32.teichmuller_mul_coeff_eq_pow_mul_coeff, ← pow_mul]

private theorem fin_eq_gt_add_one_eq_gt [CharP K p] (hS : FactPrimeCommRing) {N m r : ℕ} (h6 : m ≤ r)
    (u : Fin N → ι)
    (W : WittPt p (Fin N) (Alg K fun _ : ι => m + 1)) (a : Mon fun _ : Fin N => m + 1) :
    ev K (fun _ : Fin N => m + 1) (fun k => genPt p (fun _ : ι => m + 1) K (u k) ^ r * W k)
        (monomial a 1) =
      (∏ k, (genPt p (fun _ : ι => m + 1) K (u k)).coeff 0 ^ ((r - m) * pdeg p a k)) *
        ev K (fun _ : Fin N => m + 1)
          (fun k => sumMemRange3 p r m (genPt p (fun _ : ι => m + 1) K (u k)) * W k)
              (monomial a 1) := by
  induction a using Finsupp.induction_linear with
  | zero =>
    rw [← C_apply, C_1, map_one, map_one, mul_one]
    refine (Finset.prod_eq_one fun k _ => ?_).symm
    rw [show pdeg p (0 : Mon fun _ : Fin N => m + 1) k = 0 from map_zero _, mul_zero, pow_zero]
  | add a b ha hb =>
    have hm : (monomial (a + b) (1 : K) : Alg K fun _ : Fin N => m + 1) =
        monomial a 1 * monomial b 1 := by
      rw [monomial_mul, one_mul]
    have h8 : ∀ k, pdeg p (a + b) k = pdeg p a k + pdeg p b k := fun k => map_add _ _ _
    have x2 : ∏ k, (genPt p (fun _ : ι => m + 1) K (u k)).coeff 0 ^ ((r - m) * pdeg p (a + b) k) =
        (∏ k, (genPt p (fun _ : ι => m + 1) K (u k)).coeff 0 ^ ((r - m) * pdeg p a k)) *
          ∏ k, (genPt p (fun _ : ι => m + 1) K (u k)).coeff 0 ^ ((r - m) * pdeg p b k) := by
      rw [← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun k _ => by rw [h8 k, mul_add, pow_add]
    rw [hm, map_mul, map_mul, ha, hb, x2]
    ring
  | single v e =>
    have h8 : ∀ k, pdeg p (Finsupp.single v e) k = if v.1.1 = k then e * p ^ v.1.2 else 0 :=
        fun k => by
      rw [pdeg, Finsupp.weight_single, smul_eq_mul, mul_ite, mul_zero]
    rw [← X_pow_eq_monomial, map_pow, map_pow, eq_one_coeff_one, eq_one_coeff_one]
    try beta_reduce
    rw [genPt_eq_gt_add_one_pow_mul p hS h6 (u v.1.1) (W v.1.1) (Nat.le_of_lt_succ v.2),
      Finset.prod_eq_single v.1.1 (fun k _ hk => by
          rw [h8, if_neg (Ne.symm hk), mul_zero, pow_zero])
        (fun h => absurd (Finset.mem_univ _) h), h8, if_pos rfl, mul_pow, ← pow_mul,
      mul_assoc, mul_comm (p ^ v.1.2) e]

private theorem pow_mul_le_pdeg {N m c : ℕ} {Q : Alg K fun _ : Fin N => m + 1} (k : Fin N)
    (hQ : Q ∈ wtGE p (fun _ : Fin N => m + 1) K (indWt {k}) c) {a : Mon fun _ : Fin N => m + 1}
    (ha : a ∈ Q.support) :
    p ^ m * c ≤ pdeg p a k := by
  have hp : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
  have h := mem_wtGE_dep_iff.1 hQ a ha
  rw [wdeg_eq_sum_pdeg_div, Finset.sum_eq_single k (fun l _ hl => by simp [indWt, hl])
    (fun h => absurd (Finset.mem_univ k) h)] at h
  simp only [indWt, Finset.mem_singleton_self, ↓reduceIte, one_mul] at h
  have h2 : (c : ℝ) * (p : ℝ) ^ (m + 1) ≤ pdeg p a k * p := (le_div_iff₀ (by positivity)).1 h
  have h3 : (c : ℝ) * (p : ℝ) ^ m ≤ pdeg p a k :=
    le_of_mul_le_mul_right (by rw [mul_assoc, ← pow_succ]; exact h2) hp
  have h4 : ((p ^ m * c : ℕ) : ℝ) ≤ pdeg p a k := by push_cast; linarith
  exact_mod_cast h4
end Struct7

theorem factPrime125 : FactPrimeImpFactPrimeDefLeImp := by
  unfold FactPrimeImpFactPrimeDefLeImp FactPrimeField13
  intro hS p _ K _ _ ι _ _ N m r c u W Q γ h6 hW x2 x3
  have hp : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
  have h8 : ∀ k, NSAux32.LeCoeffMemMulPow (eq59 p (fun _ : ι => m + 1) K (m + 1) Finset.univ)
      ((m + 1 : ℕ) : ℤ) m
      (sumMemRange3 p r m (genPt p (fun _ : ι => m + 1) K (u k)) * W k) := fun k =>
    ((leCoeff_eq_gt_add2 p r m (u k)).mul (fun l hl =>
        mem_eq_gt_add (hW k l (Nat.lt_succ_of_le hl)))).aux409
      (by push_cast; ring)
  refine ⟨∑ a ∈ Q.support, Q.coeff a • ((∏ k, (genPt p (fun _ : ι => m + 1) K (u k)).coeff 0 ^
      ((r - m) * (pdeg p a k - p ^ m * c))) * ev K (fun _ : Fin N => m + 1)
        (fun k => sumMemRange3 p r m (genPt p (fun _ : ι => m + 1) K (u k)) * W k)
            (monomial a 1)), ?_, ?_⟩
  · refine Submodule.sum_mem _ fun a ha => Submodule.smul_mem _ _ ?_
    have h9 : wdeg p 1 a ≤ γ := mem_wtLE_dep_iff.1 x2 a ha
    have h10 : 0 ≤ wdeg p 1 a := zero_le36 (fun _ => zero_le_one) a
    have hmem := mul_mem_wtLE_dep_add
      (prod_mem_pow_mem_wtLE_one Finset.univ (fun k => (genPt p (fun _ : ι => m + 1) K (u k)).coeff 0)
        (fun k => (r - m) * (pdeg p a k - p ^ m * c))
        (fun k => (((r - m) * (pdeg p a k - p ^ m * c) : ℕ) : ℝ) * p / (p : ℝ) ^ (m + 1))
        (fun k _ => genPt_eq_gt_add2 p m (u k) _))
      (eq_gt_add_one_mem_wtLE_eq _ (m + 1) h8 (monomial_mem_wtLE_one (p := p) a (1 : K)))
    have hsum : ∑ k, (((r - m) * (pdeg p a k - p ^ m * c) : ℕ) : ℝ) * p / (p : ℝ) ^ (m + 1) ≤
        ((r - m : ℕ) : ℝ) * wdeg p 1 a := by
      rw [wdeg_eq_sum_pdeg_div]
      simp only [Pi.one_apply, one_mul]
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun k _ => ?_
      have h1 : (((r - m) * (pdeg p a k - p ^ m * c) : ℕ) : ℝ) ≤ ((r - m : ℕ) : ℝ) * pdeg p a k := by
        exact_mod_cast Nat.mul_le_mul_left (r - m) (Nat.sub_le _ _)
      calc (((r - m) * (pdeg p a k - p ^ m * c) : ℕ) : ℝ) * p / (p : ℝ) ^ (m + 1)
          ≤ ((r - m : ℕ) : ℝ) * pdeg p a k * p / (p : ℝ) ^ (m + 1) :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right h1 hp.le) (by positivity)
        _ = ((r - m : ℕ) : ℝ) * ((pdeg p a k : ℝ) * p / (p : ℝ) ^ (m + 1)) := by ring
    have hr : ((r - m : ℕ) : ℝ) = r - m := Nat.cast_sub h6
    have h5 : ((r : ℝ) + 1) * wdeg p 1 a ≤ ((r : ℝ) + 1) * γ :=
        mul_le_mul_of_nonneg_left h9 (by positivity)
    refine mem_wtLE_dep_iff.2 fun b hb => (mem_wtLE_dep_iff.1 hmem b hb).trans ?_
    rw [hr] at hsum
    have hm1 : ((m + 1 : ℕ) : ℝ) = m + 1 := by push_cast; ring
    rw [hm1]
    nlinarith [hsum, h5, h10]
  · have hmono : ∀ a : Mon fun _ : Fin N => m + 1,
        (monomial a (Q.coeff a) : Alg K fun _ : Fin N => m + 1) =
        Q.coeff a • monomial a 1 := fun a => by rw [smul_monomial, smul_eq_mul, mul_one]
    conv_lhs => rw [Q.as_sum, map_sum]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a ha => ?_
    rw [hmono, map_smul, mul_smul_comm, fin_eq_gt_add_one_eq_gt p hS h6 u W a, ← mul_assoc,
        ← Finset.prod_mul_distrib]
    congr 2
    refine Finset.prod_congr rfl fun k _ => ?_
    rw [show inclOf p (fun _ : ι => m + 1) K (X (u k)) =
        (genPt p (fun _ : ι => m + 1) K (u k)).coeff 0 ^ p ^ m from by
      rw [inclOf, aeval_X, Nat.add_sub_cancel], ← pow_mul, ← pow_add]
    congr 1
    have hle := Nat.mul_le_mul_left (r - m) (pow_mul_le_pdeg p k (x3 k) ha)
    rw [mul_tsub, show p ^ m * ((r - m) * c) = (r - m) * (p ^ m * c) by ring, Nat.add_sub_of_le hle]

end ExplicitBounds2.SubspaceTheorem2.NSLeCoeffEq
