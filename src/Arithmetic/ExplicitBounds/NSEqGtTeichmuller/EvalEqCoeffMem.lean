import Arithmetic.ExplicitBounds.NSEqGtTeichmuller.ElimZeroEqGt
import Arithmetic.ExplicitBounds.NSEqGtTeichmuller.EqEqEqGtWtGEMul

open scoped BigOperators
noncomputable section

namespace ExplicitBounds2.NSEqGtTeichmuller

open CoreLib CoreLib.JetTheory.Jet MvPolynomial

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p] {n : ℕ}

section Sec33

omit [CharP K p] in
private theorem mul_pow_mul_div (hn : 1 ≤ n) (γ : ℝ) (x : ℤ) (i : ℕ) :
    ((x * (p : ℤ) ^ i : ℤ) : ℝ) * (γ / (p : ℝ) ^ (n - 1)) =
      x * γ * ((p : ℝ) ^ (i + 1) / (p : ℝ) ^ n) := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [Nat.add_sub_cancel]
  push_cast
  field_simp
  ring

omit [CharP K p] in
private theorem leCoeff_eqWt_div_pow {ι : Type} {ω : ι → ℝ} {γ : ℝ}
    {D : WittVector p (NSEq.AlgEqGt K n ι)} (hn : 1 ≤ n)
    (hD : ∀ j < n, D.coeff j ∈ wtLE p _ K ω (γ * ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ n))) :
    NSAux32.LeCoeffMemMulPow (eqWtLEMul p K n ω (γ / (p : ℝ) ^ (n - 1))) ((n : ℤ) - 1) (n - 1)
      (sumMemRangeSubOne n D) := by
  refine leCoeff_sub_one_sumMem n fun i hi => ?_
  rw [mem_eqWt_iff_mem_wtLE_mul, mul_pow_mul_div hn, Int.cast_one, one_mul]
  exact hD i (by omega)

omit [CharP K p] in
private theorem mem_wtLE_sub_one {ι : Type} {ω : ι → ℝ} {γ : ℝ}
    {A : NSEq.AlgEqGt K n ι} {j : ℕ} (hj : j < n)
    (h : A ∈ (eqWtLEMul p K n ω (γ / (p : ℝ) ^ (n - 1))).F (((n : ℤ) - 1) * (p : ℤ) ^ j)) :
    A ∈ wtLE p _ K ω (((n : ℝ) - 1) * γ * ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ n)) := by
  rwa [mem_eqWt_iff_mem_wtLE_mul, mul_pow_mul_div (by omega), Int.cast_sub, Int.cast_natCast,
    Int.cast_one] at h

omit [CharP K p] in
theorem sumMem_coeff_mem_wtLE {ι : Type} {ω : ι → ℝ} {γ : ℝ}
    {D : WittVector p (NSEq.AlgEqGt K n ι)}
    (hD : ∀ j < n, D.coeff j ∈ wtLE p _ K ω (γ * ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ n)))
    {j : ℕ} (hj : j < n) :
    (sumMemRangeSubOne n D).coeff j ∈
      wtLE p _ K ω (((n : ℝ) - 1) * γ * ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ n)) :=
  mem_wtLE_sub_one hj
    (leCoeff_eqWt_div_pow (by omega) hD j (by omega))

omit [CharP K p] in
theorem sub_sumMem_coeff_mem {ι : Type} {ω : ι → ℝ} {γ : ℝ}
    {D : WittVector p (NSEq.AlgEqGt K n ι)}
    (hD : ∀ j < n, D.coeff j ∈ wtLE p _ K ω (γ * ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ n)))
    {j : ℕ} (hj : j < n) :
    (-sumMemRangeSubOne n D).coeff j ∈
      wtLE p _ K ω (((n : ℝ) - 1) * γ * ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ n)) :=
  mem_wtLE_sub_one hj
    ((leCoeff_eqWt_div_pow (by omega) hD).sub6 j (by omega))

end Sec33

section Relations

omit [CharP K p] in
private theorem leCoeff_eqWt_mul_div {ι : Type} {τ : ι → ℝ} {t₀ : ℝ} (hτ : ∀ l, τ l ≤ t₀)
    (l : ι) {m : ℕ} (hm : m < n) :
    NSAux32.LeCoeffMemMulPow (eqWtLEMul p K n τ (t₀ * p / (p : ℝ) ^ n)) 1 m
      (genPt p (fun _ : ι => n) K l) := by
  intro j hj
  have hjn : j < n := hj.trans_lt hm
  let v : VarT fun _ : ι => n := ⟨(l, j), hjn⟩
  have hX : (genPt p (fun _ : ι => n) K l).coeff j = X v := NSEq13.genPt_one_coeff_one_eq v
  rw [mem_eqWt_iff_mem_wtLE_mul, hX]
  refine mem_wtLE_dep_iff.2 fun a ha => ?_
  rw [support_X, Finset.mem_singleton] at ha
  subst ha
  rw [wdeg, Finsupp.weight_single, one_smul]
  calc τ l * ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ n) ≤ t₀ * ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ n) :=
        mul_le_mul_of_nonneg_right (hτ l) (by positivity)
    _ = ((1 * (p : ℤ) ^ j : ℤ) : ℝ) * (t₀ * p / (p : ℝ) ^ n) := by
        push_cast
        ring

omit [CharP K p] in
private theorem algebraMap_algEq_mem_eqWt {ι : Type} (τ : ι → ℝ) (u : ℝ) (r : K) :
    algebraMap K (NSEq.AlgEqGt K n ι) r ∈ (eqWtLEMul p K n τ u).F 0 := by
  rw [mem_eqWt_iff_mem_wtLE_mul, Int.cast_zero, zero_mul, MvPolynomial.algebraMap_eq]
  exact alg_dep_mem_wtLE_dep r le_rfl

omit [CharP K p] in
private theorem leCoeff_eval₂HomMapAlgebraMap {σ S : Type} [CommRing S] [Algebra K S] {Φ : NSAux32.RFiltration S}
    (hΦ : Monotone Φ.F) (hK : ∀ r : K, algebraMap K S r ∈ Φ.F 0) {m : ℕ}
    {x : σ → WittVector p S} (hx : ∀ i, NSAux32.LeCoeffMemMulPow Φ 1 m (x i))
    {P : MvPolynomial σ (WittVector p K)} {e : ℕ} (hP : P.totalDegree ≤ e) :
    NSAux32.LeCoeffMemMulPow Φ e m (NSEq.eval₂HomMapAlgebraMap p K x P) := by
  rw [NSEq.eval₂HomMapAlgebraMap, coe_eval₂Hom, eval₂_eq]
  refine NSAux32.LeCoeffMemMulPow.aux16 fun a ha => ?_
  refine ((NSAux32.LeCoeffMemMulPow.fn274 hK (P.coeff a)).mul (leCoeff_prod_pow _ x a fun i _ => hx i)).mono hΦ ?_
  rw [zero_add, mul_one, Nat.cast_le]
  exact (le_totalDegree ha).trans hP

omit [Fact p.Prime] [CharP K p] in
private theorem mem_wtLE_mul_pow {ι : Type} {τ : ι → ℝ} {t₀ y : ℝ} {x : ℤ}
    (hx : (x : ℝ) = y) {j : ℕ} {A : NSEq.AlgEqGt K n ι}
    (h : A ∈ (eqWtLEMul p K n τ (t₀ * p / (p : ℝ) ^ n)).F (x * (p : ℤ) ^ j)) :
    A ∈ wtLE p _ K τ (t₀ * y * ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ n)) := by
  subst hx
  rw [mem_eqWt_iff_mem_wtLE_mul] at h
  convert h using 2
  push_cast
  ring

variable {α β : Type}

omit [CharP K p] in
theorem eval₂HomMapAlgebraMapEqGt_eq_coeff_mem (den : MvPolynomial α (WittVector p K)) {c : ℕ}
    {τ : α ⊕ β → ℝ} {t₀ : ℝ} (hden : den.totalDegree ≤ c) (ht₀ : 0 ≤ t₀)
    (hτ : ∀ l, 0 ≤ τ l ∧ τ l ≤ t₀) {j : ℕ} (hj : j < n) :
    (eval₂HomMapAlgebraMapEqGt2 p K n (β := β) den).coeff j ∈
      wtLE p _ K τ (t₀ * c * ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ n)) :=
  mem_wtLE_mul_pow (Int.cast_natCast c)
    (leCoeff_eval₂HomMapAlgebraMap (monotone_eqWt τ (by positivity)) (algebraMap_algEq_mem_eqWt τ _)
      (fun a => leCoeff_eqWt_mul_div (fun l => (hτ l).2) (.inl a) hj) hden j le_rfl)

omit [CharP K p] in
theorem eval₂HomMapAlgebraMapEqGtGenPtInl_coeff_mem (den : MvPolynomial α (WittVector p K))
    (num : β → MvPolynomial α (WittVector p K)) {c : ℕ} {τ : α ⊕ β → ℝ} {t₀ : ℝ}
    (hden : den.totalDegree ≤ c) (hnum : ∀ l, (num l).totalDegree ≤ c) (ht₀ : 0 ≤ t₀)
    (hτ : ∀ l, 0 ≤ τ l ∧ τ l ≤ t₀) (l : β) {j : ℕ} (hj : j < n) :
    (NSEq.eval₂HomMapAlgebraMapEqGtGenPtInl p K n den num l).coeff j ∈
      wtLE p _ K τ (t₀ * (c + 1) * ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ n)) := by
  have hΦ : Monotone (eqWtLEMul p K n τ (t₀ * p / (p : ℝ) ^ n)).F :=
    monotone_eqWt τ (by positivity)
  have huni : ∀ l, NSAux32.LeCoeffMemMulPow (eqWtLEMul p K n τ (t₀ * p / (p : ℝ) ^ n)) 1 j
      (genPt p (fun _ : α ⊕ β => n) K l) := fun l =>
    leCoeff_eqWt_mul_div (fun l => (hτ l).2) l hj
  have hK := algebraMap_algEq_mem_eqWt (p := p) (K := K) (n := n) τ (t₀ * p / (p : ℝ) ^ n)
  have h6 := leCoeff_eval₂HomMapAlgebraMap hΦ hK (fun a => huni (.inl a)) hden
  have x2 := leCoeff_eval₂HomMapAlgebraMap hΦ hK (fun a => huni (.inl a)) (hnum l)
  have hrel : NSAux32.LeCoeffMemMulPow (eqWtLEMul p K n τ (t₀ * p / (p : ℝ) ^ n)) ((c : ℤ) + 1) j
      (NSEq.eval₂HomMapAlgebraMapEqGtGenPtInl p K n den num l) := by
    simp only [NSEq.eval₂HomMapAlgebraMapEqGtGenPtInl, sub_eq_add_neg]
    exact (h6.mul (huni (.inr l))).add (x2.sub6.mono hΦ (by omega))
  exact mem_wtLE_mul_pow (by norm_num) (hrel j le_rfl)

end Relations

end ExplicitBounds2.NSEqGtTeichmuller
