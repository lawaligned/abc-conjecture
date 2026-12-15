import Arithmetic.ExplicitBounds.NSEqGtTeichmuller.ElimZeroEqGt
import Arithmetic.CoreLib.JetTheory.TruncateDepMapDep
import Arithmetic.CoreLib.JetTheory.TheoremVarTDep
import Support.NSAux.NSAddOnePow.VerschiebungEqPow

open scoped BigOperators
noncomputable section

namespace ExplicitBounds2.NSEqGtTeichmuller

open CoreLib CoreLib.JetTheory.Jet MvPolynomial

section Grading

variable (p : ℕ) (K : Type) [Field K]

private def one4 {ι : Type} (dep : ι → ℕ) (v : VarT dep) : ℤ := (p : ℤ) ^ v.1.2

private def eqWeightedHomogeneousSubmoduleOne {ι : Type} (dep : ι → ℕ) : NSAux32.RFiltration (Alg K dep) where
  F γ := (weightedHomogeneousSubmodule K (one4 p dep) γ).toAddSubgroup
  one := isWeightedHomogeneous_one K _
  mul ha hb := IsWeightedHomogeneous.mul ha hb

private theorem weight_one_eq_pow {ι : Type} {dep : ι → ℕ} (a : Mon dep) :
    Finsupp.weight (one4 p dep) a = (pow4 p a : ℤ) := by
  simp [pow4, Finsupp.weight_apply, Finsupp.sum, one4]

private theorem leCoeff4 {ι : Type} (dep : ι → ℕ) (l : ι) (m : ℕ) :
    NSAux32.LeCoeffMemMulPow (eqWeightedHomogeneousSubmoduleOne p K dep) 1 m (genPt p dep K l) := fun j _ => by
  by_cases h : j < dep l
  · rw [NSEq13.genPt_dep_coeff_eq h, one_mul]
    exact isWeightedHomogeneous_X K _ _
  · have h0 : (genPt p dep K l).coeff j = 0 := by simp [genPt, WittVector.coeff_mk, h]
    rw [h0]; exact zero_mem _

end Grading

section Sec28

variable {S : Type} [CommRing S]

private theorem pow_mem_mul2 (Φ : NSAux32.RFiltration S) {x : S} {γ : ℤ} (hx : x ∈ Φ.F γ) (e : ℕ) :
    x ^ e ∈ Φ.F (e * γ) := by
  induction e with
  | zero => simpa using Φ.one
  | succ e ih => simpa [pow_succ, add_mul] using Φ.mul ih hx

private theorem prod_mem_pow_mem_sum_mem_mul (Φ : NSAux32.RFiltration S) {σ : Type*} (s : Finset σ) (f : σ → S)
    (e : σ → ℕ) (γ : σ → ℤ) (h : ∀ i ∈ s, f i ∈ Φ.F (γ i)) :
    ∏ i ∈ s, f i ^ e i ∈ Φ.F (∑ i ∈ s, (e i : ℤ) * γ i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Φ.one
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    exact Φ.mul (pow_mem_mul2 Φ (h i (Finset.mem_insert_self _ _)) _)
      (ih fun l hl => h l (Finset.mem_insert_of_mem hl))

end Sec28

section Sec90

variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K]

omit [Fact p.Prime] in
private theorem monomial_mem_mul {κ : Type} {dep : κ → ℕ} {S : Type} [CommRing S] [Algebra K S]
    (Φ : NSAux32.RFiltration S) {γ : ℤ} (z : WittPt p κ S) (hz : ∀ l j, (z l).coeff j ∈ Φ.F (γ * (p : ℤ) ^ j))
    (a : Mon dep) : ev K dep z (monomial a 1) ∈ Φ.F (γ * pow4 p a) := by
  have e : γ * (pow4 p a : ℤ) = ∑ v ∈ a.support, (a v : ℤ) * (γ * (p : ℤ) ^ v.1.2) := by
    simp only [pow4, Finsupp.weight_apply, Finsupp.sum, Nat.cast_sum, Finset.mul_sum,
      smul_eq_mul, Nat.cast_mul, Nat.cast_pow]
    exact Finset.sum_congr rfl fun v _ => by ring
  rw [e]
  change aeval (fun v : VarT dep => (z v.1.1).coeff v.1.2) (monomial a 1) ∈ _
  rw [aeval_monomial, map_one, one_mul]
  exact prod_mem_pow_mem_sum_mem_mul Φ a.support _ a _ fun v _ => hz _ _

private theorem eq_gt_teichmuller_mul_monomial_one_eq {ι : Type} {dep : ι → ℕ} {S : Type} [CommRing S]
    [Algebra K S] (c : S) (y : WittPt p ι S) (a : Mon dep) :
    ev K dep (fun l => WittVector.teichmuller p c * y l) (monomial a 1) =
      c ^ pow4 p a * ev K dep y (monomial a 1) := by
  simp only [ev, aeval_monomial, map_one, one_mul, NSAux32.teichmuller_mul_coeff_eq_pow_mul_coeff, mul_pow, Finsupp.prod,
    Finset.prod_mul_distrib]
  congr 1
  rw [pow4, Finsupp.weight_apply, Finsupp.sum, ← Finset.prod_pow_eq_pow_sum]
  exact Finset.prod_congr rfl fun v _ => by rw [← pow_mul, smul_eq_mul, mul_comm]

variable {n : ℕ}

private theorem mem_wtEq_one_mul {ι : Type} {P : NSEq.AlgEqGt K n ι} {W : ℕ}
    (hP : P ∈ (eqWeightedHomogeneousSubmoduleOne p K fun _ : ι => n).F (W : ℤ)) :
    P ∈ wtEq p _ K 1 ((W : ℝ) * ((p : ℝ) / (p : ℝ) ^ n)) := by
  change P ∈ restrictSupport K _
  rw [mem_restrictSupport_iff]
  intro a ha
  have hw : Finsupp.weight (one4 p _) a = (W : ℤ) := hP (mem_support_iff.1 ha)
  rw [weight_one_eq_pow] at hw
  change wdeg p 1 a = _
  rw [wdeg_one_eq_pow, show pow4 p a = W by exact_mod_cast hw]

end Sec90

section Clear

variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ)

omit [CharP K p] in
private theorem mem_eqWeighted_option_eq {ζ : Type} (k : ℕ) (R : NSEq.AlgEqGt K n
    ζ) (hn : 0 < n)
    (hR : R ∈ wtLE p _ K 1 k) : fn121 p K n k R ∈
      (eqWeightedHomogeneousSubmoduleOne p K fun _ : Option ζ => n).F ((n * (p ^ (n - 1) * k) : ℕ) : ℤ) := by
  have hR' : ∀ a ∈ R.support, wdeg p 1 a ≤ k := fun a ha =>
    (mem_restrictSupport_iff K).1 (show R ∈ restrictSupport K {a | wdeg p 1 a ≤ (k : ℝ)} from hR) ha
  set Φ := eqWeightedHomogeneousSubmoduleOne p K fun _ : Option ζ => n
  set u := genPt p (fun _ : Option ζ => n) K
  have hz : ∀ (w : ζ) (j : ℕ), (u (some w) * sumMemRangeSubOne n (u none)).coeff j ∈
      Φ.F ((n : ℤ) * (p : ℤ) ^ j) := fun w j => by
    simpa using ((leCoeff4 p K _ (some w) j).mul (leCoeff_sub_one_sumMem n (leCoeff4 p K _ none j))) j
      le_rfl
  have h0 : (u none).coeff 0 ∈ Φ.F 1 := by simpa using leCoeff4 p K _ none 0 0 le_rfl
  refine AddSubgroup.sum_mem _ fun a ha => Submodule.smul_mem (weightedHomogeneousSubmodule K _ _)
    _ ?_
  have hL := pow_le_pow_sub hn (hR' a ha)
  have h := Φ.mul (pow_mem_mul2 Φ h0 (n * (p ^ (n - 1) * k - pow4 p a)))
    (monomial_mem_mul p K Φ (fun w => u (some w) * sumMemRangeSubOne n (u none)) hz a)
  have e : ((n * (p ^ (n - 1) * k - pow4 p a) : ℕ) : ℤ) * 1 + n * (pow4 p a : ℤ) =
      ((n * (p ^ (n - 1) * k) : ℕ) : ℤ) := by
    rw [mul_one, ← Nat.cast_mul, ← Nat.cast_add, ← Nat.mul_add, Nat.sub_add_cancel hL]
  rwa [e] at h

omit [CharP K p] in
private theorem eq_none_coeff_zero_pow_sub_one {ζ : Type} (k : ℕ) (R : NSEq.AlgEqGt K n ζ) (hn : 0 <
    n)
    (hR : R ∈ wtLE p _ K 1 k) (S : Type) [CommRing S] [CharP S p] [Algebra K S]
    (x : WittPt p (Option ζ) S) (y : WittPt p ζ S) (hxy : ∀ w, x (some w) = x none * y w) :
    ev K _ x (fn121 p K n k R) =
      ((x none).coeff 0 ^ p ^ (n - 1)) ^ (n * k) * ev K _ y R := by
  have hR' : ∀ a ∈ R.support, wdeg p 1 a ≤ k := fun a ha =>
    (mem_restrictSupport_iff K).1 (show R ∈ restrictSupport K {a | wdeg p 1 a ≤ (k : ℝ)} from hR) ha
  let φ : NSEq.AlgEqGt K n (Option ζ) →+* S := ev K (fun _ : Option ζ => n) x
  have hu : ∀ l, WittVector.truncate n (WittVector.map φ (genPt p (fun _ : Option ζ => n) K l)) =
      WittVector.truncate n (x l) :=
    fun l => truncate_dep_map_dep (K := K) (dep := fun _ : Option ζ => n) x l
  have h6 : ev K _ x ((genPt p (fun _ : Option ζ => n) K none).coeff 0) = (x none).coeff 0 := by
    simpa [φ] using NSEq13.truncate_eq_truncate_iff_lt_coeff_eq.1 (hu none) 0 hn
  have hz : ∀ w, WittVector.truncate n (WittPt.map φ
      (fun w => genPt p (fun _ : Option ζ => n) K (some w) *
        sumMemRangeSubOne n (genPt p (fun _ : Option ζ => n) K none)) w) =
        WittVector.truncate n (WittVector.teichmuller p ((x none).coeff 0 ^ n) * y w) := by
    intro w
    change WittVector.truncate n (WittVector.map _ (_ * _)) = _
    rw [map_mul, map_sumMem_eq_sumMem, map_mul, hu, truncate_sumMem_eq_truncate hn n (hu none),
      ← map_mul, hxy, show x none * y w * sumMemRangeSubOne n (x none) =
        y w * (x none * sumMemRangeSubOne n (x none)) by ring, map_mul,
      truncate_mul_sumMem_eq, ← map_mul, ← map_pow, mul_comm]
  rw [fn121, map_sum]
  conv_rhs => rw [R.as_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a ha => ?_
  have e : n * (p ^ (n - 1) * k - pow4 p a) + n * pow4 p a =
      p ^ (n - 1) * (n * k) := by
    rw [← Nat.mul_add, Nat.sub_add_cancel (pow_le_pow_sub hn (hR' a ha))]; ring
  rw [map_smul, map_mul, map_pow, h6, eq_map_ringHom, eq152 hz, eq_gt_teichmuller_mul_monomial_one_eq, ← pow_mul,
    ← mul_assoc, ← pow_add, e, pow_mul, show monomial a (R.coeff a) =
      R.coeff a • monomial a (1 : K) by rw [smul_monomial, smul_eq_mul, mul_one], map_smul,
    mul_smul_comm]

private theorem ne_zero38 {ζ : Type} (k : ℕ) (R : NSEq.AlgEqGt K n ζ) (hn :
    0 < n)
    (hR : R ∈ wtLE p _ K 1 k) (h0 : R ≠ 0) : fn121 p K n k R ≠ 0 := by
  intro hc
  set F := FractionRing (NSEq.AlgEqGt K n ζ)
  let : Algebra K F := ((algebraMap (NSEq.AlgEqGt K n ζ) F).comp (algebraMap K
      (NSEq.AlgEqGt K n ζ))).toAlgebra
  have : CharP F p := charP_of_injective_algebraMap (algebraMap K F).injective p
  let φ : NSEq.AlgEqGt K n ζ →ₐ[K] F := { algebraMap (NSEq.AlgEqGt K n ζ) F with
      commutes' := fun _ => rfl }
  have h := eq_none_coeff_zero_pow_sub_one p K n k R hn hR F
    (fun o => o.elim 1 (WittPt.map (φ : NSEq.AlgEqGt K n ζ →+* F) (genPt p _ K)))
    (WittPt.map (φ : NSEq.AlgEqGt K n ζ →+* F) (genPt p _ K)) fun w => (one_mul _).symm
  rw [hc, map_zero, ← eq_map_ringHom, genPt_eq] at h
  simp only [Option.elim, WittVector.one_coeff_zero, one_pow, one_mul] at h
  exact h0 (IsFractionRing.injective (NSEq.AlgEqGt K n ζ) F
      (by rw [map_zero]; exact h.symm))

end Clear

theorem clear (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ) :
    NSEq.FintypeZeroLtImpMem p K n := by
  intro ζ _ k R hn hR
  refine ⟨fn121 p K n k R, ?_, ne_zero38 p K n k R hn hR, ?_⟩
  · have h := mem_wtEq_one_mul p K (mem_eqWeighted_option_eq p K n k R hn hR)
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
    convert h using 2
    push_cast
    field_simp
    ring
  · intro S _ _ x y _ hxy
    have : CharP S p := charP_of_injective_algebraMap (algebraMap K S).injective p
    exact eq_none_coeff_zero_pow_sub_one p K n k R hn hR S x y hxy

end ExplicitBounds2.NSEqGtTeichmuller
