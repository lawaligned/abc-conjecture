module

public import Mathlib

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace CoreLib.JetTheory
variable {A : Type} [CommRing A]

abbrev monoidAlgebraDefSingleOne (A : Type) [CommRing A] := MonoidAlgebra ℤ A
def singleOneDefEqAdd (t : A) : monoidAlgebraDefSingleOne A := MonoidAlgebra.single t 1
def def4 (s t : A) : monoidAlgebraDefSingleOne A := singleOneDefEqAdd s + singleOneDefEqAdd t - singleOneDefEqAdd (s + t)
def span2 (A : Type) [CommRing A] : Ideal (monoidAlgebraDefSingleOne A) := Ideal.span {x | ∃ s t, x = def4 s t}
def fn109 (p : ℕ) [Fact p.Prime] (A : Type) [CommRing A] : monoidAlgebraDefSingleOne A →ₐ[ℤ] WittVector p A :=
  MonoidAlgebra.lift ℤ (WittVector p A) A (WittVector.teichmuller p)

theorem singleOne_mul_eq_singleOne (s t : A) : singleOneDefEqAdd (s * t) = singleOneDefEqAdd s * singleOneDefEqAdd t := by
  simp [singleOneDefEqAdd, MonoidAlgebra.single_mul_single]

theorem singleOne_one_eq_one : singleOneDefEqAdd (1 : A) = 1 := rfl

theorem singleOne_pow_eq_singleOne (t : A) (k : ℕ) : singleOneDefEqAdd (t ^ k) = singleOneDefEqAdd t ^ k := by
  simp [singleOneDefEqAdd, MonoidAlgebra.single_pow]

theorem singleOne_mul_def_eq (r s t : A) : singleOneDefEqAdd r * def4 s t = def4 (r * s) (r * t) := by
  simp only [def4, ← mul_add, singleOne_mul_eq_singleOne, mul_sub]

theorem def_mem_span (s t : A) : def4 s t ∈ span2 A := Ideal.subset_span ⟨s, t, rfl⟩

theorem singleOne_eq_teichmuller (p : ℕ) [Fact p.Prime] (t : A) : fn109 p A (singleOneDefEqAdd t) = WittVector.teichmuller p t := by
  simp [fn109, singleOneDefEqAdd]

private theorem mem21 (H : AddSubgroup (monoidAlgebraDefSingleOne A)) (h : ∀ t, singleOneDefEqAdd t ∈ H) (χ : monoidAlgebraDefSingleOne A) : χ ∈ H := by
  induction χ using MonoidAlgebra.induction_on with
  | of t => exact h t
  | add _ _ hx hy => exact H.add_mem hx hy
  | smul z _ hx => exact H.zsmul_mem hx z

private theorem mem_closure_monoidAlgebra_abs {χ : monoidAlgebraDefSingleOne A} (h : χ ∈ span2 A) :
    χ ∈ AddSubgroup.closure {x : monoidAlgebraDefSingleOne A | ∃ s t, x = def4 s t} := by
  set H := AddSubgroup.closure {x : monoidAlgebraDefSingleOne A | ∃ s t, x = def4 s t}
  have x2 (r : A) : H ≤ H.comap (AddMonoidHom.mulLeft (singleOneDefEqAdd r)) := by
    refine (AddSubgroup.closure_le _).2 ?_
    rintro _ ⟨s, t, rfl⟩
    exact AddSubgroup.subset_closure ⟨r * s, r * t, singleOne_mul_def_eq r s t⟩
  induction h using Submodule.span_induction with
  | mem x hx => exact AddSubgroup.subset_closure hx
  | zero => exact H.zero_mem
  | add _ _ _ _ hx hy => exact H.add_mem hx hy
  | smul a x _ hx => exact mem21 (H.comap (AddMonoidHom.mulRight x)) (fun r => x2 r hx) a

private def ev (A : Type) [CommRing A] : monoidAlgebraDefSingleOne A →ₐ[ℤ] A := MonoidAlgebra.lift ℤ A A (MonoidHom.id A)

private theorem singleOne_eq (t : A) : ev A (singleOneDefEqAdd t) = t := by simp [ev, singleOneDefEqAdd]

private def mk'EqGtEqGt (A : Type) [CommRing A] : A →+ monoidAlgebraDefSingleOne A ⧸ span2 A :=
  AddMonoidHom.mk' (fun t => Ideal.Quotient.mk _ (singleOneDefEqAdd t)) fun s t => by
    rw [← map_add, eq_comm, Ideal.Quotient.eq]
    exact def_mem_span s t

private theorem mem_span {χ : monoidAlgebraDefSingleOne A} (h : ev A χ = 0) : χ ∈ span2 A := by
  have key : Ideal.Quotient.mk (span2 A) χ = mk'EqGtEqGt A (ev A χ) := by
    refine mem21 (AddMonoidHom.eqLocus (Ideal.Quotient.mk (span2 A) : monoidAlgebraDefSingleOne A →+ monoidAlgebraDefSingleOne A ⧸ span2 A)
      ((mk'EqGtEqGt A).comp (ev A : monoidAlgebraDefSingleOne A →+ A))) (fun t => ?_) χ
    change Ideal.Quotient.mk (span2 A) (singleOneDefEqAdd t) = mk'EqGtEqGt A (ev A (singleOneDefEqAdd t))
    rw [singleOne_eq]
    rfl
  rw [← Ideal.Quotient.eq_zero_iff_mem, key, h, map_zero]

private theorem def_eq_def_add (s t b : A) : def4 s t = def4 s b + def4 (s + b) t - def4 (s + t) b := by
  simp only [def4, add_right_comm s b t]
  abel

private theorem mem_closure_abs_exists_imp_add_ne {ι K : Type} [Field K] [Infinite K] {χ : monoidAlgebraDefSingleOne (ι → K)} (h : χ ∈ span2 (ι → K)) :
    χ ∈ AddSubgroup.closure {x | ∃ s t : ι → K, (∀ i, s i + t i ≠ 0) ∧ x = def4 s t} := by
  classical
  refine (AddSubgroup.closure_le _).2 ?_ (mem_closure_monoidAlgebra_abs h)
  rintro _ ⟨s, t, rfl⟩
  choose b hb using fun i => Infinite.exists_notMem_finset ({-s i, -(s i + t i)} : Finset K)
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or, ← add_eq_zero_iff_eq_neg'] at hb
  rw [def_eq_def_add s t b]
  refine sub_mem (add_mem ?_ ?_) ?_
  · exact AddSubgroup.subset_closure ⟨s, b, fun i => (hb i).1, rfl⟩
  · refine AddSubgroup.subset_closure ⟨s + b, t, fun i => ?_, rfl⟩
    rw [Pi.add_apply, add_right_comm]
    exact (hb i).2
  · exact AddSubgroup.subset_closure ⟨s + t, b, fun i => (hb i).2, rfl⟩

theorem mem_closure_abs_exists {ι K : Type} [Field K] [Infinite K] (n : ℕ) {χ : monoidAlgebraDefSingleOne (ι → K)} (h : χ ∈ span2 (ι → K) ^ (n + 1)) :
    χ ∈ AddSubgroup.closure {x | ∃ s t : Fin (n + 1) → ι → K, (∀ j i, s j i + t j i ≠ 0) ∧
      x = ∏ j, def4 (s j) (t j)} := by
  induction n generalizing χ with
  | zero =>
    refine AddSubgroup.closure_mono ?_ (mem_closure_abs_exists_imp_add_ne (by simpa using h))
    rintro _ ⟨s, t, hst, rfl⟩
    exact ⟨fun _ => s, fun _ => t, fun _ => hst, by simp⟩
  | succ n ih =>
    set H := AddSubgroup.closure {x | ∃ s t : Fin (n + 1 + 1) → ι → K, (∀ j i, s j i + t j i ≠ 0) ∧
      x = ∏ j, def4 (s j) (t j)}
    rw [pow_succ'] at h
    refine Submodule.mul_induction_on h (fun x hx y hy => ?_) fun _ _ => add_mem
    refine (AddSubgroup.closure_le (H.comap (AddMonoidHom.mulRight y))).2 ?_ (mem_closure_abs_exists_imp_add_ne hx)
    rintro _ ⟨s₀, t₀, h₀, rfl⟩
    refine (AddSubgroup.closure_le (H.comap (AddMonoidHom.mulLeft (def4 s₀ t₀)))).2 ?_ (ih hy)
    rintro _ ⟨s, t, hst, rfl⟩
    refine AddSubgroup.subset_closure ⟨Fin.cons s₀ s, Fin.cons t₀ t, fun j => ?_, ?_⟩
    · exact Fin.cases h₀ hst j
    · rw [Fin.prod_univ_succ (n := n + 1)]
      rfl

variable (p : ℕ) [Fact p.Prime] [CharP A p] [PerfectRing A p]

omit [Fact p.Prime] [PerfectRing A p] in
private theorem monoidAlgebra_mem_span : (p : monoidAlgebraDefSingleOne A) ∈ span2 A :=
  mem_span (by rw [map_natCast, CharP.cast_eq_zero])

private theorem span_le_span_mul : span2 A ≤ span2 A * span2 A ⊔ Ideal.span {(p : monoidAlgebraDefSingleOne A)} := by
  have hp : p.Prime := Fact.out
  refine Ideal.span_le.2 ?_
  rintro _ ⟨s, t, rfl⟩
  obtain ⟨a, rfl⟩ := surjective_frobenius A p s
  obtain ⟨b, rfl⟩ := surjective_frobenius A p t
  obtain ⟨u, hu⟩ := exists_add_pow_prime_eq hp (singleOneDefEqAdd a) (singleOneDefEqAdd b)
  obtain ⟨v, fn94⟩ := exists_add_pow_prime_eq hp (def4 a b) (singleOneDefEqAdd (a + b))
  have hsum : def4 a b + singleOneDefEqAdd (a + b) = singleOneDefEqAdd a + singleOneDefEqAdd b := by rw [def4, sub_add_cancel]
  have key : def4 (frobenius A p a) (frobenius A p b) =
      def4 a b ^ p + p * (def4 a b * singleOneDefEqAdd (a + b) * v - singleOneDefEqAdd a * singleOneDefEqAdd b * u) := by
    rw [def4, ← map_add]
    simp only [frobenius_def, singleOne_pow_eq_singleOne]
    rw [hsum] at fn94
    linear_combination fn94 - hu
  rw [key]
  refine Submodule.add_mem_sup ?_ (Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _))
  rw [← sq]
  exact Ideal.pow_le_pow_right hp.two_le (Ideal.pow_mem_pow (def_mem_span a b) p)

private theorem span_le_span_pow (n : ℕ) : span2 A ≤ span2 A ^ n ⊔ Ideal.span {(p : monoidAlgebraDefSingleOne A)} := by
  induction n with
  | zero => simp
  | succ n ih =>
    refine (span_le_span_mul p).trans (sup_le ((Ideal.mul_mono_left ih).trans ?_) le_sup_right)
    rw [Ideal.sup_mul, pow_succ]
    exact sup_le_sup_left Ideal.mul_le_left _

omit [CharP A p] [PerfectRing A p] in
private theorem coeff_zero_eq (χ : monoidAlgebraDefSingleOne A) : (fn109 p A χ).coeff 0 = ev A χ := by
  refine mem21 (AddMonoidHom.eqLocus
    ((WittVector.constantCoeff : WittVector p A →+* A).toAddMonoidHom.comp (fn109 p A : monoidAlgebraDefSingleOne A →+ WittVector p A))
    (ev A : monoidAlgebraDefSingleOne A →+ A)) (fun t => ?_) χ
  change (fn109 p A (singleOneDefEqAdd t)).coeff 0 = ev A (singleOneDefEqAdd t)
  rw [singleOne_eq_teichmuller, singleOne_eq, WittVector.teichmuller_coeff_zero]

private theorem wittVector_pow_dvd {n : ℕ} {χ : monoidAlgebraDefSingleOne A} (h : χ ∈ span2 A ^ n) :
    (p : WittVector p A) ^ n ∣ fn109 p A χ := by
  have h₁ : (span2 A).map (fn109 p A) ≤ Ideal.span {(p : WittVector p A)} := by
    rw [Ideal.map_le_iff_le_comap]
    refine Ideal.span_le.2 ?_
    rintro _ ⟨s, t, rfl⟩
    rw [SetLike.mem_coe, Ideal.mem_comap, WittVector.mem_span_p_iff_coeff_zero_eq_zero, coeff_zero_eq]
    simp [def4, singleOne_eq]
  rw [← Ideal.mem_span_singleton, ← Ideal.span_singleton_pow]
  refine Ideal.pow_right_mono h₁ n ?_
  rw [← Ideal.map_pow]
  exact Ideal.mem_map_of_mem _ h

private theorem mem_span_pow {n : ℕ} {χ : monoidAlgebraDefSingleOne A} (h : (p : WittVector p A) ^ n ∣ fn109 p A χ) :
    χ ∈ span2 A ^ n := by
  induction n generalizing χ with
  | zero => simp
  | succ n ih =>
    have hχ : χ ∈ span2 A := by
      refine mem_span ?_
      rw [← coeff_zero_eq p, ← WittVector.mem_span_p_iff_coeff_zero_eq_zero, Ideal.mem_span_singleton]
      exact (dvd_pow_self _ n.succ_ne_zero).trans h
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 (span_le_span_pow p (n + 1) hχ)
    obtain ⟨ψ, rfl⟩ := Ideal.mem_span_singleton'.1 hb
    rw [map_add, dvd_add_right (wittVector_pow_dvd p ha), map_mul, map_natCast] at h
    obtain ⟨w, hw⟩ := h
    have hψ : fn109 p A ψ = (p : WittVector p A) ^ n * w := by
      refine sub_eq_zero.1 (WittVector.eq_zero_of_p_mul_eq_zero _ ?_)
      linear_combination hw
    refine add_mem ha ?_
    rw [pow_succ]
    exact Ideal.mul_mem_mul (ih ⟨w, hψ⟩) (monoidAlgebra_mem_span p)

private theorem wittVector_pow_dvd_iff_lt_coeff_eq (n : ℕ) (x : WittVector p A) :
    (p : WittVector p A) ^ n ∣ x ↔ ∀ j < n, x.coeff j = 0 := by
  rw [← Ideal.mem_span_singleton, WittVector.mem_span_p_pow_iff_le_coeff_eq_zero]

variable {p}

private theorem teichmuller_sub_one_eq (hp : p ≠ 2) : WittVector.teichmuller p (-1 : A) = -1 := by
  have hodd (k : ℕ) : Odd (p ^ k) := ((Fact.out : p.Prime).odd_of_ne_two hp).pow
  have h₁ : (p : WittVector p A) ∣ WittVector.teichmuller p (-1 : A) - -1 := by
    rw [← Ideal.mem_span_singleton, ← WittVector.ker_constantCoeff, RingHom.mem_ker, map_sub, sub_eq_zero,
      map_neg WittVector.constantCoeff, map_one]
    rfl
  ext k
  have h₂ := dvd_sub_pow_of_dvd_sub h₁ k
  rw [← map_pow, (hodd k).neg_one_pow, (hodd k).neg_one_pow, wittVector_pow_dvd_iff_lt_coeff_eq,
    ← WittVector.le_coeff_eq_iff_le_sub_coeff_eq_zero] at h₂
  exact h₂ k k.lt_succ_self

omit [PerfectRing A p] in
private theorem sum_teichmuller_mul_wittVector {n : ℕ} (t : Fin n → A) (j : Fin n) :
    (∑ i, WittVector.teichmuller p (t i) * (p : WittVector p A) ^ (i : ℕ)).coeff j = t j ^ p ^ (j : ℕ) := by
  rw [WittVector.sum_coeff_eq_coeff_sum, Finset.sum_eq_single j, WittVector.teichmuller_mul_pow_coeff]
  · exact fun i _ hi => WittVector.teichmuller_mul_pow_coeff_of_ne _ (Fin.val_ne_of_ne hi.symm)
  · simp
  · refine fun m => ⟨fun ⟨a, _, ha⟩ ⟨b, _, hb⟩ => Subtype.ext (Fin.ext ?_)⟩
    have ha' := Not.imp_symm (WittVector.teichmuller_mul_pow_coeff_of_ne _) ha
    have hb' := Not.imp_symm (WittVector.teichmuller_mul_pow_coeff_of_ne _) hb
    exact ha'.symm.trans hb'

def sumFinPowMulSmul (n : ℕ) (h : ℤ) (ξ : WittVector p A) : monoidAlgebraDefSingleOne A :=
  ∑ j : Fin n, ((p : ℤ) ^ (j : ℕ) * h) • (singleOneDefEqAdd (ξ.coeff j ^ p ^ (n - 1 - j)) - singleOneDefEqAdd (-ξ.coeff j ^ p ^ (n - 1 - j)))
variable {n : ℕ} {h : ℤ} (hp : p ≠ 2) (hh : 2 * h ≡ 1 [ZMOD (p : ℤ) ^ n])
include hp hh
theorem sumFin_coeff_eq_coeff (ξ : WittVector p A) {j : ℕ} (hj : j < n) :
    (fn109 p A (sumFinPowMulSmul n h ξ)).coeff j = ξ.coeff j ^ p ^ (n - 1) := by
  set τ : Fin n → A := fun i => ξ.coeff i ^ p ^ (n - 1 - i) with hτ
  set S := ∑ i, WittVector.teichmuller p (τ i) * (p : WittVector p A) ^ (i : ℕ) with hS
  have h6 : fn109 p A (sumFinPowMulSmul n h ξ) = ((2 * h : ℤ) : WittVector p A) * S := by
    rw [sumFinPowMulSmul, map_sum, hS, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_zsmul, map_sub, singleOne_eq_teichmuller, singleOne_eq_teichmuller, ← neg_one_mul, map_mul, teichmuller_sub_one_eq hp, zsmul_eq_mul]
    push_cast
    ring
  have hdvd : (p : WittVector p A) ^ n ∣ fn109 p A (sumFinPowMulSmul n h ξ) - S := by
    obtain ⟨c, hc⟩ := hh.symm.dvd
    refine ⟨c * S, ?_⟩
    rw [h6, eq_add_of_sub_eq hc]
    push_cast
    ring
  rw [wittVector_pow_dvd_iff_lt_coeff_eq, ← WittVector.le_coeff_eq_iff_le_sub_coeff_eq_zero] at hdvd
  rw [hdvd j hj, sum_teichmuller_mul_wittVector τ ⟨j, hj⟩, hτ]
  simp only
  rw [← pow_mul, ← pow_add, Nat.sub_add_cancel (Nat.le_sub_one_of_lt hj)]

private theorem wittVector_pow_dvd_sumFin (ξ : WittVector p A) : (p : WittVector p A) ^ n ∣
    fn109 p A (sumFinPowMulSmul n h ξ) - (WittVector.frobenius ^ (n - 1) : WittVector p A →+* WittVector p A) ξ := by
  rw [wittVector_pow_dvd_iff_lt_coeff_eq, ← WittVector.le_coeff_eq_iff_le_sub_coeff_eq_zero]
  intro j hj
  rw [sumFin_coeff_eq_coeff hp hh ξ hj, RingHom.coe_pow, WittVector.iterate_frobenius_coeff]

theorem sumFin_add_sub_sumFin (ξ ε : WittVector p A) : sumFinPowMulSmul n h (ξ + ε) - (sumFinPowMulSmul n h ξ + sumFinPowMulSmul n h ε) ∈ span2 A ^ n := by
  refine mem_span_pow p ?_
  have hsum := (wittVector_pow_dvd_sumFin hp hh (ξ + ε)).sub
    ((wittVector_pow_dvd_sumFin hp hh ξ).add (wittVector_pow_dvd_sumFin hp hh ε))
  convert hsum using 1
  simp only [map_sub, map_add]
  ring

theorem sumFin_wittVector_sub_smul (z : ℤ) : sumFinPowMulSmul n h (z : WittVector p A) - z • singleOneDefEqAdd 1 ∈ span2 A ^ n := by
  refine mem_span_pow p ?_
  have hz := wittVector_pow_dvd_sumFin hp hh (z : WittVector p A)
  rw [map_intCast] at hz
  rwa [map_sub, map_zsmul, singleOne_one_eq_one, map_one, zsmul_one]

end CoreLib.JetTheory
