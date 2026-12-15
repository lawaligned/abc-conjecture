import Arithmetic.ExplicitBounds.NSCommRingFin.LtCoeffMem
import Arithmetic.ExplicitBounds.NSAevalMem.AevalMem
import Support.NSAux.Eq.TeichmullerMulCoeffEqPowMulCoeff

section

noncomputable section

namespace ExplicitBounds2.NSCommRingFin

open CoreLib CoreLib.JetTheory.Jet Polynomial

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {n : ℕ} {η S : Type} [CommRing S] [Algebra K S]
  {x : η → WittVector p S}

variable (p K n x) in
theorem monotone_wtLE : Monotone (wtLEEqGt p K n x) := fun _ _ hab =>
  Submodule.map_mono fun _ hQ => mem_wtLE_dep_iff.2 fun d hd => (mem_wtLE_dep_iff.1 hQ d hd).trans hab

variable (p n x) in
theorem algebraMap_mem_wtLE_zero (c : K) : algebraMap K S c ∈ wtLEEqGt p K n x 0 := by
  classical
  refine ⟨MvPolynomial.C c, mem_wtLE_dep_iff.2 fun d hd => ?_, by simp⟩
  rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_C] at hd
  obtain rfl : 0 = d := by by_contra h; simp [h] at hd
  simp [wdeg]

variable (p K n x) in
theorem one_mem_wtLE_zero : (1 : S) ∈ wtLEEqGt p K n x 0 := by
  simpa using algebraMap_mem_wtLE_zero p n x (1 : K)

theorem mul_mem_wtLE_add {a b : ℝ} {y z : S} (hy : y ∈ wtLEEqGt p K n x a)
    (hz : z ∈ wtLEEqGt p K n x b) : y * z ∈ wtLEEqGt p K n x (a + b) := by
  obtain ⟨Q, hQ, rfl⟩ := hy
  obtain ⟨R, hR, rfl⟩ := hz
  exact ⟨Q * R, mul_mem_wtLE_dep_add hQ hR, by simp⟩

theorem pow_mem_wtLE_mul {a : ℝ} {y : S} (hy : y ∈ wtLEEqGt p K n x a) (e : ℕ) :
    y ^ e ∈ wtLEEqGt p K n x (e * a) := by
  induction e with
  | zero => simpa using one_mem_wtLE_zero p K n x
  | succ e ih =>
    rw [pow_succ, Nat.cast_succ, add_one_mul]
    exact mul_mem_wtLE_add ih hy

theorem mul_mem_wtLE (m : ℤ) {k : ℝ} {y : S} (hy : y ∈ wtLEEqGt p K n x k) :
    (m : S) * y ∈ wtLEEqGt p K n x k := by
  rw [← zsmul_eq_mul]
  exact zsmul_mem hy m

theorem aeval_mem_wtLE {σ : Type} (g : σ → S) (u : σ → ℝ) (hg : ∀ v, g v ∈ wtLEEqGt p K n x (u v))
    (P : MvPolynomial σ K) {k : ℝ} (hP : ∀ d ∈ P.support, Finsupp.weight u d ≤ k) :
    MvPolynomial.aeval g P ∈ wtLEEqGt p K n x k :=
  ExplicitBounds2.NSAevalMem.aeval_mem2 _ (monotone_wtLE p K n x) (one_mem_wtLE_zero p K n x)
    (fun _ _ _ _ => mul_mem_wtLE_add) u g hg P k hP

variable (p K) in
theorem alg_mem_wtLE (v : VarT fun _ : η => n) :
    (MvPolynomial.X v : Alg K fun _ : η => n) ∈ wtLE p (fun _ : η => n) K 1 (varWt p v) :=
  mem_wtLE_dep_iff.2 fun d hd => by
    rw [MvPolynomial.support_X, Finset.mem_singleton] at hd
    simp [hd, wdeg, Finsupp.weight_single]

variable (K x) in
theorem one_coeff_one_mem (v : VarT fun _ : η => n) :
    (x v.1.1).coeff v.1.2 ∈ wtLEEqGt p K n x (varWt p v) :=
  ⟨MvPolynomial.X v, alg_mem_wtLE p K v, by simp [ev]⟩

variable (K n x) in
theorem ltCoeff_one (l : η) : LtCoeffMem p K n x 1 (x l) := fun j hj => by
  rw [one_mul]
  exact one_coeff_one_mem K x ⟨(l, j), hj⟩

variable (K n x) in
theorem ltCoeff_zero_wittVector (m : ℤ) : LtCoeffMem p K n x 0 (m : WittVector p S) := fun j _ => by
  rw [← map_intCast (WittVector.map (p := p) (algebraMap K S)) m, WittVector.map_coeff, zero_mul,
    zero_div]
  exact algebraMap_mem_wtLE_zero p n x _

variable (p K n x) in
private def eqWtLEDiv : NSAux32.RFiltration S where
  F z := (wtLEEqGt p K n x (z / (p : ℝ) ^ (n - 1))).toAddSubgroup
  one := by simpa using one_mem_wtLE_zero p K n x
  mul ha hb := by simpa [add_div] using mul_mem_wtLE_add ha hb

private theorem ltCoeff_iff_leCoeff_eqWt {c : ℕ} {a : WittVector p S} (hn : 0 < n) :
    LtCoeffMem p K n x c a ↔ NSAux32.LeCoeffMemMulPow (eqWtLEDiv p K n x) c (n - 1) a := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  have key (j : ℕ) : (c : ℝ) * p ^ (j + 1) / p ^ n = ((c * p ^ j : ℤ) : ℝ) / p ^ (n - 1) := by
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    field_simp
    push_cast
    ring
  refine forall_congr' fun j => ?_
  rw [key]
  exact ⟨fun h hj => h (by omega), fun h hj => h (by omega)⟩

omit [Fact p.Prime] in
private theorem LtCoeffMem.aux256 {c : ℝ} {a : WittVector p S}
    (h : 0 < n → LtCoeffMem p K n x c a) : LtCoeffMem p K n x c a :=
  fun j hj => h (by omega) j hj

section CharP

variable [CharP K p]

theorem LtCoeffMem.add {c : ℕ} {a b : WittVector p S} (ha : LtCoeffMem p K n x c a)
    (hb : LtCoeffMem p K n x c b) : LtCoeffMem p K n x c (a + b) :=
  .aux256 fun hn => (ltCoeff_iff_leCoeff_eqWt hn).2
    (((ltCoeff_iff_leCoeff_eqWt hn).1 ha).add ((ltCoeff_iff_leCoeff_eqWt hn).1 hb))

theorem LtCoeffMem.sub6 {c : ℕ} {a : WittVector p S} (ha : LtCoeffMem p K n x c a) :
    LtCoeffMem p K n x c (-a) :=
  .aux256 fun hn => (ltCoeff_iff_leCoeff_eqWt hn).2 ((ltCoeff_iff_leCoeff_eqWt hn).1 ha).sub6

theorem LtCoeffMem.mul {c c' : ℕ} {a b : WittVector p S} (ha : LtCoeffMem p K n x c a)
    (hb : LtCoeffMem p K n x c' b) : LtCoeffMem p K n x (c + c' : ℕ) (a * b) :=
  .aux256 fun hn => (ltCoeff_iff_leCoeff_eqWt hn).2
    ((((ltCoeff_iff_leCoeff_eqWt hn).1 ha).mul ((ltCoeff_iff_leCoeff_eqWt hn).1 hb)).aux409 (by push_cast; rfl))

theorem wtLE_le_wtLE_mul {η' : Type} {y : η' → WittVector p S} {c : ℕ}
    (hy : ∀ l, LtCoeffMem p K n x c (y l)) (k : ℝ) :
    wtLEEqGt p K n y k ≤ wtLEEqGt p K n x (c * k) := by
  rintro _ ⟨Q, hQ, rfl⟩
  refine aeval_mem_wtLE (fun v : VarT fun _ : η' => n => (y v.1.1).coeff v.1.2)
    (fun v => c * varWt p v) (fun v => ?_) Q fun d hd => ?_
  · simpa [mul_div_assoc, varWt] using hy v.1.1 v.1.2 v.2
  · have hw : Finsupp.weight (fun v : VarT fun _ : η' => n => (c : ℝ) * varWt p v) d =
        c * wdeg p 1 d := by
      simp [wdeg, Finsupp.weight_apply, Finsupp.sum, Finset.mul_sum, mul_left_comm]
    rw [hw]
    exact mul_le_mul_of_nonneg_left (mem_wtLE_dep_iff.1 hQ d hd) c.cast_nonneg

end CharP

theorem factPrime114 : FactPrimeField17 := fun p _ K _ _ n _ _ _ _ x =>
  ⟨monotone_wtLE p K n x, one_mem_wtLE_zero p K n x, fun _ _ _ _ => mul_mem_wtLE_add,
    ltCoeff_one K n x, ltCoeff_zero_wittVector K n x, fun _ _ _ ha hb => ⟨ha.add hb, ha.sub6⟩,
    fun _ _ _ _ => LtCoeffMem.mul, fun _ _ _ k hy => wtLE_le_wtLE_mul hy k⟩

end ExplicitBounds2.NSCommRingFin
