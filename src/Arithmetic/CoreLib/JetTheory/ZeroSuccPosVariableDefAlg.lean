module
public import Arithmetic.CoreLib.JetTheory.InvPowMonomialOneMem

@[expose] public section

noncomputable section
namespace CoreLib.JetTheory.Jet.NSEq30
open MvPolynomial

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {m : ℕ} (v : Fin 3) (e : ℕ)

variable (m) in
def zeroSucc_posVariableDefAlg : VarT (eqOneDef (m + 1)) := ⟨(4, 0), Nat.succ_pos m⟩

variable (p K m) in
def fn258 : Alg K (eqOneDef (m + 1)) := X (zeroSucc_posVariableDefAlg m) ^ p ^ m - X (zeroEqOneJet (m + 1))

theorem pow_mul_varWt_zeroSucc : ((p ^ m : ℕ) : ℝ) * varWt p (zeroSucc_posVariableDefAlg m) = 1 := by
  have hp : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have : varWt p (zeroSucc_posVariableDefAlg m) = (p : ℝ) ^ (0 + 1) / (p : ℝ) ^ (m + 1) := rfl
  rw [this]
  push_cast
  field_simp
  ring

theorem varWt_zeroEq_add_one : varWt p (zeroEqOneJet (m + 1)) = 1 := by
  have hp : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have : varWt p (zeroEqOneJet (m + 1)) = (p : ℝ) ^ (0 + 1) / (p : ℝ) ^ 1 := rfl
  rw [this, div_self (pow_ne_zero _ hp)]

theorem mem_wtEq_one2 {ω : Fin 7 → ℝ} (h4 : ω 4 = 1) (h6 : ω 6 = 1) : fn258 p K m ∈ wtEq p _ K ω 1 := by
  refine sub_mem ?_ ?_
  · have := pow_alg_dep_mem_wtEq_dep_mul (p := p) (K := K) (ω := ω) (zeroSucc_posVariableDefAlg m) (p ^ m)
    rwa [show ω (zeroSucc_posVariableDefAlg m).1.1 = 1 from h4, one_mul, pow_mul_varWt_zeroSucc] at this
  · have := pow_alg_dep_mem_wtEq_dep_mul (p := p) (K := K) (ω := ω) (zeroEqOneJet (m + 1)) 1
    rwa [show ω (zeroEqOneJet (m + 1)).1.1 = 1 from h6, varWt_zeroEq_add_one, pow_one, Nat.cast_one, mul_one, mul_one] at this

theorem zeroEq_add_one_pow {ω : Fin 7 → ℝ} (h6 : ω 6 = 1) (k : ℕ) :
    (X (zeroEqOneJet (m + 1)) ^ k : Alg K (eqOneDef (m + 1))) ∈ wtEq p _ K ω k := by
  have := pow_alg_dep_mem_wtEq_dep_mul (p := p) (K := K) (ω := ω) (zeroEqOneJet (m + 1)) k
  rwa [show ω (zeroEqOneJet (m + 1)).1.1 = 1 from h6, varWt_zeroEq_add_one, mul_one, mul_one] at this

theorem translate_intPt_eq_one {ι : Type} {dep : ι → ℕ} (y : ι → ℤ) (w : VarT dep) (h : w.1.2 = 0) :
    translate dep K (intPt p K y) (X w) = C (y w.1.1 : K) + X w := by
  have hX : (genPt p dep K w.1.1).coeff w.1.2 = X w := by rw [← eq_one_coeff_one (K := K), genPt_eq]
  rw [translate, eq_one_coeff_one, ← hX, h, Pi.add_apply, WittVector.add_coeff_zero, WittPt.map, WittVector.map_coeff, intPt_coeff_zero_eq]

theorem translate_intPt_sig_eq [CharP K p] (z : Fin 3 → ℤ) : translate _ K (intPt p K (sig v e z)) (fn258 p K m) = fn258 p K m := by
  have hz : ((z 1 : ℤ) : K) ^ p ^ m = z 1 := map_intCast (iterateFrobenius K p m) (z 1)
  have h4 : translate _ K (intPt p K (sig v e z)) (X (zeroSucc_posVariableDefAlg m)) = C (z 1 : K) + X (zeroSucc_posVariableDefAlg m) := translate_intPt_eq_one (sig v e z) _ rfl
  have h6 : translate _ K (intPt p K (sig v e z)) (X (zeroEqOneJet (m + 1))) = C (z 1 : K) + X (zeroEqOneJet (m + 1)) :=
    translate_intPt_eq_one (sig v e z) _ rfl
  rw [fn258, map_sub, map_pow, h4, h6, add_pow_char_pow, ← map_pow, hz]
  ring

theorem pow_mem_vanishAt_intPt [CharP K p] (z : Fin 3 → ℤ) {θ : ℝ} {i : ℕ} (hi : θ < i) :
    fn258 p K m ^ i ∈ vanishAt _ K (intPt p K (sig v e z)) (indWt one_one) θ := by
  show translate _ K (intPt p K (sig v e z)) (fn258 p K m ^ i) ∈ wtGT p _ K (indWt one_one) θ
  rw [map_pow, translate_intPt_sig_eq]
  have h := mem_wtEq_one2 (p := p) (K := K) (m := m) (ω := indWt one_one) (by simp [indWt, one_one]) (by simp [indWt, one_one])
  exact mem_wtGT_dep (mem_wtGE_dep2 (pow_mem_wtEq_dep_mul h i)) (by simpa using hi)

theorem split [CharP K p] {g θ N : ℝ} {k : ℕ} (hk : g + θ < k) {B : Alg K (eqOneDef (m + 1))}
    (hB : X (zeroSucc_posVariableDefAlg m) ^ (p ^ m * k) * B ∈ TruncJets p _ K N) :
    X (zeroSucc_posVariableDefAlg m) ^ (p ^ m * k) * B ∈ ((⨅ z : Fin 3 → ℤ, vanishAt _ K (intPt p K (sig v e z)) (indWt one_one) θ) ⊓ TruncJets p _ K N) ⊔
      (wtGT p _ K (indWt {6}) g ⊓ TruncJets p _ K N) := by
  have hB' : B ∈ wtLT p _ K 1 (N - k) := by
    have := mem_wtLT_dep_sub hB
    rwa [Pi.one_apply, one_mul, Nat.cast_mul, mul_right_comm, pow_mul_varWt_zeroSucc, one_mul] at this
  have hx : (X (zeroSucc_posVariableDefAlg m) ^ p ^ m : Alg K (eqOneDef (m + 1))) = fn258 p K m + X (zeroEqOneJet (m + 1)) := by rw [fn258, sub_add_cancel]
  rw [pow_mul, hx, add_pow, Finset.sum_mul]
  refine sum_mem fun i hi => ?_
  have hik : i ≤ k := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
  rw [mul_right_comm, ← nsmul_eq_mul']
  refine nsmul_mem ?_ _
  have hN : fn258 p K m ^ i * X (zeroEqOneJet (m + 1)) ^ (k - i) * B ∈ TruncJets p _ K N := by
    have h := mul_mem_wtEq_dep (pow_mem_wtEq_dep_mul (mem_wtEq_one2 (p := p) (K := K) (m := m) (ω := 1) rfl rfl) i) (zeroEq_add_one_pow rfl (k - i))
    convert mul_mem_wtLT_dep (mem_wtLE_dep5 h) hB' using 2
    rw [Nat.cast_sub hik]; ring
  by_cases hθ : θ < i
  · refine Submodule.mem_sup_left ⟨(Submodule.mem_iInf _).2 fun z => ?_, hN⟩
    rw [mul_assoc]
    exact mul_mem_vanishAt_dep (zero_le_indWt _) (pow_mem_vanishAt_intPt v e z hθ) _
  · refine Submodule.mem_sup_right ⟨?_, hN⟩
    rw [mul_comm (fn258 p K m ^ i), mul_assoc]
    refine mul_mem_wtGT_dep2 (zero_le_indWt _) (mem_wtGT_dep (mem_wtGE_dep2 (zeroEq_add_one_pow (by simp [indWt]) (k - i))) ?_) _
    rw [Nat.cast_sub hik]
    linarith [not_lt.1 hθ]

omit [Fact p.Prime] in
theorem one_oneZero_eq_zeroSucc : one11 K m v (X (oneZeroSucc_pos m)) = X (zeroSucc_posVariableDefAlg m) := rename_X _ _

theorem zeroSucc_pow_mul_dvd {A : Alg K (constDep 3 (m + 1))} {s : ℝ} (hA : A ∈ restrictSupportAbsLeOneZeroDiv p K m s) :
    X (zeroSucc_posVariableDefAlg m) ^ (p ^ m * ⌊s⌋₊) ∣ one11 K m v A := by
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  rw [← one_oneZero_eq_zeroSucc v, ← map_pow]
  refine map_dvd _ (pow_dvd fun a ha => ?_)
  have h1 : s ≤ (a (oneZeroSucc_pos m) : ℝ) / (p : ℝ) ^ m := hA ha
  have h2 : (⌊s⌋₊ : ℝ) ≤ (a (oneZeroSucc_pos m) : ℝ) / (p : ℝ) ^ m :=
    (Nat.cast_le.2 (Nat.floor_mono h1)).trans (Nat.floor_le (by positivity))
  rw [le_div_iff₀ (by positivity), mul_comm] at h2
  exact_mod_cast h2

end CoreLib.JetTheory.Jet.NSEq30
