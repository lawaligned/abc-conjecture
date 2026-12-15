module

public import Arithmetic.CoreLib.NSAbsFinEq.EqGtDivLamPow
import Arithmetic.CoreLib.RFiltration.SmulAverageEqSmul

@[expose] public section

open scoped NNReal BigOperators
noncomputable section

namespace CoreLib.NSAbsFinEq.NSMemAbsEq
open ImpImp5 (fn191)

def fn253 (m : ℕ) (ℓ : Nat.Primes) : ℝ := Real.log ℓ / Real.log m

theorem zero_le18 (m : ℕ) (ℓ : Nat.Primes) : 0 ≤ fn253 m ℓ :=
  div_nonneg (Real.log_natCast_nonneg _) (Real.log_natCast_nonneg _)

theorem zero_lt_factorization_one {m : ℕ} (ℓ : fn191 m) : (0 : ℝ) < m.factorization ℓ.1 := by
  have mem : (ℓ.1 : ℕ) ∈ m.factorization.support := Finset.mem_subtype.1 ℓ.2
  exact_mod_cast Nat.pos_of_ne_zero (Finsupp.mem_support_iff.1 mem)

theorem zero_lt_one2 {m : ℕ} (ℓ : fn191 m) : 0 < fn253 m ℓ.1 := by
  have le : (ℓ.1 : ℕ) ≤ m := Nat.le_of_mem_primeFactors (Finset.mem_subtype.1 ℓ.2)
  have one : 1 < (ℓ.1 : ℕ) := ℓ.1.2.one_lt
  exact div_pos (Real.log_pos (by exact_mod_cast one)) (Real.log_pos (by exact_mod_cast one.trans_le le))

theorem sum_one_mul_factorization {m : ℕ} (hm : 2 ≤ m) : ∑ ℓ : fn191 m, fn253 m ℓ.1 * m.factorization ℓ.1 = 1 := by
  have pos : 0 < Real.log m := Real.log_pos (by exact_mod_cast hm)
  have e := Finset.sum_subtype_of_mem (s := m.primeFactors) (fun p : ℕ => Real.log p / Real.log m * m.factorization p)
    (p := Nat.Prime) fun p hp => Nat.prime_of_mem_primeFactors hp
  refine (Finset.sum_coe_sort (fn191 m) fun ℓ => fn253 m ℓ * m.factorization ℓ).trans (e.trans ?_)
  simp only [div_mul_eq_mul_div, ← Finset.sum_div]
  rw [div_eq_one_iff_eq pos.ne', Real.log_nat_eq_sum_factorization]
  exact Finset.sum_congr rfl fun p _ => mul_comm _ _

def rescaleBy {m : ℕ} (ℓ : fn191 m) : {c : ℝ // 0 < c} :=
  ⟨√(fn253 m ℓ.1 / m.factorization ℓ.1), Real.sqrt_pos.2 (div_pos (zero_lt_one2 ℓ) (zero_lt_factorization_one ℓ))⟩

variable (A : GlobalSystem)
abbrev MemAbsEqZero (ℓ : Nat.Primes) : Type := {n ∈ (A.pl ℓ).B | (A.pl ℓ).fn269 n = 0}
instance (ℓ : Nat.Primes) : Convexity (MemAbsEqZero A ℓ) := (A.pl ℓ).isClosedConvex_abs_eq.convexity2
def PiLpEqGt (m : ℕ) : Type := PiLp 2 fun ℓ : fn191 m => divZeroLt (rescaleBy ℓ) (MemAbsEqZero A ℓ.1)
instance (m : ℕ) : MetricSpace (PiLpEqGt A m) :=
  inferInstanceAs (MetricSpace (PiLp 2 fun ℓ : fn191 m => divZeroLt (rescaleBy ℓ) (MemAbsEqZero A ℓ.1)))
instance (m : ℕ) : Convexity (PiLpEqGt A m) :=
  inferInstanceAs (Convexity (PiLp 2 fun ℓ : fn191 m => divZeroLt (rescaleBy ℓ) (MemAbsEqZero A ℓ.1)))

namespace PiLpEqGt
variable {A} {m : ℕ}
def coordOf (p : PiLpEqGt A m) (ℓ : fn191 m) : A.X ℓ.1 := (show MemAbsEqZero A ℓ.1 from WithLp.ofLp p ℓ).1
theorem one_coordOf_eq_zero (p : PiLpEqGt A m) (ℓ : fn191 m) : (A.pl ℓ.1).fn269 (p.coordOf ℓ) = 0 :=
  (show MemAbsEqZero A ℓ.1 from WithLp.ofLp p ℓ).2.2
theorem mem_abs_eq_zero2 {ℓ : Nat.Primes} {n : A.X ℓ} (h : (A.pl ℓ).fn269 n = 0) :
    n ∈ {n ∈ (A.pl ℓ).B | (A.pl ℓ).fn269 n = 0} := ⟨A.eqUniv ℓ ▸ Set.mem_univ n, h⟩
def mk (n : ∀ ℓ : fn191 m, A.X ℓ.1) (h : ∀ ℓ, (A.pl ℓ.1).fn269 (n ℓ) = 0) : PiLpEqGt A m :=
  WithLp.toLp 2 fun ℓ => (⟨n ℓ, mem_abs_eq_zero2 (h ℓ)⟩ : MemAbsEqZero A ℓ.1)
@[simp] theorem coordOf_eq (n : ∀ ℓ : fn191 m, A.X ℓ.1) (h) (ℓ : fn191 m) : (mk n h).coordOf ℓ = n ℓ := rfl
theorem ext {p q : PiLpEqGt A m} (h : ∀ ℓ, p.coordOf ℓ = q.coordOf ℓ) : p = q := PiLp.ext fun ℓ => Subtype.ext (h ℓ)

theorem dist_pow_eq_integral_pow (p q : PiLpEqGt A m) :
    dist p q ^ 2 = ∑ ℓ : fn191 m, fn253 m ℓ.1 / m.factorization ℓ.1 * dist (p.coordOf ℓ) (q.coordOf ℓ) ^ 2 := by
  have e : dist p q = _ := PiLp.dist_eq_sum (p := 2) (by norm_num) p q
  rw [e, ENNReal.toReal_ofNat, ← Real.sqrt_eq_rpow, Real.sq_sqrt (by positivity)]
  refine Finset.sum_congr rfl fun ℓ _ => ?_
  rw [Real.rpow_two, ← Real.sq_sqrt (div_pos (zero_lt_one2 ℓ) (zero_lt_factorization_one ℓ)).le, ← mul_pow]
  rfl

theorem geodPt_coordOf_eq_geodPt (p q : PiLpEqGt A m) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) (ℓ : fn191 m) :
    (Convexity.geodPt p q t).coordOf ℓ = Convexity.geodPt (p.coordOf ℓ) (q.coordOf ℓ) t :=
  (congrArg Subtype.val ((Convexity.geodPt_ofLp_eq_geodPt p q ht ℓ).trans 
    (Convexity.geodPt_eq_divZero_eq (rescaleBy ℓ) (X := MemAbsEqZero A ℓ.1) _ _ ht))).trans
    ((A.pl ℓ.1).isClosedConvex_abs_eq.eq_geodPt_eq_geodPt _ _ ht)

theorem sum_dist_dist (hm : 2 ≤ m) (p q : PiLpEqGt A m) :
    ∑ ℓ : fn191 m, fn253 m ℓ.1 * dist (p.coordOf ℓ) (q.coordOf ℓ) ≤ dist p q := by
  refine le_of_sq_le_sq ?_ dist_nonneg
  rw [dist_pow_eq_integral_pow, ← one_mul (∑ ℓ : fn191 m, fn253 m ℓ.1 / m.factorization ℓ.1 * _), ← sum_one_mul_factorization hm]
  refine Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul _ (fun ℓ _ => (mul_pos (zero_lt_one2 ℓ) (zero_lt_factorization_one ℓ)).le)
    (fun ℓ _ => mul_nonneg (div_pos (zero_lt_one2 ℓ) (zero_lt_factorization_one ℓ)).le (sq_nonneg _)) fun ℓ _ => le_of_eq ?_
  field_simp [(zero_lt_factorization_one ℓ).ne']

def eqEq9 (g : RenamingGroup) (p : PiLpEqGt A m) : PiLpEqGt A m :=
  mk (fun ℓ => g • p.coordOf ℓ) fun ℓ => (A.smul_eq_smul_eq ℓ.1 g _).1.trans (p.one_coordOf_eq_zero ℓ)
theorem eqEq_one_eq (p : PiLpEqGt A m) : eqEq9 1 p = p := ext fun ℓ => one_smul _ (p.coordOf ℓ)
theorem eqEq_mul_eq_eqEq (g h : RenamingGroup) (p : PiLpEqGt A m) : eqEq9 (g * h) p = eqEq9 g (eqEq9 h p) := ext fun ℓ => mul_smul g h (p.coordOf ℓ)
instance : MulAction RenamingGroup (PiLpEqGt A m) where
  smul := eqEq9
  one_smul := eqEq_one_eq
  mul_smul := eqEq_mul_eq_eqEq
@[simp] theorem coordOf_smul_eq_coordOf (g : RenamingGroup) (p : PiLpEqGt A m) (ℓ : fn191 m) : (g • p).coordOf ℓ = g • p.coordOf ℓ := rfl
theorem isometry_piLp_eq_gt (g : RenamingGroup) : Isometry fun p : PiLpEqGt A m => g • p := Isometry.of_dist_eq fun p q => by
  rw [← sq_eq_sq₀ dist_nonneg dist_nonneg, dist_pow_eq_integral_pow, dist_pow_eq_integral_pow]
  simp only [coordOf_smul_eq_coordOf, dist_smul]
instance : IsIsometricSMul RenamingGroup (PiLpEqGt A m) := ⟨isometry_piLp_eq_gt⟩
def eqEq16 : PiLpEqGt A m := mk (fun _ => PosPath.o) fun ℓ => (A.pl ℓ.1).eq_zero109
theorem smul_eqEq_piLp_eq (g : RenamingGroup) : g • (eqEq16 : PiLpEqGt A m) = eqEq16 := ext fun ℓ => (A.smul_eq_smul_eq ℓ.1 g PosPath.o).2
def eq55 (y : A.M.F) : PiLpEqGt A m :=
  mk (fun ℓ => (A.pl ℓ.1).eq55 ((m.factorization ℓ.1 : ℝ≥0) • y)) fun ℓ => ((A.pl ℓ.1).of_dist_le _ 0).2.1
def b (y : A.M.F) (p : PiLpEqGt A m) : ℝ := ∑ ℓ : fn191 m, fn253 m ℓ.1 * (A.pl ℓ.1).b y (p.coordOf ℓ)

variable (hm : 2 ≤ m)

private theorem smul_eq_mul6 (ℓ : Nat.Primes) (t : ℝ≥0) (y : A.M.F) (n : A.X ℓ) :
    (A.pl ℓ).b (t • y) n = t * (A.pl ℓ).b y n := by
  rw [← (A.pl ℓ).smulEq t 0, RFiltration.aux_zero_eq2]

include hm in
private theorem sum_one_div_factorization (a : ℝ) :
    ∑ ℓ : fn191 m, fn253 m ℓ.1 / m.factorization ℓ.1 * (m.factorization ℓ.1 * a) ^ 2 = a ^ 2 := by
  rw [← one_mul (a ^ 2), ← sum_one_mul_factorization hm, Finset.sum_mul]
  refine Finset.sum_congr rfl fun ℓ _ => ?_
  field_simp [(zero_lt_factorization_one ℓ).ne']

include hm in
private theorem dist_le_dist2 (y y' : A.M.F) : dist (eq55 y : PiLpEqGt A m) (eq55 y') ≤ dist y y' := by
  refine le_of_sq_le_sq ?_ dist_nonneg
  rw [dist_pow_eq_integral_pow, ← sum_one_div_factorization hm]
  refine Finset.sum_le_sum fun ℓ _ => mul_le_mul_of_nonneg_left (pow_le_pow_left₀ dist_nonneg ?_ 2)
    (div_pos (zero_lt_one2 ℓ) (zero_lt_factorization_one ℓ)).le
  exact (((A.pl ℓ.1).of_dist_le _ _).1.trans (RFiltration.dist_average_le_dist_average (A.pl ℓ.1).totalOf_eq_one _ _)).trans_eq (MetricCone.dist_smul_eq_mul_dist _ y y')

include hm in
private theorem dist_piLp_eqEq_eq (y : A.M.F) : dist (eq55 y : PiLpEqGt A m) eqEq16 = MetricCone.nrm y.average2 := by
  rw [← sq_eq_sq₀ dist_nonneg (MetricCone.zero_le_nrm _), dist_pow_eq_integral_pow, ← sum_one_div_factorization hm]
  refine Finset.sum_congr rfl fun ℓ _ => ?_
  simp only [eq55, eqEq16, coordOf_eq, Place2.dist_eq_nrm_average, RFiltration.smul_average_eq_smul, MetricCone.nrm_smul_eq_mul_nrm, NNReal.coe_natCast]

include hm in
private theorem sub8 (y y' : A.M.F) (p q : PiLpEqGt A m) :
    (b y p - b y' p) - (b y q - b y' q) ≤ dist y y' * dist p q := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (sum_dist_dist hm p q) dist_nonneg)
  simp only [b, ← Finset.sum_sub_distrib, ← mul_sub, Finset.mul_sum, mul_left_comm (dist y y')]
  refine Finset.sum_le_sum fun ℓ _ => mul_le_mul_of_nonneg_left ?_ (zero_le18 _ _)
  exact (le_of_abs_le (((A.pl ℓ.1).of_dist_le y y').2.2.2.2 _ _ (p.one_coordOf_eq_zero ℓ) (q.one_coordOf_eq_zero ℓ))).trans
    (mul_le_mul_of_nonneg_right (RFiltration.dist_average_le_dist_average (A.pl ℓ.1).totalOf_eq_one _ _) dist_nonneg)

include hm in
private theorem inner_Le (y z : A.M.F) : MetricCone.inner_ y.average2 z.average2 ≤ b y (eq55 z : PiLpEqGt A m) := by
  rw [← one_mul (MetricCone.inner_ _ _), ← sum_one_mul_factorization hm, Finset.sum_mul]
  refine Finset.sum_le_sum fun ℓ _ => ?_
  have h6 := ((A.pl ℓ.1).dist_pow_le_dist_of_inner__average y ((m.factorization ℓ.1 : ℝ≥0) • z)).1
  rw [RFiltration.smul_average_eq_smul, MetricCone.inner__smul_eq_mul_inner_2, NNReal.coe_natCast] at h6
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left h6 (zero_le18 _ _)

include hm in
private theorem dist_pow_le_dist_pow (y : A.M.F) (p : PiLpEqGt A m) :
    dist p (eq55 y) ^ 2 ≤ dist p eqEq16 ^ 2 + MetricCone.nrm y ^ 2 - 2 * b y p := by
  rw [dist_pow_eq_integral_pow, dist_pow_eq_integral_pow, ← sum_one_div_factorization hm (MetricCone.nrm y), b, Finset.mul_sum, ← Finset.sum_add_distrib,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun ℓ _ => ?_
  have h6 := ((A.pl ℓ.1).dist_pow_le_dist_of_inner__average ((m.factorization ℓ.1 : ℝ≥0) • y) 0).2 _ (p.one_coordOf_eq_zero ℓ)
  have average2 := pow_le_pow_left₀ (MetricCone.zero_le_nrm _)
    (RFiltration.nrm_average_le (A.pl ℓ.1).totalOf_eq_one ((m.factorization ℓ.1 : ℝ≥0) • y)) 2
  rw [smul_eq_mul6, NNReal.coe_natCast] at h6
  rw [MetricCone.nrm_smul_eq_mul_nrm, NNReal.coe_natCast] at average2
  refine (mul_le_mul_of_nonneg_left (h6.trans (sub_le_sub_right (add_le_add_right average2 _) _))
    (div_pos (zero_lt_one2 ℓ) (zero_lt_factorization_one ℓ)).le).trans_eq ?_
  simp only [eqEq16, coordOf_eq]
  field_simp [(zero_lt_factorization_one ℓ).ne']

private theorem smul_eq_smul39 (g : RenamingGroup) (y : A.M.F) : (eq55 (g • y) : PiLpEqGt A m) = g • eq55 y := ext fun ℓ => by
  refine Eq.trans ?_ (A.smul_eq_smul39 ℓ.1 g ((m.factorization ℓ.1 : ℝ≥0) • y) 0 PosPath.o).1
  rw [FieldSystem.eqEq_smul_eq_smul]
  rfl

private theorem memIcc (y : A.M.F) : Convexity.MemIccZeroOneSub (b y : PiLpEqGt A m → ℝ) := fun p q t ht => by
  simp only [b, Finset.mul_sum, ← Finset.sum_add_distrib, geodPt_coordOf_eq_geodPt _ _ ht, mul_left_comm _ (fn253 m _), ← mul_add]
  exact Finset.sum_le_sum fun ℓ _ => mul_le_mul_of_nonneg_left ((A.pl ℓ.1).memIcc y _ _ t ht) (zero_le18 _ _)

private theorem eqZero (y : A.M.F) : b y (eqEq16 : PiLpEqGt A m) = 0 :=
  Finset.sum_eq_zero fun ℓ _ => mul_eq_zero_of_right _ ((A.pl ℓ.1).eq_zero91 y)

private theorem smulEq (t : ℝ≥0) (y : A.M.F) (p : PiLpEqGt A m) : b (t • y) p = t * b y p := by
  simp only [b, smul_eq_mul6, Finset.mul_sum, mul_left_comm]

private theorem field154 (g : RenamingGroup) (y : A.M.F) (p : PiLpEqGt A m) : b (g • y) (g • p) = b y p :=
  Finset.sum_congr rfl fun ℓ _ => congrArg _ (A.smul_eq_smul39 ℓ.1 g 0 y _).2
end PiLpEqGt

def eq9 (m : ℕ) : Struct62 A :=
  { P := PiLpEqGt A m, o := .eqEq16, renamingGroupSmulEq := PiLpEqGt.smul_eqEq_piLp_eq, ν := PiLpEqGt.eq55, b := PiLpEqGt.b }

theorem struct62 {m : ℕ} (hm : 2 ≤ m) : (eq9 A m).Struct52 where
  smulEqSmul2 := PiLpEqGt.smul_eq_smul39
  distLeDist := PiLpEqGt.dist_le_dist2 hm
  distEq := PiLpEqGt.dist_piLp_eqEq_eq hm
  memIcc := PiLpEqGt.memIcc
  eqZero := PiLpEqGt.eqZero (A := A) (m := m)
  smulEq := PiLpEqGt.smulEq
  smul3 := PiLpEqGt.field154
  sub8 := PiLpEqGt.sub8 hm
  inner_Le := PiLpEqGt.inner_Le hm
  distPowLeDistPow := PiLpEqGt.dist_pow_le_dist_pow hm

end CoreLib.NSAbsFinEq.NSMemAbsEq
