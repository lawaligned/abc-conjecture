module

public import Arithmetic.CoreLib.DegreeFn.DataFinStructMul
public import Arithmetic.CoreLib.DegreeFn.StructBoxProd
import Arithmetic.CoreLib.NSAbsLeBinary.SumMemRangeMulProdOneBoxProdPowSub
import Arithmetic.CoreLib.NSAbsLeBinary.SumMemPadicValIntMul
import Arithmetic.CoreLib.RFiltration.AverageEqZero

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace CoreLib
open MetricCone Convexity
namespace DegreeFn
open GlobalSystem
variable {A : GlobalSystem} (d : DegreeFn A) (C : ℝ)

def _root_.CoreLib.sumMemPadicValInt (s : Finset Nat.Primes) (u : ℤ) : ℝ := ∑ ℓ ∈ s, padicValInt ℓ u * Real.log ℓ

def DataFinStructFin : Prop :=
  ∀ {k} (E : Data2FinImpMatrixFin A k) (p : ℤ × ℤ) (ν : Struct24 A) (𝔓 : Fin k → Finset Nat.Primes), IsCoprime p.1 p.2 →
    E.Pred49 (oneNamespaceGlobalSystem p) → (Pairwise fun v w => Disjoint (𝔓 v) (𝔓 w)) → (∀ v, Disjoint (𝔓 v) ν.supp) →
    (d.degAddSum ν (E.fn138 (2 * E.eq_add)) + ht p * (nrm (E.eq20 (oneNamespaceGlobalSystem p)) ^ 2 - E.eq_add ^ 2) +
        (E.eq_add + (E.eq20 (oneNamespaceGlobalSystem p)).average) * ∑ v, (E.R v - (E.z v).average) * sumMemPadicValInt (𝔓 v) (E.u v p) -
        C * E.eq_add ^ 2 * Real.log (2 * E.eq_add) ≤
      ∑ v, ∑ ℓ ∈ 𝔓 v, A.logMulPadicValInt ℓ (E.u v p) (E.eq20 (oneNamespaceGlobalSystem p)) (E.z v) - d.subSumMem ν (E.eq20 (oneNamespaceGlobalSystem p))) ∧
    ∀ v₀, E.field40 v₀ = 1 → p.1.natAbs < p.2.natAbs →
      d.degAddSum ν (E.fn138 (2 * E.eq_add)) + ht p * (nrm (E.eq20 (oneNamespaceGlobalSystem p)) ^ 2 - E.eq_add ^ 2) +
        (E.eq_add + (E.eq20 (oneNamespaceGlobalSystem p)).average) * (∑ v, (E.R v - (E.z v).average) * sumMemPadicValInt (𝔓 v) (E.u v p) +
          (E.R v₀ - (E.z v₀).average) * Real.log |((p.2 / p.1 : ℚ) : ℝ)|) - C * E.eq_add ^ 2 * Real.log (2 * E.eq_add) ≤
      ∑ v, ∑ ℓ ∈ 𝔓 v, A.logMulPadicValInt ℓ (E.u v p) (E.eq20 (oneNamespaceGlobalSystem p)) (E.z v) +
        d.fn229 (E.eq20 (oneNamespaceGlobalSystem p)) (E.z v₀) E.eq_add (E.R v₀) (p.2 / p.1) - d.subSumMem ν (E.eq20 (oneNamespaceGlobalSystem p))

private theorem zero_le_log_mul2 (n : ℕ) : 0 ≤ Real.log (2 * n) := by
  exact_mod_cast Real.log_natCast_nonneg (2 * n)

theorem dataFin5 : ∀ᶠ C in atTop, d.DataFinStructFin C := by
  filter_upwards [eventually_ge_atTop 200] with C hC k E p ν 𝔓 hc hp hd hν
  have mul_mul_add := mul_le_mul_of_nonneg_right hC (mul_nonneg (sq_nonneg (E.eq_add : ℝ)) (zero_le_log_mul2 E.eq_add))
  refine ⟨?_, fun v fn94 h => ?_⟩
  · have sum := NSAbsLeBinary.sum_le7 d E ν hc hp hd hν (fun _ => 0) fun _ => NSAbsLeBinary.add_one_binaryMonomials_add d E hc hp
    rw [Finset.sum_const_zero] at sum
    simp only [sumMemPadicValInt]
    linarith
  · have sum := NSAbsLeBinary.sum_le7 d E ν hc hp hd hν _ fun _ => NSAbsLeBinary.add_one_binaryMonomials_add_one_le_mul d E hp fn94 h
    rw [NSAbsLeBinary.sum_mem_range_mul_prodOne_boxProd_powSub d (NSAbsLeBinary.integralIn13 E hp)] at sum
    simp only [sumMemPadicValInt]
    linarith

section Sec129
variable {k : ℕ} (E : Data2FinImpMatrixFin A k) {p : ℤ × ℤ}

private theorem abs_field_abs_le (v : Fin k) (i j : Fin 2) : |E.field40 v i j| ≤ E.H := by
  rw [← Int.natCast_natAbs, Nat.cast_le]
  exact (Finset.le_sup (f := fun q : Fin 2 × Fin 2 => (E.field40 v q.1 q.2).natAbs) (Finset.mem_univ (i, j))).trans
    (E.bound v)

private theorem one_le13 (v : Fin k) : 1 ≤ E.H := by
  by_contra h
  have zero : E.field40 v = 0 := by
    ext i j
    exact abs_nonpos_iff.1 ((abs_field_abs_le E v i j).trans (by omega))
  simpa [zero] using E.one v

private theorem eqAdd_eq_zero_or_one_le_eqAdd : E.eq_add = 0 ∨ (1 : ℝ) ≤ E.eq_add ∧ (1 : ℝ) ≤ E.H := by
  refine E.eq_add.eq_zero_or_pos.imp_right fun h => ?_
  obtain ⟨v, -, -⟩ := Finset.exists_ne_zero_of_sum_ne_zero h.ne'
  exact ⟨by exact_mod_cast h, by exact_mod_cast one_le13 E v⟩

private theorem aux82 {a b c e H N : ℤ} (ha : |a| ≤ H) (hb : |b| ≤ N) (hc : |c| ≤ H) (he : |e| ≤ N) :
    |a * b + c * e| ≤ 2 * H * N := by
  have hH := (abs_nonneg a).trans ha
  have h₁ := mul_le_mul ha hb (abs_nonneg _) hH
  have h₂ := mul_le_mul hc he (abs_nonneg _) hH
  have h₃ := abs_add_le (a * b) (c * e)
  rw [abs_mul, abs_mul] at h₃
  linarith

private theorem log_abs_le_add_log_mul (hc : IsCoprime p.1 p.2) (hp : E.Pred49 (oneNamespaceGlobalSystem p)) (v : Fin k) :
    Real.log |(E.u v p : ℝ)| ≤ ht p + Real.log (2 * E.H) := by
  have hN : (0 : ℝ) < (max p.1.natAbs p.2.natAbs : ℕ) := by exact_mod_cast NSAbsLeBinary.one_le_max_one hc
  have hH : (0 : ℝ) < E.H := by exact_mod_cast one_le13 E v
  have le : |E.u v p| ≤ 2 * E.H * (max p.1.natAbs p.2.natAbs : ℕ) :=
    aux82 (abs_field_abs_le E v 0 0) (by rw [← Int.natCast_natAbs]; omega) (abs_field_abs_le E v 0 1)
      (by rw [← Int.natCast_natAbs]; omega)
  rw [ht, add_comm, ← Real.log_mul (by positivity) hN.ne']
  exact Real.log_le_log (abs_pos.2 (Int.cast_ne_zero.2 (NSAbsLeBinary.ne_zero45 E hp v)))
    (by simpa only [Int.cast_abs, Int.cast_mul, Int.cast_natCast, Int.cast_two] using (Int.cast_le (R := ℝ)).2 le)

private theorem dvd_of_pairwise_eq (hc : IsCoprime p.1 p.2) : Pairwise fun v w => ∃ D : ℤ, D ≠ 0 ∧
    Real.log |(D : ℝ)| ≤ 2 * Real.log (2 * E.H) ∧ ∀ m, m ∣ E.u v p → m ∣ E.u w p → m ∣ D := fun v w h => by
  have ne : E.field40 v 0 0 * E.field40 w 0 1 - E.field40 v 0 1 * E.field40 w 0 0 ≠ 0 := fun e => E.field16 h <| by
    simp only [E.cast, castMat, Matrix.map_apply]
    exact_mod_cast sub_eq_zero.1 e
  have le : |E.field40 v 0 0 * E.field40 w 0 1 - E.field40 v 0 1 * E.field40 w 0 0| ≤ (2 * E.H) ^ 2 := by
    have := aux82 (abs_field_abs_le E v 0 0) (abs_field_abs_le E w 0 1) (abs_field_abs_le E v 0 1)
      ((abs_neg _).trans_le (abs_field_abs_le E w 0 0))
    rw [mul_neg, ← sub_eq_add_neg] at this
    nlinarith
  refine ⟨_, ne, ?_, fun m => NSAbsLeBinary.dvd_mul_sub_mul hc⟩
  rw [← Nat.cast_two (R := ℝ), ← Real.log_pow]
  exact Real.log_le_log (abs_pos.2 (Int.cast_ne_zero.2 ne)) (by exact_mod_cast le)

private theorem eq_gt_and_eq (hc : IsCoprime p.1 p.2) (hp : E.Pred49 (oneNamespaceGlobalSystem p)) :
    ∃ 𝔓 : Fin k → Finset Nat.Primes, (Pairwise fun v w => Disjoint (𝔓 v) (𝔓 w)) ∧ ∀ v,
      (∀ ℓ ∈ 𝔓 v, ((ℓ : ℕ) : ℤ) ∣ E.u v p) ∧
      Real.log |(E.u v p : ℝ)| - k * (2 * Real.log (2 * E.H)) ≤ sumMemPadicValInt (𝔓 v) (E.u v p) ∧
      ∀ y z, ∑ ℓ ∈ 𝔓 v, A.logMulPadicValInt ℓ (E.u v p) y z ≤
        A.mul2 (E.u v p) y z + k * (2 * Real.log (2 * E.H)) * (nrm z.average2 * nrm y.average2) := by
  classical
  obtain ⟨𝔓, 𝔔, hd, h⟩ := NSAbsLeBinary.eq_gt_and_eq (NSAbsLeBinary.ne_zero45 E hp)
    (mul_nonneg zero_le_two (zero_le_log_mul2 E.H)) (dvd_of_pairwise_eq E hc)
  refine ⟨𝔓, hd, fun v => ?_⟩
  obtain ⟨field101, mem, zeroLeMulThreshold⟩ := h v
  have all : ∀ ℓ : Nat.Primes, ((ℓ : ℕ) : ℤ) ∣ E.u v p → ℓ ∈ 𝔓 v ∪ 𝔔 v := fun ℓ hℓ =>
    Finset.mem_union.2 ((mem ℓ).1 hℓ)
  refine ⟨fun ℓ hℓ => (mem ℓ).2 (.inl hℓ), ?_, fun y z => ?_⟩
  · rw [← NSAbsLeBinary.sum_mem_padicValInt_mul all, Finset.sum_union field101, sumMemPadicValInt]
    linarith
  · have low := Finset.sum_le_sum fun ℓ (_ : ℓ ∈ 𝔔 v) => (neg_le_abs _).trans (NSAbsLeBinary.aux376 ℓ (E.u v p) y z)
    rw [Finset.sum_neg_distrib, ← Finset.sum_mul] at low
    rw [mul_eq_sum_mem_logMul (NSAbsLeBinary.ne_zero45 E hp v) y z _ all, Finset.sum_union field101]
    linarith [mul_le_mul_of_nonneg_right zeroLeMulThreshold (mul_nonneg (zero_le_nrm z.average2) (zero_le_nrm y.average2))]

variable {d C} in
private theorem DataFinStructMul.sub_sum_subSum_sub_mul_eqAdd_pow (h : d.DataFinStructMul C) (ν : Struct24 A) :
    -∑ v, d.subSumMem ν (E.z v) - 4 * C * (E.eq_add ^ 2 * Real.log (2 * E.H) + E.eq_add ^ 2 * Real.log (2 * E.eq_add)) ≤
      d.degAddSum ν (E.fn138 (2 * E.eq_add)) := by
  refine le_of_eq_of_le ?_ (h E ν _ le_rfl)
  rw [Finset.sum_neg_distrib, Nat.cast_mul, Nat.cast_two]
  rcases eqAdd_eq_zero_or_one_le_eqAdd E with h₀ | ⟨hR, hH⟩
  · simp [h₀]
  · rw [Real.log_mul (x := 2 * E.H) (by positivity) (by positivity)]
    ring

private theorem mul_nrm_oneNamespace_average_pow_sub_mul (hp : E.Pred49 (oneNamespaceGlobalSystem p)) {R : ℕ} (hR : ∀ v, E.R v = R) (t : ℝ) {ln δ : Fin k → ℝ}
    (hδ : ∀ v, 0 ≤ δ v) (h : ∀ v, t - δ v ≤ ln v) :
    t * nrm (E.eq20 (oneNamespaceGlobalSystem p)).average2 ^ 2 - 4 * k * R ^ 2 * ∑ v, δ v ≤ t * (nrm (E.eq20 (oneNamespaceGlobalSystem p)) ^ 2 - E.eq_add ^ 2) +
      (E.eq_add + (E.eq20 (oneNamespaceGlobalSystem p)).average) * ∑ v, (E.R v - (E.z v).average) * ln v := by
  have eq_add : (E.eq_add : ℝ) = k * R := by simp [ProjLine.Data2.eq_add, hR]
  have inner : t * (E.eq_add - (E.eq20 (oneNamespaceGlobalSystem p)).average) - 2 * R * ∑ v, δ v ≤ ∑ v, (E.R v - (E.z v).average) * ln v := by
    rw [NSAbsLeBinary.average_eq_sum_average E hp, ProjLine.Data2.eq_add, Nat.cast_sum, ← Finset.sum_sub_distrib, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun v _ => ?_
    obtain ⟨low, high⟩ := abs_le.1 (NSAbsLeBinary.abs_average_abs_le (E.int v))
    have := mul_le_mul_of_nonneg_left (h v) (sub_nonneg.2 high)
    have := mul_le_mul_of_nonneg_right low (hδ v)
    rw [← hR v]
    linarith
  obtain ⟨low, high⟩ := abs_le.1 (NSAbsLeBinary.abs_average_abs_le (NSAbsLeBinary.integralIn13 E hp))
  have hyperfilterDefTheoremImp := mul_le_mul_of_nonneg_left inner (neg_le_iff_add_nonneg'.1 low)
  have range := mul_le_mul_of_nonneg_right high
    (mul_nonneg R.cast_nonneg (Finset.sum_nonneg fun v (_ : v ∈ Finset.univ) => hδ v))
  rw [RFiltration.nrm_average_pow_eq (show totalOf (A.M.Sub Unit) = 1 from A.mass)]
  rw [eq_add] at hyperfilterDefTheoremImp range ⊢
  linarith
end Sec129

theorem dataFin3 : ∀ᶠ C in atTop, d.DataFinIsCoprimeOne C := by
  obtain ⟨C₁, fn231, h₁⟩ := (d.dataFin8.and (eventually_ge_atTop 0)).exists
  obtain ⟨C₂, star, h₂⟩ := (d.dataFin5.and (eventually_ge_atTop 0)).exists
  filter_upwards [eventually_ge_atTop (8 * C₁ + C₂)] with C hC k E p hc hp
  have low := fn231.sub_sum_subSum_sub_mul_eqAdd_pow E (Struct24.triv A)
  have main := (star E p (Struct24.triv A) (fun _ => ∅) hc hp (fun _ _ _ => by simp) fun _ => by simp).1
  have height := mul_nonneg (Real.log_natCast_nonneg (max p.1.natAbs p.2.natAbs)) (sq_nonneg (nrm (E.eq20 (oneNamespaceGlobalSystem p))))
  simp only [sumMemPadicValInt, Finset.sum_empty, mul_zero, Finset.sum_const_zero, subSum_triv_eq] at low main
  rw [← ht] at height
  rcases eqAdd_eq_zero_or_one_le_eqAdd E with h₀ | ⟨hR, hH⟩
  · simp only [h₀, Nat.cast_zero] at low main ⊢
    linarith
  have h6 : Real.log (2 * E.H) ≤ Real.log (2 * E.H * E.eq_add) := Real.log_le_log (by positivity) (by nlinarith)
  have h8 : Real.log (2 * E.eq_add) ≤ Real.log (2 * E.H * E.eq_add) := Real.log_le_log (by positivity) (by nlinarith)
  have sq := sq_nonneg (E.eq_add : ℝ)
  linarith [mul_le_mul_of_nonneg_left h6 (mul_nonneg h₁ sq), mul_le_mul_of_nonneg_left h8 (mul_nonneg h₁ sq),
    mul_le_mul_of_nonneg_left h8 (mul_nonneg h₂ sq),
    mul_le_mul_of_nonneg_right hC (mul_nonneg sq ((zero_le_log_mul2 E.eq_add).trans h8))]

private theorem mul_pow_mul_log_mul_add_mul {C C₁ C₂ : ℝ} (h₁ : 0 ≤ C₁) (h₂ : 0 ≤ C₂) (hC : 4 * C₁ + C₂ + 10 ≤ C) (k R H : ℕ) :
    4 * C₁ * ((k * R : ℕ) ^ 2 * Real.log (2 * H) + (k * R : ℕ) ^ 2 * Real.log (2 * (k * R : ℕ))) +
      C₂ * (k * R : ℕ) ^ 2 * Real.log (2 * (k * R : ℕ)) + 10 * (k ^ 3 * R ^ 2 * Real.log (2 * H)) ≤ mulPowMul C k R H := by
  have eqGt23 : (k : ℝ) ^ 2 ≤ k ^ 3 := by
    rw [pow_succ _ 2, sq]
    exact_mod_cast Nat.mul_le_mul_right k (Nat.le_mul_self k)
  have X := mul_nonneg (sq_nonneg (R : ℝ)) (zero_le_log_mul2 H)
  have Y := mul_nonneg (sq_nonneg ((k * R : ℕ) : ℝ)) (zero_le_log_mul2 (k * R))
  have X' := mul_nonneg (pow_nonneg k.cast_nonneg 3) X
  rw [mulPowMul, mul_assoc 2 (k : ℝ)]
  rw [Nat.cast_mul] at Y ⊢
  linarith [mul_le_mul_of_nonneg_right hC X', mul_le_mul_of_nonneg_right hC Y, mul_nonneg h₂ X',
    mul_le_mul_of_nonneg_right eqGt23 (mul_nonneg h₁ X)]

theorem dataFin4 : ∀ᶠ C in atTop, d.DataFinStructEq C := by
  obtain ⟨C₁, fn231, h₁⟩ := (d.dataFin8.and (eventually_ge_atTop 0)).exists
  obtain ⟨C₂, star, h₂⟩ := (d.dataFin5.and (eventually_ge_atTop 0)).exists
  filter_upwards [eventually_ge_atTop (4 * C₁ + C₂ + 10)] with C hC k E R p ν hR hc hp hν
  have eq_add : E.eq_add = k * R := by simp [ProjLine.Data2.eq_add, hR]
  obtain ⟨𝔓, hd, share⟩ := eq_gt_and_eq E hc hp
  obtain ⟨fin, inf⟩ := star E p ν 𝔓 hc hp hd fun v =>
    Finset.disjoint_left.2 fun ℓ hℓ x2 => hν ℓ x2 v ((share v).1 ℓ hℓ)
  have low := fn231.sub_sum_subSum_sub_mul_eqAdd_pow E ν
  have err := eq_add ▸ mul_pow_mul_log_mul_add_mul h₁ h₂ hC k R E.H
  have h6 := zero_le_log_mul2 E.H
  have h8 : ∀ v, nrm (E.z v).average2 * nrm (E.eq20 (oneNamespaceGlobalSystem p)).average2 ≤ k * R ^ 2 := fun v => by
    have := mul_le_mul (NSAbsLeBinary.nrm_average_le (E.int v)) (NSAbsLeBinary.nrm_average_le (NSAbsLeBinary.integralIn13 E hp)) (zero_le_nrm _) (by positivity)
    rw [hR, eq_add, Nat.cast_mul] at this
    linarith
  have x3 : ∑ v, ∑ ℓ ∈ 𝔓 v, A.logMulPadicValInt ℓ (E.u v p) (E.eq20 (oneNamespaceGlobalSystem p)) (E.z v) ≤
      ∑ v, A.mul2 (E.u v p) (E.eq20 (oneNamespaceGlobalSystem p)) (E.z v) + 2 * (k ^ 3 * R ^ 2 * Real.log (2 * E.H)) := by
    refine (Finset.sum_le_sum fun v _ => ((share v).2.2 _ _).trans (add_le_add_right
      (mul_le_mul_of_nonneg_left (h8 v) (by positivity)) _)).trans_eq ?_
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  have mid : ∀ ln f3 : Fin k → ℝ, (∀ v, 0 ≤ f3 v) →
      (∀ v, ht p - f3 v ≤ Real.log |(E.u v p : ℝ)| + ln v) →
      ht p * nrm (E.eq20 (oneNamespaceGlobalSystem p)).average2 ^ 2 - 4 * k * R ^ 2 * ∑ v, f3 v - 8 * (k ^ 3 * R ^ 2 * Real.log (2 * E.H)) ≤
        ht p * (nrm (E.eq20 (oneNamespaceGlobalSystem p)) ^ 2 - E.eq_add ^ 2) + (E.eq_add + (E.eq20 (oneNamespaceGlobalSystem p)).average) *
          (∑ v, (E.R v - (E.z v).average) * sumMemPadicValInt (𝔓 v) (E.u v p) + ∑ v, (E.R v - (E.z v).average) * ln v) := by
    intro ln f3 pos h
    have := mul_nrm_oneNamespace_average_pow_sub_mul E hp hR (ht p) (ln := fun v => sumMemPadicValInt (𝔓 v) (E.u v p) + ln v)
      (δ := fun v => f3 v + k * (2 * Real.log (2 * E.H))) (fun v => add_nonneg (pos v) (by positivity))
      fun v => by linarith [(share v).2.1, h v]
    simp only [mul_add (E.R _ - _ : ℝ), Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul] at this
    linarith
  have f3 : ∀ v, ht p - max (ht p - Real.log |(E.u v p : ℝ)|) 0 ≤ Real.log |(E.u v p : ℝ)| + 0 := fun v => by
    linarith [le_max_left (ht p - Real.log |(E.u v p : ℝ)|) 0]
  refine ⟨?_, fun v => ?_, fun v₀ fn94 h => ?_⟩
  · have := mid (fun _ => 0) _ (fun v => le_max_right _ 0) f3
    simp only [mul_zero, Finset.sum_const_zero, add_zero] at this
    linarith
  · have mul2 := (le_abs_self _).trans (aux283 (NSAbsLeBinary.ne_zero45 E hp v) (E.eq20 (oneNamespaceGlobalSystem p)) (E.z v))
    have err := mul_pow_mul_log_mul_add_mul (C := C) le_rfl le_rfl (by linarith) k R E.H
    have eqGt23 : (k : ℝ) ≤ k ^ 3 := by exact_mod_cast Nat.le_self_pow three_ne_zero k
    have X := mul_nonneg (sq_nonneg (R : ℝ)) h6
    linarith [mul_le_mul_of_nonneg_right (log_abs_le_add_log_mul E hc hp v)
        (mul_nonneg (zero_le_nrm (E.z v).average2) (zero_le_nrm (E.eq20 (oneNamespaceGlobalSystem p)).average2)),
      mul_le_mul_of_nonneg_left (h8 v) h6, mul_le_mul_of_nonneg_right eqGt23 X,
      mul_nonneg (pow_nonneg k.cast_nonneg 3) X]
  ·
    have node : ht p = Real.log |(E.u v₀ p : ℝ)| + Real.log |((p.2 / p.1 : ℚ) : ℝ)| := by
      have u : E.u v₀ p = p.1 := by simp [Data2FinImpMatrixFin.u, fn94]
      have h₁ : (p.1 : ℝ) ≠ 0 := Int.cast_ne_zero.2 (u ▸ NSAbsLeBinary.ne_zero45 E hp v₀)
      have h₂ : (p.2 : ℝ) ≠ 0 := Int.cast_ne_zero.2 (by omega)
      simp [u, NSAbsLeBinary.eq_log_abs h, Real.log_div h₂ h₁]
    have := mid (fun v => if v = v₀ then Real.log |((p.2 / p.1 : ℚ) : ℝ)| else 0)
      (fun v => if v ≠ v₀ then max (ht p - Real.log |(E.u v p : ℝ)|) 0 else 0) (fun v => by positivity) fun v => by
        by_cases e : v = v₀
        · simp [e, node]
        · simpa only [ne_eq, e, not_false_eq_true, ite_true, ite_false] using f3 v
    have main := inf v₀ fn94 h
    simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true, ← Finset.sum_filter] at this
    rw [show d.fn229 (E.eq20 (oneNamespaceGlobalSystem p)) (E.z v₀) (k * R) R = d.fn229 _ _ E.eq_add (E.R v₀) by rw [eq_add, hR]]
    linarith

end DegreeFn
end CoreLib
