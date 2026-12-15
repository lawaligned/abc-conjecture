import Arithmetic.ExplicitBounds.SubspaceTheorem.SumMapRingHomAlgFin
import Arithmetic.ExplicitBounds.SubspaceTheorem.FactPrime14
import Arithmetic.CoreLib.JetTheory.TruncateDepMapDep
import Arithmetic.CoreLib.JetTheory.TheoremVarTDep
import Support.NSAux.Eq.TeichmullerMulCoeffEqPowMulCoeff
section

noncomputable section
namespace ExplicitBounds2.SubspaceTheorem2
open CoreLib.JetTheory.Jet MvPolynomial

abbrev AlgFinAdd (K : Type) [Field K] (m N : ℕ) : Type := Alg K fun _ : Fin (N + 1) => m + 1

abbrev AlgFinEq (K : Type) [Field K] (m N : ℕ) : Type := Alg (AlgFinAdd K m N) fun _ : Fin N => m + 1

def zeroSucc_posDef (m N : ℕ) : VarT fun _ : Fin (N + 1) => m + 1 := ⟨(0, 0), Nat.succ_pos m⟩

def weightVarTEqGtPow (p : ℕ) {ι : Type} {dep : ι → ℕ} (J : Mon dep) : ℕ :=
  Finsupp.weight (fun v : VarT dep => p ^ v.1.2) J

section
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K]

theorem weightVar_eq_wdeg_one {ι : Type} {m : ℕ} (a : Mon fun _ : ι => m + 1) :
    (weightVarTEqGtPow p a : ℝ) = wdeg p 1 a * (p : ℝ) ^ m := by
  have hp : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  induction a using Finsupp.induction_linear with
  | zero => simp [weightVarTEqGtPow, wdeg]
  | add a b ha hb =>
    have h1 : weightVarTEqGtPow p (a + b) = weightVarTEqGtPow p a + weightVarTEqGtPow p b := map_add _ _ _
    have h2 : wdeg p 1 (a + b) = wdeg p 1 a + wdeg p 1 b := map_add _ _ _
    rw [h1, h2, Nat.cast_add, ha, hb]
    ring
  | single v k =>
    simp only [weightVarTEqGtPow, wdeg, Finsupp.weight_single, smul_eq_mul, nsmul_eq_mul, Pi.one_apply,
        one_mul, varWt]
    push_cast
    field_simp
    ring

theorem eq_gt_teichmuller_alg {ι : Type} {dep : ι → ℕ} {B : Type} [CommRing B] [Algebra
    K B]
    (c : B) (J : Mon dep) :
    ev K dep (fun l => WittVector.teichmuller p (C c : Alg B dep) * genPt p dep B l) (monomial J 1) =
      C (c ^ weightVarTEqGtPow p J) * monomial J 1 := by
  induction J using Finsupp.induction_linear with
  | zero => simp [weightVarTEqGtPow]
  | add a b ha hb =>
    have hK : (monomial (a + b) 1 : Alg K dep) = monomial a 1 * monomial b 1 := by
        rw [monomial_mul, one_mul]
    have h : (monomial (a + b) 1 : Alg B dep) = monomial a 1 * monomial b 1 := by
        rw [monomial_mul, one_mul]
    have hw : weightVarTEqGtPow p (a + b) = weightVarTEqGtPow p a + weightVarTEqGtPow p b := map_add _ _ _
    rw [hK, h, map_mul, ha, hb, hw, pow_add, map_mul]
    ring
  | single v k =>
    rw [← X_pow_eq_monomial, ← X_pow_eq_monomial]
    simp only [map_pow, eq_one_coeff_one]
    rw [NSAux32.teichmuller_mul_coeff_eq_pow_mul_coeff, NSEq13.genPt_one_coeff_one_eq]
    simp only [weightVarTEqGtPow, Finsupp.weight_single, smul_eq_mul, map_pow]
    ring

theorem truncate_add_one_map_fin_eq_gt {N m : ℕ} {S : Type} [CommRing S] [Algebra K S]
    (fn221 : Matrix (Fin N) (Fin N) (WittVector p K)) (x : WittPt p (Fin N) S) (i : Fin N) :
    WittVector.truncate (m + 1)
        (WittPt.map (ev K (fun _ : Fin N => m + 1) x : (Alg K fun _ : Fin N => m + 1) →+* S)
          (sumMapRingHomAlgFin p K m N fn221) i) =
      WittVector.truncate (m + 1) (∑ j, WittVector.map (algebraMap K S) (fn221 i j) * x j) := by
  have hC : ∀ c : WittVector p K,
      WittVector.map (ev K (fun _ : Fin N => m + 1) x : (Alg K fun _ : Fin N => m + 1) →+* S)
        (WittVector.map (C : K →+* Alg K fun _ : Fin N => m + 1) c) = WittVector.map (algebraMap K
            S) c := by
    intro c
    ext n
    simp only [WittVector.map_coeff, RingHom.coe_coe]
    exact (ev K (fun _ : Fin N => m + 1) x).commutes _
  simp only [WittPt.map, sumMapRingHomAlgFin, map_sum, map_mul, hC]
  refine Finset.sum_congr rfl fun j _ => ?_
  congr 1
  exact truncate_dep_map_dep (K := K) (dep := fun _ : Fin N => m + 1) x j

theorem truncate_add_one_map_fin_add_one {N m : ℕ} {S : Type} [CommRing S] [Algebra K S] (e : Fin N → ℕ)
    (W : WittPt p (Fin (N + 1)) S) (i : Fin N) :
    WittVector.truncate (m + 1)
        (WittPt.map (ev K (fun _ : Fin (N + 1) => m + 1) W : (Alg K fun _ : Fin (N + 1) => m + 1) →+* S)
          (genPtFinAdd p K m N e) i) =
      WittVector.truncate (m + 1) (W 0 ^ e i * W i.succ) := by
  simp only [WittPt.map, genPtFinAdd, map_mul, map_pow]
  congr 1
  · exact congrArg (· ^ e i) (truncate_dep_map_dep (K := K) (dep := fun _ : Fin (N + 1) => m + 1) W 0)
  · exact truncate_dep_map_dep (K := K) (dep := fun _ : Fin (N + 1) => m + 1) W i.succ

end

theorem factPrime17 : FactPrimeField16 := by
  intro p _ K _ _ N r₁ m c fn221 e P σ x2 he hQ I hI
  have hp : (0 : ℝ) < (p : ℝ) ^ m := pow_pos (by exact_mod_cast (Fact.out : p.Prime).pos) m
  set R := (m + 1) * r₁ with hR
  set k := ⌈σ * (p : ℝ) ^ m⌉₊
  set t : AlgFinAdd K m N := X (zeroSucc_posDef m N) with ht
  set Q : AlgFinAdd K m N := ev K _ (genPtFinAdd p K m N e) (ev K _ (sumMapRingHomAlgFin p K m N fn221) P) with h6
  have hQa : Q ∈ Ideal.span ((fun s => monomial s (1 : K)) '' {Finsupp.single (zeroSucc_posDef m N) k}) := by
    rw [mem_ideal_span_monomial_image]
    rw [restrictSupportAbsLeZeroSucc_pos, mem_restrictSupport_iff] at hQ
    intro a ha
    refine ⟨_, rfl, Finsupp.single_le_iff.2 (Nat.ceil_le.2 ?_)⟩
    have h := hQ (Finset.mem_coe.2 ha)
    exact (le_div_iff₀ hp).1 h
  set ι₀ : AlgFinAdd K m N →ₐ[K] AlgFinEq K m N := IsScalarTower.toAlgHom K _ _
  have h8 : ∀ b, ι₀ b = C b := fun b => rfl
  set h9 : WittVector p (AlgFinEq K m N) :=
    WittVector.map (ι₀ : AlgFinAdd K m N →+* AlgFinEq K m N) (genPt p (fun _ : Fin (N + 1) => m + 1) K
        0) with h10
  set x3 : Fin N → WittVector p (AlgFinEq K m N) := fun j =>
    WittVector.map (ι₀ : AlgFinAdd K m N →+* AlgFinEq K m N) (genPt p (fun _ : Fin (N + 1) => m + 1) K
        j.succ)
  set τ : WittVector p (AlgFinEq K m N) := WittVector.teichmuller p (ι₀ t) with hτ
  set centralizerRangeEq : Matrix (Fin N) (Fin N) (WittVector p (AlgFinEq K m N)) :=
    fn221.map (WittVector.map (algebraMap K (AlgFinEq K m N)))
  set ε : WittPt p (Fin N) (AlgFinEq K m N) := genPt p (fun _ : Fin N => m + 1) (AlgFinAdd K m N)
  set ε' : Fin N → WittVector p (AlgFinEq K m N) := Matrix.mulVec centralizerRangeEq⁻¹ ε with hε'
  set Y : Fin N → WittVector p (AlgFinEq K m N) := fun j =>
    x3 j + τ ^ ((m + 1) * (r₁ - e j)) * sumMemRangeTeichmullerCoeff p (m + 1) h9 ^ e j * ε' j with hY
  set W : WittPt p (Fin (N + 1)) (AlgFinEq K m N) := Fin.cons h9 Y
  set η : WittPt p (Fin N) (AlgFinEq K m N) := fun l =>
    WittVector.teichmuller p (C (t ^ R) : AlgFinEq K m N) * genPt p (fun _ : Fin N => m + 1) (AlgFinAdd K
        m N) l with hη
  set h11 : WittPt p (Fin N) (AlgFinEq K m N) :=
    WittPt.map (ev K (fun _ : Fin N => m + 1) (WittPt.map (ι₀ : AlgFinAdd K m N →+* AlgFinEq K m N) (genPtFinAdd p K
        m N e)) :
      (Alg K fun _ : Fin N => m + 1) →+* AlgFinEq K m N) (sumMapRingHomAlgFin p K m N fn221) with h14
  have h15 : h9.coeff 0 = ι₀ t := by
    rw [h10, WittVector.map_coeff, ht]
    exact congrArg _ (NSEq13.genPt_one_coeff_one_eq (p := p) (K := K) (zeroSucc_posDef m N))
  have h16 : WittVector.truncate (m + 1) h9 * WittVector.truncate (m + 1) (sumMemRangeTeichmullerCoeff p (m + 1)
      h9) =
      WittVector.truncate (m + 1) τ ^ (m + 1) := by
    rw [← map_mul, ← map_pow, NSEq13.truncate_eq_truncate_iff_lt_coeff_eq]
    intro j hj
    rw [factPrime122 p _ (m + 1) h9 j hj, h15, hτ]
  have hunit : IsUnit centralizerRangeEq.det := by
    have h : centralizerRangeEq.det = WittVector.map (algebraMap K (AlgFinEq K m N)) fn221.det := (RingHom.map_det _
        fn221).symm
    rw [h]
    exact (WittVector.isUnit_of_coeff_zero_ne_zero _ x2).map _
  have hinv : ∀ i, ∑ j, centralizerRangeEq i j * ε' j = ε i := by
    intro i
    have h : Matrix.mulVec centralizerRangeEq ε' = ε := by
      rw [hε', Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hunit, Matrix.one_mulVec]
    exact congrFun h i
  have arg18 : ∀ j, WittVector.truncate (m + 1) (h9 ^ e j * Y j) =
      WittVector.truncate (m + 1) (h9 ^ e j * x3 j) +
        WittVector.truncate (m + 1) (τ ^ R) * WittVector.truncate (m + 1) (ε' j) := by
    intro j
    have h17 : R = (m + 1) * e j + (m + 1) * (r₁ - e j) := by
      rw [hR, ← mul_add, Nat.add_sub_cancel' (he j)]
    have h18 : WittVector.truncate (m + 1) τ ^ R =
        (WittVector.truncate (m + 1) h9 * WittVector.truncate (m + 1) (sumMemRangeTeichmullerCoeff p (m + 1)
            h9)) ^ e j *
          WittVector.truncate (m + 1) τ ^ ((m + 1) * (r₁ - e j)) := by
      rw [h16, ← pow_mul, ← pow_add, ← h17]
    simp only [hY, mul_add, map_add, map_mul, map_pow]
    rw [h18]
    ring
  have h18 : WittVector.teichmuller p (C (t ^ R) : AlgFinEq K m N) = τ ^ R := by
    have h : (C (t ^ R) : AlgFinEq K m N) = ι₀ t ^ R := by rw [h8, map_pow]
    rw [h, map_pow]
  have h19 : ∀ i, WittVector.truncate (m + 1)
      (WittPt.map (ev K (fun _ : Fin N => m + 1)
        (WittPt.map (ev K (fun _ : Fin (N + 1) => m + 1) W : AlgFinAdd K m N →+* AlgFinEq K m N) (genPtFinAdd p
            K m N e)) :
          (Alg K fun _ : Fin N => m + 1) →+* AlgFinEq K m N) (sumMapRingHomAlgFin p K m N fn221) i) =
      WittVector.truncate (m + 1) ((h11 + η) i) := by
    intro i
    have hz : WittVector.truncate (m + 1) (h11 i) =
        ∑ j, WittVector.truncate (m + 1) (centralizerRangeEq i j) * WittVector.truncate (m + 1) (h9 ^ e j * x3
            j) := by
      rw [h14, truncate_add_one_map_fin_eq_gt, map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_mul]
      congr 1
      simp only [WittPt.map, genPtFinAdd, map_mul, map_pow]
      rfl
    have h20 : η i = τ ^ R * ε i := by rw [hη, h18]
    calc _ = ∑ j, WittVector.truncate (m + 1) (centralizerRangeEq i j) * WittVector.truncate (m + 1) (h9 ^ e j * Y
           j) := by
          rw [truncate_add_one_map_fin_eq_gt, map_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [map_mul, truncate_add_one_map_fin_add_one]
          rfl
      _ = ∑ j, (WittVector.truncate (m + 1) (centralizerRangeEq i j) * WittVector.truncate (m + 1) (h9 ^ e j * x3
          j) +
            WittVector.truncate (m + 1) (τ ^ R) *
              (WittVector.truncate (m + 1) (centralizerRangeEq i j) * WittVector.truncate (m + 1) (ε' j))) := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [arg18 j]
          ring
      _ = WittVector.truncate (m + 1) ((h11 + η) i) := by
          rw [Pi.add_apply, map_add, hz, h20, map_mul, ← hinv i, map_sum, Finset.sum_add_distrib,
              Finset.mul_sum]
          simp only [map_mul]
  have hG : ev K (fun _ : Fin (N + 1) => m + 1) W Q = ev K (fun _ : Fin N => m + 1) (h11 + η) P := by
    rw [h6, eq_map_ringHom, eq_map_ringHom]
    exact DFunLike.congr_fun (eq152 h19) P
  have hgen : ev K (fun _ : Fin (N + 1) => m + 1) W (monomial (Finsupp.single (zeroSucc_posDef m N) k) 1) =
      C (monomial (Finsupp.single (zeroSucc_posDef m N) k) 1) := by
    rw [← X_pow_eq_monomial, map_pow, map_pow, eq_one_coeff_one]
    congr 1
  have h22 : ev K (fun _ : Fin N => m + 1) (h11 + η) P ∈
      Ideal.map (C : AlgFinAdd K m N →+* AlgFinEq K m N)
        (Ideal.span ((fun s => monomial s (1 : K)) '' {Finsupp.single (zeroSucc_posDef m N) k})) := by
    have h24 : ev K (fun _ : Fin (N + 1) => m + 1) W Q ∈
        Ideal.map (C : AlgFinAdd K m N →+* AlgFinEq K m N)
          (Ideal.span ((fun s => monomial s (1 : K)) '' {Finsupp.single (zeroSucc_posDef m N) k})) := by
      have hQs : Q ∈ Ideal.span {(monomial (Finsupp.single (zeroSucc_posDef m N) k) 1 : AlgFinAdd K m N)} := by
        rw [← Set.image_singleton (f := fun s => monomial s (1 : K))]
        exact hQa
      obtain ⟨f, hf⟩ := Ideal.mem_span_singleton'.1 hQs
      rw [show Q = f * monomial (Finsupp.single (zeroSucc_posDef m N) k) 1 from hf.symm, map_mul, hgen]
      exact Ideal.mul_mem_left _ _ (Ideal.mem_map_of_mem _ (Ideal.subset_span ⟨_, rfl, rfl⟩))
    exact hG ▸ h24
  have h25 : ∀ J, ev K (fun _ : Fin N => m + 1) h11 (D p K J P) =
      ι₀ (ev K _ (genPtFinAdd p K m N e) (ev K _ (sumMapRingHomAlgFin p K m N fn221) (D p K J P))) := by
    intro J
    rw [eq_map_ringHom ι₀ (genPtFinAdd p K m N e), eq_map_ringHom]
  have h26 : ∀ J, ev K (fun _ : Fin N => m + 1) h11 (D p K J P) * ev K _ η (monomial J 1) =
      monomial J (ev K _ (genPtFinAdd p K m N e) (ev K _ (sumMapRingHomAlgFin p K m N fn221) (D p K J P)) *
        (t ^ R) ^ weightVarTEqGtPow p J) := by
    intro J
    rw [h25, hη, eq_gt_teichmuller_alg, h8, ← mul_assoc, ← map_mul, C_mul_monomial,
        mul_one]
  have h27 : (ev K (fun _ : Fin N => m + 1) (h11 + η) P).coeff I =
      ev K _ (genPtFinAdd p K m N e) (ev K _ (sumMapRingHomAlgFin p K m N fn221) (D p K I P)) * (t ^
          R) ^ weightVarTEqGtPow p I := by
    rw [mul_mul h11 η P (Finset.subset_insert I _), coeff_sum]
    simp only [h26, coeff_monomial, Finset.sum_ite_eq', Finset.mem_insert_self, if_true]
  have h28 := MvPolynomial.mem_map_C_iff.1 h22 I
  rw [h27, mem_ideal_span_monomial_image] at h28
  rw [restrictSupportAbsLeZeroSucc_pos, mem_restrictSupport_iff]
  intro a ha
  have hmem : a + Finsupp.single (zeroSucc_posDef m N) (R * weightVarTEqGtPow p I) ∈
      (ev K _ (genPtFinAdd p K m N e) (ev K _ (sumMapRingHomAlgFin p K m N fn221) (D p K I P)) *
        (t ^ R) ^ weightVarTEqGtPow p I).support := by
    rw [mem_support_iff, ← pow_mul, ht, X_pow_eq_monomial, coeff_mul_monomial, mul_one]
    exact mem_support_iff.1 ha
  obtain ⟨s, hs, hle⟩ := h28 _ hmem
  rw [Set.mem_singleton_iff] at hs
  subst hs
  have hk' : k ≤ a (zeroSucc_posDef m N) + R * weightVarTEqGtPow p I := by
    simpa using Finsupp.single_le_iff.1 hle
  have h1 : σ * (p : ℝ) ^ m ≤ k := Nat.le_ceil _
  have h2 : (k : ℝ) ≤ a (zeroSucc_posDef m N) + ((m : ℝ) + 1) * r₁ * (wdeg p 1 I * (p : ℝ) ^ m) := by
    have h := (Nat.cast_le (α := ℝ)).2 hk'
    rw [Nat.cast_add, Nat.cast_mul, weightVar_eq_wdeg_one, hR] at h
    push_cast at h
    linarith
  have h29 : ((m : ℝ) + 1) * r₁ * wdeg p 1 I ≤ (m + 1) * (r₁ + 1) * c := by
    have h0 : (0 : ℝ) ≤ ((m : ℝ) + 1) * r₁ := by positivity
    calc ((m : ℝ) + 1) * r₁ * wdeg p 1 I ≤ ((m : ℝ) + 1) * r₁ * c := mul_le_mul_of_nonneg_left hI h0
      _ ≤ _ := by nlinarith
  change _ ≤ (a (zeroSucc_posDef m N) : ℝ) / (p : ℝ) ^ m
  rw [le_div_iff₀ hp]
  nlinarith [mul_le_mul_of_nonneg_right h29 hp.le]

end ExplicitBounds2.SubspaceTheorem2
