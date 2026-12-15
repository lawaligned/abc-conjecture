import Arithmetic.ExplicitBounds.SubspaceTheorem.OneVariableDef
section

noncomputable section
namespace ExplicitBounds2.SubspaceTheorem2
open CoreLib CoreLib.JetTheory.Jet MvPolynomial

section Universal
variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] {ι : Type} (m : ℕ)

def eqGtTheoremFinSub {N : ℕ} (b : Fin (N - 1)) :
    WittVector p (MvPolynomial (Fin (N - 1) × ℕ) (Alg K fun _ : ι => m + 1)) :=
  WittVector.mk p fun k => X (b, k)

theorem map_sumMul_fin_sub {N : ℕ} (y : Fin (N - 1) → Fin N → ι) {S : Type} [CommRing S]
    (ψ : MvPolynomial (Fin (N - 1) × ℕ) (Alg K fun _ : ι => m + 1) →+* S) (e : Alg K (fun _ : ι => m +
        1) →+* S)
    (f : Fin (N - 1) × ℕ → S) (hX : ∀ v, ψ (X v) = f v) (hC : ∀ u, ψ (C u) = e u) (i : Fin N) :
    WittVector.map ψ (sumMulMap p K (Fin (N - 1) × ℕ) m N y (eqGtTheoremFinSub p K m) i) =
      ∑ b, WittVector.mk p (fun k => f (b, k)) * WittVector.map e (genPt p (fun _ : ι => m + 1) K (y
          b i)) := by
  simp only [sumMulMap, map_sum, map_mul]
  refine Finset.sum_congr rfl fun b _ => ?_
  congr 1
  · ext k
    simp [eqGtTheoremFinSub, WittVector.map_coeff, hX]
  · ext k
    simp [WittVector.map_coeff, hC]

theorem fin_eq_gt_add_one_sumMul_fin [Infinite K] {N : ℕ} (y : Fin (N - 1) → Fin N → ι) (Q : Alg K fun _ : Fin N
    => m + 1)
    (h6 : Submodule K (Alg K fun _ : ι => m + 1))
    (hNN : ∀ a : Fin (N - 1) → WittVector p K, ev K (fun _ : Fin N => m + 1) (sumMapRingHom p K m N y a)
        Q ∈ h6)
    (α : Fin (N - 1) × ℕ →₀ ℕ) :
    (ev K (fun _ : Fin N => m + 1) (sumMulMap p K (Fin (N - 1) × ℕ) m N y (eqGtTheoremFinSub p K m))
        Q).coeff α ∈ h6 := by
  set G := ev K (fun _ : Fin N => m + 1) (sumMulMap p K (Fin (N - 1) × ℕ) m N y (eqGtTheoremFinSub p K
      m)) Q with hG
  have hspec : ∀ x : Fin (N - 1) × ℕ → K,
      aeval (R := Alg K fun _ : ι => m + 1) (fun v => C (x v)) G =
        ev K (fun _ : Fin N => m + 1) (sumMapRingHom p K m N y fun b => WittVector.mk p fun k => x (b,
            k)) Q := by
    intro x
    have h := eq_map_ringHom (K := K)
      ((aeval (R := Alg K fun _ : ι => m + 1) fun v => (C (x v) : Alg K fun _ : ι => m +
          1)).restrictScalars K)
      (sumMulMap p K (Fin (N - 1) × ℕ) m N y (eqGtTheoremFinSub p K m)) Q
    rw [AlgHom.restrictScalars_apply] at h
    have h8 : WittPt.map (((aeval (R := Alg K fun _ : ι => m + 1) fun v => (C (x v) : Alg K fun _ : ι =>
        m + 1)).restrictScalars
        K : MvPolynomial (Fin (N - 1) × ℕ) (Alg K fun _ : ι => m + 1) →ₐ[K] Alg K fun _ : ι => m + 1) :
          MvPolynomial (Fin (N - 1) × ℕ) (Alg K fun _ : ι => m + 1) →+* Alg K fun _ : ι => m + 1)
        (sumMulMap p K (Fin (N - 1) × ℕ) m N y (eqGtTheoremFinSub p K m)) =
          sumMapRingHom p K m N y fun b => WittVector.mk p fun k => x (b, k) := by
      funext i
      rw [WittPt.map, map_sumMul_fin_sub p K m y _ (RingHom.id _) (fun v => C (x v)) (fun v =>
          by simp)
        (fun u => by simp)]
      simp only [sumMapRingHom]
      refine Finset.sum_congr rfl fun b _ => ?_
      congr 1 <;> ext k <;> simp [WittVector.map_coeff]
    rw [hG, h, h8]
  refine (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff h6 (G.coeff α)).1 fun φ hφ => ?_
  rw [Submodule.mem_dualAnnihilator] at hφ
  set H : MvPolynomial (Fin (N - 1) × ℕ) K := ∑ d ∈ G.support, monomial d (φ (G.coeff d)) with hH
  have h9 : ∀ x, eval x H = φ (aeval (R := Alg K fun _ : ι => m + 1) (fun v => C (x v)) G) := by
    intro x
    rw [hH, map_sum, aeval_def, eval₂_eq, map_sum]
    refine Finset.sum_congr rfl fun d _ => ?_
    have h10 : (∏ i ∈ d.support, (C (x i) : Alg K fun _ : ι => m + 1) ^ d i) = C (∏ i ∈ d.support,
        x i ^ d i) := by
      simp [map_prod, map_pow]
    rw [eval_monomial, h10, Algebra.algebraMap_self, RingHom.id_apply, mul_comm (G.coeff d), ←
        smul_eq_C_mul, map_smul,
      smul_eq_mul, mul_comm]
    rfl
  have h11 : H = 0 := MvPolynomial.funext fun x => by
    rw [h9, hspec, map_zero, hφ _ (hNN _)]
  have hcoeff : H.coeff α = φ (G.coeff α) := by
    rw [hH, coeff_sum]
    simp only [coeff_monomial, Finset.sum_ite_eq']
    split_ifs with h
    · rfl
    · rw [notMem_support_iff.1 h, map_zero]
  rw [← hcoeff, h11]
  simp

theorem weight_fin_sub_one {N : ℕ} (y : Fin (N - 1) → Fin N → ι) (Q : Alg K fun _ : Fin N => m + 1) (γ :
    ℝ)
    (hQ : Q ∈ wtLE p (fun _ : Fin N => m + 1) K 1 γ) (α : Fin (N - 1) × ℕ →₀ ℕ)
    (hα : α ∈ (ev K (fun _ : Fin N => m + 1) (sumMulMap p K (Fin (N - 1) × ℕ) m N y (eqGtTheoremFinSub p
        K m)) Q).support) :
    (Finsupp.weight (fun v : Fin (N - 1) × ℕ => p ^ v.2) α : ℝ) ≤ γ * (p : ℝ) ^ m := by
  have hz : ∀ i, NSAux32.LeCoeffMemMulPow (NSAux32.eqCarrierEqAbsMem (Alg K fun _ : ι => m + 1) fun v : Fin (N - 1) × ℕ => ((p ^ v.2
      : ℕ) : ℤ)) 1 m
      (sumMulMap p K (Fin (N - 1) × ℕ) m N y (eqGtTheoremFinSub p K m) i) := by
    intro i
    unfold sumMulMap
    refine NSAux32.LeCoeffMemMulPow.aux16 fun b _ => (NSAux32.LeCoeffMemMulPow.mul (δ := 0) ?_ ?_).aux409 (add_zero 1)
    · intro j _
      simp only [eqGtTheoremFinSub, WittVector.coeff_mk]
      convert NSAux32.mem_eqCarrier (R := Alg K fun _ : ι => m + 1)
        (fun v : Fin (N - 1) × ℕ => ((p ^ v.2 : ℕ) : ℤ)) (b, j) using 2
      push_cast
      ring
    · intro j _
      rw [WittVector.map_coeff, zero_mul]
      exact NSAux32.mem_eqCarrier_zero3 _ _
  have hp : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
  have hmem := dep_mem (Q := Q) (K := K) (dep := fun _ : Fin N => m + 1)
    (NSAux32.eqCarrierEqAbsMem (Alg K fun _ : ι => m + 1) fun v : Fin (N - 1) × ℕ => ((p ^ v.2 : ℕ) :
        ℤ)) (NSAux32.monotone_eqCarrier4 _)
    (fun c => by rw [MvPolynomial.algebraMap_apply]; exact NSAux32.mem_eqCarrier_zero3 _ _) (g := fun _ => 1)
    (fun l j hj => hz l j (Nat.lt_succ_iff.1 hj)) (x := ⌊γ * (p : ℝ) ^ m⌋) (fun a ha => by
      have h := (mem_wtLE_dep_iff.1 hQ) a ha
      rw [wdeg_eq_sum_pdeg_div] at h
      simp only [one_mul]
      rw [Int.le_floor]
      push_cast
      calc (∑ l, (pdeg p a l : ℝ))
          = (∑ l, (1 : Fin N → ℝ) l * ((pdeg p a l : ℝ) * p / (p : ℝ) ^ (m + 1))) * (p : ℝ) ^ m := by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun l _ => ?_
            simp only [Pi.one_apply, one_mul]
            field_simp
            ring
        _ ≤ γ * (p : ℝ) ^ m := mul_le_mul_of_nonneg_right h (by positivity))
  have h := (NSAux32.mem_eqCarrier_iff_mem_support_weight_le.1 hmem) α hα
  rw [NSAux32.weight_eq_eq_weight] at h
  exact_mod_cast Int.le_floor.1 h
end Universal

section Sec125
variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (ι : Type) [Fintype ι] [DecidableEq ι] (m : ℕ)

def eqCarrierEqAbsCoeff (σ : Type) : NSAux32.RFiltration (MvPolynomial σ (Alg K fun _ : ι => m + 1)) where
  F x :=
    { carrier := {P | ∀ β, P.coeff β ∈ (eq59 p (fun _ : ι => m + 1) K (m + 1) Finset.univ).F x}
      zero_mem' := fun β => by rw [MvPolynomial.coeff_zero]; exact zero_mem _
      add_mem' := fun hP hR β => by rw [MvPolynomial.coeff_add]; exact add_mem (hP β) (hR β)
      neg_mem' := fun hP β => by rw [MvPolynomial.coeff_neg]; exact neg_mem (hP β) }
  one := by
    classical
    show ∀ β, _
    intro β
    rw [coeff_one]
    split_ifs
    · exact (eq59 p (fun _ : ι => m + 1) K (m + 1) Finset.univ).one
    · exact zero_mem _
  mul := by
    classical
    intro x y P R hP hR
    show ∀ β, _
    intro β
    rw [coeff_mul]
    exact sum_mem fun d _ => (eq59 p (fun _ : ι => m + 1) K (m + 1) Finset.univ).mul (hP _) (hR _)

theorem monotone_eqCarrier3 (σ : Type) : Monotone (eqCarrierEqAbsCoeff p K ι m σ).F :=
  fun _ _ hxy _ hP β => NSAux32.monotone_eqCarrier4 (R := K) _ hxy (hP β)

theorem prod_eq_gt_pow_mem_eqCarrier_mul {N : ℕ} (σ : Type) (c : ℕ)
    (f : Fin (N - 1) × ℕ → MvPolynomial σ (Alg K fun _ : ι => m + 1))
    (hf : ∀ v, f v ∈ (eqCarrierEqAbsCoeff p K ι m σ).F ((c : ℤ) * (p : ℤ) ^ v.2)) (α : Fin (N - 1) × ℕ →₀
        ℕ) :
    (α.prod fun v e => f v ^ e) ∈
      (eqCarrierEqAbsCoeff p K ι m σ).F ((c : ℤ) * (Finsupp.weight (fun v : Fin (N - 1) × ℕ => p ^ v.2) α
          : ℕ)) := by
  have hK : ∀ r : K, algebraMap K (MvPolynomial σ (Alg K fun _ : ι => m + 1)) r ∈ (eqCarrierEqAbsCoeff p K ι
      m σ).F 0 := by
    classical
    intro r β
    rw [MvPolynomial.algebraMap_apply, coeff_C]
    split_ifs
    · exact NSAux32.mem_eqCarrier_zero3 _ _
    · exact zero_mem _
  have h := NSAux32.RFiltration.aeval_mem3 (R := K) (eqCarrierEqAbsCoeff p K ι m σ) (monotone_eqCarrier3 p K ι m σ) hK
    (fun v => (c : ℤ) * (p : ℤ) ^ v.2) f ((c : ℤ) * (Finsupp.weight (fun v : Fin (N - 1) × ℕ => p
        ^ v.2) α : ℕ))
    (monomial α (1 : K)) (fun v _ => hf v) (fun a ha => by
      rw [Finset.mem_singleton.1 (support_monomial_subset ha), Finsupp.weight_apply,
          Finsupp.weight_apply,
        Finsupp.sum, Finsupp.sum, Nat.cast_sum, Finset.mul_sum]
      refine le_of_eq (Finset.sum_congr rfl fun v _ => ?_)
      simp only [nsmul_eq_mul, smul_eq_mul]
      push_cast
      ring)
  rwa [aeval_monomial, map_one, one_mul] at h

theorem mem_wtLE_eq_gt_add_one {P : Alg K fun _ : ι => m + 1} {x : ℤ} {γ : ℝ}
    (hP : P ∈ (eq59 p (fun _ : ι => m + 1) K (m + 1) Finset.univ).F x) (hx : (x : ℝ) ≤ γ * (p :
        ℝ) ^ m) :
    P ∈ wtLE p (fun _ : ι => m + 1) K 1 γ := by
  refine mem_wtLE_dep_iff.2 fun μ hμ => ?_
  have h1 := (NSAux32.mem_eqCarrier_iff_mem_support_weight_le.1 hP) μ hμ
  rw [NSAux32.weight_eq_eq_weight] at h1
  have h2 := weight_oneMem_mul_eq (p := p) (dep := fun _ : ι => m + 1) (n := m + 1) (fun _ =>
      le_rfl) Finset.univ μ
  have hind : (indWt (Finset.univ : Finset ι) : ι → ℝ) = 1 := funext fun l => by simp [indWt]
  rw [hind] at h2
  have hp : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
  have h3 : (Finsupp.weight (oneMemPow p (m + 1) Finset.univ) μ : ℝ) ≤ γ * (p : ℝ) ^ m :=
    le_trans (by exact_mod_cast h1) hx
  have h4 : wdeg p 1 μ * (p : ℝ) ^ (m + 1) ≤ γ * (p : ℝ) ^ (m + 1) := by
    rw [← h2, pow_succ, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right h3 hp.le
  exact le_of_mul_le_mul_right h4 (by positivity)
end Sec125

theorem factPrime28 : FactPrimeFieldInfiniteFintype := by
  intro p _ K _ _ ι _ _ N m y Q γ h6 hQ hNN σ c a ha β
  set f : Fin (N - 1) × ℕ → MvPolynomial σ (Alg K fun _ : ι => m + 1) :=
    fun v => if v.2 ≤ m then (a v.1).coeff v.2 else 0 with hf
  have h9 : ev K (fun _ : Fin N => m + 1) (sumMulMap p K σ m N y a) Q =
      ev K (fun _ : Fin N => m + 1) (sumMulMap p K σ m N y fun b => WittVector.mk p fun k => f
          (b, k)) Q := by
    refine DFunLike.congr_fun (eq152 fun i => ?_) Q
    simp only [sumMulMap, map_sum, map_mul]
    refine Finset.sum_congr rfl fun b _ => ?_
    congr 1
    refine TruncatedWittVector.ext fun k => ?_
    rw [WittVector.coeff_truncate, WittVector.coeff_truncate, WittVector.coeff_mk]
    simp only [hf, if_pos (Nat.lt_succ_iff.1 k.2)]
  have hφ : ev K (fun _ : Fin N => m + 1) (sumMulMap p K σ m N y fun b => WittVector.mk p fun k
      => f (b, k)) Q =
      aeval (R := Alg K fun _ : ι => m + 1) f
        (ev K (fun _ : Fin N => m + 1) (sumMulMap p K (Fin (N - 1) × ℕ) m N y (eqGtTheoremFinSub p K m))
            Q) := by
    have h := eq_map_ringHom (K := K) ((aeval (R := Alg K fun _ : ι => m + 1) f).restrictScalars K)
      (sumMulMap p K (Fin (N - 1) × ℕ) m N y (eqGtTheoremFinSub p K m)) Q
    rw [AlgHom.restrictScalars_apply] at h
    have h8 : WittPt.map (((aeval (R := Alg K fun _ : ι => m + 1) f).restrictScalars K :
        MvPolynomial (Fin (N - 1) × ℕ) (Alg K fun _ : ι => m + 1) →ₐ[K] MvPolynomial σ (Alg K fun _ :
            ι => m + 1)) :
          MvPolynomial (Fin (N - 1) × ℕ) (Alg K fun _ : ι => m + 1) →+* MvPolynomial σ (Alg K fun _ :
              ι => m + 1))
        (sumMulMap p K (Fin (N - 1) × ℕ) m N y (eqGtTheoremFinSub p K m)) =
          sumMulMap p K σ m N y fun b => WittVector.mk p fun k => f (b, k) := by
      funext i
      rw [WittPt.map, map_sumMul_fin_sub p K m y _ C f (fun v => by simp) (fun u => by simp)]
      rfl
    rw [h, h8]
  have h10 : ∀ v, f v ∈ (eqCarrierEqAbsCoeff p K ι m σ).F ((c : ℤ) * (p : ℤ) ^ v.2) := by
    intro v β
    simp only [hf]
    split_ifs with fn94
    · exact ha v.1 v.2 fn94 β
    · rw [MvPolynomial.coeff_zero]; exact zero_mem _
  rw [h9, hφ, aeval_def, eval₂_eq, coeff_sum]
  refine Submodule.sum_mem _ fun α hα => ?_
  rw [MvPolynomial.algebraMap_eq, coeff_C_mul]
  refine Submodule.mul_mem_mul (fin_eq_gt_add_one_sumMul_fin p K m y Q h6 hNN α) ?_
  refine mem_wtLE_eq_gt_add_one p K ι m (prod_eq_gt_pow_mem_eqCarrier_mul p K ι m σ c f h10 α β) ?_
  have hw := weight_fin_sub_one p K m y Q γ hQ α hα
  push_cast
  calc (c : ℝ) * (Finsupp.weight (fun v : Fin (N - 1) × ℕ => p ^ v.2) α : ℝ)
      ≤ c * (γ * (p : ℝ) ^ m) := mul_le_mul_of_nonneg_left hw (Nat.cast_nonneg c)
    _ = c * γ * (p : ℝ) ^ m := by ring

end ExplicitBounds2.SubspaceTheorem2
