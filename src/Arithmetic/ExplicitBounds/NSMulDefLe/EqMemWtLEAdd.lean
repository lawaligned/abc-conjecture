import Arithmetic.ExplicitBounds.NSMulDefLe.WeightVarTEqGtEq
import Support.NSAux.Eq.TeichmullerMulCoeffEqPowMulCoeff

open scoped BigOperators
noncomputable section
namespace ExplicitBounds2.NSMulDefLe
open CoreLib CoreLib.JetTheory.Jet MvPolynomial

section
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {n : ℕ}

private theorem wdeg_eq_gt_mul {σ : Type} (c : σ → ℕ) (a : Mon (fun _ : σ => n)) :
    wdeg p (fun l => (c l : ℝ)) a * (p : ℝ) ^ n =
      (Finsupp.weight (fun v : VarT (fun _ : σ => n) => c v.1.1 * p ^ v.1.2) a : ℝ) * p := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  induction a using Finsupp.induction_linear with
  | zero => simp [wdeg]
  | add a b ha hb =>
    simp only [wdeg, map_add, Nat.cast_add] at ha hb ⊢
    linear_combination ha + hb
  | single v k =>
    simp only [wdeg, Finsupp.weight_single, varWt, nsmul_eq_mul, smul_eq_mul]
    push_cast
    field_simp
    ring

private theorem mem_wtLE_eq_gt {σ : Type} (c : σ → ℕ) {x : ℤ}
    {Q : Alg K (fun _ : σ => n)}
    (h : Q ∈ (NSAux32.eqCarrierEqAbsMem K fun v : VarT (fun _ : σ => n) => ((c v.1.1 * p ^ v.1.2 : ℕ) : ℤ)).F x) :
    Q ∈ wtLE p _ K (fun l => (c l : ℝ)) (x * p / (p : ℝ) ^ n) := by
  have hp : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
  refine mem_wtLE_dep_iff.2 fun a ha => ?_
  have h1 := NSAux32.mem_eqCarrier_iff_mem_support_weight_le.1 h a ha
  rw [NSAux32.weight_eq_eq_weight] at h1
  have h2 : ((Finsupp.weight (fun v : VarT (fun _ : σ => n) => c v.1.1 * p ^ v.1.2) a : ℕ) : ℝ)
      ≤ x := by
    exact_mod_cast h1
  rw [le_div_iff₀ (pow_pos hp n), wdeg_eq_gt_mul]
  exact mul_le_mul_of_nonneg_right h2 hp.le

private theorem weight_eq_gt_add {σ : Type} (f g : σ → ℤ) (c : ℤ) (a : σ →₀ ℕ) :
    Finsupp.weight (fun v => f v + c * g v) a = Finsupp.weight f a + c * Finsupp.weight g a := by
  simp [Finsupp.weight_apply, Finsupp.sum, Finset.sum_add_distrib, Finset.mul_sum, mul_add,
    mul_left_comm]

private theorem weight_single_one_eq {σ : Type} (w : σ) (a : σ →₀ ℕ) :
    Finsupp.weight (Finsupp.single w (1 : ℤ)) a = a w := by
  classical
  simp only [Finsupp.weight_apply, Finsupp.sum, Finsupp.single_apply, smul_ite, smul_zero,
    Finset.sum_ite_eq, Finsupp.mem_support_iff]
  split_ifs with h <;> simp_all

variable {ι φ : Type} {s : ℕ}

private def absInrEq : UnitFinAbbrev ι φ s → ℕ
  | Sum.inr (Sum.inr _) => 1
  | _ => 0

private theorem leCoeff_eq_eqCarrier_zero (u : VarT (fun _ : UnitFinAbbrev ι φ s => n) → ℤ) (m : ℕ) (c : ℤ) :
    NSAux32.LeCoeffMemMulPow (p := p) (NSAux32.eqCarrierEqAbsMem K u) 0 m
      (c : WittVector p (Alg K (fun _ : UnitFinAbbrev ι φ s => n))) := fun j _ => by
  have e : (c : WittVector p (Alg K (fun _ : UnitFinAbbrev ι φ s => n))) =
      WittVector.map (Int.castRingHom _) (c : WittVector p ℤ) := (map_intCast _ c).symm
  rw [e, WittVector.map_coeff, zero_mul, eq_intCast,
    ← map_intCast (C : K →+* Alg K (fun _ : UnitFinAbbrev ι φ s => n))]
  exact NSAux32.mem_eqCarrier_zero3 u _

omit [Fact p.Prime] in
private theorem leCoeff_eqCarrier_genPt_unitFin (u : VarT (fun _ : UnitFinAbbrev ι φ s => n) → ℤ) (γ : ℤ) (l : ι)
    (h : ∀ j (hj : j < n), u ⟨(Sum.inl l, j), hj⟩ ≤ γ * (p : ℤ) ^ j) (m : ℕ) :
    NSAux32.LeCoeffMemMulPow (NSAux32.eqCarrierEqAbsMem K u) γ m (genPt p (fun _ : UnitFinAbbrev ι φ s => n) K (Sum.inl l)) :=
  fun j _ => by
  simp only [genPt, WittVector.coeff_mk]
  split_ifs with hj
  · exact NSAux32.monotone_eqCarrier4 u (h j hj) (NSAux32.mem_eqCarrier u _)
  · exact zero_mem _

omit [Fact p.Prime] in
private theorem leCoeff_eqCarrier_eqGt_eq (u : VarT (fun _ : UnitFinAbbrev ι φ s => n) → ℤ) (γ : ℤ)
    (h : ∀ j (hj : 0 < j ∧ j < n), u ⟨(inrInlDef, j), hj.2⟩ ≤ γ * (p : ℤ) ^ j) (m : ℕ) :
    NSAux32.LeCoeffMemMulPow (NSAux32.eqCarrierEqAbsMem K u) γ m (eqGtZeroLtAnd (ι := ι) (φ := φ) (s := s) p K n) := fun j _ => by
  simp only [eqGtZeroLtAnd, WittVector.coeff_mk]
  split_ifs with hj
  · exact NSAux32.monotone_eqCarrier4 u (h j hj) (NSAux32.mem_eqCarrier u _)
  · exact zero_mem _

private theorem leCoeff_eqCarrier_sub_one (u : VarT (fun _ : UnitFinAbbrev ι φ s => n) → ℤ) {γ : ℤ}
    (hγ : 0 ≤ γ) (m j : ℕ)
    (hν : NSAux32.LeCoeffMemMulPow (NSAux32.eqCarrierEqAbsMem K u) γ j (eqGtZeroLtAnd (ι := ι) (φ := φ) (s := s) p K n)) :
    NSAux32.LeCoeffMemMulPow (NSAux32.eqCarrierEqAbsMem K u) (((n : ℤ) - 1) * γ) j
      (sumMemRange8 (ι := ι) (φ := φ) (s := s) p K n m) := by
  refine NSAux32.LeCoeffMemMulPow.aux16 fun i hi => ?_
  have hi' : (i : ℤ) ≤ (n : ℤ) - 1 := by have := Finset.mem_range.1 hi; omega
  exact (((leCoeff_eq_eqCarrier_zero u j _).mul (hν.pow i)).aux409 (zero_add _)).mono (NSAux32.monotone_eqCarrier4 u)
    (mul_le_mul_of_nonneg_right hi' hγ)

private theorem genPt_unitFin_eq_gt
    (u : VarT (fun _ : UnitFinAbbrev ι φ s => n) → ℤ) (h6 : ℤ) {γ : ℤ} (hγ : 0 ≤ γ) (l : ι) (m j : ℕ)
    (hx : NSAux32.LeCoeffMemMulPow (NSAux32.eqCarrierEqAbsMem K u) h6 j (genPt p (fun _ : UnitFinAbbrev ι φ s => n) K (Sum.inl l)))
    (hν : NSAux32.LeCoeffMemMulPow (NSAux32.eqCarrierEqAbsMem K u) γ j (eqGtZeroLtAnd (ι := ι) (φ := φ) (s := s) p K n)) :
    (genPt p (fun _ : UnitFinAbbrev ι φ s => n) K (Sum.inl l) * sumMemRange8 p K n m).coeff j ∈
      (NSAux32.eqCarrierEqAbsMem K u).F ((h6 + ((n : ℤ) - 1) * γ) * (p : ℤ) ^ j) :=
  (hx.mul (leCoeff_eqCarrier_sub_one u hγ m j hν)) j le_rfl

private theorem eq_monomial_mem_eqCarrier (k : ℕ) (τ : ι → ℝ)
    (u : VarT (fun _ : UnitFinAbbrev ι φ s => n) → ℤ) (G : VarT (fun _ : ι => n) → ℤ)
    (hG : ∀ v : VarT (fun _ : ι => n), (genPt p (fun _ : UnitFinAbbrev ι φ s => n) K (Sum.inl v.1.1) *
      sumMemRange8 p K n (mulDefSupEq n k τ v.1.1)).coeff v.1.2 ∈ (NSAux32.eqCarrierEqAbsMem K u).F (G v))
    (a : Mon (fun _ : ι => n)) (c : K) :
    fn173 (s := s) (φ := φ) p K n k τ (monomial a c) ∈
      (NSAux32.eqCarrierEqAbsMem K u).F (Finsupp.weight G a) := by
  have hC : ∀ c : K, algebraMap K (Alg K (fun _ : UnitFinAbbrev ι φ s => n)) c ∈
      (NSAux32.eqCarrierEqAbsMem K u).F 0 := fun c => by
    rw [MvPolynomial.algebraMap_eq]
    exact NSAux32.mem_eqCarrier_zero3 u c
  exact NSAux32.RFiltration.aeval_mem3 (NSAux32.eqCarrierEqAbsMem K u) (NSAux32.monotone_eqCarrier4 u) hC G _ _ _ (fun v _ => hG v)
    fun b hb => le_of_eq (by rw [Finset.mem_singleton.1 (support_monomial_subset hb)])

private theorem eq_mem_eqCarrier_zero (k : ℕ) (τ : ι → ℝ)
    (u : VarT (fun _ : UnitFinAbbrev ι φ s => n) → ℤ)
    (hx : ∀ l j (hj : j < n), u ⟨(Sum.inl l, j), hj⟩ ≤ 0)
    (hν : ∀ j (hj : 0 < j ∧ j < n), u ⟨(inrInlDef, j), hj.2⟩ ≤ 0) (P : Alg K (fun _ : ι => n)) :
    fn173 (s := s) (φ := φ) p K n k τ P ∈ (NSAux32.eqCarrierEqAbsMem K u).F 0 := by
  rw [P.as_sum, map_sum]
  refine sum_mem fun a _ => ?_
  have h := eq_monomial_mem_eqCarrier (p := p) (K := K) k τ u (fun _ => 0) (fun v =>
    NSAux32.monotone_eqCarrier4 u (le_of_eq (by simp))
      (genPt_unitFin_eq_gt u 0 le_rfl v.1.1 _ v.1.2
        (leCoeff_eqCarrier_genPt_unitFin u 0 v.1.1 (fun j hj => (hx _ j hj).trans (by simp)) _)
        (leCoeff_eqCarrier_eqGt_eq u 0 (fun j hj => (hν j hj).trans (by simp)) _))) a (P.coeff a)
  rwa [show Finsupp.weight (fun _ : VarT (fun _ : ι => n) => (0 : ℤ)) a = 0 by
    simp [Finsupp.weight_apply]] at h

private theorem eq_monomial_mem_wtLE (k : ℕ) (τ : ι → ℝ) (f3 : UnitFinAbbrev ι φ s → ℕ)
    (c : ι → ℕ) (g : ℕ) (hc : ∀ l, f3 (Sum.inl l) ≤ c l) (hg : f3 inrInlDef ≤ g)
    (a : Mon (fun _ : ι => n)) (c₀ : K) :
    fn173 (s := s) (φ := φ) p K n k τ (monomial a c₀) ∈ wtLE p _ K (fun l => (f3 l : ℝ))
      (wdeg p (fun l => (c l : ℝ)) a + ((n : ℝ) - 1) * wdeg p (fun _ => (g : ℝ)) a) := by
  have hp : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
  set u : VarT (fun _ : UnitFinAbbrev ι φ s => n) → ℤ := fun v => ((f3 v.1.1 * p ^ v.1.2 : ℕ) : ℤ)
    with hu
  have hG : ∀ v : VarT (fun _ : ι => n),
      (genPt p (fun _ : UnitFinAbbrev ι φ s => n) K (Sum.inl v.1.1) *
        sumMemRange8 p K n (mulDefSupEq n k τ v.1.1)).coeff v.1.2 ∈ (NSAux32.eqCarrierEqAbsMem K u).F
        (((c v.1.1 * p ^ v.1.2 : ℕ) : ℤ) + ((n : ℤ) - 1) * ((g * p ^ v.1.2 : ℕ) : ℤ)) := fun v =>
    NSAux32.monotone_eqCarrier4 u (le_of_eq (by push_cast; ring))
      (genPt_unitFin_eq_gt u (c v.1.1) (Nat.cast_nonneg g) v.1.1 _ v.1.2
        (leCoeff_eqCarrier_genPt_unitFin u _ v.1.1 (fun j hj => by
          simp only [hu]; push_cast
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc v.1.1) (by positivity)) _)
        (leCoeff_eqCarrier_eqGt_eq u _ (fun j hj => by
          simp only [hu]; push_cast
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast hg) (by positivity)) _))
  have h := mem_wtLE_eq_gt f3 (eq_monomial_mem_eqCarrier k τ u _ hG a c₀)
  rw [weight_eq_gt_add, NSAux32.weight_eq_eq_weight, NSAux32.weight_eq_eq_weight] at h
  refine mem_wtLE_dep_iff.2 fun b hb => (mem_wtLE_dep_iff.1 h b hb).trans (le_of_eq ?_)
  have x2 := wdeg_eq_gt_mul (p := p) c a
  have x3 := wdeg_eq_gt_mul (p := p) (fun _ : ι => g) a
  rw [div_eq_iff (pow_pos hp n).ne']
  push_cast
  linear_combination -x2 - ((n : ℝ) - 1) * x3

private theorem sumMem_eq_coeff_zero (hn : 0 < n) (m : ℕ) :
    (sumMemRange8 (ι := ι) (φ := φ) (s := s) p K n m).coeff 0 = 1 := by
  have hν : WittVector.constantCoeff (eqGtZeroLtAnd (ι := ι) (φ := φ) (s := s) p K n) = 0 := by
    simp [eqGtZeroLtAnd]
  obtain ⟨m', rfl⟩ : ∃ m', n = m' + 1 := ⟨n - 1, by omega⟩
  rw [← WittVector.constantCoeff_apply, sumMemRange8, map_sum, Finset.sum_range_succ']
  simp [-WittVector.constantCoeff_apply, hν]

private theorem eq_comp_inclOf_eq (k : ℕ) (τ : ι → ℝ) :
    (fn173 (s := s) (φ := φ) p K n k τ).comp (inclOf p (fun _ : ι => n) K) =
      (inclOf p (fun _ : UnitFinAbbrev ι φ s => n) K).comp (rename Sum.inl) := by
  refine MvPolynomial.algHom_ext fun l => ?_
  have e : fn173 (s := s) (φ := φ) p K n k τ ((genPt p (fun _ : ι => n) K l).coeff 0) =
      (genPt p (fun _ : UnitFinAbbrev ι φ s => n) K (Sum.inl l)).coeff 0 := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · have h0 : ∀ (σ : Type) (l : σ), (genPt p (fun _ : σ => 0) K l).coeff 0 = 0 := by
        simp [genPt]
      rw [h0, h0, map_zero]
    · calc fn173 (s := s) (φ := φ) p K n k τ ((genPt p (fun _ : ι => n) K l).coeff 0)
          _ = fn173 (s := s) (φ := φ) p K n k τ (X ⟨(l, 0), hn⟩) := by
            rw [show (genPt p (fun _ : ι => n) K l).coeff 0 = X ⟨(l, 0), hn⟩ by simp [genPt, hn]]
          _ = (genPt p (fun _ : UnitFinAbbrev ι φ s => n) K (Sum.inl l) *
              sumMemRange8 p K n (mulDefSupEq n k τ l)).coeff 0 := by
            exact aeval_X _ _
          _ = _ := by rw [WittVector.mul_coeff_zero, sumMem_eq_coeff_zero hn, mul_one]
  rw [AlgHom.comp_apply, AlgHom.comp_apply, rename_X, inclOf, inclOf, aeval_X, aeval_X, map_pow, e]

end

section
variable {ι φ : Type} {s : ℕ} {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {n : ℕ} (k : ℕ)
  (τ : ι → ℝ)

theorem eq_mem_restrictSupport_abs (hn : 0 < n) (P : Alg K (fun _ : ι => n)) :
    fn173 (s := s) (φ := φ) p K n k τ P ∈
      restrictSupport K {a | a (inrInlZeroDef n hn) = 0} := by
  have h := eq_mem_eqCarrier_zero (s := s) (φ := φ) (p := p) (K := K) k τ
    (Finsupp.single (inrInlZeroDef n hn) 1)
    (fun l j hj => (Finsupp.single_apply_eq_zero.2 fun h =>
      absurd (congrArg (fun v : VarT (fun _ : UnitFinAbbrev ι φ s => n) => v.1.1) h) Sum.inl_ne_inr).le)
    (fun j hj => (Finsupp.single_apply_eq_zero.2 fun h =>
      absurd (congrArg (fun v : VarT (fun _ : UnitFinAbbrev ι φ s => n) => v.1.2) h) hj.1.ne').le) P
  refine (mem_restrictSupport_iff K).2 fun b hb => ?_
  have h1 := NSAux32.mem_eqCarrier_iff_mem_support_weight_le.1 h b hb
  rw [weight_single_one_eq] at h1
  change b (inrInlZeroDef n hn) = 0
  omega

theorem eq_mem_wtLE_absInr (P : Alg K (fun _ : ι => n)) :
    fn173 (s := s) (φ := φ) p K n k τ P ∈ wtLE p _ K absInrEqGtOne 0 := by
  have h := mem_wtLE_eq_gt (p := p) absInrEq
    (eq_mem_eqCarrier_zero (s := s) (φ := φ) (p := p) (K := K) k τ _
      (fun l j hj => by simp [absInrEq])
      (fun j hj => by simp [absInrEq, inrInlDef]) P)
  have hω : ∀ l, absInrEqGtOne (ι := ι) (φ := φ) (s := s) l ≤ (absInrEq l : ℝ) := by
    rintro (l | _ | _) <;> simp [absInrEqGtOne, absInrEq]
  exact mem_wtLE_dep_iff.2 fun b hb => (wdeg_le_wdeg2 hω b).trans ((mem_wtLE_dep_iff.1 h b hb).trans (by simp))

theorem eq_mem_wtLE_add {P : Alg K (fun _ : ι => n)} {d e : ℝ} (hn : 0 < n)
    (hd : P ∈ wtLE p _ K 1 d) (he : P ∈ wtLE p _ K (fun l => (mulDefSupEq n k τ l : ℝ)) e) :
    fn173 (s := s) (φ := φ) p K n k τ P ∈ wtLE p _ K (fn96 n k τ) (e + (n - 1) * d) ∧
      fn173 (s := s) (φ := φ) p K n k τ P ∈ wtLE p _ K 1 (n * d) := by
  rw [P.as_sum, map_sum]
  constructor
  · refine sum_mem fun a ha => ?_
    have h := eq_monomial_mem_wtLE (s := s) (φ := φ) (p := p) (K := K) k τ
      (absInlEqGtMulDef n k τ) (mulDefSupEq n k τ) 1 (fun l => le_rfl)
      (by simp [absInlEqGtMulDef, inrInlDef]) a (P.coeff a)
    rw [Nat.cast_one] at h
    have hn1 : (0 : ℝ) ≤ n - 1 := sub_nonneg.2 (Nat.one_le_cast.2 hn)
    have hω : ∀ l, fn96 (ι := ι) (φ := φ) (s := s) n k τ l ≤
        (absInlEqGtMulDef n k τ l : ℝ) := by
      rintro (l | _ | _) <;> simp [fn96, absInlEqGtMulDef]
    refine mem_wtLE_dep_iff.2 fun b hb => (wdeg_le_wdeg2 hω b).trans ((mem_wtLE_dep_iff.1 h b hb).trans ?_)
    exact add_le_add (mem_wtLE_dep_iff.1 he a ha) (mul_le_mul_of_nonneg_left (mem_wtLE_dep_iff.1 hd a ha) hn1)
  · refine sum_mem fun a ha => ?_
    have h := eq_monomial_mem_wtLE (s := s) (φ := φ) (p := p) (K := K) k τ
      (fun _ => 1) (fun _ => 1) 1 (fun l => le_rfl) le_rfl a (P.coeff a)
    rw [Nat.cast_one] at h
    refine mem_wtLE_dep_iff.2 fun b hb => (mem_wtLE_dep_iff.1 h b hb).trans ?_
    calc wdeg p 1 a + ((n : ℝ) - 1) * wdeg p 1 a = n * wdeg p 1 a := by ring
      _ ≤ n * d := mul_le_mul_of_nonneg_left (mem_wtLE_dep_iff.1 hd a ha) n.cast_nonneg

theorem eq_inclOf_map_castRingHom (U : MvPolynomial ι ℤ) :
    fn173 (s := s) (φ := φ) p K n k τ (inclOf p _ K (MvPolynomial.map (Int.castRingHom K) U)) =
      inclOf p _ K (MvPolynomial.map (Int.castRingHom K)
        (rename (Sum.inl : ι → UnitFinAbbrev ι φ s) U)) := by
  rw [map_rename]
  exact AlgHom.congr_fun (eq_comp_inclOf_eq k τ) _

end

end ExplicitBounds2.NSMulDefLe
