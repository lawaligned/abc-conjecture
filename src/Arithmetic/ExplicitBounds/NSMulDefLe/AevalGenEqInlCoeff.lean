import Arithmetic.ExplicitBounds.NSMulDefLe.WeightVarTEqGtEq

open scoped BigOperators Pointwise
noncomputable section
namespace ExplicitBounds2.NSMulDefLe
open CoreLib CoreLib.JetTheory.Jet MvPolynomial

variable {ι κ φ : Type} {s : ℕ} {p : ℕ} [Fact p.Prime]

section WittVector

variable {S : Type} [CommRing S] {Φ : NSAux32.RFiltration S} {m : ℕ}

private theorem leCoeff_zero_wittVector (c : ℤ) : NSAux32.LeCoeffMemMulPow Φ 0 m (c : WittVector p S) := by
  induction c using Int.induction_on with
  | zero => simpa using NSAux32.LeCoeffMemMulPow.trivObj
  | succ i ih => simpa using ih.add NSAux32.LeCoeffMemMulPow.one_one
  | pred i ih => simpa [sub_eq_add_neg] using ih.add NSAux32.LeCoeffMemMulPow.one_one.sub6

private theorem leCoeff_prod_pow {σ : Type} (t : Finset σ) (f : σ → WittVector p S) (e : σ → ℕ)
    (γ : σ → ℤ) (h : ∀ v ∈ t, NSAux32.LeCoeffMemMulPow Φ (γ v) m (f v)) :
    NSAux32.LeCoeffMemMulPow Φ (∑ v ∈ t, (e v : ℤ) * γ v) m (∏ v ∈ t, f v ^ e v) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using NSAux32.LeCoeffMemMulPow.one_one
  | insert v t fn94 ih =>
    rw [Finset.prod_insert fn94, Finset.sum_insert fn94]
    exact ((h v (Finset.mem_insert_self _ _)).pow (e v)).mul
      (ih fun w hw => h w (Finset.mem_insert_of_mem hw))

end WittVector

section Sec51

variable (p) (K : Type) [CommRing K] (n k : ℕ) (τ : ι → ℝ)

private def absWeightVarLe (N : ℤ) : Set (Mon (fun _ : UnitFinAbbrev ι φ s => n)) :=
  {a | (weightVarTEqGtEq p n k τ a : ℤ) ≤ N ∧ ∀ v, a v ≠ 0 → v.1.1 = inrInlDef ∧ 0 < v.1.2}

private def eqRestrictSupportEq : NSAux32.RFiltration (Alg K (fun _ : UnitFinAbbrev ι φ s => n)) where
  F N := (restrictSupport K (absWeightVarLe (ι := ι) (φ := φ) (s := s) p n k τ N)).toAddSubgroup
  one := by
    have h : (1 : Alg K (fun _ : UnitFinAbbrev ι φ s => n)) ∈ restrictSupport K 0 := by
      rw [restrictSupport_zero]
      exact Submodule.one_le.1 le_rfl
    refine restrictSupport_mono (R := K) ?_ h
    rintro _ rfl
    simp [absWeightVarLe, weightVarTEqGtEq]
  mul {x y f g} hf hg := by
    have hfg : f * g ∈ restrictSupport K (absWeightVarLe (ι := ι) (φ := φ) (s := s) p n k τ x +
        absWeightVarLe p n k τ y) := by
      rw [restrictSupport_add]
      exact Submodule.mul_mem_mul hf hg
    refine restrictSupport_mono (R := K) ?_ hfg
    rintro _ ⟨a, ⟨ha₁, ha₂⟩, b, ⟨hb₁, hb₂⟩, rfl⟩
    refine ⟨by simpa [weightVarTEqGtEq] using add_le_add ha₁ hb₁, fun v fn94 => ?_⟩
    by_cases h : a v = 0
    · exact hb₂ v (by simpa [h] using fn94)
    · exact ha₂ v h

variable {p K n k τ}

omit [Fact p.Prime] in
private theorem mem_eqRestrict_iff_mem {N : ℤ} {F : Alg K (fun _ : UnitFinAbbrev ι φ s => n)} :
    F ∈ (eqRestrictSupportEq p K n k τ).F N ↔
      ∀ a ∈ F.support, a ∈ absWeightVarLe (ι := ι) (φ := φ) (s := s) p n k τ N :=
  (mem_restrictSupport_iff _).trans ⟨fun h _ ha => h ha, fun h a ha => h a ha⟩

omit [Fact p.Prime] in
private theorem monotone_eqRestrict_eq :
    Monotone (eqRestrictSupportEq (ι := ι) (φ := φ) (s := s) p K n k τ).F := by
  intro x y hxy F hF
  rw [mem_eqRestrict_iff_mem] at hF ⊢
  exact fun a ha => ⟨(hF a ha).1.trans hxy, (hF a ha).2⟩

omit [Fact p.Prime] in
private theorem leCoeff_eqRestrict_eq_one (m : ℕ) :
    NSAux32.LeCoeffMemMulPow (eqRestrictSupportEq (ι := ι) (φ := φ) (s := s) p K n k τ) 1 m (eqGtZeroLtAnd p K n) := by
  classical
  intro j _
  rw [eqGtZeroLtAnd, WittVector.coeff_mk]
  split_ifs with h
  · rw [mem_eqRestrict_iff_mem]
    intro a ha
    obtain rfl : a =
        Finsupp.single (⟨(inrInlDef, j), h.2⟩ : VarT (fun _ : UnitFinAbbrev ι φ s => n)) 1 :=
      Finset.mem_singleton.1 (support_monomial_subset ha)
    refine ⟨?_, fun v fn94 => ?_⟩
    · change (weightVarTEqGtEq p n k τ (Finsupp.single _ 1) : ℤ) ≤ 1 * (p : ℤ) ^ j
      rw [weightVarTEqGtEq]
      erw [Finsupp.weight_single]
      simp [absInlEqGtMulDef, inrInlDef]
    obtain ⟨rfl, -⟩ := Finsupp.single_apply_ne_zero.1 fn94
    exact ⟨rfl, h.1⟩
  · exact zero_mem _

theorem sumMem_eq_coeff_mem (K : Type) [Field K] (n k : ℕ)
    (τ : ι → ℝ) (m : ℕ) {j : ℕ} (hj : j < n) :
    (sumMemRange8 (ι := ι) (φ := φ) (s := s) p K n m).coeff j ∈
      abs2 p K n k τ ((n - 1) * p ^ j) ⊓
        restrictSupport K {a : Mon (fun _ : UnitFinAbbrev ι φ s => n) |
          ∀ v, a v ≠ 0 → v.1.1 = inrInlDef ∧ 0 < v.1.2} := by
  have hb : NSAux32.LeCoeffMemMulPow (eqRestrictSupportEq (ι := ι) (φ := φ) (s := s) p K n k τ) ((n - 1 : ℕ) : ℤ) j
      (sumMemRange8 p K n m) := by
    refine NSAux32.LeCoeffMemMulPow.aux16 fun i hi => ?_
    have hi' : (i : ℤ) ≤ ((n - 1 : ℕ) : ℤ) := by
      have := Finset.mem_range.1 hi
      omega
    exact ((leCoeff_zero_wittVector _).mul (((leCoeff_eqRestrict_eq_one j).pow i).mono monotone_eqRestrict_eq
      (by simpa using hi'))).aux409 (zero_add _)
  have h := mem_eqRestrict_iff_mem.1 (hb j le_rfl)
  refine Submodule.mem_inf.2 ⟨(mem_restrictSupport_iff _).2 fun a ha => ?_,
    (mem_restrictSupport_iff _).2 fun a ha => (h a ha).2⟩
  exact_mod_cast (h a ha).1

end Sec51

section Relation

variable (p) (K : Type) [Field K] (n k : ℕ) (τ : ι → ℝ)

private def absInlOneMul (v : VarT (fun _ : UnitFinAbbrev ι φ s => n)) : ℤ :=
  (absInlEqGtMulDef n k τ v.1.1 * p ^ v.1.2 : ℕ)

private def eqWeightedHomogeneousSubmoduleEq : NSAux32.RFiltration (Alg K (fun _ : UnitFinAbbrev ι φ s => n)) where
  F x := (weightedHomogeneousSubmodule K
    (absInlOneMul (ι := ι) (φ := φ) (s := s) p n k τ) x).toAddSubgroup
  one := isWeightedHomogeneous_one _ _
  mul ha hb := IsWeightedHomogeneous.mul ha hb

variable {p K n k τ}

omit [Fact p.Prime] in
private theorem mem_restrictSupport {F : Alg K (fun _ : UnitFinAbbrev ι φ s => n)}
    {N : ℕ} (h : F ∈ (eqWeightedHomogeneousSubmoduleEq p K n k τ).F N) : F ∈ restrictSupportAbsWeightVar p K n k τ N :=
  (mem_restrictSupport_iff _).2 fun a ha => by
    have h' := h (mem_support_iff.1 ha)
    simp only [Finsupp.weight_apply, Finsupp.sum, absInlOneMul, nsmul_eq_mul] at h'
    change Finsupp.weight _ a = N
    simp only [Finsupp.weight_apply, Finsupp.sum, smul_eq_mul]
    exact_mod_cast h'

omit [Fact p.Prime] in
private theorem leCoeff6 (l : UnitFinAbbrev ι φ s) (m : ℕ) :
    NSAux32.LeCoeffMemMulPow (eqWeightedHomogeneousSubmoduleEq p K n k τ) (absInlEqGtMulDef n k τ l) m
      (genPt p (fun _ : UnitFinAbbrev ι φ s => n) K l) := by
  intro j _
  simp only [genPt, WittVector.coeff_mk]
  split_ifs with h
  · change IsWeightedHomogeneous (absInlOneMul p n k τ) _ _
    convert isWeightedHomogeneous_X K (absInlOneMul p n k τ)
      (⟨(l, j), h⟩ : VarT (fun _ : UnitFinAbbrev ι φ s => n)) using 1
    simp [absInlOneMul]
  · exact zero_mem _

end Relation

theorem aevalGen_eq_inl_coeff (n k : ℕ)
    (τ : ι → ℝ) (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ) (i : κ) {j : ℕ}
    (hj : j < n) :
    (aevalGenPtEqGtFbar (s := s) p n k τ ρ u (Sum.inl i)).coeff j ∈
      restrictSupportAbsWeightVar p (ModP.Fbar p) n k τ (supEqGtWeightDef (mulDefSupEq n k τ) (ρ i) * p ^ j) := by
  classical
  refine mem_restrictSupport ?_
  have key : NSAux32.LeCoeffMemMulPow (eqWeightedHomogeneousSubmoduleEq p (ModP.Fbar p) n k τ)
      (supEqGtWeightDef (mulDefSupEq n k τ) (ρ i) : ℤ) j
      (aevalGenPtEqGtFbar (s := s) p n k τ ρ u (Sum.inl i)) := by
    simp only [aevalGenPtEqGtFbar, absInlEqGtSumMem, sumMem, map_sum]
    refine NSAux32.LeCoeffMemMulPow.aux16 fun a ha => ?_
    have hwt : Finsupp.weight (mulDefSupEq n k τ) a ≤ supEqGtWeightDef (mulDefSupEq n k τ) (ρ i) :=
      Finset.le_sup (f := fun a => Finsupp.weight (mulDefSupEq n k τ) a) ha
    rw [aeval_monomial, eq_intCast, Finsupp.prod]
    refine ((leCoeff_zero_wittVector _).mul (leCoeff_prod_pow _ _ _ (fun v => (absInlEqGtMulDef n k τ v : ℤ))
      fun v _ => leCoeff6 v j)).aux409 ?_
    have hw : Finsupp.weight (absInlEqGtMulDef (φ := φ) (s := s) n k τ)
        (Finsupp.mapDomain Sum.inl a + Finsupp.single inrInlDef
          (supEqGtWeightDef (mulDefSupEq n k τ) (ρ i) - Finsupp.weight (mulDefSupEq n k τ) a)) =
        supEqGtWeightDef (mulDefSupEq n k τ) (ρ i) := by
      rw [map_add, Finsupp.weight_apply, Finsupp.sum_mapDomain_index (by simp) (by simp [add_mul]),
        Finsupp.weight_single]
      change Finsupp.weight (mulDefSupEq n k τ) a + (_ - _) • 1 = _
      rw [smul_eq_mul, mul_one]
      omega
    have hsum (S : UnitFinAbbrev ι φ s →₀ ℕ) :
        ∑ v ∈ S.support, (S v : ℤ) * (absInlEqGtMulDef n k τ v : ℤ) =
          (Finsupp.weight (absInlEqGtMulDef n k τ) S : ℤ) := by
      rw [Finsupp.weight_apply, Finsupp.sum, Nat.cast_sum]
      exact Finset.sum_congr rfl fun v _ => by rw [smul_eq_mul, Nat.cast_mul]
    rw [zero_add, hsum, hw]
  simpa using key j le_rfl

end ExplicitBounds2.NSMulDefLe
