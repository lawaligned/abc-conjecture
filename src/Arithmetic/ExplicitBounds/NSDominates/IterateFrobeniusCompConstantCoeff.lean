import Arithmetic.ExplicitBounds.AbcSetup.CoeffZeroPowMemRelSpanAddOne
import Arithmetic.ExplicitBounds.NSEq.WtLEDepLeWtLE
import Arithmetic.ExplicitBounds.NSDominates.OptionFinAbbrevEqOption
import Arithmetic.ExplicitBounds.NSDominates.IterateFrobeniusSubOne
import Arithmetic.ExplicitBounds.FintypeDecidable3

noncomputable section

namespace ExplicitBounds2.NSDominates.FieldCharImpAlgOfSize

open CoreLib CoreLib.JetTheory.Jet MvPolynomial NSEq

section inclOf2
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {ι : Type}

theorem inclOf_eq_gt_add_one_mem_wtLE4 (m : ℕ) (F : MvPolynomial ι K) (τ : ι → ℝ) (t₀ : ℝ)
    (ht : 0 ≤ t₀) (hτ : ∀ l ∈ F.vars, τ l ≤ t₀) :
    inclOf p (fun _ : ι => m + 1) K F ∈ wtLE p _ K τ (t₀ * F.totalDegree) :=
  ExplicitBounds2.AbcSetup.inclOf_eq_gt_add_one_mem_wtLE4 m F τ t₀ ht hτ

theorem inclOf_eq_gt_add_one_mem_wtLE3 (m : ℕ) (τ : ι → ℝ) (l : ι) (hl : 0 ≤ τ l) :
    inclOf p (fun _ : ι => m + 1) K (X l) ∈ wtLE p _ K τ (τ l) := by
  simpa using inclOf_eq_gt_add_one_mem_wtLE4 (p := p) (K := K) m (X l) τ (τ l) hl
    fun l' hl' => by rw [vars_X, Finset.mem_singleton] at hl'; rw [hl']

end inclOf2

section frobenius
variable {p : ℕ} [Fact p.Prime]

def iterateFrobeniusCompConstantCoeff (R : Type) [CommRing R] [ExpChar R p] (m : ℕ) : WittVector p R →+* R :=
  (iterateFrobenius R p m).comp WittVector.constantCoeff

theorem iterateFrobenius_eq_coeff_zero_pow (R : Type) [CommRing R] [ExpChar R p] (m : ℕ) (w : WittVector p R) :
    iterateFrobeniusCompConstantCoeff R m w = w.coeff 0 ^ p ^ m := rfl

variable {K : Type} [Field K] [CharP K p]

theorem iterateFrobenius_alg_eq_gt {ι γ : Type} (m : ℕ) (y : γ → ι)
    (P : MvPolynomial γ (WittVector p K)) :
    iterateFrobeniusCompConstantCoeff (Alg K fun _ : ι => m + 1) m
        (eval₂ (WittVector.map C) (fun l => genPt p (fun _ : ι => m + 1) K (y l)) P) =
      inclOf p (fun _ : ι => m + 1) K (rename y (map (iterateFrobeniusCompConstantCoeff K m) P)) := by
  have h : (iterateFrobeniusCompConstantCoeff (Alg K fun _ : ι => m + 1) m).comp
        (eval₂Hom (WittVector.map C) fun l => genPt p (fun _ : ι => m + 1) K (y l)) =
      (inclOf p (fun _ : ι => m + 1) K).toRingHom.comp
        ((rename y).toRingHom.comp (map (iterateFrobeniusCompConstantCoeff K m))) := by
    refine MvPolynomial.ringHom_ext (fun w => ?_) (fun l => ?_)
    · simp only [RingHom.coe_comp, Function.comp_apply, eval₂Hom_C, iterateFrobenius_eq_coeff_zero_pow,
        WittVector.map_coeff, map_C, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, rename_C, inclOf,
        aeval_C, MvPolynomial.algebraMap_eq, map_pow]
    · simp only [RingHom.coe_comp, Function.comp_apply, eval₂Hom_X', iterateFrobenius_eq_coeff_zero_pow, map_X,
        AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, rename_X, inclOf, aeval_X, Nat.add_sub_cancel]
  exact RingHom.congr_fun h P

end frobenius

section Sec159
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {ι : Type} {dep : ι → ℕ}

theorem prod_mem_wtLE_dep_sum_mem {ι' : Type} {ω : ι → ℝ} (S : Finset ι') (f : ι' → Alg K dep)
    (b : ι' → ℝ) (h : ∀ i ∈ S, f i ∈ wtLE p dep K ω (b i)) :
    ∏ i ∈ S, f i ∈ wtLE p dep K ω (∑ i ∈ S, b i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using one_alg_dep_mem_wtLE_dep (p := p) (dep := dep) (K := K) (ω := ω) le_rfl
  | insert j S hj ih =>
    rw [Finset.prod_insert hj, Finset.sum_insert hj]
    exact mul_mem_wtLE_dep_add (h j (Finset.mem_insert_self j S))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem pow_sub_pow_mem_mul_wtLE_dep {M : Submodule K (Alg K dep)} {x y : Alg K dep} {c : ℝ} (hc : 0 ≤ c)
    (hx : x ∈ wtLE p dep K 1 c) (hy : y ∈ wtLE p dep K 1 c) (hxy : x - y ∈ M) (E : ℕ) :
    x ^ E - y ^ E ∈ M * wtLE p dep K 1 (2 * E * c) := by
  have hs : ∑ i ∈ Finset.range E, x ^ i * y ^ (E - 1 - i) ∈ wtLE p dep K 1 (2 * E * c) := by
    refine Submodule.sum_mem _ fun i hi => ?_
    have hi' : i ≤ E := (Finset.mem_range.1 hi).le
    refine wtLE_dep_le_wtLE ?_ (mul_mem_wtLE_dep_add (pow_mem_wtLE_dep hx i) (pow_mem_wtLE_dep hy (E - 1 - i)))
    have h1 : (i : ℝ) * c ≤ E * c := mul_le_mul_of_nonneg_right (Nat.cast_le.2 hi') hc
    have h2 : ((E - 1 - i : ℕ) : ℝ) * c ≤ E * c :=
      mul_le_mul_of_nonneg_right (Nat.cast_le.2 (by omega)) hc
    linarith
  rw [← (Commute.all x y).geom_sum₂_mul E, Submodule.mul_comm]
  exact Submodule.mul_mem_mul hs hxy

theorem prod_mem_sub_prod_mem_mul_wtLE {ι' : Type} {M : Submodule K (Alg K dep)} (S : Finset ι')
    (f g : ι' → Alg K dep) {c s : ℝ} (hc : 0 ≤ c) (hf : ∀ i ∈ S, f i ∈ wtLE p dep K 1 c)
    (hg : ∀ i ∈ S, g i ∈ wtLE p dep K 1 c)
    (hfg : ∀ i ∈ S, f i - g i ∈ M * wtLE p dep K 1 s) :
    ∏ i ∈ S, f i - ∏ i ∈ S, g i ∈ M * wtLE p dep K 1 (s + S.card * c) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert j S hj ih =>
    have h6 : ∏ i ∈ S, g i ∈ wtLE p dep K 1 (S.card * c) := by
      have := prod_mem_wtLE_dep_sum_mem S g (fun _ => c) fun i hi => hg i (Finset.mem_insert_of_mem hi)
      rwa [Finset.sum_const, nsmul_eq_mul] at this
    rw [Finset.prod_insert hj, Finset.prod_insert hj, Finset.card_insert_of_notMem hj]
    rw [show f j * ∏ i ∈ S, f i - g j * ∏ i ∈ S, g i =
        (∏ i ∈ S, f i - ∏ i ∈ S, g i) * f j + (f j - g j) * ∏ i ∈ S, g i by ring]
    have hS0 : (0 : ℝ) ≤ S.card * c := mul_nonneg (Nat.cast_nonneg _) hc
    refine add_mem (mem_mul_wtLE_dep3 le_rfl ?_ (mul_mem_mul_wtLE
        (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
          (fun i hi => hg i (Finset.mem_insert_of_mem hi))
          (fun i hi => hfg i (Finset.mem_insert_of_mem hi)))
        (hf j (Finset.mem_insert_self j S))))
      (mem_mul_wtLE_dep3 le_rfl ?_
        (mul_mem_mul_wtLE (hfg j (Finset.mem_insert_self j S)) h6)) <;>
      · push_cast
        linarith

theorem span_mul_wtLE_dep {M : Submodule K (Alg K dep)} {y : Alg K dep} {s t : ℝ}
    (hy : y ∈ M * wtLE p dep K 1 s) :
    Submodule.span K {y} * wtLE p dep K 1 t ≤ M * wtLE p dep K 1 (s + t) := by
  refine Submodule.mul_le.2 fun a ha b hb => ?_
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 ha
  rw [smul_mul_assoc]
  exact Submodule.smul_mem _ c (mul_mem_mul_wtLE hy hb)

private theorem prod_mul_mem_mul_wtLE_dep_one {ι' : Type} [Fintype ι']
    (V : ι' → Submodule K (Alg K dep)) (N Z : Submodule K (Alg K dep)) (g : ι' → Alg K dep)
    {c c₁ c₂ : ℝ} (hc : 0 ≤ c) (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂)
    (hV : ∀ i, V i ≤ wtLE p dep K 1 c₁) (hg : ∀ i, g i ∈ wtLE p dep K 1 c₂)
    (eqGt5 : ∀ q : ι' → Alg K dep, (∀ i, q i ∈ V i) → ∏ i, g i * q i ∈ Z) (S : Finset ι') :
    ∀ z : ι' → Alg K dep, (∀ i, z i ∈ wtLE p dep K 1 c₁) →
      (∀ i ∈ S, z i ∈ (V i ⊔ N) * wtLE p dep K 1 c) → (∀ i ∉ S, z i ∈ V i) →
      ∏ i, g i * z i ∈
        (Z ⊔ N) * wtLE p dep K 1 (S.card * c + Fintype.card ι' * (c₁ + c₂)) := by
  classical
  have hA : (0 : ℝ) ≤ Fintype.card ι' * (c₁ + c₂) :=
    mul_nonneg (Nat.cast_nonneg _) (by linarith)
  induction S using Finset.induction_on with
  | empty =>
    intro z _ _ hz
    exact mem_mul_wtLE_dep (by simpa using hA)
      (Submodule.mem_sup_left (eqGt5 z fun i => hz i (Finset.notMem_empty i)))
  | insert j S hj ih =>
    intro z hz₁ h6 hzV
    let Pred41 : Alg K dep → Alg K dep := fun y => ∏ i, g i * Function.update z j y i
    have h8 : ∀ y, Pred41 y = y * Pred41 1 := by
      have h : ∀ w, ∏ i ∈ Finset.univ.erase j, g i * Function.update z j w i =
          ∏ i ∈ Finset.univ.erase j, g i * z i := fun w =>
        Finset.prod_congr rfl fun i hi => by
          rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
      intro y
      simp only [Pred41, ← Finset.mul_prod_erase _ _ (Finset.mem_univ j), Function.update_self, h]
      ring
    have hφ : Pred41 1 ∈ wtLE p dep K 1 (Fintype.card ι' * (c₁ + c₂)) := by
      have := prod_mem_wtLE_dep_sum_mem Finset.univ (fun i => g i * Function.update z j 1 i)
        (fun _ => c₂ + c₁) fun i _ => mul_mem_wtLE_dep_add (hg i) (by
          rcases eq_or_ne i j with rfl | hij
          · rw [Function.update_self]; exact one_alg_dep_mem_wtLE_dep hc₁
          · rw [Function.update_of_ne hij]; exact hz₁ i)
      rwa [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, add_comm c₂] at this
    have hcard : ((insert j S).card : ℝ) = S.card + 1 := by
      rw [Finset.card_insert_of_notMem hj]; push_cast; ring
    have hS0 : (0 : ℝ) ≤ S.card * c := mul_nonneg (Nat.cast_nonneg _) hc
    have hz : ∏ i, g i * z i = z j * Pred41 1 := by
      rw [← h8]; simp only [Pred41, Function.update_eq_self]
    rw [hz]
    refine Submodule.mul_induction_on (C := fun y => y * Pred41 1 ∈
        (Z ⊔ N) * wtLE p dep K 1 ((insert j S).card * c + Fintype.card ι' * (c₁ + c₂)))
      (h6 j (Finset.mem_insert_self j S)) (fun v fn94 b hb => ?_) (fun x y hx hy => ?_)
    · obtain ⟨v₁, hv₁, n₁, hn₁, rfl⟩ := Submodule.mem_sup.1 fn94
      have h1 : v₁ * Pred41 1 ∈
          (Z ⊔ N) * wtLE p dep K 1 (S.card * c + Fintype.card ι' * (c₁ + c₂)) := by
        rw [← h8]
        refine ih (Function.update z j v₁) (fun i => ?_) (fun i hi => ?_) (fun i hi => ?_)
        · rcases eq_or_ne i j with rfl | hij
          · rw [Function.update_self]; exact hV i hv₁
          · rw [Function.update_of_ne hij]; exact hz₁ i
        · rw [Function.update_of_ne (ne_of_mem_of_not_mem hi hj)]
          exact h6 i (Finset.mem_insert_of_mem hi)
        · rcases eq_or_ne i j with rfl | hij
          · rw [Function.update_self]; exact hv₁
          · rw [Function.update_of_ne hij]
            exact hzV i fun h => hi ((Finset.mem_insert.1 h).resolve_left hij)
      have h2 : n₁ * Pred41 1 ∈ (Z ⊔ N) * wtLE p dep K 1 (Fintype.card ι' * (c₁ + c₂)) :=
        mem_mul_wtLE_dep3 le_sup_right le_rfl (Submodule.mul_mem_mul hn₁ hφ)
      rw [show (v₁ + n₁) * b * Pred41 1 = v₁ * Pred41 1 * b + n₁ * Pred41 1 * b by ring]
      refine add_mem (mem_mul_wtLE_dep3 le_rfl ?_ (mul_mem_mul_wtLE h1 hb))
        (mem_mul_wtLE_dep3 le_rfl ?_ (mul_mem_mul_wtLE h2 hb)) <;>
        rw [hcard] <;> linarith
    · rw [add_mul]
      exact add_mem hx hy

theorem prod_mul_mem_mul {ι' : Type} [Fintype ι']
    (V : ι' → Submodule K (Alg K dep)) (N Z : Submodule K (Alg K dep)) (g z : ι' → Alg K dep)
    {c c₁ c₂ : ℝ} (hc : 0 ≤ c) (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂)
    (hV : ∀ i, V i ≤ wtLE p dep K 1 c₁) (hg : ∀ i, g i ∈ wtLE p dep K 1 c₂)
    (eqGt5 : ∀ q : ι' → Alg K dep, (∀ i, q i ∈ V i) → ∏ i, g i * q i ∈ Z)
    (hz : ∀ i, z i ∈ (V i ⊔ N) * wtLE p dep K 1 c) (hz₁ : ∀ i, z i ∈ wtLE p dep K 1 c₁) :
    ∏ i, g i * z i ∈ (Z ⊔ N) * wtLE p dep K 1 (Fintype.card ι' * (c + c₁ + c₂)) := by
  have h := prod_mul_mem_mul_wtLE_dep_one V N Z g hc hc₁ hc₂ hV hg eqGt5 Finset.univ z hz₁
    (fun i _ => hz i) (fun i hi => absurd (Finset.mem_univ i) hi)
  rw [Finset.card_univ] at h
  exact mem_mul_wtLE_dep3 le_rfl (le_of_eq (by ring)) h

end Sec159

section Sec4
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p]

theorem eval₂HomMapAlgebraMapEqGt_add_one_eq {α β : Type} (m : ℕ) (den : MvPolynomial α (WittVector p K)) :
    eval₂HomMapAlgebraMapEqGt p K (m + 1) (β := β) den =
      inclOf p _ K (rename Sum.inl (map (iterateFrobeniusCompConstantCoeff K m) den)) := by
  rw [← iterateFrobenius_alg_eq_gt m Sum.inl den, iterateFrobenius_eq_coeff_zero_pow, eval₂HomMapAlgebraMapEqGt, eval₂HomMapAlgebraMap,
    MvPolynomial.algebraMap_eq, Nat.add_sub_cancel, coe_eval₂Hom]

omit [Fact p.Prime] [CharP K p] in
theorem genPt_eq_inclOf_inl {α β : Type} (n : ℕ) (a : α) :
    genPtEqGt p K n (β := β) a = inclOf p _ K (X (.inl a)) := by
  rw [genPtEqGt, inclOf, aeval_X]

end Sec4

theorem map_totalDegree_le_totalDegree {γ R S : Type} [CommSemiring R] [CommSemiring S] (f : R →+* S)
    (P : MvPolynomial γ R) : (map f P).totalDegree ≤ P.totalDegree :=
  Finset.sup_mono (support_map_subset _ _)

end ExplicitBounds2.NSDominates.FieldCharImpAlgOfSize
