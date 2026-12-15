module

public import Arithmetic.CoreLib.ProjLine.LeISup

@[expose] public section

open Filter hiding map comap map_mono comap_mono comap_comap map_map
open Topology Polynomial
open scoped BigOperators
noncomputable section
namespace CoreLib
namespace ProjLine
namespace NSAbsOneZero
open LatticeSystem.Sub FinSystem NSDegNatDegree
variable {K : Type} [Field K] {M : FinSystem.{0} K}

theorem binaryMonomials_add_one_mul (p : K × K) (α β : K) (e : ℕ) :
    binaryMonomials p (e + 1) * eqAddOne α β e = (α * p.1 + β * p.2) • binaryMonomials p e := by
  ext u j
  have h₁ : e + 1 - 1 - (j + 1) = e - 1 - j := by omega
  have h₂ : e + 1 - 1 - j = e - 1 - j + 1 := by omega
  simp only [mul_eqAdd_eq_succ, binaryMonomials, Fin.val_succ, Fin.val_castSucc, h₁, h₂, Matrix.smul_apply, smul_eq_mul]
  ring

theorem binaryMonomials_smul_eq_pow (c : K) (p : K × K) (e : ℕ) : binaryMonomials (c • p) e = c ^ (e - 1) • binaryMonomials p e := by
  ext u j
  have : c ^ (e - 1) = c ^ (j : ℕ) * c ^ (e - 1 - j) := by
    rw [← pow_add]
    congr 1
    omega
  simp only [binaryMonomials, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, Matrix.smul_apply, mul_pow, this]
  ring

theorem pullback_eqAdd_bot_sub {α β : K} (h : (α, β) ≠ 0) (e : ℕ) : pullback (eqAddOne α β e) (⊥ : M.Sub _) = ⊥ := by
  obtain ⟨s, hs⟩ := mul_eqAdd_eq_one2
    ((Semifield.isCoprime_iff (m := α) (n := β)).2 (by simpa [imp_iff_not_or] using h)) e
  exact pullback_bot_sub_eq2 hs

theorem ne_zero29 {p : K × K} (hp : p ≠ 0) : (p.2, -p.1) ≠ 0 := fun h =>
  hp (Prod.ext (neg_eq_zero.1 (congrArg Prod.snd h)) (congrArg Prod.fst h))

theorem dimOf_eq_dimOf_eq_map_binaryMonomials_add {p : K × K} (hp : p ≠ 0) {e : ℕ} (A : M.Sub (Fin (e + 1))) :
    dimOf A = dimOf (M := M) (A.map (binaryMonomials p (e + 1))) + dimOf (M := M) (A.pullback (eqAddOne p.2 (-p.1) e)) :=
  dimOf_eq_dimOf_eq_map_add_dimOf (pullback_eqAdd_bot_sub (ne_zero29 hp) e) (pullback_eq_tov747052_binaryMonomials hp e) A

theorem pullback_eqAdd_map_binaryMonomials {p : K × K} {α β : K} (h : α * p.1 + β * p.2 ≠ 0) {e : ℕ} (A : M.Sub (Fin (e + 1))) :
    (A.pullback (eqAddOne α β e)).map (binaryMonomials p e) ≤ A.map (binaryMonomials p (e + 1)) := by
  rw [← map_smul_eq_map2 h.isUnit, ← binaryMonomials_add_one_mul, ← LatticeSystem.Sub.map_eq_map_mul]
  exact map_le_map2 _ (pullback_map_le _ A)

theorem eq109 {a : fn2 M} (h : a.MapEqAddLe) {p : K × K} (hp : p ≠ 0) : Monotone fun e => (a e).map (binaryMonomials p e) := by
  obtain ⟨α, β, hl⟩ : ∃ α β, α * p.1 + β * p.2 ≠ 0 := by
    by_cases h₁ : p.1 = 0
    · exact ⟨0, 1, by simpa using fun h₂ => hp (Prod.ext h₁ h₂)⟩
    · exact ⟨1, 0, by simpa⟩
  exact monotone_nat_of_le_succ fun e => (map_le_map2 _ (map_le_iff_le_pullback.1 (h α β e))).trans (pullback_eqAdd_map_binaryMonomials hl _)

theorem pointOf_mul_pointOf_one {s s' : OnePoint K} (h : s' ≠ s) : (pointOf s).2 * (pointOf s').1 + -(pointOf s).1 * (pointOf s').2 ≠ 0 := by
  induction s using OnePoint.rec <;> induction s' using OnePoint.rec
  · exact absurd rfl h
  · simp [pointOf]
  · simp [pointOf]
  · simpa [pointOf, add_neg_eq_zero] using h

theorem mul_pointOf_one_add {α β : K} (h : (α, β) ≠ 0) :
    ∀ᶠ s : OnePoint K in cofinite, α * (pointOf s).1 + β * (pointOf s).2 ≠ 0 := by
  obtain ⟨s₀, c, hc, e⟩ := eq_and_eq_zero (p := (-β, α)) fun h' =>
    h (Prod.ext (congrArg Prod.snd h') (neg_eq_zero.1 (congrArg Prod.fst h')))
  have hα : α = c * (pointOf s₀).2 := congrArg Prod.snd e
  have hβ : β = c * -(pointOf s₀).1 := by rw [mul_neg, ← neg_eq_iff_eq_neg]; exact congrArg Prod.fst e
  filter_upwards [eventually_cofinite_ne s₀] with s hs
  rw [hα, hβ, mul_assoc, mul_assoc, ← mul_add]
  exact mul_ne_zero hc (pointOf_mul_pointOf_one hs)

theorem AbsOneZero.pullback_mulMatrix_add_map {q : K[X]} {m : ℕ} (h : AbsOneZero q m) (e : ℕ) :
    ∀ᶠ s : OnePoint K in cofinite, ∀ A : M.Sub (Fin (e + m)),
      (A.pullback (mulMatrix q e (e + m))).map (binaryMonomials (pointOf s) e) ≤ A.map (binaryMonomials (pointOf s) (e + m)) := by
  induction h with
  | one => exact .of_forall fun s A => by rw [show mulMatrix (1 : K[X]) e (e + 0) = 1 from mulMatrix_one_eq_one e]; simp
  | @cons α β h₀ q m hq ih =>
    filter_upwards [ih, mul_pointOf_one_add h₀] with s hs hl A
    rw [← mulMatrix_mul_mulMatrix_eq _ (e' := e + m) (by have := hq.natDegree_le2; omega), ← pullback_eq_pullback_mul]
    refine (hs _).trans ?_
    have := pullback_eqAdd_map_binaryMonomials hl (e := e + m) A
    rwa [eqAdd_eq_mulMatrix_mul] at this

theorem dimOf_le_sum_mem_of_exists_absOne (T : Finset (OnePoint K)) : ∃ q, AbsOneZero q T.card ∧ ∀ e e', e' = e + T.card →
    ∀ A : M.Sub (Fin e'), dimOf A ≤ ∑ s ∈ T, dimOf (M := M) (A.map (binaryMonomials (pointOf s) e')) +
      dimOf (M := M) (A.pullback (mulMatrix q e e')) := by
  classical
  induction T using Finset.induction_on with
  | empty => exact ⟨1, .one, by rintro e _ rfl A; simp [mulMatrix_one_eq_one]⟩
  | insert s T hs ih =>
    obtain ⟨q, hq, ih⟩ := ih
    rw [Finset.card_insert_of_notMem hs]
    refine ⟨_, hq.cons (ne_zero29 (ne_zero34 s)), ?_⟩
    intro e e' he A
    obtain rfl : e' = e + T.card + 1 := he
    have h₁ := dimOf_eq_dimOf_eq_map_binaryMonomials_add (ne_zero34 s) (e := e + T.card) A
    have h₂ := ih e _ rfl (pullback (eqAddOne (pointOf s).2 (-(pointOf s).1) (e + T.card)) A)
    have h₃ := Finset.sum_le_sum fun s' (hs' : s' ∈ T) =>
      dimOf_le_dimOf2 (pullback_eqAdd_map_binaryMonomials (pointOf_mul_pointOf_one (ne_of_mem_of_not_mem hs' hs)) (e := e + T.card) A)
    rw [pullback_eq_pullback_mul, eqAdd_eq_mulMatrix_mul, mulMatrix_mul_mulMatrix_eq _ (by have := hq.natDegree_le2; omega), ← eqAdd_eq_mulMatrix_mul] at h₂
    rw [Finset.sum_insert hs]
    linarith

theorem dimOf_eq_zero3 (A : M.Sub (Fin 0)) : dimOf A = 0 := by rw [eq250 A ⊥, dimOf_bot_sub_eq]

theorem dimOf_le_sum_mem_dimOf_eq (T : Finset (OnePoint K)) (A : M.Sub (Fin T.card)) :
    dimOf A ≤ ∑ s ∈ T, dimOf (M := M) (A.map (binaryMonomials (pointOf s) T.card)) := by
  obtain ⟨q, -, h⟩ := dimOf_le_sum_mem_of_exists_absOne (M := M) T
  simpa only [dimOf_eq_zero3, add_zero] using h 0 _ (zero_add _).symm A

theorem dimOf_le_mul [Infinite K] {e : ℕ} {A : M.Sub (Fin e)} {ρ : ℝ}
    (h : ∀ᶠ s : OnePoint K in cofinite, dimOf (M := M) (A.map (binaryMonomials (pointOf s) e)) ≤ ρ) : dimOf A ≤ e * ρ := by
  have : Infinite (OnePoint K) := .of_injective _ OnePoint.coe_injective
  obtain ⟨T, hT, rfl⟩ := (Set.infinite_of_finite_compl h).exists_subset_card_eq e
  refine (dimOf_le_sum_mem_dimOf_eq T A).trans ?_
  simpa using Finset.sum_le_card_nsmul T _ ρ fun s hs => hT hs

theorem dimOf_iSup_le_mul [Infinite K] {a : fn2 M} (h : a.MapEqAddLe) {ρ : ℝ}
    (h6 : ∀ s e, dimOf (M := M) ((a e).map (binaryMonomials (pointOf s) e)) ≤ ρ) (e : ℕ) : dimOf (a.iSupFinImp e) ≤ e * ρ := by
  rw [iSup_eq_iSup5]
  refine dimOf_iSup_sub_le (directed_le2 h e) fun x => dimOf_le_mul ?_
  filter_upwards [x.2.pullback_mulMatrix_add_map (M := M) e] with s hs
  exact (dimOf_le_dimOf2 (hs _)).trans (h6 s _)

theorem tendsto_cofinite_zero2 {ι : Type} {f : ι → ℝ} {c : ℝ} (h₀ : ∀ i, 0 ≤ f i)
    (h : ∀ T : Finset ι, ∑ i ∈ T, f i ≤ c) : Tendsto f cofinite (𝓝 0) :=
  (summable_of_sum_le h₀ h).tendsto_cofinite_zero

theorem tendsto_eq_gt_dimOf_eq_iSup_map {a : fn2 M} (h : a.MapEqAddLe) {ρ C : ℝ}
    (h6 : ∀ s e, dimOf (M := M) ((a e).map (binaryMonomials (pointOf s) e)) ≤ ρ) (hlg : ∀ e : ℕ, e * ρ - C ≤ dimOf (a e)) :
    Tendsto (fun s => dimOf (M := M) (⨆ e, (a e).map (binaryMonomials (pointOf s) e))) cofinite (𝓝 ρ) := by
  have := tendsto_cofinite_zero2 (f := fun s => ρ - dimOf (M := M) (⨆ e, (a e).map (binaryMonomials (pointOf s) e))) (c := C)
    (fun s => sub_nonneg.2 (dimOf_iSup_sub_le (eq109 h (ne_zero34 s)).directed_le (h6 s))) fun T => by
      have h₁ := (hlg _).trans (dimOf_le_sum_mem_dimOf_eq T (a _))
      have h₂ := Finset.sum_le_sum fun s (_ : s ∈ T) =>
        dimOf_le_dimOf2 (le_iSup (α := M.Sub Unit) (fun e => (a e).map (binaryMonomials (pointOf s) e)) T.card)
      rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
      linarith
  simpa using this.const_sub ρ

end NSAbsOneZero
end ProjLine
end CoreLib
