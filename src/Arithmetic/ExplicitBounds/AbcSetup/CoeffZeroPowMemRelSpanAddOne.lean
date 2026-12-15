import Arithmetic.CoreLib.JetTheory.EqAndMemSupport
import Arithmetic.ExplicitBounds.NSEq.AbsOneNone

noncomputable section

namespace ExplicitBounds2.AbcSetup

open CoreLib CoreLib.JetTheory.Jet MvPolynomial

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {ι : Type}

theorem inclOf_eq_gt_map [CharP K p] (n : ℕ) (F : MvPolynomial ι ℤ) :
    inclOf p (fun _ : ι => n) K (map (Int.castRingHom K) F) =
      (aeval (genPt p (fun _ : ι => n) K) F).coeff 0 ^ p ^ (n - 1) := by
  have : CharP (Alg K fun _ : ι => n) p :=
    charP_of_injective_algebraMap (MvPolynomial.C_injective _ K) p
  have : ExpChar (Alg K fun _ : ι => n) p := ExpChar.prime Fact.out
  have h : (inclOf p (fun _ : ι => n) K).toRingHom.comp (map (Int.castRingHom K)) =
      (iterateFrobenius (Alg K fun _ : ι => n) p (n - 1)).comp
        (WittVector.constantCoeff.comp (aeval (genPt p (fun _ : ι => n) K)).toRingHom) :=
    MvPolynomial.ringHom_ext (fun _ => by simp) fun _ => by simp [iterateFrobenius_def, inclOf]
  exact RingHom.congr_fun h F

private def zero6 (m : ℕ) (l : ι) : VarT fun _ : ι => m + 1 := ⟨(l, 0), Nat.succ_pos m⟩

omit [Fact p.Prime] in
private theorem genPt_eq_gt_add (m : ℕ) (l : ι) :
    (genPt p (fun _ : ι => m + 1) K l).coeff 0 = X (zero6 m l) := by
  simp only [genPt, WittVector.coeff_mk, Nat.succ_pos, ↓reduceDIte]
  rfl

omit [Fact p.Prime] in
private theorem inclOf_eq_gt_add_one_eq_zero (m : ℕ) (l : ι) :
    inclOf p (fun _ : ι => m + 1) K (X l) = X (zero6 m l) ^ p ^ m := by
  rw [inclOf, aeval_X, genPt_eq_gt_add, Nat.add_sub_cancel]

private theorem pow_mul_varWt_zero (m : ℕ) (τ : ι → ℝ) (l : ι) :
    ((p ^ m : ℕ) : ℝ) * (τ l * varWt p (zero6 m l)) = τ l := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  simp only [varWt, zero6, Nat.cast_pow, zero_add, pow_succ]
  field_simp

theorem coeff_zero_pow_mem_relSpan_add_one (m : ℕ) {κ : Type} (r : WittPt p κ (Alg K fun _ : ι => m + 1)) (k : ℕ)
    (i : κ) (hk : 1 ≤ k) : (r i).coeff 0 ^ p ^ m ∈ Arithmetic2.relSpan p K (m + 1) k r := by
  have hd : wdeg p (1 : κ → ℝ) (Finsupp.single (zero6 m i) (p ^ m)) = 1 := by
    rw [wdeg, Finsupp.weight_single, nsmul_eq_mul]
    exact pow_mul_varWt_zero m 1 i
  have hs : ∀ a ∈ (X (zero6 m i) ^ p ^ m : Alg K fun _ : κ => m + 1).support,
      a = Finsupp.single (zero6 m i) (p ^ m) := fun a ha => by
    rw [X_pow_eq_monomial] at ha
    exact Finset.mem_singleton.1 (support_monomial_subset ha)
  refine Submodule.mem_map.2 ⟨X (zero6 m i) ^ p ^ m,
    Submodule.mem_inf.2 ⟨mem_wtGE_dep_iff.2 fun a ha => ?_, mem_wtLE_dep_iff.2 fun a ha => ?_⟩, ?_⟩
  · rw [hs a ha, hd]
  · rw [hs a ha, hd]
    exact_mod_cast hk
  · change ev K (fun _ : κ => m + 1) r (X (zero6 m i) ^ p ^ m) = _
    rw [map_pow, ev, aeval_X]
    rfl

theorem inclOf_eq_gt_add_one_mem_wtLE4 (m : ℕ) (F : MvPolynomial ι K) (τ : ι → ℝ) (t₀ : ℝ)
    (ht : 0 ≤ t₀) (hτ : ∀ l ∈ F.vars, τ l ≤ t₀) :
    inclOf p (fun _ : ι => m + 1) K F ∈ wtLE p _ K τ (t₀ * F.totalDegree) := by
  classical
  refine mem_wtLE_dep_iff.2 fun b hb => ?_
  obtain ⟨a, ha, rfl⟩ := AuxPoly.aux115 (f := zero6 m)
    (e := fun _ => p ^ m) (fun l => inclOf_eq_gt_add_one_eq_zero m l) hb
  have hw : wdeg p τ (AuxPoly.up (zero6 m) (fun _ => p ^ m) a) = Finsupp.weight τ a :=
    AuxPoly.weight_eq_weight (fun l => pow_mul_varWt_zero m τ l) a
  rw [hw, Finsupp.weight_apply, Finsupp.sum]
  have hle : ∑ l ∈ a.support, (a l : ℝ) ≤ F.totalDegree := by exact_mod_cast le_totalDegree ha
  calc ∑ l ∈ a.support, a l • τ l ≤ ∑ l ∈ a.support, t₀ * a l :=
        Finset.sum_le_sum fun l hl => by
          rw [nsmul_eq_mul, mul_comm]
          exact mul_le_mul_of_nonneg_right
            (hτ l ((mem_vars_iff_mem_support l).2 ⟨a, ha, hl⟩)) (Nat.cast_nonneg _)
    _ ≤ t₀ * F.totalDegree := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left hle ht

theorem eq_gt_add_one_intPt_inclOf_eq [CharP K p] (m : ℕ) (F : MvPolynomial ι K) (z : ι → ℤ) :
    ev K (fun _ : ι => m + 1) (intPt p K z) (inclOf p (fun _ : ι => m + 1) K F) =
      eval (fun l => (z l : K)) F := by
  have : ExpChar K p := ExpChar.prime Fact.out
  rw [← AlgHom.comp_apply, inclOf, comp_aeval]
  refine (congrArg (fun x => aeval x F) (funext fun l => ?_)).trans rfl
  rw [genPt_eq_gt_add, Nat.add_sub_cancel, map_pow, ev, aeval_X]
  change WittVector.constantCoeff (z l : WittVector p K) ^ p ^ m = (z l : K)
  rw [map_intCast, ← iterateFrobenius_def, map_intCast]

theorem factPrime34 : NSEq.FactPrimeField8 := by
  intro p hp K hK hc ι hι n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  refine ⟨fun F => inclOf_eq_gt_map (m + 1) F, fun κ r k i hk => ?_,
    fun F τ t₀ ht hτ => inclOf_eq_gt_add_one_mem_wtLE4 m F τ t₀ ht hτ, fun F z => eq_gt_add_one_intPt_inclOf_eq m F z⟩
  rw [Nat.add_sub_cancel]
  exact coeff_zero_pow_mem_relSpan_add_one m r k i hk

end ExplicitBounds2.AbcSetup
