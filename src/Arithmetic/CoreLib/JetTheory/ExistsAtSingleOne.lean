module

public import Arithmetic.CoreLib.JetTheory.ExistsAtEqGtBasisVecInvMulBasisVec
import Arithmetic.CoreLib.JetTheory.MapMulAdd

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace CoreLib.JetTheory
open MetricCone CoreLib.ModP
variable {p m : ℕ} [Fact p.Prime] {Ω : FinSystem.{0} (Fbar p)} {κ : ℝ} (X : ActSysActionStruct m Ω κ) {ι : Type}

private def basisMonomialsReprOmit (p m : ℕ) : (ZMod (p ^ (m + 1)))[X] ≃ₗ[ZMod (p ^ (m + 1))] VecPow p m := (basisMonomials _).repr

omit [Fact p.Prime] in
private theorem basisMonomials_pow_eq_basisVec (l : ℕ) : basisMonomialsReprOmit p m (Polynomial.X ^ l) = basisVec l := by
  rw [← monomial_one_right_eq_X_pow]
  exact (basisMonomials _).repr_self l

omit [Fact p.Prime] in
private theorem basisMonomials_mul_eq_eqGt (f : (ZMod (p ^ (m + 1)))[X]) :
    basisMonomialsReprOmit p m (Polynomial.X * f) = eq_gt_eq_gt2 p m (· + 1) (basisMonomialsReprOmit p m f) := by
  induction f using Polynomial.induction_on' with
  | add f g hf hg => rw [mul_add, map_add, map_add, map_add, hf, hg]
  | monomial l c =>
    simp only [← smul_X_eq_monomial, mul_smul_comm, ← pow_succ', _root_.map_smul, basisMonomials_pow_eq_basisVec, eqGt_basisVec_eq_basisVec]

private def span2 (p m : ℕ) : Ideal (ZMod (p ^ (m + 1)))[X] :=
  Ideal.span {Polynomial.X - 1, (p : (ZMod (p ^ (m + 1)))[X])}

omit [Fact p.Prime] in
private theorem sub_one_mem_span : Polynomial.X - 1 ∈ span2 p m := Ideal.subset_span (by simp)

omit [Fact p.Prime] in
private theorem mem35 : (p : (ZMod (p ^ (m + 1)))[X]) ∈ span2 p m := Ideal.subset_span (by simp)

omit [Fact p.Prime] in
private theorem pow_sub_one_mem_span_pow_add : Polynomial.X ^ p ^ m - 1 ∈ span2 p m ^ (m + 1) := by
  simpa using SModEq.sub_mem.1 (SModEq.pow_pow_add_one mem35 (SModEq.sub_mem.2 sub_one_mem_span) m)

omit [Fact p.Prime] in
private theorem eval_one_eq_zero {f : (ZMod (p ^ (m + 1)))[X]} (h : f ∈ span2 p m ^ (m + 1)) : f.eval 1 = 0 := by
  have le : (span2 p m).map (evalRingHom 1) ≤ Ideal.span {(p : ZMod (p ^ (m + 1)))} := by
    rw [span2, Ideal.map_span, Ideal.span_le]
    rintro _ ⟨_, rfl | rfl, rfl⟩ <;> simp
  have hm := Ideal.mem_map_of_mem (evalRingHom 1) h
  rw [Ideal.map_pow] at hm
  have h0 := Ideal.pow_right_mono le (m + 1) hm
  rwa [Ideal.span_singleton_pow, ← Nat.cast_pow, ZMod.natCast_self, Ideal.span_singleton_zero, Ideal.mem_bot] at h0

private theorem absAbs_cast_and_basisMonomials (n : ℕ) {f : (ZMod (p ^ (m + 1)))[X]} (hf : f ∈ span2 p m ^ n) :
    ∃ G : Struct50 p m, X.AbsAbs Nat.cast G ∧ basisMonomialsReprOmit p m f ∈ G ∧ ∀ v ∈ G, (basisMonomialsReprOmit p m).symm v ∈ span2 p m ^ n := by
  induction n generalizing f with
  | zero =>
    exact ⟨_, .absAbs_supportedTheorem (basisMonomialsReprOmit p m f).support, (Finsupp.mem_supported _ _).2 subset_rfl, fun _ _ => by simp⟩
  | succ n ih =>
    have hX : ∀ g, (eq_gt_eq_gt2 p m (· + 1) - LinearMap.id : VecPow p m →ₗ[_] _) (basisMonomialsReprOmit p m g) =
        basisMonomialsReprOmit p m ((Polynomial.X - 1) * g) := fun g => by
      rw [sub_mul, one_mul, map_sub, basisMonomials_mul_eq_eqGt]; rfl
    have hp : ∀ g, ((p : ZMod (p ^ (m + 1))) • LinearMap.id (R := ZMod (p ^ (m + 1)))) (basisMonomialsReprOmit p m g) =
        basisMonomialsReprOmit p m (p * g) := fun g => by
      rw [← nsmul_eq_mul, map_nsmul, LinearMap.smul_apply, LinearMap.id_apply, Nat.cast_smul_eq_nsmul]
    rw [pow_succ' (span2 p m)] at hf
    conv at hf => enter [1, 1]; rw [span2, Ideal.span_insert]
    rw [Ideal.sup_mul] at hf
    obtain ⟨_, h₁, _, h₂, rfl⟩ := Submodule.mem_sup.1 hf
    obtain ⟨y, hy, rfl⟩ := Ideal.mem_span_singleton_mul.1 h₁
    obtain ⟨z, hz, rfl⟩ := Ideal.mem_span_singleton_mul.1 h₂
    obtain ⟨G, hG, x2, x3⟩ := ih hy
    obtain ⟨G', hG', x4, x5⟩ := ih hz
    have sub : ∀ v ∈ G ⊔ G', (basisMonomialsReprOmit p m).symm v ∈ span2 p m ^ n := fun v fn94 => by
      obtain ⟨u, hu, u', hu', rfl⟩ := Submodule.mem_sup.1 fn94
      exact map_add (basisMonomialsReprOmit p m).symm u u' ▸ add_mem (x3 u hu) (x5 u' hu')
    refine ⟨_, (hG.aux20 hG').aux29, ?_, fun v fn94 => ?_⟩
    · rw [map_add, ← hX, ← hp]
      exact Submodule.add_mem_sup ⟨_, Submodule.mem_sup_left x2, rfl⟩ ⟨_, Submodule.mem_sup_right x4, rfl⟩
    · obtain ⟨_, ⟨u, hu, rfl⟩, _, ⟨u', hu', rfl⟩, rfl⟩ := Submodule.mem_sup.1 fn94
      rw [← (basisMonomialsReprOmit p m).apply_symm_apply u, ← (basisMonomialsReprOmit p m).apply_symm_apply u', hX, hp, ← map_add,
        LinearEquiv.symm_apply_apply, pow_succ' (span2 p m)]
      exact add_mem (Ideal.mul_mem_mul sub_one_mem_span (sub u hu)) (Ideal.mul_mem_mul mem35 (sub u' hu'))

private theorem absAbs_cast_basisVec_pow : X.AbsAbs Nat.cast (fn287 (basisVec (p ^ m) - basisVec 0)) := by
  have hq : p ^ m ≠ 0 := pow_ne_zero _ (Fact.out : p.Prime).ne_zero
  have h0 : (basisMonomialsReprOmit p m).symm (basisVec 0) = 1 := by rw [← basisMonomials_pow_eq_basisVec, LinearEquiv.symm_apply_apply, pow_zero]
  have h1 : (basisMonomialsReprOmit p m).symm (basisVec (p ^ m)) = Polynomial.X ^ p ^ m := by
    rw [← basisMonomials_pow_eq_basisVec, LinearEquiv.symm_apply_apply]
  obtain ⟨G, hG, mem, sub⟩ := absAbs_cast_and_basisMonomials X (m + 1) pow_sub_one_mem_span_pow_add
  rw [← h0, ← h1, ← map_sub, LinearEquiv.apply_symm_apply] at mem
  convert hG.zero3 {p ^ m, 0}
  refine le_antisymm ((Submodule.span_singleton_le_iff_mem _ _).2
    ⟨mem, sub_mem (basisVec_vecPow_mem_supportedTheorem (by simp)) (basisVec_vecPow_mem_supportedTheorem (by simp))⟩) fun v fn94 => ?_
  obtain ⟨fn94, hs⟩ := fn94
  rw [supportedTheoremSet, Finsupp.supported_eq_span_single, Set.image_pair] at hs
  obtain ⟨b, c, rfl⟩ := Submodule.mem_span_pair.1 hs
  have e : b + c = 0 := by
    have h := eval_one_eq_zero (sub _ fn94)
    rw [map_add, _root_.map_smul, _root_.map_smul, h0, h1] at h
    simpa using h
  exact Submodule.mem_span_singleton.2 ⟨b, by rw [eq_neg_of_add_eq_zero_right e, smul_sub, neg_smul, sub_eq_add_neg]⟩

theorem ActSysActionStruct.existsAt_single_one {a : ℕ} {v : VecPow p m} (h : v a = 1) : X.ExistsAtToLpUnit (Finsupp.single a 1) (fn287 v) := by
  have hq : p ^ m ≠ 0 := pow_ne_zero _ (Fact.out : p.Prime).ne_zero
  have h₁ : X.ExistsAtToLpUnit (Finsupp.single (p ^ m) 1) (fn287 (basisVec (p ^ m) - basisVec 0)) := by
    refine .aux453 m ((absAbs_cast_basisVec_pow X).2 _ ((Submodule.span_singleton_le_iff_mem _ _).2 (sub_mem ?_ ?_)))
    · exact basisVec_vecPow_mem_supportedTheorem (by simp)
    · exact basisVec_vecPow_mem_supportedTheorem (by simp [hq.symm])
  let f : VecPow p m →ₗ[ZMod (p ^ (m + 1))] VecPow p m :=
    (Finsupp.lapply (p ^ m)).smulRight (basisVec a) - (Finsupp.lapply 0).smulRight (v.erase a)
  have h6 : ∀ u, f u = u (p ^ m) • basisVec a - u 0 • v.erase a := fun _ => rfl
  have hf : Eq6 f (Finsupp.single (p ^ m) (1 : ℤ)) (Finsupp.single a (1 : ℤ)) := fun l => by
    rw [h6]
    by_cases hl : l = p ^ m
    · subst hl
      simpa [hq.symm] using basisVec_vecPow_mem_supportedTheorem (show a ∈ {l' | Finsupp.single a (1 : ℤ) l' = 1} by simp)
    · refine eq_zero_of_mem_supportedTheorem.2 fun l' hl' => ?_
      have : l' = a := by
        by_contra h8
        exact hl' (by simp [hl, h8])
      simp [this, Finsupp.single_eq_of_ne' hl]
  have e : f (basisVec (p ^ m) - basisVec 0) = v := by
    rw [h6]
    conv_rhs => rw [← Finsupp.single_add_erase a v, h]
    simp [hq.symm]
  have key := ((AbsAbs.absAbs2 (Submodule.fg_span_singleton _) h₁).map hf).existsAt3
  rwa [Submodule.map_span, Set.image_singleton, e] at key

end CoreLib.JetTheory
