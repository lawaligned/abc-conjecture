import Arithmetic.E.Lifting.Lifts
import Arithmetic.CoreLib.ModP.IndepPaired

open scoped NNReal
noncomputable section
namespace Arithmetic2.E.Lifting
open CoreLib CoreLib.ModP MetricCone

namespace FactPrimeImpFactPrimeDefFactPrime

section Cone
variable {X : Type*} [MetricSpace X] [MetricCone X] [Convexity X]

theorem inner__eq_inner__add_inner_2 (x y : X) : inner_ x (x ⊞₂ y) = nrm x ^ 2 + inner_ x y := by
  rw [inner_, nrm_pow_eq_nrm_pow_add_nrm, dist_eq_nrm2, inner_]; ring

theorem dist_ge_zero_smul_pow_eq_dist (x y : X) : dist (x ⊞₂ y) ((2 : ℝ≥0) • x) ^ 2 = dist x y ^ 2 := by
  rw [dist_pow_eq_pow_add, dist_pow_eq_pow_add x y, nrm_pow_eq_nrm_pow_add_nrm, nrm_smul_eq_mul_nrm, inner__smul_eq_mul_inner_2, inner__eq_inner_ (x ⊞₂ y) x, inner__eq_inner__add_inner_2]
  push_cast; ring
end Cone

section Span
variable {K : Type} [Field K] {W : FieldSystem K} [W.IsDense] {Γ Δ : Type}

theorem dist_pow_eq_dist2 {Z : Omega → Γ} {Z' : Omega → Δ} (h : Indep Z Z') {a b : W.M.F} (ha : InPolar a) (hb : InPolar b)
    (hab : InPolar (a ⊞₂ b)) (fa : DependsOnRV Z a) (fb : DependsOnRV Z b) {x x' y y' : W.M.F}
    (hx : x ∈ {u | ∃ c d : ℝ≥0, u = c • a ⊞₂ d • b}) (hx' : x' ∈ {u | ∃ c d : ℝ≥0, u = c • a ⊞₂ d • b})
    (hy : DependsOnRV Z' y) (hy' : DependsOnRV Z' y') :
    dist (x ⊞₂ y) (x' ⊞₂ y') ^ 2 = dist x x' ^ 2 + dist y y' ^ 2 ∧ inner_ (x ⊞₂ y) (x' ⊞₂ y') = inner_ x x' + inner_ y y' := by
  obtain ⟨B, hB, hB'⟩ := h.aux426
  have flat := zeroMem_abs_exists_ge a b
  refine (dist_pow_eq_dist5 (B := B) ⟨flat.zero, flat.smul, flat.box⟩ ?_ hx hx' (hy.offPart hB') (hy'.offPart hB')).imp_right And.left
  rintro _ ⟨c, d, rfl⟩
  exact ⟨inPolar_smul ha hb hab (fun q hq => ⟨ha.inner__eq_zero3 (fa.existsSupported h.1) hq, hb.inner__eq_zero3 (fb.existsSupported h.1) hq⟩) c d,
    (zeroZero_abs_supported_and B).1.box _ ((zeroZero_abs_supported_and B).1.smul c _ (fa.on hB)) _ ((zeroZero_abs_supported_and B).1.smul d _ (fb.on hB))⟩
end Span

section Tower
variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : ModPSystem p} [W.IsDense] {n j : ℕ} {η l : ℝ}

omit [Fact p.Prime] in
theorem isUniform_paired_eq_gt {E₁ E₂ : Omega → ZMod (p ^ n)} (h : IsUniform (paired E₁ E₂)) :
    IsUniform (paired (fun ω => -E₂ ω) (addMul E₁ E₂ 0)) := by
  have := NSImpFinSize.isUniform17 h
    { toFun := fun q => (-q.2, q.1), invFun := fun q => (q.2, -q.1),
      left_inv := fun q => by simp, right_inv := fun q => by simp }
  convert this using 1
  funext ω
  simp [addMul, paired]

theorem isUniform_paired_addMul_sub {E₁ E₂ : Omega → ZMod (p ^ n)} (h : IsUniform (paired E₁ E₂)) :
    IsUniform (paired E₂ (addMul E₁ E₂ (-1))) ∧ IsUniform (paired (addMul E₁ E₂ 0) (addMul E₁ E₂ (-1))) := by
  obtain ⟨h6, powMulAddPowAdd, ind⟩ := isUniform_paired_iff_isUniform.1 (EqEq.isUniform_paired_addMul h (-1))
  obtain ⟨h8, indA⟩ := NSPred10.shift powMulAddPowAdd ind.symm fun c => c
  have e : (fun ω => E₂ ω + addMul E₁ E₂ (-1) ω) = addMul E₁ E₂ 0 := funext fun ω => by simp [addMul]
  rw [e] at h8 indA
  exact ⟨isUniform_paired_iff_isUniform.2 ⟨powMulAddPowAdd, h6, ind.symm⟩, isUniform_paired_iff_isUniform.2 ⟨h8, h6, indA⟩⟩

variable (T : TowerConstants2 W n l η)

theorem zero_sub_one_eq (hj : j < n) (hle : Le (T.G j) (T.G (j + 1)))
    (hU : EqvIsUniformImp fun E => T.G (j + 1) E ⊞₂ T.G j E)
    (h9 : Le (fun E => T.G (j + 1) E ⊞₂ T.G j E) fun E => T.G (j + 1) E ⊞₂ T.G j E)
    {E₁ E₂ : Omega → ZMod (p ^ n)} (hE : IsUniform (paired E₁ E₂)) (σ : ℤ) :
    fn215 T j E₁ E₂ 0 ⊞₂ fn215 T j E₁ E₂ (-1) =
      toNNRealDefAddMul η l • ((T.G (j + 1) (addMul E₁ E₂ σ) ⊞₂ T.G j (addMul E₁ E₂ σ)) ⊞₂ (T.G (j + 1) E₂ ⊞₂ T.G j E₂)) := by
  set U : (Omega → ZMod (p ^ n)) → W.M.F := fun E => T.G (j + 1) E ⊞₂ T.G j E
  set A := addMul E₁ E₂ 0
  set B := addMul E₁ E₂ (-1)
  obtain ⟨h10, hAB⟩ := isUniform_paired_addMul_sub hE
  obtain ⟨u₁, powMulAddPowAdd, -⟩ := isUniform_paired_iff_isUniform.1 hE
  obtain ⟨h8, h6, x2⟩ := isUniform_paired_iff_isUniform.1 hAB
  have h₀ : T.G (j + 1) A ⊞₂ T.G j E₂ = T.G (j + 1) A ⊞₂ T.G j B := by
    have := hle _ _ (isUniform_paired_eq_gt hE)
    rw [T.leIsUniformImp j hj.le E₂ powMulAddPowAdd] at this
    rw [eq70, ← this, eq70]
    congr 2
    funext ω
    simp [B, addMul]; ring
  have h₁ : T.G (j + 1) B ⊞₂ T.G j E₂ = T.G (j + 1) B ⊞₂ T.G j A := by
    have := hle _ _ h10
    rw [eq70, ← this, eq70]
    congr 2
    funext ω
    simp [A, addMul]
  have h₂ := (dist_pow_eq_dist4 x2 ((T.eqvIs3 (j + 1) hj).inPolar A h8) ((T.eqvIs3 j hj.le).inPolar A h8) (hU.inPolar A h8)
    ((T.eqvIs3 (j + 1) hj).eqv.dependsOnRV h8) ((T.eqvIs3 j hj.le).eqv.dependsOnRV h8) ((T.eqvIs3 j hj.le).eqv.dependsOnRV h6)
    ((T.eqvIs3 (j + 1) hj).eqv.dependsOnRV h6)).2.2
  have h₃ : U A ⊞₂ U B = U E₂ ⊞₂ U B := by
    rw [← h9 _ _ h10]
    congr 2
    funext ω
    simp [A, addMul]
  have step : ∀ t : ℤ, U (addMul E₁ E₂ (t + 1)) ⊞₂ U E₂ = U (addMul E₁ E₂ t) ⊞₂ U E₂ := fun t => by
    rw [← h9 _ _ (EqEq.isUniform_paired_addMul hE t)]
    congr 2
    funext ω
    simp [addMul]; ring
  have shift : ∀ m : ℤ, U (addMul E₁ E₂ (σ + m)) ⊞₂ U E₂ = U (addMul E₁ E₂ σ) ⊞₂ U E₂ := fun m => by
    induction m using Int.induction_on with
    | zero => simp
    | succ m ih => rw [← add_assoc, step, ih]
    | pred m ih => rw [← ih, ← step, show σ + (-(m : ℤ) - 1) + 1 = σ + -(m : ℤ) by ring]
  have hσ := shift (-1 - σ)
  rw [add_sub_cancel] at hσ
  simp only [fn215, NSImpImp2.fn225, NSImpImp2.addOne_one_eq_add]
  rw [← smul_eq_smul, h₀, h₁, eq70 (T.G (j + 1) B), h₂, eq70 (T.G j B)]
  change toNNRealDefAddMul η l • (U A ⊞₂ U B) = toNNRealDefAddMul η l • (U (addMul E₁ E₂ σ) ⊞₂ U E₂)
  rw [h₃, eq70, hσ]
end Tower

end FactPrimeImpFactPrimeDefFactPrime

theorem factPrime146 : FactPrimeImpFactPrimeDefFactPrime := by
  unfold FactPrimeImpFactPrimeDefFactPrime FactPrimeNeZero29
  intro cons p _ _ field54 n j η l S E₁ E₂ σ elimEqGtInlInr x2 hj hE
  obtain ⟨hle, hU, h9⟩ := cons S elimEqGtInlInr x2 hj
  obtain ⟨x3, powMulAddPowAdd, iL⟩ := isUniform_paired_iff_isUniform.1 (EqEq.isUniform_paired_addMul hE σ)
  rw [FactPrimeImpFactPrimeDefFactPrime.zero_sub_one_eq S.T hj hle hU h9 hE σ]
  simp only [fn215, NSImpImp2.fn225, NSImpImp2.addOne_one_eq_add]
  have hlo : 0 ≤ lo η l := by
    rw [lo]; nlinarith [elimEqGtInlInr.ltOneDiv, elimEqGtInlInr.field51, elimEqGtInlInr.zeroLt6]
  have hw : 0 ≤ logRatio η := by linarith [elimEqGtInlInr.logRatio_le.1, elimEqGtInlInr.zeroLt6]
  have hN : ((toNNRealDefAddMul η l : ℝ≥0) : ℝ) = lo η l := Real.coe_toNNReal _ hlo
  have field57 := (S.T.leIsUniformImpNrmPow (j + 1) hj _ x3).1
  have nb := (S.T.leIsUniformImpNrmPow j hj.le _ x3).1
  have n₀ := (S.T.leIsUniformImpNrmPow j hj.le _ powMulAddPowAdd).1
  have n₁ := (S.T.leIsUniformImpNrmPow (j + 1) hj _ powMulAddPowAdd).1
  have h10 : dist (S.T.G j (addMul E₁ E₂ σ)) (S.T.G (j + 1) (addMul E₁ E₂ σ)) ^ 2 = logRatio η := by
    simpa [field6] using (S.T.one15 j hj 0 ⟨le_rfl, zero_le_one⟩ _ x3).2.2
  have d₀ : dist (S.T.G j E₂) (S.T.G (j + 1) E₂) ^ 2 = logRatio η := by
    simpa [field6] using (S.T.one15 j hj 0 ⟨le_rfl, zero_le_one⟩ _ powMulAddPowAdd).2.2
  have span := fun x x' y y' : S.W.M.F => FactPrimeImpFactPrimeDefFactPrime.dist_pow_eq_dist2 (x := x) (x' := x') (y := y) (y' := y') iL ((S.T.eqvIs3 (j + 1) hj).inPolar _ x3) ((S.T.eqvIs3 j hj.le).inPolar _ x3)
    (hU.inPolar _ x3) ((S.T.eqvIs3 (j + 1) hj).eqv.dependsOnRV x3) ((S.T.eqvIs3 j hj.le).eqv.dependsOnRV x3)
  have f₀ := (S.T.eqvIs3 j hj.le).eqv.dependsOnRV powMulAddPowAdd
  have fU := hU.eqv.dependsOnRV powMulAddPowAdd
  have hq : mulSqrtMulAddOne η l j ^ 2 = lo η l ^ 2 * ((2 * j + 1) * logRatio η) := by
    rw [mulSqrtMulAddOne, mul_pow, Real.sq_sqrt (by positivity)]
  constructor
  · rw [inner__smul_eq_inner_, (span _ _ _ _ ⟨1, 0, by simp⟩ ⟨1, 1, by simp⟩ f₀ fU).2, FactPrimeImpFactPrimeDefFactPrime.inner__eq_inner__add_inner_2,
      eq70 (S.T.G (j + 1) E₂), FactPrimeImpFactPrimeDefFactPrime.inner__eq_inner__add_inner_2, inner_, inner_, hN, hq, field57, nb, n₀, n₁, dist_comm, h10, d₀]
    push_cast
    ring
  · rw [smul_smul (2 : ℝ≥0) (toNNRealDefAddMul η l), mul_comm (2 : ℝ≥0), ← smul_smul, MetricCone.dist_smul_eq_mul_dist, smul_eq_smul, mul_pow,
      (span _ _ _ _ ⟨1, 1, by simp⟩ ⟨2, 0, by simp⟩ fU ((zeroZero_abs_dependsOnRV_and E₂).1.smul 2 _ f₀)).1, FactPrimeImpFactPrimeDefFactPrime.dist_ge_zero_smul_pow_eq_dist,
      eq70 (S.T.G (j + 1) E₂), FactPrimeImpFactPrimeDefFactPrime.dist_ge_zero_smul_pow_eq_dist, hN, dist_comm, h10, d₀]
    ring
end Arithmetic2.E.Lifting
