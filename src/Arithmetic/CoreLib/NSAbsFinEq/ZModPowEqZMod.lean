module

public import Arithmetic.CoreLib.NSAbsFinEq.InjectiveZeroOne
public import Arithmetic.CoreLib.FieldSystem.FieldSystemImports

@[expose] public section

open scoped NNReal BigOperators
noncomputable section

namespace CoreLib.NSAbsFinEq.NSStruct3

theorem mul_pow_sub_mul_le_inner__and {X : Type*} [MetricSpace X] [MetricCone X] [Convexity X] {h u z : X} {k : ℕ} (hk : 0 < k) {r e δ : ℝ}
    (hh : MetricCone.nrm h ≤ k * r) (hz : MetricCone.nrm z = r) (inner_ : k * r ^ 2 - e ≤ MetricCone.inner_ h z) (imp2 : dist u h ≤ δ) :
    k * r ^ 2 - e - δ * r ≤ MetricCone.inner_ u z ∧ dist ((k : ℝ≥0)⁻¹ • u) z ≤ δ / k + √(2 * e / k) := by
  have pos : (0 : ℝ) < k := Nat.cast_pos.2 hk
  have hr : 0 ≤ r := hz ▸ MetricCone.zero_le_nrm z
  constructor
  · have subLe := MetricCone.inner__sub_inner__le_nrm_mul_dist z h u
    rw [MetricCone.inner__eq_inner_ z h, MetricCone.inner__eq_inner_ z u, hz, dist_comm] at subLe
    linarith [mul_le_mul_of_nonneg_left imp2 hr]
  · refine (dist_triangle _ ((k : ℝ≥0)⁻¹ • h) _).trans (add_le_add ?_ (Real.le_sqrt_of_sq_le ?_))
    · rw [MetricCone.dist_smul_eq_mul_dist, NNReal.coe_inv, NNReal.coe_natCast, inv_mul_eq_div]
      exact div_le_div_of_nonneg_right imp2 pos.le
    · have norm : (MetricCone.nrm h / k) ^ 2 ≤ r ^ 2 :=
        pow_le_pow_left₀ (div_nonneg (MetricCone.zero_le_nrm h) pos.le) ((div_le_iff₀' pos).2 hh) 2
      have prod : r ^ 2 - e / k ≤ MetricCone.inner_ h z / k := by
        rwa [le_div_iff₀ pos, sub_mul, div_mul_cancel₀ _ pos.ne', mul_comm]
      rw [MetricCone.dist_pow_eq_pow_add, MetricCone.nrm_smul_eq_mul_nrm, MetricCone.inner__smul_eq_mul_inner_, hz, NNReal.coe_inv, NNReal.coe_natCast,
        inv_mul_eq_div, inv_mul_eq_div, mul_div_assoc]
      linarith

abbrev fn144 (N : ℤ) : Matrix (Fin 2) (Fin 2) ℤ := !![1, -N; 0, 1]

theorem mulSum_eq_sub_mul {K : Type} [Field K] {M : FinSystem.{0} K} {k : ℕ} (D : ProjLine.Data2 M k) {v : Fin k} {N : ℤ}
    (hg : D.g v = castMat K (fn144 N)) (s₁ s₂ : ℤ) : D.mulSum v (s₁, s₂) = (s₁ - N * s₂ : ℤ) := by
  simp [ProjLine.Data2.mulSum, hg, castMat, sub_eq_add_neg]

section Field
variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : ModP.ModPSystem p} {n k : ℕ}

theorem zMod_pow_eq_zMod (hn : 0 < n) (x : ℤ) : zModDefStruct (x : ZMod (p ^ n)) = (x : ZMod p) := by
  rw [zModDefStruct, ZMod.natCast_val, ZMod.cast_intCast (dvd_pow_self p hn.ne')]

omit [NeZero p] in
theorem injective_algebraMap_eq : Function.Injective (algebraMapZModAlgebraicClosure (p := p)) := fun _ _ h =>
  (algebraMap (ZMod p) (AlgebraicClosure (ZMod p))).injective (OnePoint.coe_injective h)

theorem nrm_eq_nrm9 {ζ : Struct71 W n} {κ κ₁ : ℝ} {l : ℝ≥0} (h : AddFintypeDecidableEq ζ κ κ₁ l) {σ : Type} [Fintype σ] [DecidableEq σ]
    {E E' : σ → Omega → ZMod (p ^ n)} (hE : IsUniform fun ω α => E α ω) (h6 : IsUniform fun ω α => E' α ω) (a) :
    MetricCone.nrm (ζ E a) = MetricCone.nrm (ζ E' a) := by
  rw [← sq_eq_sq₀ (MetricCone.zero_le_nrm _) (MetricCone.zero_le_nrm _), ← MetricCone.inner__eq_nrm_pow2, ← MetricCone.inner__eq_nrm_pow2, h.gram E a a hE,
    h.gram E' a a h6]

omit [NeZero p] in
theorem eq_frobLimit_eq_gt (D : ProjLine.Data2 W.M k) {N : Fin k → ℤ} (hg : ∀ v, D.g v = castMat _ (fn144 (N v)))
    (hN : Function.Injective fun v => (N v : ZMod p)) {s₁ s₂ : ℤ} (h₂ : (s₂ : ZMod p) ≠ 0) (off : D.Pred49 (s₁, s₂)) :
    D.eq20 (s₁, s₂) = frobLimitImageExtend p (fun v => algebraMapZModAlgebraicClosure (N v : ZMod p)) D.z (algebraMapZModAlgebraicClosure ((s₁ : ZMod p) / s₂)) := by
  have h₂' : (s₂ : AlgebraicClosure (ZMod p)) ≠ 0 := by
    rwa [← map_intCast (algebraMap (ZMod p) (AlgebraicClosure (ZMod p))), map_ne_zero]
  have point : ((s₁, s₂) : AlgebraicClosure (ZMod p) × AlgebraicClosure (ZMod p)) =
      (s₂ : AlgebraicClosure (ZMod p)) • ProjLine.pointOf (algebraMapZModAlgebraicClosure ((s₁ : ZMod p) / (s₂ : ZMod p))) := by
    simp [ProjLine.pointOf, algebraMapZModAlgebraicClosure, mul_div_cancel₀ _ h₂']
  have eqGt15 : ∀ v, ∃ c : AlgebraicClosure (ZMod p), D.g v 0 = c • ProjLine.ptMatrix (algebraMapZModAlgebraicClosure (N v : ZMod p)) 0 := fun v =>
    ⟨1, by ext j; fin_cases j <;> simp [hg, ProjLine.ptMatrix, algebraMapZModAlgebraicClosure, castMat]⟩
  have scalar := ProjLine.smul_eq_aux_sum D D (.refl _) 0 (fun v => ⟨1, (one_smul _ _).symm⟩) (fun v => by simp)
    (fun w hw => absurd ⟨w, rfl⟩ hw) (ProjLine.pointOf (algebraMapZModAlgebraicClosure ((s₁ : ZMod p) / s₂))) _ h₂'
  rw [frobLimit_eq_existsData_pointOf W.mass p (N := fun v => algebraMapZModAlgebraicClosure (N v : ZMod p)) (injective_algebraMap_eq.comp hN) fun v => ⟨_, D.int v⟩,
    existsData_eq2 W.mass D _ eqGt15 (by simp [ProjLine.pointOf, algebraMapZModAlgebraicClosure]), ← D.eq502 off, point, scalar]
  simp
end Field

theorem dist_pushforwardEq_oneNamespace_frobLimit {A : GlobalSystem} {k : ℕ} (E : GlobalSystem.Data2FinImpMatrixFin A k) {N : Fin k → ℤ} (hg : ∀ v, E.field40 v = fn144 (N v))
    (P : Nat.Primes) {s₁ s₂ : ℤ} {b : ℝ}
    (h6 : ∀ E', E.EqCastMatAnd P E' → E'.Pred49 (s₁, s₂) → dist (A.pushforwardEqRes P (E.eq20 (oneNamespaceGlobalSystem (s₁, s₂)))) (E'.eq20 (s₁, s₂)) ^ 2 ≤ b)
    (hN : Function.Injective fun v => (N v : ZMod P)) (h₂ : (s₂ : ZMod P) ≠ 0)
    (h₁ : ∀ v, ((s₁ - N v * s₂ : ℤ) : ZMod P) ≠ 0) :
    dist (A.pushforwardEqRes P (E.eq20 (oneNamespaceGlobalSystem (s₁, s₂)))) (frobLimitImageExtend (K := AlgebraicClosure (ZMod P)) P (fun v => algebraMapZModAlgebraicClosure (N v : ZMod P))
      (fun v => A.pushforwardEqRes P (E.z v)) (algebraMapZModAlgebraicClosure ((s₁ : ZMod P) / s₂))) ^ 2 ≤ b := by
  have up : ∀ {x : ℤ}, (x : ZMod P) ≠ 0 → (x : AlgebraicClosureZModOne P) ≠ 0 := fun hx e =>
    hx ((CharP.intCast_eq_zero_iff _ P _).2 ((CharP.intCast_eq_zero_iff (AlgebraicClosureZModOne P) P _).1 e))
  obtain ⟨E', red⟩ := E.eqCast P fun v w hvw dvd => hvw (hN (by
    simpa [hg, neg_add_eq_zero, eq_comm] using (ZMod.intCast_zmod_eq_zero_iff_dvd _ P).2 dvd))
  have eqGt15 : ∀ v, E'.g v = castMat _ (fn144 (N v)) := fun v => hg v ▸ red.1 v
  have off : E'.Pred49 (s₁, s₂) :=
    ⟨fun e => up h₂ (congrArg Prod.snd e), fun v => (mulSum_eq_sub_mul E' (eqGt15 v) s₁ s₂).trans_ne (up (h₁ v))⟩
  rw [← funext red.2.1, ← eq_frobLimit_eq_gt (W := A.res P) E' eqGt15 hN h₂ off]
  exact h6 E' red off

end CoreLib.NSAbsFinEq.NSStruct3
