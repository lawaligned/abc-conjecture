import Arithmetic.ExplicitBounds.NSEqGtExists.GlobalSystem
import Arithmetic.ExplicitBounds.NSEqGtExists.GlobalSystem3
import Arithmetic.CoreLib.NSAbsFinEq.IntegralInAux
import Arithmetic.CoreLib.GlobalSystem.PushforwardEqSmulEqSmul
import Arithmetic.ExplicitBounds.GlobalSystem
import Arithmetic.ExplicitBounds.FinsetImpOne
import Arithmetic.ExplicitBounds.FintypeImp

open scoped NNReal BigOperators

noncomputable section

namespace ExplicitBounds2.NSEqGtExists

open CoreLib CoreLib.NSAbsFinEq MetricCone

def GlobalSystemDegreeFnRenamingGroup : Prop :=
  ∀ {A : GlobalSystem} (d : DegreeFn A) (y : A.M.F) (R : ℕ) (g : RenamingGroup), A.RangeStepFinite y → ProjLine.IntegralIn y R →
    A.RangeStepFinite (g • y) ∧ ProjLine.IntegralIn (g • y) R ∧ d.D (g • y) = d.D y

theorem globalSystem100 : GlobalSystemDegreeFnRenamingGroup := fun d _ _ g hF hI =>
  ⟨hF.eqEq9 g, NSAbsDivLam.integralIn_eqEq hI g, d.eqEq_eq5 g hF⟩

def GlobalSystemDegreeFnRangeStep : Prop :=
  ∀ {A : GlobalSystem} (d : DegreeFn A) (y : A.M.F) (R k : ℕ), A.RangeStepFinite y → ProjLine.IntegralIn y R →
    A.RangeStepFinite ((k : ℝ≥0) • y) ∧ ProjLine.IntegralIn ((k : ℝ≥0) • y) (k * R) ∧ d.D ((k : ℝ≥0) • y) ≤ k * d.D y

theorem globalSystem47 : GlobalSystemDegreeFnRangeStep := by
  intro A d y R k hF hI
  refine ⟨hF.smul _, hI.smul k, le_of_eq ?_⟩
  have h := d.smul_eq_mul2 (k : ℝ≥0) 0 y
  rw [RFiltration.aux_zero_eq2] at h
  rw [h, NNReal.coe_natCast]

def GlobalSystemDegreeFnFinsetPrimes4 : Prop :=
  ∀ {A : GlobalSystem} {d : DegreeFn A} {n : ℕ} (S : FinsetPrimesMem d n) {σ : Type} [Fintype σ] [DecidableEq σ]
      (Z : σ → omegaImpVariable) (z : σ → ℝ) (π p : ℝ) (α : σ) (j : Fin n) (ξ : ℝ≥0),
    z α ∈ S.sizes → LocAndISup (Z α) (z α) π → S.field111 + π + p ≤ 1 / 2 →
    ∃ y, A.RangeStepFinite y ∧ ProjLine.IntegralIn y (⌈(ξ : ℝ) * S.field43⌉₊ + 1) ∧
      d.D y ≤ ξ * ((1 + S.field37) * ((j : ℕ) + 1) * S.κ * z α + S.field36) ∧
      ∀ P ∈ S.fn268, ∀ E, IsUniformEqGt ((P : ℕ) ^ n) Z E p →
        dist (A.pushforwardEqRes P y) (S.eq32 P E (Pi.single (α, j) ξ)) ≤ ξ * (S.field26 + S.mulLamMul
            (S.field111 + π + p)) + 2

theorem globalSystem78 : GlobalSystemDegreeFnFinsetPrimes4 := by
  intro A d n S σ _ _ Z z π p α j ξ hz eqGt5 hp
  obtain ⟨g, hg⟩ := locAnd8 (Z α) (z α) π eqGt5 (S.memSizesZero _ hz)
  obtain ⟨fL, lL, x3, hL⟩ := S.lift_spec (z α) hz j
  obtain ⟨y, x2, natDegreeLe2, ny, ly⟩ := NSAbsDivLam.aux477 d (fL.eqEq9 g) ξ
  refine ⟨y, x2, ly _ (NSAbsDivLam.integralIn_eqEq lL g), ?_, fun P hP E hE => ?_⟩
  · rw [d.eqEq_eq5 g fL] at natDegreeLe2
    exact natDegreeLe2.trans (mul_le_mul_of_nonneg_left x3 ξ.coe_nonneg)
  have hζ := S.memAddFintypeLam P hP
  obtain ⟨E₀, h8, x4⟩ := hL P hP
  have loc : Loc (ModP.toIntCoordOfMul (z α) 0) := ⟨_, ModP.dependsOn_toInt_coordIdx_finset (z α) 0⟩
  have hoff : Pred48 (permuteDefUpdateEq g
      fun _ : Unit => ModP.toIntCoordOfMul (z α) 0) (fun _ : Unit => Z α) π := by
    simpa [Pred48, permuteDefUpdateEq] using hg
  have x5 := fintypeDecidable31 _ _ _ _ _ _ (fintypeDecidable18 _ _ _ _ h8 (fun _ => loc) g) hoff
  have imp2 := globalSystem18 S (fun _ : Unit => Z α) P (fun u => permute g (E₀ u))
    (E ∘ NSAux19.only α) (S.field111 + π) p (Pi.single ((), j) 1) hP x5
    (fintypeDecidable6 _ _ _ _ hE (NSAux19.only α)) (by linarith)
  have hs : (∑ x, ((Pi.single ((), j) (1 : ℝ≥0) : Unit × Fin n → ℝ≥0) x : ℝ)) = 1 := by
    rw [← NNReal.coe_sum]; simp
  rw [hs, one_mul, ← hζ.field157 E₀ _ g h8.1] at imp2
  have h9 : S.eq32 P E (Pi.single (α, j) ξ) = ξ • S.eq32 P E (Pi.single (α, j) 1) := by
    rw [← hζ.smul E ξ _ hE.1, ← Pi.single_smul, smul_eq_mul, mul_one]
  have h6 : A.pushforwardEqRes P (ξ • A.toFieldSystem.eqEq9 g (S.lift (z α) j)) =
      ξ • (A.res P).eqEq9 g (A.pushforwardEqRes P (S.lift (z α) j)) := by
    rw [GlobalSystem.pushforwardEq_smul_eq_smul, GlobalSystem.pushforwardEq_eqEq_eq_res]
  have h10 : dist (A.pushforwardEqRes P y) (A.pushforwardEqRes P (ξ • A.toFieldSystem.eqEq9 g (S.lift (z α) j))) ≤ 2 :=
    ((GlobalSystem.pushforwardEq P).dist_le_mul _ _).trans (by simpa using ny)
  have hiso : dist ((A.res P).eqEq9 g (A.pushforwardEqRes P (S.lift (z α) j))) (g • S.eq32 P E₀ (Pi.single ((), j)
      1))
      ≤ S.field26 := by
    rwa [FieldSystem.smul_eq11, ((A.res P).isometry_eqEq g).dist_eq]
  have arg18 : dist ((A.res P).eqEq9 g (A.pushforwardEqRes P (S.lift (z α) j))) (S.eq32 P E (Pi.single (α, j) 1))
      ≤ S.field26 + S.mulLamMul (S.field111 + π + p) := by
    rw [NSAux19.single_eq_comp_only hζ hE.1 (α, j) 1]
    exact (dist_triangle _ _ _).trans (add_le_add hiso imp2)
  calc dist (A.pushforwardEqRes P y) (S.eq32 P E (Pi.single (α, j) ξ))
      ≤ 2 + ξ * (S.field26 + S.mulLamMul (S.field111 + π + p)) := by
        refine (dist_triangle _ (A.pushforwardEqRes P (ξ • A.toFieldSystem.eqEq9 g (S.lift (z α) j))) _).trans
          (add_le_add h10 ?_)
        rw [h6, h9, MetricCone.dist_smul_eq_mul_dist]
        exact mul_le_mul_of_nonneg_left arg18 ξ.coe_nonneg
    _ = ξ * (S.field26 + S.mulLamMul (S.field111 + π + p)) + 2 := add_comm _ _

def GlobalSystemDegreeFnFinsetPrimes : Prop :=
  ∀ {A : GlobalSystem} {d : DegreeFn A} {n : ℕ} (S : FinsetPrimesMem d n) {σ : Type} [Fintype σ] [DecidableEq σ]
      (Z : σ → omegaImpVariable) (z : σ → ℝ) (π p : ℝ) (a : σ × Fin n → ℝ≥0) (r : ℕ),
    (∀ α, z α ∈ S.sizes ∧ LocAndISup (Z α) (z α) π) → (∀ x, ⌈(a x : ℝ) * S.field43⌉₊ + 1 ≤ r) →
    Fintype.card (σ × Fin n) * r ≤ S.field9 → S.field111 + π + p ≤ 1 / 2 →
    ∃ y, A.RangeStepFinite y ∧ ProjLine.IntegralIn y (Fintype.card (σ × Fin n) * r) ∧
        d.D y ≤ sumMulOne S z a ∧
      Pred52 S Z a y
          ((∑ x, (a x : ℝ)) * (S.field26 + S.mulLamMul (S.field111 + π + p)) + Fintype.card (σ ×
              Fin n) *
              (2 + S.sqrtMulField)) p
        (2 * sumMulOne S z a / S.η)

theorem globalSystem75 : GlobalSystemDegreeFnFinsetPrimes := by
  intro A d n S σ _ _ Z z π p a r eqGt5 hr hcard hπ
  choose y x2 ly x3 ry using fun x : σ × Fin n =>
    globalSystem78 S Z z π p x.1 x.2 (a x) (eqGt5 x.1).1 (eqGt5 x.1).2 hπ
  obtain ⟨Y, err, h8, hY⟩ := NSEq21.integralIn_card_mul_and d y S.structField (r := r) S.oneLeField x2
    (fun x => (ly x).aux217 (hr x)) Finset.univ (by rwa [Finset.card_univ])
  rw [Finset.card_univ] at h8
  have hD : ∑ x, d.D (y x) + Fintype.card (σ × Fin n) * (2 * S.field105 * (S.field9 : ℝ) ^
      2) ≤
      sumMulOne S z a := by
    have := Finset.sum_le_sum fun x (_ : x ∈ Finset.univ) => x3 x
    rw [sumMulOne]
    linarith
  obtain ⟨B, hB, x4⟩ := globalSystem79 S err (sumMulOne S z a) S.η
    hY.zeroLeErr S.zeroLt9 fun s => by
      have := hY.height s
      rw [Finset.card_univ] at this
      linarith [d.zero_le2 hY.fin]
  refine ⟨Y, hY.fin, h8, ?_, B, hB, fun P hP x5 E hE => ?_⟩
  · have h0 := hY.height ∅
    simp only [Finset.sum_empty, add_zero, Finset.card_univ] at h0
    linarith
  have hζ := S.memAddFintypeLam P hP
  have h9 : S.eq32 P E 0 = 0 := by
    simpa using hζ.smul E 0 0 hE.1
  have h6 := hY.red P (fun w => S.eq32 P E w) (fun x => Pi.single x (a x)) h9
    fun u v => hζ.add E u v hE.1
  rw [Finset.univ_sum_single a, Finset.card_univ] at h6
  have arg18 : ∑ x, dist (A.pushforwardEqRes P (y x)) (S.eq32 P E (Pi.single x (a x))) ≤
      (∑ x, (a x : ℝ)) * (S.field26 + S.mulLamMul (S.field111 + π + p)) + Fintype.card (σ × Fin n)
          * 2 := by
    refine (Finset.sum_le_sum fun x _ => ry x P hP E hE).trans_eq ?_
    rw [Finset.sum_add_distrib, Finset.sum_mul, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hsq : √(8 * (S.field9 : ℝ) * err P) ≤ S.sqrtMulField :=
    Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (x4 P hP x5) (by positivity))
  calc dist (A.pushforwardEqRes P Y) (S.eq32 P E a) ≤ _ := h6
    _ ≤ _ := add_le_add arg18 (mul_le_mul_of_nonneg_left hsq (Nat.cast_nonneg _))
    _ = _ := by ring

end ExplicitBounds2.NSEqGtExists
