module

public import Arithmetic.CoreLib.ModP.DefZeroAndNrm
public import Arithmetic.CoreLib.ModP.StarOnePtEmbEq
public import Arithmetic.CoreLib.ModP.SetGeZero
public import Arithmetic.CoreLib.ModP.StructSmulConst
import Arithmetic.CoreLib.ModP.Lemmas18

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace CoreLib.ModP
open MetricCone Convexity

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K]
variable [IsAlgClosed K]
open VecImpCovec
theorem pred_and_mem_and (O : Struct25 K (GLfin p)) (X : VecImpCovec O.a) :
    ∃ (O' : Struct25 K (GLfin p)) (d : FintypeSubApp O.a O'.a) (X' : VecImpCovec O'.a) (𝒟 : Set (VecImpCovec O'.a)), d.Pred10 X X' ∧
      X' ∈ 𝒟 ∧ (∀ Y ∈ 𝒟, ∀ Z ∈ 𝒟, ZeroAndZero Y Z) ∧
      (∀ Y ∈ 𝒟, ∀ Z ∈ 𝒟, ∀ s t : ℚ≥0, ∃ W ∈ 𝒟, Eq4 ((s : ℝ≥0) • Y) ((t : ℝ≥0) • Z) W) ∧
      ∀ Y ∈ 𝒟, ∃ P ∈ 𝒟, CompatEqSection Y P := by
  obtain ⟨τ, hτ⟩ := NSEq11.struct_exists_ge_eq
  obtain ⟨Ω, d, Y, Pred33, compat, done⟩ := NSEq11.pred_zero_and_zeroAnd O X τ
  refine ⟨Ω, d, Y 0, Set.range Y, Pred33, ⟨0, rfl⟩, ?_, ?_, ?_⟩
  · rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩
    exact compat i j
  · rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ s t
    obtain ⟨n, hn, e⟩ := hτ (.comb i j s t) (max i j)
    exact ⟨_, ⟨n + 1, rfl⟩, (e ▸ done n : NSEq11.Eq19 Y n (.comb i j s t)) (le_of_max_le_left hn)
      (le_of_max_le_right hn)⟩
  · rintro _ ⟨i, rfl⟩
    obtain ⟨n, hn, e⟩ := hτ (.adj i) i
    exact ⟨_, ⟨n + 1, rfl⟩, (e ▸ done n : NSEq11.Eq19 Y n (.adj i)) hn⟩
private theorem dense_range_cast_ge : Dense (Set.range (NNRat.cast : ℚ≥0 → ℝ≥0)) := by
  refine dense_of_exists_between fun x y h => ?_
  obtain ⟨q, h₁, h₂⟩ := exists_rat_btwn (NNReal.coe_lt_coe.2 h)
  lift q to ℚ≥0 using by exact_mod_cast x.2.trans h₁.le
  exact ⟨q, ⟨q, rfl⟩, by exact_mod_cast h₁, by exact_mod_cast h₂⟩
section Mono
variable {M : FinSystem.{0} K} {a : SysAction (GLfin p) M} (hM : M.totalOf = 1) {X Y P P' : VecImpCovec a}
include hM
private theorem compatEq3 (h : CompatEqSection X P) (e : Eqv X Y) : CompatEqSection Y P :=
  ⟨h.compat.congr e ⟨rfl, rfl⟩, h.field124, by rw [← e.S hM, h.eq, field32, field32, e.fn203]⟩
private theorem smul7 {l l' c c' : ℝ≥0} (h : CompatEqSection (l • X) P) (h' : CompatEqSection (l' • X) P') (hc : ZeroAndZero P P')
    (e : c * (p * l) = c' * l') : Le (c • P) (c' • P') := by
  have h₁ := (h.le hM).2.smul c
  have h₂ := (h'.le hM).1.smul c'
  rw [VecImpCovec.smul_eq_mul_smul, VecImpCovec.smul_eq_mul_smul, mul_assoc, e] at h₁
  rw [VecImpCovec.smul_eq_mul_smul] at h₂
  exact h₁.trans h₂ (hc.smul c c')
private theorem and_ge_zero_smul {l l' : ℝ≥0} (h : CompatEqSection (l • X) P) (h' : CompatEqSection (l' • X) P') (hc : ZeroAndZero P P')
    (sat : ∀ s t : ℚ≥0, ∃ Y Q : VecImpCovec a, Eq4 ((s : ℝ≥0) • P) ((t : ℝ≥0) • P') Y ∧ CompatEqSection Y Q ∧
      ZeroAndZero P Q ∧ ZeroAndZero P' Q)
    (h0 : 0 < l) (h₁ : l < l') (h₂ : l' < p * l) : Le P P' ∧ Le P' ((p : ℝ≥0) • P) := by
  have hp : (p : ℝ≥0) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  have h6 : 0 < l' := h0.trans h₁
  have right : ∀ {W}, ZeroAndZero P W → ZeroAndZero ((p : ℝ≥0) • P) W := fun hW => by
    simpa only [VecImpCovec.one_ge_zero_smul] using hW.smul p 1
  constructor
  · refine aux188 hM h'.field124 h.field124 hc sat (θ := l' / (p * l)) ?_ ?_
    · rwa [← mul_div_assoc, mul_div_mul_left _ _ hp, one_lt_div h0]
    · simpa only [VecImpCovec.one_ge_zero_smul] using smul7 hM h h' hc (c := l' / (p * l)) (c' := 1)
        (by rw [div_mul_cancel₀ _ (mul_ne_zero hp h0.ne'), one_mul])
  · refine aux188 hM ((ge_zero_smul_nrmStar hM).2 h.field124) h'.field124 (right hc).symm (fun s t => ?_) (θ := l / l') ?_ ?_
    · obtain ⟨Y, Q, hY, hQ, c, c'⟩ := sat (t * p) s
      refine ⟨Y, Q, ?_, hQ, c', right c⟩
      rw [VecImpCovec.smul_eq_mul_smul]
      simpa using hY.symm
    · rwa [← mul_div_assoc, one_lt_div h6]
    · exact smul7 hM h' h hc.symm (by field_simp)
end Mono
theorem nonempty_setGe {M : FinSystem.{0} K} {a : SysAction (GLfin p) M} (hM : M.totalOf = 1) {X : VecImpCovec a} {𝒟 : Set (VecImpCovec a)}
    (hX : X ∈ 𝒟) (hc : ∀ Y ∈ 𝒟, ∀ Z ∈ 𝒟, ZeroAndZero Y Z)
    (hs : ∀ Y ∈ 𝒟, ∀ Z ∈ 𝒟, ∀ s t : ℚ≥0, ∃ W ∈ 𝒟, Eq4 ((s : ℝ≥0) • Y) ((t : ℝ≥0) • Z) W)
    (hP : ∀ Y ∈ 𝒟, ∃ P ∈ 𝒟, CompatEqSection Y P) : Nonempty (SetGeZero X) := by
  have ex : ∀ l : ℝ≥0, ∃ P ∈ 𝒟, l ∈ Set.range (NNRat.cast : ℚ≥0 → ℝ≥0) → CompatEqSection (l • X) P := fun l => by
    by_cases hl : l ∈ Set.range (NNRat.cast : ℚ≥0 → ℝ≥0)
    · obtain ⟨q, rfl⟩ := hl
      obtain ⟨W, hW, sum⟩ := hs X hX X hX q 0
      obtain ⟨P, hP, memCompatEqSmul⟩ := hP W hW
      have e := smul_add_smul X q ((0 : ℚ≥0) : ℝ≥0)
      rw [show (q : ℝ≥0) + ((0 : ℚ≥0) : ℝ≥0) = q by simp] at e
      exact ⟨P, hP, fun _ => compatEq3 hM memCompatEqSmul ⟨sum.2.1.trans e.2.1.symm, sum.2.2.trans e.2.2.symm⟩⟩
    · exact ⟨X, hX, fun h => absurd h hl⟩
  choose P mem memCompatEqSmul using ex
  refine ⟨⟨Set.range NNRat.cast, dense_range_cast_ge, P, memCompatEqSmul, fun l _ => hc X hX _ (mem l),
    fun l _ l' _ => hc _ (mem l) _ (mem l'), fun l hl l' hl' => ?_⟩⟩
  refine and_ge_zero_smul hM (memCompatEqSmul l hl) (memCompatEqSmul l' hl') (hc _ (mem l) _ (mem l')) fun s t => ?_
  obtain ⟨W, hW, sum⟩ := hs _ (mem l) _ (mem l') s t
  obtain ⟨Q, hQ, h6⟩ := hP W hW
  exact ⟨W, Q, sum, h6, hc _ (mem l) _ hQ, hc _ (mem l') _ hQ⟩
theorem pred_and_nonempty_measureFin (O : Struct25 K (GLfin p)) (X : VecImpCovec O.a) :
    ∃ (O' : Struct25 K (GLfin p)) (d : FintypeSubApp O.a O'.a) (X' : VecImpCovec O'.a), d.Pred10 X X' ∧ Nonempty (MeasureFinIsFiniteMeasureSuppIco X') := by
  obtain ⟨O', d, X', 𝒟, h, hX, hc, hs, hP⟩ := pred_and_mem_and O X
  obtain ⟨P⟩ := nonempty_setGe O'.one hX hc hs hP
  exact ⟨O', d, X', h, P.aux39 O'.one⟩

end CoreLib.ModP
