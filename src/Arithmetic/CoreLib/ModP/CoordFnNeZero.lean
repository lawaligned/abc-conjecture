module

public import Arithmetic.CoreLib.ModP.GLfin

@[expose] public section

open Filter
noncomputable section
namespace CoreLib.ModP.NSAnd
variable {p : ℕ} [Fact p.Prime]

theorem zero_add_one_ne : e p 0 + e p 1 ≠ 0 := fun h => by simpa using congrArg (coordFn p 0) h
theorem linearCombination_zero_add_one : linearCombinationZModTheorem (e p 0 + e p 1) = coordFn p 0 + coordFn p 1 := by rw [linearCombination_add_eq_linearCombination, linearCombination_eq_coordFn, linearCombination_eq_coordFn]
theorem isFinCovec_coordFn_zero_add_coordFn_one : IsFinCovec p (coordFn p 0 + coordFn p 1) := by
  rw [← linearCombination_zero_add_one]; exact isFinCovec_linearCombination zero_add_one_ne
theorem theoremCovec_coordFn_zero_add : theoremCovecIsFinCovec (coordFn p 0 + coordFn p 1) = e p 0 + e p 1 := by
  rw [← linearCombination_zero_add_one, theoremCovec_linearCombination_eq zero_add_one_ne]
theorem isFinCovec_smul_iff_isFinCovec {c : ZMod p} (hc : c ≠ 0) {φ : Covec p} : IsFinCovec p (c • φ) ↔ IsFinCovec p φ :=
  ⟨fun h => by simpa [smul_smul, inv_mul_cancel₀ hc] using h.smul (inv_ne_zero hc), fun h => h.smul hc⟩
theorem theoremCovec_smul_eq_smul {c : ZMod p} (hc : c ≠ 0) {φ : Covec p} (h : IsFinCovec p φ) : theoremCovecIsFinCovec (c • φ) = c • theoremCovecIsFinCovec φ := by
  conv_lhs => rw [← linearCombination_theoremCovec_eq h, ← linearCombination_smul_eq_smul]
  exact theoremCovec_linearCombination_eq (smul_ne_zero hc (theoremCovec_ne_zero h))
theorem smul_eq_smul27 (ι : ℕ ↪ ℕ) (c : ZMod p) (φ : Covec p) : fn174 ι (c • φ) = c • fn174 ι φ := rfl

theorem coordFn_ne_zero {v : Vec p} (fn94 : v ≠ 0) : ∃ i, coordFn p i v ≠ 0 := Finsupp.ne_iff.1 fn94
theorem ne_zero40 {φ : Covec p} (hφ : IsFinCovec p φ) : ∃ v, φ v ≠ 0 := DFunLike.ne_iff.1 hφ.1

theorem eq_and {v : Vec p} {φ : Covec p} (hφ : IsFinCovec p φ) (h : φ v ≠ 0) :
    ∃ g : GLfin p, g.1 (e p 0) = v ∧ aux49 g (coordFn p 0) = (φ v)⁻¹ • φ := by
  obtain ⟨g, hg⟩ := GLfin.eq339 (n := 1) (fun _ => v) (fun _ => (φ v)⁻¹ • φ)
    (fun _ => hφ.smul (inv_ne_zero h)) fun i j => by simp [Subsingleton.elim i j, inv_mul_cancel₀ h]
  exact ⟨g, hg 0⟩

theorem eq550 (ι : ℕ ↪ ℕ) : ∃ g : GLfin p,
    (∀ v ∈ [e p 0, e p 1, e p 0 + e p 1], g.1 v = lmapDomainDefCovec ι v) ∧
    ∀ φ ∈ [coordFn p 0, coordFn p 1, coordFn p 0 + coordFn p 1], aux49 g φ = fn174 ι φ := by
  obtain ⟨c, fn94, hφ, -⟩ := and4 (p := p) ι
  obtain ⟨n, h⟩ := (((fn94 (e p 0)).and ((fn94 (e p 1)).and (fn94 (e p 0 + e p 1)))).and
    ((hφ _ (isFinCovec_coordFn 0)).and ((hφ _ (isFinCovec_coordFn 1)).and (hφ _ isFinCovec_coordFn_zero_add_coordFn_one)))).exists
  exact ⟨c n, by simpa only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true] using h⟩

def aux27 (p : ℕ) [Fact p.Prime] : Matrix.GeneralLinearGroup (Fin 2) (ZMod p) :=
  .mkOfDetNeZero !![0, -1; 1, 0] (by simp)

theorem aux_smul_infty_onePoint : aux27 p • (OnePoint.infty : OnePoint (ZMod p)) = (0 : ZMod p) := by
  rw [OnePoint.smul_infty_eq_ite]; simp [aux27]
theorem aux_smul_zero_zMod : aux27 p • ((0 : ZMod p) : OnePoint (ZMod p)) = OnePoint.infty := by
  rw [OnePoint.smul_some_eq_ite]; simp [aux27]
theorem aux_smul_onePoint_zMod {s : ZMod p} (hs : s ≠ 0) : aux27 p • (s : OnePoint (ZMod p)) = (-s⁻¹ : ZMod p) := by
  rw [OnePoint.smul_some_eq_ite]; simp [aux27, hs, div_eq_mul_inv]

theorem exists_zMod_ne_zero (s : OnePoint (ZMod p)) :
    (∃ c : ZMod p, c ≠ 0 ∧ linearCombinationZModTheorem (absInftyEqGtOne s) = c • absInftyEqGtCoordFn (aux27 p • s)) ∧
      ∃ c : ZMod p, c ≠ 0 ∧ absInftyEqGtCoordFn s = linearCombinationZModTheorem (c • absInftyEqGtOne (aux27 p • s)) := by
  induction s using OnePoint.rec with
  | infty =>
    rw [aux_smul_infty_onePoint]
    exact ⟨⟨-1, by simp, by simp [absInftyEqGtOne, absInftyEqGtCoordFn]⟩, 1, one_ne_zero, by simp [absInftyEqGtOne, absInftyEqGtCoordFn]⟩
  | coe s =>
    rcases eq_or_ne s 0 with rfl | hs
    · rw [aux_smul_zero_zMod]
      exact ⟨⟨1, one_ne_zero, by simp [absInftyEqGtOne, absInftyEqGtCoordFn]⟩, -1, by simp,
        by rw [linearCombination_smul_eq_smul]; simp [absInftyEqGtOne, absInftyEqGtCoordFn]⟩
    · rw [aux_smul_onePoint_zMod hs]
      refine ⟨⟨-s, by simpa, ?_⟩, s, hs, ?_⟩
      · simp [absInftyEqGtOne, absInftyEqGtCoordFn, linearCombination_add_eq_linearCombination, linearCombination_smul_eq_smul, smul_sub, smul_smul, hs]
      · rw [linearCombination_smul_eq_smul]
        simp only [absInftyEqGtOne, absInftyEqGtCoordFn, linearCombination_add_eq_linearCombination, linearCombination_smul_eq_smul, linearCombination_eq_coordFn, smul_add, smul_smul, mul_neg,
          mul_inv_cancel₀ hs]
        rw [neg_one_smul, sub_eq_add_neg]

end CoreLib.ModP.NSAnd
