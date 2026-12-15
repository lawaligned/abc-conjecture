module

public import Arithmetic.CoreLib.ProjLine.DistAuxLe
public import Arithmetic.CoreLib.ModP.DistTheoremSubTopLeTopFrobLimitEqGt

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace CoreLib.ModP.NSAnd4
open MetricCone ProjLine
variable {K : Type} [Field K] [Infinite K]
variable (p : ℕ) [Fact p.Prime] [CharP K p] [PerfectRing K p] (N : Finset (OnePoint K)) (s : OnePoint K)

theorem frobLimit_eq_gt_inv [DecidableEq (OnePoint K)] {M : FinSystem.{0} K} (w : OnePoint K → bool2 M) (e : ℕ) :
    frobLimit p N (fun v => ((p : ℝ≥0) ^ e)⁻¹ • w v) s =
      ((p : ℝ≥0) ^ e)⁻¹ • frobLimit p (N.image (fn21 p e)) (fun v => w ((Struct34.frobIter K p).up e v)) (fn21 p e s) := by
  have hQ : (p : ℝ≥0) ^ e ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)
  have := frobLimit_image_eq_gt p N (fun v => ((p : ℝ≥0) ^ e)⁻¹ • w v) s e
  simp only [smul_smul, mul_inv_cancel₀ hQ, one_smul] at this
  rw [this, smul_smul, inv_mul_cancel₀ hQ, one_smul]

omit [Infinite K] in
theorem dist_dist {M : FinSystem.{0} K} (x : M.F) {A Q : ℝ≥0} (hQ : Q ≠ 0) {R : ℕ} (hR : Q * A ≤ R) :
    dist x (Q⁻¹ • fn54 R (Q • x.aux11 A)) ≤ dist x (x.aux11 A) + (Q⁻¹ : ℝ≥0) * √M.totalOf := by
  refine (dist_triangle _ (x.aux11 A) _).trans (add_le_add le_rfl ?_)
  have aux241 : (Q • x.aux11 A).Eq5 (R : ℝ≥0) := ((RFiltration.aux323 x A).smul Q).mono (by exact_mod_cast hR)
  have e : x.aux11 A = Q⁻¹ • Q • x.aux11 A := by rw [smul_smul, inv_mul_cancel₀ hQ, one_smul]
  rw [fn54, aux241.aux_eq4]
  nth_rw 1 [e]
  rw [MetricCone.dist_smul_eq_mul_dist]
  exact mul_le_mul_of_nonneg_left ((RFiltration.dist_aux_le_mul_sqrt_totalOf one_pos _).trans_eq (one_mul _)) (NNReal.coe_nonneg _)

omit [Infinite K] in
theorem aux110 {M : FinSystem.{0} K} {x : M.F} {R : ℕ} (h : IntegralIn x R) : x.Eq5 (R : ℝ≥0) := by
  refine ⟨fun a ha => top_unique (h.2.1.ge.trans (x.anti ha)), fun a ha => bot_unique ?_⟩
  rw [h.1 a]
  refine (x.anti ?_).trans h.2.2.le
  exact_mod_cast Int.lt_ceil.2 (show ((R : ℤ) : ℝ) < a from by exact_mod_cast ha)

variable {I : Type} {𝒰 : Ultrafilter I} {M : I → FinSystem.{0} K} {M' : FinSystem.{0} K} {U : FinSystem.Struct29 𝒰 M M'}
  {w : OnePoint K → ∀ i, (M i).F} {y : OnePoint K → bool2 M'} {R : ℕ}

theorem eq_gt_frobLimit_eq_gt_frobLimit (hw : ∀ v ∈ N, ∀ i, IntegralIn (w v i) R) (hy : ∀ v ∈ N, Eq12 U (w v) (y v)) :
    Eq12 U (fun i => frobLimit p N (fun v => w v i) s) (frobLimit p N y s) := by
  have int : ∀ v ∈ N, IntegralIn (y v) R := fun v fn94 => (hy v fn94).integralIn7 (hw v fn94)
  rw [frobLimit_eq_eqPt p N y s int, funext fun i => frobLimit_eq_eqPt p N (fun v => w v i) s fun v fn94 => hw v fn94 i]
  refine aux348 (eqEq_eq_gt_step (D := fun i => eqPtMatrixSymm N (fun v => w v i) R) (fun _ => rfl) (fun _ => rfl)
    (fun v a => ?_) (ne_zero34 s))
  have fn94 := (N.equivFin.symm v).2
  simp only [eqPtMatrixSymm, fun i => (hw _ fn94 i).fn54, (int _ fn94).fn54]
  exact (hy _ fn94).eqEq_step_eq (hw _ fn94) a

theorem eq_gt_frobLimit_eq_gt_ge_zero (hw : ∀ v ∈ N, ∀ i, IntegralIn (w v i) R) (hy : ∀ v ∈ N, Eq12 U (w v) (y v)) (e : ℕ) :
    Eq12 U (fun i => frobLimit p N (fun v => ((p : ℝ≥0) ^ e)⁻¹ • w v i) s)
      (frobLimit p N (fun v => ((p : ℝ≥0) ^ e)⁻¹ • y v) s) := by
  classical
  have hQ : (p : ℝ≥0) ^ e ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)
  have mem : ∀ v ∈ N.image (fn21 p e), (Struct34.frobIter K p).up e v ∈ N := fun v fn94 => by
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 fn94
    rwa [Struct34.eq196]
  simp only [frobLimit_eq_gt_inv]
  exact (eq_gt_frobLimit_eq_gt_frobLimit p _ _ (fun v fn94 => hw _ (mem v fn94)) fun v fn94 => hy _ (mem v fn94)).smul (inv_ne_zero hQ)

omit [Infinite K] [CharP K p] [PerfectRing K p] in
theorem and4 {C : ℝ} (hC : ∀ i, (M i).totalOf ≤ C) {x : OnePoint K → ∀ i, (M i).F} (hx : ∀ v ∈ N, GtZeroExistsZero 𝒰 (x v))
    {ε : ℝ} (hε : 0 < ε) : ∃ (e R : ℕ) (w : OnePoint K → ∀ i, (M i).F), (∀ v i, IntegralIn (w v i) R) ∧
      ∀ᶠ i in (𝒰 : Filter I), ∀ v ∈ N, dist (x v i) (((p : ℝ≥0) ^ e)⁻¹ • w v i) ≤ ε := by
  obtain ⟨A, hA⟩ := dist_aux_le N hx (half_pos hε)
  have hp : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  obtain ⟨e, he⟩ := pow_unbounded_of_one_lt (√C / (ε / 2)) hp
  have hQ : (p : ℝ≥0) ^ e ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)
  refine ⟨e, ⌈(p : ℝ≥0) ^ e * A⌉₊, fun v i => fn54 _ ((p : ℝ≥0) ^ e • (x v i).aux11 A),
    fun v i => integralIn10 _ _, hA.mono fun i hi v fn94 => (dist_dist _ hQ (Nat.le_ceil _)).trans ?_⟩
  have small : ((((p : ℝ≥0) ^ e)⁻¹ : ℝ≥0) : ℝ) * √(M i).totalOf ≤ ε / 2 := by
    push_cast
    rw [inv_mul_le_iff₀ (by positivity)]
    exact (Real.sqrt_le_sqrt (hC i)).trans ((div_lt_iff₀ (half_pos hε)).1 he).le
  linarith [hi v fn94]

end CoreLib.ModP.NSAnd4
