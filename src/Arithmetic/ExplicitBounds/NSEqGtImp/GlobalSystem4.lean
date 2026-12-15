import Arithmetic.ExplicitBounds.NSEqGtImp.MetricSpace
import Arithmetic.ExplicitBounds.NSEqGtImp.GlobalSystem5
import Arithmetic.ExplicitBounds.NSAverageEqAverage.AverageEqAverage
import Arithmetic.CoreLib.NSDivMulPow.NrmEqEqAverageEq
import Arithmetic.CoreLib.RFiltration.AverageEqZero
import Arithmetic.CoreLib.RFiltration.AverageEqAverageAddAverage
import Arithmetic.CoreLib.RFiltration.LawOnEqJointMap
import Arithmetic.CoreLib.NSImpFinSize.EqSymmCast
import Arithmetic.ExplicitBounds.NSEqGtExists.GlobalSystem2

open scoped NNReal BigOperators
noncomputable section
namespace ExplicitBounds2.NSEqGtImp
open CoreLib CoreLib.NSAbsFinEq MetricCone

private theorem aux243 {ι : Type} (W : Finset ι) (q : ι → Finset CoordIdx → Prop)
    (mono : ∀ i J J', J ⊆ J' → q i J → q i J') (h : ∀ i ∈ W, ∃ J, q i J) :
    ∃ N : Finset CoordIdx, ∀ i ∈ W, q i N := by
  classical
  choose! J tendstoAtTop using h
  exact ⟨W.sup J, fun i hi => mono i _ _ (Finset.le_sup hi) (tendstoAtTop i hi)⟩

private theorem le_sqrt_mul_add {X r D δ : ℝ} (hX : 0 ≤ X) (hr : 0 ≤ r) (hδ : 0 ≤ δ)
    (hX2 : X ^ 2 = 4 * r ^ 2 - D ^ 2) (hD : Real.sqrt 2 * r - δ ≤ D) :
    X ≤ Real.sqrt 2 * r + δ := by
  have hs : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs0 : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
  have hs1 : 1 ≤ Real.sqrt 2 := Real.one_le_sqrt.2 (by norm_num)
  refine (pow_le_pow_iff_left₀ hX (by positivity) two_ne_zero).1 ?_
  rcases le_total δ (Real.sqrt 2 * r) with hc | hc
  · nlinarith [pow_le_pow_left₀ (sub_nonneg.2 hc) hD 2, mul_nonneg (mul_nonneg hs0 hr) hδ]
  · nlinarith [mul_nonneg (sub_nonneg.2 hs1) hr, sq_nonneg D]

private theorem nrm_smul_average_pow {A : GlobalSystem} (g : RenamingGroup) (y : A.M.F) :
    nrm (y ⊞₂ g • y).average2 ^ 2 = 4 * nrm y.average2 ^ 2 - dist y (g • y) ^ 2 := by
  have h8 : CoreLib.totalOf (A.M.Sub Unit) = 1 := A.mass
  have h9 : nrm (g • y).average2 = nrm y.average2 := NSDivMulPow.nrm_eqEq_average_eq g y
  have h10 : (g • y).average = y.average := FieldSystem.eqEq_average_eq_average A.toFieldSystem g y
  have h6 := MetricCone.nrm_pow_eq_nrm_pow_add_nrm y.average2 (g • y).average2
  have hdist := MetricCone.dist_pow_eq_pow_add y.average2 (g • y).average2
  have h11 : dist y (g • y) ^ 2 = dist y.average2 (g • y).average2 ^ 2 := by
    rw [RFiltration.dist_pow_eq_dist_average_pow_add h8 y (g • y), h10]
    ring
  rw [← ExplicitBounds2.NSAverageEqAverage.average_eq_average6]
  rw [h9] at h6 hdist
  linarith

theorem globalSystem31 (hR : NSEqGtExists.GlobalSystemAndGlobalSystem2) : GlobalSystemDegreeFnFinsetPrimes41 := by
  classical
  obtain ⟨-, -, -, hT, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
    -, -, -, -, -, x2, -⟩ := hR
  intro A d n S I y e m h8 ⟨B₁, hB₁, x3⟩ he x4
  have h9 : ∀ g : RenamingGroup, S.Pred65 (g • y) := fun g => by
    obtain ⟨eqPtPointOfDef, hInt, hD⟩ := h8
    obtain ⟨h₁, h₂, h₃⟩ := x2 d y S.field9 g eqPtPointOfDef hInt
    exact ⟨h₁, h₂, h₃.le.trans hD⟩
  have h10 : 0 ≤ S.sqrtMulField := Real.sqrt_nonneg _
  have h11 (P : Nat.Primes) (k : RenamingGroup) : A.pushforwardEqRes P (k • y) = k • A.pushforwardEqRes P y := A.pushforwardEq_eqEq_eq_res P k y
  have hcard (B B' : Finset Nat.Primes) (h : (B.card : ℝ) ≤ m) (h' : (B'.card : ℝ) ≤ S.mulThresholdAdd) :
      ((B ∪ B').card : ℝ) ≤ m + S.mulThresholdAdd := by
    have : ((B ∪ B').card : ℝ) ≤ B.card + B'.card := by exact_mod_cast Finset.card_union_le B B'
    linarith
  obtain ⟨N₀, hN₀⟩ := aux243 S.fn268 (fun P J => P ∉ B₁ → ∃ (Γ : Type) (E : Omega → Γ)
      (w : (A.res P).M.F), DependsOn E ((I ∪ J : Finset CoordIdx) : Set CoordIdx) ∧
        Indep E (ModP.coordsOn I) ∧ (∀ h : RenamingGroup, permute h E = E → h • w = w) ∧ dist (A.pushforwardEqRes P y) w ≤ e)
    (fun P J J' tendstoAtTop hq hP => by
      obtain ⟨Γ, E, w, hE, hw⟩ := hq hP
      exact ⟨Γ, E, w, hE.mono (Finset.coe_subset.2 (Finset.union_subset_union_right tendstoAtTop)), hw⟩)
    (fun P hP => by
      by_cases h14 : P ∈ B₁
      · exact ⟨∅, fun h => (h h14).elim⟩
      obtain ⟨Γ, E, w, h15, hfix, hdist⟩ := x3 P hP h14
      obtain ⟨J, tendstoAtTop⟩ := h15.1
      exact ⟨J, fun _ => ⟨Γ, E, w, tendstoAtTop.mono (Finset.coe_subset.2 Finset.subset_union_right), h15,
        hfix, hdist⟩⟩)
  set K := N₀ \ I
  have hIK : I ∪ K = I ∪ N₀ := Finset.union_sdiff_self_eq_union
  obtain ⟨g, K', hK', h16⟩ := ModP.disjoint_union_and_existsImp K I
  have hKK' : Disjoint K' K := (Finset.disjoint_union_right.1 hK').1
  have d4 : Disjoint I (K ∪ K') := Finset.disjoint_union_right.2
    ⟨Finset.disjoint_sdiff, (Finset.disjoint_union_right.1 hK').2.symm⟩
  have x5 {Γ : Type} {E : Omega → Γ} (hE : DependsOn E ((I ∪ N₀ : Finset CoordIdx) : Set CoordIdx))
      (h15 : Indep E (ModP.coordsOn I)) :=
    omegaImp3 E I K K' g d4 hKK' (by rwa [hIK]) h16 h15
  obtain ⟨g', N', hNN', h17, x6⟩ := globalSystem46 y h8.1 (I ∪ N₀)
  obtain ⟨B₃, h18, h₃⟩ := hT S y (g' • y) h8 (h9 g')
  obtain ⟨P, x7, h14⟩ := Finset.exists_mem_notMem_of_card_lt_card (s := B₁ ∪ B₃) (t := S.fn268) <|
      by
    have : ((B₁ ∪ B₃).card : ℝ) < S.fn268.card := by
      linarith [hcard B₁ B₃ hB₁ h18, (Nat.cast_nonneg _ : (0 : ℝ) ≤ B₃.card).trans h18]
    exact_mod_cast this
  rw [Finset.mem_union, not_or] at h14
  obtain ⟨Γ, E, w, x8, h15, hfix, hdist⟩ := hN₀ P x7 h14.1
  obtain ⟨-, -, h19, -⟩ := h₃ P x7 h14.2
  rw [h11 P g'] at h19
  have heq := metricSpace2 E w g g' hfix (x5 x8 h15).1
    (ModP.indep11 (x6 E x8) x8 hNN'.symm)
  have hlip : dist (A.pushforwardEqRes P y) (g • A.pushforwardEqRes P y) ≤ dist y (g • y) := by
    simpa [h11] using (A.pushforwardEq P).dist_le_mul y (g • y)
  have a₁ := dist_triangle4 w (A.pushforwardEqRes P y) (g • A.pushforwardEqRes P y) (g • w)
  have a₂ := dist_triangle4 (A.pushforwardEqRes P y) w (g' • w) (g' • A.pushforwardEqRes P y)
  have b₁ := dist_smul g (A.pushforwardEqRes P y) w
  have b₂ := dist_smul g' w (A.pushforwardEqRes P y)
  have b₃ := dist_comm w (A.pushforwardEqRes P y)
  have h20 : Real.sqrt 2 * nrm y.average2 ≤ dist y (g' • y) := by
    have h₀ : 0 ≤ Real.sqrt 2 * nrm y.average2 := mul_nonneg (Real.sqrt_nonneg _) (MetricCone.zero_le_nrm _)
    refine (pow_le_pow_iff_left₀ h₀ dist_nonneg two_ne_zero).1 ?_
    rw [h17, mul_pow, Real.sq_sqrt (by norm_num)]
  have hnorm : nrm (y ⊞₂ g • y).average2 ≤ Real.sqrt 2 * nrm y.average2 + (4 * e + S.sqrtMulField) :=
    le_sqrt_mul_add (MetricCone.zero_le_nrm _) (MetricCone.zero_le_nrm _) (by linarith)
      (nrm_smul_average_pow g y) (by linarith)
  obtain ⟨B₂, hB₂, h₂⟩ := hT S y (g • y) h8 (h9 g)
  refine ⟨g, ⟨K ∪ K', d4, (ModP.ExistsImpPerm.renaming h16).1⟩, hnorm, B₁ ∪ B₂, hcard B₁ B₂ hB₁ hB₂,
    fun Q hQ h22 => ?_⟩
  rw [Finset.mem_union, not_or] at h22
  obtain ⟨Γ, E, w, x8, h15, hfix, hdist⟩ := hN₀ Q hQ h22.1
  obtain ⟨-, h6, -, -⟩ := h₂ Q hQ h22.2
  rw [h11 Q g] at h6
  refine ⟨Γ × Γ, ModP.paired (permute g E) E, w ⊞₂ g • w, (x5 x8 h15).2, fun h hh => ?_, ?_⟩
  · have h24 : permute h (permute g E) = permute g E := congrArg (fun F ω => (F ω).1) hh
    have hw : h • w = w := hfix h (congrArg (fun F ω => (F ω).2) hh)
    have h25 : h • g • w = g • w := by
      have hc := hfix (g⁻¹ * h * g) <| by
        change permute g⁻¹ (permute h (permute g E)) = E
        rw [h24]; exact funext fun ω => congrArg E (g.1.symm_apply_apply ω)
      rwa [mul_smul, mul_smul, inv_smul_eq_iff] at hc
    exact (FieldSystem.eqEq_eq_eqEq11 (A.res Q) h w (g • w)).trans (congrArg₂ (· ⊞₂ ·) hw h25)
  · have := MetricCone.dist_dist2 (A.pushforwardEqRes Q y) (g • A.pushforwardEqRes Q y) w (g • w)
    have := dist_smul g (A.pushforwardEqRes Q y) w
    linarith [dist_triangle (A.pushforwardEqRes Q (y ⊞₂ g • y)) (A.pushforwardEqRes Q y ⊞₂ g • A.pushforwardEqRes Q y) (w ⊞₂ g • w)]

end ExplicitBounds2.NSEqGtImp
