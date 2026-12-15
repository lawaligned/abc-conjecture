module

public import Arithmetic.CoreLib.ModP.Lemmas17
public import Arithmetic.CoreLib.ModP.NeImpOpposite
import Arithmetic.CoreLib.ModP.SmulEqMap

@[expose] public section

open Filter Topology Polynomial
open scoped NNReal
noncomputable section
namespace CoreLib.ModP.NSAux8
open MetricCone ProjLine Matrix
variable {K : Type} [Field K] {M : FinSystem.{0} K}

theorem integralIn_theoremCarrier (u : M.toLatticeSystem.carrierEqAbsExistsMemMul_mem'ˣ) {x : M.F} {R : ℕ} (h : IntegralIn x R) : IntegralIn (theoremCarrierTheoremCarrierEq u x) R := by
  refine ⟨fun a => by rw [theoremCarrier_step_eq_step, theoremCarrier_step_eq_step, ← h.1], ?_, ?_⟩
  · rw [theoremCarrier_step_eq_step, h.2.1]
    exact FinSystem.eq282 le_top (dimOf_eq_mapEnd_one u _).ge
  · rw [theoremCarrier_step_eq_step, h.2.2, LatticeSystem.Sub.bot_sub_mapEnd_eq]

theorem integralIn_mul_ge_zero {S : SpecialLinearGroupFinImp M} {m : ℕ} (hS : S.toImpIdemMulEqNe.Pred23 m) (n : ℕ) (l : OnePoint K) :
    IntegralIn (((2 * n : ℕ) : ℝ≥0) • S.defMulAddField l) (2 * n * m) := by
  rw [SpecialLinearGroupFinImp.defMulAddField, ← theoremCarrier_smul_eq_smul]
  exact integralIn_theoremCarrier _ (hS.integralIn7 n)

theorem nrm_defMul_eq_nrm (S : SpecialLinearGroupFinImp M) (l : OnePoint K) : nrm (S.defMulAddField l) = nrm S.toImpIdemMulEqNe.eqEq14 := by
  rw [← sq_eq_sq₀ (zero_le_nrm _) (zero_le_nrm _), ← inner__eq_nrm_pow2, ← inner__eq_nrm_pow2, SpecialLinearGroupFinImp.defMulAddField, inner__theoremCarrier_eq_inner_]

variable (p : ℕ) [Fact p.Prime] [CharP K p] [Algebra (ZMod p) K] [IsAlgClosed K]

theorem frobLimit_map_ptEmb_eq_one [DecidableEq K] (C : Finset (OnePoint (ZMod p))) {γ : GL (Fin 2) K}
    {b : OnePoint (ZMod p) → K} (hb : ∀ v, γ • (b v : OnePoint K) = ptEmb p v) (z : OnePoint K → bool2 M)
    (D : Data2 M C.card) (hg : ∀ v, D.g v = ptMatrix (b (C.equivFin.symm v) : OnePoint K))
    (hz : ∀ v, D.z v = z (ptEmb p (C.equivFin.symm v))) (s : OnePoint (ZMod p)) :
    frobLimit p (C.map (ptEmb p)) z (ptEmb p s) = D.eqGtTheoremPred.eq20 (b s, 1) := by
  classical
  have back : ∀ v, γ⁻¹ • ptEmb p v = (b v : OnePoint K) := fun v => by rw [← hb, inv_smul_smul]
  rw [← frobLimit_image_smul_eq p _ z _ γ⁻¹, back]
  refine frobLimit_eq_pointOf p _ _ _ D (fun v => (b (C.equivFin.symm v) : OnePoint K)) (fun v => ?_) (fun v => ?_) fun v => ?_
  · simp only [Finset.mem_image, Finset.mem_map, Set.mem_range]
    constructor
    · rintro ⟨_, ⟨u, hu, rfl⟩, rfl⟩
      exact ⟨C.equivFin ⟨u, hu⟩, by rw [Equiv.symm_apply_apply, back]⟩
    · rintro ⟨u, rfl⟩
      exact ⟨_, ⟨_, (C.equivFin.symm u).2, rfl⟩, back _⟩
  · simp [Data2.mulSum, hg, ptMatrix, pointOf]
  · rw [hz, inv_inv, hb]

omit [CharP K p] [IsAlgClosed K] in
theorem eq_eq (C : Finset (OnePoint (ZMod p))) {b : OnePoint (ZMod p) → K} (hb : Function.Injective b)
    (z : OnePoint K → bool2 M) (hz : ∀ v ∈ C, ∃ R, IntegralIn (z (ptEmb p v)) R) : ∃ D : Data2 M C.card,
      (∀ v, D.g v = ptMatrix (b (C.equivFin.symm v) : OnePoint K)) ∧ ∀ v, D.z v = z (ptEmb p (C.equivFin.symm v)) := by
  choose R hR using fun v : Fin C.card => hz _ (C.equivFin.symm v).2
  refine ⟨⟨fun v => ptMatrix (b (C.equivFin.symm v) : OnePoint K), fun v => ?_, fun v w h => ?_, _, R, hR⟩,
    fun _ => rfl, fun _ => rfl⟩
  · rw [ptMatrix_det_eq_one]; exact one_ne_zero
  · simpa [ptMatrix, hb.eq_iff, Subtype.val_inj, eq_comm] using h

theorem frobLimit_eq_eq_gt2 {S : SpecialLinearGroupFinImp M} {m : ℕ} (hS : S.toImpIdemMulEqNe.Pred23 m) (C : Finset (OnePoint (ZMod p)))
    {n : OnePoint (ZMod p) → ℕ} {f g : (ZMod p)[X]} (h6 : IsCoprimeAndIsCoprime (fun v => 2 * n v) C f g)
    {z z' : OnePoint K → bool2 M} (int : ∀ v ∈ C, ∃ R, IntegralIn (z (ptEmb p v)) R)
    (hy : ∀ v ∈ C, ∀ a, S.Pred ((z (ptEmb p v)).step a))
    (hz : ∀ v ∈ C, z' (ptEmb p v) = ((2 * n v : ℕ) : ℝ≥0) • S.defMulAddField (ptEmb p v) ⊞₂ z (ptEmb p v)) (s : OnePoint (ZMod p)) :
    frobLimit p (C.map (ptEmb p)) z' (ptEmb p s) = ((defOnePointEq (fun v => 2 * n v) C f g).toNat : ℝ≥0) •
      S.defMulAddField (ptEmb p (elimDivCoeff f g s)) ⊞₂ frobLimit p (C.map (ptEmb p)) z (ptEmb p s) := by
  classical
  obtain ⟨γ, b, hb⟩ := smul_eq_map (algebraMap (ZMod p) K)
  have inj : Function.Injective b := fun v w h => (ptEmb (K := K) p).injective (by
    rw [← show γ • (b v : OnePoint K) = ptEmb p v from hb v, h]; exact hb w)
  obtain ⟨F, G, co, field32, val, max⟩ := eq_gt_eq_gt10 (algebraMap (ZMod p) K) h6 γ (fun v => b v) hb
  obtain ⟨D, hg, hD⟩ := eq_eq p C inj z int
  obtain ⟨D', hg', hD'⟩ := eq_eq p C inj z' fun v fn94 => by
    obtain ⟨R, hR⟩ := int v fn94
    exact ⟨_, hz v fn94 ▸ (integralIn_mul_ge_zero hS _ _).box hR⟩
  have idx := mul_eq_gt_symm (fun v => 2 * n v) C (fun v => (b v : OnePoint K)) (ptEmb p)
  have := S.one_eq_mul_eq hS D D' (fun v => b (C.equivFin.symm v)) (fun v => ptEmb p (C.equivFin.symm v))
    (fun v => n (C.equivFin.symm v)) hg (funext fun v => by rw [hg, hg'])
    (fun v => hD v ▸ hy _ (C.equivFin.symm v).2) (fun v => by rw [hD, hD', hz _ (C.equivFin.symm v).2]) co
    (fun F' G' h => by rw [idx, idx]; exact (max F' G' h).trans field32.ge) (b s)
  rw [frobLimit_map_ptEmb_eq_one p C hb z D hg hD, frobLimit_map_ptEmb_eq_one p C hb z' D' hg' hD', this, idx, val]
  exact congrArg (fun t : ℤ => (t.toNat : ℝ≥0) • _ ⊞₂ _) field32

end CoreLib.ModP.NSAux8
