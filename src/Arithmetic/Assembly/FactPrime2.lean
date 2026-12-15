import Arithmetic.Assembly.FactPrimeFintype
import Arithmetic.CoreLib.JetTheory.MemWtLEDepIff

noncomputable section
namespace Arithmetic2.Assembly
open MvPolynomial
open CoreLib.JetTheory.TransferProp (Fpbar)
open CoreLib.JetTheory.Jet

variable {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ}

private theorem eq_zero65 {I : Mon dep} (h : wdeg p (indWt Finset.univ) I ≤ 0) :
    I = 0 := by
  by_contra hI
  have hp : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
  have hpos : ∀ v : VarT dep, 0 < indWt Finset.univ v.1.1 * varWt p v := fun v => by
    simp only [indWt, Finset.mem_univ, ↓reduceIte, one_mul, varWt]
    exact div_pos (pow_pos hp _) (pow_pos hp _)
  have hsum : 0 < ∑ v ∈ I.support, (I v : ℝ) * (indWt Finset.univ v.1.1 * varWt p v) :=
    Finset.sum_pos (fun v fn94 => mul_pos
      (Nat.cast_pos.2 (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.1 fn94))) (hpos v))
      (Finsupp.support_nonempty_iff.2 hI)
  simp only [wdeg, Finsupp.weight_apply, Finsupp.sum, nsmul_eq_mul] at h
  linarith

private theorem mem_vanishAt_dep_fpbar {z : ι → ℤ} {F : Alg (Fpbar p) dep}
    (h : ev (Fpbar p) dep (intPt p (Fpbar p) z) F = 0) :
    F ∈ vanishAt dep (Fpbar p) (intPt p (Fpbar p) z) (indWt Finset.univ) 0 := by
  rw [dep_eq_zero]
  intro I hI
  rw [eq_zero65 hI, zero_eq8, Module.End.one_apply, h]

theorem factPrime72 : FactPrimeFintype3 := by
  intro p _ ι _ _ dep π E hD N x z ws T _ h6 hz
  set S := ⨆ w ∈ ws, (restrictSupportAbsWeightEqLeDef p dep (Fpbar p) (indWt T) x).map (LinearMap.mulLeft (Fpbar p) (E w)) with hS
  suffices h : π N (E z) ∈ S.map (π N) by
    obtain ⟨s, hs, hs'⟩ := h
    have hk : E z - s ∈ fn100 p dep (Fpbar p) 1 N := by
      rw [← hD.ker N h6, LinearMap.mem_ker, map_sub, hs', sub_self]
    simpa using Submodule.add_mem_sup hs hk
  simp only [hS, Submodule.map_iSup, hD.leImpFinset N h6]
  set b := ⨆ w ∈ ws, annih p dep (Fpbar p) N (vanishAt dep (Fpbar p) (intPt p (Fpbar p) w) (indWt T) x)
  rw [← Subspace.dualCoannihilator_dualAnnihilator_eq (W := b), Submodule.mem_dualAnnihilator]
  intro v fn94
  have hw : ∀ w ∈ ws, v.1 ∈ vanishAt dep (Fpbar p) (intPt p (Fpbar p) w) (indWt T) x := fun w hw => by
    have hle : annih p dep (Fpbar p) N (vanishAt dep (Fpbar p) (intPt p (Fpbar p) w) (indWt T) x) ≤ b :=
      le_iSup₂_of_le w hw le_rfl
    have := Submodule.dualCoannihilator_anti hle fn94
    rwa [annih, Subspace.dualAnnihilator_dualCoannihilator_eq, Submodule.mem_comap] at this
  have h8 :
      E z ∈ (restrictSupportAbsWeightEqLeDef p dep (Fpbar p) (indWt Finset.univ) 0).map (LinearMap.mulLeft (Fpbar p) (E z)) := by
    classical
    refine ⟨1, ?_, mul_one _⟩
    rw [SetLike.mem_coe, restrictSupportAbsWeightEqLeDef, ← C_1, mem_restrictSupport_iff]
    intro a ha
    simp only [support_C, one_ne_zero, ↓reduceIte, Finset.coe_singleton,
      Set.mem_singleton_iff] at ha
    subst ha
    change weightEqGt p (indWt Finset.univ) 0 ≤ 0
    rw [weightEqGt, map_zero]
  have h9 := Submodule.mem_map_of_mem (f := π N) h8
  rw [hD.leImpFinset N h6, annih, Submodule.mem_dualAnnihilator] at h9
  exact h9 v (mem_vanishAt_dep_fpbar (hz v.1 v.2 hw))

end Arithmetic2.Assembly
