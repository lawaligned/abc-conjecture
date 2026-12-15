module

public import Arithmetic.CoreLib.ProjLine.EqGtTheoremPred
public import Arithmetic.CoreLib.ProjLine.AddOnePullbackEqAdd
import Arithmetic.CoreLib.FinSystem.MemIInfOneIff

@[expose] public section

open Polynomial
open scoped NNReal BigOperators
noncomputable section
namespace CoreLib
open MetricCone
namespace ProjLine
namespace NSActOnEq
open LatticeSystem LatticeSystem.Sub
variable {K : Type} [Field K] {M : FinSystem.{0} K} {k k' : ℕ}

def fn225 (D : Data2 M k) (v : Fin k) (j : ℕ) : M.Sub Unit := (D.z v).step (D.R v - j)

theorem monotone18 (D : Data2 M k) (v : Fin k) : Monotone (fn225 D v) :=
  fun _ _ h => (D.z v).anti (sub_le_sub_left (Nat.cast_le.2 h) _)

theorem mem_one_mem_one {D : Data2 M k} {e : ℕ} {x : Fin e → M.W} :
    x ∈ (D.fn138 e).1 ↔ ∀ v, x ∈ (eq19 (D.g v) (fn225 D v) e).1 := FinSystem.mem_iInf_one_iff

def eqIntEq (D : Data2 M k) (R : Fin k → ℕ) (h : ∀ v, IntegralIn (D.z v) (R v)) : Data2 M k := { D with R := R, int := h }

theorem eq311 {D D' : Data2 M k} (hg : D'.g = D.g) (hz : D'.z = D.z) (hR : D'.R = D.R) : D' = D := by
  cases D
  cases D'
  congr

theorem integralIn_and_integralIn {N : FinSystem.{0} K} (D : Data2 M k) (D' : Data2 N k) :
    ∃ R : Fin k → ℕ, (∀ v, IntegralIn (D.z v) (R v)) ∧ ∀ v, IntegralIn (D'.z v) (R v) :=
  ⟨fun v => max (D.R v) (D'.R v), fun v => (D.int v).mono (le_max_left _ _),
    fun v => (D'.int v).mono (le_max_right _ _)⟩

theorem add_one_eq_map {D D' : Data2 M k} (hg : D'.g = D.g) (hz : D'.z = D.z) {v : Fin k} (fn94 : D'.R v = D.R v + 1)
    (hw : ∀ w ≠ v, D'.R w = D.R w) (e : ℕ) :
    D'.fn138 (e + 1) = (D.fn138 e).map (eqAddOne (D.g v 0 0) (D.g v 0 1) e) := by
  have node : eq19 (D'.g v) (fn225 D' v) (e + 1) =
      (eq19 (D.g v) (fn225 D v) e).map (eqAddOne (D.g v 0 0) (D.g v 0 1) e) := by
    rw [hg]
    refine add_one_eq_map_eqAdd_zero_one ?_ (fun j => ?_) e
    · simpa [fn225, hz, fn94] using (D.int v).2.2
    · simp [fn225, hz, fn94]
  have other : ∀ w ≠ v, (eq19 (D'.g w) (fn225 D' w) (e + 1)).pullback (eqAddOne (D.g v 0 0) (D.g v 0 1) e) =
      eq19 (D.g w) (fn225 D w) e := fun w h => by
    have : fn225 D' w = fn225 D w := funext fun j => by rw [fn225, fn225, hz, hw w h]
    rw [hg, this, add_one_pullback_eqAdd (D.det w) (D.field16 h) (monotone18 D w)]
  refine Sub.ext fun x => ⟨fun hx => ?_, ?_⟩
  · obtain ⟨y, hy, rfl⟩ := node.le (mem_one_mem_one.1 hx v)
    refine ⟨y, mem_one_mem_one.2 fun w => ?_, rfl⟩
    rcases eq_or_ne w v with rfl | h
    exacts [hy, (other w h).le (mem_one_mem_one.1 hx w)]
  · rintro ⟨y, hy, rfl⟩
    refine mem_one_mem_one.2 fun w => ?_
    rcases eq_or_ne w v with rfl | h
    exacts [node.ge ⟨y, mem_one_mem_one.1 hy w, rfl⟩, (other w h).ge (mem_one_mem_one.1 hy w)]

variable [Infinite K]

theorem theoremPred_le_iff_le {D : Data2 M k} {e : ℕ} {𝔟 : SatIsSaturatedNamespace M} : D.theoremPredEq e ≤ 𝔟 ↔ D.fn138 e ≤ 𝔟.b e :=
  ⟨fun h => (D.le_add16 le_rfl).trans (h e), D.theoremPred_le⟩

theorem theoremPred_eq_theoremPred {D : Data2 M k} {D' : Data2 M k'} {e : ℕ} (h : D'.fn138 e = D.fn138 e) : D'.theoremPredEq e = D.theoremPredEq e :=
  eq_of_forall_ge_iff fun 𝔟 => by rw [theoremPred_le_iff_le, theoremPred_le_iff_le, h]

private theorem step_eq_step4 {D D' : Data2 M k} (hg : D'.g = D.g) (hz : D'.z = D.z) {v : Fin k}
    (fn94 : D'.R v = D.R v + 1) (hw : ∀ w ≠ v, D'.R w = D.R w) (hR : D'.eq_add = D.eq_add + 1) (a : ℝ) :
    D'.eqGtTheoremPred.step a = D.eqGtTheoremPred.step a := by
  have row : (D.g v 0 0, D.g v 0 1) ≠ 0 := fun h => D.det v (by
    rw [Matrix.det_fin_two, (Prod.mk_eq_zero.1 h).1, (Prod.mk_eq_zero.1 h).2, zero_mul, zero_mul, sub_zero])
  change D'.theoremPredEq (D'.fn248 a) = D.theoremPredEq (D.fn248 a)
  obtain h | ⟨h, h'⟩ : D'.fn248 a = D.fn248 a + 1 ∨ D'.fn248 a = 0 ∧ D.fn248 a = 0 := by
    simp only [Data2.fn248, hR]
    omega
  · refine eq_of_forall_ge_iff fun 𝔟 => ?_
    rw [h, theoremPred_le_iff_le, theoremPred_le_iff_le, add_one_eq_map hg hz fn94 hw, map_le_iff_le_pullback, 𝔟.sat _ _ _ row]
  · rw [h, h']
    exact theoremPred_eq_theoremPred (Sub.eq250 _ _)

private theorem step_eq_step_of_data2_eq {D' : Data2 M k} (a : ℝ) (n : ℕ) : ∀ D : Data2 M k, D'.g = D.g → D'.z = D.z →
    D.R ≤ D'.R → D'.eq_add = D.eq_add + n → D'.eqGtTheoremPred.step a = D.eqGtTheoremPred.step a := by
  induction n with
  | zero =>
    intro D hg hz le hR
    have eq : D'.R = D.R := funext fun v =>
      ((Finset.sum_eq_sum_iff_of_le (s := Finset.univ) fun w _ => le w).1 (Eq.symm hR) v (Finset.mem_univ v)).symm
    rw [eq311 hg hz eq]
  | succ n ih =>
    intro D hg hz le hR
    obtain ⟨v, -, fn94⟩ := Finset.exists_lt_of_sum_lt (show ∑ v, D.R v < ∑ v, D'.R v from
      (Nat.lt_add_of_pos_right n.succ_pos).trans_eq hR.symm)
    have up : D.R ≤ D.R + Pi.single v 1 := le_self_add
    let D₁ := eqIntEq D _ fun w => (D.int w).mono (up w)
    have sum : D₁.eq_add = D.eq_add + 1 := by simp [D₁, eqIntEq, Data2.eq_add, Finset.sum_add_distrib]
    refine (ih D₁ hg hz (fun w => ?_) (by omega)).trans (step_eq_step4 (D := D) (D' := D₁) rfl rfl (v := v)
      (by simp [D₁, eqIntEq]) (fun w h => by simp [D₁, eqIntEq, h]) sum a)
    rcases eq_or_ne w v with rfl | h
    · simpa [D₁, eqIntEq] using fn94
    · simpa [D₁, eqIntEq, h] using le w

theorem eqInt_step_eq_step (D : Data2 M k) (R : Fin k → ℕ) (h : ∀ v, IntegralIn (D.z v) (R v)) (a : ℝ) :
    (eqIntEq D R h).eqGtTheoremPred.step a = D.eqGtTheoremPred.step a := by
  have up : ∀ {D D' : Data2 M k}, D'.g = D.g → D'.z = D.z → D.R ≤ D'.R → D'.eqGtTheoremPred.step a = D.eqGtTheoremPred.step a :=
    fun hg hz le => step_eq_step_of_data2_eq a _ _ hg hz le (Nat.add_sub_cancel' (Finset.sum_le_sum fun v _ => le v)).symm
  have int : ∀ v, IntegralIn (D.z v) ((D.R ⊔ R) v) := fun v => (D.int v).mono le_sup_left
  exact (up (D' := eqIntEq D _ int) (D := eqIntEq D R h) rfl rfl le_sup_right).symm.trans (up rfl rfl le_sup_left)

theorem eqInt_eq (D : Data2 M k) (R : Fin k → ℕ) (h : ∀ v, IntegralIn (D.z v) (R v)) (p : K × K) :
    (eqIntEq D R h).eqGtTheoremPred.eq20 p = D.eqGtTheoremPred.eq20 p :=
  RFiltration.ext (funext fun a => congrArg (SatIsSaturatedNamespace.eq20 · p) (eqInt_step_eq_step D R h a))

end NSActOnEq
end ProjLine
end CoreLib
