module

public import Arithmetic.CoreLib.ModP.Fbar

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace CoreLib.ModP
open MetricCone
variable {p : ℕ} [Fact p.Prime] {M : FinSystem.{0} (Fbar p)} {C : Finset (OnePoint (ZMod p))}
  {z z' : OnePoint (ZMod p) → M.F}

private theorem invFun_ptEmb_eq_fbar (v : OnePoint (ZMod p)) : Function.invFun (ptEmb (K := Fbar p) p) (ptEmb p v) = v :=
  Function.leftInverse_invFun (ptEmb p).injective v
theorem invFun_ptEmb {P : OnePoint (ZMod p) → Prop} (h : ∀ v ∈ C, P v) :
    ∀ w ∈ C.map (ptEmb (K := Fbar p) p), P (Function.invFun (ptEmb p) w) := fun w hw => by
  obtain ⟨v, fn94, rfl⟩ := Finset.mem_map.1 hw
  rw [invFun_ptEmb_eq_fbar]
  exact h v fn94
theorem eqGt_eq_eqGt8 (h : ∀ v ∈ C, z v = z' v) (s) : eqGtEq5 p C z s = eqGtEq5 p C z' s := frobLimit_eq_frobLimit2 p _ _ _ _ (invFun_ptEmb h)
theorem sum_mem_inner__le_inner__eqGt (C : Finset (OnePoint (ZMod p))) (z : OnePoint (ZMod p) → M.F) (s) (u : M.F) :
    ∑ v ∈ C, inner_ (z v) u ≤ inner_ (eqGtEq5 p C z s) u := by
  simpa only [eqGtEq5, Finset.sum_map, invFun_ptEmb_eq_fbar] using
    sum_mem_inner__le2 p (C.map (ptEmb p)) (fun v => z (Function.invFun (ptEmb p) v)) (ptEmb p s) u
theorem eqGt_empty_eq_zero (z : OnePoint (ZMod p) → M.F) (s) : eqGtEq5 p ∅ z s = 0 :=
  nrm_eq_zero_iff.1 (le_antisymm (nrm_frobLimit_le_sum_mem_nrm p _ _ _) (zero_le_nrm _))
theorem eqGt_eq9 {a : OnePoint (ZMod p)} (ha : a ∈ C) (h0 : ∀ v ∈ C, v ≠ a → z v = 0) (s) : eqGtEq5 p C z s = z a := by
  rw [eqGtEq5, frobLimit_eq_frobLimit3 p _ _ (N := {ptEmb p a}) (by simpa using ha), frobLimit_eq2, invFun_ptEmb_eq_fbar]
  intro w hw h6
  obtain ⟨v, fn94, rfl⟩ := Finset.mem_map.1 hw
  rw [invFun_ptEmb_eq_fbar]
  exact h0 v fn94 fun e => h6 (by simp [e])

variable {n n' : M.F} (hn : RFiltration.Opposite n n') (hk : ∀ v ∈ C, RFiltration.Pred64 n n' (z v))
include hn hk
theorem pred_eqGt3 (s) : RFiltration.Pred64 n n' (eqGtEq5 p C z s) := pred_frobLimit2 p _ _ _ hn (invFun_ptEmb hk)
theorem eqGt_eqGt_eq_gt (c : ℝ≥0) (s) : eqGtEq5 p C (fun v => z v ⊞₂ c • n) s = eqGtEq5 p C z s ⊞₂ ((C.card : ℝ≥0) * c) • n := by
  simpa only [eqGtEq5, Finset.sum_const, Finset.card_map, nsmul_eq_mul] using
    frobLimit_eq_gt_smul p (C.map (ptEmb p)) (fun v => z (Function.invFun (ptEmb p) v)) (ptEmb p s) hn (invFun_ptEmb hk) fun _ => c
theorem inner__eqGt_eq_sum_mem_inner_ (s) : inner_ n (eqGtEq5 p C z s) = ∑ v ∈ C, inner_ n (z v) := by
  have h₁ := sum_mem_inner__le_inner__eqGt C z s n
  have h₂ := sum_mem_inner__le_inner__eqGt C z s n'
  have h₃ := (hn.eq_pred_iff _).1 (pred_eqGt3 hn hk s)
  have h₄ : ∑ v ∈ C, inner_ (z v) n + ∑ v ∈ C, inner_ (z v) n' = 0 := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_eq_zero fun v fn94 => (hn.eq_pred_iff _).1 (hk v fn94)
  simp only [inner__eq_inner_ n]
  linarith

end CoreLib.ModP
