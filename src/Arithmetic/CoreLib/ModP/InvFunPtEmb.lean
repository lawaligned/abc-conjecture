module

public import Arithmetic.CoreLib.ModP.Fbar
public import Arithmetic.CoreLib.ModP.InclOfEqInclOfEq

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace CoreLib.ModP.NSEqvIsFlat
open MetricCone Convexity
variable {p : ℕ} [Fact p.Prime] {M : FinSystem.{0} (Fbar p)} {C : Finset (OnePoint (ZMod p))}
  {z z' : OnePoint (ZMod p) → M.F} {s : OnePoint (ZMod p)}

private theorem invFun_ptEmb_eq_fbar_ptEmb_eq (v : OnePoint (ZMod p)) : Function.invFun (ptEmb (K := Fbar p) p) (ptEmb p v) = v :=
  Function.leftInverse_invFun (ptEmb p).injective v

private theorem invFun_ptEmb2 {P : OnePoint (ZMod p) → Prop} (h : ∀ v ∈ C, P v) :
    ∀ v ∈ C.map (ptEmb (K := Fbar p) p), P (Function.invFun (ptEmb p) v) := fun v fn94 => by
  obtain ⟨w, hw, rfl⟩ := Finset.mem_map.1 fn94
  rw [invFun_ptEmb_eq_fbar_ptEmb_eq]
  exact h w hw

theorem eqGt_eq_eqGt8 (h : ∀ v ∈ C, z v = z' v) : eqGtEq5 p C z s = eqGtEq5 p C z' s :=
  frobLimit_eq_frobLimit2 p _ _ _ _ (invFun_ptEmb2 h)

theorem sum_mem_inner__le_inner__eqGt (u : M.F) : ∑ v ∈ C, inner_ u (z v) ≤ inner_ u (eqGtEq5 p C z s) := by
  have := sum_mem_inner__le2 p (C.map (ptEmb p)) (fun v => z (Function.invFun (ptEmb p) v)) (ptEmb p s) u
  simp only [Finset.sum_map, invFun_ptEmb_eq_fbar_ptEmb_eq, inner__eq_inner_ _ u] at this
  exact this

open Classical in
theorem eqGt_eqGt_eq_gt {n n' : M.F} (hn : n ⊞₂ n' = 0) (hk : ∀ v ∈ C, MetricCone.Struct39 n n' (z v)) :
    MetricCone.Struct39 n n' (eqGtEq5 p C z s) ∧
      ∀ a ∈ C, eqGtEq5 p C (fun v => if v = a then z v ⊞₂ n else z v) s = eqGtEq5 p C z s ⊞₂ n := by
  have pred5 := invFun_ptEmb2 fun v fn94 => (RFiltration.Opposite.eq_pred_iff hn _).2 (hk v fn94)
  refine ⟨(RFiltration.Opposite.eq_pred_iff hn _).1 (pred_frobLimit2 p _ _ _ hn pred5), fun a ha => ?_⟩
  have := frobLimit_eq_gt_smul p _ _ (ptEmb p s) hn pred5 fun v => if Function.invFun (ptEmb p) v = a then 1 else 0
  simp only [Finset.sum_map, invFun_ptEmb_eq_fbar_ptEmb_eq, Finset.sum_ite_eq', ha, ite_true, one_smul] at this
  refine Eq.trans (frobLimit_eq_frobLimit2 p _ _ _ _ fun v _ => ?_) this
  split_ifs <;> simp [*]

theorem eqGt_eq_gt_eq_eqGt {P : Set M.F} (hP : ZeroZero P) {x : OnePoint (ZMod p) → M.F}
    {φ : OnePoint (ZMod p) → M.F → ℝ} (hz : ∀ v ∈ C, z v ∈ P) (hx : ∀ v, Struct61 P (x v) (φ v)) {y : M.F}
    (hy : Struct61 P y fun u => ∑ v ∈ C, φ v u) : eqGtEq5 p C (fun v => z v ⊞₂ x v) s = eqGtEq5 p C z s ⊞₂ y := by
  classical
  have part : ∀ D ⊆ C, ∃ y, Struct61 P y (fun u => ∑ v ∈ D, φ v u) ∧
      eqGtEq5 p C (fun v => if v ∈ D then z v ⊞₂ x v else z v) s = eqGtEq5 p C z s ⊞₂ y := by
    intro D
    induction D using Finset.induction_on with
    | empty => exact fun _ => ⟨0, Struct61.trivObj hP, by simp⟩
    | insert a D ha ih =>
      intro hD
      obtain ⟨y, hy, e⟩ := ih ((Finset.subset_insert a D).trans hD)
      obtain ⟨n', opposite2, par⟩ := (hx a).aux503
      have mem : ∀ v ∈ C, (if v ∈ D then z v ⊞₂ x v else z v) ∈ P := fun v fn94 => by
        split_ifs
        exacts [hP.box _ (hz v fn94) _ (hx v).mem, hz v fn94]
      refine ⟨y ⊞₂ x a, (hy.box hP (hx a)).congr fun u _ => by rw [Finset.sum_insert ha, add_comm], ?_⟩
      rw [← MetricCone.Struct39.eq520 opposite2 (eqGt_eqGt_eq_gt opposite2 fun v fn94 => par _ (hz v fn94)).1 (par y hy.mem), ← e,
        ← (eqGt_eqGt_eq_gt opposite2 fun v fn94 => par _ (mem v fn94)).2 a (hD (Finset.mem_insert_self a D))]
      refine eqGt_eq_eqGt8 fun v _ => ?_
      by_cases fn94 : v = a
      · simp [fn94, ha]
      · simp [fn94]
  obtain ⟨y', hy', e⟩ := part C subset_rfl
  rw [hy.eq301 hy' fun _ _ => rfl, ← e]
  exact eqGt_eq_eqGt8 fun v fn94 => (ite_eq_left fn94).symm

end CoreLib.ModP.NSEqvIsFlat
