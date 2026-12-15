module

public import Arithmetic.CoreLib.Networks.EqOptionTrivObjEqvEq
public import Arithmetic.CoreLib.Networks.TendstoEqGtEqGtOfExistsFintypeImp
import Arithmetic.CoreLib.Networks.FinSumFinEquivEqElim
import Arithmetic.CoreLib.Networks.Tendsto

@[expose] public section

open Finset Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace CoreLib.Networks
open NSFin

variable {F : Flat} {r : FintypeImpTagNamespace (VarPath BitIdx) (VarPath BitIdx)} (h : FinsetBitIdxFintype F r)
include h

theorem FinsetBitIdxFintype.eq26 (I : Finset BitIdx) (x : Bool → VarPath BitIdx) (hx : ∀ j, (x j).PosPath)
    (hc : VarPath.TameAndTame I (x false) (x true)) :
    field4 r (fun j => aux48 (x j)) (fun j => aux48 (x j)) fun j j' => VarPath.innerOn I (x j) (x j') := by
  have hon : ∀ o, field45 I (x o) := fun o => ⟨hx o, by cases o; exacts [hc.1, hc.2.1]⟩
  obtain ⟨c, ξ, hξ⟩ : ∃ (c : FinAddOneImpVarT I) (ξ : Bool → Fin c.q → ℝ), ∀ o, c.Struct34 (x o) (ξ o) := by
    obtain ⟨c, ξ, field47, h₀, h₁⟩ := struct_and_struct_field (hon false) (hon true) hc
    exact ⟨c, Bool.rec ξ field47, Bool.rec h₀ h₁⟩
  obtain ⟨n, hR, hn⟩ := eq181 c
  refine field174 F n c.e c.zero_lt9 hn ξ (fun o => (hξ o).nonneg)
    (fun o o' => ((hξ o).innerOn (hξ o') (hon o) (hon o')).symm) fun b a m => ?_
  refine (h I (fun k => ⟨aux48 (x (b k).1) (b k).2.1, (b k).2.2⟩) (fun i => ⟨aux48 (x (a i).1) (a i).2.1, (a i).2.2⟩) m
    (fun k => (hon _).aux48 _) fun i => (hon _).aux48 _).congr' ?_
  filter_upwards [Nat.hyperfilter_le_atTop (eventually_ge_atTop #I)] with j hj
  obtain ⟨R⟩ := hR j hj
  have statement_eq : ∀ o (y : ℝ≥0), Pred26 (eqOptionExistsMemAbbrev I j (aux48 (x o) y)) ((eqOptionFin (n j) j ((y : ℝ) • ξ o)).pullback R.e) :=
    fun o y => R.statement_eq ((hξ o).aux48 y.2) ((hon o).aux48 y).1.1
  exact (eqGt_eq_eqGt5 F one_pos (fun k => (statement_eq _ _).up _) (fun i => (statement_eq _ _).up _) m).trans
    (eqGt_eq_gt_pullback F R.e 1 1 (fun k => (eqOptionFin (n j) j _).up _) (fun i => (eqOptionFin (n j) j _).up _) m)

theorem FinsetBitIdxFintype.add (I I' : Finset BitIdx) (x x' : VarPath BitIdx) (hx : field45 I x) (hx' : field45 I' x') (hd : Disjoint I I') :
    field4 r (fun j => aux48 (![x, x', x.add x'] j)) (fun j => aux48 (![x, x', x.add x'] j))
      !![VarPath.innerOn I x x, 0, VarPath.innerOn I x x;
        0, VarPath.innerOn I' x' x', VarPath.innerOn I' x' x';
        VarPath.innerOn I x x, VarPath.innerOn I' x' x', VarPath.innerOn I x x + VarPath.innerOn I' x' x'] := by
  obtain ⟨c, ξ, -, hξ, -⟩ := struct_and_struct_field hx hx hx.tameAnd4
  obtain ⟨c', field47, -, x2, -⟩ := struct_and_struct_field hx' hx' hx'.tameAnd4
  obtain ⟨n, hR, hn⟩ := eq181 c
  obtain ⟨n', hR', hn'⟩ := eq181 c'
  let α : Fin 3 → ℝ := ![1, 0, 1]
  let α' : Fin 3 → ℝ := ![0, 1, 1]
  have hα : ∀ o, 0 ≤ α o ∧ 0 ≤ α' o := fun o => by fin_cases o <;> simp [α, α']
  let z : Fin 3 → ℝ → VarPath BitIdx × VarPath BitIdx := fun o y => (aux48 x (y * α o), aux48 x' (y * α' o))
  have hz : ∀ o y, field45 I (z o y).1 ∧ field45 I' (z o y).2 := fun o y => ⟨hx.aux48 _, hx'.aux48 _⟩
  have h6 : ∀ o y, (z o y).1.add (z o y).2 = aux48 (![x, x', x.add x'] o) y := fun o y => by
    have h0 : ∀ w : VarPath BitIdx, aux48 w 0 = VarPath.trivObj := fun w => ite_eq_left le_rfl
    fin_cases o <;> simp [z, α, α', h0, add_trivObj_eq, aux_add_eq_aux_add_aux]
  refine field174 F (fun j => fn43 (n j) (n' j)) (fn43 c.e c'.e) (fun i => ?_) (fun i => ?_)
    (fun o => fn43 (α o • ξ) (α' o • field47)) (fun o i => ?_) (fun o o' => ?_) fun b a m => ?_
  · obtain ⟨p | p, rfl⟩ := finSumFinEquiv.surjective i <;> rw [finSumFinEquiv_eq_elim]
    exacts [c.zero_lt9 p, c'.zero_lt9 p]
  · obtain ⟨p | p, rfl⟩ := finSumFinEquiv.surjective i <;> simp only [finSumFinEquiv_eq_elim]
    exacts [hn p, hn' p]
  · obtain ⟨p | p, rfl⟩ := finSumFinEquiv.surjective i <;> rw [finSumFinEquiv_eq_elim]
    exacts [mul_nonneg (hα o).1 (hξ.nonneg p), mul_nonneg (hα o).2 (x2.nonneg p)]
  · rw [sum_eq_sum_finSumFinEquiv, hξ.innerOn hξ hx hx, x2.innerOn x2 hx' hx']
    simp only [finSumFinEquiv_eq_elim, Sum.elim_inl, Sum.elim_inr]
    fin_cases o <;> fin_cases o' <;> simp [α, α']
  have hP := h (I ∪ I') (fun k => ⟨aux48 (![x, x', x.add x'] (b k).1) (b k).2.1, (b k).2.2⟩)
    (fun i => ⟨aux48 (![x, x', x.add x'] (a i).1) (a i).2.1, (a i).2.2⟩) m
    (fun k => h6 _ _ ▸ (hz _ _).1.add (hz _ _).2) fun i => h6 _ _ ▸ (hz _ _).1.add (hz _ _).2
  refine (tendsto3 (by simpa only [h6] using hP) fun η hη => Nat.hyperfilter_le_atTop
    (aux225 F hd (fun k => ⟨z (b k).1 (b k).2.1, (b k).2.2⟩) (fun i => ⟨z (a i).1 (a i).2.1, (a i).2.2⟩) m
      (fun k => hz _ _) (fun i => hz _ _) hη)).congr' ?_
  filter_upwards [Nat.hyperfilter_le_atTop ((eventually_ge_atTop #I).and (eventually_ge_atTop #I'))] with j hj
  obtain ⟨R⟩ := hR j hj.1
  obtain ⟨R'⟩ := hR' j hj.2
  have statement_eq : ∀ o (y : ℝ≥0), ∃ e, Pred26 ((eqOptionExistsMemAbbrev I j (z o y).1).mul (eqOptionExistsMemAbbrev I' j (z o y).2)) e ∧
      Pred26 e ((eqOptionFin (fn43 (n j) (n' j)) j ((y : ℝ) • fn43 (α o • ξ) (α' o • field47))).pullback
        ((R.e.prodCongr R'.e).trans (eqGt2 (n j) (n' j)))) := fun o y => by
    rw [smul_eq_smul6, smul_smul, smul_smul]
    exact R.pred_eqOption_mul_eqOption R' (hξ.aux48 (mul_nonneg y.2 (hα o).1)) (x2.aux48 (mul_nonneg y.2 (hα o).2))
      (hz o y).1.1.1 (hz o y).2.1.1
  choose e h₁ h₂ using statement_eq
  exact ((eqGt_eq_eqGt5 F one_pos (fun k => (h₁ _ _).up _) (fun i => (h₁ _ _).up _) m).trans
    (eqGt_eq_eqGt5 F one_pos (fun k => (h₂ _ _).up _) (fun i => (h₂ _ _).up _) m)).trans
    (eqGt_eq_gt_pullback F _ 1 1 (fun k => (eqOptionFin _ j _).up _) (fun i => (eqOptionFin _ j _).up _) m)

end CoreLib.Networks
