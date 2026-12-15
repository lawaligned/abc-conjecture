module

public import Arithmetic.CoreLib.ModP.MulPowDefOppositePairSub
public import Arithmetic.CoreLib.RFiltration.DistAuxEqDist
public import Arithmetic.CoreLib.FinSystem.ActOnEqGtEq

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace CoreLib.ModP
open MetricCone Convexity
open ProjLine
variable {K : Type} [Field K] {M : FinSystem.{0} K} (e : ProjLine.OppositePair M) {S T : M.Sub Unit}

def iccSubTheorem (e : ProjLine.OppositePair M) : Finset ℤ := Finset.Icc (-(e.R : ℤ)) e.R

private theorem mapEnd_sup_le (u : M.toLatticeSystem.carrierEqAbsExistsMemMul_mem') (s : Finset ℤ) {A : ℤ → M.Sub Unit}
    (h : ∀ m ∈ s, (A m).mapEnd u ≤ T) : LatticeSystem.Sub.mapEnd u (s.sup A) ≤ T := by
  refine Finset.sup_induction (p := fun S : M.Sub Unit => S.mapEnd u ≤ T) ?_ (fun a ha b hb => ?_) h
  · rintro _ ⟨x, hx, rfl⟩
    rw [show x = 0 from hx, map_zero]
    exact T.1.zero_mem
  · exact (Submodule.map_sup _ _ _).trans_le (sup_le ha hb)

private theorem and_of_exists : ∃ π : ℤ → M.toLatticeSystem.carrierEqAbsExistsMemMul_mem',
    (∀ m (S : M.Sub Unit), S ⊓ fn256 e m ≤ S.mapEnd (π m)) ∧
    (∀ m (S : M.Sub Unit), S.mapEnd (π m) ≤ fn256 e m) ∧
    (∀ m (S : M.Sub Unit), S ≤ fn256 e m → S.mapEnd (π m) ≤ S) ∧
    (∀ m m' (S : M.Sub Unit), m ≠ m' → S ≤ fn256 e m' → S.mapEnd (π m) ≤ ⊥) ∧
    (∀ S : M.Sub Unit, S ≤ (iccSubTheorem e).sup fun m => S.mapEnd (π m)) ∧
    ∀ S : M.Sub Unit, RFiltration.Pred37 e.z e.z' S ↔ ∀ m, S.mapEnd (π m) ≤ S := by
  obtain ⟨π, idem, neImpImp, sum, im, -, -, pred5⟩ := e.mul_eq_and_eq
  have fix : ∀ m, ∀ x ∈ (fn256 e m).1, (fun i => (π m).1 (x i)) = x := fun m x hx => by
    rw [fn256, ← im] at hx
    obtain ⟨y, -, rfl⟩ := LatticeSystem.Sub.mem_mapEnd_one_iff.1 hx
    exact funext fun i => LinearMap.congr_fun (congrArg Subtype.val (idem m)) (y i)
  refine ⟨π, fun m S x hx => ⟨x, hx.1, fix m x hx.2⟩, fun m S => ?_, fun m S h y hy => ?_,
    fun m m' S ne h y hy => ?_, fun S x hx => ?_, pred5⟩
  · rw [fn256, ← im]
    exact LatticeSystem.Sub.mapEnd_le_mapEnd _ le_top
  · obtain ⟨x, hx, rfl⟩ := LatticeSystem.Sub.mem_mapEnd_one_iff.1 hy
    rwa [fix m x (h hx)]
  · obtain ⟨x, hx, rfl⟩ := LatticeSystem.Sub.mem_mapEnd_one_iff.1 hy
    rw [← fix m' x (h hx)]
    exact funext fun i => LinearMap.congr_fun (congrArg Subtype.val (neImpImp m m' ne)) (x i)
  · have : x = ∑ m ∈ iccSubTheorem e, fun i => (π m).1 (x i) := funext fun i => by
      have := LinearMap.congr_fun (congrArg Subtype.val sum) (x i)
      simpa [iccSubTheorem] using this.symm
    rw [this]
    exact Submodule.sum_mem _ fun m hm => (Finset.le_sup (f := fun m => S.mapEnd (π m)) hm :) ⟨x, hx, rfl⟩

variable {e}
theorem eq_iccSub_sup_eq (hS : RFiltration.Pred37 e.z e.z' S) : S = (iccSubTheorem e).sup fun m => S ⊓ fn256 e m := by
  obtain ⟨π, -, im, -, -, sum, pred5⟩ := and_of_exists e
  refine le_antisymm ((sum S).trans (Finset.sup_mono_fun fun m _ => le_inf ((pred5 S).1 hS m) (im m S))) ?_
  exact Finset.sup_le fun m _ => inf_le_left

section Sec124
variable (s : Finset ℤ) {A : ℤ → M.Sub Unit} (hA : ∀ m, A m ≤ fn256 e m)
include hA
theorem sup_eq_mem_bot (m : ℤ) : s.sup A ⊓ fn256 e m = if m ∈ s then A m else ⊥ := by
  obtain ⟨π, le, -, fix, neImpImp, -, -⟩ := and_of_exists e
  refine le_antisymm ((le m _).trans (mapEnd_sup_le _ s fun m' hm' => ?_)) ?_
  · rcases eq_or_ne m m' with rfl | ne
    · rw [ite_eq_left hm']
      exact fix m _ (hA m)
    · exact (neImpImp m m' _ ne (hA m')).trans bot_le
  · split_ifs with hm
    exacts [le_inf (Finset.le_sup hm) (hA m), bot_le]

theorem pred48 (m : ℤ) : RFiltration.Pred37 e.z e.z' (A m) := by
  obtain ⟨π, -, -, fix, neImpImp, -, pred5⟩ := and_of_exists e
  refine (pred5 _).2 fun m' => ?_
  rcases eq_or_ne m' m with rfl | ne
  exacts [fix _ _ (hA _), (neImpImp m' m _ ne (hA m)).trans bot_le]

theorem pred_sup2 : RFiltration.Pred37 e.z e.z' (s.sup A) :=
  e.opposite2.pred_sup3 s fun m _ => pred48 hA m

theorem sup_eq_sum_mem : val (s.sup A) = ∑ m ∈ s, val (A m) := by
  induction s using Finset.induction_on with
  | empty => exact ValLattice.val_bot
  | insert m s hm ih =>
    have h := ModularVal.modular (A m) (s.sup A)
    have h6 : A m ⊓ s.sup A = ⊥ := by
      have := sup_eq_mem_bot s hA m
      rw [ite_eq_right hm] at this
      rw [← le_bot_iff, inf_comm, ← this]
      exact inf_le_inf_left _ (hA m)
    rw [h6, ValLattice.val_bot, add_zero] at h
    rw [Finset.sup_insert, Finset.sum_insert hm, h, ih]
end Sec124

theorem iccSub_sup_eq_top (e : ProjLine.OppositePair M) : (iccSubTheorem e).sup (fn256 e) = ⊤ := by
  simpa using (eq_iccSub_sup_eq e.opposite2.pred_top3).symm

theorem eq_bot11 {m : ℤ} (hm : m ∉ iccSubTheorem e) : fn256 e m = ⊥ := by
  have := sup_eq_mem_bot (iccSubTheorem e) (fun _ => le_rfl : ∀ m, fn256 e m ≤ fn256 e m) m
  rwa [iccSub_sup_eq_top, top_inf_eq, ite_eq_right hm] at this

theorem eq_sum_mem_iccSub (hS : RFiltration.Pred37 e.z e.z' S) : val S = ∑ m ∈ iccSubTheorem e, val (S ⊓ fn256 e m) := by
  rw [← sup_eq_sum_mem _ fun m => inf_le_right, ← eq_iccSub_sup_eq hS]

theorem eq418 (hS : RFiltration.Pred37 e.z e.z' S) (hT : RFiltration.Pred37 e.z e.z' T)
    (h : ∀ m ∈ iccSubTheorem e, S ⊓ fn256 e m = T ⊓ fn256 e m) : S = T := by
  rw [eq_iccSub_sup_eq hS, eq_iccSub_sup_eq hT]
  exact Finset.sup_congr rfl h

def Pred41 (e : ProjLine.OppositePair M) (m : ℤ) : M.Sub Unit := ((iccSubTheorem e).erase m).sup (fn256 e)

theorem pred_eq_bot (e : ProjLine.OppositePair M) (m : ℤ) : fn256 e m ⊓ Pred41 e m = ⊥ := by
  rw [inf_comm, Pred41, sup_eq_mem_bot _ (fun _ => le_rfl), ite_eq_right (Finset.notMem_erase m _)]

theorem eq_pred (hS : RFiltration.Pred37 e.z e.z' S) (m : ℤ) : S = (S ⊓ fn256 e m) ⊔ (S ⊓ Pred41 e m) := by
  refine le_antisymm ((eq_iccSub_sup_eq hS).trans_le (Finset.sup_le fun m' hm' => ?_)) (sup_le inf_le_left inf_le_left)
  rcases eq_or_ne m' m with rfl | ne
  · exact le_sup_left
  · exact le_sup_of_le_right (inf_le_inf_left _ (Finset.le_sup (Finset.mem_erase.2 ⟨ne, hm'⟩)))

theorem pred93 {n n' : M.F} (h : RFiltration.Opposite n n') (hz : RFiltration.Pred64 n n' e.z) (hz' : RFiltration.Pred64 n n' e.z') (m : ℤ) :
    RFiltration.Pred37 n n' (fn256 e m) := (h.pred_and_pred4 (hz _) (hz' _)).2

theorem pred90 {n n' : M.F} (h : RFiltration.Opposite n n') (hz : RFiltration.Pred64 n n' e.z) (hz' : RFiltration.Pred64 n n' e.z') (m : ℤ) :
    RFiltration.Pred37 n n' (Pred41 e m) := h.pred_sup3 _ fun m' _ => pred93 h hz hz' m'

theorem inner__indic_eq_sum (hS : RFiltration.Pred37 e.z e.z' S) {x : M.F} (hx : RFiltration.Pred64 e.z e.z' x) :
    inner_ (RFiltration.indic S) x = ∑ m ∈ iccSubTheorem e, inner_ (RFiltration.indic (S ⊓ fn256 e m)) x := by
  simp only [RFiltration.inner__indic_eq_integral_step_sub_le]
  rw [← integral_finsetSum _ fun m _ => RFiltration.integrable_eq_gt_step_sub_le_zero2 _ x]
  congr 1
  ext a
  rw [eq_sum_mem_iccSub (e.opposite2.pred_and_pred4 hS (hx a)).2, eq_sum_mem_iccSub hS, Finset.sum_sub_distrib]
  simp only [inf_right_comm S]
  split_ifs <;> simp

theorem inner__indic_eq_inner_ {x y : M.F} (h : ∀ a, x.step a ⊓ S = y.step a ⊓ S) : inner_ (RFiltration.indic S) x = inner_ (RFiltration.indic S) y := by
  simp only [RFiltration.inner__indic_eq_integral_step_sub_le, inf_comm S, h]

end CoreLib.ModP
