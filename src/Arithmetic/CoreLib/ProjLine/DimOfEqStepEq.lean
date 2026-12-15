module

public import Arithmetic.CoreLib.ProjLine.SumMemIccSubEqOne

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace CoreLib
open MetricCone LatticeSystem LatticeSystem.Sub
namespace ProjLine.NSStruct6
variable {K : Type} [Field K] {M : FinSystem.{0} K} {ι κ : Type} [Fintype ι] [Fintype κ]

def fn256 (z z' : M.F) (m : ℤ) (S : M.Sub ι) : M.Sub ι :=
  ((S ⊓ boxProd fun _ => z.step m) ⊔ boxProd fun _ => z.step (m + 1)) ⊓ boxProd fun _ => z'.step (-m)
def eq53 (z z' : M.F) (S : M.Sub ι) : M.Sub ι := ⨆ m : ℤ, fn256 z z' m S

variable {z z' : M.F} {R : ℕ} {e : ℤ → M.toLatticeSystem.carrierEqAbsExistsMemMul_mem'}

theorem monotone15 : Monotone (eq53 z z' : M.Sub ι → M.Sub ι) := fun _ _ h =>
  iSup_mono fun _ => inf_le_inf_right _ (sup_le_sup_right (inf_le_inf_right _ h) _)

theorem le205 (m : ℤ) (S : M.Sub ι) : fn256 z z' m S ≤ eq53 z z' S := le_iSup (fun m => fn256 z z' m S) m

theorem boxProd_unit_eq_gt_eq (U : M.Sub Unit) : (boxProd fun _ : Unit => U) = U :=
  Sub.ext fun x => (mem_boxProd_one_iff_eq_gt_mem _ x).trans ⟨fun h => h (), fun h _ => h⟩

theorem one_eq_one4 {f g k : M.toLatticeSystem.carrierEqAbsExistsMemMul_mem'} (h : f * g = k) (w : M.W) : f.1 (g.1 w) = k.1 w :=
  LinearMap.congr_fun (congrArg Subtype.val h) w

theorem one_eq_one_sub (m : ℤ) (w : M.W) : (fn237 e m).1 w = (e m).1 w - (e (m + 1)).1 w := rfl

namespace Struct45
variable (c : Struct45 z z' R e)
include c

theorem mem_one_iff_eq_gt_mem {m : ℤ} {x : ι → M.W} : x ∈ (boxProd fun _ : ι => z.step m).1 ↔ ∀ i, (e m).1 (x i) = x i := by
  simp only [mem_boxProd_one_iff_eq_gt_mem, ← c.aux23, mem_top_sub_mapEnd (c.idem m), forall_const]

theorem mem_boxProd_eq_gt {m : ℤ} {x : ι → M.W} :
    x ∈ (boxProd fun _ : ι => z.step (m + 1)).1 ↔ ∀ i, (e (m + 1)).1 (x i) = x i := by
  rw [← c.mem_one_iff_eq_gt_mem, Int.cast_add, Int.cast_one]

theorem mem_boxProd_eq_gt_step_sub_one {m : ℤ} {x : ι → M.W} : x ∈ (boxProd fun _ : ι => z'.step (-m)).1 ↔ ∀ i, (e (m + 1)).1 (x i) = 0 := by
  simp only [mem_boxProd_one_iff_eq_gt_mem, ← c.mapEnd_one_sub_add, mem_top_sub_mapEnd (c.one_sub_mul_one _), forall_const]
  exact forall_congr' fun i => sub_eq_self

omit [Fintype ι] in
theorem sum_mem_icc_sub (x : ι → M.W) : ∑ m ∈ Finset.Icc (-(R : ℤ)) R, (fun i => (fn237 e m).1 (x i)) = x := by
  funext i
  have h := LinearMap.congr_fun (congrArg Subtype.val c.sum_mem_icc_sub_eq_one) (x i)
  rw [AddSubmonoidClass.coe_finsetSum, LinearMap.sum_apply] at h
  rw [Finset.sum_apply]
  exact h

theorem eq79 (m : ℤ) (S : M.Sub ι) : fn256 z z' m S = (S ⊓ boxProd fun _ => z.step m).mapEnd (fn237 e m) := by
  refine le_antisymm ?_ (mapEnd_le_iff_mem.2 fun s hs => ⟨mem_one_iff_exists_mem_one_exists.2 ⟨s, hs, fun i => -(e (m + 1)).1 (s i), ?_, ?_⟩, ?_⟩)
  · rintro x ⟨hx, hx'⟩
    obtain ⟨s, hs, t, ht, rfl⟩ := mem_one_iff_exists_mem_one_exists.1 hx
    refine ⟨s, hs, funext fun i => ?_⟩
    have := c.mem_boxProd_eq_gt_step_sub_one.1 hx' i
    rw [Pi.add_apply, map_add, c.mem_boxProd_eq_gt.1 ht i] at this
    change (fn237 e m).1 (s i) = s i + t i
    rw [one_eq_one_sub, c.mem_one_iff_eq_gt_mem.1 hs.2 i, sub_eq_add_neg, eq_neg_of_add_eq_zero_right this]
  · exact c.mem_boxProd_eq_gt.2 fun i => by rw [map_neg, one_eq_one4 (c.idem _)]
  · funext i
    rw [Pi.add_apply, one_eq_one_sub, c.mem_one_iff_eq_gt_mem.1 hs.2 i, sub_eq_add_neg]
  · exact c.mem_boxProd_eq_gt_step_sub_one.2 fun i => one_eq_one4 (c.mul_eq_zero17 (by omega)) _

theorem mem_one_iff_exists_mem_one_eq {m : ℤ} {S : M.Sub ι} {x : ι → M.W} : x ∈ (fn256 z z' m S).1 ↔
    ∃ s ∈ S.1, (∀ i, (e m).1 (s i) = s i) ∧ (fun i => (fn237 e m).1 (s i)) = x := by
  rw [c.eq79, mem_mapEnd_one_iff]
  simp only [mem_one_iff_mem_one_and_mem, c.mem_one_iff_eq_gt_mem, and_assoc]

theorem mem_eq_mem {S : M.Sub ι} {x : ι → M.W} :
    x ∈ (eq53 z z' S).1 ↔ ∀ m, (fun i => (fn237 e m).1 (x i)) ∈ (fn256 z z' m S).1 := by
  refine ⟨fun hx m => ?_, fun hx => ?_⟩
  · have le : eq53 z z' S ≤ (fn256 z z' m S).oneComapCompLeft (fn237 e m) := iSup_le fun l y hy => by
      obtain ⟨s, -, -, rfl⟩ := c.mem_one_iff_exists_mem_one_eq.1 hy
      rw [mem_oneComap_one_iff]
      rcases eq_or_ne m l with rfl | hl
      · simpa only [one_eq_one4 (c.mul_eq14 m)] using hy
      · exact Set.mem_of_eq_of_mem (funext fun i => one_eq_one4 (c.mul_eq_zero15 hl) _) (Submodule.zero_mem _)
    exact le hx
  · rw [← c.sum_mem_icc_sub x]
    exact Submodule.sum_mem _ fun m _ => le205 m S (hx m)

theorem eq364 (m : ℤ) (S : M.Sub ι) : fn256 z z' m (eq53 z z' S) = fn256 z z' m S := by
  refine le_antisymm (fun x hx => ?_) fun x hx => ?_
  · obtain ⟨s, hs, -, rfl⟩ := c.mem_one_iff_exists_mem_one_eq.1 hx
    exact c.mem_eq_mem.1 hs m
  · obtain ⟨s, -, -, rfl⟩ := c.mem_one_iff_exists_mem_one_eq.1 hx
    exact c.mem_one_iff_exists_mem_one_eq.2 ⟨_, le205 m S hx, fun i => one_eq_one4 (c.mul_eq12 le_rfl) _,
      funext fun i => one_eq_one4 (c.mul_eq14 m) _⟩

theorem dimOf_eq_dimOf_dimOf (m : ℤ) (S : M.Sub ι) : FinSystem.dimOf (M := M) (S ⊓ boxProd fun _ => z.step m) =
    FinSystem.dimOf (fn256 z z' m S) + FinSystem.dimOf (M := M) (S ⊓ boxProd fun _ => z.step (m + 1 : ℤ)) := by
  rw [FinSystem.dimOf_eq_dimOf_mapEnd_sub_add_dimOf (fn237 e m), c.eq79]
  congr 2
  refine Sub.ext fun x => ?_
  simp only [mem_one_iff_mem_one_and_mem, mem_oneComap_one_iff, mem_bot_sub_one_iff_eq_zero, c.mem_one_iff_eq_gt_mem, funext_iff, Pi.zero_apply, one_eq_one_sub, sub_eq_zero, and_assoc]
  refine and_congr_right fun _ => ⟨fun hx i => (hx.2 i).symm.trans (hx.1 i), fun hx => ?_⟩
  have fix : ∀ i, (e m).1 (x i) = x i := fun i => by rw [← hx i, one_eq_one4 (c.mul_eq10 (by omega))]
  exact ⟨fix, fun i => (fix i).trans (hx i).symm⟩

theorem dimOf_eq_boxProd_eq (m : ℤ) (S : M.Sub ι) :
    FinSystem.dimOf (M := M) (eq53 z z' S ⊓ boxProd fun _ => z.step m) = FinSystem.dimOf (M := M) (S ⊓ boxProd fun _ => z.step m) := by
  have high : ∀ l : ℤ, R < l →
      FinSystem.dimOf (M := M) (eq53 z z' S ⊓ boxProd fun _ => z.step l) = FinSystem.dimOf (M := M) (S ⊓ boxProd fun _ => z.step l) :=
    fun l hl => by rw [step_eq_bot c.int hl, boxProd_eq_gt_bot_sub_unit_eq, inf_bot_eq, inf_bot_eq]
  rcases le_or_gt m (R + 1) with hm | hm
  · induction m, hm using Int.leInductionDown with
    | base => exact high _ (by omega)
    | pred m _ ih => rw [c.dimOf_eq_dimOf_dimOf, c.dimOf_eq_dimOf_dimOf (m - 1) S, c.eq364, sub_add_cancel, ih]
  · exact high m (by omega)

theorem dimOfEqDimOf (S : M.Sub ι) : FinSystem.dimOf (eq53 z z' S) = FinSystem.dimOf S := by
  have := c.dimOf_eq_boxProd_eq (-R) S
  rwa [step_eq_top2 c.int le_rfl, boxProd_eq_gt_top, inf_top_eq, inf_top_eq] at this

theorem top_eq : eq53 z z' (⊤ : M.Sub ι) = ⊤ := FinSystem.eq282 le_top (c.dimOfEqDimOf ⊤).ge

theorem bot_eq_bot : eq53 z z' (⊥ : M.Sub ι) = ⊥ := (FinSystem.eq282 bot_le (c.dimOfEqDimOf ⊥).le).symm

theorem map_le_map3 (t : Matrix κ ι K) (A : M.Sub ι) : (eq53 z z' A).map t ≤ eq53 z z' (A.map t) := by
  rintro _ ⟨x, hx, rfl⟩
  refine c.mem_eq_mem.2 fun m => ?_
  obtain ⟨s, hs, fix, eq⟩ := c.mem_one_iff_exists_mem_one_eq.1 (c.mem_eq_mem.1 hx m)
  refine c.mem_one_iff_exists_mem_one_eq.2 ⟨_, ⟨s, hs, rfl⟩, fun k => ?_, ?_⟩
  · rw [← congrFun (actOn_eq_gt_eq (e m).1 t s) k, funext fix]
  · rw [← actOn_eq_gt_eq, ← actOn_eq_gt_eq, eq]

theorem pullback_le_pullback2 (t : Matrix κ ι K) (B : M.Sub κ) : eq53 z z' (B.pullback t) ≤ (eq53 z z' B).pullback t :=
  map_le_iff_le_pullback.1 ((c.map_le_map3 t _).trans (monotone15 (map_le_iff_le_pullback.2 le_rfl)))

theorem oplus_eq_oplus3 (m : ℤ) (A : M.Sub ι) (B : M.Sub κ) :
    fn256 z z' m (A.oplus B) = (fn256 z z' m A).oplus (fn256 z z' m B) := by
  refine Sub.ext fun x => ?_
  simp only [mem_oplus_one_iff_eq_gt_inl, c.mem_one_iff_exists_mem_one_eq]
  constructor
  · rintro ⟨s, hs, fix, rfl⟩
    exact ⟨⟨_, hs.1, fun i => fix _, rfl⟩, _, hs.2, fun i => fix _, rfl⟩
  · rintro ⟨⟨s, hs, fix, eq⟩, t, ht, fix', eq'⟩
    refine ⟨Sum.elim s t, ⟨hs, ht⟩, Sum.rec fix fix', funext (Sum.rec (congrFun eq) (congrFun eq'))⟩

theorem field86 (A : M.Sub ι) (B : M.Sub κ) : eq53 z z' (A.oplus B) = (eq53 z z' A).oplus (eq53 z z' B) :=
  Sub.ext fun x => by simp only [mem_oplus_one_iff_eq_gt_inl, c.mem_eq_mem, c.oplus_eq_oplus3, forall_and]

theorem pred86 (S : M.Sub Unit) : RFiltration.Pred37 z z' (eq53 z z' S) :=
  (c.pred_iff2 _).2 fun m => mapEnd_le_iff_mem.2 fun _ hx => le205 m S (c.mem_eq_mem.1 hx m)

theorem eq433 {S : M.Sub Unit} (h : RFiltration.Pred37 z z' S) : eq53 z z' S = S := by
  refine FinSystem.eq282 (iSup_le fun m => ?_) (c.dimOfEqDimOf S).ge
  rw [c.eq79]
  exact (mapEnd_le_mapEnd _ inf_le_left).trans ((c.pred_iff2 S).1 h m)

theorem dimOf_eq_step_eq (S : M.Sub Unit) (b : ℝ) :
    FinSystem.dimOf (M := M) (eq53 z z' S ⊓ z.step b) = FinSystem.dimOf (M := M) (S ⊓ z.step b) := by
  simpa only [boxProd_unit_eq_gt_eq, ← c.int.1 b] using c.dimOf_eq_boxProd_eq ⌈b⌉ S
end Struct45

end ProjLine.NSStruct6
end CoreLib
