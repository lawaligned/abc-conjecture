module

public import Arithmetic.CoreLib.Networks.ElimAbbrevDefOne

@[expose] public section

open Finset
noncomputable section
namespace CoreLib.Networks.NSEq12
variable {V X I P : Type} [Fintype V] [DecidableEq V] [Fintype X] [Fintype I] [DecidableEq I]
variable (T : (V → X) → ℚ) (u : V) (c : X → I)

section Sec150
variable (F : ImpZeroImp P) (y : V → P) (q p : P)

theorem defSum_le_defSum_someOne : F.val (defSumLogStruct T y) ≤ F.val (defSumLogStruct (someOneEq T u c) (elimAbbrevDefOne (y u) y)) := by
  have hy : elimAbbrevDefOne (y u) y = y ∘ fun o : Option V => o.getD u := by
    ext (_ | v) <;> rfl
  rw [hy]
  exact F.defSum_le_defSum_comp (X := fun _ => X × I) (fun o : Option V => o.getD u) _ _ (fun _ _ => 1)
    (fun _ a => (a, c a)) (fun z => by simp [someOneEq]) y

theorem oneOne_oneOne : F.val (defSumLogStruct (one_one2 T u c) (defOneOneImp q p y)) ≤ F.val (defSumLogStruct (one_one2 T u c) (defOneOneImp p q y)) := by
  let h : Option (Option V) → Option (Option V) := fun o => o.elim (some none) fun o' => o'.elim none (some ∘ some)
  have hy : defOneOneImp p q y = defOneOneImp q p y ∘ h := by
    ext (_ | _ | v) <;> rfl
  rw [hy]
  exact F.defSum_le_defSum_comp (X := fun _ => X × I) h _ _ (fun _ _ => 1) (fun _ a => a)
    (fun z => by rw [prod_const_one, one_mul]; exact if_congr and_comm rfl rfl) _

theorem defSum_oneOne_defOne_le :
    F.val (defSumLogStruct (one_one2 T u c) (defOneOneImp (y u) p y)) ≤ F.val (defSumLogStruct (someOneEq T u c) (elimAbbrevDefOne p y)) := by
  have hy : defOneOneImp (y u) p y = elimAbbrevDefOne p y ∘ fun o => o.getD (some u) := by
    ext (_ | _ | v) <;> rfl
  rw [hy, ← F.push']
  refine F.eq52 (ExistsImpEq.aux36 (fun o a => if o = some u ∧ c (a (some (some u))).1 ≠ (a none).2 then 0 else 1)
    (fun o a => a (some o)) fun z => ?_) _
  rw [prod_eq_single (some u) (fun v _ fn94 => by simp [fn94]) (by simp)]
  simp only [push, one_one2, someOneEq, Option.getD_some, Option.getD_none, true_and, ne_eq, ite_not]
  split_ifs <;> simp_all

theorem defSum_oneOne_defOne_le_defSum_someOne :
    F.val (defSumLogStruct (one_one2 T u c) (defOneOneImp p p y)) ≤ F.val (defSumLogStruct (someOneEq T u c) (elimAbbrevDefOne p y)) := by
  have hy : defOneOneImp p p y = elimAbbrevDefOne p y ∘ fun o => o.getD none := by
    ext (_ | _ | v) <;> rfl
  rw [hy, ← F.push']
  refine F.eq52 (ExistsImpEq.aux36 (fun o a => if o = none ∧ (a (some none)).2 ≠ (a none).2 then 0 else 1)
    (fun o a => a (some o)) fun z => ?_) _
  rw [prod_eq_single none (fun v _ fn94 => by simp [fn94]) (by simp)]
  simp only [push, one_one2, someOneEq, Option.getD_some, Option.getD_none, true_and, ne_eq, ite_not]
  by_cases h : c (z (some u) (some (some u))).1 = (z none (some none)).2
  · simp [h]
  · simp [h]
end Sec150

variable (F : Flat)

theorem convexOn_univ_eq_gt {W : Type} {Y : Option W → Type} [Fintype W] [DecidableEq W] [∀ o, Fintype (Y o)]
    (S : (∀ o, Y o) → ℚ) (y : W → Plane) : ConvexOn ℝ Set.univ fun q => F.val (defSumLogStruct S (elimAbbrevDefOne q y)) := by
  refine ⟨convex_univ, fun q _ q' _ a b ha hb hab => ?_⟩
  have : elimAbbrevDefOne (a • q + b • q') y = a • elimAbbrevDefOne q y + b • elimAbbrevDefOne q' y := by
    funext o
    rcases o with _ | v
    · rfl
    · exact (Convex.combo_self hab (y v)).symm
  simp only [this]
  exact (F.plane_eq_gt_defSum S).2 trivial trivial ha hb hab

theorem le202 {y : V → Plane} {a b : Plane} (ha : a ∈ segment ℝ (y u) b) :
    F.val (defSumLogStruct (one_one2 T u c) (defOneOneImp a b y)) ≤ F.val (defSumLogStruct (someOneEq T u c) (elimAbbrevDefOne b y)) :=
  ((convexOn_univ_eq_gt F (one_one2 T u c) (elimAbbrevDefOne b y)).le_on_segment trivial trivial ha).trans
    (max_le (defSum_oneOne_defOne_le T u c F.toImpZeroImp y b) (defSum_oneOne_defOne_le_defSum_someOne T u c F.toImpZeroImp y b))

end CoreLib.Networks.NSEq12
