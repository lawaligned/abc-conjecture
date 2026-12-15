module

public import Arithmetic.CoreLib.ProjLine.EqSwapUnit
public import Arithmetic.CoreLib.ModularVal.SpreadEqAddSub

@[expose] public section

open Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace CoreLib
open MetricCone Convexity LatticeSystem LatticeSystem.Sub
namespace ProjLine.NSDimOfEq
variable {K : Type} [Field K] {M : FinSystem.{0} K}

def Struct9 (p : M.W →ₗ[K] M.W) (c c' : OppositePair M) : Prop :=
  (∀ m, ∀ w ∈ (eqGt4 c.z m).oneComapEqGt, p w ∈ (eqGt4 c'.z m).oneComapEqGt) ∧ ∀ m, ∀ w ∈ (eqGt4 c.z' m).oneComapEqGt, p w ∈ (eqGt4 c'.z' m).oneComapEqGt

theorem Struct9.swap {p : M.W →ₗ[K] M.W} {c c' : OppositePair M} (h : Struct9 p c c') : Struct9 p (swap c) (swap c') := h.symm

section Projection
variable {p : M.W →ₗ[K] M.W} {B : M.Sub Unit} (ker : ∀ w, w ∈ B.oneComapEqGt ↔ p w = 0) (Pred41 : ∀ w, w - p w ∈ B.oneComapEqGt)
  {c c' : OppositePair M} (h : Struct9 p c c') (h' : Struct9 p c' c')

include ker h' in
private theorem unit_eq : c'.eq50 Unit B = B := by
  refine FinSystem.eq282 ?_ (c'.dimOf_eq_dimOf5 _ B).ge
  rw [unit_eq_iSup_eqGt]
  refine iSup_le fun m => le229 fun w hw => (ker w).2 (eq_zero90 (m := m) ?_ (h'.2 _ w hw.2))
  obtain ⟨b, hb, ht⟩ := mem_oneComap_iff_exists.1 hw.1
  simpa only [map_sub, (ker b).1 hb.1, sub_zero] using h'.1 _ _ ht

include ker Pred41 h h' in
private theorem unit_le_unit2 {V : M.Sub Unit} (hV : B ≤ V) : c.eq50 Unit V ≤ c'.eq50 Unit V := by
  rw [unit_eq_iSup_eqGt c]
  refine iSup_le fun m => le229 fun w hw => ?_
  obtain ⟨v, fn94, ht⟩ := mem_oneComap_iff_exists.1 hw.1
  rw [← sub_add_cancel w (p w)]
  refine Submodule.add_mem _ (oneComap_le_oneComap ((unit_eq ker h').ge.trans (c'.monotone24 _ hV)) (Pred41 w)) ?_
  rw [unit_eq_iSup_eqGt]
  refine oneComap_le_oneComap (le_iSup (fun m => ((V ⊓ eqGt4 c'.z m) ⊔ eqGt4 c'.z (m + 1)) ⊓ eqGt4 c'.z' (-m)) m) (mem_oneComap_iff_mem_oneComap_and_mem.2
    ⟨mem_oneComap_iff_exists.2 ⟨p v, mem_oneComap_iff_mem_oneComap_and_mem.2 ⟨?_, h.1 _ v fn94.2⟩, map_sub p w v ▸ h.1 _ _ ht⟩, h.2 _ w hw.2⟩)
  rw [← sub_sub_cancel v (p v)]
  exact Submodule.sub_mem _ fn94.1 (oneComap_le_oneComap hV (Pred41 v))

variable {n : ℕ} {N : ℤ}

include ker h h' in
private theorem lead_le_lead2 {E : M.Sub (Fin n)} (hE : E ≤ window (eqGt4 c.z) n N) (h6 : E ≤ window (eqGt4 c'.z) n N) :
    lead c n N E ≤ lead c' n N E ⊔ B := le229 fun w hw => by
  obtain ⟨x, hx, rfl⟩ := (mem_lead_oneComap_iff hE).1 hw
  refine mem_oneComap_iff_exists.2 ⟨_, (mem_lead_oneComap_iff h6).2 ⟨x, hx, rfl⟩, ?_⟩
  rw [sumFinPrOf, sumFinPrOf, ← Finset.sum_sub_distrib]
  refine Submodule.sum_mem _ fun i _ => (ker _).2 (eq_zero90 (c := c') (m := N - i) ?_ ?_)
  · rw [← sub_sub_sub_cancel_left _ _ (x i), map_sub]
    exact Submodule.sub_mem _ (h'.1 _ _ (sub_prOf_mem_eqGt_add_one_oneComap (aux384.1 (h6 hx) i)))
      (h.1 _ _ (sub_prOf_mem_eqGt_add_one_oneComap (aux384.1 (hE hx) i)))
  · rw [map_sub]
    exact Submodule.sub_mem _ (h.2 _ _ (prOf_mem_eqGt_sub c _ _)) (h'.2 _ _ (prOf_mem_eqGt_sub c' _ _))

include Pred41 h in
private theorem dimOf_eq_eqGt_eqGt_sub_dimOf (m : ℤ) :
    FinSystem.dimOf (M := M) (eqGt4 c.z (m + 1) ⊓ eqGt4 c'.z m) - FinSystem.dimOf (M := M) (eqGt4 c.z (m + 1) ⊓ eqGt4 c'.z (m + 1)) ≤
      FinSystem.dimOf (M := M) (eqGt4 c'.z m ⊓ B) - FinSystem.dimOf (M := M) (eqGt4 c'.z (m + 1) ⊓ B) := by
  have anti : eqGt4 c'.z (m + 1) ≤ eqGt4 c'.z m := antitone_eqGt _ (by omega)
  have h₁ : eqGt4 c.z (m + 1) ⊓ eqGt4 c'.z m ≤ eqGt4 c.z (m + 1) ⊓ (eqGt4 c'.z (m + 1) ⊔ eqGt4 c'.z m ⊓ B) :=
    le_inf inf_le_left (le229 fun w hw => mem_oneComap_iff_exists.2 ⟨p w, h.1 _ w hw.1,
      mem_oneComap_iff_mem_oneComap_and_mem.2 ⟨Submodule.sub_mem _ hw.2 (oneComap_le_oneComap anti (h.1 _ w hw.1)), Pred41 w⟩⟩)
  have h₂ := ModularVal.sub_le_sub4 (L := M.Sub Unit) (eqGt4 c.z (m + 1))
    (le_sup_left : eqGt4 c'.z (m + 1) ≤ eqGt4 c'.z (m + 1) ⊔ eqGt4 c'.z m ⊓ B)
  have h₃ := FinSystem.dimOf_add_dimOf_eq_dimOf_add_dimOf (eqGt4 c'.z (m + 1)) (eqGt4 c'.z m ⊓ B)
  rw [← inf_assoc, inf_eq_left.2 anti] at h₃
  simp only [FinSystem.eq_dimOf] at h₂
  linarith [FinSystem.dimOf_le_dimOf2 h₁]

include Pred41 h in
private theorem dimOf_eq_window_eq : FinSystem.dimOf (M := M) (window (fun m => eqGt4 c.z m ⊓ eqGt4 c'.z m) n N ⊓ window (eqGt4 c.z) n (N + 1)) -
    FinSystem.dimOf (window (fun m => eqGt4 c.z m ⊓ eqGt4 c'.z m) n (N + 1)) ≤ FinSystem.dimOf B := by
  let F : ℕ → ℝ := fun i => FinSystem.dimOf (M := M) (eqGt4 c'.z (N + 1 - i) ⊓ B)
  have x2 : ∑ i : Fin n, (F (i + 1) - F i) ≤ FinSystem.dimOf B := by
    rw [Fin.sum_univ_eq_sum_range (fun i => F (i + 1) - F i), Finset.sum_range_sub]
    linarith [FinSystem.zero_le_dimOf (M := M) (eqGt4 c'.z (N + 1 - (0 : ℕ)) ⊓ B),
      FinSystem.dimOf_le_dimOf2 (inf_le_right : eqGt4 c'.z (N + 1 - n) ⊓ B ≤ B)]
  refine le_trans ?_ x2
  rw [window, window, window, boxProd_eq_boxProd_eq, dimOf_boxProd_eq_sum_dimOf, dimOf_boxProd_eq_sum_dimOf, ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  have anti : eqGt4 c.z (N - i + 1) ≤ eqGt4 c.z (N - i) := antitone_eqGt _ (by omega)
  simp only [F, Nat.cast_succ, add_sub_add_right_eq_sub]
  simp only [add_sub_right_comm]
  rw [inf_right_comm, inf_eq_right.2 anti]
  exact dimOf_eq_eqGt_eqGt_sub_dimOf Pred41 h _

variable {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) (𝔟 : SatIsSaturatedNamespace M)

include hg Pred41 h in
private theorem sub_add2 (h₀ : (c.R : ℤ) ≤ N) (h₁ : N - n ≤ -c.R) (h₁' : N - n ≤ -c'.R) :
    𝔟.fn262 - FinSystem.dimOf (lead c (n + 1) N (eq19 𝔟 (fun m => eqGt4 c.z m ⊓ eqGt4 c'.z m) g (n + 1) N)) ≤ FinSystem.dimOf B := by
  have full := dimOf_add_one_sub 𝔟 (fun m => eqGt4 c.z m ⊓ eqGt4 c'.z m) hg (N := N) (n := n)
    (by rw [eqGt_eq_bot2 c.int (by omega), bot_inf_eq]) (by rw [eqGt_eq_top c.int h₁, eqGt_eq_top c'.int h₁', inf_idem])
  have le : window (fun m => eqGt4 c.z m ⊓ eqGt4 c'.z m) (n + 1) (N + 1) ≤
      window (fun m => eqGt4 c.z m ⊓ eqGt4 c'.z m) (n + 1) N ⊓ window (eqGt4 c.z) (n + 1) (N + 1) :=
    le_inf (window_add_one_le ((antitone_eqGt _).inf (antitone_eqGt _)) _ _) (window_le_window3 fun _ => inf_le_left)
  have subLe := ModularVal.sub_le_sub4 (L := M.Sub (Fin (n + 1))) (𝔟.fn125 g (n + 1)) le
  rw [dimOf_lead_eq_dimOf ((le_window2 _ _).trans (window_le_window3 fun _ => inf_le_left)), eq19, inf_assoc]
  simp only [FinSystem.eq_dimOf, eq19] at subLe full
  linarith [dimOf_eq_window_eq (n := n + 1) (N := N) Pred41 h]

include hg ker Pred41 h h' in
private theorem rel_le_mul_dimOf : ModularVal.rel (𝔟.fn275 g c) (𝔟.fn275 g c') ≤ 2 * FinSystem.dimOf B := by
  obtain ⟨N, n, h₀, h₀', h₁, h₁'⟩ : ∃ (N : ℤ) (n : ℕ), c.R ≤ N ∧ c'.R ≤ N ∧ N - n ≤ -c.R ∧ N - n ≤ -c'.R :=
    ⟨c.R + c'.R, 2 * (c.R + c'.R), by omega⟩
  set E := eq19 𝔟 (fun m => eqGt4 c.z m ⊓ eqGt4 c'.z m) g (n + 1) N
  have hE : E ≤ eq19 𝔟 (eqGt4 c.z) g (n + 1) N := inf_le_inf_left _ (window_le_window3 fun _ => inf_le_left)
  have h6 : E ≤ eq19 𝔟 (eqGt4 c'.z) g (n + 1) N := inf_le_inf_left _ (window_le_window3 fun _ => inf_le_right)
  have hS : lead c (n + 1) N E ≤ fn108 𝔟 g c := (lead_le_lead hE).trans (lead_eqGt_eq 𝔟 hg h₀ (by omega)).le
  have hS' : lead c (n + 1) N E ≤ fn108 𝔟 g c' ⊔ B :=
    (lead_le_lead2 ker h h' (hE.trans (le_window2 _ _)) (h6.trans (le_window2 _ _))).trans
      (sup_le_sup_right ((lead_le_lead h6).trans (lead_eqGt_eq 𝔟 hg h₀' (by omega)).le) _)
  have first : ModularVal.rel (𝔟.fn275 g c) ((swap c).eq50 Unit (lead c (n + 1) N E)) ≤ FinSystem.dimOf B := by
    rw [ModularVal.rel, eq_swap_unit, inf_eq_right.2 ((swap c).monotone24 _ hS), FinSystem.eq_dimOf, FinSystem.eq_dimOf,
      OppositePair.dimOf_eq_dimOf5, OppositePair.dimOf_eq_dimOf5, dimOf_eq2 𝔟 hg]
    exact sub_add2 Pred41 h hg 𝔟 h₀ h₁ h₁'
  have second : ModularVal.rel ((swap c).eq50 Unit (lead c (n + 1) N E)) (𝔟.fn275 g c') ≤ FinSystem.dimOf B := by
    refine (ModularVal.rel_le_rel7 (((swap c).monotone24 _ hS').trans
      (unit_le_unit2 ker Pred41 h.swap h'.swap le_sup_right)) _).trans ?_
    rw [ModularVal.rel, eq_swap_unit, inf_eq_right.2 ((swap c').monotone24 _ le_sup_left), FinSystem.eq_dimOf,
      FinSystem.eq_dimOf, OppositePair.dimOf_eq_dimOf5, OppositePair.dimOf_eq_dimOf5]
    linarith [FinSystem.dimOf_add_dimOf_eq_dimOf_add_dimOf (fn108 𝔟 g c') B, FinSystem.zero_le_dimOf (M := M) (fn108 𝔟 g c' ⊓ B)]
  linarith [ModularVal.rel_le_rel_add_rel (𝔟.fn275 g c) ((swap c).eq50 Unit (lead c (n + 1) N E)) (𝔟.fn275 g c')]
end Projection

theorem spread_le_mul_dimOf {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) (𝔟 : SatIsSaturatedNamespace M) (c c' : OppositePair M)
    {A B : M.Sub Unit} (hAB : IsCompl A B)
    (hs : ∀ a, ∀ S ∈ [c.z.step a, c.z'.step a, c'.z.step a, c'.z'.step a], S = (S ⊓ A) ⊔ (S ⊓ B))
    (he : ∀ a, c.z.step a ⊓ A = c'.z.step a ⊓ A ∧ c.z'.step a ⊓ A = c'.z'.step a ⊓ A) :
    ModularVal.spread (𝔟.fn275 g c) (𝔟.fn275 g c') ≤ 4 * FinSystem.dimOf B := by
  have compl : IsCompl A.oneComapEqGt B.oneComapEqGt :=
    ⟨Submodule.disjoint_def.2 fun w ha hb => mem_bot_sub_unit_oneComap_iff_eq.1 (oneComap_le_oneComap hAB.inf_eq_bot.le (mem_oneComap_iff_mem_oneComap_and_mem.2 ⟨ha, hb⟩)),
      codisjoint_iff_le_sup.2 fun w _ => Submodule.mem_sup.2 (mem_oneComap_iff_exists_mem_oneComap_exists.1 (oneComap_le_oneComap hAB.sup_eq_top.ge trivial))⟩
  let p := A.oneComapEqGt.projection B.oneComapEqGt compl
  have ker : ∀ w, w ∈ B.oneComapEqGt ↔ p w = 0 := fun w => (Submodule.projection_apply_eq_zero_iff compl).symm
  have Pred41 : ∀ w, w - p w ∈ B.oneComapEqGt := Submodule.sub_projection_mem compl
  have carry : ∀ {S S' : M.Sub Unit}, S = (S ⊓ A) ⊔ (S ⊓ B) → S ⊓ A = S' ⊓ A → ∀ w ∈ S.oneComapEqGt, p w ∈ S'.oneComapEqGt := by
    intro S S' split e w hw
    rw [split] at hw
    obtain ⟨a, ha, b, hb, rfl⟩ := mem_oneComap_iff_exists_mem_oneComap_exists.1 hw
    rw [map_add, (ker b).1 hb.2, add_zero, Submodule.projection_apply_left compl ⟨a, ha.2⟩]
    exact (oneComap_le_oneComap e.le ha).1
  have h₁ : Struct9 p c c' :=
    ⟨fun m => carry (hs m _ (by simp [eqGt4])) (he m).1, fun m => carry (hs m _ (by simp [eqGt4])) (he m).2⟩
  have h₂ : Struct9 p c' c :=
    ⟨fun m => carry (hs m _ (by simp [eqGt4])) (he m).1.symm, fun m => carry (hs m _ (by simp [eqGt4])) (he m).2.symm⟩
  have h₃ : Struct9 p c c := ⟨fun m => carry (hs m _ (by simp [eqGt4])) rfl, fun m => carry (hs m _ (by simp [eqGt4])) rfl⟩
  have h₄ : Struct9 p c' c' := ⟨fun m => carry (hs m _ (by simp [eqGt4])) rfl, fun m => carry (hs m _ (by simp [eqGt4])) rfl⟩
  rw [ModularVal.spread_eq_rel_add]
  linarith [rel_le_mul_dimOf ker Pred41 h₁ h₄ hg 𝔟, rel_le_mul_dimOf ker Pred41 h₂ h₃ hg 𝔟]

end ProjLine.NSDimOfEq
end CoreLib
