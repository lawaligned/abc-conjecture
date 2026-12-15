module

public import Arithmetic.CoreLib.Networks.EqLeftRight
public import Arithmetic.CoreLib.Networks.RelEqRel

@[expose] public section

open Finset (univ mem_univ)
open scoped NNReal ENNReal
noncomputable section
namespace CoreLib.Networks.NSAux4
open LatticeSystem.Sub

variable {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ]

section field147
variable {M : LatticeSystemStrictFintypeSubRel.{0} ℚ} {A B : M.toLatticeSystem.Sub Unit} (W : Zero3 M A B) (hBA : B ≤ A)
include hBA

theorem dimOf_read_eq_rel {S : M.toLatticeSystem.Sub μ} (hB : pow μ B ≤ S) (hA : S ≤ pow μ A) :
    FinSystem.dimOf (W.read μ S) = (M.rel S (pow μ B)).toReal := by
  rw [FinSystem.dimOf, ← W.fintypeReadPowEqBot, W.field131 μ S _ hB hA le_rfl (pow_le_pow6 hBA)]

theorem read_along_pow_eq (v : μ → ℚ) {U : M.toLatticeSystem.Sub Unit} (hU : U ≤ A) :
    W.read μ (along v U ⊔ pow μ B) = along v (W.read Unit (U ⊔ B)) := by
  have h := W.fintypeMatrixSubPowLe (fun i (_ : Unit) => v i) (U ⊔ B) ((pow_unit_eq2 B).le.trans le_sup_right)
    ((sup_le hU hBA).trans (pow_unit_eq2 A).ge)
  have e : along v (U ⊔ B) ⊔ pow μ B = along v U ⊔ pow μ B := by
    rw [along_eq_along, sup_assoc, sup_eq_right.2 (along_le_pow v B)]
  exact (congrArg _ e.symm).trans h

theorem read_pow_eq_gt (q : Matrix μ ι ℚ) {U : ι → M.toLatticeSystem.Sub Unit} (hU : ∀ i, U i ≤ A) :
    W.read μ (fn86 q U ⊔ pow μ B) = fn86 q fun i => W.read Unit (U i ⊔ B) := by
  classical
  have hle : ∀ i, along (fun m => q m i) (U i) ≤ pow μ A := fun i => (along_le_pow _ _).trans (pow_le_pow6 (hU i))
  unfold fn86
  induction (univ : Finset ι) using Finset.induction_on with
  | empty => simpa using W.fintypeReadPowEqBot μ
  | insert i s hi ih =>
    rw [Finset.sup_insert, Finset.sup_insert, sup_sup_distrib_right, W.fintypeSubPow μ _ _ le_sup_right
      (sup_le (hle i) (pow_le_pow6 hBA)) le_sup_right (sup_le (Finset.sup_le fun j _ => hle j) (pow_le_pow6 hBA)), ih,
      read_along_pow_eq W hBA _ (hU i)]

theorem read_pow_eqGt_eq (p : Matrix κ μ ℚ) {K : κ → M.toLatticeSystem.Sub Unit} (hB : ∀ k, B ≤ K k) (hA : ∀ k, K k ≤ A) :
    W.read μ (pow μ A ⊓ eqGt15 p K) = eqGt15 p fun k => W.read Unit (K k) := by
  classical
  have hle : ∀ k, pow μ B ≤ (K k).pullback fun _ m => p k m := fun k =>
    map_le_iff_le.1 ((pow_map_le_pow _ B).trans ((pow_unit_eq2 B).le.trans (hB k)))
  unfold eqGt15
  induction (univ : Finset κ) using Finset.induction_on with
  | empty => simpa using W.fintypeReadPow μ
  | insert k s hk ih =>
    rw [Finset.inf_insert, Finset.inf_insert, inf_inf_distrib_left, W.field130 μ _ _
      (le_inf (pow_le_pow6 hBA) (hle k)) inf_le_left (le_inf (pow_le_pow6 hBA) (Finset.le_inf fun j _ => hle j))
      inf_le_left, ih]
    exact congrArg (· ⊓ _) (W.fintypeMatrixSub3 _ _ ((pow_unit_eq2 B).le.trans (hB k)) ((hA k).trans (pow_unit_eq2 A).ge))
end field147

def fn162 {C ι : Type} (h : ℝ) (a : ι → C) : ι → Tag C := fun i => ⟨a i, h⟩

section Sec141
variable {C R : Type} {r : FintypeImpTagNamespace C R} (ρ : ZeroImpSubUnitImp r) {c₀ : C} {r₀ : R}

theorem fintypeImp20 (u : C) : r.FintypeImpTag3 u u := fun _ _ _ _ => le_rfl
theorem fintypeImp13 (τ : R) : r.FintypeImpTag4 τ τ := fun _ _ _ _ => le_rfl

theorem rel_comp_pow_eq_gt [DecidableEq μ] (a : ι → Tag C) (k₀ : Tag R) (q : Matrix μ ι ℚ) :
    ρ.M.rel (fn86 q (ρ.U ∘ a)) (pow μ (ρ.K k₀)) = r.N (fun _ => k₀) a q := by
  have h := ρ.rel_eq a (fun _ : μ => k₀) 1 q
  rwa [Matrix.one_mul, show ρ.K ∘ (fun _ : μ => k₀) = fun _ => ρ.K k₀ from rfl, eqGt_one_matrix_eq_gt_eq_pow] at h

theorem le76 (a : ι → Tag C) (i : ι) : ρ.U (a i) ≤ ρ.high a := Finset.le_sup (f := ρ.U ∘ a) (mem_univ i)

theorem low_le_low_le (b : κ → Tag R) (k : κ) : ρ.low b ≤ ρ.K (b k) := Finset.inf_le (f := ρ.K ∘ b) (mem_univ k)

theorem le96 {u : C} (h : r.FintypeImpTag3 u c₀) (c : ℝ) (k₀ : Tag R) : ρ.U ⟨u, c⟩ ≤ ρ.U ⟨c₀, c⟩ ⊔ ρ.K k₀ :=
  (ρ.le_low h c fun _ : Unit => k₀).trans (sup_le_sup_left (low_le_low_le ρ (fun _ : Unit => k₀) ()) _)

theorem eq_gt_actOn_mem (a : ι → Tag C) (q : Matrix μ ι ℚ) (p : Matrix κ μ ℚ) (k : κ) {x}
    (hx : x ∈ (fn86 q (ρ.U ∘ a)).1) : (fun _ => actOn _ p x k) ∈ (ρ.high a).1 :=
  mem_one_iff_eq_gt_mem.1 (pow_map_le_pow p _ ⟨x, le_pow21 q (le76 ρ a) hx, rfl⟩) k

variable {a : ι → C} {b : κ → R} (ha : ∀ i, r.FintypeImpTag3 (a i) c₀) (hb : ∀ k, r.FintypeImpTag4 (b k) r₀)
  (q : Matrix μ ι ℚ) (p : Matrix κ μ ℚ)

include hb in
theorem comp_zero_pow_zero :
    fn86 q (ρ.U ∘ fn162 0 a) ⊓ pow μ (ρ.K ⟨r₀, 0⟩) ≤ eqGt15 p (ρ.K ∘ fn162 0 b) := fun x hx =>
  mem_eqGt_one_iff_eq_gt.2 fun k => ρ.le180 (hb k) 0 (fn162 0 a)
    ⟨mem_one_iff_eq_gt_mem.1 (pow_map_le_pow p _ ⟨x, hx.2, rfl⟩) k, eq_gt_actOn_mem ρ _ q p k hx.1⟩

include hb in
theorem zero_mul_add_rel [DecidableEq μ] :
    r.N (fn162 0 b) (fn162 0 a) (p * q) +
      ρ.M.rel (fn86 q (ρ.U ∘ fn162 0 a) ⊓ eqGt15 p (ρ.K ∘ fn162 0 b)) (pow μ (ρ.K ⟨r₀, 0⟩)) =
      r.N (fn162 0 fun _ => r₀) (fn162 0 a) q := by
  have h₀ := comp_zero_pow_zero ρ (a := a) hb q p
  rw [← ρ.rel_eq, show fn162 0 (fun _ : μ => r₀) = fun _ => ⟨r₀, 0⟩ from rfl, ← rel_comp_pow_eq_gt ρ,
    ← ρ.M.fintypeSubRelEqRel (fn86 q _) (pow μ _), ρ.M.rel_add (le_inf inf_le_left h₀) inf_le_left, ρ.M.fintypeSubRelEqRel]
  congr 1
  refine ρ.M.rel_eq_rel9 (le_antisymm ?_ (inf_le_inf_left _ inf_le_right))
  exact le_inf inf_le_left (le_inf (inf_le_left.trans inf_le_left) inf_le_right)

include ha hb in
theorem comp_zero_pow_zero_eqGt_eq_gt :
    (fn86 q (ρ.U ∘ fn162 0 a) ⊔ pow μ (ρ.K ⟨r₀, 0⟩)) ⊓ eqGt15 p (fun k => ρ.U ⟨c₀, 0⟩ ⊓ ρ.K ⟨b k, 0⟩ ⊔ ρ.K ⟨r₀, 0⟩) =
      fn86 q (ρ.U ∘ fn162 0 a) ⊓ eqGt15 p (ρ.K ∘ fn162 0 b) ⊔ pow μ (ρ.K ⟨r₀, 0⟩) := by
  have hK : pow μ (ρ.K ⟨r₀, 0⟩) ≤ eqGt15 p fun k => ρ.U ⟨c₀, 0⟩ ⊓ ρ.K ⟨b k, 0⟩ ⊔ ρ.K ⟨r₀, 0⟩ := fun x hx =>
    mem_eqGt_one_iff_eq_gt.2 fun k => (le_sup_right : ρ.K ⟨r₀, 0⟩ ≤ _) (mem_one_iff_eq_gt_mem.1 (pow_map_le_pow p _ ⟨x, hx, rfl⟩) k)
  rw [sup_comm, sup_inf_assoc_of_le _ hK, sup_comm]
  congr 1
  refine eq213 fun x => and_congr_right fun hx => mem_eqGt_one_iff_eq_gt.trans (Iff.trans (forall_congr' fun k => ?_) mem_eqGt_one_iff_eq_gt.symm)
  have hy := eq_gt_actOn_mem ρ _ q p k hx
  revert hy
  generalize (fun _ : Unit => actOn _ p x k) = y
  intro hy
  constructor
  · intro h
    obtain ⟨u, hu, z, hz, rfl⟩ := mem_one_iff_exists_mem_one_exists.1 h
    refine (ρ.K ⟨b k, 0⟩).1.add_mem hu.2
      (ρ.le180 (hb k) 0 (fun o : Option ι => o.elim ⟨c₀, 0⟩ (fn162 0 a)) ⟨hz, ?_⟩)
    have h₁ : ρ.high (fn162 0 a) ≤ ρ.high fun o : Option ι => o.elim ⟨c₀, 0⟩ (fn162 0 a) :=
      Finset.sup_le fun i _ => le76 ρ (fun o : Option ι => o.elim ⟨c₀, 0⟩ (fn162 0 a)) (some i)
    have h₂ := le76 ρ (fun o : Option ι => o.elim ⟨c₀, 0⟩ (fn162 0 a)) none hu.1
    simpa using Submodule.sub_mem _ (h₁ hy) h₂
  · intro h
    let β : Bool → Tag R := fun o => if o then ⟨r₀, 0⟩ else ⟨b k, 0⟩
    have h₁ : ρ.high (fn162 0 a) ≤ ρ.U ⟨c₀, 0⟩ ⊔ ρ.low β := Finset.sup_le fun i _ => ρ.le_low (ha i) 0 β
    obtain ⟨u, hu, z, hz, rfl⟩ := mem_one_iff_exists_mem_one_exists.1 (h₁ hy)
    refine mem_one_iff_exists_mem_one_exists.2 ⟨u, ⟨hu, ?_⟩, z, low_le_low_le ρ β true hz, rfl⟩
    simpa using Submodule.sub_mem (ρ.K ⟨b k, 0⟩).1 h (low_le_low_le ρ β false hz)

abbrev zero2 (c₀ : C) (r₀ : R) := Zero3 ρ.M (ρ.U ⟨c₀, 0⟩ ⊔ ρ.K ⟨r₀, 0⟩) (ρ.K ⟨r₀, 0⟩)

variable {ρ} (W : zero2 ρ c₀ r₀)

def aux23 (u : C) : W.N.Sub Unit := W.read Unit (ρ.U ⟨u, 0⟩ ⊔ ρ.K ⟨r₀, 0⟩)
def botEq (τ : R) : W.N.Sub Unit := W.read Unit (ρ.U ⟨c₀, 0⟩ ⊓ ρ.K ⟨τ, 0⟩ ⊔ ρ.K ⟨r₀, 0⟩)

theorem aux_eq_top : aux23 W c₀ = ⊤ := by rw [aux23, ← W.fintypeReadPow Unit, pow_unit_eq2]

theorem botEq_eq_bot2 : botEq W r₀ = ⊥ := 
  (congrArg _ ((sup_eq_right.2 inf_le_right).trans (pow_unit_eq2 _).symm)).trans (W.fintypeReadPowEqBot Unit)

include ha hb in
theorem dimOf_eq_gt_aux :
    FinSystem.dimOf (M := W.N) (fn86 q (fun i => aux23 W (a i)) ⊓ eqGt15 p fun k => botEq W (b k)) =
      r.N (fn162 0 fun _ => r₀) (fn162 0 a) q - r.N (fn162 0 b) (fn162 0 a) (p * q) := by
  classical
  have hU : ∀ i, (ρ.U ∘ fn162 0 a) i ≤ ρ.U ⟨c₀, 0⟩ ⊔ ρ.K ⟨r₀, 0⟩ := fun i => le96 ρ (ha i) 0 _
  have hX := sup_le (le_pow21 q hU) (pow_le_pow6 le_sup_right)
  have hK : pow μ (ρ.K ⟨r₀, 0⟩) ≤ eqGt15 p fun k => ρ.U ⟨c₀, 0⟩ ⊓ ρ.K ⟨b k, 0⟩ ⊔ ρ.K ⟨r₀, 0⟩ := fun x hx =>
    mem_eqGt_one_iff_eq_gt.2 fun k => (le_sup_right : ρ.K ⟨r₀, 0⟩ ≤ _) (mem_one_iff_eq_gt_mem.1 (pow_map_le_pow p _ ⟨x, hx, rfl⟩) k)
  have h₁ := read_pow_eq_gt W le_sup_right q hU
  have h₂ := read_pow_eqGt_eq W le_sup_right p (K := fun k => ρ.U ⟨c₀, 0⟩ ⊓ ρ.K ⟨b k, 0⟩ ⊔ ρ.K ⟨r₀, 0⟩)
    (fun _ => le_sup_right) fun _ => sup_le_sup_right inf_le_left _
  have h₃ := zero_mul_add_rel ρ (a := a) hb q p
  unfold aux23 botEq
  erw [← h₁]
  rw [← h₂, ← W.field130 μ _ _ le_sup_right hX (le_inf (pow_le_pow6 le_sup_right) hK) inf_le_left, ← inf_assoc,
    inf_eq_left.2 hX, comp_zero_pow_zero_eqGt_eq_gt ρ ha hb, dimOf_read_eq_rel W le_sup_right le_sup_right
      ((sup_le_sup_right inf_le_left _).trans hX), ρ.M.rel_eq_rel8, eq_sub_iff_add_eq']
  have hfin := (ENNReal.add_ne_top.1 (h₃.trans_ne ENNReal.coe_ne_top)).2
  rw [← ENNReal.coe_toReal, ← ENNReal.coe_toReal, ← h₃, ENNReal.toReal_add ENNReal.coe_ne_top hfin]

include ha in
theorem dimOf_eq_gt_aux_eq_zero_eq : FinSystem.dimOf (M := W.N) (fn86 q fun i => aux23 W (a i)) = r.N (fn162 0 fun _ => r₀) (fn162 0 a) q := by
  have h := dimOf_eq_gt_aux (b := (Empty.elim : Empty → R)) ha (fun k => k.elim) q 0 W
  rwa [eqGt_eq_top2, inf_top_eq, Matrix.zero_mul, r.zero, NNReal.coe_zero, sub_zero] at h

include hb in
theorem dimOf_eq_eqGt_eq_gt_botEq_eq [DecidableEq μ] : FinSystem.dimOf (M := W.N) (eqGt15 p fun k => botEq W (b k)) =
    r.N (fn162 0 fun _ => r₀) (fn162 0 fun _ => c₀) (1 : Matrix μ μ ℚ) - r.N (fn162 0 b) (fn162 0 fun _ => c₀) p := by
  have h := dimOf_eq_gt_aux (a := fun _ : μ => c₀) (fun _ => fintypeImp20 c₀) hb 1 p W
  rwa [aux_eq_top, one_matrix_eq_eq, eqGt_one_matrix_eq_gt_eq_pow, pow_top_sub_unit_eq_top, top_inf_eq, Matrix.mul_one] at h
end Sec141

end CoreLib.Networks.NSAux4
