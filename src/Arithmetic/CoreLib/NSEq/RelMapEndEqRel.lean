module

public import Arithmetic.CoreLib.FinSystem
public import Arithmetic.CoreLib.LatticeSystem.Lemmas
public import Arithmetic.CoreLib.LatticeSystem.EqOneZeroTheoremCommRing

@[expose] public section

open scoped ENNReal BigOperators
noncomputable section
namespace CoreLib.NSEq23
universe u
open LatticeSystem LatticeSystem.Sub

variable {R : Type} [CommRing R] (M : LatticeSystemRelFintypeSubImp.{u} R) {ι κ : Type} [Fintype ι] [Fintype κ]

theorem rel_eq_zero2 (A : M.toLatticeSystem.Sub ι) : M.rel A A = 0 := M.rel2 le_rfl

theorem rel_eq_rel8 (A B : M.toLatticeSystem.Sub ι) : M.rel (A ⊔ B) B = M.rel A B := by
  classical
  simpa only [Sub.map_one_matrix_eq, pullback_one_matrix_eq] using M.rel_map 1 A B

theorem rel_eq_rel9 {A B B' : M.toLatticeSystem.Sub ι} (h : A ⊓ B = A ⊓ B') : M.rel A B = M.rel A B' := by
  rw [← M.fintypeSubRelEqRel, h, M.fintypeSubRelEqRel]

theorem rel_le_rel7 {A A' : M.toLatticeSystem.Sub ι} (h : A ≤ A') (B : M.toLatticeSystem.Sub ι) : M.rel A B ≤ M.rel A' B :=
  calc M.rel A B = M.rel A (A' ⊓ B) := rel_eq_rel9 M (by rw [← inf_assoc, inf_eq_left.2 h])
    _ = M.rel (A ⊔ A' ⊓ B) (A' ⊓ B) := (rel_eq_rel8 M _ _).symm
    _ ≤ M.rel A' (A ⊔ A' ⊓ B) + M.rel (A ⊔ A' ⊓ B) (A' ⊓ B) := le_add_self
    _ = M.rel A' (A' ⊓ B) := (M.rel_add le_sup_right (sup_le h inf_le_left)).symm
    _ = M.rel A' B := M.fintypeSubRelEqRel _ _

theorem rel_le_rel3 (A : M.toLatticeSystem.Sub ι) {B B' : M.toLatticeSystem.Sub ι} (h : B ≤ B') : M.rel A B' ≤ M.rel A B := by
  rw [← M.fintypeSubRelEqRel A B, ← M.fintypeSubRelEqRel A B', M.rel_add (inf_le_inf_left A h) inf_le_left]
  exact le_self_add

theorem aux254 {A A' B B' : M.toLatticeSystem.Sub ι} (hA : A ≤ A') (hB : B' ≤ B) : M.rel A B ≤ M.rel A' B' :=
  (rel_le_rel7 M hA B).trans (rel_le_rel3 M A' hB)

theorem rel_le_rel_add_rel (A B C : M.toLatticeSystem.Sub ι) : M.rel A C ≤ M.rel A B + M.rel B C :=
  calc M.rel A C ≤ M.rel A (A ⊓ B ⊓ C) := rel_le_rel3 M A inf_le_right
    _ = M.rel A (A ⊓ B) + M.rel (A ⊓ B) (A ⊓ B ⊓ C) := M.rel_add inf_le_left inf_le_left
    _ = M.rel A B + M.rel (A ⊓ B) C := by rw [M.fintypeSubRelEqRel, M.fintypeSubRelEqRel]
    _ ≤ M.rel A B + M.rel B C := add_le_add le_rfl (rel_le_rel7 M inf_le_right C)

theorem rel_le_rel2 (A B C : M.toLatticeSystem.Sub ι) : M.rel (A ⊓ C) (B ⊓ C) ≤ M.rel A B :=
  (rel_eq_rel9 M (B' := B) (by rw [← inf_inf_distrib_right, inf_right_comm])).trans_le (rel_le_rel7 M inf_le_left B)

theorem rel_le_rel4 (A B C : M.toLatticeSystem.Sub ι) : M.rel (A ⊔ C) (B ⊔ C) ≤ M.rel A B :=
  (rel_le_rel7 M (sup_le_sup_left le_sup_right A) _).trans
    ((rel_eq_rel8 M A (B ⊔ C)).trans_le (rel_le_rel3 M A le_sup_left))

theorem rel_le_rel_add_rel2 (A A' B B' : M.toLatticeSystem.Sub ι) : M.rel (A ⊔ B) (A' ⊔ B') ≤ M.rel A A' + M.rel B B' := by
  refine (rel_le_rel_add_rel M _ (A' ⊔ B) _).trans (add_le_add (rel_le_rel4 M _ _ _) ?_)
  rw [sup_comm A' B, sup_comm A' B']
  exact rel_le_rel4 M _ _ _

theorem rel_le_rel_add_rel3 (A A' B B' : M.toLatticeSystem.Sub ι) : M.rel (A ⊓ B) (A' ⊓ B') ≤ M.rel A A' + M.rel B B' := by
  refine (rel_le_rel_add_rel M _ (A' ⊓ B) _).trans (add_le_add (rel_le_rel2 M _ _ _) ?_)
  rw [inf_comm A' B, inf_comm A' B']
  exact rel_le_rel2 M _ _ _

theorem rel_map_eq_rel_pullback (t : Matrix κ ι R) (A : M.toLatticeSystem.Sub ι) (B : M.toLatticeSystem.Sub κ) :
    M.rel (A.map t) B = M.rel A (B.pullback t) := by rw [← M.rel_map, rel_eq_rel8]

theorem rel_le_rel6 (t : Matrix κ ι R) (A B : M.toLatticeSystem.Sub ι) : M.rel (A.map t) (B.map t) ≤ M.rel A B :=
  (rel_map_eq_rel_pullback M t A _).trans_le (rel_le_rel3 M A (le_map_pullback t B))

theorem rel_pullback_le_rel (t : Matrix κ ι R) (A B : M.toLatticeSystem.Sub κ) : M.rel (A.pullback t) (B.pullback t) ≤ M.rel A B :=
  (rel_map_eq_rel_pullback M t _ B).ge.trans (rel_le_rel7 M (pullback_map_le t A) B)

theorem rel_pullback_selMat_pullback (e : κ ≃ ι) (A B : M.toLatticeSystem.Sub κ) :
    M.rel (A.pullback (selMat R e)) (B.pullback (selMat R e)) = M.rel A B := by
  have top : (⊤ : M.toLatticeSystem.Sub ι).map (selMat R e) = ⊤ :=
    top_unique fun y _ => mem_map_selMat_one.2 ⟨y ∘ e.symm, trivial, funext fun k => by simp⟩
  rw [← rel_map_eq_rel_pullback, pullback_map_eq, top, top_inf_eq]

theorem piProd_map_selMat_eq {J : Type} [Fintype J] {N : LatticeSystem.{u} R} (C : J → N.Sub ι) (j : J) :
    (Sub.piProd C).map (selMat R fun i => (i, j)) = C j := by
  classical
  refine Sub.ext fun y => mem_map_selMat_one.trans ⟨fun ⟨x, hx, e⟩ => e ▸ mem_piProd_one_iff_eq_gt.1 hx j, fun hy => ?_⟩
  refine ⟨fun p => if p.2 = j then y p.1 else 0, mem_piProd_one_iff_eq_gt.2 fun j' => ?_, funext fun i => by simp⟩
  by_cases h : j' = j
  · simpa [h] using hy
  · simp only [h, ite_false]
    exact (C j').1.zero_mem

theorem mem_piProd_eq_gt {J : Type} [Fintype J] [DecidableEq J] {N : LatticeSystem.{u} R} {A B : J → N.Sub ι} {s : Finset J}
    {x} : x ∈ (Sub.piProd fun j => if j ∈ s then A j ⊓ B j else A j).1 ↔
      x ∈ (Sub.piProd A).1 ∧ ∀ j ∈ s, (fun i => x (i, j)) ∈ (B j).1 := by
  rw [mem_piProd_one_iff_eq_gt, mem_piProd_one_iff_eq_gt, ← forall_and]
  refine forall_congr' fun j => ?_
  by_cases h : j ∈ s <;> simp [h]

theorem rel_piProd_eq_gt {J : Type} [Fintype J] [DecidableEq J] (A B : J → M.toLatticeSystem.Sub ι) (s : Finset J) :
    M.rel (Sub.piProd A) (Sub.piProd fun j => if j ∈ s then A j ⊓ B j else A j) = ∑ j ∈ s, M.rel (A j) (B j) := by
  induction s using Finset.induction_on with
  | empty => simpa using rel_eq_zero2 M _
  | insert j s hj ih =>
    have cut : (Sub.piProd fun k => if k ∈ insert j s then A k ⊓ B k else A k) =
        (Sub.piProd fun k => if k ∈ s then A k ⊓ B k else A k) ⊓ (B j).pullback (selMat R fun i => (i, j)) :=
      Sub.ext fun x => by
        rw [mem_one_iff_mem_one_and_mem, mem_piProd_eq_gt, mem_piProd_eq_gt, Finset.forall_mem_insert, mem_pullback_selMat_one]
        exact ⟨fun h => ⟨⟨h.1, h.2.2⟩, h.2.1⟩, fun h => ⟨h.1.1, h.2, h.1.2⟩⟩
    have le : (Sub.piProd fun k => if k ∈ s then A k ⊓ B k else A k) ≤ Sub.piProd A :=
      fun x hx => (mem_piProd_eq_gt.1 hx).1
    rw [cut, M.rel_add inf_le_left le, ih, M.fintypeSubRelEqRel, ← rel_map_eq_rel_pullback, piProd_map_selMat_eq, Finset.sum_insert hj, add_comm]
    simp [hj]

theorem rel_piProd_eq_sum_rel {J : Type} [Fintype J] (A B : J → M.toLatticeSystem.Sub ι) :
    M.rel (Sub.piProd A) (Sub.piProd B) = ∑ j, M.rel (A j) (B j) := by
  classical
  rw [← rel_piProd_eq_gt, ← M.fintypeSubRelEqRel, ← piProd_eq_gt_eq_piProd]
  simp

theorem rel_eqGt_eq_card_mul_rel (A B : M.toLatticeSystem.Sub κ) : M.rel (A.eqGt15 ι) (B.eqGt15 ι) = Fintype.card ι * M.rel A B := by
  refine (rel_pullback_selMat_pullback M (Equiv.prodComm κ ι) _ _).trans ?_
  rw [rel_piProd_eq_sum_rel, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

theorem rel_pow_eq_card_mul_rel (ι : Type) [Fintype ι] (U V : M.toLatticeSystem.Sub Unit) :
    M.rel (U.pow ι) (V.pow ι) = Fintype.card ι * M.rel U V := by
  have pow : ∀ X : M.toLatticeSystem.Sub Unit, X.pow ι = (Sub.piProd fun _ : ι => X).pullback (selMat R (Equiv.uniqueProd ι Unit)) :=
    fun X => Sub.ext fun x => by rw [mem_one_iff_eq_gt_mem, mem_pullback_selMat_one, mem_piProd_one_iff_eq_gt]; rfl
  rw [pow, pow, rel_pullback_selMat_pullback, rel_piProd_eq_sum_rel, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

theorem rel_oplus_bot_eq (A : M.toLatticeSystem.Sub ι) (B : M.toLatticeSystem.Sub κ) : M.rel (A.oplus B) ⊥ = M.rel A ⊥ + M.rel B ⊥ := by
  have left : (A.oplus B).map (selMat R Sum.inl) = A := Sub.ext fun y => mem_map_selMat_one.trans
    ⟨fun ⟨x, hx, e⟩ => e ▸ hx.1, fun hy => ⟨Sum.elim y 0, ⟨hy, B.1.zero_mem⟩, rfl⟩⟩
  have right : ((⊥ : M.toLatticeSystem.Sub ι).oplus B).map (selMat R Sum.inr) = B := Sub.ext fun y => mem_map_selMat_one.trans
    ⟨fun ⟨x, hx, e⟩ => e ▸ hx.2, fun hy => ⟨Sum.elim 0 y, ⟨(⊥ : M.toLatticeSystem.Sub ι).1.zero_mem, hy⟩, rfl⟩⟩
  have h₁ : M.rel (A.oplus B) ((⊥ : M.toLatticeSystem.Sub ι).oplus B) = M.rel A ⊥ := by
    conv_rhs => rw [← left, rel_map_eq_rel_pullback]
    refine rel_eq_rel9 M ?_
    simp only [oplus_eq_pullback_selMat]
    ac_rfl
  have h₂ : M.rel ((⊥ : M.toLatticeSystem.Sub ι).oplus B) ⊥ = M.rel B ⊥ := by
    conv_rhs => rw [← right, rel_map_eq_rel_pullback]
    refine rel_eq_rel9 M ?_
    rw [← bot_sub_oplus_bot, oplus_eq_oplus2]
    simp only [oplus_eq_pullback_selMat, inf_idem, pullback_eq_pullback, inf_assoc]
  rw [M.rel_add bot_le (oplus_le_oplus bot_le le_rfl), h₁, h₂]

theorem rel_eq_rel5 {g : (ι → M.W) →ₗ[R] (κ → M.W)} {Γ : M.toLatticeSystem.Sub (ι ⊕ κ)}
    (hΓ : ∀ x, x ∈ Γ.1 ↔ (fun k => x (.inr k)) = g fun i => x (.inl i)) {A B' : M.toLatticeSystem.Sub ι}
    {A' B : M.toLatticeSystem.Sub κ} (hA : A'.1 = A.1.map g) (hB : B'.1 = B.1.comap g) : M.rel A' B = M.rel A B' := by
  let G := Γ ⊓ A.pullback (selMat R Sum.inl)
  have hG : ∀ x, x ∈ G.1 ↔ (x ∘ .inr = g (x ∘ .inl)) ∧ x ∘ .inl ∈ A.1 := fun x => and_congr (hΓ x) mem_pullback_selMat_one
  have left : G.map (selMat R Sum.inl) = A := Sub.ext fun y => mem_map_selMat_one.trans
    ⟨fun ⟨x, hx, e⟩ => e ▸ ((hG x).1 hx).2, fun hy => ⟨Sum.elim y (g y), (hG _).2 ⟨rfl, hy⟩, rfl⟩⟩
  have right : G.map (selMat R Sum.inr) = A' := Sub.ext fun y => by
    rw [mem_map_selMat_one, hA]
    exact ⟨fun ⟨x, hx, e⟩ => ⟨_, ((hG x).1 hx).2, ((hG x).1 hx).1.symm.trans e⟩,
      fun ⟨z, hz, e⟩ => ⟨Sum.elim z y, (hG _).2 ⟨e.symm, hz⟩, rfl⟩⟩
  rw [← left, ← right, rel_map_eq_rel_pullback, rel_map_eq_rel_pullback]
  refine rel_eq_rel9 M (Sub.ext fun x => and_congr_right fun hx => ?_)
  refine mem_pullback_selMat_one.trans (Iff.trans ?_ mem_pullback_selMat_one.symm)
  rw [hB, ((hG x).1 hx).1, Submodule.mem_comap]

theorem rel_oneMap_eq_rel (t : Matrix κ ι M.toLatticeSystem.carrierEqAbsExistsMemMul_mem') (A : M.toLatticeSystem.Sub ι) (B : M.toLatticeSystem.Sub κ) :
    M.rel (A.oneMapEqGt t) B = M.rel A (B.oneComapEqGtDefCarrierEq t) := by
  obtain ⟨Γ, hΓ, mem⟩ := mem_iff_eq_gt t
  exact rel_eq_rel5 M (Γ := ⟨Γ, hΓ⟩) mem rfl rfl

theorem rel_mapEnd_eq_rel (f : M.toLatticeSystem.carrierEqAbsExistsMemMul_mem') (A B : M.toLatticeSystem.Sub ι) :
    M.rel (A.mapEnd f) B = M.rel A (B.oneComapCompLeft f) := by
  classical
  obtain ⟨Γ, hΓ, mem⟩ := mem_iff_eq_gt (Matrix.diagonal fun _ : ι => f)
  have diag : eqGtSumOneComp (Matrix.diagonal fun _ : ι => f) = LinearMap.compLeft f.1 ι :=
    LinearMap.ext fun x => funext fun k => by
      rw [eqGt_eq_sum_one, Finset.sum_eq_single k (fun i _ h => by simp [Matrix.diagonal_apply_ne' _ h]) (by simp)]
      simp
  rw [diag] at mem
  exact rel_eq_rel5 M (Γ := ⟨Γ, hΓ⟩) mem rfl rfl

end CoreLib.NSEq23
