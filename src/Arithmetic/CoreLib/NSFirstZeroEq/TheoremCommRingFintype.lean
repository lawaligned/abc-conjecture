module

public import Arithmetic.CoreLib.ConvexityImports

@[expose] public section

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace CoreLib
namespace NSFirstZeroEq
universe u

section SysAction
variable {R : Type} [CommRing R] {W : Type u} [AddCommGroup W] [Module R W] {ι κ μ : Type}

theorem actOn_eq_sum_smul [Fintype ι] (t : Matrix κ ι R) (x : ι → W) (k : κ) : actOn W t x k = ∑ i, t k i • x i := rfl

theorem actOn_mul_eq_actOn2 [Fintype ι] [Fintype κ] (s : Matrix μ κ R) (t : Matrix κ ι R) (x : ι → W) :
    actOn W (s * t) x = actOn W s (actOn W t x) := by
  funext m
  simp only [actOn_eq_sum_smul, Matrix.mul_apply, Finset.sum_smul, Finset.smul_sum, mul_smul]
  exact Finset.sum_comm

theorem actOn_one_matrix_eq2 [Fintype ι] [DecidableEq ι] (x : ι → W) : actOn W (1 : Matrix ι ι R) x = x := by
  funext i
  simp [actOn_eq_sum_smul, Matrix.one_apply]

theorem actOn_add_eq_actOn_add_actOn [Fintype ι] (s t : Matrix κ ι R) (x : ι → W) : actOn W (s + t) x = actOn W s x + actOn W t x := by
  funext k
  simp [actOn_eq_sum_smul, add_smul, Finset.sum_add_distrib]

theorem actOn_zero_eq_zero [Fintype ι] (x : ι → W) : actOn W (0 : Matrix κ ι R) x = 0 := by
  funext k
  simp [actOn_eq_sum_smul]

end SysAction

def theoremCommRingFintype {R ι : Type} (v : ι → R) : Matrix ι Unit R := fun i _ => v i

theorem mul_theoremComm_eq_theoremComm {R ι κ : Type} [CommRing R] [Fintype ι] (t : Matrix κ ι R) (v : ι → R) :
    t * theoremCommRingFintype v = theoremCommRingFintype (t.mulVec v) := rfl

section Sub
variable {R : Type} [CommRing R] {M : LatticeSystem.{u} R} {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ]

omit [Fintype ι] in
theorem eq182 {A B : M.Sub ι} (h : ∀ x, x ∈ A.1 ↔ x ∈ B.1) : A = B := Subtype.ext (Submodule.ext h)
theorem mem_one_iff_exists_mem_one_exists {A B : M.Sub ι} {x : ι → M.W} : x ∈ (A ⊔ B).1 ↔ ∃ y ∈ A.1, ∃ z ∈ B.1, y + z = x :=
  Submodule.mem_sup
theorem mem_pullback_one_iff_actOn_mem_one {t : Matrix κ ι R} {B : M.Sub κ} {x : ι → M.W} :
    x ∈ (B.pullback t).1 ↔ actOn M.W t x ∈ B.1 := Iff.rfl
theorem mem_one_iff_eq_gt_mem {U : M.Sub Unit} {x : ι → M.W} : x ∈ (U.pow ι).1 ↔ ∀ i, (fun _ => x i) ∈ U.1 := by
  simp only [LatticeSystem.Sub.pow, Submodule.mem_iInf, Submodule.mem_comap]
  rfl

theorem top_sub_unit_pow : (⊤ : M.Sub Unit).pow ι = ⊤ := top_le_iff.1 fun _ _ => mem_one_iff_eq_gt_mem.2 fun _ => trivial

theorem map_eq_map_mul (s : Matrix μ κ R) (t : Matrix κ ι R) (A : M.Sub ι) : (A.map t).map s = A.map (s * t) := by
  refine eq182 fun z => ⟨?_, ?_⟩
  · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    exact ⟨x, hx, actOn_mul_eq_actOn2 s t x⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨_, ⟨x, hx, rfl⟩, (actOn_mul_eq_actOn2 s t x).symm⟩

theorem map_one_matrix_eq [DecidableEq ι] (A : M.Sub ι) : A.map (1 : Matrix ι ι R) = A := by
  refine eq182 fun z => ⟨?_, fun hz => ⟨z, hz, actOn_one_matrix_eq2 z⟩⟩
  rintro ⟨x, hx, rfl⟩
  rwa [actOn_one_matrix_eq2]

theorem pullback_one_matrix_eq [DecidableEq ι] (A : M.Sub ι) : A.pullback (1 : Matrix ι ι R) = A :=
  eq182 fun z => by rw [mem_pullback_one_iff_actOn_mem_one, actOn_one_matrix_eq2]

theorem top_sub_pullback_eq_top (t : Matrix κ ι R) : (⊤ : M.Sub κ).pullback t = ⊤ := top_le_iff.1 fun _ _ => trivial

theorem actOn_mem_pow_one {U : M.Sub Unit} (t : Matrix κ ι R) {x : ι → M.W} (hx : x ∈ (U.pow ι).1) :
    actOn M.W t x ∈ (U.pow κ).1 := by
  refine mem_one_iff_eq_gt_mem.2 fun k => ?_
  have : (fun _ : Unit => actOn M.W t x k) = ∑ i, t k i • fun _ : Unit => x i := by
    funext _
    simp [actOn_eq_sum_smul]
  rw [this]
  exact U.1.sum_mem fun i _ => U.1.smul_mem _ (mem_one_iff_eq_gt_mem.1 hx i)

theorem mem_pow_unit_one {U : M.Sub Unit} {x : Unit → M.W} : x ∈ (U.pow Unit).1 ↔ x ∈ U.1 :=
  mem_one_iff_eq_gt_mem.trans ⟨fun h => h (), fun h _ => h⟩

theorem actOn_theoremComm_mem_pow {U : M.Sub Unit} (v : ι → R) {x : Unit → M.W} (hx : x ∈ U.1) :
    actOn M.W (theoremCommRingFintype v) x ∈ (U.pow ι).1 := actOn_mem_pow_one _ (mem_pow_unit_one.2 hx)

end Sub

structure Struct42 {R ι κ : Type} [CommRing R] [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (s : Matrix κ ι R) (r : Matrix ι κ R) (c : ι → R) (d : Matrix Unit ι R) : Prop where
  mulEqOne : s * r = 1
  mulTheoremCommEq : s * theoremCommRingFintype c = 0
  mulAddTheoremComm : r * s + theoremCommRingFintype c * d = 1

namespace Struct42
variable {R : Type} [CommRing R] {M : LatticeSystem.{u} R} {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
  {s : Matrix κ ι R} {r : Matrix ι κ R} {c : ι → R} {d : Matrix Unit ι R}

theorem struct_map_eq_gt {R' : Type} [CommRing R'] (f : R →+* R') (h : Struct42 s r c d) :
    Struct42 (s.map f) (r.map f) (fun i => f (c i)) (d.map f) where
  mulEqOne := by rw [← Matrix.map_mul, h.mulEqOne, Matrix.map_one _ f.map_zero f.map_one]
  mulTheoremCommEq := by
    have : theoremCommRingFintype (fun i => f (c i)) = (theoremCommRingFintype c).map f := rfl
    rw [this, ← Matrix.map_mul, h.mulTheoremCommEq, Matrix.map_zero _ f.map_zero]
  mulAddTheoremComm := by
    have : theoremCommRingFintype (fun i => f (c i)) = (theoremCommRingFintype c).map f := rfl
    rw [this, ← Matrix.map_mul, ← Matrix.map_mul, ← Matrix.map_add _ f.map_add, h.mulAddTheoremComm,
      Matrix.map_one _ f.map_zero f.map_one]

theorem actOn_eq2 (h : Struct42 s r c d) (y : κ → M.W) : actOn M.W s (actOn M.W r y) = y := by
  rw [← actOn_mul_eq_actOn2, h.mulEqOne, actOn_one_matrix_eq2]

theorem actOn_theoremComm_eq_zero (h : Struct42 s r c d) (z : Unit → M.W) : actOn M.W s (actOn M.W (theoremCommRingFintype c) z) = 0 := by
  rw [← actOn_mul_eq_actOn2, h.mulTheoremCommEq, actOn_zero_eq_zero]

theorem actOn_theoremComm_actOn_eq (h : Struct42 s r c d) {x : ι → M.W} (hx : actOn M.W s x = 0) :
    actOn M.W (theoremCommRingFintype c) (actOn M.W d x) = x := by
  have := actOn_add_eq_actOn_add_actOn (r * s) (theoremCommRingFintype c * d) x
  rw [h.mulAddTheoremComm, actOn_one_matrix_eq2, actOn_mul_eq_actOn2, actOn_mul_eq_actOn2, hx, map_zero, zero_add] at this
  exact this.symm

variable (U : M.Sub Unit)

theorem pullback_map_eq (h : Struct42 s r c d) {Y : M.Sub κ} (hY : Y ≤ U.pow κ) : (U.pow ι ⊓ Y.pullback s).map s = Y := by
  refine eq182 fun y => ⟨?_, fun hy => ?_⟩
  · rintro ⟨x, hx, rfl⟩
    exact hx.2
  · refine ⟨actOn M.W r y, ⟨actOn_mem_pow_one r (hY hy), ?_⟩, h.actOn_eq2 y⟩
    exact mem_pullback_one_iff_actOn_mem_one.2 ((h.actOn_eq2 y).symm ▸ hy)

theorem pow_along_pullback_eq (h : Struct42 s r c d) (B : M.Sub κ) (u : κ → R) :
    U.pow ι ⊓ (B ⊔ U.along u).pullback s = (U.pow ι ⊓ B.pullback s) ⊔ U.along (r.mulVec u) := by
  have hs : ∀ z, actOn M.W s (actOn M.W (theoremCommRingFintype (r.mulVec u)) z) = actOn M.W (theoremCommRingFintype u) z := fun z => by
    rw [← mul_theoremComm_eq_theoremComm, actOn_mul_eq_actOn2, h.actOn_eq2]
  refine eq182 fun x => ⟨?_, fun hx => ?_⟩
  · rintro ⟨hx, hx'⟩
    obtain ⟨b, hb, _, ⟨z, hz, rfl⟩, hsum⟩ := mem_one_iff_exists_mem_one_exists.1 (mem_pullback_one_iff_actOn_mem_one.1 hx')
    refine mem_one_iff_exists_mem_one_exists.2 ⟨x - actOn M.W (theoremCommRingFintype (r.mulVec u)) z, ⟨?_, ?_⟩, _, ⟨z, hz, rfl⟩, sub_add_cancel _ _⟩
    · exact Submodule.sub_mem _ hx (actOn_theoremComm_mem_pow _ hz)
    · change actOn M.W s _ ∈ B.1
      rw [map_sub, hs, ← hsum]
      exact (add_sub_cancel_right b _).symm ▸ hb
  · obtain ⟨y, ⟨hy, hy'⟩, _, ⟨z, hz, rfl⟩, rfl⟩ := mem_one_iff_exists_mem_one_exists.1 hx
    refine ⟨Submodule.add_mem _ hy (actOn_theoremComm_mem_pow _ hz), ?_⟩
    change actOn M.W s _ ∈ (B ⊔ U.along u).1
    rw [map_add]
    exact mem_one_iff_exists_mem_one_exists.2 ⟨_, hy', _, ⟨z, hz, (hs z).symm⟩, rfl⟩

theorem map_pullback_eq2 (h : Struct42 s r c d) {Z : M.Sub ι} (eqGt5 : Z ≤ U.pow ι) :
    U.pow ι ⊓ (Z.map s).pullback s = Z ⊔ U.along c := by
  refine eq182 fun x => ⟨?_, fun hx => ?_⟩
  · rintro ⟨hx, z, hz, h8⟩
    have h6 : actOn M.W s (x - z) = 0 := by rw [map_sub, h8, sub_self]
    have hd : actOn M.W d (x - z) ∈ U.1 := mem_pow_unit_one.1 (actOn_mem_pow_one d (Submodule.sub_mem _ hx (eqGt5 hz)))
    exact mem_one_iff_exists_mem_one_exists.2 ⟨z, hz, x - z, ⟨_, hd, h.actOn_theoremComm_actOn_eq h6⟩, add_sub_cancel _ _⟩
  · obtain ⟨z, hz, _, ⟨w, hw, rfl⟩, rfl⟩ := mem_one_iff_exists_mem_one_exists.1 hx
    refine ⟨Submodule.add_mem _ (eqGt5 hz) (actOn_theoremComm_mem_pow _ hw), z, hz, ?_⟩
    have := h.actOn_theoremComm_eq_zero (M := M) w
    rw [map_add]
    exact (add_zero _).symm.trans (congrArg _ this.symm)

end Struct42

section Rel
variable {R : Type} [CommRing R] {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
  {s : Matrix κ ι R} {r : Matrix ι κ R} {c : ι → R} {d : Matrix Unit ι R}

theorem rel_eq_rel13 (M : LatticeSystemRelFintypeSubImp.{u} R) (A B : M.toLatticeSystem.Sub ι) : M.rel (A ⊔ B) B = M.rel A B := by
  have := M.rel_map (1 : Matrix ι ι R) A B
  rwa [map_one_matrix_eq, pullback_one_matrix_eq] at this

theorem Struct42.rel_pow_pullback_pow (h : Struct42 s r c d) (M : LatticeSystemRelFintypeSubImp.{u} R) (U : M.toLatticeSystem.Sub Unit) {Y : M.toLatticeSystem.Sub κ}
    (hY : Y ≤ U.pow κ) (B : M.toLatticeSystem.Sub κ) :
    M.rel (U.pow ι ⊓ Y.pullback s) (U.pow ι ⊓ B.pullback s) = M.rel Y B := by
  have h1 := M.rel_map s (U.pow ι ⊓ Y.pullback s) B
  rw [h.pullback_map_eq U hY, rel_eq_rel13] at h1
  rw [h1, ← M.fintypeSubRelEqRel, ← M.fintypeSubRelEqRel _ (B.pullback s), ← inf_inf_distrib_left, inf_assoc]

theorem Struct42.dimOf_eq_dimOf2 (h : Struct42 s r c d) (M : FinSystem.{u} R) (hc : Fintype.card ι = Fintype.card κ + 1)
    (T : M.Sub κ) : FinSystem.dimOf (M := M) (T.pullback s) = FinSystem.dimOf T + M.totalOf := by
  have key : ∀ T : M.Sub κ, FinSystem.dimOf (M := M) (T.pullback s) =
      FinSystem.dimOf T + FinSystem.dimOf (M := M) (LatticeSystem.Sub.pullback s (⊥ : M.Sub κ)) := fun T => by
    have h8 := h.pullback_map_eq (⊤ : M.Sub Unit) (Y := T) (le_top.trans top_sub_unit_pow.ge)
    rw [top_sub_unit_pow, top_inf_eq] at h8
    have h6 : T.pullback s ⊓ LatticeSystem.Sub.pullback s ⊥ = LatticeSystem.Sub.pullback s ⊥ :=
      inf_eq_right.2 fun x hx => (bot_le : ⊥ ≤ T) hx
    rw [FinSystem.dimOf_eq_dimOf_map s (T.pullback s), h8, h6]
  have htop := key ⊤
  rw [top_sub_pullback_eq_top, FinSystem.dimOf_top_sub_eq, FinSystem.dimOf_top_sub_eq, hc] at htop
  rw [key T]
  push_cast at htop
  linarith

end Rel

end NSFirstZeroEq
end CoreLib
