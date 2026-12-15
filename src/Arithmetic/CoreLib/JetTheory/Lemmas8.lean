module
public import Arithmetic.CoreLib.ModP.IsUniformPairedEqGtAddMul
public import Arithmetic.CoreLib.ModP.IndepPaired

@[expose] public section
noncomputable section
namespace CoreLib.JetTheory.NSAddOneEq2
open MetricCone ModP
variable {p : ℕ} [Fact p.Prime] {W : ModPSystem p} [W.IsDense] {n : ℕ} {x y z : OmegaImpZMod W n}

private def fn103 (x y z : OmegaImpZMod W n) (A D Z : Omega → ZMod (p ^ n)) : W.M.F := x A ⊞₂ (y D ⊞₂ z Z)

section Triple
variable (hx : EqvIsUniformImp x) (hy : EqvIsUniformImp y) (hz : Eqv z) {A D Z : Omega → ZMod (p ^ n)} (h : NSPred10.Pred9 A D Z) (eqGt5 : IsUniform Z)
include hx hy hz h eqGt5

private theorem eq544 : fn103 x y z A D Z = (x A ⊞₂ y D) ⊞₂ z Z :=
  (dist_eq_dist_and_eq h.indA (hx.inPolar A h.isUniform2) (hx.eqv.dependsOnRV h.isUniform2) ((hy.eqv.dependsOnRV h.isUniform3).mono (NSPred10.factorsThru_paired3 D Z))
    ((hz.dependsOnRV eqGt5).mono (NSPred10.factorsThru_paired D Z))).2

private theorem eq548 : fn103 x y z A D Z = y D ⊞₂ (x A ⊞₂ z Z) := by
  rw [eq544 hx hy hz h eqGt5, eq70 (x A)]
  exact (dist_eq_dist_and_eq h.indep_paired2 (hy.inPolar D h.isUniform3) (hy.eqv.dependsOnRV h.isUniform3)
    ((hx.eqv.dependsOnRV h.isUniform2).mono (NSPred10.factorsThru_paired3 A Z)) ((hz.dependsOnRV eqGt5).mono (NSPred10.factorsThru_paired A Z))).2.symm

private theorem eq_gt_add_mul3 {κ : ZMod (p ^ n)} (s : NSGeneralPosition2.Struct49 κ x y) :
    fn103 x y z (fun ω => A ω + κ * D ω) D Z = fn103 x y z A D Z := by
  rw [eq544 hx hy hz h eqGt5, eq544 hx hy hz (h.left fun c => κ * c.1) eqGt5, s A D h.isUniform]

omit [W.IsDense] hx hy hz in
private theorem eq_gt_add_mul4 {κ : ZMod (p ^ n)} (s : NSGeneralPosition2.Struct49 κ y z) (A' : Omega → ZMod (p ^ n)) :
    fn103 x y z A' (fun ω => D ω + κ * Z ω) Z = fn103 x y z A' D Z := by
  rw [fn103, fn103, s D Z (isUniform_paired_iff_isUniform.2 ⟨h.isUniform3, eqGt5, h.indep2⟩)]

private theorem eq_gt_add_mul {κ κ' : ZMod (p ^ n)} (s : NSGeneralPosition2.Struct49 κ x y) (s' : NSGeneralPosition2.Struct49 κ' y z) :
    fn103 x y z (fun ω => A ω + κ * κ' * Z ω) D Z = fn103 x y z A D Z := by
  have back := h.left fun c => κ * -1 * c.1
  have e : (fun ω => A ω + κ * κ' * Z ω) = fun ω => (A ω + κ * -1 * D ω) + κ * (D ω + κ' * Z ω) :=
    funext fun ω => by ring
  have free : NSPred10.Pred9 (fun ω => A ω + κ * -1 * D ω) (fun ω => D ω + κ' * Z ω) Z := back.right fun c => κ' * c
  rw [← eq_gt_add_mul4 h eqGt5 s', e, eq_gt_add_mul3 hx hy hz free eqGt5 s, eq_gt_add_mul4 h eqGt5 s',
    eq_gt_add_mul3 hx hy hz h eqGt5 (s.mul (-1))]
end Triple

theorem struct_mul2 (hx : EqvIsUniformImp x) (hy : EqvIsUniformImp y) (hz : Eqv z) {κ κ' : ZMod (p ^ n)} (s : NSGeneralPosition2.Struct49 κ x y)
    (s' : NSGeneralPosition2.Struct49 κ' y z) : NSGeneralPosition2.Struct49 (κ * κ') x z := fun A Z x2 => by
  obtain ⟨hA, eqGt5, ind⟩ := isUniform_paired_iff_isUniform.1 x2
  obtain ⟨D, h⟩ := NSPred10.pred62 hA ind
  have h' := h.left fun c => κ * κ' * c.2
  have comm := eq_gt_add_mul hx hy hz h eqGt5 s s'
  rw [eq548 hx hy hz h eqGt5, eq548 hx hy hz h' eqGt5] at comm
  have cone := (zeroZero_abs_dependsOnRV_and (X := W.M.F) (paired A Z)).1
  have x3 := (hz.dependsOnRV eqGt5).mono (NSPred10.factorsThru_paired A Z)
  have cancel := (dist_eq_dist_and_eq h.indep_paired2 (hy.inPolar D h.isUniform3) (hy.eqv.dependsOnRV h.isUniform3)
    (cone.box _ ((hx.eqv.dependsOnRV h'.isUniform2).mono (NSPred10.factorsThru (fun c => c.1 + κ * κ' * c.2) (paired A Z))) _ x3)
    (cone.box _ ((hx.eqv.dependsOnRV hA).mono (NSPred10.factorsThru_paired3 A Z)) _ x3)).1
  rw [comm, dist_self] at cancel
  exact dist_eq_zero.1 cancel.symm

end CoreLib.JetTheory.NSAddOneEq2
