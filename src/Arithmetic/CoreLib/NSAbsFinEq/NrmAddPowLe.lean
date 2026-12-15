module

public import Arithmetic.CoreLib.NSAbsFinEq.NrmPowEqMulNrmPowAdd
public import Arithmetic.CoreLib.ModP.DependsOnRVOfRV

@[expose] public section

open scoped NNReal BigOperators
noncomputable section

namespace CoreLib.NSAbsFinEq.NSEqFrobLimit
open MetricCone CoreLib.ModP
variable {K : Type} [Field K] (W : FieldSystem K) (l : ℝ≥0) {q : ℕ} [NeZero q]

theorem smul11 {Γ : Type} (Z : Omega → Γ) : fn225 W l Z = l • ofRV W Z := rfl

omit [Field K] in
theorem isUniform_eq_gt7 {Γ Δ : Type} [Fintype Γ] [Fintype Δ] [AddCommGroup Γ] [AddCommGroup Δ] {E : Omega → Γ} (h : IsUniform E)
    (f : Γ → Δ) (add : ∀ a b, f (a + b) = f a + f b) (field49 : Function.Surjective f) : IsUniform fun ω => f (E ω) :=
  h.comp (cardDiv2 (AddMonoidHom.mk' f add) field49)

section Struct13
variable {U V : Omega → ZMod q}

theorem nrm_pow_eq_pow (h : IsUniform U) : MetricCone.nrm (fn225 W l U) ^ 2 = l ^ 2 * Real.log q := by
  rw [nrm_pow_eq_pow_mul W l h.1, h.H, ZMod.card]

omit [Field K] in
theorem isUniform_paired_eq_gt_add2 (h : IsUniform (paired U V)) : IsUniform (U + V) :=
  isUniform_eq_gt7 h (fun a => a.1 + a.2) (fun _ _ => add_add_add_comm _ _ _ _) fun c => ⟨(c, 0), add_zero c⟩

theorem eq_paired (h : IsUniform (paired U V)) : fn225 W l U ⊞₂ fn225 W l V = fn225 W l (paired U V) := by
  rw [smul11, smul11, smul11, (ofRV_paired_eq_ofRV (isUniform_paired_iff_isUniform.1 h).2.2).1, smul_eq_smul]

theorem sub_add_eq (ho : Odd q) (h : IsUniform (paired U V)) :
    fn225 W l (U - V) ⊞₂ fn225 W l (U + V) = fn225 W l U ⊞₂ fn225 W l V := by
  have two : IsUnit (2 : ZMod q) := (ZMod.isUnit_iff_coprime 2 q).2 (Nat.coprime_two_left.2 ho)
  let f : ZMod q × ZMod q → ZMod q × ZMod q := fun a => (a.1 - a.2, a.1 + a.2)
  have inj : Function.Injective f := fun a b e => by
    obtain ⟨h₁, h₂⟩ := Prod.mk.inj e
    exact Prod.ext (two.mul_left_cancel (by linear_combination h₁ + h₂))
      (two.mul_left_cancel (by linear_combination h₂ - h₁))
  have isUniform : IsUniform (paired (U - V) (U + V)) := isUniform_eq_gt7 h f
    (fun a b => Prod.ext (add_sub_add_comm _ _ _ _) (add_add_add_comm _ _ _ _)) (Finite.surjective_of_injective inj)
  rw [eq_paired W l isUniform, eq_paired W l h, smul11, smul11]
  exact congrArg _ (ofRV_eq_ofRV3 (fun _ _ e => congrArg f e) fun _ _ e => inj e)

variable [Infinite K] (p : ℕ) [Fact p.Prime] [CharP K p] [PerfectRing K p]
theorem nrm_add_eq_nrm {U' V' : Omega → ZMod q} (h : IsUniform (paired U V)) (h' : IsUniform (paired U' V')) :
    MetricCone.nrm (fn103 p (fn225 W l U') (fn225 W l (U' + V')) (fn225 W l V')) =
      MetricCone.nrm (fn103 p (fn225 W l U) (fn225 W l (U + V)) (fn225 W l V)) := by
  obtain ⟨g, hg⟩ := conj' h.1 h'.1 fun c => (h.2 c).trans (h'.2 c).symm
  obtain rfl : permute g U = U' := funext fun ω => congrArg Prod.fst (congrFun hg ω)
  obtain rfl : permute g V = V' := funext fun ω => congrArg Prod.snd (congrFun hg ω)
  obtain ⟨hU, hV, -⟩ := isUniform_paired_iff_isUniform.1 h
  rw [← smul_eq_smul21 W g l hU.1, ← smul_eq_smul21 W g l hV.1, show permute g U + permute g V = permute g (U + V) from rfl,
    ← smul_eq_smul21 W g l (isUniform_paired_eq_gt_add2 h).1, ← smul_eq_smul28, MetricCone.nrm, MetricCone.nrm, ← _root_.dist_smul g (fn103 p _ _ _), smul_zero_eq_zero3]
end Struct13

section Struct22
omit [NeZero q]
variable {W} (hq : 2 ≤ q)
include hq
theorem ofRV_coordOf_eq_ofCoords (a : ℕ) : ofRV W (coordOf q a) = W.F (VarPath.F (ofCoords {coordIdx q a})) :=
  congrArg (fun Y => W.F (VarPath.F Y)) (oneEq_coordIdx_coordOf hq a)

theorem opposite_coordOf_smul_leSub (a : ℕ) : RFiltration.Opposite (fn225 W l (coordOf q a)) (l • leSubTopDef W {coordIdx q a}) := by
  rw [smul11, ofRV_coordOf_eq_ofCoords hq]
  exact (W.opposite_ofCoords_leSub_top _).smul l

theorem pred_coordOf_smul_leSub {a b : ℕ} (h : a ≠ b) :
    RFiltration.Pred64 (fn225 W l (coordOf q a)) (l • leSubTopDef W {coordIdx q a}) (fn225 W l (coordOf q b)) := by
  have hd : Disjoint ({coordIdx q a} : Finset CoordIdx) {coordIdx q b} :=
    Finset.disjoint_singleton.2 fun e => h (congrArg Prod.snd e)
  have pred5 := W.pred_ofCoords_leSub_top VarPath.trivObj_varPath_tame (VarPath.tame4 (Y := ofCoords {coordIdx q b}) le_rfl) hd
  rw [VarPath.add_comm', VarPath.add_trivObj_eq] at pred5
  rw [smul11, smul11, ofRV_coordOf_eq_ofCoords hq, ofRV_coordOf_eq_ofCoords hq]
  exact (W.opposite_ofCoords_leSub_top _).pred_smul7 ((W.opposite_ofCoords_leSub_top _).pred_smul6 pred5 l) l
end Struct22

def linForm (X Y Z : Omega → ZMod q) : Fin 4 → Fin 4 → Omega → ZMod q :=
  ![![0, X - Z, Y - Z, Y - X], ![X - Z, 0, Y + X, Y + Z], ![Y - Z, Y + X, 0, X + Z], ![Y - X, Y + Z, X + Z, 0]]

omit [NeZero q] in
theorem linForm_eq_linForm2 (X Y Z : Omega → ZMod q) (i j : Fin 4) : linForm X Y Z i j = linForm X Y Z j i := by
  fin_cases i <;> fin_cases j <;> rfl

variable [Infinite K] [CharP K 2] [PerfectRing K 2]
theorem nrm_add_pow_le (hq : 2 ≤ q) (ho : Odd q) {U V : Omega → ZMod q} (h : IsUniform (paired U V)) :
    MetricCone.nrm (fn103 2 (fn225 W l U) (fn225 W l (U + V)) (fn225 W l V)) ^ 2 ≤ 9 / 2 * (l ^ 2 * Real.log q) := by
  have isUniform : IsUniform fun ω (α : Fin 3) => coordOf q α ω := isUniform_eq_gt_coordOf2 hq Fin.valEmbedding
  set X := coordOf q 0
  set Y := coordOf q 1
  set Z := coordOf q 2
  have p₀ : IsUniform (paired (X - Z) (Y - X)) := isUniform_eq_gt7 isUniform (fun w => (w 0 - w 2, w 1 - w 0))
    (fun a b => Prod.ext (add_sub_add_comm _ _ _ _) (add_sub_add_comm _ _ _ _)) fun c => ⟨![0, c.2, -c.1], by simp⟩
  have p₁ : IsUniform (paired (X - Z) (Y + Z)) := isUniform_eq_gt7 isUniform (fun w => (w 0 - w 2, w 1 + w 2))
    (fun a b => Prod.ext (add_sub_add_comm _ _ _ _) (add_add_add_comm _ _ _ _)) fun c => ⟨![c.1, c.2, 0], by simp⟩
  have p₂ : IsUniform (paired (Y - Z) (X + Z)) := isUniform_eq_gt7 isUniform (fun w => (w 1 - w 2, w 0 + w 2))
    (fun a b => Prod.ext (add_sub_add_comm _ _ _ _) (add_add_add_comm _ _ _ _)) fun c => ⟨![c.2, c.1, 0], by simp⟩
  have p₃ : IsUniform (paired (Y - X) (X + Z)) := isUniform_eq_gt7 isUniform (fun w => (w 1 - w 0, w 0 + w 2))
    (fun a b => Prod.ext (add_sub_add_comm _ _ _ _) (add_add_add_comm _ _ _ _)) fun c => ⟨![0, c.1, c.2], by simp⟩
  have i1 : IsUniform (paired X Z) := isUniform_eq_gt7 isUniform (fun w => (w 0, w 2)) (fun _ _ => rfl) fun c => ⟨![c.1, 0, c.2], rfl⟩
  have i2 : IsUniform (paired Y Z) := isUniform_eq_gt7 isUniform (fun w => (w 1, w 2)) (fun _ _ => rfl) fun c => ⟨![0, c.1, c.2], rfl⟩
  have i3 : IsUniform (paired Y X) := isUniform_eq_gt7 isUniform (fun w => (w 1, w 0)) (fun _ _ => rfl) fun c => ⟨![c.2, c.1, 0], rfl⟩
  have t₀ := nrm_add_eq_nrm W l 2 h p₀
  have t₁ := nrm_add_eq_nrm W l 2 h p₁
  have t₂ := nrm_add_eq_nrm W l 2 h p₂
  have t₃ := nrm_add_eq_nrm W l 2 h p₃
  rw [show X - Z + (Y - X) = Y - Z by ring] at t₀
  rw [show X - Z + (Y + Z) = Y + X by ring] at t₁
  rw [show Y - Z + (X + Z) = Y + X by ring] at t₂
  rw [show Y - X + (X + Z) = Y + Z by ring] at t₃
  have fst : ∀ {A B : Omega → ZMod q}, IsUniform (paired A B) → MetricCone.nrm (fn225 W l A) ^ 2 = l ^ 2 * Real.log q :=
    fun h => nrm_pow_eq_pow W l (isUniform_paired_iff_isUniform.1 h).1
  have snd : ∀ {A B : Omega → ZMod q}, IsUniform (paired A B) → MetricCone.nrm (fn225 W l B) ^ 2 = l ^ 2 * Real.log q :=
    fun h => nrm_pow_eq_pow W l (isUniform_paired_iff_isUniform.1 h).2.1
  have neImpImp : ∀ {A B : Omega → ZMod q}, IsUniform (paired A B) → MetricCone.inner_ (fn225 W l A) (fn225 W l B) = 0 := fun h => by
    rw [smul11, smul11, inner__smul_eq_inner_, (ofRV_paired_eq_ofRV (isUniform_paired_iff_isUniform.1 h).2.2).2, mul_zero]
  have h₀ := nrm_pow_eq_mul_nrm_pow_add 2 (opposite_coordOf_smul_leSub (W := W) l hq 0) (opposite_coordOf_smul_leSub l hq 1) (opposite_coordOf_smul_leSub l hq 2)
    (pred_coordOf_smul_leSub l hq (by decide)) (pred_coordOf_smul_leSub l hq (by decide)) (pred_coordOf_smul_leSub l hq (by decide))
    ((MetricCone.inner__eq_inner_ _ _).trans (neImpImp i3)) ((MetricCone.inner__eq_inner_ _ _).trans (neImpImp i1))
    ((MetricCone.inner__eq_inner_ _ _).trans (neImpImp i2))
  have count := nrm_zero_one_zero W.mass (fun i j => fn225 W l (linForm X Y Z i j)) fun i j => by rw [linForm_eq_linForm2]
  simp only [linForm, Matrix.cons_val] at count
  rw [t₀, t₁, t₂, t₃, sub_add_eq W l ho i1, sub_add_eq W l ho i2, sub_add_eq W l ho i3,
    eq70 (fn225 W l Y) (fn225 W l X), h₀, nrm_pow_eq_nrm_pow_add_nrm, nrm_pow_eq_nrm_pow_add_nrm, nrm_pow_eq_nrm_pow_add_nrm, neImpImp i1, neImpImp i2,
    MetricCone.inner__eq_inner_, neImpImp i3, fst i1, fst i2, snd i1, fst p₀, fst p₂, fst p₃, snd p₁, snd p₂,
    nrm_pow_eq_pow W l (isUniform_paired_eq_gt_add2 i3)] at count
  linarith

end CoreLib.NSAbsFinEq.NSEqFrobLimit
