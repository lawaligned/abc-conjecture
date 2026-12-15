module

public import Arithmetic.CoreLib.Networks.MoveFintypeImp
import Arithmetic.CoreLib.Networks.RelEqGtZeroTriv
import Arithmetic.CoreLib.Networks.InnerEq
import Arithmetic.CoreLib.Networks.StructUnitEqGt

@[expose] public section

open Finset Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace CoreLib.Networks
open MetricCone
variable {r : FintypeImpTagNamespace (VarPath BitIdx) (VarPath BitIdx)}

theorem field_trivObj2 (I : Finset BitIdx) : field45 I VarPath.trivObj := NSAddTrivObj.field_trivObj2 I
theorem field45.aux48 {I : Finset BitIdx} {x : VarPath BitIdx} (h : field45 I x) (y : ℝ) : field45 I (aux48 x y) := NSAddTrivObj.field_aux h y
theorem field45.add {I I' : Finset BitIdx} {x x' : VarPath BitIdx} (h : field45 I x) (h' : field45 I' x') : field45 (I ∪ I') (x.add x') :=
  NSAddTrivObj.field_union_add h h'
theorem field45.mono {I J : Finset BitIdx} {x : VarPath BitIdx} (h : field45 I x) (tendstoAtTop : I ⊆ J) : field45 J x := NSAddTrivObj.field180 h tendstoAtTop
theorem field45.move {I : Finset BitIdx} {x : VarPath BitIdx} (h : field45 I x) {g : Equiv.Perm (Sample BitIdx)} (hg : Renaming g I) :
    field45 I (x.move g) := NSAddTrivObj.field_move h hg
theorem add_trivObj_eq (x : VarPath BitIdx) : x.add VarPath.trivObj = x ∧ VarPath.trivObj.add x = x := NSAddTrivObj.add_trivObj_eq_and x
theorem aux_add_eq_aux_add_aux (x x' : VarPath BitIdx) (y : ℝ) : aux48 (x.add x') y = (aux48 x y).add (aux48 x' y) := NSAddTrivObj.aux_add_eq_aux_add_aux x x' y
theorem field45.tameAnd4 {I : Finset BitIdx} {x : VarPath BitIdx} (h : field45 I x) : VarPath.TameAndTame I x x := NSAddTrivObj.tameAnd h.2
theorem zero_le_innerOn (I : Finset BitIdx) (x : VarPath BitIdx) : 0 ≤ VarPath.innerOn I x x :=
  NSAddTrivObj.zero_le_innerOn I x

namespace MoveFintypeImp
variable (h : MoveFintypeImp r) (ρ : ZeroImpSubUnitImp r)
include h

private theorem eq17 {I : Finset BitIdx} {x : VarPath BitIdx} (hx : field45 I x) :
    field4 r (fun _ : Bool => aux48 x) (fun _ => aux48 x) fun _ _ => VarPath.innerOn I x x :=
  h.chain I (fun _ => x) (fun _ => hx.1) hx.tameAnd4

theorem nonempty_zeroTriv : Nonempty (ZeroTrivObjZero ρ) := by
  classical
  obtain ⟨W⟩ := aux440 ρ.M _ _ le_sup_right
    ((NSAddTrivObj.rel_zero_eq_one (h.eq17 (field_trivObj2 ∅)) (fun _ => NSAddTrivObj.aux_zero_eq_trivObj _) (fun _ => NSAddTrivObj.aux_zero_eq_trivObj _) ρ true).trans_ne
      ENNReal.one_ne_top)
  have antiAntitone_step : ∀ x : VarPath BitIdx, x.PosPath → AntiAntitoneStep fun b => W.read Unit (zeroTrivObjZero ρ x 0 b) := fun x hx =>
    let ⟨_, on⟩ := hx.1
    NSAddTrivObj.antiAntitone_eq_gt (h.eq17 ⟨hx, on⟩) (fun _ => NSAddTrivObj.aux_zero_eq_trivObj _) (fun _ => NSAddTrivObj.aux_zero_eq_trivObj _) W true
  exact ⟨⟨W, fun x => if hx : x.PosPath then .ofData _ (antiAntitone_step x hx) else 0, fun x hx b => by rw [dite_eq_left hx]⟩⟩

variable {ρ} (m : ZeroTrivObjZero ρ)

theorem totalOf : m.W.N.totalOf = 1 :=
  NSAddTrivObj.totalOf_eq_one3 (h.eq17 (field_trivObj2 ∅)) (fun _ => NSAddTrivObj.aux_zero_eq_trivObj _) (fun _ => NSAddTrivObj.aux_zero_eq_trivObj _) m.W true

theorem dimOf_iSup_eq_gt_move_step_eq {σ κ : Type} [Fintype σ] [Fintype κ] (v : Matrix σ κ ℤ) (x : κ → VarPath BitIdx) (a : κ → ℝ)
    (g : Equiv.Perm (Sample BitIdx)) (hx : ∀ i, (x i).PosPath) (hg : IsRenaming g) :
    FinSystem.dimOf (iSupAlongEq v fun i => (m.F ((x i).move g)).step (a i)) =
      FinSystem.dimOf (iSupAlongEq v fun i => (m.F (x i)).step (a i)) := by
  have one3 : ∀ i, ((x i).move g).PosPath := fun i => by
    obtain ⟨I, on⟩ := (hx i).1
    obtain ⟨J, hg⟩ := hg
    exact ((field45.mono ⟨hx i, on⟩ subset_union_left).move (NeZeroImp.renaming2 hg subset_union_right)).1
  have read : ∀ y : κ → VarPath BitIdx, (∀ i, (y i).PosPath) → FinSystem.dimOf (iSupAlongEq v fun i => (m.F (y i)).step (a i)) = _ :=
    fun y hy => by
      simp only [fun i => m.step (y i) (hy i)]
      exact NSBotLeLe.dimOf_iSup_eq_gt_read_unit_eq m.W le_sup_right v (fun i => NSAddTrivObj.le_zero12 ρ _ _ _ _)
        fun i => NSAddTrivObj.zero_le20 ρ _ (NSAddTrivObj.aux_zero_eq_trivObj _) _ _
  rw [read _ one3, read x hx, NSAddTrivObj.rel_eq_gt_zeroTriv h ρ _ hx a hg]

theorem eq_eq6 : FinsetVarPathImp VarPath.PosPath m.F := fun I x x' hx hx' one p q s hp hq hs a b => by
  rw [m.step x hx, m.step x' hx']
  exact NSAddTrivObj.dimOf_eq_read_unit (h.chain I (fun j => cond j x' x) (Bool.rec hx hx') one) (fun _ => NSAddTrivObj.aux_zero_eq_trivObj _)
    (fun _ => NSAddTrivObj.aux_zero_eq_trivObj _) m.W (j := false) (j' := true) hp hq hs a b

theorem add' (I I' : Finset BitIdx) (x x' : VarPath BitIdx) (hx : x.PosPath) (hx' : x'.PosPath) (hI : x.Tame I)
    (hI' : x'.Tame I') (hd : Disjoint I I') : m.F (x.add x') = m.F x ⊞₂ m.F x' := by
  have frame := h.add I I' x x' ⟨hx, hI⟩ ⟨hx', hI'⟩ hd
  have hz := (field45.add ⟨hx, hI⟩ ⟨hx', hI'⟩).1
  obtain ⟨σ, hσ⟩ : ∃ σ : ℝ, σ ^ 2 = VarPath.innerOn I x x := ⟨_, Real.sq_sqrt (zero_le_innerOn I x)⟩
  obtain ⟨τ, hτ⟩ : ∃ τ : ℝ, τ ^ 2 = VarPath.innerOn I' x' x' := ⟨_, Real.sq_sqrt (zero_le_innerOn I' x')⟩
  obtain ⟨ν, hν⟩ : ∃ ν : ℝ, ν ^ 2 = σ ^ 2 + τ ^ 2 := ⟨_, Real.sq_sqrt (by positivity)⟩
  rw [← hσ, ← hτ] at frame
  have gram := @NSAddTrivObj.inner__eq6 _ _ _ _ _ _ _ _ _ _ frame (fun _ => NSAddTrivObj.aux_zero_eq_trivObj _) (fun _ => NSAddTrivObj.aux_zero_eq_trivObj _) m.W
  have h6 : inner_ (m.F x) (m.F x) = σ ^ 2 :=
    gram (j := 0) (j' := 0) (p := σ) (q := σ) (s := 0) rfl (sq σ).symm (by simp) (m.step x hx) (m.step x hx)
  have h8 : inner_ (m.F x') (m.F x') = τ ^ 2 :=
    gram (j := 1) (j' := 1) (p := τ) (q := τ) (s := 0) rfl (sq τ).symm (by simp) (m.step x' hx') (m.step x' hx')
  have h9 : inner_ (m.F x) (m.F x') = 0 :=
    gram (j := 0) (j' := 1) (p := σ) (q := 0) (s := τ) rfl (mul_zero σ) (by simp) (m.step x hx) (m.step x' hx')
  have xz : inner_ (m.F x) (m.F (x.add x')) = σ ^ 2 :=
    gram (j := 0) (j' := 2) (p := σ) (q := σ) (s := τ) rfl (sq σ).symm rfl (m.step x hx) (m.step _ hz)
  have h10 : inner_ (m.F x') (m.F (x.add x')) = τ ^ 2 :=
    gram (j := 1) (j' := 2) (p := τ) (q := τ) (s := σ) rfl (sq τ).symm (add_comm _ _) (m.step x' hx') (m.step _ hz)
  have impPolynomialMvPolynomial : inner_ (m.F (x.add x')) (m.F (x.add x')) = σ ^ 2 + τ ^ 2 :=
    gram (j := 2) (j' := 2) (p := ν) (q := ν) (s := 0) hν ((sq ν).symm.trans hν) (by simpa using hν)
      (m.step _ hz) (m.step _ hz)
  have norm : nrm (m.F x ⊞₂ m.F x') ^ 2 = σ ^ 2 + τ ^ 2 := by
    rw [nrm_pow_eq_nrm_pow_add_nrm, ← inner__eq_nrm_pow2, ← inner__eq_nrm_pow2, h6, h8, h9, mul_zero, add_zero]
  refine eq298 ?_ ?_
  · rw [← sq_le_sq₀ (zero_le_nrm _) (zero_le_nrm _), norm, ← inner__eq_nrm_pow2, impPolynomialMvPolynomial]
  · rw [norm, inner__eq_inner_, xz, inner__eq_inner_, h10]

end MoveFintypeImp
end CoreLib.Networks
