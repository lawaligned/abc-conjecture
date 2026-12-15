module

public import Arithmetic.CoreLib.RFiltration.PushforwardSmulEqSmul

@[expose] public section

open scoped NNReal
noncomputable section
namespace CoreLib.RFiltration.Opposite
open MetricCone
variable {L : Type*} [ValLattice L] {n n' m m' x z : RFiltration L} (h : Opposite n n')
include h

theorem nrm_eq_nrm : nrm n' = nrm n := (nrm_eq_nrm_and h).1
theorem aux19 (hz : Pred64 n n' z) : Struct39 n n' z := h.pred_iff_struct.1 hz
theorem pred18 (hz : 0 ≤ inner_ z n + inner_ z n') : Pred64 n n' z := (h.eq_pred_iff z).2 (le_antisymm (h.inner__inner__le z) hz)
theorem inner__eq_sub_inner_ (hz : Pred64 n n' z) : inner_ z n' = -inner_ z n := eq_neg_of_add_eq_zero_right (h.aux19 hz)
theorem inner__smul_eq_inner__add_mul_inner_ (hx : Pred64 n n' x) (hz : Pred64 n n' z) (t : ℝ≥0) :
    inner_ z (x ⊞₂ t • n) = inner_ z x + t * inner_ z n := by
  rw [(h.smul t).inner__add_inner__inner_ (h.pred_smul7 hx t) (h.pred_smul7 hz t), inner__smul_eq_mul_inner_2]
theorem box (hm : Opposite m m') (h₁ : Pred64 n n' m) (h₂ : Pred64 n n' m') : Opposite (m ⊞₂ n) (m' ⊞₂ n') :=
  (aux447 h hm (h.aux19 h₁) (h.aux19 h₂)).1
theorem pred70 (hm : Opposite m m') (h₁ : Pred64 n n' m) (h₂ : Pred64 n n' m') (hz : Pred64 n n' z)
    (hz' : Pred64 m m' z) : Pred64 (m ⊞₂ n) (m' ⊞₂ n') z :=
  (h.box hm h₁ h₂).pred_iff_struct.2 ((aux447 h hm (h.aux19 h₁) (h.aux19 h₂)).2 z (h.aux19 hz) (hm.aux19 hz'))

end CoreLib.RFiltration.Opposite
