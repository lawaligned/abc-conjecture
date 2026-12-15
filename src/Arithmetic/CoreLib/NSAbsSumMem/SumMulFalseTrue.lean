module

public import Arithmetic.CoreLib.ImpZeroImp.PullbackEq
import Support.NSAux.MulFinEqGtIndic

@[expose] public section

open Finset

namespace CoreLib.NSAbsSumMem.NSDef4

theorem add_le5 {O : MemSetImp} (h : ¬ ExistsImpZeroFin O) {V : Type} {F : ImpZeroImp V} (hF : F.Struct19 O) (a b c e : V) :
    F.d a c + F.d b e ≤ max (F.d a b + F.d c e) (F.d a e + F.d b c) := by
  by_contra hlt
  refine h ⟨F.pullback ![a, b, c, e], ImpZeroImp.Struct19.pullback hF _, ?_⟩
  simpa using hlt

def eqSumMul {V E E' : Type} [Fintype E] [Fintype E'] (en : E → Bool → V) (en' : E' → Bool → V) (a : E → ℝ)
    (a' : E' → ℝ) : (V → V → ℝ) →ₗ[ℝ] ℝ where
  toFun D := ∑ e, a' e * D (en' e false) (en' e true) - ∑ e, a e * D (en e false) (en e true)
  map_add' D D' := by
    simp only [Pi.add_apply, mul_add, sum_add_distrib]
    ring
  map_smul' c D := by simp [mul_sub, mul_sum, mul_left_comm c]

private theorem sum_mul_false_iff {V E : Type} [Fintype E] (en : E → Bool → V) (a : E → ℝ) (S : V → Prop) [DecidablePred S] :
    ∑ e, a e * (if S (en e false) ↔ S (en e true) then 0 else 1) =
      ∑ e with ¬ (S (en e false) ↔ S (en e true)), a e := by
  rw [sum_filter]
  exact sum_congr rfl fun e _ => by split_ifs <;> simp_all

theorem sum_mul_false_true {O : MemSetImp} (h : ¬ ExistsImpZeroFin O) {V E E' : Type} [Fintype V] [Fintype E] [Fintype E']
    (en : E → Bool → V) (en' : E' → Bool → V) (a : E → ℝ) (a' : E' → ℝ)
    (hc : ∀ (S : V → Prop) [DecidablePred S], ∑ e with ¬ (S (en e false) ↔ S (en e true)), a e ≤
      ∑ e with ¬ (S (en' e false) ↔ S (en' e true)), a' e) (F : ImpZeroImp V) (hF : F.Struct19 O) :
    ∑ e, a e * F.d (en e false) (en e true) ≤ ∑ e, a' e * F.d (en' e false) (en' e true) := by
  classical
  rcases isEmpty_or_nonempty V with hV | ⟨⟨o⟩⟩
  · have : IsEmpty E := ⟨fun e => hV.elim (en e false)⟩
    have : IsEmpty E' := ⟨fun e => hV.elim (en' e false)⟩
    simp
  let _ : Inhabited V := ⟨o⟩
  let G : V → V → ℝ := fun u v => (F.d u o + F.d v o - F.d u v) / 2
  have hG : (fun u v => G u u + G v v - 2 * G u v) = F.d := by
    funext u v
    simp only [G, F.eq_zero44]
    ring
  have key := NSAux31.zero_le_eq_gt (eqSumMul en en' a a') (fun S => ?_) _ G rfl (fun u v => ?_) (fun u v => ?_)
    fun u v w => ?_
  · rw [hG] at key
    exact sub_nonneg.1 key
  · have := hc S
    rw [← sum_mul_false_iff, ← sum_mul_false_iff] at this
    convert sub_nonneg.2 this using 1
    simp only [eqSumMul, LinearMap.coe_mk, AddHom.coe_mk]
  · have := F.le_add4 u o v
    rw [F.eq137 o v] at this
    simp only [G]
    linarith
  · simp only [G, F.eq137 u v]
    ring
  · rcases le_max_iff.1 (add_le5 h hF u v w o) with q | q
    · exact (min_le_left ..).trans (by simp only [G]; linarith)
    · exact (min_le_right ..).trans (by simp only [G]; linarith)

end CoreLib.NSAbsSumMem.NSDef4
