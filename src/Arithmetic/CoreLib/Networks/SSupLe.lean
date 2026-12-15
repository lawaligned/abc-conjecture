module

public import Arithmetic.CoreLib.Networks.EqPowerOf
public import Arithmetic.CoreLib.Networks.SumProdMap

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace CoreLib.Networks
variable {V : Type} {X Y : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [∀ v, Fintype (Y v)]

set_option linter.unusedSectionVars false

theorem le45 {a b C : ℝ} {n : ℕ}
    (h : ∀ m : ℕ, 0 < m → m * a ≤ m * b + C * Real.log ((m * n : ℕ) + 1)) : a ≤ b := by
  have h1 : Tendsto (fun m : ℕ => Real.log ((m * n : ℕ) + 1) / m) atTop (𝓝 0) := by
    have hl : Tendsto (fun m : ℕ => Real.log m / m) atTop (𝓝 0) :=
      Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp tendsto_natCast_atTop_atTop
    have hc : Tendsto (fun m : ℕ => Real.log (n + 1) / m) atTop (𝓝 0) :=
      tendsto_const_div_atTop_nhds_zero_nat _
    refine squeeze_zero' (.of_forall fun m => div_nonneg (Real.log_nonneg (by simp; positivity)) m.cast_nonneg)
      ?_ (by simpa using hl.add hc)
    filter_upwards [eventually_ge_atTop 1] with m hm
    have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
    rw [← add_div, ← Real.log_mul (by positivity) (by positivity)]
    gcongr
    push_cast
    linarith
  refine ge_of_tendsto (x := atTop) (f := fun m : ℕ => b + C * (Real.log ((m * n : ℕ) + 1) / m))
    (by simpa using (h1.const_mul C).const_add b) ?_
  filter_upwards [eventually_gt_atTop 0] with m hm
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  refine le_of_mul_le_mul_left ((h m hm).trans_eq ?_) hm'
  field_simp

namespace ImpFintypeImp
variable (φ : ImpFintypeImp V)

theorem powerOf_zero_eq_zero (T : (∀ v, X v) → ℚ) : φ.val (powerOf 0 T) = 0 := by
  have one {Y : V → Type} (U : (∀ v, Y v) → ℚ) : powerOf 0 U ≠ 0 := fun h => by
    simpa [powerOf] using congrFun h fun _ i => i.elim0
  have res {Y Z : V → Type} [∀ v, Fintype (Y v)] [∀ v, Fintype (Z v)] (U : (∀ v, Y v) → ℚ) (W : (∀ v, Z v) → ℚ) :
      φ.val (powerOf 0 U) ≤ φ.val (powerOf 0 W) :=
    φ.mono (existsImp8 (fun _ _ i => i.elim0) (fun _ _ => True) (fun _ _ => by simp [powerOf]) (by simp)) (one U)
  have h := φ.pow 0 (one T)
  rw [Nat.cast_zero, zero_mul] at h
  exact le_antisymm ((res _ _).trans_eq h) (h.ge.trans (res _ _))

theorem le_mul12 {Λ : V → Type} {c : ∀ v, X v → Λ v} {T : (∀ v, X v) → ℚ} {n : ℕ} {τ : ∀ v, Λ v → ℕ}
    (h : eq7 c T n τ ≠ 0) : φ.val (eq7 c T n τ) ≤ n * φ.val T := by
  refine (φ.mono (existsImp_powerOf c T n τ) h).trans_eq ?_
  rcases n with _ | n
  · simp [powerOf_zero_eq_zero]
  · refine φ.pow _ ?_
    rintro rfl
    obtain ⟨z, hz⟩ := Function.ne_iff.1 h
    exact powerOf_ne_zero3 hz (by simp [powerOf])

def EqGtNe (T : (∀ v, X v) → ℚ) (wt : ∀ v, X v → ℝ) (s C : ℝ) : Prop :=
  ∀ n τ, eq7 (fun _ a => a) T n τ ≠ 0 →
    φ.val (eq7 (fun _ a => a) T n τ) + sumMulNamespace wt τ ≤ n * s + C * Real.log (n + 1)

variable {φ} {T : (∀ v, X v) → ℚ} {wt : ∀ v, X v → ℝ} {s C w : ℝ} {R : (∀ v, Y v) → ℚ} {n : ℕ}

theorem EqGtNe.add_le_mul_add (h : φ.EqGtNe T wt s C)
    (hR : Pred19 R (fun _ => w) (powerOf n T) fun z => ∑ v, ∑ i, wt v (z v i)) (h0 : R ≠ 0) :
    φ.val R + w ≤ n * s + (C + φ.G * ∑ v, (Fintype.card (X v) : ℝ)) * Real.log (n + 1) := by
  classical
  set U : (∀ v, X v → Fin (n + 1)) → (∀ v, Fin n → X v) → ℚ := fun τ =>
    if w ≤ sumMulNamespace wt fun v a => τ v a then eq7 (fun _ a => a) T n fun v a => τ v a else 0 with hU
  have hsum (z : ∀ v, Fin n → X v) : (∑ τ, U τ) z = if w ≤ ∑ v, ∑ i, wt v (z v i) then powerOf n T z else 0 := by
    rw [sum_eq_absTheorem (c := fun _ a => a) U fun τ z hz => ?_]
    · have hz : ∀ v, abs3 (fun a => a) (z v) = fun a => (absTheoremFin (fun _ a => a) z v a : ℕ) := fun _ => rfl
      simp only [hU, sumMul_eq_sum (c := fun _ a => a) wt hz, ite_apply, eq_powerOf _ T hz, Pi.zero_apply]
    · simp only [hU, ite_apply, eq_zero53 _ T hz, Pi.zero_apply, ite_self]
  obtain ⟨A, e, hA⟩ := hR.zero3 (U := ∑ τ, U τ) (fun z hz => by rw [hsum, ite_eq_left hz])
    fun z hz => by rw [hsum, ite_eq_right hz.not_ge]
  have h1 := φ.sum_le U (s := n * s + C * Real.log (n + 1) - w) (fun τ hτ => ?_) (hA.ne_zero14 h0)
  · rw [log_card_imp_fin] at h1
    have h2 := φ.eq54 hA h0
    linarith
  · simp only [hU] at hτ ⊢
    split_ifs at hτ ⊢ with hw
    · linarith [h n _ hτ]
    · exact absurd rfl hτ

theorem EqGtNe.le (h : φ.EqGtNe T wt s C)
    (hR : Pred19 R (fun _ => w) (powerOf n T) fun z => ∑ v, ∑ i, wt v (z v i)) (h0 : R ≠ 0) : φ.val R + w ≤ n * s := by
  refine le45 (C := C + φ.G * ∑ v, (Fintype.card (X v) : ℝ)) (n := n) fun m _ => ?_
  have hm : Pred19 (powerOf m R) (fun _ => m * w) (powerOf (m * n) T) fun z => ∑ v, ∑ k, wt v (z v k) := by
    have hp : Pred19 (powerOf m R) (fun _ => m * w) (powerOf m (powerOf n T)) fun z => ∑ j, ∑ v, ∑ i, wt v (z v j i) := by
      simpa using hR.powerOf m
    refine hp.rename (fun v => (curryTransArrowCongr (X v) m n).symm) (fun z => by rw [← powerOf_mul_eq_gt]; simp) fun z => ?_
    rw [sum_comm]
    exact (sum_congr rfl fun v _ => by rw [← sum_curryTrans_eq_sum]; simp).le
  have := h.add_le_mul_add hm (powerOf_ne_zero h0 m)
  rw [φ.pow m h0] at this
  push_cast at this ⊢
  linarith

variable (φ)

theorem bddAbove_abs_exists_imp (T : (∀ v, X v) → ℚ) (wt : ∀ v, X v → ℝ) :
    BddAbove {r | ∃ (n : ℕ) (τ : ∀ v, X v → ℕ), 0 < n ∧ eq7 (fun _ a => a) T n τ ≠ 0 ∧
      r = (φ.val (eq7 (fun _ a => a) T n τ) + sumMulNamespace wt τ) / n} := by
  refine ⟨φ.val T + ∑ v, ∑ a, |wt v a|, ?_⟩
  rintro _ ⟨n, τ, hn, h, rfl⟩
  obtain ⟨z, hz⟩ := Function.ne_iff.1 h
  rw [div_le_iff₀' (by exact_mod_cast hn), mul_add, sumMul_eq_sum wt (abs_eq2 hz), mul_sum]
  refine add_le_add (φ.le_mul12 h) (sum_le_sum fun v _ => ?_)
  calc ∑ i, wt v (z v i) ≤ ∑ _i : Fin n, ∑ a, |wt v a| := sum_le_sum fun i _ =>
        (le_abs_self _).trans (single_le_sum (f := fun a => |wt v a|) (fun _ _ => abs_nonneg _) (mem_univ _))
    _ = _ := by simp

theorem eqGt_sSup_zero (T : (∀ v, X v) → ℚ) (wt : ∀ v, X v → ℝ) : φ.EqGtNe T wt (φ.sSupAbsExistsImpZero T wt) 0 := by
  intro n τ h
  rw [zero_mul, add_zero]
  rcases n.eq_zero_or_pos with rfl | hn
  · obtain ⟨z, hz⟩ := Function.ne_iff.1 h
    simpa [sumMul_eq_sum wt (abs_eq2 hz)] using φ.le_mul12 h
  · exact (div_le_iff₀' (by exact_mod_cast hn)).1 (le_csSup (φ.bddAbove_abs_exists_imp T wt) ⟨n, τ, hn, h, rfl⟩)

theorem add_le_mul_sSup2 (hR : Pred19 R (fun _ => w) (powerOf n T) fun z => ∑ v, ∑ i, wt v (z v i)) (h0 : R ≠ 0) :
    φ.val R + w ≤ n * φ.sSupAbsExistsImpZero T wt := (φ.eqGt_sSup_zero T wt).le hR h0

theorem add_le_mul_sSup3 (f : ∀ v, Y v → Fin n → X v) (p : ∀ v, Y v → Prop)
    (hR : ∀ x, (∀ v, p v (x v)) → R x = powerOf n T fun v => f v (x v)) (h6 : ∀ x, ¬(∀ v, p v (x v)) → R x = 0)
    (hw : ∀ x : ∀ v, Y v, (∀ v, p v (x v)) → w ≤ ∑ v, ∑ i, wt v (f v (x v) i)) (h0 : R ≠ 0) :
    φ.val R + w ≤ n * φ.sSupAbsExistsImpZero T wt :=
  φ.add_le_mul_sSup2 ((Pred19.aux37 _ _).pullback f p hR h6 hw) h0

theorem sSup_le3 (h0 : T ≠ 0) (h : ∀ n τ, eq7 (fun _ a => a) T n τ ≠ 0 →
    φ.val (eq7 (fun _ a => a) T n τ) + sumMulNamespace wt τ ≤ n * s) : φ.sSupAbsExistsImpZero T wt ≤ s := by
  refine csSup_le ?_ ?_
  · obtain ⟨z, hz⟩ := Function.ne_iff.1 (powerOf_ne_zero h0 1)
    refine ⟨_, 1, fun v => abs3 (fun a => a) (z v), one_pos, fun hp => hz ?_, rfl⟩
    rw [← eq_powerOf (fun _ a => a) T fun _ => rfl, hp]
  · rintro _ ⟨n, τ, hn, hp, rfl⟩
    exact (div_le_iff₀' (by exact_mod_cast hn)).2 (h n τ hp)

theorem _root_.CoreLib.Networks.Pred19.eq7 {Λ : V → Type} [∀ v, Fintype (Λ v)] (c : ∀ v, X v → Λ v) (β : ∀ v, Λ v → ℝ)
    {τ : ∀ v, Λ v → ℕ} {U : (∀ v, Y v) → ℚ} {h6 : (∀ v, Y v) → ℝ} (h : Pred19 (powerOf n T) (fun z => ∑ v, ∑ i, β v (c v (z v i))) U h6) :
    Pred19 (eq7 c T n τ) (fun _ => sumMulNamespace β τ) U h6 :=
  h.pullback (fun _ a => a) (fun v a => abs3 (c v) a = τ v) (fun _ => eq_powerOf c T)
    (fun _ => eq_zero53 c T) fun _ hx => (sumMul_eq_sum β hx).le

theorem EqGtNe.sSup_le3 {φ : ImpFintypeImp V} (h : φ.EqGtNe T wt s C) (h0 : T ≠ 0) : φ.sSupAbsExistsImpZero T wt ≤ s :=
  φ.sSup_le3 h0 fun _ _ hp => h.le ((Pred19.aux37 _ _).eq7 (fun _ a => a) wt) hp

end ImpFintypeImp
end CoreLib.Networks
