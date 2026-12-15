module

public import Arithmetic.CoreLib.SubUnitFintype.ShiftSubOne
import Arithmetic.CoreLib.SubUnitFintype.StructShiftSub
import Arithmetic.CoreLib.WeightEqIndWtEq.ImpAntiAntitone

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace CoreLib
open MetricCone Convexity
set_option warn.classDefReducibility false
universe u

theorem SubUnitFintype.nonempty_tow738040 (N : SubUnitFintype.{0} ℤ) (h : N.Struct8) :
    ∃ T : Closed2, Nonempty (N.Eq2 T.toSubUnitFintype) :=
  (WeightEqIndWtEq.eq103 WeightEqIndWtEq.antitone_eqEq).elim fun r => ⟨WeightEqIndWtEq.fn182 r h, ⟨WeightEqIndWtEq.eqEqEq3 r h⟩⟩

namespace Closed2
variable {C : Closed2} {ι : Type} [Fintype ι] {S S' : C.Sub ι}

private theorem powerOf_pow_eq (φ : ℝ) : C.powerOf φ (C.o.pow ι) = C.toSubUnitFintype.shiftSubOne φ ι := C.fintypePowerOfOne φ ⟨_, C.mem_unit ι⟩

private theorem eq305 (hS : S ∈ C.C ι) (hS' : S' ∈ C.C ι) (h : ∀ φ : ℕ, C.window φ S = C.window φ S') : S = S' :=
  le_antisymm (le272 hS hS' fun φ => h φ ▸ le_sup_left) (le272 hS' hS fun φ => h φ ▸ le_sup_left)

private theorem window_powerOf_eq_powerOf_window_sub (t φ : ℝ) (hS : S ∈ C.C ι) : C.window φ (C.powerOf t S) = C.powerOf t (C.window (φ - t) S) :=
  C.powerOfEq t φ S hS

private theorem window_eq {φ : ℝ} (h : 0 ≤ φ) : C.window φ C.o = C.o := by
  rw [window, powerOf_pow_eq, sup_eq_left]
  simpa only [WeightEqIndWtEq.shiftSub_zero_eq_pow, LatticeSystem.Sub.pow_unit_eq2] using WeightEqIndWtEq.antitone_eq_gt_shiftSub (N := C.toSubUnitFintype) (ι := Unit) h
end Closed2

namespace ImpMonotoneLe
variable {T : Type} [Preorder T] (τ : ImpMonotoneLe T)

private theorem SubUnitZeroStruct.aux292 {τ : ImpMonotoneLe T} (P : τ.SubUnitZeroStruct) {C : Closed2} (e : P.N.Eq2 C.toSubUnitFintype) (l : T) :
    ∃ V ∈ C.C Unit, ∀ φ, e.Struct58 (P.U l ⊔ P.N.shiftSubOne φ Unit) (C.window φ V) := by
  have self : ∀ φ : ℝ, e.Struct58 (P.U l ⊔ P.N.shiftSubOne φ Unit) (e.e Unit ⟨_, P.gen.1 (l, φ)⟩).1 :=
    fun φ => ⟨P.gen.1 (l, φ), rfl⟩
  have step : ∀ φ φ' : ℝ, φ ≤ φ' → e.Struct58 (P.U l ⊔ P.N.shiftSubOne φ Unit)
      ((e.e Unit ⟨_, P.gen.1 (l, φ')⟩).1 ⊔ C.powerOf φ (C.o.pow Unit)) := fun φ φ' h => by
    have := (self φ').aux20 (e.struct_shiftSub φ)
    rwa [sup_assoc, sup_eq_right.2 (WeightEqIndWtEq.antitone_eq_gt_shiftSub h), ← Closed2.powerOf_pow_eq] at this
  obtain ⟨V, hV, h6⟩ := C.limit (fun n : ℕ => (e.e Unit ⟨_, P.gen.1 (l, n)⟩).1) (fun n => (self n).mem61)
    fun n => (self n).eq301 (step n (n + 1 : ℕ) (Nat.cast_le.2 n.le_succ))
  refine ⟨V, hV, fun φ => ?_⟩
  have := step φ ⌈φ⌉₊ (Nat.le_ceil φ)
  rwa [← h6, sup_assoc, sup_eq_right.2 (Closed2.powerOf_le_powerOf2 (Nat.le_ceil φ) Closed2.mem54)] at this

theorem SubUnitZeroStruct.nonempty5 {τ : ImpMonotoneLe T} (P : τ.SubUnitZeroStruct) {C : Closed2} (e : P.N.Eq2 C.toSubUnitFintype) :
    Nonempty τ.Real := by
  choose V mem hV using P.aux292 e
  refine ⟨{ C := C, U := V, mem := mem, mono := fun l l' h => ?_, eq72 := ?_, eqPowerOfSub := fun ϑ l => ?_,
            gen := e.gen (fun p => hV p.1 p.2) P.gen, value := fun φ ρ κ _ _ v l => ?_ }⟩
  · exact Closed2.le272 (mem l) (mem l') fun φ =>
      le_sup_left.trans ((hV l φ).mono (hV l' φ) (sup_le_sup_right (P.mono h) _))
  · have ho : P.U τ.o = P.N.o.pow Unit := by
      rw [← WeightEqIndWtEq.shiftSub_zero_eq_pow, ← P.eq72, neg_zero]
      exact le_antisymm (P.mono (τ.leLe 0 le_rfl _)) (P.mono (τ.zero8 _))
    refine Closed2.eq305 (mem _) (LatticeSystem.Sub.pow_unit_eq2 C.o ▸ Closed2.mem54) fun φ => (hV τ.o φ).eq301 ?_
    rw [ho, Closed2.window, Closed2.powerOf_pow_eq]
    simpa only [LatticeSystem.Sub.pow_unit_eq2] using e.struct_pow.aux20 (e.struct_shiftSub (ι := Unit) φ)
  · refine Closed2.eq305 (mem _) (C.fintypeMemPowerOf _ _ (mem l)) fun φ => (hV _ φ).eq301 ?_
    have := (hV l (φ - -ϑ)).shift ϑ
    rw [P.shift, show φ - -ϑ - ϑ = φ by ring, ← neg_neg ϑ, ← C.fintypePowerOfOne] at this
    rw [Closed2.window_powerOf_eq_powerOf_window_sub _ _ (mem l)]
    simpa only [neg_neg] using this
  · have mul_mul_div_le_div : ∀ {M : LatticeSystem.{0} ℤ} (U : κ → M.Sub Unit) (O : M.Sub Unit),
        (LatticeSystem.Sub.fn46 v fun i => U i ⊔ O) ⊔ O.pow ρ = LatticeSystem.Sub.fn46 v U ⊔ O.pow ρ := fun U O => by
      rw [WeightEqIndWtEq.aux247, sup_assoc]
      exact congrArg _ (sup_eq_right.2 (Finset.sup_le fun i _ => WeightEqIndWtEq.along_le_pow _ O))
    have := (SubUnitFintype.Eq2.Struct58.aux247 v (fun i => hV (l i) φ) (e.struct_shiftSub φ)).fn269
    simp only [Closed2.window, Closed2.powerOf_pow_eq] at this ⊢
    rw [← WeightEqIndWtEq.shiftSub_unit_pow_eq (ι := ρ), ← WeightEqIndWtEq.shiftSub_unit_pow_eq (ι := ρ), mul_mul_div_le_div, mul_mul_div_le_div, WeightEqIndWtEq.shiftSub_unit_pow_eq, WeightEqIndWtEq.shiftSub_unit_pow_eq] at this
    rw [this, P.value]

namespace Real
variable {τ} (R : τ.Real)

private theorem eq111 {l l' : T} (h : AntisymmRel (· ≤ ·) l l') : R.U l = R.U l' :=
  le_antisymm (R.mono h.1) (R.mono h.2)

private theorem eq_gt_window_eq {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ ℤ) (l : κ → T) (φ : κ → ℝ)
    (l' : κ ⊕ κ → T) (h₁ : ∀ i, R.U (l' (.inl i)) = R.U (l i)) (h₂ : ∀ i, R.U (l' (.inr i)) = R.C.powerOf (φ i) R.C.o) :
    (LatticeSystem.Sub.fn46 v fun i => R.C.window (φ i) (R.U (l i))) = LatticeSystem.Sub.fn46 (Matrix.fromCols v v) fun i => R.U (l' i) := by
  simp only [WeightEqIndWtEq.fromCols_eq, h₁, h₂, Closed2.window, WeightEqIndWtEq.aux247, LatticeSystem.Sub.pow_unit_eq2]

private theorem eq_eq8 {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ ℤ) {l l' : κ → T}
    (hl : (LatticeSystem.Sub.fn46 v fun i => R.U (l i)) ∈ R.C.L ρ) (hl' : (LatticeSystem.Sub.fn46 v fun i => R.U (l' i)) ∈ R.C.L ρ)
    (h : ∀ φ, τ.r φ v l = τ.r φ v l') :
    R.C.toSubUnitFintype.fn269 (LatticeSystem.Sub.fn46 v fun i => R.U (l i)) = R.C.toSubUnitFintype.fn269 (LatticeSystem.Sub.fn46 v fun i => R.U (l' i)) :=
  tendsto_nhds_unique (Closed2.tendsto_eq_gt_window_atTop hl)
    ((Closed2.tendsto_eq_gt_window_atTop hl').congr fun φ => by rw [R.value, R.value, h])
end Real

theorem Real.app_eq7 {τ : ImpMonotoneLe T} (R : τ.Real) {Γ : Type} [Group Γ] (ψ : Γ → T → T)
    (one : ∀ l, AntisymmRel (· ≤ ·) (ψ 1 l) l)
    (mul : ∀ g h l, AntisymmRel (· ≤ ·) (ψ (g * h) l) (ψ g (ψ h l)))
    (base : ∀ g, AntisymmRel (· ≤ ·) (ψ g τ.o) τ.o)
    (shift : ∀ g ϑ l, AntisymmRel (· ≤ ·) (ψ g (τ.sh ϑ l)) (τ.sh ϑ (ψ g l)))
    (val : ∀ g φ {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ ℤ) (l : κ → T),
      τ.r φ v (fun i => ψ g (l i)) = τ.r φ v l) :
    ∃ a : R.C.SysAction Γ, ∀ g l, a.app g (R.U l) = R.U (ψ g l) := by
  have h8 : ∀ g t l, R.U (ψ g (τ.sh (-t) l)) = R.C.powerOf t (R.U (ψ g l)) := fun g t l => by
    rw [R.eq111 (shift g _ l), R.eqPowerOfSub, neg_neg]
  have h6 : ∀ t φ l, R.C.window (φ + t) (R.C.powerOf t (R.U l)) = R.C.powerOf t (R.C.window φ (R.U l)) := fun t φ l => by
    rw [Closed2.window_powerOf_eq_powerOf_window_sub _ _ (R.mem l), add_sub_cancel_right]
  obtain ⟨a, ha⟩ := R.C.app_eq7 (fun p : T × ℝ => R.C.window p.2 (R.U p.1)) R.gen (fun g p => (ψ g p.1, p.2))
    (fun p => by simp only [R.eq111 (one p.1)]) (fun g h p => by simp only [R.eq111 (mul g h p.1)])
    (fun g ρ κ _ _ v α fn94 => by
      let l : κ ⊕ κ → T := Sum.elim (fun i => (α i).1) fun i => τ.sh (-(α i).2) τ.o
      have e₁ := R.eq_gt_window_eq v (fun i => (α i).1) (fun i => (α i).2) l (fun _ => rfl)
        fun i => by simp only [l, Sum.elim_inr, R.eqPowerOfSub, neg_neg, R.eq72]
      have e₂ := R.eq_gt_window_eq v (fun i => ψ g (α i).1) (fun i => (α i).2) (fun i => ψ g (l i)) (fun _ => rfl)
        fun i => by simp only [l, Sum.elim_inr, h8, R.eq111 (base g), R.eq72]
      rw [e₁, e₂]
      exact R.eq_eq8 _ (e₂ ▸ R.C.toSubUnitFintype.mem10 fn94 fun i => R.gen.1 (_, _))
        (e₁ ▸ R.C.toSubUnitFintype.mem10 fn94 fun i => R.gen.1 (_, _)) fun φ => val g φ _ l)
    ⟨(τ.o, 0), by rw [R.eq72, Closed2.window_eq le_rfl], fun g => by
      simp only [R.eq111 (base g), R.eq72, Closed2.window_eq le_rfl]⟩
    fun t p => ⟨(τ.sh (-t) p.1, p.2 + t), by simp only [R.eqPowerOfSub, neg_neg, h6], fun g => by simp only [h8, h6]⟩
  refine ⟨a, fun g l => Closed2.eq305 (a.mem g _ (R.mem l)) (R.mem _) fun φ => ?_⟩
  rw [← ha g (l, φ), Closed2.window, Closed2.window, a.sup g _ (R.mem l) _ (R.C.fintypeMemPowerOf _ _ Closed2.mem54),
    a.powerOf g _ _ Closed2.mem54, a.o]
end ImpMonotoneLe

end CoreLib
