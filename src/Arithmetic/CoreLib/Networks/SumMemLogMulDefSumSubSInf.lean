module

public import Arithmetic.CoreLib.Networks.IsCompactMemAbsMem
public import Arithmetic.CoreLib.Networks.SInfSmulEqSInf
import Arithmetic.CoreLib.Networks.SumMemLogMulSubTov412880Le

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace CoreLib.Networks
variable {V P : Type} {X Y : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [∀ v, Fintype (Y v)]

theorem sum_mem_log_mul_defSum_tensorProd_sub (C : SetFlatClosed) {T : (∀ v, X v) → ℚ} (hT : Integral T) (h0 : T ≠ 0) (y : V → Plane) (t : V)
    (A : Finset (X t)) (hA : ∀ x, T x ≠ 0 → x t ∈ A) {h6 j h G : ℝ} (h8 : 0 < h6) (hj : 0 ≤ j)
    (hG : Flat.halfPerimeter y ≤ G) (h9 : 0 < G) (i1 : Imp T y (C.F.val (defSumLogStruct T y) - h6) (Real.log A.card - j))
    (hh : ∀ a, open Classical in ∑ x with x t = a, |(T x : ℝ)| ≤ Real.exp h)
    (S : Finset ℕ) (hS : ∀ ℓ ∈ S, ℓ.Prime) (z : ℕ → FinImpFinsetFinImp V) :
    ∑ ℓ ∈ S, Real.log ℓ * (C.F.val (defSumLogStruct (tensorProd T (z ℓ).fn161) y) - absExistsZero C.F.toImpZeroImp ℓ G (tensorProd T (z ℓ).fn161) y) ≤
      h + j := by
  have _ : Nonempty V := ⟨t⟩
  obtain ⟨w, hw⟩ := FinImpFinsetFinImp.eq85 fun ℓ : S => z ℓ
  obtain ⟨ord, x2, ht⟩ := NSSumMemLog.injective_ord_and_ne t
  have e3 : NSSumMemLog.ExistsImpFintypeImpExistsImp (tensorProd T w.fn161) y ord (h + 0) (j + 0)
      {F | C.F.val (defSumLogStruct (tensorProd T w.fn161) y) - h6 ≤ F.val (defSumLogStruct (tensorProd T w.fn161) y)} := by
    refine (NSSumMemLog.existsImp_ord x2 ht A hA (fun F hF => i1 F ?_) hh).tensorProd (NSSumMemLog.existsImp_ord_zero x2 w) h0 w.ne_zero47
    rw [Set.mem_ofPred_eq, C.F.mul _ _ y h0 w.ne_zero47, F.mul _ _ y h0 w.ne_zero47, NSSumMemLog.defSum_eq_defSum F C.F] at hF
    linarith
  rw [add_zero, add_zero] at e3
  refine le_trans (sum_le_sum fun ℓ hℓ => mul_le_mul_of_nonneg_left ?_ (Real.log_natCast_nonneg ℓ))
    (e3.sum_mem_log_mul_sub_tov412880_le C (hT.tensorProd w.integral3) (tensorProd_ne_zero h0 w.ne_zero47) h8 hj hG h9 hS)
  exact NSSumMemLog.sub_tensorProd_le_sub (hS ℓ hℓ) ((C.F.eq_halfPerimeter y).trans_le hG) h9 hw h0 ⟨ℓ, hℓ⟩

theorem struct2 (C : SetFlatClosed) [Nonempty V] {ℓ : ℕ} (hℓ : ℓ.Prime) (y : V → Plane) {G : ℝ} (hG : Flat.halfPerimeter y ≤ G)
    (h9 : 0 < G) : Struct8 C.F.toImpZeroImp ℓ G y := by
  intro z
  let one : (V → Unit) → ℚ := allEq univ
  have h10 : ∀ x, one x = 1 := fun x => by simp [one, allEq]
  have i1 : Imp one y (C.F.val (defSumLogStruct one y) - 1) (Real.log (univ : Finset Unit).card - 0) := fun F _ => by
    simpa using fintypeDecidable_allEq_eq_one (M := Unit) F univ_nonempty y
  have hA := sum_mem_log_mul_defSum_tensorProd_sub C (integral_allEq_eq _) (allEq_eq_ne_zero _) y (Classical.arbitrary V) univ (fun _ _ => mem_univ _)
    (h := 0) one_pos le_rfl hG h9 i1 (fun a => by simp [allEq]) {ℓ} (by simpa) fun _ => z
  have he : ExistsImpAndExistsImpTheoremImp (tensorProd one z.fn161) z.fn161 :=
    ExistsImpAndExistsImpTheoremImp.existsImp12 (fun _ => Equiv.punitProd _) fun x => by simp [tensorProd, h10]
  have hd := NSSumMemLog.sub_eq_sub7 hℓ ((C.F.eq_halfPerimeter y).trans_le hG) h9 he z.ne_zero47
  rw [sum_singleton, add_zero, ← NSSumMemLog.sub2, hd, NSSumMemLog.sub2] at hA
  exact sub_nonpos.1 (nonpos_of_mul_nonpos_right hA (Real.log_pos (by exact_mod_cast hℓ.one_lt)))

theorem sum_mem_log_mul_defSum_sub_sInf (C : SetFlatClosed) {T : (∀ v, X v) → ℚ} (hT : Integral T) (h0 : T ≠ 0) (y : V → Plane) (t : V)
    (A : Finset (X t)) (hA : ∀ x, T x ≠ 0 → x t ∈ A) {h6 j h G : ℝ} (h8 : 0 < h6) (hj : 0 ≤ j)
    (hG : Flat.halfPerimeter y ≤ G) (h9 : 0 < G) (i1 : Imp T y (C.F.val (defSumLogStruct T y) - h6) (Real.log A.card - j))
    (hh : ∀ a, open Classical in ∑ x with x t = a, |(T x : ℝ)| ≤ Real.exp h)
    (S : Finset ℕ) (hS : ∀ ℓ ∈ S, ℓ.Prime) :
    ∑ ℓ ∈ S, Real.log ℓ * (C.F.val (defSumLogStruct T y) - sInfAbsExistsFinImpEq C.F.toImpZeroImp ℓ G T y) ≤ h + j := by
  refine le_of_forall_pos_le_add fun δ hδ => ?_
  obtain ⟨ε, hε, hεδ⟩ := exists_pos_mul_lt hδ (∑ ℓ ∈ S, Real.log ℓ)
  have hz (ℓ : ℕ) : ∃ z : FinImpFinsetFinImp V, absExistsZero C.F.toImpZeroImp ℓ G (tensorProd T z.fn161) y - C.F.val (defSumLogStruct z.fn161 y) <
      sInfAbsExistsFinImpEq C.F.toImpZeroImp ℓ G T y + ε := by
    obtain ⟨_, ⟨z, rfl⟩, hz⟩ := Real.lt_sInf_add_pos
      (s := {r | ∃ z : FinImpFinsetFinImp V, r = absExistsZero C.F.toImpZeroImp ℓ G (tensorProd T z.fn161) y - C.F.val (defSumLogStruct z.fn161 y)})
      ⟨_, ⟨0, Fin.elim0, Fin.elim0⟩, rfl⟩ hε
    exact ⟨z, hz⟩
  choose z hz using hz
  have hsum : ∑ ℓ ∈ S, Real.log ℓ * (C.F.val (defSumLogStruct T y) - sInfAbsExistsFinImpEq C.F.toImpZeroImp ℓ G T y) ≤ ∑ ℓ ∈ S, (Real.log ℓ *
      (C.F.val (defSumLogStruct (tensorProd T (z ℓ).fn161) y) - absExistsZero C.F.toImpZeroImp ℓ G (tensorProd T (z ℓ).fn161) y) + Real.log ℓ * ε) := by
    refine sum_le_sum fun ℓ _ => ?_
    rw [← mul_add, C.F.mul _ _ y h0 (z ℓ).ne_zero47]
    exact mul_le_mul_of_nonneg_left (by linarith [hz ℓ]) (Real.log_natCast_nonneg ℓ)
  rw [sum_add_distrib, ← sum_mul] at hsum
  linarith [sum_mem_log_mul_defSum_tensorProd_sub C hT h0 y t A hA h8 hj hG h9 i1 hh S hS z]

def _root_.CoreLib.SetFlatClosed.fn204 (C : SetFlatClosed) [Nonempty V] {ℓ : ℕ} (hℓ : ℓ.Prime) (y : V → Plane)
    (hy : 0 < Flat.halfPerimeter y) : ImpFintypeImp V :=
  Networks.fn204 hℓ (C.F.eq_halfPerimeter y).le hy (struct2 C hℓ y le_rfl hy)

end CoreLib.Networks
