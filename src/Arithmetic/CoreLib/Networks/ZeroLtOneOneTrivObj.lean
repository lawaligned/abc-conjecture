module

public import Arithmetic.CoreLib.Networks.EqOptionTrivObjEqvEq
public import Arithmetic.CoreLib.Networks.BoolAbbrevFinset
import Arithmetic.CoreLib.Networks.Lemmas10
import Arithmetic.CoreLib.Networks.NormZeroPlaneNorm
import Arithmetic.CoreLib.Networks.EqOptionMovePullbackEqv
import Arithmetic.CoreLib.Networks.EqAbsInlEq

@[expose] public section

open Finset Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace CoreLib.Networks

private theorem field176 {ι : Type} [Finite ι] {x : ι → VarPath BitIdx} (hx : ∀ i, (x i).PosPath) :
    ∀ᶠ I in atTop, ∀ i, field45 I (x i) :=
  eventually_all.2 fun i => let ⟨J, tendstoAtTop⟩ := (hx i).1
    (eventually_ge_atTop J).mono fun _ hI => field45.mono ⟨hx i, tendstoAtTop⟩ hI

variable {F : Flat} {r : FintypeImpTagNamespace (VarPath BitIdx) (VarPath BitIdx)} (h : FinsetBitIdxFintype F r)
include h

theorem FinsetBitIdxFintype.move {ι κ : Type} [Fintype ι] [Fintype κ] (b : κ → Tag (VarPath BitIdx)) (a : ι → Tag (VarPath BitIdx))
    (m : Matrix κ ι ℚ) (g : Equiv.Perm (Sample BitIdx)) (hb : ∀ k, (b k).c.PosPath) (ha : ∀ i, (a i).c.PosPath)
    (hg : IsRenaming g) :
    r.N (Tag.map (VarPath.move g) ∘ b) (Tag.map (VarPath.move g) ∘ a) m = r.N b a m := by
  obtain ⟨J, tendstoAtTop⟩ := hg
  obtain ⟨I, hI, hb, ha⟩ := ((eventually_ge_atTop J).and ((field176 hb).and (field176 ha))).exists
  have hg := renaming2 tendstoAtTop hI
  refine NNReal.coe_injective (tendsto_nhds_unique (h I _ _ m (fun k => (hb k).move hg) fun i => (ha i).move hg)
    ((h I b a m hb ha).congr fun j => ?_))
  obtain ⟨e, he⟩ := eq_eq9 hg j
  refine Eq.trans ?_ (eqGt_eq_gt_pullback F e ..)
  exact le_antisymm
    ((eqGt38 (fun _ => (NSEqSumEq.eqOption_move_pullback_eqv he _).2.up le_rfl) (fun _ => (NSEqSumEq.eqOption_move_pullback_eqv he _).2.up le_rfl) m).le257 F
      one_pos)
    ((eqGt38 (fun _ => (NSEqSumEq.eqOption_move_pullback_eqv he _).1.up le_rfl) (fun _ => (NSEqSumEq.eqOption_move_pullback_eqv he _).1.up le_rfl) m).le257 F
      one_pos)

private theorem FinsetBitIdxFintype.zero_lt_oneOne_trivObj {I : Finset BitIdx} {x : VarPath BitIdx} (hx : field45 I x) (y : ℝ≥0) (β : ℝ) :
    0 < r.one_one ⟨VarPath.trivObj, 0⟩ ⟨aux48 x y, β⟩ := by
  obtain ⟨q, ξ, r', hr', -, hN⟩ := h.eq26 I (fun _ => x) (fun _ => hx.1) hx.tameAnd4
  have h₁ := hN (fun _ : Unit => (true, 0, 0)) (fun _ : Unit => (true, y, β)) 1
  have h₂ := hr'.struct.col (fun _ : Unit => ⟨((0 : ℝ≥0) : ℝ) • ξ true, 0⟩) (fun _ : Unit => ⟨(y : ℝ) • ξ true, 0⟩) 1 β
  have h₃ := hr'.pair ((y : ℝ) • ξ true) (((0 : ℝ≥0) : ℝ) • ξ true)
  have h₀ : aux48 x ((0 : ℝ≥0) : ℝ) = VarPath.trivObj := ite_eq_left le_rfl
  simp only [Function.comp_def, Tag.up, zero_add] at h₂
  rw [FintypeImpMatrix.one_one, ← h₀, h₁, h₂]
  exact mul_pos (Real.exp_pos _) ((Real.exp_pos _).trans_eq h₃.symm)

private theorem FinsetBitIdxFintype.zero_lt_eqGt {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Nonempty ρ] [Fintype κ]
    {s : ImpImp4 BitIdx ρ κ} {I : Finset BitIdx} (hs : s.AndAnd (field45 I)) {a : ℝ} (ha : 0 ≤ a) : 0 < eqGtTrivObj r s a := by
  classical
  obtain ⟨k⟩ := ‹Nonempty ρ›
  obtain ⟨i, hi⟩ := hs.2 k
  let p : Matrix Unit ρ ℚ := .of fun _ k' => if k' = k then 1 else 0
  let q : Matrix κ Unit ℚ := .of fun i' _ => if i' = i then 1 else 0
  let v : Matrix ρ κ ℚ := s.v.map (↑)
  have e : (1 : Matrix Unit Unit ℚ) = (p * v : Matrix Unit κ ℚ) * q := by
    ext
    simp [p, q, v, Matrix.mul_apply, hi]
  refine (h.zero_lt_oneOne_trivObj (hs.1 i) ⟨a, ha⟩ (a * s.β i)).trans_le ?_
  rw [FintypeImpMatrix.one_one, e]
  refine NNReal.coe_le_coe.2 ((r.col _ (fun i => ⟨aux48 (s.x i) a, a * s.β i⟩) _ _ q fun i' _ hq => ?_).trans
    (r.row _ _ _ _ p fun _ _ _ => le_rfl))
  obtain rfl : i' = i := (ite_ne_right_iff.1 hq).1
  exact le_rfl

theorem FinsetBitIdxFintype.eq21 (hF : F.Pred35) {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Nonempty ρ] [Fintype κ]
    (s : ImpImp4 BitIdx ρ κ) (I : Finset BitIdx) (E : Finset ℝ) (hs : s.AndAnd (Local2 I E)) {L : ℝ} (hL : 0 < L) :
    Tendsto (fun j => (eqGtG_nonneg F.toImpZeroImp (absInlFalse6 E j L)).sSupAbsExistsImpZero (eq21 s I E j) (absInlFalse5 s I E j) - L * fn83 I j) hyperfilterDefFinsetBit
      (𝓝 (L * Real.log (eqGtTrivObj r s (1 / L)))) := by
  have hon (i) : field45 I (s.x i) := ⟨(hs.1 i).1, (hs.1 i).2.1⟩
  have hpos := h.zero_lt_eqGt ⟨hon, hs.2⟩ (one_div_pos.2 hL).le
  have hE : ∀ e ∈ E, 0 < e := (hs.1 (hs.2 (Classical.arbitrary ρ)).choose).2.2.1
  have hP : Tendsto (fun j => (NSEqSumEq.eqGtEqEq s I j L fun i => existsMemZeroFilter (s.x i)).ex F L) hyperfilterDefFinsetBit (𝓝 (eqGtTrivObj r s (1 / L))) :=
    (h I (fun _ : ρ => ⟨VarPath.trivObj, 0⟩) (fun i => ⟨aux48 (s.x i) (1 / L), 1 / L * s.β i⟩) _ (fun _ => field_trivObj2 I)
      fun i => (hon i).aux48 _).congr fun j => (NSEqSumEq.eqGt_eq_gt_existsMem_eq_eqGt_one I j F hL hF fun i => (hon i).1.1).symm
  have hR : Tendsto (fun j => (∑ e ∈ E, e) * logRatio j) hyperfilterDefFinsetBit (𝓝 0) := by
    simpa using (NSEq4.tendsto_logRatio_zero.const_mul (∑ e ∈ E, e)).mono_left Nat.hyperfilter_le_atTop
  have h6 := hP.mul ((hR.mul_const (7 * (Real.log (Fintype.card κ) + Real.log (Fintype.card ρ)) +
    Real.pi * Real.log (Fintype.card κ))).div_const L).rexp
  rw [zero_mul, zero_div, Real.exp_zero, mul_one] at h6
  have hW : Tendsto (fun j => (NSEqSumEq.eqAbsInlEq s I E j L).ex F L) hyperfilterDefFinsetBit (𝓝 (eqGtTrivObj r s (1 / L))) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le hP h6 (fun j => NSEqSumEq.eqGt_eq_gt_existsMem I j F hL fun i => (hs.1 i).2.2)
      fun j => NSEqSumEq.eqAbs_le_eqGt_eq I j F hL (fun i => (hon i).1.1) hE
        (mul_nonneg (sum_nonneg fun e he => (hE e he).le) (NSEq4.zero_lt_logRatio j).le) fun e he =>
        mul_le_mul_of_nonneg_right (single_le_sum (fun e he => (hE e he).le) he) (NSEq4.zero_lt_logRatio j).le
  refine ((hW.log hpos.ne').const_mul L).congr' ?_
  filter_upwards [hW.eventually_const_lt hpos] with j hj
  rw [Network.eq_exp_div F L fun h0 => hj.ne' (Network.eq_zero48 F L h0), Real.log_exp, mul_div_cancel₀ _ hL.ne']
  rfl

end CoreLib.Networks
