import Arithmetic.ExplicitBounds.ZeroZero.CardDepBoolDepLePowAndCard
import Arithmetic.ExplicitBounds.ZeroZero.EqGtLevelZeroAnd
import Arithmetic.CoreLib.NSAbsFinEq.StructLamGeAbsExistsOne

open scoped NNReal BigOperators
noncomputable section
namespace ExplicitBounds2.ZeroZero2
open CoreLib CoreLib.NSAbsFinEq MetricCone Arithmetic2
open Arithmetic2.G (Struct4 bool)

private theorem le_smul_step_zero {L : Type*} [ValLattice L] (c : ℝ≥0) (x : RFiltration L) {S : L}
    (h : S ≤ x.step 0) : S ≤ (c • x).step 0 := by
  rcases eq_or_ne c 0 with rfl | hc
  · simp [MetricCone.zero_ge_zero_smul, RFiltration.zero_rFiltration_step_zero]
  · rwa [RFiltration.smul_step_step hc, zero_div]

private theorem le_step_zero {L : Type*} [ValLattice L] (x y : RFiltration L) {S : L}
    (hx : S ≤ x.step 0) (hy : S ≤ y.step 0) : S ≤ (x ⊞₂ y).step 0 := by
  simpa using (le_inf hx hy).trans (RFiltration.step_le_step_add2 x y 0 0)

private theorem sum_fin_eq_one (n c : ℕ) :
    ∑ j : Fin n, (if (j : ℕ) = c then (1 : ℝ) else 0) ≤ 1 := by
  rw [Finset.sum_boole]
  have h : (Finset.univ.filter fun j : Fin n => (j : ℕ) = c).card ≤ 1 :=
    Finset.card_le_one.2 fun i hi j hj =>
      Fin.ext ((Finset.mem_filter.1 hi).2.trans (Finset.mem_filter.1 hj).2.symm)
  exact_mod_cast h

variable {A : GlobalSystem} {d : DegreeFn A} {n : ℕ} {ι : Type}

private theorem eq_zero_eq_gt [DecidableEq ι] {dep : ι → ℕ} (r : Struct4 dep → ℝ≥0) (c : Struct4 dep)
    (s : Finset (Struct4 dep)) (hc : c ∉ s) :
    G.wt (n := n) dep 0 (fun b => if b ∈ insert c s then r b else 0) =
      r c • G.wt (n := n) dep 0 (Pi.single c 1) +
        G.wt (n := n) dep 0 (fun b => if b ∈ s then r b else 0) := by
  funext ⟨⟨β, x2⟩, j⟩
  by_cases hβ : β = c
  · subst hβ
    simp only [G.wt, Finset.mem_insert, true_or, ite_true, hc, ite_false, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul, Pi.single_eq_same, Pi.zero_apply]
    split_ifs <;> simp
  · simp only [G.wt, Finset.mem_insert, hβ, false_or, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Pi.single_apply, ite_false, Pi.zero_apply]
    split_ifs <;> simp

private theorem le_step_zero_of_exists_andLevel [DecidableEq ι] {K : LevelDefImp d n}
    {dep : ι → ℕ} [Fintype (Struct4 dep)] (h : K.LeZeroLt) (Z : bool dep → omegaImpVariable) (x : Struct4 dep →
        A.M.F)
    (r : Struct4 dep → ℕ) (N : ℕ) {e : ℝ} (he : 0 ≤ e)
    (hx : ∀ b, K.AndLevelMul Z (G.wt dep 0 (Pi.single b 1)) (x b) e 100 1)
    (hr : ∀ b, r b ≤ N) (s : Finset (Struct4 dep)) (hc : s.card * (N + 2) ≤ K.Q ^ 60) :
    ∃ y : A.M.F, K.AndLevelMul Z (G.wt dep 0 fun b => if b ∈ s then (r b : ℝ≥0) else 0) y
        (s.card * (N * e + 1)) 100 (s.card * (N + 2)) ∧
      ∀ S : A.M.Sub Unit, (∀ b ∈ s, S ≤ (x b).step 0) → S ≤ y.step 0 := by
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨0, ?_, fun S _ => by simp [RFiltration.zero_rFiltration_step_zero]⟩
    have hw : (G.wt (n := n) dep 0 fun _ => (0 : ℝ≥0)) = 0 := by
      funext q
      simp [G.wt]
    simpa [hw] using LevelDefImp.andLevel_zero h Z 100
  | @insert c s hcs ih =>
    rw [Finset.card_insert_of_notMem hcs] at hc
    obtain ⟨y, hy, hS⟩ := ih (by nlinarith)
    have h₁ : K.AndLevelMul Z ((r c : ℝ≥0) • G.wt dep 0 (Pi.single c 1)) ((r c : ℝ≥0) • x c)
        (N * e) 100 (N + 1) :=
      ((hx c).smul_mul2 h (r c)).mono h (by gcongr; exact_mod_cast hr c) le_rfl (by simpa using hr c)
    have hle : N + 1 + s.card * (N + 2) ≤ K.Q ^ 60 := by nlinarith
    refine ⟨(r c : ℝ≥0) • x c ⊞₂ y, ?_, fun S hS' => ?_⟩
    · rw [eq_zero_eq_gt (fun b => (r b : ℝ≥0)) c s hcs, Finset.card_insert_of_notMem hcs]
      refine (h₁.aux14 h hy hle).mono h (le_of_eq ?_) le_rfl (le_of_eq ?_)
      · push_cast
        ring
      · ring
    · exact le_step_zero _ _ (le_smul_step_zero _ _ (hS' c (Finset.mem_insert_self c s)))
        (hS S fun b hb => hS' b (Finset.mem_insert_of_mem hb))

private theorem sum_fin_abs_ge {dep : ι → ℕ} (N : ℕ) (t : Struct4 dep → ℝ≥0)
    (α : bool dep) :
    ∑ j : Fin n, |((((N : ℝ≥0) • G.wt dep 0 t) (α, j) : ℝ≥0) : ℝ) -
      (G.wt dep 0 (fun b => ((⌊(N : ℝ) * t b⌋₊ : ℕ) : ℝ≥0)) (α, j) : ℝ)| ≤ 1 := by
  refine (Finset.sum_le_sum fun j _ => ?_).trans (sum_fin_eq_one n (G.Struct4.eq40 α.1))
  obtain ⟨β, x2⟩ := α
  simp only [G.wt, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
  split_ifs
  · have h₁ := Nat.floor_le (by positivity : (0 : ℝ) ≤ N * t β)
    have h₂ := Nat.lt_floor_add_one ((N : ℝ) * t β)
    push_cast
    rw [abs_le]
    constructor <;> linarith
  all_goals simp

namespace PrimesFrameDep.RepStructDep
variable [Fintype ι] [DecidableEq ι] {K : LevelDefImp d n} {dep : ι → ℕ} {τ : ι → ℝ≥0}
  {a : PrimesFrameDep K dep τ} (V : a.RepStructDep)

theorem le_step_zero_of_exists_dist (h : K.LeZeroLt) (hs : ZeroLtDep K dep τ) (t : Struct4 dep → ℝ≥0)
    (ht : ∀ β, t β ≤ 1) :
    ∃ x' : A.M.F, dist (V.rep 0 t) x' ≤ K.fn171 10 ∧
      ∀ S : A.M.Sub Unit, (∀ β, S ≤ V.moveRepStep ⟨0, 0, Pi.single β 1, 0⟩) → S ≤ x'.step 0 := by
  have hQ := h.le7
  have h6 : Fintype.card (bool dep) ≤ K.Q ^ 15 := (card_depBool_dep_le_pow_and_card h hs).2.2
  have h8 : Fintype.card (Struct4 dep) ≤ K.Q ^ 15 := by
    rw [Fintype.card_prod, Fintype.card_bool] at h6
    omega
  set N : ℕ := K.Q ^ 20 with hN
  have hN1 : 1 ≤ N := h.one_le_pow4 20
  have h9 : (0 : ℝ) < N := by exact_mod_cast hN1
  have hc : (Fintype.card (Struct4 dep) + 1) * (N + 2) ≤ K.Q ^ 59 := by
    have x3 := h.mul_pow_le_pow3 (i := 15) (j := 16) (by norm_num)
    have h21 := h.mul_pow_le_pow3 (i := 20) (j := 21) (by norm_num)
    have x4 := h.one_le_pow4 15
    calc _ ≤ K.Q ^ 16 * K.Q ^ 21 := Nat.mul_le_mul (by omega) (by omega)
      _ = K.Q ^ 37 := by rw [← pow_add]
      _ ≤ K.Q ^ 59 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have h10 : (Finset.univ : Finset (Struct4 dep)).card * (N + 2) ≤ K.Q ^ 60 := by
    have := Nat.pow_le_pow_right (n := K.Q) (by omega) (show 59 ≤ 60 by norm_num)
    rw [Finset.card_univ]
    nlinarith
  let r : Struct4 dep → ℕ := fun b => ⌊(N : ℝ) * t b⌋₊
  have hr : ∀ b, r b ≤ N := fun b =>
    Nat.floor_le_of_le (mul_le_of_le_one_right h9.le (by exact_mod_cast ht b))
  have hx : ∀ b, K.AndLevelMul a.frame (G.wt dep 0 (Pi.single b 1)) (V.rep 0 (Pi.single b 1))
      (K.fn171 60) 100 1 := fun b =>
    (V.rep_spec 0 _ fun β => ⟨by simp, by rw [Pi.single_apply]; split_ifs <;> simp⟩).2.1
  obtain ⟨y, hy, x5⟩ := le_step_zero_of_exists_andLevel h a.frame
    (fun b => V.rep 0 (Pi.single b 1)) r N (h.zero_lt27 60).le hx hr Finset.univ h10
  simp only [Finset.mem_univ, ite_true, Finset.card_univ] at hy
  refine ⟨(N : ℝ≥0)⁻¹ • y, ?_, fun S hS => le_smul_step_zero _ _ (x5 S fun b _ => ?_)⟩
  ·
    have x6 := (V.rep_spec 0 t fun β => ⟨by simp, ht β⟩).2.1.smul_mul2 h N
    have eq37 :=
      (LevelDefImp.eqGt_level_zero_and (Z' := a.frame) h 1 a.locAnd (fun α => (a.size α).2) h6).2.1
    have hd := (abs_sub_le_iff.1 (x6.aux434 h eq37 hy (by norm_num) (by norm_num)
      (by nlinarith)).1).1
    set u := K.fn171 10
    have isHomogeneousSubOne2 : K.lamDefEq = (K.Q : ℝ) ^ 10 * u := by
      rw [h.pow_mul_eq (a := 10) (i := 0) rfl, LevelDefImp.zero_eq_lamDef]
    have hsum : ∑ α : bool dep, (∑ j : Fin n, |((((N : ℝ≥0) • G.wt dep 0 t) (α, j) : ℝ≥0) : ℝ) -
        (G.wt dep 0 (fun b => (r b : ℝ≥0)) (α, j) : ℝ)|) ^ 2 ≤ (K.Q : ℝ) ^ 15 := by
      refine (Finset.sum_le_sum fun α _ => pow_le_one₀ (Finset.sum_nonneg fun _ _ => abs_nonneg _)
        (sum_fin_abs_ge N t α)).trans ?_
      simpa using (show (Fintype.card (bool dep) : ℝ) ≤ (K.Q : ℝ) ^ 15 by exact_mod_cast h6)
    have hgd : NSEqGtExists.sqrtEqGt K.level ((N : ℝ≥0) • G.wt dep 0 t) (G.wt dep 0
        fun b => (r b : ℝ≥0)) ≤
        (K.Q : ℝ) ^ 18 * u := by
      refine (abs_le_of_sq_le_sq' ((NSEqGtExists.globalSystem107.2.2.2.2.2.2.1 K.level _
          _).trans ?_)
        (mul_pos (h.zero_lt_pow3 18) (h.zero_lt27 10)).le).2
      refine (mul_le_mul h.mul_le_div_mul_lamDef_pow hsum (by positivity) (by positivity)).trans ?_
      rw [isHomogeneousSubOne2]
      nlinarith [h.zero_lt_pow3 36, sq_nonneg u]
    have h11 : (N : ℝ) * K.fn171 60 = K.fn171 40 := by
      rw [hN, Nat.cast_pow]
      exact h.pow_mul_eq rfl
    have h14 : (K.Q : ℝ) ^ 15 * K.fn171 40 = K.fn171 25 := h.pow_mul_eq rfl
    have hcard : (Fintype.card (Struct4 dep) : ℝ) ≤ (K.Q : ℝ) ^ 15 := by exact_mod_cast h8
    have h15 : K.fn171 40 ≤ u := h.le256 (by norm_num)
    have h16 : K.fn171 25 ≤ u := h.le256 (by norm_num)
    have hu1 : 1 ≤ u := h.one_le25 (by norm_num)
    have x7 := mul_le_mul_of_nonneg_right
      (h.mul_pow_le_pow2 (i := 18) (j := 20) (by norm_num)) (by linarith : 0 ≤ u)
    have x4 := mul_le_mul_of_nonneg_right
      (h.mul_pow_le_pow2 (i := 15) (j := 20) (by norm_num)) (by linarith : 0 ≤ u)
    have h17 : (K.Q : ℝ) ^ 15 ≤ (K.Q : ℝ) ^ 15 * u :=
      le_mul_of_one_le_right (h.zero_lt_pow3 15).le hu1
    have h18 : u ≤ (K.Q : ℝ) ^ 15 * u := le_mul_of_one_le_left (by linarith) (h.one_le_pow2 15)
    have x8 := mul_le_mul_of_nonneg_right hcard
      (by linarith [h.zero_lt27 40] : (0 : ℝ) ≤ K.fn171 40 + 1)
    have h19 : (N : ℝ) = (K.Q : ℝ) ^ 20 := by rw [hN, Nat.cast_pow]
    have hdist : dist ((N : ℝ≥0) • V.rep 0 t) y ≤ (K.Q : ℝ) ^ 20 * u := by
      rw [h11] at hd
      linarith
    have hx0 : V.rep 0 t = (N : ℝ≥0)⁻¹ • ((N : ℝ≥0) • V.rep 0 t) := by
      rw [smul_smul, inv_mul_cancel₀ (by positivity), one_smul]
    rw [hx0, MetricCone.dist_smul_eq_mul_dist, NNReal.coe_inv, NNReal.coe_natCast, inv_mul_le_iff₀ h9, h19]
    exact hdist
  ·
    have h20 : V.moveRepStep ⟨0, 0, Pi.single b 1, 0⟩ =
        (V.rep 0 (Pi.single b 1)).step (V.level 0 (Pi.single b 1) 0) := by
      change (A.act.hom (a.move 0)).app Unit _ = _
      rw [a.move_eq]
      exact A.act.one Unit _
    have hl : (0 : ℝ) ≤ V.level 0 (Pi.single b 1) 0 := by
      simpa using (V.mulSqrtDefLe 0 (Pi.single b 1) 0).1
    exact (h20 ▸ hS b).trans ((V.rep 0 (Pi.single b 1)).anti hl)

end PrimesFrameDep.RepStructDep

end ExplicitBounds2.ZeroZero2
