import Arithmetic.CoreLib.ModP.DistPushforwardEqAverageLe
import Arithmetic.CoreLib.ModP.DistCondProjSmulOfRVOfExistsAbs
import Arithmetic.NSDef.PowLeLam
import Arithmetic.CoreLib.ModP.DistCondProjEqGtOfAbsPrimeWindow
import Arithmetic.CoreLib.ModP.Defs2
import Arithmetic.CoreLib.ModP.OneLeExpDivAnd

section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace CoreLib.ModP.NSImpImp2
variable [Arithmetic2.NSDef.Def2]
open MetricCone
variable {A : GlobalSystem} {d : DegreeFn A} {C : ℝ} {n C₀ : ℕ}
theorem _root_.Arithmetic2.NSDef.predImp17 {s : Sc} {𝒮 : Arithmetic2.NSDef.fn2 A n C₀ s} {x} {z ε ε' D D' : ℝ} (h : Arithmetic2.NSDef.PredImpExistsIsRatAdd d 𝒮 x z ε D) (hε : ε ≤ ε')
    (hD : D ≤ D') : Arithmetic2.NSDef.PredImpExistsIsRatAdd d 𝒮 x z ε' D' := fun L hL =>
  let ⟨y, hy, hl⟩ := h L hL
  ⟨y, hy.mono le_rfl hD, hl.mono hε hε⟩
variable (hA : Struct65 d C) (h₀ : 10 ≤ C₀)
include hA h₀
theorem _root_.Arithmetic2.NSDef.predImp_of_abs_omega
    [Arithmetic2.NSDef.Pred12 (n : ℝ)] [Arithmetic2.NSDef.Pred12 (C₀ : ℝ)] : ∀ᶠ s : Sc in Arithmetic2.NSDef.abs5, ∀ (𝒮 : Arithmetic2.NSDef.fn2 A n C₀ s) x (y : A.M.F) (L : Omega → ℤ) (z ς e ε D : ℝ),
    (∀ p, Eqv (x p) ∧ Le (x p) (ofRV (𝒮 p).W)) → s.logDefFilter n C₀ ≤ z → Pred45 s.J z L → IsRat d y ((Arithmetic2.NSDef.fn284 s) + 1) D →
    Arithmetic2.NSDef.Eq20 𝒮 ς e y x L → ς ≤ ε → e + s.lamInvPow 1 ≤ ε → Arithmetic2.NSDef.PredImpExistsIsRatAdd d 𝒮 x z ε D := by
  filter_upwards [Arithmetic2.NSDef.add_lamInv_of_abs_omega (A := A) (n := n) h₀ 1 (Arithmetic2.NSDef.fn261 (by intro _ _; omega)),
    Arithmetic2.NSDef.pred_of_abs_omega n (C₀ := C₀) (by omega)]
    with s imp2 fn218 𝒮 x y L z ς e ε D hx hz hL hy hl x2 he L' hL'
  obtain ⟨g, hg⟩ := hL.conj hL'
  exact ⟨g • y, hy.g hA g,
    (imp2 𝒮 ς e _ x _ L' hx (fn218 z L' hz hL') hg (hl.g (fun p => (hx p).1) hL.loc2 g)).mono x2 he⟩
theorem _root_.Arithmetic2.NSDef.eq_add_abs (C₁ : ℕ)
    [Arithmetic2.NSDef.Pred12 (n : ℝ)] [Arithmetic2.NSDef.Pred12 (C₀ : ℝ)] [Arithmetic2.NSDef.Pred12 (C : ℝ)] (h6 : 30 * C₁ + 79 ≤ Arithmetic2.NSDef.Def2.be) : ∃ C' : ℕ, C' = 30 * C₁ + 77 ∧ (∀ᶠ s : Sc in Arithmetic2.NSDef.abs5, ∀ (𝒮 : Arithmetic2.NSDef.fn2 A n C₀ s) (j : ℕ) (α z ς e ε D : ℝ) (L : Omega → ℤ)
    (w : A.M.F) (u : ∀ p, (𝒮 p).W.M.F), j < n → α ∈ Set.Icc (0 : ℝ) 1 → s.logDefFilter n C₀ ≤ z → Pred45 s.J z L →
    IsRat d w (s.lam ^ C₁) D → D ≤ 2 * s.J ^ 2 → (AlmostAll ς fun p => dist (A.pushforwardEqRes p.1 w) ((𝒮 p).fn271 (u p)) ≤ e) →
    (∀ p E, IsUniformEqGtAnd s E L → dist (condProj L (u p)) ((𝒮 p).T.addOne2 j α E) ≤ s.lamInvPow 1) →
    ς + s.lamInvPow 1 ≤ ε → e + 4 * s.lamInvPow 1 ≤ ε → ε ≤ 1 / 2 →
    Arithmetic2.NSDef.PredImpExistsIsRatAdd d 𝒮 (fun p => (𝒮 p).T.addOne2 j α) z ε (D + s.lam ^ C')) := by
  obtain ⟨C', x3, x4⟩ := Arithmetic2.NSDef.add_and_abs (n := n) hA h₀ (C₁ + 1) (Arithmetic2.NSDef.fn261 (by intro _ _; omega))
  refine ⟨C', by omega, ?_⟩
  filter_upwards [x4,
    Arithmetic2.NSDef.isRat_add_one_and_of_abs_omega (n := n) hA h₀ 1 (Arithmetic2.NSDef.fn261 (by intro _ _; omega)),
    Arithmetic2.NSDef.predImp_of_abs_omega (n := n) hA h₀,
    Arithmetic2.NSDef.pred_of_abs_omega n (C₀ := C₀) (by omega),
    Arithmetic2.NSDef.zero_lt_invPow_and_antitone_invPow_and,
    Arithmetic2.NSDef.zero_invPow_lam,
    Arithmetic2.NSDef.mul_pow_mul_invPow_add_one_le n 0 1 (Arithmetic2.NSDef.le247 (n : ℝ)),
    Arithmetic2.NSDef.le_lam 1 (Arithmetic2.NSDef.le204 (by norm_num))]
    with s x4 x5 h8 fn218 ⟨_, invPowDefDef, pos, anti⟩ hw hn hl 𝒮 j α z ς e ε D L w u hj hα hz hL x6 hD imp2 hu x2 he hε
  clear h6 x3
  have lamInvPow : s.lamInvPow (C₁ + 1) ≤ s.lamInvPow 1 := anti (by omega)
  have hw₀ : 0 ≤ logRatio (Arithmetic2.NSDef.invPow s) := by linarith [hw.divLeLogRatio, hw.pos]
  obtain ⟨w', h9, -, x7⟩ := x4 𝒮 L w _ D u hL.loc2 x6 (pow_le_pow_right₀ hl (by omega)) hD
  have lift : Arithmetic2.NSDef.Eq20 𝒮 (ς + s.lamInvPow 1) (e + 2 * s.lamInvPow 1) w' (fun p => (𝒮 p).T.addOne2 j α) L :=
    (imp2.eq_gt_and x7).mono (by linarith) fun p ⟨h₁, h₂⟩ E hE => by
      have h₃ := hu p E hE
      rw [← (𝒮 p).dist_eq_dist9] at h₃
      linarith [dist_triangle (A.pushforwardEqRes p.1 w') ((𝒮 p).fn271 (condProj L (u p))) ((𝒮 p).fn271 ((𝒮 p).T.addOne2 j α E))]
  have unit : √(n * logRatio (Arithmetic2.NSDef.invPow s)) ≤ 1 := by
    have h₁ : (Arithmetic2.NSDef.invPowDefDef s) 1 ≤ 1 := by simpa [Arithmetic2.NSDef.invPowDefDef] using invPowDefDef (Nat.zero_le 1)
    have h₂ : n * logRatio (Arithmetic2.NSDef.invPow s) ≤ n * (Arithmetic2.NSDef.invPowDefDef s) 2 := by gcongr; exact hw.logRatio_le
    rw [pow_zero, mul_one] at hn
    exact Real.sqrt_le_one.2 (by linarith)
  obtain ⟨y, hy, hlift⟩ := x5 𝒮 _ _ _ _ w' _ L (fun p E hE => ⟨((𝒮 p).T.one15 j hj α hα E hE).1,
    (nrm_addOne_le_sqrt _ hj hα hw₀ hE).trans unit, ((eqvIs_addOne _ hj hα).inPolar E hE).average⟩) (fn218 z L hz hL) (by linarith)
    (by linarith [pos 1]) h9 lift
  exact h8 𝒮 _ y L z _ _ ε _ (fun p => ⟨(eqvIs_addOne _ hj hα).eqv, addOne_ofRV _ hj hα⟩) hz hL hy hlift x2 (by linarith)
end CoreLib.ModP.NSImpImp2
