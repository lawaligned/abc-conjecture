module

public import Arithmetic.CoreLib.ModP.DistPushforwardEqAverageLe
public import Arithmetic.CoreLib.ModP.DistCondProjSmulOfRVOfExistsAbs

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace CoreLib.ModP.NSImpImp2
open MetricCone

variable {A : GlobalSystem} {d : DegreeFn A} {C : ℝ} {n C₀ : ℕ}

theorem predImp17 {s : Sc} {𝒮 : fn2 A n C₀ s} {x} {z ε ε' D D' : ℝ} (h : PredImpExistsIsRatAdd d 𝒮 x z ε D) (hε : ε ≤ ε')
    (hD : D ≤ D') : PredImpExistsIsRatAdd d 𝒮 x z ε' D' := fun L hL =>
  let ⟨y, hy, hl⟩ := h L hL
  ⟨y, hy.mono le_rfl hD, hl.mono hε hε⟩

theorem one_le_expDiv_and {z : ℝ} (hz : 0 ≤ z) :
    1 ≤ expDivTheorem z ∧ z / 2 - 1 ≤ Real.log (expDivTheorem z) ∧ Real.log (expDivTheorem z) ≤ z / 2 := by
  have h₁ : 1 ≤ Real.exp (z / 2) := Real.one_le_exp (by linarith)
  have hQ : 1 ≤ expDivTheorem z := Nat.le_floor (by exact_mod_cast h₁)
  have hQ' : (1 : ℝ) ≤ expDivTheorem z := by exact_mod_cast hQ
  refine ⟨hQ, ?_, (Real.log_le_iff_le_exp (by linarith)).2 (Nat.floor_le (by linarith))⟩
  rw [Real.le_log_iff_exp_le (by linarith), Real.exp_sub, div_le_iff₀ (Real.exp_pos 1)]
  have h₂ : Real.exp (z / 2) < expDivTheorem z + 1 := Nat.lt_floor_add_one _
  nlinarith [Real.add_one_le_exp 1]

variable (hA : Struct65 d C) (h₀ : 10 ≤ C₀)
include hA h₀

theorem predImp_of_abs_omega : ∀ᶠ s : Sc in abs5, ∀ (𝒮 : fn2 A n C₀ s) x (y : A.M.F) (L : Omega → ℤ) (z ς e ε D : ℝ),
    (∀ p, Eqv (x p) ∧ Le (x p) (ofRV (𝒮 p).W)) → s.logDefFilter n C₀ ≤ z → Pred45 s.J z L → IsRat d y (s.t + 1) D →
    Eq20 𝒮 ς e y x L → ς ≤ ε → e + s.lamInvPow 1 ≤ ε → PredImpExistsIsRatAdd d 𝒮 x z ε D := by
  filter_upwards [add_lamInv_of_abs_omega (A := A) (n := n) h₀ 1, Pred45.fn218 n (C₀ := C₀) (by omega)]
    with s imp2 fn218 𝒮 x y L z ς e ε D hx hz hL hy hl x2 he L' hL'
  obtain ⟨g, hg⟩ := hL.conj hL'
  exact ⟨g • y, hy.g hA g,
    (imp2 𝒮 ς e _ x _ L' hx (fn218 z L' hz hL') hg (hl.g (fun p => (hx p).1) hL.loc2 g)).mono x2 he⟩

theorem eq_add_abs (C₁ : ℕ) : ∃ C' : ℕ, ∀ᶠ s : Sc in abs5, ∀ (𝒮 : fn2 A n C₀ s) (j : ℕ) (α z ς e ε D : ℝ) (L : Omega → ℤ)
    (w : A.M.F) (u : ∀ p, (𝒮 p).W.M.F), j < n → α ∈ Set.Icc (0 : ℝ) 1 → s.logDefFilter n C₀ ≤ z → Pred45 s.J z L →
    IsRat d w (s.lam ^ C₁) D → D ≤ 2 * s.J ^ 2 → (AlmostAll ς fun p => dist (A.pushforwardEqRes p.1 w) ((𝒮 p).fn271 (u p)) ≤ e) →
    (∀ p E, IsUniformEqGtAnd s E L → dist (condProj L (u p)) ((𝒮 p).T.addOne2 j α E) ≤ s.lamInvPow 1) →
    ς + s.lamInvPow 1 ≤ ε → e + 4 * s.lamInvPow 1 ≤ ε → ε ≤ 1 / 2 →
    PredImpExistsIsRatAdd d 𝒮 (fun p => (𝒮 p).T.addOne2 j α) z ε (D + s.lam ^ C') := by
  obtain ⟨C', x5⟩ := add_and_abs (n := n) hA h₀ (C₁ + 1)
  refine ⟨C', ?_⟩
  filter_upwards [x5, isRat_add_one_and_of_abs_omega (n := n) hA h₀ 1, predImp_of_abs_omega (n := n) hA h₀, Pred45.fn218 n (C₀ := C₀) (by omega),
    zero_lt_invPow_and_antitone_invPow_and, zero_invPow_lam, mul_pow_mul_invPow_add_one_le n 0 1, le_lam 1]
    with s x5 x6 h6 fn218 ⟨_, invPowDefDef, pos, anti⟩ hw hn hl 𝒮 j α z ς e ε D L w u hj hα hz hL x3 hD imp2 hu x2 he hε
  have lamInvPow : s.lamInvPow (C₁ + 1) ≤ s.lamInvPow 1 := anti (by omega)
  have hw₀ : 0 ≤ logRatio s.invPow := by linarith [hw.divLeLogRatio, hw.pos]
  obtain ⟨w', h8, -, x4⟩ := x5 𝒮 L w _ D u hL.loc2 x3 (pow_le_pow_right₀ hl (by omega)) hD
  have lift : Eq20 𝒮 (ς + s.lamInvPow 1) (e + 2 * s.lamInvPow 1) w' (fun p => (𝒮 p).T.addOne2 j α) L :=
    (imp2.eq_gt_and x4).mono (by linarith) fun p ⟨h₁, h₂⟩ E hE => by
      have h₃ := hu p E hE
      rw [← (𝒮 p).dist_eq_dist9] at h₃
      linarith [dist_triangle (A.pushforwardEqRes p.1 w') ((𝒮 p).fn271 (condProj L (u p))) ((𝒮 p).fn271 ((𝒮 p).T.addOne2 j α E))]
  have unit : √(n * logRatio s.invPow) ≤ 1 := by
    have h₁ : s.invPowDefDef 1 ≤ 1 := by simpa [Sc.invPowDefDef] using invPowDefDef (Nat.zero_le 1)
    have h₂ : n * logRatio s.invPow ≤ n * s.invPowDefDef 2 := by gcongr; exact hw.logRatio_le
    rw [pow_zero, mul_one] at hn
    exact Real.sqrt_le_one.2 (by linarith)
  obtain ⟨y, hy, hlift⟩ := x6 𝒮 _ _ _ _ w' _ L (fun p E hE => ⟨((𝒮 p).T.one15 j hj α hα E hE).1,
    (nrm_addOne_le_sqrt _ hj hα hw₀ hE).trans unit, ((eqvIs_addOne _ hj hα).inPolar E hE).average⟩) (fn218 z L hz hL) (by linarith)
    (by linarith [pos 1]) h8 lift
  exact h6 𝒮 _ y L z _ _ ε _ (fun p => ⟨(eqvIs_addOne _ hj hα).eqv, addOne_ofRV _ hj hα⟩) hz hL hy hlift x2 (by linarith)

theorem predImp_eq_gt_addOne (C₁ : ℝ) (κ : ℕ) : ∃ C' : ℕ, ∀ᶠ s : Sc in abs5, ∀ (𝒮 : fn2 A n C₀ s) (j k : ℕ), j < n → 5 ≤ k →
    k ≤ 2 * s.t ^ κ → ∀ α z ε₁ ε₂ D₁ D₂ : ℝ, 30 * s.logDefFilter n C₀ ≤ z → z ≤ C₁ * s.J → 1 / 2 ≤ α → α ≤ 1 →
    PredImpExistsIsRatAdd d 𝒮 (fun p => (𝒮 p).T.addOne2 j α) (z / 2 + s.logDefFilter n C₀) ε₁ D₁ →
    PredImpExistsIsRatAdd d 𝒮 (fun p => (𝒮 p).T.G j) (z - Real.log (expDivTheorem z)) ε₂ D₂ →
    k * (ε₁ + ε₂) ≤ √(logRatio s.invPow) / (16 * √n * √s.t) → D₁ ≤ s.J ^ 2 / 2 → D₂ ≤ s.J ^ 2 / 2 →
    PredImpExistsIsRatAdd d 𝒮 (fun p => (𝒮 p).T.addOne2 j (α - 1 / k)) z (ε₁ + ε₂ + 2 * s.invPow * √(logRatio s.invPow) / k + s.invPowDefDef (κ + 5))
      (D₁ + D₂ + s.fn75 * Real.log (expDivTheorem z) + s.lam ^ C') := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact ⟨0, .of_forall fun _ _ _ _ hj => absurd hj (Nat.not_lt_zero _)⟩
  obtain ⟨c₁, x5⟩ := isRat_lam_pow_add (n := n) hA h₀ C₁ κ
  obtain ⟨c₂, x6⟩ := eq_add_abs (n := n) hA h₀ 4
  refine ⟨c₁ + c₂ + 1, ?_⟩
  filter_upwards [x5, x6, of_abs_mul n (C₀ := C₀) (by omega), dist_condProj_eq_gt_of_abs_primeWindow n h₀ 1, Pred45.fn218 n (C₀ := C₀) (by omega),
    le_logDef_and_logDef_le_add_mul n (C₀ := C₀) (by omega), sqrt_logRatio_invPow_div hn κ, inv_div_le_sqrt, zero_invPow_lam, zero_le_one_add_div_sqrt_mul, mul_lamInv_one_le_invPow 16 (κ + 5), zero_lt_invPow_and_antitone_invPow_and,
    mul_pow_le_lam 2 κ, mul_lam_pow_le 2 c₁, mul_lam_pow_le (2 * C₁) 1, aux494, le254 8, zero_lt25 h₀]
    with s x5 x6 x7 hloc fn218 ⟨hΔ, _⟩ ⟨field64, _⟩ ⟨_, h6⟩ hw ⟨_, slope⟩ hti ⟨_, invPowDefDef, pos, _⟩ hκ hc₁ hC₁
      ⟨_, h8, x8⟩ ht x9 𝒮 j k hj hk h9 α z ε₁ ε₂ D₁ D₂ hz hzJ hα hα' h₁ h₂ hε x10 x11
  have hk' : (5 : ℝ) ≤ k := by exact_mod_cast hk
  have tendstoAtTop : 8 ≤ s.J := ht.trans (h8.trans x8)
  obtain ⟨hQ, -, x12⟩ := one_le_expDiv_and (show 0 ≤ z by linarith)
  have hk₀ : (0 : ℝ) ≤ 1 / k := by positivity
  have hk₁ : (1 : ℝ) / k ≤ 1 / 5 := by gcongr
  have m₁ : α - 1 / k ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have m₂ : (1 : ℝ) / k ∈ Set.Icc (0 : ℝ) 1 := ⟨hk₀, by linarith⟩
  have x13 := pred_toInt (J := s.J) (z := z / 2 + s.logDefFilter n C₀) (by linarith) (by linarith) 0
  have sY := pred_toInt (J := s.J) (z := z - Real.log (expDivTheorem z)) (by linarith) (by linarith) 1
  obtain ⟨x14, hg, x15⟩ := x7 z 0 1 hz fun h => zero_ne_one (congrArg Prod.snd h)
  choose g hg using fun v : Fin k => hg (fn144 k v) (by
    simpa [fn144] using (Nat.cast_le.2 v.2.le).trans (h9.trans hκ))
  choose E' x15 using x15
  choose E₁ E₂ isUniform imp2 hu using fun p => hloc p (𝒮 p).W ((𝒮 p).T.addOne2 j (α - 1 / k)) ((𝒮 p).T.addOne2 j (1 / k)) _ _
    (expDivTheorem z) (E' p) (eqvIs_addOne _ hj m₁) (eqvIs_addOne _ hj m₂) (addOne_ofRV _ hj m₁) (addOne_ofRV _ hj m₂) x13.loc2 sY.loc2
    (fn218 z _ (by linarith) x14) (x15 p).1 (x15 p).2.1 (x15 p).2.2
  obtain ⟨y₁, r₁, l₁⟩ := h₁ _ x13
  obtain ⟨y₂, r₂, l₂⟩ := h₂ _ sY
  obtain ⟨w, x3, x4⟩ := x5 𝒮 j k (expDivTheorem z) α ε₁ ε₂ D₁ D₂ ⟨_, _, x13.loc2, sY.loc2, y₁, y₂, r₁, r₂, l₁, l₂, g, E₁, E₂,
    isUniform, fun p v => isUniform_addMul_permute_and (by linarith) (isUniform p) (imp2 p) (hg v)⟩ hj hk h9 hQ (by linarith) hα hα' hε x10 x11
  have hw₁ : 0 ≤ 2 * s.invPow * √(logRatio s.invPow) / k := by have := hw.pos; positivity
  refine predImp17 (x6 𝒮 j _ z _ _ _ _ _ w _ hj m₁ (by linarith) x14 x3 ?_ x4 hu (by linarith [pos 1])
    (by linarith) ?_) le_rfl (by linarith [pow_add_pow_le_pow_add (show 2 ≤ s.lam by linarith) c₁ c₂])
  · have h₃ : s.fn75 * Real.log (expDivTheorem z) ≤ s.lam * (C₁ * s.J) :=
      mul_le_mul slope (by linarith) (Real.log_natCast_nonneg _) (by linarith)
    have h₄ : 2 * C₁ * s.lam ^ 1 * s.J ≤ s.J * s.J := by gcongr
    nlinarith
  · have inv : s.t⁻¹ ≤ 8⁻¹ := by gcongr
    have h₃ : s.invPowDefDef (κ + 5) ≤ s.t⁻¹ := by simpa [Sc.invPowDefDef] using invPowDefDef (show 1 ≤ κ + 5 by omega)
    have h₄ := le_mul_of_one_le_left (add_nonneg (zero_le48 l₁ x9) (zero_le48 l₂ x9))
      (show (1 : ℝ) ≤ k by linarith)
    have h₅ : 2 * s.invPow * √(logRatio s.invPow) / k ≤ 2 * (1 / 4) * 8⁻¹ / 1 := by
      gcongr
      exacts [hw.small.le, h6.trans inv, by linarith]
    linarith

end CoreLib.ModP.NSImpImp2
