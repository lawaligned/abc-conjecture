module

public import Arithmetic.CoreLib.ProjLine.EqEqGenEqEqEq

@[expose] public section

open Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace CoreLib
open MetricCone Convexity
namespace ProjLine
namespace NSAddOneEq3
open ModularVal
variable {K : Type} [Field K] {Λ : Struct34 K} {M N : FinSystem.{0} K}

section Hom
variable (φ : M.toLatticeSystem.Hom N.toLatticeSystem) (hφ : ∀ A : M.Sub Unit, FinSystem.dimOf (M := N) (φ.app Unit A) = FinSystem.dimOf A)
include hφ

theorem eq_app_unit (𝔟 : SatIsSaturatedNamespace M) (f : ℕ) (s : OnePoint K) : (𝔟.hom φ).at Λ f s = φ.app Unit (𝔟.at Λ f s) :=
  𝔟.eq443 φ hφ _

theorem eq_gt_app_unit {x : OnePoint K → M.Sub Unit} {f : ℕ} {𝔟 : SatIsSaturatedNamespace M} {ε : ℝ} (h : Eq7 Λ x f 𝔟 ε) :
    Eq7 Λ (M := N) (fun s => φ.app Unit (x s)) f (𝔟.hom φ) ε :=
  ⟨(𝔟.eq_and_bddAbove_iff φ hφ).2.1.2 h.1, fun s => by
    rw [eq_app_unit φ hφ]
    exact (spread_le_spread5 (L' := N.Sub Unit) (OrderHomClass.mono (φ.app Unit)) hφ _ _).trans (h.2 s)⟩

theorem eqEq_eq_eqEq10 (𝔟 : SatIsSaturatedNamespace M) (f : ℕ) (s : OnePoint K) (z : M.F) :
    (𝔟.hom φ).eqEqPtMatrixSmul Λ f s (FinSystem.fn101 φ hφ z) = 𝔟.eqEqPtMatrixSmul Λ f s z := by
  rw [SatIsSaturatedNamespace.eqEqPtMatrixSmul, ← FinSystem.smul_eq_smul42, SatIsSaturatedNamespace.eqEq_eq_eqEq7 (by simp [ptMatrix_det_eq_one]), SatIsSaturatedNamespace.eqEqPtMatrixSmul]
end Hom

section Sec132
variable [DecidableEq K]

theorem map_smul_eq_map (ψ : K →+* K) (γ : GL (Fin 2) K) (s : OnePoint K) :
    OnePoint.map ψ (γ • s) = Matrix.GeneralLinearGroup.map ψ γ • OnePoint.map ψ s := by
  cases s with
  | infty =>
    rw [OnePoint.map_infty, OnePoint.smul_infty_eq_ite, OnePoint.smul_infty_eq_ite]
    by_cases h : γ 1 0 = 0 <;> simp [h]
  | coe a =>
    have e : ∀ i, Matrix.GeneralLinearGroup.map ψ γ i 0 * ψ a + Matrix.GeneralLinearGroup.map ψ γ i 1 =
        ψ (γ i 0 * a + γ i 1) := fun i => by simp
    rw [OnePoint.map_some, OnePoint.smul_some_eq_ite, OnePoint.smul_some_eq_ite, e, e, ← map_div₀]
    by_cases h : γ 1 0 * a + γ 1 1 = 0 <;> simp only [h, map_eq_zero, ite_true, ite_false] <;> rfl

def fn4 (Λ : Struct34 K) (f : ℕ) (γ : GL (Fin 2) K) : GL (Fin 2) K :=
  Matrix.GeneralLinearGroup.map ((Λ.φ.symm : K →+* K) ^ f) γ

theorem smul_eq_smul20 (f : ℕ) (γ : GL (Fin 2) K) (s : OnePoint K) :
    Λ.fn21 f (γ • s) = fn4 Λ f γ • Λ.fn21 f s := by
  simpa only [Struct34.fn21, fn4, RingHom.coe_pow, RingHom.coe_coe] using map_smul_eq_map ((Λ.φ.symm : K →+* K) ^ f) γ s

theorem eq_smul5 (γ : GL (Fin 2) K) (𝔟 : SatIsSaturatedNamespace M) (f : ℕ) (s : OnePoint K) :
    (𝔟.fn217 (fn4 Λ f γ)).at Λ f s = 𝔟.at Λ f (γ • s) := by
  obtain ⟨c, hc, e⟩ := ne_zero_and_zero (fn4 Λ f γ) (Λ.fn21 f s)
  rw [SatIsSaturatedNamespace.at, SatIsSaturatedNamespace.at, SatIsSaturatedNamespace.eq461, e, SatIsSaturatedNamespace.smul_eq_smul38 _ _ hc, smul_eq_smul20]

theorem eq_gt_smul (γ : GL (Fin 2) K) {x : OnePoint K → M.Sub Unit} {f : ℕ} {𝔟 : SatIsSaturatedNamespace M} {ε : ℝ}
    (h : Eq7 Λ x f 𝔟 ε) : Eq7 Λ (fun s => x (γ • s)) f (𝔟.fn217 (fn4 Λ f γ)) ε :=
  ⟨(𝔟.eq_and_bddAbove_iff2 _).2.1.2 h.1, fun s => (eq_smul5 γ 𝔟 f s).symm ▸ h.2 (γ • s)⟩

omit [DecidableEq K] in
theorem eq_smul_ptMatrix_zero {r : Fin 2 → K} {s : OnePoint K} (h : r 0 * (pointOf s).1 + r 1 * (pointOf s).2 = 0) :
    ∃ a : K, r = a • ptMatrix s 0 := by
  cases s with
  | infty => exact ⟨r 1, funext (Fin.forall_fin_two.2 ⟨by simpa [pointOf, ptMatrix] using h, by simp [ptMatrix]⟩)⟩
  | coe a =>
    refine ⟨r 0, funext (Fin.forall_fin_two.2 ⟨by simp [ptMatrix], ?_⟩)⟩
    simpa [pointOf, ptMatrix] using eq_neg_of_add_eq_zero_right h

theorem eqEq_ptMatrix_eq_eqEq (γ : GL (Fin 2) K) (𝔟 : SatIsSaturatedNamespace M) (s : OnePoint K) (z : M.F) :
    (𝔟.fn217 γ).eqEq3 (ptMatrix s) z = 𝔟.eqEq3 (ptMatrix (γ • s)) z := by
  have det : ∀ v : OnePoint K, (ptMatrix v).det ≠ 0 := fun v => by simp [ptMatrix_det_eq_one]
  obtain ⟨c, -, e⟩ := ne_zero_and_zero γ s
  obtain ⟨a, ha⟩ := eq_smul_ptMatrix_zero (r := (ptMatrix (γ • s) * (γ : Matrix (Fin 2) (Fin 2) K)) 0) (s := s) <| by
    have h₀ := congrArg Prod.fst e
    have h₁ := congrArg Prod.snd e
    simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at h₀ h₁
    simp only [Matrix.mul_apply, Fin.sum_univ_two]
    linear_combination ptMatrix (γ • s) 0 0 * h₀ + ptMatrix (γ • s) 0 1 * h₁ +
      c * (ptMatrix_zero_mul_pointOf (γ • s) (γ • s)).2 rfl
  rw [← SatIsSaturatedNamespace.eqEq_eq_eqEq5 (det (γ • s)) 𝔟 γ,
    SatIsSaturatedNamespace.eqEq_eq_eqEq (det s) _ (by rw [Matrix.det_mul]; exact mul_ne_zero (det _) γ.det_ne_zero) ha]

theorem eqEq_eq_eqEq_smul (γ : GL (Fin 2) K) (𝔟 : SatIsSaturatedNamespace M) (f : ℕ) (s : OnePoint K) (z : M.F) :
    (𝔟.fn217 (fn4 Λ f γ)).eqEqPtMatrixSmul Λ f s z = 𝔟.eqEqPtMatrixSmul Λ f (γ • s) z := by
  rw [SatIsSaturatedNamespace.eqEqPtMatrixSmul, SatIsSaturatedNamespace.eqEqPtMatrixSmul, eqEq_ptMatrix_eq_eqEq, smul_eq_smul20]
end Sec132

theorem pull_eq_one2 (𝔟 : SatIsSaturatedNamespace M) (f : ℕ) (s : OnePoint K) : (𝔟.pull Λ).at Λ f s = 𝔟.at Λ f (Λ.up 1 s) := by
  rw [SatIsSaturatedNamespace.at, SatIsSaturatedNamespace.at, SatIsSaturatedNamespace.pull_eq_one _ _ _ (ne_zero34 _), ← Struct34.pointOf_one_eq_pointOf, Struct34.eq166]

theorem add_one_eq_one2 (𝔟 : SatIsSaturatedNamespace M) (f : ℕ) (s : OnePoint K) : 𝔟.at Λ (f + 1) s = 𝔟.at Λ f (Λ.fn21 1 s) := by
  cases s <;> rfl

theorem aux486 {x : OnePoint K → M.Sub Unit} {f : ℕ} {𝔟 : SatIsSaturatedNamespace M} {ε : ℝ} (h : Eq7 Λ x f 𝔟 ε) :
    Eq7 Λ (fun s => x (Λ.up 1 s)) f (𝔟.pull Λ) ε :=
  ⟨(𝔟.pull_eq3 Λ).2.1.2 h.1, fun s => (pull_eq_one2 𝔟 f s).symm ▸ h.2 (Λ.up 1 s)⟩

theorem eq_gt_one_add_one {x : OnePoint K → M.Sub Unit} {f : ℕ} {𝔟 : SatIsSaturatedNamespace M} {ε : ℝ} (h : Eq7 Λ x f 𝔟 ε) :
    Eq7 Λ (fun s => x (Λ.fn21 1 s)) (f + 1) 𝔟 ε :=
  ⟨h.1, fun s => (add_one_eq_one2 𝔟 f s).symm ▸ h.2 (Λ.fn21 1 s)⟩

theorem pull_eqEq_eq_eqEq (𝔟 : SatIsSaturatedNamespace M) (f : ℕ) (s : OnePoint K) (z : M.F) :
    (𝔟.pull Λ).eqEqPtMatrixSmul Λ f s ((Λ.q : ℝ≥0) • z) = Λ.q * 𝔟.eqEqPtMatrixSmul Λ f (Λ.up 1 s) z := by
  rw [SatIsSaturatedNamespace.eqEqPtMatrixSmul, SatIsSaturatedNamespace.eqEqPtMatrixSmul, ← mul_smul, mul_comm (Λ.Q f), mul_smul, SatIsSaturatedNamespace.pull_eqEq_ptMatrix_ge, Struct34.eq166, mul_div_assoc]

theorem mul_div_add_one_eq_div (D : ℝ) (f : ℕ) : Λ.q * (D / Λ.Q (f + 1)) = D / Λ.Q f := by
  have hq : (Λ.q : ℝ) ≠ 0 := by exact_mod_cast Λ.q_pos.ne'
  simp only [Struct34.Q, pow_succ]
  push_cast
  field_simp

theorem mul_le_mul8 {x : Pred36 Λ M} {y : Pred36 Λ N} {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0)
    (h : ∀ ε f 𝔟, Eq7 Λ x.1 f 𝔟 ε → ∃ g 𝔠, Eq7 Λ y.1 g 𝔠 ε ∧ a * (𝔠.fn179 / Λ.Q g) ≤ b * (𝔟.fn179 / Λ.Q f)) :
    a * y.fn179 ≤ b * x.fn179 := by
  simp only [Pred36.fn179, ENNReal.mul_iSup, ENNReal.mul_iInf_of_ne (Nat.cast_ne_zero.2 ha) (ENNReal.natCast_ne_top a),
    ENNReal.mul_iInf_of_ne (Nat.cast_ne_zero.2 hb) (ENNReal.natCast_ne_top b)]
  refine iSup₂_mono fun ε _ => le_iInf₂ fun f 𝔟 => le_iInf fun imp2 => ?_
  obtain ⟨g, 𝔠, distFrobIterInv, le⟩ := h ε f 𝔟 imp2
  refine iInf₂_le_of_le g 𝔠 (iInf_le_of_le distFrobIterInv ?_)
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul a.cast_nonneg,
    ← ENNReal.ofReal_mul b.cast_nonneg]
  exact ENNReal.ofReal_le_ofReal le

theorem le97 {x : Pred36 Λ M} {y : Pred36 Λ N}
    (h : ∀ ε f 𝔟, Eq7 Λ x.1 f 𝔟 ε → ∃ 𝔠, Eq7 Λ y.1 f 𝔠 ε ∧ 𝔠.fn179 ≤ 𝔟.fn179) : y.fn179 ≤ x.fn179 := by
  simpa using mul_le_mul8 one_ne_zero one_ne_zero fun ε f 𝔟 hb => (h ε f 𝔟 hb).elim fun 𝔠 hc =>
    ⟨f, 𝔠, hc.1, by simpa using div_le_div_of_nonneg_right hc.2 (Λ.Q f).coe_nonneg⟩

variable [Infinite K]

theorem le148 {c c' : Pred36 Λ M → ℝ} {A A' : ℝ} (hA : 0 ≤ A) (hA' : 0 ≤ A')
    (hc : ∀ x y, c x - c y ≤ A * √(spread x y)) (hc' : ∀ x y, c' x - c' y ≤ A' * √(spread x y))
    (h : ∀ f 𝔟 h, c (Pred36.gen Λ f 𝔟 h) ≤ c' (Pred36.gen Λ f 𝔟 h)) (x : Pred36 Λ M) : c x ≤ c' x := by
  have lim : Tendsto (fun ε : ℝ => c' x + (A + A') * √ε) (𝓝[>] 0) (𝓝 (c' x)) :=
    (Continuous.tendsto' (by fun_prop) 0 _ (by simp)).mono_left nhdsWithin_le_nhds
  refine ge_of_tendsto lim (eventually_nhdsWithin_of_forall fun ε hε => ?_)
  obtain ⟨f, 𝔟, hb⟩ := x.2 ε hε
  have imp2 : √(spread x (Pred36.gen Λ f 𝔟 hb.1)) ≤ √ε := Real.sqrt_le_sqrt ((Pred36.spread_le_iff_spread ..).2 hb.2)
  have h₁ := (hc x _).trans (mul_le_mul_of_nonneg_left imp2 hA)
  have h₂ := (hc' _ x).trans (mul_le_mul_of_nonneg_left (spread_eq_spread2 x _ ▸ imp2) hA')
  linarith [h f 𝔟 hb.1]

theorem eqEq_eq_mul_eqEq {F : Pred36 Λ M → Pred36 Λ N} (hF : Monotone F) (fn94 : ∀ x, val (F x) = val x) {k : ℝ} (hk : 0 ≤ k)
    {s s' : OnePoint K} {z : M.F} {z' : N.F}
    (h : ∀ f 𝔟 h, Pred36.eqEq3 s' z' (F (Pred36.gen Λ f 𝔟 h)) = k * 𝔟.eqEqPtMatrixSmul Λ f s z) (x : Pred36 Λ M) :
    Pred36.eqEq3 s' z' (F x) = k * Pred36.eqEq3 s z x := by
  have left : ∀ x y, Pred36.eqEq3 s' z' (F x) - Pred36.eqEq3 s' z' (F y) ≤ nrm z' * √(spread x y) := fun x y =>
    (Pred36.eqEq_sub_eqEq_le3 ..).trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (spread_le_spread5 hF fn94 x y)) (zero_le_nrm _))
  have right : ∀ x y : Pred36 Λ M, k * Pred36.eqEq3 s z x - k * Pred36.eqEq3 s z y ≤ k * nrm z * √(spread x y) := fun x y => by
    rw [← mul_sub, mul_assoc]
    exact mul_le_mul_of_nonneg_left (Pred36.eqEq_sub_eqEq_le3 ..) hk
  have hz := mul_nonneg hk (zero_le_nrm z)
  exact le_antisymm (le148 (zero_le_nrm _) hz left right (fun f 𝔟 hb => by rw [h, Pred36.eqEq_gen_eq_eqEq]) x)
    (le148 hz (zero_le_nrm _) right left (fun f 𝔟 hb => by rw [h, Pred36.eqEq_gen_eq_eqEq]) x)

section FintypeSubImp
variable (d : FinSystem.FintypeSubImp M N)

omit [Infinite K] in
theorem spread_le_spread6 (A B : M.Sub Unit) : spread (d.eq53 Unit A) (d.eq53 Unit B) ≤ spread A B :=
  spread_le_spread5 (L' := N.Sub Unit) (d.eq53 Unit).monotone (d.dimOfEqDimOf Unit) A B

theorem tendsto_eq_gt_spread_unit_cofinite_zero {𝔟 : SatIsSaturatedNamespace M} (h : 𝔟.BddAboveRangeEq) (f : ℕ) :
    Tendsto (fun s => spread ((𝔟.eq54 d).at Λ f s) (d.eq53 Unit (𝔟.at Λ f s))) cofinite (𝓝 0) :=
  (𝔟.bddAbove_and_eq_and d h).2.2.2.comp (Function.LeftInverse.injective (Λ.eq196 f)).tendsto_cofinite

theorem tendsto_eq_gt_spread_one_unit_one (x : Pred36 Λ M) :
    ∃ c : Pred36 Λ N, Tendsto (fun s => spread (c.1 s) (d.eq53 Unit (x.1 s))) cofinite (𝓝 0) :=
  Pred36.eq146 fun ε hε => by
    obtain ⟨f, 𝔟, hb⟩ := x.2 _ (half_pos hε)
    refine ⟨Pred36.gen Λ f _ (𝔟.bddAbove_and_eq_and d hb.1).1, ?_⟩
    filter_upwards [(tendsto_eq_gt_spread_unit_cofinite_zero (Λ := Λ) d hb.1 f).eventually_lt_const (half_pos hε)] with s hs
    have h₁ := le_add18 ((𝔟.eq54 d).at Λ f s) (d.eq53 Unit (𝔟.at Λ f s)) (d.eq53 Unit (x.1 s))
    have h₂ := spread_le_spread6 d (𝔟.at Λ f s) (x.1 s)
    exact h₁.trans (by linarith [hb.2 s, spread_eq_spread2 (x.1 s) (𝔟.at Λ f s)])
end FintypeSubImp

section Pred5
variable {x y : Pred36 Λ M} {g g' : OnePoint K → M.Sub Unit}

theorem le192 (hx : Tendsto (fun s => spread (x.1 s) (g s)) cofinite (𝓝 0))
    (hy : Tendsto (fun s => spread (y.1 s) (g' s)) cofinite (𝓝 0)) (h : ∀ s, g s ≤ g' s) : x ≤ y := by
  refine Pred36.le109 (squeeze_zero (fun _ => zero_le_rel _ _) (fun s => ?_) (by simpa using hx.add hy))
  linarith [rel_le_rel_add_rel (x.1 s) (g s) (y.1 s), rel_le_rel7 (h s) (y.1 s), spread_eq_rel_add (x.1 s) (g s),
    spread_eq_rel_add (y.1 s) (g' s), zero_le_rel (g s) (x.1 s), zero_le_rel (y.1 s) (g' s)]

theorem eq251 (hx : Tendsto (fun s => spread (x.1 s) (g s)) cofinite (𝓝 0))
    (hy : Tendsto (fun s => spread (y.1 s) (g s)) cofinite (𝓝 0)) : x = y :=
  (le192 hx hy fun _ => le_rfl).antisymm (le192 hy hx fun _ => le_rfl)

theorem eq367 (hx : Tendsto (fun s => spread (x.1 s) (g s)) cofinite (𝓝 0)) {r : ℝ} (h : ∀ s, val (g s) = r) :
    val x = r :=
  sub_eq_zero.1 (abs_nonpos_iff.1 (ge_of_tendsto' hx fun s => by
    rw [← Pred36.eq66 s x, ← h s]
    exact abs_sub_abs_le3 _ _))
end Pred5

end NSAddOneEq3
end ProjLine
end CoreLib
