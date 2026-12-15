module
public import Arithmetic.CoreLib.JetTheory.ActSysActionStruct

@[expose] public section
open Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace CoreLib.JetTheory.NSAddEq2
open MetricCone ModP ProjLine

section Cone
variable {X : Type} [MetricSpace X] [MetricCone X] [Convexity X]

omit [Convexity X] in
theorem eq244 {u w : X} (h : nrm u ^ 2 ≤ nrm w ^ 2) (h' : nrm w ^ 2 ≤ inner_ u w) : u = w :=
  dist_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm (by linarith [dist_pow_eq_pow_add u w]) (sq_nonneg _)))

theorem eq284 {x y : X} {r : ℝ} (hx : nrm x ^ 2 ≤ r) (hy : nrm y ^ 2 ≤ r) (h : r ≤ nrm (Convexity.mid x y) ^ 2) :
    x = y := by
  have cn := Convexity.dist_mid_pow_le_dist_pow_add x y 0
  simp only [dist_comm (0 : X)] at cn
  change nrm _ ^ 2 ≤ (nrm x ^ 2 + nrm y ^ 2) / 2 - _ at cn
  exact dist_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm (by linarith) (sq_nonneg _)))

theorem nrm_mid_pow_le {x y : X} {r : ℝ} (hx : nrm x ^ 2 ≤ r) (hy : nrm y ^ 2 ≤ r) :
    nrm (Convexity.mid x y) ^ 2 ≤ r := by
  have cn := Convexity.dist_mid_pow_le_dist_pow_add x y 0
  simp only [dist_comm (0 : X)] at cn
  change nrm _ ^ 2 ≤ (nrm x ^ 2 + nrm y ^ 2) / 2 - _ at cn
  linarith [sq_nonneg (dist x y)]

theorem le_inner__mid {z x y : X} {r : ℝ} (hx : r ≤ inner_ z x) (hy : r ≤ inner_ z y) : r ≤ inner_ z (Convexity.mid x y) := by
  rw [mid_eq_one_div, inner__smul_eq_mul_inner_2]
  push_cast
  linarith [inner__add_inner__inner_ z x y]

theorem nrm_pow_sub_mul_nrm_mul_sub {t u y : X} {δ : ℝ} (h : nrm t ^ 2 ≤ inner_ t u) (imp2 : dist t y ≤ δ) :
    nrm y ^ 2 - 3 * nrm u * δ - δ ^ 2 ≤ inner_ u y := by
  have t0 := zero_le_nrm t
  have u0 := zero_le_nrm u
  have δ0 : 0 ≤ δ := dist_nonneg.trans imp2
  have short : nrm t ≤ nrm u := by
    have := h.trans ((le_abs_self _).trans (abs_inner__abs_le_nrm_mul_nrm t u))
    rcases t0.eq_or_lt with e | pos
    · exact e ▸ u0
    · exact le_of_mul_le_mul_left (by rwa [← pow_two]) pos
  have fn103 : nrm y ≤ nrm t + δ := (dist_triangle_left y 0 t).trans (by rw [add_comm]; exact add_le_add le_rfl imp2)
  have sq := pow_le_pow_left₀ (zero_le_nrm y) fn103 2
  have subLe := (inner__sub_inner__le_nrm_mul_dist u t y).trans (mul_le_mul_of_nonneg_left imp2 u0)
  rw [inner__eq_inner_ u t] at subLe
  nlinarith [mul_le_mul_of_nonneg_right short δ0]

omit [Convexity X] in
theorem nrm_pow_le_inner_ {u w : X} (C : ℝ)
    (h : ∀ t : ℝ, 0 < t → t ≤ 1 → ∃ w', dist w' w ≤ C * t ∧ (1 - C * t) * nrm w' ^ 2 ≤ inner_ u w') :
    nrm w ^ 2 ≤ inner_ u w := by
  have small : ∀ n : ℕ, (1 : ℝ) / (n + 1) ≤ 1 := fun n => (div_le_one (by positivity)).2 (by simp)
  choose w' imp2 le using fun n : ℕ => h (1 / (n + 1)) (by positivity) (small n)
  have zero : Tendsto (fun n : ℕ => C * (1 / (n + 1 : ℝ))) atTop (𝓝 0) := by
    simpa using tendsto_one_div_add_atTop_nhds_zero_nat.const_mul C
  have lim : Tendsto w' atTop (𝓝 w) :=
    tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) imp2 zero)
  have left := (zero.const_sub 1).mul ((lim.dist (tendsto_const_nhds (x := (0 : X)))).pow 2)
  rw [sub_zero, one_mul] at left
  exact le_of_tendsto_of_tendsto' left
    ((continuous_eq_gt_inner__one.tendsto (u, w)).comp (tendsto_const_nhds.prodMk_nhds lim)) le
end Cone

section Struct21
variable {K : Type} [Field K] [Infinite K] {M : FinSystem.{0} K} (p : ℕ) [Fact p.Prime] [CharP K p] [PerfectRing K p]
  [DecidableEq (OnePoint K)] {a b c : OnePoint K} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
include hab hac hbc

theorem nrm_frobLimit_le_nrm {z : OnePoint K → M.F} (opposite2 : RFiltration.Opposite (z a) (z c)) (s : OnePoint K) :
    nrm (frobLimit p {a, b, c} z s) ≤ nrm (z b) := by
  have zero : frobLimit p {a, b, c} (Function.update z b 0) s = 0 := by
    rw [frobLimit_eq_frobLimit3 p _ _ (N := {a, c}) (by simp [Finset.insert_subset_iff]), frobLimit_eq p _ _ hac,
      Function.update_of_ne hab, Function.update_of_ne hbc.symm, opposite2]
    intro v fn94 hv'
    obtain rfl : v = b := by simpa [not_or.1 (show ¬(v = a ∨ v = c) by simpa using hv')] using fn94
    exact Function.update_self ..
  have subLe := dist_frobLimit_le_sum_mem_dist p {a, b, c} z (Function.update z b 0) s
  rw [zero, Finset.sum_insert (by simp [hab, hac]), Finset.sum_pair hbc, Function.update_of_ne hab,
    Function.update_of_ne hbc.symm, Function.update_self, dist_self, dist_self, zero_add, add_zero] at subLe
  exact subLe

theorem nrm_zero_le_nrm {z z' : OnePoint K → M.F} {V V' : M.F} (hV : RFiltration.Opposite V V') (opposite2 : RFiltration.Opposite (z a) (z c))
    (hk : ∀ v ∈ ({a, b, c} : Finset (OnePoint K)), RFiltration.Pred64 V V' (z v)) (ha : z' a = z a) (hb : z' b = z b)
    (hc : z' c = z c ⊞₂ V) : nrm (zero7 p {a, b, c} z') ≤ nrm (V ⊞₂ z b) := by
  have sum : ∀ f : OnePoint K → ℝ, ∑ v ∈ {a, b, c}, f v = f a + (f b + f c) := fun f => by
    rw [Finset.sum_insert (by simp [hab, hac]), Finset.sum_pair hbc]
  have keep : frobLimit p {a, b, c} z' a = frobLimit p {a, b, c} z a ⊞₂ V := by
    have := frobLimit_eq_gt_smul p {a, b, c} z a hV hk fun v => if v = c then 1 else 0
    rw [Finset.sum_ite_eq', ite_eq_left (by simp), one_smul] at this
    rw [← this]
    refine frobLimit_eq_frobLimit2 p _ _ _ _ fun v fn94 => ?_
    simp only [Finset.mem_insert, Finset.mem_singleton] at fn94
    rcases fn94 with rfl | rfl | rfl <;> simp [*]
  have up := hV.inner__inner__le (frobLimit p {a, b, c} z a)
  have pos := sum_mem_inner__le2 p {a, b, c} z a V'
  have x2 := (hV.eq_pred_iff _).1 (hk a (by simp))
  have x3 := (hV.eq_pred_iff _).1 (hk b (by simp))
  have x4 := (hV.eq_pred_iff _).1 (hk c (by simp))
  have fn156 := opposite2.inner__inner__le V
  have short := pow_le_pow_left₀ (zero_le_nrm _) (nrm_frobLimit_le_nrm p hab hac hbc opposite2 a) 2
  rw [sum] at pos
  rw [inner__eq_inner_ V, inner__eq_inner_ V] at fn156
  refine (sq_le_sq₀ (zero_le_nrm _) (zero_le_nrm _)).1 ?_
  rw [nrm_zero_eq_nrm p _ _ a, keep, nrm_pow_eq_nrm_pow_add_nrm, nrm_pow_eq_nrm_pow_add_nrm, inner__eq_inner_ V]
  linarith

omit hab hac hbc [DecidableEq (OnePoint K)] in
theorem nrm_zero_pow_le {N : Finset (OnePoint K)} {z r z' : OnePoint K → M.F} (e : ∀ v ∈ N, z' v = z v ⊞₂ r v)
    (pos : ∀ v ∈ N, ∀ s, 0 ≤ inner_ (r v) (frobLimit p N z s)) : nrm (zero7 p N z) ^ 2 ≤ inner_ (zero7 p N z) (zero7 p N z') := by
  have H := leInner_zero2 p N z
  refine H.eq.ge.trans (le_trans ?_ ((leInner_zero2 p N z').le _ H.fin))
  refine sub_le_sub_right (Finset.sum_le_sum fun v fn94 => ?_) _
  have Pred41 : 0 ≤ inner_ (DefEqEq.fn274 _ (r v)) (zero7 p N z) :=
    ge_of_tendsto' (DefEqEq.tendsto_eq_gt_inner__cofinite_inner_ _ _) fun s => by rw [DefEqEq.eq556, zero_eq_frobLimit]; exact pos v fn94 s
  rw [e v fn94]
  linarith [DefEqEq.eqEq_add_le_eqEq (zero7 p N z) v (z v) (r v)]
end Struct21

section Sec129
variable {p : ℕ} [Fact p.Prime] {M : FinSystem.{0} (Fbar p)} (a b c : M.F)

theorem zero_fbar_onePoint_fbar : ((0 : Fbar p) : OnePoint (Fbar p)) ≠ ((1 : Fbar p) : OnePoint (Fbar p)) :=
  fun e => _root_.zero_ne_one (OnePoint.coe_injective e)
theorem eqZero_zero_fbar_fbar_eq : eqZeroFbar a b c ((0 : Fbar p) : OnePoint (Fbar p)) = a := ite_eq_left rfl
theorem eqZero_one_fbar_fbar_eq : eqZeroFbar a b c ((1 : Fbar p) : OnePoint (Fbar p)) = b := by
  rw [eqZeroFbar, ite_eq_right zero_fbar_onePoint_fbar.symm, ite_eq_left rfl]
theorem eqZero_eq : eqZeroFbar a b c OnePoint.infty = c := by
  rw [eqZeroFbar, ite_eq_right (OnePoint.infty_ne_coe _), ite_eq_right (OnePoint.infty_ne_coe _)]
variable {a b c}
theorem eqZero5 {P : M.F → Prop} (ha : P a) (hb : P b) (hc : P c) (v : OnePoint (Fbar p)) : P (eqZeroFbar a b c v) := by
  unfold eqZeroFbar
  split_ifs <;> assumption
theorem eqZero_eq_eqZero3 (a' b' c' : M.F) (v : OnePoint (Fbar p)) :
    eqZeroFbar (a ⊞₂ a') (b ⊞₂ b') (c ⊞₂ c') v = eqZeroFbar a b c v ⊞₂ eqZeroFbar a' b' c' v := by
  unfold eqZeroFbar
  split_ifs <;> rfl

variable {V V' : M.F} (hV : RFiltration.Opposite V V') (x2 : RFiltration.Pred64 V V' a) (x3 : RFiltration.Pred64 V V' b) (x4 : RFiltration.Pred64 V V' c)
include hV x2 x3 x4
theorem nrm_zero_zeroFbar_eqZero_le_nrm (opposite2 : RFiltration.Opposite a c) : nrm (zero7 p (zeroFbarOnePoint p) (eqZeroFbar a b (c ⊞₂ V))) ≤ nrm (V ⊞₂ b) := by
  classical
  have := nrm_zero_le_nrm p zero_fbar_onePoint_fbar (OnePoint.coe_ne_infty _) (OnePoint.coe_ne_infty _) (z := eqZeroFbar a b c)
    (z' := eqZeroFbar a b (c ⊞₂ V)) hV (by rwa [eqZero_zero_fbar_fbar_eq, eqZero_eq]) (fun v _ => eqZero5 x2 x3 x4 v)
    (by rw [eqZero_zero_fbar_fbar_eq, eqZero_zero_fbar_fbar_eq]) (by rw [eqZero_one_fbar_fbar_eq, eqZero_one_fbar_fbar_eq]) (by rw [eqZero_eq, eqZero_eq])
  rw [eqZero_one_fbar_fbar_eq] at this
  convert this
  ext v
  simp [zeroFbarOnePoint]
theorem nrm_zero_zeroFbar_eqZero (opposite2 : RFiltration.Opposite b c) : nrm (zero7 p (zeroFbarOnePoint p) (eqZeroFbar a b (c ⊞₂ V))) ≤ nrm (V ⊞₂ a) := by
  classical
  have := nrm_zero_le_nrm p zero_fbar_onePoint_fbar.symm (OnePoint.coe_ne_infty _) (OnePoint.coe_ne_infty _) (z := eqZeroFbar a b c)
    (z' := eqZeroFbar a b (c ⊞₂ V)) hV (by rwa [eqZero_one_fbar_fbar_eq, eqZero_eq]) (fun v _ => eqZero5 x2 x3 x4 v)
    (by rw [eqZero_one_fbar_fbar_eq, eqZero_one_fbar_fbar_eq]) (by rw [eqZero_zero_fbar_fbar_eq, eqZero_zero_fbar_fbar_eq]) (by rw [eqZero_eq, eqZero_eq])
  rw [eqZero_zero_fbar_fbar_eq] at this
  convert this
  ext v
  simp [zeroFbarOnePoint, or_left_comm]
end Sec129

theorem dependsOnRV_frobLimit {p : ℕ} [Fact p.Prime] {W : ModPSystem p} {Γ : Type} {Z : Omega → Γ} {N : Finset (OnePoint (Fbar p))}
    {z : OnePoint (Fbar p) → W.M.F} (hz : ∀ v ∈ N, DependsOnRV Z (z v)) (s) : DependsOnRV Z (frobLimit p N z s) := fun g hg =>
  (frobLimit_eq_gt_eq2 p _ _ _ (W.act.hom g) (W.fintypeSubDimOf g Unit)).symm.trans (frobLimit_eq_frobLimit2 p _ _ _ _ fun v fn94 => hz v fn94 g hg)

end CoreLib.JetTheory.NSAddEq2
