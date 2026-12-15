module

public import Arithmetic.CoreLib.ModP.FintypeSubApp
public import Arithmetic.CoreLib.ModP.CurveReduction

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace CoreLib.ModP
open MetricCone Convexity ProjLine
variable {K : Type} [Field K] [Infinite K] {M : FinSystem.{0} K} {p : ℕ} [Fact p.Prime] [CharP K p] [PerfectRing K p]
variable {N T : Finset (OnePoint K)} {z z' : OnePoint K → bool2 M} {n n' : ℝ} {w w' : CurveReduction p M}

structure MemNeImp (N : Finset (OnePoint K)) (z : OnePoint K → bool2 M) (n : ℝ) : Prop where
  opposite2 : ∀ a ∈ N, ∀ b ∈ N, a ≠ b → RFiltration.Opposite (z a) (z b)
  norm : ∀ a ∈ N, nrm (z a) = n
omit [Infinite K] in
theorem MemNeImp.mono (h : MemNeImp N z n) (hT : T ⊆ N) : MemNeImp T z n :=
  ⟨fun a ha b hb => h.opposite2 a (hT ha) b (hT hb), fun a ha => h.norm a (hT ha)⟩

theorem MemNeImp.nrm_zero_le_nrm (h : MemNeImp N z n) (h2 : 2 ≤ N.card) : nrm (zero7 p N z) ≤ (N.card - 2) * n := by
  classical
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.1 (show 1 < N.card from h2)
  have sub : ({a, b} : Finset (OnePoint K)) ⊆ N := by simp [Finset.insert_subset_iff, ha, hb]
  set u : OnePoint K → bool2 M := fun v => if v ∈ ({a, b} : Finset (OnePoint K)) then z v else 0 with hu
  have zero : frobLimit p N u a = 0 := by
    rw [frobLimit_eq_frobLimit3 p u a sub fun v _ fn94 => ite_eq_right fn94, frobLimit_eq p u a hab]
    simpa [hu, RFiltration.Opposite] using h.opposite2 a ha b hb hab
  have subLe := dist_frobLimit_le_sum_mem_dist p N z u a
  rw [zero, ← Finset.sum_sdiff sub] at subLe
  have h₁ : ∑ v ∈ N \ {a, b}, dist (z v) (u v) = (N.card - 2) * n := by
    rw [Finset.sum_congr rfl (g := fun _ => n) fun v fn94 => ?_, Finset.sum_const, Finset.card_sdiff_of_subset sub,
      Finset.card_pair hab, nsmul_eq_mul, Nat.cast_sub h2, Nat.cast_ofNat]
    rw [Finset.mem_sdiff] at fn94
    rw [hu]
    exact (congrArg (dist (z v)) (ite_eq_right fn94.2)).trans (h.norm v fn94.1)
  have h₂ : ∑ v ∈ ({a, b} : Finset (OnePoint K)), dist (z v) (u v) = 0 :=
    Finset.sum_eq_zero fun v fn94 => dist_eq_zero.2 (ite_eq_left fn94).symm
  rw [nrm_zero_eq_nrm p N z a]
  change dist _ _ ≤ _
  linarith

theorem eqEq_add_eqEq_le2 {a b : OnePoint K} (hab : a ≠ b) {x y : bool2 M} (h : RFiltration.Opposite x y) {ξ : CurveReduction p M}
    (hξ : ξ.NeDefDefEq) : DefEqEq.eqEq3 a x ξ + DefEqEq.eqEq3 b y ξ ≤ ξ.fn179 := by
  have h₁ := eqEq_add_eqEq_sub p hab x y hξ
  have h₀ : DefEqEq.fn274 (Struct34.frobIter K p) (0 : bool2 M) = 0 := by
    simpa using DefEqEq.smul_eq_smul35 (Λ := Struct34.frobIter K p) (0 : bool2 M) 0
  rw [show x ⊞₂ y = 0 from h, h₀, inner__zero_eq_zero3] at h₁
  linarith

theorem eqEq_le_nrm_mul (s : OnePoint K) (x : bool2 M) (ξ : CurveReduction p M) : DefEqEq.eqEq3 s x ξ ≤ nrm x * nrm ξ :=
  (DefEqEq.eqEq_le_inner_ ξ s x).trans ((le_abs_self _).trans (DefEqEq.nrm_eq_nrm14 ξ s ▸ abs_inner__abs_le_nrm_mul_nrm _ _))

theorem smul_eq_smul26 (a : ℝ≥0) (ξ : CurveReduction p M) : DefEqEq.fn179 (a • ξ) = a * ξ.fn179 := by
  rw [DefEqEq.fn179, DefEqEq.integralStep_smul_eq_mul_integralStep, ENNReal.toReal_mul, ENNReal.coe_toReal, DefEqEq.fn179]

structure FinNrmEq (N : Finset (OnePoint K)) (z : OnePoint K → bool2 M) (n : ℝ) (w : CurveReduction p M) : Prop where
  fin : w.NeDefDefEq
  norm : nrm w = n
  con : ∀ v ∈ N, DefEqEq.eqEq3 v (z v) w = n ^ 2
  dg : w.fn179 = 2 * n ^ 2
theorem FinNrmEq.mono (h : FinNrmEq N z n w) (hT : T ⊆ N) : FinNrmEq T z n w :=
  ⟨h.fin, h.norm, fun v fn94 => h.con v (hT fn94), h.dg⟩
theorem FinNrmEq.wdeg (h : FinNrmEq N z n w) : DefEqEq.sum3 N z w = (N.card - 2) * n ^ 2 := by
  rw [DefEqEq.sum3, Finset.sum_congr rfl h.con, Finset.sum_const, nsmul_eq_mul, h.dg]
  ring
theorem FinNrmEq.eq20 (h : FinNrmEq N z n w) {v} (fn94 : v ∈ N) (hn : nrm (z v) = n) : w.eq20 v = z v := by
  have h₁ := DefEqEq.eqEq_le_inner_ w v (z v)
  have h₂ := dist_pow_eq_pow_add (z v) (w.eq20 v)
  rw [h.con v fn94] at h₁
  rw [DefEqEq.nrm_eq_nrm14, hn, h.norm] at h₂
  exact (dist_le_zero.1 (by nlinarith [dist_nonneg (x := z v) (y := w.eq20 v)])).symm

private theorem MemNeImp.eqEq_eq10 (h : MemNeImp N z n) (h3 : 3 ≤ N.card) (hS : nrm (zero7 p N z) = (N.card - 2) * n)
    {v} (fn94 : v ∈ N) : DefEqEq.eqEq3 v (z v) (zero7 p N z) = n * nrm (zero7 p N z) := by
  classical
  have H := leInner_zero2 p N z
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.1 (show 1 < (N.erase v).card by
    rw [Finset.card_erase_of_mem fn94]; omega)
  have haN := Finset.mem_of_mem_erase ha
  have x2 := Finset.mem_of_mem_erase hb
  have sub : ({a, b} : Finset (OnePoint K)) ⊆ N := by simp [Finset.insert_subset_iff, haN, x2]
  have le : ∀ u ∈ N \ {a, b}, DefEqEq.eqEq3 u (z u) (zero7 p N z) ≤ n * nrm (zero7 p N z) := fun u hu =>
    h.norm u (Finset.mem_sdiff.1 hu).1 ▸ eqEq_le_nrm_mul u (z u) _
  have pair := eqEq_add_eqEq_le2 hab (h.opposite2 a haN b x2 hab) H.fin
  have eq := H.eq
  rw [DefEqEq.sum3, ← Finset.sum_sdiff sub, Finset.sum_pair hab] at eq
  have card : ((N \ {a, b}).card : ℝ) = N.card - 2 := by
    rw [Finset.card_sdiff_of_subset sub, Finset.card_pair hab, Nat.cast_sub (by omega), Nat.cast_ofNat]
  refine (Finset.sum_eq_sum_iff_of_le le).1 (le_antisymm (Finset.sum_le_sum le) ?_) v ?_
  · rw [Finset.sum_const, nsmul_eq_mul, card, ← mul_assoc, ← hS]
    nlinarith
  · simp [fn94, (Finset.ne_of_mem_erase ha).symm, (Finset.ne_of_mem_erase hb).symm]

theorem MemNeImp.finNrm (h : MemNeImp N z n) (h3 : 3 ≤ N.card) (hS : (N.card - 2) * n ≤ nrm (zero7 p N z)) :
    ∃ w : CurveReduction p M, FinNrmEq N z n w := by
  have H := leInner_zero2 p N z
  have h6 := le_antisymm (h.nrm_zero_le_nrm (p := p) (by omega)) hS
  have pos : (0 : ℝ) < N.card - 2 := by
    have : (3 : ℝ) ≤ N.card := by exact_mod_cast h3
    linarith
  have con := fun v fn94 => h.eqEq_eq10 h3 h6 (v := v) fn94
  have dg : (zero7 p N z).fn179 = 2 * n * nrm (zero7 p N z) := by
    have eq := H.eq
    rw [DefEqEq.sum3, Finset.sum_congr rfl con, Finset.sum_const, nsmul_eq_mul, h6] at eq
    rw [h6]
    linarith
  obtain ⟨c, hc⟩ : ∃ c : ℝ≥0, (c : ℝ) = ((N.card : ℝ) - 2)⁻¹ := ⟨⟨_, inv_nonneg.2 pos.le⟩, rfl⟩
  refine ⟨c • zero7 p N z, H.fin.smul c, ?_, fun v fn94 => ?_, ?_⟩
  · rw [nrm_smul_eq_mul_nrm, h6, hc]; field_simp
  · rw [DefEqEq.eqEq_smul_eq_mul_eqEq, con v fn94, h6, hc]; field_simp
  · rw [smul_eq_smul26, dg, h6, hc]; field_simp

theorem pow_mul_le_nrm {ξ : CurveReduction p M} (hξ : ξ.NeDefDefEq) (c : ℝ≥0) {r : ℝ} (h₁ : nrm ξ ^ 2 ≤ r)
    (h₂ : c * r ≤ DefEqEq.sum3 N z ξ) : c ^ 2 * r ≤ nrm (zero7 p N z) ^ 2 := by
  have h := (leInner_zero2 p N z).fn296 (hξ.smul c)
  rw [DefEqEq.sum_smul_eq_mul, nrm_smul_eq_mul_nrm] at h
  nlinarith [mul_le_mul_of_nonneg_left h₂ c.2, mul_le_mul_of_nonneg_left h₁ (sq_nonneg (c : ℝ)),
    sq_nonneg (dist (c • ξ) (zero7 p N z))]

theorem FinNrmEq.zero_eq_card_sub (hw : FinNrmEq N z n w) (h : MemNeImp N z n) (h2 : 2 ≤ N.card) :
    zero7 p N z = ((N.card - 2 : ℕ) : ℝ≥0) • w := by
  have hc : (((N.card - 2 : ℕ) : ℝ≥0) : ℝ) = N.card - 2 := by rw [NNReal.coe_natCast, Nat.cast_sub h2, Nat.cast_ofNat]
  refine ((leInner_zero2 p N z).eq135 (hw.fin.smul _) ?_).symm
  rw [DefEqEq.sum_smul_eq_mul, nrm_smul_eq_mul_nrm, hc, hw.wdeg, hw.norm]
  nlinarith [h.nrm_zero_le_nrm (p := p) h2, zero_le_nrm (zero7 p N z)]

theorem FinNrmEq.fn201 (hw : FinNrmEq N z n w) {v} (fn94 : v ∈ N) (hn : nrm (z v) = n) (h0 : 0 < n) {θ : ℝ≥0}
    (hθ : θ ≤ 1) (η : CurveReduction p M) : (1 - θ) * inner_ w η ≤ DefEqEq.eqEq3 v (z v) η - DefEqEq.eqEq3 v (θ • z v) η := by
  have h6 : (θ : ℝ) ≤ 1 := hθ
  have hd : dist (θ • z v) (z v) = (1 - θ) * n := by
    have := geZeroDist θ 1 (z v)
    rwa [one_smul, NNReal.coe_one, abs_sub_comm, abs_of_nonneg (by linarith), ← nrm, hn] at this
  have h₁ := eqEq_le_nrm_mul v (θ • z v) w
  rw [nrm_smul_eq_mul_nrm, hn, hw.norm] at h₁
  have h₂ := DefEqEq.dist4 w η v (θ • z v) (z v) (by rw [hd, hw.norm, hw.con v fn94]; linarith)
  rw [hd, hw.norm] at h₂
  exact le_of_mul_le_mul_left (by linarith) h0

theorem FinNrmEq.sum_eq_gt_smul (hw : FinNrmEq N z n w) (h : MemNeImp N z n) (h2 : 2 ≤ N.card) (h0 : 0 < n) {θ : ℝ≥0}
    (hθ : θ ≤ 1) {η : CurveReduction p M} (hη : η.NeDefDefEq) :
    DefEqEq.sum3 N (fun v => θ • z v) η ≤ (N.card * θ - 2) * inner_ w η := by
  have h₁ := (leInner_zero2 p N z).le η hη
  rw [hw.zero_eq_card_sub h h2, inner__smul_eq_mul_inner_2, NNReal.coe_natCast, Nat.cast_sub h2, Nat.cast_ofNat, inner__eq_inner_] at h₁
  have h₂ := Finset.sum_le_sum fun v fn94 => hw.fn201 fn94 (h.norm v fn94) h0 hθ η
  rw [Finset.sum_const, nsmul_eq_mul, Finset.sum_sub_distrib] at h₂
  rw [DefEqEq.sum3] at h₁ ⊢
  linarith

theorem MemNeImp.nrm_zero_eq_gt (h : MemNeImp N z n) (h3 : 3 ≤ N.card) (hS : (N.card - 2) * n ≤ nrm (zero7 p N z))
    {θ : ℝ≥0} (hθ : (N.card : ℝ) * θ = 2) : nrm (zero7 p N fun v => θ • z v) = 0 := by
  obtain ⟨a, ha⟩ := Finset.card_pos.1 (show 0 < N.card by omega)
  rcases (h.norm a ha ▸ zero_le_nrm (z a) : 0 ≤ n).eq_or_lt with h0 | h0
  · refine le_antisymm ?_ (zero_le_nrm _)
    rw [nrm_zero_eq_nrm p N _ a]
    refine (nrm_frobLimit_le_sum_mem_nrm p N _ a).trans (Finset.sum_eq_zero fun v fn94 => ?_).le
    rw [nrm_smul_eq_mul_nrm, h.norm v fn94, ← h0, mul_zero]
  obtain ⟨w, hw⟩ := h.finNrm h3 hS
  have h6 : θ ≤ 1 := by
    have : (3 : ℝ) ≤ N.card := by exact_mod_cast h3
    have : (θ : ℝ) ≤ 1 := by nlinarith [θ.2]
    exact_mod_cast this
  have H := leInner_zero2 p N fun v => θ • z v
  have h₁ := hw.sum_eq_gt_smul h (by omega) h0 h6 H.fin
  rw [H.eq, hθ, sub_self, zero_mul] at h₁
  exact pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm h₁ (sq_nonneg _))

theorem FinNrmEq.zero_le_inner_10 (hw : FinNrmEq N z n w) (h : MemNeImp N z n) (h3 : 3 ≤ N.card) {y : bool2 M}
    (hy : 0 ≤ ∑ v ∈ N, inner_ (z v) y) : 0 ≤ inner_ (DefEqEq.fn274 _ y) w := by
  have h₁ := (leInner_zero2 p N z).le (DefEqEq.fn274 _ y) (by rw [DefEqEq.NeDefDefEq, DefEqEq.integralStep_eq_zero]; exact ENNReal.zero_ne_top)
  rw [DefEqEq.sum_eq_sum_mem_inner_, hw.zero_eq_card_sub h (by omega), inner__smul_eq_mul_inner_2] at h₁
  have pos : (0 : ℝ) < ((N.card - 2 : ℕ) : ℝ≥0) := by
    rw [NNReal.coe_natCast]; exact Nat.cast_pos.2 (by omega)
  exact nonneg_of_mul_nonneg_right (hy.trans h₁) pos

private theorem FinNrmEq.card_sub_mul_pow (hw : FinNrmEq N z n w) (h : MemNeImp N z n) (h3 : 3 ≤ N.card)
    (h0 : ∀ a ∈ N, ∀ b ∈ N, inner_ (z a) (z' b) = 0) :
    (N.card - 2) * n ^ 2 ≤ DefEqEq.sum3 N (fun v => z v ⊞₂ z' v) w := by
  rw [← hw.wdeg, DefEqEq.sum3, DefEqEq.sum3]
  refine sub_le_sub_right (Finset.sum_le_sum fun v fn94 => ?_) _
  have h₁ := hw.zero_le_inner_10 h h3 (y := z' v) (Finset.sum_eq_zero fun a ha => h0 a ha v fn94).ge
  linarith [DefEqEq.eqEq_add_le_eqEq w v (z v) (z' v)]

theorem FinNrmEq.card_sub_pow_mul (hw : FinNrmEq N z n w) (hw' : FinNrmEq N z' n' w') (h : MemNeImp N z n) (h' : MemNeImp N z' n')
    (h3 : 3 ≤ N.card) (h0 : ∀ a ∈ N, ∀ b ∈ N, inner_ (z a) (z' b) = 0) :
    ((N.card : ℝ) - 2) ^ 2 * (n ^ 2 + n' ^ 2) ≤ nrm (zero7 p N fun v => z v ⊞₂ z' v) ^ 2 := by
  obtain ⟨a, ha⟩ := Finset.card_pos.1 (show 0 < N.card by omega)
  have hc : (((N.card - 2 : ℕ) : ℝ≥0) : ℝ) = N.card - 2 := by
    rw [NNReal.coe_natCast, Nat.cast_sub (by omega), Nat.cast_ofNat]
  rw [← hc]
  refine pow_mul_le_nrm (hw.fin.box hw'.fin) _ ?_ ?_
  · have h₁ := DefEqEq.inner__le_inner_6 w w' a
    rw [hw.eq20 ha (h.norm a ha), hw'.eq20 ha (h'.norm a ha), h0 a ha a ha] at h₁
    rw [nrm_pow_eq_nrm_pow_add_nrm, hw.norm, hw'.norm]
    linarith
  · have h₁ := hw.card_sub_mul_pow h h3 h0
    have h₂ := hw'.card_sub_mul_pow h' h3 fun a ha b hb => (inner__eq_inner_ _ _).trans (h0 b hb a ha)
    simp only [eq70 (z' _)] at h₂
    rw [hc]
    linarith [DefEqEq.sum_add_sum_le_sum N (fun v => z v ⊞₂ z' v) hw.fin hw'.fin]

end CoreLib.ModP
