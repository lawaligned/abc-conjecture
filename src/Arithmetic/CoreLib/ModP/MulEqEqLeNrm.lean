module

public import Arithmetic.CoreLib.ModP.CurveReduction

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace CoreLib.ModP.AbcSetup
open MetricCone Convexity ProjLine
variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p]
variable {M : FinSystem.{0} K}

theorem eq201 {X : Type*} [MetricSpace X] [MetricCone X] {x y : X} (h : nrm x ^ 2 + nrm y ^ 2 ≤ 2 * inner_ x y) :
    x = y := by
  have h₁ := dist_pow_eq_pow_add x y
  have h₂ : dist x y ^ 2 = 0 := le_antisymm (by linarith) (sq_nonneg _)
  exact dist_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h₂)

theorem mul_inner__le_nrm {X : Type*} [MetricSpace X] [MetricCone X] (x y : X) : 2 * inner_ x y ≤ nrm x ^ 2 + nrm y ^ 2 := by
  have h₁ := dist_pow_eq_pow_add x y
  nlinarith [sq_nonneg (dist x y)]

theorem frobLimit_eq3 [DecidableEq (OnePoint K)] {a b c : OnePoint K} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    {y : OnePoint K → bool2 M} (hn : RFiltration.Opposite (y a) (y b)) (hz : RFiltration.Pred64 (y a) (y b) (y c)) (s : OnePoint K) :
    frobLimit p {a, b, c} y s = y c := by
  have elimEqGtInlInr : Struct39 (y a) (y b) (y c) := (hn.eq_pred_iff _).1 hz
  have hn' : y b ⊞₂ y a = 0 := by rw [eq70]; exact hn
  let y₀ : OnePoint K → bool2 M := fun v => if v = a then 0 else y v
  let α : OnePoint K → ℝ≥0 := fun v => if v = a then 1 else 0
  have hy : ∀ v, y v = y₀ v ⊞₂ α v • y a := fun v => by
    by_cases fn94 : v = a <;> simp [y₀, α, fn94]
  have hk : ∀ v ∈ ({a, b, c} : Finset (OnePoint K)), RFiltration.Pred64 (y a) (y b) (y₀ v) := fun v fn94 => by
    rw [hn.eq_pred_iff]
    simp only [Finset.mem_insert, Finset.mem_singleton] at fn94
    rcases fn94 with rfl | rfl | rfl
    · simp [y₀]
    · simpa [y₀, hab.symm, Struct39] using (struct50 hn').symm
    · simpa [y₀, hac.symm, Struct39] using elimEqGtInlInr
  have hsum : ∑ v ∈ ({a, b, c} : Finset (OnePoint K)), α v = 1 := by simp [α]
  have hsub : frobLimit p {a, b, c} y₀ s = frobLimit p {b, c} y₀ s :=
    frobLimit_eq_frobLimit3 p y₀ s (Finset.subset_insert _ _) fun v fn94 hv' => by
      rcases Finset.mem_insert.1 fn94 with rfl | fn94
      · simp [y₀]
      · exact absurd fn94 hv'
  rw [frobLimit_eq_frobLimit2 p _ y _ s fun v _ => hy v, frobLimit_eq_gt_smul p _ y₀ s hn hk α, hsum, one_smul, hsub,
    frobLimit_eq p y₀ s hbc]
  simp only [y₀, hab.symm, hac.symm, ite_false]
  rw [eq70 (y b)]
  exact Struct39.aux340 hn' elimEqGtInlInr.symm

theorem aux131 [DecidableEq (OnePoint K)] {a b c : OnePoint K} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (x y z : bool2 M) : ∃ l : OnePoint K → bool2 M, l a = x ∧ l b = y ∧ l c = z ∧ ∀ ξ : CurveReduction p M,
      DefEqEq.sum3 {a, b, c} l ξ = DefEqEq.eqEq3 a x ξ + DefEqEq.eqEq3 b y ξ + DefEqEq.eqEq3 c z ξ - ξ.fn179 := by
  let l : OnePoint K → bool2 M := fun v => if v = a then x else if v = b then y else z
  have la : l a = x := by simp [l]
  have lb : l b = y := by simp [l, hab.symm]
  have lc : l c = z := by simp [l, hac.symm, hbc.symm]
  refine ⟨l, la, lb, lc, fun ξ => ?_⟩
  rw [DefEqEq.sum3, Finset.sum_insert (by simp [hab, hac]), Finset.sum_pair hbc, la, lb, lc, add_assoc]

theorem le_add20 {a b c : OnePoint K} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) {n n' z : bool2 M}
    (hn : RFiltration.Opposite n n') (hz : Struct39 n n' z) {ξ : CurveReduction p M} (hξ : ξ.NeDefDefEq) :
    DefEqEq.eqEq3 a n ξ + DefEqEq.eqEq3 b n' ξ + DefEqEq.eqEq3 c z ξ - ξ.fn179 ≤ inner_ ξ (DefEqEq.fn274 _ z) := by
  classical
  obtain ⟨l, la, lb, lc, hl⟩ := aux131 (p := p) hab hac hbc n n' z
  have hh : zero7 p {a, b, c} l = DefEqEq.fn274 _ z := DefEqEq.eq454 _ _ fun s => by
    rw [zero_eq_frobLimit, DefEqEq.eq556, frobLimit_eq3 hab hac hbc (by rwa [la, lb]) (by rwa [la, lb, lc, hn.eq_pred_iff]), lc]
  have h := (leInner_zero2 p {a, b, c} l).le ξ hξ
  rwa [hh, hl] at h

theorem frobIter_neDef (u : bool2 M) : (DefEqEq.fn274 (Struct34.frobIter K p) u).NeDefDefEq := by simp [DefEqEq.NeDefDefEq, DefEqEq.integralStep_eq_zero]

theorem eqEq_add_eqEq_add {a b c : OnePoint K} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (x y z u : bool2 M) {ξ : CurveReduction p M}
    (hξ : ξ.NeDefDefEq) : DefEqEq.eqEq3 a x ξ + DefEqEq.eqEq3 b y ξ + DefEqEq.eqEq3 c z ξ - ξ.fn179 + (inner_ x u + inner_ y u + inner_ z u) ≤
      DefEqEq.eqEq3 a x (ξ ⊞₂ DefEqEq.fn274 _ u) + DefEqEq.eqEq3 b y (ξ ⊞₂ DefEqEq.fn274 _ u) + DefEqEq.eqEq3 c z (ξ ⊞₂ DefEqEq.fn274 _ u) -
        DefEqEq.fn179 (ξ ⊞₂ DefEqEq.fn274 _ u) := by
  classical
  obtain ⟨l, -, -, -, hl⟩ := aux131 (p := p) hab hac hbc x y z
  have h := DefEqEq.sum_add_sum_le_sum {a, b, c} l hξ (frobIter_neDef u)
  simpa only [hl, DefEqEq.eqEq_eq_inner_, DefEqEq.fn179, DefEqEq.integralStep_eq_zero, ENNReal.toReal_zero, sub_zero] using h

theorem eqEq_add_eqEq_le {a b : OnePoint K} (hab : a ≠ b) {n n' : bool2 M} (hn : RFiltration.Opposite n n') {ξ : CurveReduction p M}
    (hξ : ξ.NeDefDefEq) : DefEqEq.eqEq3 a n ξ + DefEqEq.eqEq3 b n' ξ ≤ ξ.fn179 := by
  have h := eqEq_add_eqEq_sub p hab n n' hξ
  rw [show n ⊞₂ n' = 0 from hn, ← MetricCone.zero_ge_zero_smul (0 : bool2 M), DefEqEq.smul_eq_smul35, MetricCone.zero_ge_zero_smul, inner__zero_eq_zero3] at h
  linarith

theorem mul_eqEq_le_nrm (s : OnePoint K) (z : bool2 M) (ξ : CurveReduction p M) : 2 * DefEqEq.eqEq3 s z ξ ≤ nrm z ^ 2 + nrm ξ ^ 2 := by
  have h₁ := DefEqEq.eqEq_le_inner_ ξ s z
  have h₂ := mul_inner__le_nrm z (ξ.eq20 s)
  rw [DefEqEq.nrm_eq_nrm14] at h₂
  linarith

theorem eq410 {s : OnePoint K} {z : bool2 M} {ξ : CurveReduction p M} (h : nrm z ^ 2 + nrm ξ ^ 2 ≤ 2 * DefEqEq.eqEq3 s z ξ) :
    ξ.eq20 s = z := by
  have h₁ := DefEqEq.eqEq_le_inner_ ξ s z
  exact (eq201 (by rw [DefEqEq.nrm_eq_nrm14]; linarith)).symm

structure Frame (η : CurveReduction p M) (a b c : OnePoint K) (n n' y : bool2 M) : Prop where
  field15 : a ≠ b
  ac : a ≠ c
  field31 : b ≠ c
  opposite2 : RFiltration.Opposite n n'
  fin : η.NeDefDefEq
  dg : η.fn179 ≤ DefEqEq.eqEq3 a n η + DefEqEq.eqEq3 b n' η
  full : nrm y ^ 2 + nrm η ^ 2 ≤ 2 * DefEqEq.eqEq3 c y η

namespace Frame
variable {η : CurveReduction p M} {a b c : OnePoint K} {n n' y z : bool2 M}

theorem inner__le_inner__add_mul_nrm_pow (h : Frame η a b c n n' y) (hz : Struct39 n n' z) {ε : ℝ≥0} (hε : 0 < ε) :
    inner_ y z ≤ inner_ η (DefEqEq.fn274 _ z) + ε * nrm z ^ 2 / 2 := by
  have h₁ := le_add20 h.field15 h.ac h.field31 h.opposite2 (hz.smul ε) h.fin
  rw [DefEqEq.smul_eq_smul35, inner__smul_eq_mul_inner_2] at h₁
  have h₂ := DefEqEq.eqEq_sub_eqEq_le_dist_mul η c y (ε • z)
  have h₃ := dist_pow_eq_pow_add y (ε • z)
  rw [inner__smul_eq_mul_inner_2, nrm_smul_eq_mul_nrm] at h₃
  have h₄ : nrm y = nrm η := by rw [← eq410 h.full, DefEqEq.nrm_eq_nrm14]
  have h₅ := sq_nonneg (dist y (ε • z) - nrm η)
  have hε' : (0 : ℝ) < ε := hε
  have h₆ : ε * inner_ y z ≤ ε * (inner_ η (DefEqEq.fn274 _ z) + ε * nrm z ^ 2 / 2) := by
    have h₇ := h.full
    rw [h₄] at h₃ h₇
    nlinarith [h.dg]
  exact le_of_mul_le_mul_left h₆ hε'

theorem inner__eq_inner_13 (h : Frame η a b c n n' y) (hz : Struct39 n n' z) : inner_ η (DefEqEq.fn274 _ z) = inner_ y z := by
  refine le_antisymm ?_ (le_of_forall_pos_le_add fun δ hδ => ?_)
  · simpa only [DefEqEq.eq556, eq410 h.full] using DefEqEq.inner__le_inner_6 η (DefEqEq.fn274 _ z) c
  · have hpos : 0 < δ / (nrm z ^ 2 + 1) := by positivity
    have h₁ : inner_ y z ≤ inner_ η (DefEqEq.fn274 _ z) + δ / (nrm z ^ 2 + 1) * nrm z ^ 2 / 2 :=
      h.inner__le_inner__add_mul_nrm_pow hz (ε := ⟨_, hpos.le⟩) hpos
    have h₂ : δ / (nrm z ^ 2 + 1) * nrm z ^ 2 ≤ δ := by
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      nlinarith
    linarith

theorem eqEq_eq10 (h : Frame η a b c n n' y) (hz : Struct39 n n' z) :
    DefEqEq.eqEq3 a z η = DefEqEq.eqEq3 a n η + inner_ y (z ⊞₂ n') := by
  have hn' : n' ⊞₂ n = 0 := by rw [eq70]; exact h.opposite2
  have hk : Struct39 n n' (z ⊞₂ n') := hz.box h.opposite2 (struct50 hn').symm
  have h₁ := DefEqEq.eqEq_add_le_eqEq η a n (z ⊞₂ n')
  rw [eq70 n, Struct39.aux340 hn' hz.symm, inner__eq_inner_, h.inner__eq_inner_13 hk] at h₁
  have h₂ := eqEq_add_eqEq_sub p h.field15 z n' h.fin
  rw [h.inner__eq_inner_13 hk] at h₂
  linarith [h.dg]
end Frame

end CoreLib.ModP.AbcSetup
