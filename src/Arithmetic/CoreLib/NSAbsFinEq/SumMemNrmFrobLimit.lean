module

public import Arithmetic.CoreLib.ModP.FrobLimitMapPtEmbEqGtSmulPtEmb
public import Arithmetic.CoreLib.ModP.Count
public import Arithmetic.CoreLib.FieldSystem.FieldSystem
import Arithmetic.CoreLib.ModP.SumEqInftyAdd
import Arithmetic.CoreLib.ModP.SumNrmZeroOne

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

namespace CoreLib.NSAbsFinEq

section Sec36
open CoreLib.ModP MetricCone
variable {K : Type} [Field K] [Infinite K] {M : FinSystem.{0} K} (p : ℕ) [Fact p.Prime] [CharP K p] [PerfectRing K p]

theorem sum_mem_nrm_frobLimit (hM : M.totalOf = 1) (N N' : Finset (OnePoint K)) (hd : Disjoint N N') (h3 : 3 ≤ N'.card)
    (a r q : OnePoint K → bool2 M) (h0 : ∀ v, (a v).average = 0 ∧ (r v).average = 0 ∧ (q v).average = 0) (ξ : ℝ≥0)
    (hξ : (N'.card : ℝ) - 2 ≤ ξ) (s : OnePoint K) :
    ∑ v ∈ N, (MetricCone.nrm (frobLimit p N' q s) ^ 2 / ξ - dist (a v) (ξ⁻¹ • frobLimit p N' q v) * MetricCone.nrm (frobLimit p N' q s) +
        ∑ t ∈ N', MetricCone.inner_ (q t) (r v)) -
      MetricCone.nrm (frobLimit p N' q s) * (∑ t ∈ N', MetricCone.nrm (q t) - MetricCone.nrm (frobLimit p N' q s)) ≤
    MetricCone.inner_ (frobLimit p N (fun v => a v ⊞₂ r v) s) (frobLimit p N' q s) := by
  have hg := leInner_zero2 p N' q
  have hh := leInner_zero2 p N fun v => a v ⊞₂ r v
  have h6 : (3 : ℝ) ≤ N'.card := by exact_mod_cast h3
  have h8 : ξ ≠ 0 := by rintro rfl; simp at hξ; linarith
  have h₁ := hh.le _ hg.fin
  have h₂ := ProjLine.DefEqEq.inner__le_inner_6 (zero7 p N' q) (zero7 p N fun v => a v ⊞₂ r v) s
  rw [zero_eq_frobLimit, zero_eq_frobLimit] at h₂
  have comm : ∀ {X : Type} [MetricSpace X] [MetricCone X] (x y : X), MetricCone.inner_ x y = MetricCone.inner_ y x := fun x y => by
    unfold MetricCone.inner_; rw [dist_comm]; ring
  have self : ∀ x : CurveReduction p M, MetricCone.inner_ x x = MetricCone.nrm x ^ 2 := fun x => by unfold MetricCone.inner_; simp
  rw [← nrm_zero_eq_nrm]
  have h9 : (zero7 p N' q).fn179 ≤ MetricCone.nrm (zero7 p N' q) * (∑ t ∈ N', MetricCone.nrm (q t) - MetricCone.nrm (zero7 p N' q)) := by
    have e := hg.eq
    have : ∑ t ∈ N', ProjLine.DefEqEq.eqEq3 t (q t) (zero7 p N' q) ≤ ∑ t ∈ N', MetricCone.nrm (zero7 p N' q) * MetricCone.nrm (q t) :=
      Finset.sum_le_sum fun t _ => by
        have := ProjLine.DefEqEq.eqEq_sub_eqEq_le_dist_mul (zero7 p N' q) t (q t) 0
        rw [ProjLine.DefEqEq.eqEq_zero_eq_zero4] at this
        unfold MetricCone.nrm at *
        linarith
    unfold ProjLine.DefEqEq.sum3 at e
    rw [← Finset.mul_sum] at this
    nlinarith
  have fn94 : ∀ v ∈ N, MetricCone.nrm (zero7 p N' q) ^ 2 / ξ - dist (a v) (ξ⁻¹ • frobLimit p N' q v) * MetricCone.nrm (zero7 p N' q) +
      ∑ t ∈ N', MetricCone.inner_ (q t) (r v) ≤ ProjLine.DefEqEq.eqEq3 v (a v ⊞₂ r v) (zero7 p N' q) := fun v fn94 => by
    have c₁ := inner__zero_div_le p N' q (by omega) (Finset.disjoint_left.1 hd fn94) ξ hξ h8 (zero7 p N' q)
    have c₂ := ProjLine.DefEqEq.eqEq_sub_eqEq_le_dist_mul (zero7 p N' q) v (ξ⁻¹ • frobLimit p N' q v) (a v)
    have c₃ := ProjLine.DefEqEq.eqEq_add_le_eqEq (zero7 p N' q) v (a v) (r v)
    have c₄ := hg.le (ProjLine.DefEqEq.fn274 _ (r v)) (by unfold ProjLine.DefEqEq.NeDefDefEq; rw [ProjLine.DefEqEq.integralStep_eq_zero]; simp)
    rw [ProjLine.DefEqEq.sum_eq_sum_mem_inner_] at c₄
    rw [self] at c₁
    rw [dist_comm] at c₂
    linarith
  have hs := Finset.sum_le_sum fn94
  unfold ProjLine.DefEqEq.sum3 at h₁
  rw [comm (frobLimit p N _ s)]
  linarith

open Classical in
theorem le_add20 (hM : M.totalOf = 1) (s t u : OnePoint K) (hst : s ≠ t) (h6 : s ≠ u) (htu : t ≠ u)
    (z : OnePoint K → bool2 M) : MetricCone.nrm (frobLimit p {s, t, u} z s) ^ 2 ≤
      MetricCone.inner_ (z s) (frobLimit p {s, t, u} z s) + MetricCone.inner_ (z t ⊞₂ z u) (frobLimit p {s, t, u} z s) := by
  have hh := leInner_zero2 p {s, t, u} z
  have e := hh.eq
  unfold ProjLine.DefEqEq.sum3 at e
  rw [Finset.sum_insert (by simp [hst, h6]), Finset.sum_pair htu] at e
  have h₁ := ProjLine.DefEqEq.eqEq_le_inner_ (zero7 p {s, t, u} z) s (z s)
  have h₂ := eqEq_add_eqEq_sub p htu (z t) (z u) hh.fin
  have h₃ := ProjLine.DefEqEq.inner__le_inner_6 (zero7 p {s, t, u} z) (ProjLine.DefEqEq.fn274 _ (z t ⊞₂ z u)) s
  rw [ProjLine.DefEqEq.eq556, zero_eq_frobLimit] at h₃
  rw [zero_eq_frobLimit] at h₁
  have comm : MetricCone.inner_ (frobLimit p {s, t, u} z s) (z t ⊞₂ z u) = MetricCone.inner_ (z t ⊞₂ z u) (frobLimit p {s, t, u} z s) := by
    unfold MetricCone.inner_; rw [dist_comm]; ring
  rw [← nrm_zero_eq_nrm]
  linarith

open Classical in
noncomputable def fn103 (x y z : bool2 M) : bool2 M :=
  frobLimit p {((0 : K) : OnePoint K), ((1 : K) : OnePoint K), OnePoint.infty}
    (fun v => if v = (0 : K) then x else if v = (1 : K) then y else z) OnePoint.infty

theorem nrm_eq_nrm17 (x y z : bool2 M) : MetricCone.nrm (fn103 p x y z) = MetricCone.nrm (fn103 p y x z) :=
  NSAddEq.nrm_frobLimit_zeroOne_eq (by simp) (by simp) (by simp) _
theorem nrm_eq_nrm7 (x y z : bool2 M) : MetricCone.nrm (fn103 p x y z) = MetricCone.nrm (fn103 p x z y) :=
  NSAddEq.nrm_frobLimit_zeroOne_eq_nrm_frobLimit_zeroOne (by simp) (by simp) (by simp) _
end Sec36

open CoreLib.ModP MetricCone in
theorem nrm_zero_one_zero {K : Type} [Field K] [Infinite K] [CharP K 2] [PerfectRing K 2] {M : FinSystem.{0} K} (hM : M.totalOf = 1)
    (z : Fin 4 → Fin 4 → bool2 M) (hz : ∀ i j, z i j = z j i) :
    MetricCone.nrm (fn103 2 (z 0 1) (z 0 2) (z 0 3)) ^ 2 + MetricCone.nrm (fn103 2 (z 1 0) (z 1 2) (z 1 3)) ^ 2 +
      MetricCone.nrm (fn103 2 (z 2 0) (z 2 1) (z 2 3)) ^ 2 + MetricCone.nrm (fn103 2 (z 3 0) (z 3 1) (z 3 2)) ^ 2 +
      (MetricCone.nrm (z 0 1 ⊞₂ z 2 3) ^ 2 + MetricCone.nrm (z 0 2 ⊞₂ z 1 3) ^ 2 + MetricCone.nrm (z 0 3 ⊞₂ z 1 2) ^ 2) -
      2 * (MetricCone.nrm (z 0 1) ^ 2 + MetricCone.nrm (z 0 2) ^ 2 + MetricCone.nrm (z 0 3) ^ 2 + MetricCone.nrm (z 1 2) ^ 2 +
        MetricCone.nrm (z 1 3) ^ 2 + MetricCone.nrm (z 2 3) ^ 2) ≤
    MetricCone.nrm (fn103 2 (z 0 1 ⊞₂ z 2 3) (z 0 2 ⊞₂ z 1 3) (z 0 3 ⊞₂ z 1 2)) ^ 2 := by
  let _ : Algebra (ZMod 2) K := ZMod.algebra K 2
  let ℓ : OnePoint (ZMod 2) → ZMod 2 → bool2 M := fun j a => j.elim (if a = 0 then z 0 3 else z 1 2) fun s =>
    if s = 0 then (if a = 0 then z 0 1 else z 2 3) else if a = 0 then z 0 2 else z 1 3
  have count := NSAddEq.sum_nrm_zero_one (fn103 2) (fun x y u => ⟨_, by simp, by simp, by simp, rfl⟩) ℓ
  have sum : ∀ g : ZMod 2 → ℝ, ∑ a, g a = g 0 + g 1 := Fin.sum_univ_two
  have two : (1 + 1 : ZMod 2) = 0 := rfl
  simp only [NSAddEq.sum_eq_infty_add, sum, ℓ, OnePoint.elim_infty, OnePoint.elim_some, two, add_zero, zero_add, one_ne_zero,
    ↓reduceIte] at count
  rw [hz 1 0, hz 2 0, hz 2 1, hz 3 0, hz 3 1, hz 3 2, nrm_eq_nrm7 2 (z 0 1) (z 1 2), nrm_eq_nrm7 2 (z 0 2),
    nrm_eq_nrm17 2 (z 0 2) (z 2 3), nrm_eq_nrm17 2 (z 0 3), nrm_eq_nrm7 2 (z 1 3), nrm_eq_nrm17 2 (z 1 3)]
  linarith

end CoreLib.NSAbsFinEq
