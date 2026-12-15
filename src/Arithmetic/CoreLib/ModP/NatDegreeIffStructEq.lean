module

public import Arithmetic.CoreLib.ModP.PowDvdLoc

@[expose] public section

open Polynomial
noncomputable section
namespace CoreLib.ModP.NSAux14

variable {k : Type} [Field k] {ι : Type}

structure Struct38 (m : ι → ℕ) (N : Finset ι) (b l : ι → OnePoint k) (D : ℕ) (x y : k[X]) : Prop where
  natDegreeLe : x.natDegree ≤ D
  natDegreeLe2 : y.natDegree ≤ D
  memPowDvdElimEq : ∀ v ∈ N, PowDvdLoc (b v) D (m v) (elimEqGtSubMul (l v) x y)

def elimSubEq (l : OnePoint k) (x y : k[X]) : k[X] := l.elim (-y) fun _ => x

theorem elimEq_mul_eq_mul (l : OnePoint k) (c x y : k[X]) : elimEqGtSubMul l (c * x) (c * y) = c * elimEqGtSubMul l x y := by
  induction l using OnePoint.rec with
  | infty => rfl
  | coe v =>
    change c * y - C v * (c * x) = c * (y - C v * x)
    ring

theorem elimEq_eq_elimEq_elimEq (l : OnePoint k) (x y x' y' : k[X]) :
    elimEqGtSubMul l (x - x') (y - y') = elimEqGtSubMul l x y - elimEqGtSubMul l x' y' := by
  induction l using OnePoint.rec with
  | infty => rfl
  | coe v =>
    change y - y' - C v * (x - x') = y - C v * x - (y' - C v * x')
    ring

theorem elimEq_natDegree_le (l : OnePoint k) {D : ℕ} {x y : k[X]} (hx : x.natDegree ≤ D) (hy : y.natDegree ≤ D) :
    (elimEqGtSubMul l x y).natDegree ≤ D := by
  induction l using OnePoint.rec with
  | infty => exact hx
  | coe v => exact (natDegree_sub_le _ _).trans (max_le hy ((natDegree_C_mul_le _ _).trans hx))

theorem elimSub_natDegree_le (l : OnePoint k) {D : ℕ} {x y : k[X]} (hx : x.natDegree ≤ D) (hy : y.natDegree ≤ D) :
    (elimSubEq l x y).natDegree ≤ D := by
  induction l using OnePoint.rec with
  | infty => exact (natDegree_neg y).trans_le hy
  | coe v => exact hx

theorem mul_sub_mul_eq (l : OnePoint k) (x y x' y' : k[X]) :
    x * y' - y * x' = elimSubEq l x y * elimEqGtSubMul l x' y' - elimEqGtSubMul l x y * elimSubEq l x' y' := by
  induction l using OnePoint.rec with
  | infty =>
    change _ = -y * x' - x * -y'
    ring
  | coe v =>
    change _ = x * (y' - C v * x') - (y - C v * x) * x'
    ring

variable {m : ι → ℕ} {N : Finset ι} {b l : ι → OnePoint k} {D D' : ℕ} {x y x' y' : k[X]}

theorem natDegree_iff_struct_eq {n : ι → ℕ} : NatDegreeLeAndNatDegreeLe n N b l D x y ↔ Struct38 (fun v => 2 * n v) N b l D x y :=
  ⟨fun h => ⟨h.1, h.2.1, fun v fn94 => (powDvd_iff_eq_zero (elimEq_natDegree_le _ h.1 h.2.1)).2 (h.2.2 v fn94)⟩,
    fun h => ⟨h.natDegreeLe, h.natDegreeLe2, fun v fn94 => (powDvd_iff_eq_zero (elimEq_natDegree_le _ h.natDegreeLe h.natDegreeLe2)).1 (h.memPowDvdElimEq v fn94)⟩⟩

theorem Struct38.fn300 (h : Struct38 m N b l D x y) (v : ι) : (elimEqGtSubMul (l v) x y).natDegree ≤ D := elimEq_natDegree_le _ h.natDegreeLe h.natDegreeLe2

theorem Struct38.mul {m' : ι → ℕ} (h : Struct38 m N b l D x y) {E : ℕ} {c : k[X]} (hc : c.natDegree ≤ E) {e : ι → ℕ}
    (he : ∀ v ∈ N, PowDvdLoc (b v) E (e v) c) (hm : ∀ v ∈ N, m' v ≤ e v + m v) :
    Struct38 m' N b l (E + D) (c * x) (c * y) :=
  ⟨natDegree_mul_le.trans (add_le_add hc h.natDegreeLe), natDegree_mul_le.trans (add_le_add hc h.natDegreeLe2), fun v fn94 => by
    rw [elimEq_mul_eq_mul]
    exact (PowDvdLoc.mul hc (h.fn300 v) (he v fn94) (h.memPowDvdElimEq v fn94)).mono (hm v fn94)⟩

theorem Struct38.mul22 (h : Struct38 m N b l D x y) (a : k) : Struct38 m N b l D (C a * x) (C a * y) :=
  ⟨(natDegree_C_mul_le _ _).trans h.natDegreeLe, (natDegree_C_mul_le _ _).trans h.natDegreeLe2, fun v fn94 => by
    rw [elimEq_mul_eq_mul]
    exact (h.memPowDvdElimEq v fn94).mul22 a⟩

theorem Struct38.aux36 (h : Struct38 m N b l D x y) (h' : Struct38 m N b l D x' y') : Struct38 m N b l D (x - x') (y - y') :=
  ⟨(natDegree_sub_le _ _).trans (max_le h.natDegreeLe h'.natDegreeLe), (natDegree_sub_le _ _).trans (max_le h.natDegreeLe2 h'.natDegreeLe2),
    fun v fn94 => by
      rw [elimEq_eq_elimEq_elimEq]
      exact (h.memPowDvdElimEq v fn94).aux36 (h'.memPowDvdElimEq v fn94)⟩

theorem Struct38.add_eq_sum_mem (hb : Set.InjOn b N) (h : Struct38 m N b l D x y) (h' : Struct38 m N b l D' x' y')
    (hd : x * y' - y * x' ≠ 0) : ∃ (e : ℕ) (r : k[X]), D + D' = ∑ v ∈ N, m v + e ∧ r.natDegree ≤ e ∧
      x * y' - y * x' = prodMemPow m N b * r := by
  refine eq_sum_mem_add m b N hb hd ((natDegree_sub_le _ _).trans (max_le
    (natDegree_mul_le.trans (add_le_add h.natDegreeLe h'.natDegreeLe2)) (natDegree_mul_le.trans (add_le_add h.natDegreeLe2 h'.natDegreeLe))))
    fun v fn94 => ?_
  rw [mul_sub_mul_eq (l v)]
  refine PowDvdLoc.aux36 ?_ ?_
  · simpa using PowDvdLoc.mul (elimSub_natDegree_le (l v) h.natDegreeLe h.natDegreeLe2) (h'.fn300 v) (powDvd_zero3 _ _ _) (h'.memPowDvdElimEq v fn94)
  · exact PowDvdLoc.mul (m' := 0) (h.fn300 v) (elimSub_natDegree_le (l v) h'.natDegreeLe h'.natDegreeLe2) (h.memPowDvdElimEq v fn94) (powDvd_zero3 _ _ _)

theorem Struct38.sum_le7 (hb : Set.InjOn b N) (h : Struct38 m N b l D x y) (h' : Struct38 m N b l D' x' y')
    (hd : x * y' - y * x' ≠ 0) : ∑ v ∈ N, m v ≤ D + D' := by
  obtain ⟨e, -, he, -⟩ := h.add_eq_sum_mem hb h' hd
  omega

section Step
variable [DecidableEq ι] {v : ι}

theorem Struct38.add11 (h : Struct38 m N b l D x y) (fn94 : PowDvdLoc (b v) D (m v + 1) (elimEqGtSubMul (l v) x y)) :
    Struct38 (m + Pi.single v 1) N b l D x y :=
  ⟨h.natDegreeLe, h.natDegreeLe2, fun w hw => by
    by_cases e : w = v
    · subst e
      simpa using fn94
    · simpa [e] using h.memPowDvdElimEq w hw⟩

theorem Struct38.struct_add_single_one (h : Struct38 m N b l D x y) (v : ι) :
    Struct38 (m + Pi.single v 1) N b l (1 + D) (mulSum (b v) * x) (mulSum (b v) * y) := by
  refine h.mul (mulSum_natDegree_le_one (b v)) (e := Pi.single v 1) (fun w _ => ?_) fun w _ => by simp [add_comm]
  by_cases e : w = v
  · subst e
    simpa using powDvd_mulSum_pow (b w) 1
  · simpa [e] using powDvd_zero3 _ _ _

theorem Struct38.aux29 (h : Struct38 m N b l D x y) (h' : Struct38 m N b l D' x' y') (hD : D ≤ D') (hd : x * y' - y * x' ≠ 0)
    (fn94 : v ∈ N) : ∃ (E E' : ℕ) (z w z' w' : k[X]), E + E' = D + D' + 1 ∧ Struct38 (m + Pi.single v 1) N b l E z w ∧
      Struct38 (m + Pi.single v 1) N b l E' z' w' ∧ z * w' - w * z' ≠ 0 := by
  have hl : mulSum (b v) * (x * y' - y * x') ≠ 0 := mul_ne_zero (mulSum_monic _).ne_zero hd
  by_cases hx : PowDvdLoc (b v) D (m v + 1) (elimEqGtSubMul (l v) x y)
  · refine ⟨D, 1 + D', _, _, _, _, by omega, h.add11 hx, h'.struct_add_single_one v, fun e => hl ?_⟩
    rw [← e]
    ring
  · obtain ⟨e, rfl⟩ : ∃ e, D' = e + D := ⟨D' - D, by omega⟩
    have hu : Struct38 m N b l (e + D) (elimPowEq (b v) e * x) (elimPowEq (b v) e * y) :=
      h.mul (elimPow_natDegree_le _ _) (e := 0) (fun w _ => powDvd_zero3 _ _ _) fun w _ => by simp
    have hu' : ¬ PowDvdLoc (b v) (e + D) (m v + 1) (elimEqGtSubMul (l v) (elimPowEq (b v) e * x) (elimPowEq (b v) e * y)) := by
      rwa [elimEq_mul_eq_mul, PowDvdLoc, loc_add_mul_eq _ (elimPow_natDegree_le _ _) (h.fn300 v), loc_elimPow_eq_one, one_mul]
    obtain ⟨a, ha⟩ := (hu.memPowDvdElimEq v fn94).powDvd_add_one_sub (h'.memPowDvdElimEq v fn94) hu'
    rw [← elimEq_mul_eq_mul, ← elimEq_eq_elimEq_elimEq] at ha
    refine ⟨1 + D, e + D, _, _, _, _, by omega, h.struct_add_single_one v, (h'.aux36 (hu.mul22 a)).add11 ha, fun e => hl ?_⟩
    rw [← e]
    ring

end Step

theorem Struct38.order (h : Struct38 m N b l D x y) (h' : Struct38 m N b l D' x' y') (hd : x * y' - y * x' ≠ 0) :
    ∃ (E E' : ℕ) (z w z' w' : k[X]), E ≤ E' ∧ E + E' = D + D' ∧ Struct38 m N b l E z w ∧ Struct38 m N b l E' z' w' ∧
      z * w' - w * z' ≠ 0 := by
  rcases le_total D D' with hD | hD
  · exact ⟨D, D', x, y, x', y', hD, rfl, h, h', hd⟩
  · refine ⟨D', D, x', y', x, y, hD, add_comm _ _, h', h, fun e => hd ?_⟩
    rw [← neg_eq_zero, ← e]
    ring

theorem aux382 (m : ι → ℕ) (N : Finset ι) (b l : ι → OnePoint k) :
    ∃ (D D' : ℕ) (x y x' y' : k[X]), D ≤ D' ∧ D + D' = ∑ v ∈ N, m v ∧ Struct38 m N b l D x y ∧ Struct38 m N b l D' x' y' ∧
      x * y' - y * x' ≠ 0 := by
  classical
  induction hs : ∑ v ∈ N, m v generalizing m with
  | zero =>
    have hm : ∀ v ∈ N, m v = 0 := Finset.sum_eq_zero_iff.1 hs
    refine ⟨0, 0, 1, 0, 0, 1, le_rfl, rfl, ⟨by simp, by simp, fun v fn94 => ?_⟩, ⟨by simp, by simp, fun v fn94 => ?_⟩,
      by simp⟩
    all_goals
      rw [hm v fn94]
      exact powDvd_zero3 _ _ _
  | succ s ih =>
    obtain ⟨v, fn94, hm⟩ : ∃ v ∈ N, m v ≠ 0 := Finset.exists_ne_zero_of_sum_ne_zero (by omega)
    obtain ⟨m', rfl⟩ : ∃ m' : ι → ℕ, m = m' + Pi.single v 1 := by
      refine ⟨m - Pi.single v 1, funext fun w => ?_⟩
      by_cases e : w = v
      · subst e
        simp only [Pi.add_apply, Pi.sub_apply, Pi.single_eq_same]
        omega
      · simp [e]
    have hs' : ∑ w ∈ N, m' w = s := by
      simpa [Finset.sum_add_distrib, Finset.sum_pi_single', fn94] using hs
    obtain ⟨D, D', x, y, x', y', hD, hsum, h, h', hd⟩ := ih m' hs'
    obtain ⟨E, E', z, w, z', w', hE, g, g', Sec26⟩ := h.aux29 h' hD hd fn94
    obtain ⟨F, F', p, q, p', q', hF, hF', f, f', fd⟩ := g.order g' Sec26
    exact ⟨F, F', p, q, p', q', hF, by omega, f, f', fd⟩

theorem eq299 (m : ι → ℕ) (N : Finset ι) (b l : ι → OnePoint k) (hb : Set.InjOn b N) :
    ∃ (D D' : ℕ) (x y x' y' : k[X]), D ≤ D' ∧ D + D' = ∑ v ∈ N, m v ∧ Struct38 m N b l D x y ∧ Struct38 m N b l D' x' y' ∧
      x * y' - y * x' = prodMemPow m N b := by
  obtain ⟨D, D', x, y, x', y', hD, hsum, h, h', hd⟩ := aux382 m N b l
  obtain ⟨e, r, he, hr, h6⟩ := h.add_eq_sum_mem hb h' hd
  obtain ⟨c, rfl⟩ : ∃ c, C c = r := natDegree_eq_zero.1 (by omega)
  have hc : c ≠ 0 := fun e => hd (by rw [h6, e, C_0, mul_zero])
  refine ⟨D, D', x, y, C c⁻¹ * x', C c⁻¹ * y', hD, hsum, h, h'.mul22 _, ?_⟩
  calc x * (C c⁻¹ * y') - y * (C c⁻¹ * x') = C c⁻¹ * (x * y' - y * x') := by ring
    _ = prodMemPow m N b * C (c * c⁻¹) := by rw [h6, C_mul]; ring
    _ = prodMemPow m N b := by rw [mul_inv_cancel₀ hc, C_1, mul_one]

end CoreLib.ModP.NSAux14
