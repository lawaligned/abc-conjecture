module

public import Arithmetic.CoreLib.ModP.PtEmb
public import Arithmetic.CoreLib.RFiltration.TendstoEqGtAux

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace CoreLib.ModP.NSMemIffMem
open MetricCone Convexity ProjLine
variable {K : Type} [Field K] {M : FinSystem.{0} K} {k k' : ℕ}

theorem ptMatrix_zero_mul_ptMatrix_zero_one_ne {v w : OnePoint K} (h : v ≠ w) :
    ptMatrix v 0 0 * ptMatrix w 0 1 ≠ ptMatrix v 0 1 * ptMatrix w 0 0 := by
  cases v <;> cases w <;> simp_all [ptMatrix, eq_comm]

def eqPtMatrixDet (nd : Fin k ↪ OnePoint K) (y : Fin k → bool2 M) (R : ℕ) : Data2 M k where
  g v := ptMatrix (nd v)
  det v := by rw [ptMatrix_det_eq_one]; exact one_ne_zero
  field16 _ _ h := ptMatrix_zero_mul_ptMatrix_zero_one_ne (nd.injective.ne h)
  z v := fn54 R (y v)
  R _ := R
  int _ := integralIn10 R _

theorem eqPt_mulSum_pointOf_eq (nd : Fin k ↪ OnePoint K) (y : Fin k → bool2 M) (R : ℕ) (v : Fin k) :
    (eqPtMatrixDet nd y R).mulSum v (pointOf (nd v)) = 0 := (ptMatrix_zero_mul_pointOf _ _).2 rfl

theorem zero_eq_smul_zero {g g' : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) {p : K × K} (hp : p ≠ 0)
    (h : g 0 0 * p.1 + g 0 1 * p.2 = 0) (h' : g' 0 0 * p.1 + g' 0 1 * p.2 = 0) : ∃ c : K, g' 0 = c • g 0 := by
  have cross : g 0 0 * g' 0 1 = g 0 1 * g' 0 0 := by
    rcases ne_or_eq p.1 0 with h₁ | h₁
    · exact mul_right_cancel₀ h₁ (by linear_combination g' 0 1 * h - g 0 1 * h')
    · have h₂ : p.2 ≠ 0 := fun h₂ => hp (Prod.ext h₁ h₂)
      exact mul_right_cancel₀ h₂ (by linear_combination g 0 0 * h' - g' 0 0 * h)
  rw [Matrix.det_fin_two] at hg
  rcases ne_or_eq (g 0 0) 0 with h₀ | h₀
  · refine ⟨g' 0 0 / g 0 0, funext fun i => ?_⟩
    fin_cases i
    · simp [h₀]
    · simp only [Fin.mk_one, Pi.smul_apply, smul_eq_mul]
      field_simp
      linear_combination cross
  · have h₁ : g 0 1 ≠ 0 := fun h₁ => hg (by simp [h₀, h₁])
    refine ⟨g' 0 1 / g 0 1, funext fun i => ?_⟩
    fin_cases i
    · simp only [Fin.zero_eta, Pi.smul_apply, smul_eq_mul]
      field_simp
      linear_combination -cross
    · simp [h₁]

theorem injective3 (D : Data2 M k) {nd : Fin k → OnePoint K} (hg : ∀ v, D.mulSum v (pointOf (nd v)) = 0) :
    Function.Injective nd := fun v w e => by
  by_contra h6
  obtain ⟨c, hc⟩ := zero_eq_smul_zero (g' := D.g w) (D.det v) (ne_zero34 (nd v)) (hg v) (e ▸ hg w)
  refine D.field16 h6 ?_
  simp only [hc, Pi.smul_apply, smul_eq_mul]
  ring

theorem zero_eq_zero23 (R : ℕ) : fn54 R (0 : M.F) = 0 := (IntegralIn.trivObj.mono R.zero_le).fn54

theorem le265 (R : ℕ) {x y : M.F} (h : x ≤ y) : fn54 R x ≤ fn54 R y :=
  fun _ => RFiltration.aux_le_aux2 _ h _

theorem eq526 {M' : FinSystem.{0} K} (φ : M.toLatticeSystem.Hom M'.toLatticeSystem)
    (hφ : ∀ A : M.Sub Unit, FinSystem.dimOf (M := M') (φ.app Unit A) = FinSystem.dimOf A) (R : ℕ) (x : M.F) :
    FinSystem.fn101 φ hφ (fn54 R x) = fn54 R (FinSystem.fn101 φ hφ x) := by
  rw [fn54, fn54, ← FinSystem.aux_eq_aux13]
  rfl

variable [Infinite K]

theorem smul_eq6 (D : Data2 M k) (D' : Data2 M k') (e : Fin k ↪ Fin k') {nd : Fin k → OnePoint K}
    (hg : ∀ v, D.mulSum v (pointOf (nd v)) = 0) (hg' : ∀ v, D'.mulSum (e v) (pointOf (nd v)) = 0) (hz : ∀ v, D'.z (e v) = D.z v)
    (h0 : ∀ w ∉ Set.range e, D'.z w = 0) (p : K × K) {c : K} (hc : c ≠ 0) : D'.eqGtTheoremPred.eq20 (c • p) = D.eqGtTheoremPred.eq20 p := by
  simpa using smul_eq_aux_sum D D' e 0 (fun v => zero_eq_smul_zero (D.det v) (ne_zero34 _) (hg v) (hg' v))
    (fun v => by simp [hz]) h0 p c hc

def eqPtPointOfVariable (nd : Fin k ↪ OnePoint K) (y : Fin k → bool2 M) (R : ℕ) (s : OnePoint K) : bool2 M := (eqPtMatrixDet nd y R).eqGtTheoremPred.eq20 (pointOf s)

variable (nd : Fin k ↪ OnePoint K) (y y' : Fin k → bool2 M) (R R' : ℕ) (s : OnePoint K)

theorem pointOf_eq_eqPt (D : Data2 M k) (hg : ∀ v, D.mulSum v (pointOf (nd v)) = 0) (hz : ∀ v, D.z v = fn54 R (y v)) :
    D.eqGtTheoremPred.eq20 (pointOf s) = eqPtPointOfVariable nd y R s := by
  simpa [eqPtPointOfVariable] using smul_eq6 (eqPtMatrixDet nd y R) D (.refl _) (eqPt_mulSum_pointOf_eq nd y R) hg hz (fun w hw => (hw ⟨w, rfl⟩).elim)
    (pointOf s) one_ne_zero

theorem eqPt_eq_eqPt {arg21 : Fin k' ↪ OnePoint K} {y' : Fin k' → bool2 M} (e : Fin k ↪ Fin k') (hn : ∀ v, arg21 (e v) = nd v)
    (hy : ∀ v, y' (e v) = y v) (h0 : ∀ w ∉ Set.range e, y' w = 0) : eqPtPointOfVariable arg21 y' R s = eqPtPointOfVariable nd y R s := by
  simpa [eqPtPointOfVariable] using smul_eq6 (eqPtMatrixDet nd y R) (eqPtMatrixDet arg21 y' R) e (eqPt_mulSum_pointOf_eq nd y R)
    (fun v => hn v ▸ eqPt_mulSum_pointOf_eq arg21 y' R (e v))
    (fun v => congrArg (fn54 R) (hy v)) (fun w hw => (congrArg (fn54 R) (h0 w hw)).trans (zero_eq_zero23 R))
    (pointOf s) one_ne_zero

theorem dist_eqPt_le_sum : dist (eqPtPointOfVariable nd y R s) (eqPtPointOfVariable nd y' R' s) ≤ ∑ v, dist (fn54 R (y v)) (fn54 R' (y' v)) :=
  dist_le_sum_dist4 (eqPtMatrixDet nd y R) (eqPtMatrixDet nd y' R') rfl _ (ne_zero34 s)

theorem sum_inner__le_inner__eqPt (u : bool2 M) : ∑ v, inner_ (fn54 R (y v)) u ≤ inner_ (eqPtPointOfVariable nd y R s) u :=
  aux9 (eqPtMatrixDet nd y R) _ (ne_zero34 s) u

theorem eqPt_average_eq_sum : (eqPtPointOfVariable nd y R s).average = ∑ v, (fn54 R (y v)).average := (eqPtMatrixDet nd y R).average_eq_sum_average (ne_zero34 s)

theorem eqPt_step_eq_eqPt (s' : OnePoint K) (a : ℝ) : val ((eqPtPointOfVariable nd y R s).step a) = val ((eqPtPointOfVariable nd y R s').step a) :=
  (SatIsSaturatedNamespace.dimOf_eq3 _ (ne_zero34 s)).trans (SatIsSaturatedNamespace.dimOf_eq3 _ (ne_zero34 s')).symm

theorem eqPt_le_eqPt (h : ∀ v, y v ≤ y' v) : eqPtPointOfVariable nd y R s ≤ eqPtPointOfVariable nd y' R s := fun a =>
  SatIsSaturatedNamespace.le244 (step_le_step8 (eqPtMatrixDet nd y R) (eqPtMatrixDet nd y' R) rfl (fun v => le265 R (h v)) a) _

theorem eqPt_eq_eqPt_aux (q : Fin k → ℤ) (h : ∀ v, fn54 R' (y' v) = (fn54 R (y v)).aux30 (q v)) :
    eqPtPointOfVariable nd y' R' s = (eqPtPointOfVariable nd y R s).aux30 (∑ v, q v : ℤ) := by
  simpa [eqPtPointOfVariable] using smul_eq_aux_sum (eqPtMatrixDet nd y R) (eqPtMatrixDet nd y' R') (.refl _) q (fun v => ⟨1, (one_smul _ _).symm⟩) h
    (fun w hw => (hw ⟨w, rfl⟩).elim) (pointOf s) 1 one_ne_zero

theorem eqPt_eq_gt_eq {M' : FinSystem.{0} K} (φ : M.toLatticeSystem.Hom M'.toLatticeSystem)
    (hφ : ∀ A : M.Sub Unit, FinSystem.dimOf (M := M') (φ.app Unit A) = FinSystem.dimOf A) :
    eqPtPointOfVariable nd (fun v => FinSystem.fn101 φ hφ (y v)) R s = FinSystem.fn101 φ hφ (eqPtPointOfVariable nd y R s) :=
  eq560 φ hφ (eqPtMatrixDet nd y R) (eqPtMatrixDet nd _ R) rfl (fun v => (eq526 φ hφ R (y v)).symm) _

theorem eqPt_eq_zero_one (nd : Fin 2 ↪ OnePoint K) (y : Fin 2 → bool2 M) :
    eqPtPointOfVariable nd y R s = fn54 R (y 0) ⊞₂ fn54 R (y 1) := eq_zero_one (eqPtMatrixDet nd y R) _ (ne_zero34 s)

theorem eqPt_eq_zero2 (nd : Fin 1 ↪ OnePoint K) (y : Fin 1 → bool2 M) : eqPtPointOfVariable nd y R s = fn54 R (y 0) :=
  eq_zero94 (eqPtMatrixDet nd y R) _ (ne_zero34 s)

theorem eqPt_eq_zero (nd : Fin 0 ↪ OnePoint K) (y : Fin 0 → bool2 M) : eqPtPointOfVariable nd y R s = 0 :=
  eq_zero111 (eqPtMatrixDet nd y R) _ (ne_zero34 s)

omit [Infinite K] in
def move (D : Data2 M k) (γ : GL (Fin 2) K) : Data2 M k where
  g v := D.g v * γ
  det v := by rw [Matrix.det_mul]; exact mul_ne_zero (D.det v) γ.det_ne_zero
  field16 v w h e := by
    have hγ := γ.det_ne_zero
    rw [Matrix.det_fin_two] at hγ
    simp only [Matrix.mul_apply, Fin.sum_univ_two] at e
    exact D.field16 h (mul_right_cancel₀ hγ (by linear_combination e))
  z := D.z
  R := D.R
  int := D.int

theorem eqPt_smul_eq_eqPt [DecidableEq K] (γ : GL (Fin 2) K) {arg21 : Fin k ↪ OnePoint K} (h : ∀ v, arg21 v = γ • nd v) :
    eqPtPointOfVariable arg21 y R (γ • s) = eqPtPointOfVariable nd y R s := by
  rw [← pointOf_eq_eqPt nd y R s (move (eqPtMatrixDet arg21 y R) γ) (fun v => ?_) fun _ => rfl,
    eq_zero_mul_one (eqPtMatrixDet arg21 y R) (move (eqPtMatrixDet arg21 y R) γ) γ γ.det_ne_zero (fun _ => rfl) rfl]
  · obtain ⟨c, hc, e⟩ := ne_zero_and_zero γ s
    rw [e]
    exact (smul_eq6 _ _ (.refl _) (eqPt_mulSum_pointOf_eq arg21 y R) (eqPt_mulSum_pointOf_eq arg21 y R) (fun _ => rfl)
      (fun w hw => (hw ⟨w, rfl⟩).elim) _ hc).symm
  · obtain ⟨c, -, e⟩ := ne_zero_and_zero γ (nd v)
    have h₀ := eqPt_mulSum_pointOf_eq arg21 y R v
    have h₁ := congrArg Prod.fst e
    have h₂ := congrArg Prod.snd e
    rw [← h] at h₁ h₂
    simp only [Data2.mulSum, move, Matrix.mul_apply, Fin.sum_univ_two, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      at h₀ h₁ h₂ ⊢
    linear_combination (eqPtMatrixDet arg21 y R).g v 0 0 * h₁ + (eqPtMatrixDet arg21 y R).g v 0 1 * h₂ + c * h₀

variable (p : ℕ) [Fact p.Prime] [CharP K p] [PerfectRing K p]

omit [Infinite K] in
theorem frobIter_onePoint_eq_pow (e : ℕ) (a : K) : (Struct34.frobIter K p).up e (a : OnePoint K) = (a ^ p ^ e : K) :=
  congrArg _ (iterate_frobenius p e a)

theorem eqPt_eq_ge_zero (e : ℕ) {arg21 : Fin k ↪ OnePoint K} (h : ∀ v, nd v = (Struct34.frobIter K p).up e (arg21 v))
    (hz : ∀ v, fn54 R' (y' v) = (p : ℝ≥0) ^ e • fn54 R (y v)) :
    eqPtPointOfVariable arg21 y' R' s = (p : ℝ≥0) ^ e • eqPtPointOfVariable nd y R ((Struct34.frobIter K p).up e s) := by
  have ne : (0 : K) ^ p ^ e = 0 := zero_pow (pow_ne_zero _ (Fact.out : p.Prime).ne_zero)
  have h6 : pointOf ((Struct34.frobIter K p).up e s) = ((pointOf s).1 ^ p ^ e, (pointOf s).2 ^ p ^ e) := by
    cases s with
    | infty => simp [pointOf, Struct34.up, ne]
    | coe a => simp [frobIter_onePoint_eq_pow, pointOf]
  rw [eqPtPointOfVariable, eqPtPointOfVariable, h6]
  refine frobIter p e (eqPtMatrixDet nd y R) (eqPtMatrixDet arg21 y' R') _ (ne_zero34 s) (fun v a => ?_) hz
  simp only [eqPtMatrixDet, h]
  cases arg21 v with
  | infty => fin_cases a <;> simp [ptMatrix, Struct34.up, ne]
  | coe b => fin_cases a <;> simp [frobIter_onePoint_eq_pow, ptMatrix, ← iterateFrobenius_def]

end CoreLib.ModP.NSMemIffMem
