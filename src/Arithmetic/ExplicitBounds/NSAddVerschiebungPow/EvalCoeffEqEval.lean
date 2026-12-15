import Mathlib

section

noncomputable section

namespace ExplicitBounds2.NSAddVerschiebungPow

open Polynomial

variable {p : ℕ} [Fact p.Prime] {S : Type} [CommRing S]

theorem verschiebung_eq_pow_coeff_eq_zero (z : WittVector p S) {i j : ℕ} (h : i < j) :
    ((⇑WittVector.verschiebung)^[j] z).coeff i = 0 := by
  induction j generalizing i with
  | zero => omega
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    cases i with
    | zero => exact WittVector.verschiebung_coeff_zero _
    | succ i => rw [WittVector.verschiebung_coeff_succ]; exact ih (by omega)

theorem verschiebung_pow_coeff_eq (z : WittVector p S) (j : ℕ) :
    ((⇑WittVector.verschiebung)^[j] z).coeff j = z.coeff 0 := by
  simpa using WittVector.iterate_verschiebung_coeff z j 0

theorem mul_verschiebung_pow_eq (y d : WittVector p S) (j : ℕ) :
    y * (⇑WittVector.verschiebung)^[j] d =
      (⇑WittVector.verschiebung)^[j] ((⇑WittVector.frobenius)^[j] y * d) := by
  induction j generalizing y d with
  | zero => rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply _ j d, ih, Function.iterate_succ_apply' (⇑WittVector.frobenius),
      Function.iterate_succ_apply (⇑WittVector.verschiebung), mul_comm _ d,
      WittVector.verschiebung_mul_frobenius, mul_comm]

theorem frobenius_pow_coeff_zero [CharP S p] (y : WittVector p S) (j : ℕ) :
    ((⇑WittVector.frobenius)^[j] y).coeff 0 = y.coeff 0 ^ p ^ j := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply', WittVector.coeff_frobenius_charP, ih, ← pow_mul, pow_succ]

def eqGtLt (a : WittVector p S) (j : ℕ) : WittVector p S :=
  WittVector.mk p fun i => if i < j then a.coeff i else 0

def eqGtLtZeroCoeff (a : WittVector p S) (j : ℕ) : WittVector p S :=
  WittVector.mk p fun i => if i < j then 0 else a.coeff i

theorem eqGt_add_eqGt_eq (a : WittVector p S) (j : ℕ) : eqGtLt a j + eqGtLtZeroCoeff a j = a := by
  ext i
  rw [WittVector.coeff_add_of_disjoint]
  · simp only [eqGtLt, eqGtLtZeroCoeff, WittVector.coeff_mk]; split_ifs <;> simp
  · intro k; simp only [eqGtLt, eqGtLtZeroCoeff, WittVector.coeff_mk]; split_ifs <;> simp

theorem eqGt_eq_verschiebung_pow (a : WittVector p S) (j : ℕ) :
    eqGtLtZeroCoeff a j = (⇑WittVector.verschiebung)^[j] ((eqGtLtZeroCoeff a j).shift j) :=
  WittVector.eq_iterate_verschiebung fun i hi => by simp [eqGtLtZeroCoeff, WittVector.coeff_mk, hi]

theorem add_verschiebung_pow_coeff_eq_coeff (y e : WittVector p S) (j : ℕ) :
    (y + (⇑WittVector.verschiebung)^[j] e).coeff j = y.coeff j + e.coeff 0 := by
  have hsum : y + (⇑WittVector.verschiebung)^[j] e =
      eqGtLt y j + (⇑WittVector.verschiebung)^[j] ((eqGtLtZeroCoeff y j).shift j + e) := by
    rw [iterate_map_add, ← eqGt_eq_verschiebung_pow, ← add_assoc, eqGt_add_eqGt_eq]
  rw [hsum, WittVector.coeff_add_of_disjoint, verschiebung_pow_coeff_eq,
    WittVector.add_coeff_zero, WittVector.shift_coeff]
  · simp [eqGtLt, eqGtLtZeroCoeff, WittVector.coeff_mk]
  · intro i
    by_cases hi : i < j
    · exact Or.inr (verschiebung_eq_pow_coeff_eq_zero _ hi)
    · exact Or.inl (by simp [eqGtLt, WittVector.coeff_mk, hi])

theorem eval_coeff_zero_eq_constantCoeff_eval (g : (WittVector p S)[X]) (x : WittVector p S) :
    (g.eval x).coeff 0 = (g.map WittVector.constantCoeff).eval (x.coeff 0) := by
  rw [eval_map]
  exact (eval₂_hom WittVector.constantCoeff x).symm

theorem eval_coeff_zero_eq_eval_coeff_zero (f : (WittVector p S)[X]) {a b : WittVector p S}
    (h : a.coeff 0 = b.coeff 0) : (f.eval a).coeff 0 = (f.eval b).coeff 0 := by
  rw [eval_coeff_zero_eq_constantCoeff_eval, eval_coeff_zero_eq_constantCoeff_eval, h]

theorem eval_coeff_eq_eval [CharP S p] (g : (WittVector p S)[X]) (θ : WittVector p S) {j : ℕ}
    (hj : 0 < j) :
    (g.eval θ).coeff j =
      (g.eval (eqGtLt θ j)).coeff j + ((derivative g).eval θ).coeff 0 ^ p ^ j * θ.coeff j := by
  obtain ⟨k, hk⟩ := binomExpansion g (eqGtLt θ j) (eqGtLtZeroCoeff θ j)
  have key : g.eval θ = g.eval (eqGtLt θ j) + (⇑WittVector.verschiebung)^[j]
      ((⇑WittVector.frobenius)^[j] ((derivative g).eval (eqGtLt θ j) + k * eqGtLtZeroCoeff θ j) *
        (eqGtLtZeroCoeff θ j).shift j) := by
    rw [← mul_verschiebung_pow_eq, ← eqGt_eq_verschiebung_pow]
    conv_lhs => rw [← eqGt_add_eqGt_eq θ j]
    rw [hk]
    ring
  have hw : ((derivative g).eval (eqGtLt θ j) + k * eqGtLtZeroCoeff θ j).coeff 0 =
      ((derivative g).eval θ).coeff 0 := by
    have h0 : (eqGtLtZeroCoeff θ j).coeff 0 = 0 := by simp [eqGtLtZeroCoeff, WittVector.coeff_mk, hj]
    rw [WittVector.add_coeff_zero, WittVector.mul_coeff_zero, h0, mul_zero, add_zero]
    exact eval_coeff_zero_eq_eval_coeff_zero _ (by simp [eqGtLt, WittVector.coeff_mk, hj])
  rw [key, add_verschiebung_pow_coeff_eq_coeff, WittVector.mul_coeff_zero, frobenius_pow_coeff_zero,
    hw, WittVector.shift_coeff]
  simp [eqGtLtZeroCoeff, WittVector.coeff_mk]

end ExplicitBounds2.NSAddVerschiebungPow
