import Mathlib

noncomputable section

namespace ExplicitBounds2

open Polynomial

section CommRing

variable {R : Type} [CommRing R]

def aux13 (u : R[X][X]) : R[X][X] := ∑ j ∈ u.support, monomial j (derivative (u.coeff j))

def derivativeMulAux (G u : R[X][X]) : R[X][X] :=
  derivative G * aux13 u - aux13 G * derivative u

def derivativeMulSub (G u : R[X][X]) : R[X][X] :=
  derivative G * derivativeMulAux G u - u * derivativeMulAux G (derivative G)

end CommRing

def EqMulSection {K : Type} [Field K] (G u w : K[X][X]) : Prop := derivativeMulSub G u = G * w

section CommRing

variable {R : Type} [CommRing R]

theorem aux_coeff_eq_derivative (u : R[X][X]) (i : ℕ) :
    (aux13 u).coeff i = derivative (u.coeff i) := by
  classical
  simp only [aux13, finsetSum_coeff, coeff_monomial, Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [notMem_support_iff.mp h, derivative_zero]

end CommRing

theorem aux_zero_eq_zero {K : Type} [Field K] : aux13 (0 : K[X][X]) = 0 := by
  simp [aux13]

theorem aux_add_eq_aux {R : Type} [CommRing R] (P Q : R[X][X]) :
    aux13 (P + Q) = aux13 P + aux13 Q := by
  ext1 i
  simp [aux_coeff_eq_derivative]

section Field

variable {K : Type} [Field K]

theorem aux_mul_eq_aux_mul_add_mul (a b : K[X][X]) :
    aux13 (a * b) = aux13 a * b + a * aux13 b := by
  ext1 n
  simp [aux_coeff_eq_derivative, coeff_mul, derivative_mul, Finset.sum_add_distrib]

theorem aux_eq_derivative (q : K[X]) : aux13 (C q) = C (derivative q) := by
  ext1 i
  rcases eq_or_ne i 0 with rfl | hi <;> simp [aux_coeff_eq_derivative, coeff_C, *]

theorem aux_eq_zero (c : K) : aux13 (C (C c) : K[X][X]) = 0 := by
  rw [aux_eq_derivative, derivative_C, map_zero]

end Field

theorem aux_mul_eq_mul {R : Type} [CommRing R] (c : R) (P : R[X][X]) :
    aux13 (C (C c) * P) = C (C c) * aux13 P := by
  ext1 i
  simp [aux_coeff_eq_derivative, coeff_C_mul]

theorem aux_natDegree_le_natDegree {K : Type} [Field K] (Q : K[X][X]) :
    (aux13 Q).natDegree ≤ Q.natDegree := by
  refine natDegree_le_iff_coeff_eq_zero.mpr fun n hn => ?_
  rw [aux_coeff_eq_derivative, coeff_eq_zero_of_natDegree_lt hn, derivative_zero]

theorem aux_map_mapRingHom_eq {R : Type} [CommRing R] {K : Type} [CommRing K] (φ : R →+* K)
    (u : R[X][X]) :
    (aux13 u).map (mapRingHom φ) = aux13 (u.map (mapRingHom φ)) := by
  ext1 i
  simp [aux_coeff_eq_derivative, derivative_map]

section Field

variable {K : Type} [Field K]
variable (G : K[X][X])

private theorem aux_sum_mem_eq {ι : Type} (s : Finset ι) (f : ι → K[X][X]) :
    aux13 (∑ i ∈ s, f i) = ∑ i ∈ s, aux13 (f i) := by
  ext1 n
  simp [aux_coeff_eq_derivative, finsetSum_coeff]

theorem derivativeMul_add_eq_derivativeMul (a b : K[X][X]) :
    derivativeMulAux G (a + b) = derivativeMulAux G a + derivativeMulAux G b := by
  simp only [derivativeMulAux, aux_add_eq_aux, derivative_add]
  ring

theorem derivativeMul_sum_mem_eq {ι : Type} (s : Finset ι) (f : ι → K[X][X]) :
    derivativeMulAux G (∑ i ∈ s, f i) = ∑ i ∈ s, derivativeMulAux G (f i) := by
  simp only [derivativeMulAux, aux_sum_mem_eq, derivative_sum, Finset.mul_sum,
    ← Finset.sum_sub_distrib]

theorem derivativeMul_mul_eq_derivativeMul (a b : K[X][X]) :
    derivativeMulAux G (a * b) = derivativeMulAux G a * b + a * derivativeMulAux G b := by
  simp only [derivativeMulAux, aux_mul_eq_aux_mul_add_mul, derivative_mul]
  ring

theorem derivativeMul_eq_derivative_mul (q : K[X]) :
    derivativeMulAux G (C q) = derivative G * C (derivative q) := by
  simp [derivativeMulAux, aux_eq_derivative]

theorem derivativeMul_one_eq_zero : derivativeMulAux G 1 = 0 := by
  simpa using derivativeMul_eq_derivative_mul G 1

theorem derivativeMul_eq_zero : derivativeMulAux G G = 0 := by
  rw [derivativeMulAux, mul_comm, sub_self]

end Field

section Field

variable {K : Type} [Field K]

theorem derivativeMul_mul_eq_mul_derivativeMul (G u : K[X][X]) (c : K) :
    derivativeMulAux G (C (C c) * u) = C (C c) * derivativeMulAux G u := by
  simp only [derivativeMulAux, aux_mul_eq_mul, derivative_C_mul]
  ring

theorem derivativeMul_map_mapRingHom_eq_derivativeMul {L : Type} [Field L] (f : K →+* L) (G u : K[X][X]) :
    (derivativeMulAux G u).map (mapRingHom f) =
      derivativeMulAux (G.map (mapRingHom f)) (u.map (mapRingHom f)) := by
  simp [derivativeMulAux, derivative_map, aux_map_mapRingHom_eq]

end Field

section CommRing

variable {R : Type} [CommRing R]

theorem derivativeMul_add_eq_derivativeMul_add (G P Q : R[X][X]) :
    derivativeMulSub G (P + Q) = derivativeMulSub G P + derivativeMulSub G Q := by
  simp only [derivativeMulSub, derivativeMulAux, aux_add_eq_aux, derivative_add]
  ring

theorem derivativeMul_mul_eq_mul (G : R[X][X]) (c : R) (P : R[X][X]) :
    derivativeMulSub G (C (C c) * P) = C (C c) * derivativeMulSub G P := by
  simp only [derivativeMulSub, derivativeMulAux, aux_mul_eq_mul, derivative_C_mul]
  ring

theorem derivativeMul_sum_mem_mul (G : R[X][X]) {ι : Type} (s : Finset ι) (v : ι → R) (m : ι → R[X][X]) :
    derivativeMulSub G (∑ k ∈ s, C (C (v k)) * m k) = ∑ k ∈ s, C (C (v k)) * derivativeMulSub G (m k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [derivativeMulSub, derivativeMulAux, aux13]
  | insert k s hk ih =>
    rw [Finset.sum_insert hk, Finset.sum_insert hk, derivativeMul_add_eq_derivativeMul_add, derivativeMul_mul_eq_mul, ih]

theorem derivativeMul_derivative_eq_zero (G : R[X][X]) : derivativeMulSub G (derivative G) = 0 := by
  rw [derivativeMulSub, mul_comm, sub_self]

theorem derivativeMul_map_mapRingHom_eq {K : Type} [CommRing K] (φ : R →+* K) (G u : R[X][X]) :
    (derivativeMulSub G u).map (mapRingHom φ) =
      derivativeMulSub (G.map (mapRingHom φ)) (u.map (mapRingHom φ)) := by
  simp [derivativeMulSub, derivativeMulAux, derivative_map, aux_map_mapRingHom_eq]

end CommRing

section Field

variable {K : Type} [Field K]

theorem eqMul_map_mapRingHom_map {L : Type} [Field L] (f : K →+* L) {G u w : K[X][X]}
    (h : EqMulSection G u w) :
    EqMulSection (G.map (mapRingHom f)) (u.map (mapRingHom f)) (w.map (mapRingHom f)) := by
  unfold EqMulSection at *
  rw [← derivativeMul_map_mapRingHom_eq, h, Polynomial.map_mul]

theorem eqMul_mul_derivative_mul (G₁ G₂ : K[X][X]) :
    EqMulSection (G₁ * G₂) (derivative G₁ * G₂)
      (-(2 * (derivative G₁ * derivative G₂ *
          (derivative G₂ * aux13 G₁ - aux13 G₂ * derivative G₁))) +
        derivative G₂ * derivativeMulAux (G₁ * G₂) (derivative G₁) -
          derivative G₁ * derivativeMulAux (G₁ * G₂) (derivative G₂)) := by
  simp only [EqMulSection, derivativeMulSub, derivativeMulAux, derivative_mul, derivative_add,
    aux_mul_eq_aux_mul_add_mul, aux_add_eq_aux]
  ring

theorem derivative_ne_zero {P : K[X][X]} (hP : P.Monic) (hk : 1 ≤ P.natDegree)
    (hc : (P.natDegree : K) ≠ 0) : derivative P ≠ 0 := by
  intro h
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le' hk
  have h' := congrArg (coeff · m) h
  simp only [coeff_derivative, coeff_zero, ← hm, hP.coeff_natDegree, one_mul] at h'
  exact hc (by simpa [hm] using congrArg (coeff · 0) h')

end Field

end ExplicitBounds2
