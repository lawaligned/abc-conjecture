import Arithmetic.ExplicitBounds.Curves.Eval
import Arithmetic.ExplicitBounds.DvdSubMulDerivativeOfFieldIsAlgClosed
import Arithmetic.ExplicitBounds.NatDegreeLeAnd

noncomputable section

namespace ExplicitBounds2.Curves

open Polynomial

private theorem natDegree2 {K : Type} [Field K] {a A n : ℕ} {u : K[X][X]} (hw : CoeffNeZero a n u)
    (hA : u.natDegree ≤ A) : NatDegreeLeAnd A n u := by
  refine ⟨hA, fun i => ?_⟩
  by_cases h : u.coeff i = 0
  · simp [h]
  · have := hw i h
    have : (0 : ℤ) ≤ a * i := by positivity
    omega

private theorem natDegree_sub_one_derivative {K : Type} [Field K] {A T : ℕ} {u : K[X][X]}
    (h : NatDegreeLeAnd A T u) : NatDegreeLeAnd (A - 1) T (derivative u) :=
  ⟨(natDegree_derivative_le u).trans (Nat.sub_le_sub_right h.1 1), h.derivative2.2⟩

theorem natDegree_le_sub_one :
    ∀ (L : Type) [Field L] [CharZero L] (N : ℕ) (G : L[X][X]), G.Monic → G.natDegree = N → 1 ≤ N →
      Irreducible (G.map (mapRingHom (algebraMap L (AlgebraicClosure L)))) →
      (∀ u w : L[X][X], u.natDegree ≤ N - 1 → EqMulSection G u w →
        w = 0 ∧ ∃ c : L, u = C (C c) * derivative G) ∧
      (∀ x y : L[X][X], y.natDegree < N → x * G + y * derivative G = 0 → x = 0 ∧ y = 0) := by
  intro L _ _ N G h6 hN hN1 hirr
  set ι := algebraMap L (AlgebraicClosure L)
  set φ : L[X][X] →+* (AlgebraicClosure L)[X][X] := mapRingHom (mapRingHom ι)
  have : CharZero (AlgebraicClosure L) := charZero_of_injective_algebraMap ι.injective
  have hinj : Function.Injective φ :=
    map_injective _ (map_injective _ ι.injective)
  have hmb : (G.map (mapRingHom ι)).Monic := h6.map _
  have h8 : (G.map (mapRingHom ι)).natDegree = N := by rw [h6.natDegree_map, hN]
  have hgb : derivative (G.map (mapRingHom ι)) ≠ 0 :=
    derivative_ne_zero hmb (by omega) (by rw [h8]; exact_mod_cast (by omega : N ≠ 0))
  have h9 : (derivative (G.map (mapRingHom ι))).natDegree ≤ N - 1 :=
    (natDegree_derivative_le _).trans (by rw [h8])
  constructor
  · intro u w hu hR
    have hRb := eqMul_map_mapRingHom_map ι hR
    obtain ⟨fn222, hcb⟩ := dvd_sub_mul_derivative_of_field_isAlgClosed (AlgebraicClosure L) _
      (u.map (mapRingHom ι)) hmb hirr ⟨w.map (mapRingHom ι), hRb⟩
    have h10 : u.map (mapRingHom ι) = C (C fn222) * derivative (G.map (mapRingHom ι)) := by
      refine sub_eq_zero.mp (eq_zero_of_dvd_of_natDegree_lt hcb ?_)
      rw [h8]
      refine lt_of_le_of_lt ((natDegree_sub_le _ _).trans (max_le (natDegree_map_le.trans hu)
        ((natDegree_C_mul_le _ _).trans h9))) (by omega)
    have h11 : (derivative G).coeff (N - 1) = (N : L[X]) := by
      rw [coeff_derivative, ← Nat.cast_add_one, Nat.sub_add_cancel hN1, ← hN, h6.coeff_natDegree,
        one_mul]
    have h14 := congrArg (fun q => (q.coeff (N - 1)).coeff 0) h10
    simp only [coeff_map, coe_mapRingHom, coeff_C_mul, derivative_map, h11, Polynomial.map_natCast,
      natCast_coeff_zero] at h14
    have h15 : (N : L) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
    set c : L := (u.coeff (N - 1)).coeff 0 / N
    have h16 : fn222 = ι c := by
      rw [map_div₀, h14, map_natCast, mul_div_cancel_right₀ fn222 (by exact_mod_cast h15)]
    have hu' : u = C (C c) * derivative G := by
      apply hinj
      simp only [φ, coe_mapRingHom, Polynomial.map_mul, Polynomial.map_C, ← h16, ← derivative_map]
      exact h10
    refine ⟨?_, c, hu'⟩
    have h0 : G * w = 0 := by
      rw [EqMulSection, derivativeMulSub, hu', derivativeMul_mul_eq_mul_derivativeMul] at hR
      rw [← hR]; ring
    exact (mul_eq_zero.mp h0).resolve_left h6.ne_zero
  · intro x y hy hxy
    have m2 : x.map (mapRingHom ι) * G.map (mapRingHom ι) +
        y.map (mapRingHom ι) * derivative (G.map (mapRingHom ι)) = 0 := by
      simpa only [Polynomial.map_add, Polynomial.map_mul, derivative_map, Polynomial.map_zero]
        using congrArg (Polynomial.map (mapRingHom ι)) hxy
    have hdvd : G.map (mapRingHom ι) ∣ y.map (mapRingHom ι) * derivative (G.map (mapRingHom ι)) :=
      ⟨-x.map (mapRingHom ι), by linear_combination m2⟩
    rcases hirr.prime.dvd_or_dvd hdvd with h | h
    · have hy0 : y = 0 := hinj <| by
        simpa [φ] using eq_zero_of_dvd_of_natDegree_lt h
          (by rw [h8]; exact natDegree_map_le.trans_lt hy)
      rw [hy0, zero_mul, add_zero] at hxy
      exact ⟨(mul_eq_zero.mp hxy).resolve_right h6.ne_zero, hy0⟩
    · have := natDegree_le_of_dvd h hgb
      omega

theorem derivative_ne_zero_and :
    ∀ (K : Type) [Field K] (p : ℕ) [CharP K p] (a N : ℕ) (G G₁ G₂ : K[X][X]), G = G₁ * G₂ →
      G₁.Monic → G₂.Monic → 1 ≤ G₁.natDegree → 1 ≤ G₂.natDegree → G.natDegree = N → N < p →
      CoeffNeZero a (a * N : ℕ) G →
      derivative G ≠ 0 ∧
      ((∃ u w : K[X][X], NatDegreeLeAnd (N - 1) (a * N) u ∧ NatDegreeLeAnd (2 * N) (2 * a * N) w ∧
        EqMulSection G u w ∧ (w ≠ 0 ∨ ∀ c : K, u ≠ C (C c) * derivative G)) ∨
        (∃ x y : K[X][X], NatDegreeLeAnd (N - 1) (a * N) x ∧ NatDegreeLeAnd (N - 1) (a * N) y ∧
          x * G + y * derivative G = 0 ∧ (x ≠ 0 ∨ y ≠ 0))) := by
  intro K _ p _ a N G G₁ G₂ hG h1 h2 x2 x3 hN h6 hwt
  have h8 : G₁.natDegree + G₂.natDegree = N := by rw [← hN, hG, h1.natDegree_mul h2]
  have hcast : ∀ k : ℕ, 1 ≤ k → k < p → (k : K) ≠ 0 := fun k hk hkp h => by
    have := Nat.eq_zero_of_dvd_of_lt ((CharP.cast_eq_zero_iff K p k).mp h) hkp
    omega
  obtain ⟨powMulField, mul_le_add5⟩ := fieldEq2 K a N G G₁ G₂ hG h1 h2 hN hwt
  have mulPowLe2 : NatDegreeLeAnd G₁.natDegree (a * G₁.natDegree) G₁ := natDegree2 powMulField le_rfl
  have mulPow2 : NatDegreeLeAnd G₂.natDegree (a * G₂.natDegree) G₂ := natDegree2 mul_le_add5 le_rfl
  have haN : a * G₁.natDegree + a * G₂.natDegree = a * N := by rw [← mul_add, h8]
  have hg : derivative G ≠ 0 :=
    derivative_ne_zero (hG ▸ h1.mul h2) (by omega)
      (by rw [hN]; exact hcast N (by omega) h6)
  refine ⟨hg, ?_⟩
  have bG : NatDegreeLeAnd N (a * N) G := by rw [hG, ← h8, mul_add]; exact mulPowLe2.mul mulPow2
  have x4 := natDegree_sub_one_derivative mulPowLe2
  have h9 := natDegree_sub_one_derivative mulPow2
  by_cases hex : ∃ c : K, derivative G₁ * G₂ = C (C c) * derivative G
  · obtain ⟨c, hc⟩ := hex
    right
    refine ⟨-derivative G₂, C (C (1 - c)) * G₂, h9.sub6.mono (by omega) (by omega),
      (mulPow2.mul22 _).mono (by omega) (by omega), ?_,
      Or.inl (neg_ne_zero.mpr (derivative_ne_zero h2 x3 (hcast _ x3 (by omega))))⟩
    rw [hG, derivative_mul] at hc ⊢
    simp only [map_sub, map_one]
    linear_combination G₂ * hc
  · push Not at hex
    have hR := eqMul_mul_derivative_mul G₁ G₂
    rw [← hG] at hR
    refine Or.inl ⟨_, _, (x4.mul mulPow2).mono (by omega) (by omega), ?_, hR, Or.inr hex⟩
    have x5 := bG.derivative2
    have x6 := bG.aux13
    have n2 : NatDegreeLeAnd N (a * N) (derivative G₂ * aux13 G₁ -
        aux13 G₂ * derivative G₁) :=
      ((mulPow2.derivative2.mul mulPowLe2.aux13).mono (by omega) (by omega)).aux36
        ((mulPow2.aux13.mul mulPowLe2.derivative2).mono (by omega) (by omega))
    have h10 : ∀ {A T : ℕ} {v : K[X][X]}, NatDegreeLeAnd A T v →
        NatDegreeLeAnd (N + A) (a * N + T) (derivativeMulAux G v) := fun fn94 =>
      (x5.mul fn94.aux13).aux36 (x6.mul fn94.derivative2)
    have h11 : 2 * a * N = a * N + a * N := by ring
    have t1 := ((mulPowLe2.derivative2.mul mulPow2.derivative2).mul n2).mono (A' := 2 * N) (T' := 2 * a * N)
      (by omega) (by omega)
    have t2 := (mulPow2.derivative2.mul (h10 mulPowLe2.derivative2)).mono (A' := 2 * N) (T' := 2 * a * N)
      (by omega) (by omega)
    have x7 := (mulPowLe2.derivative2.mul (h10 mulPow2.derivative2)).mono (A' := 2 * N) (T' := 2 * a * N)
      (by omega) (by omega)
    have t11 := t1.add t1
    rw [← two_mul] at t11
    exact (t11.sub6.add t2).aux36 x7

end ExplicitBounds2.Curves
