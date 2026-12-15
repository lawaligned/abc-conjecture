import Mathlib
import Arithmetic.ExplicitBounds.NatDegreeLeAnd

noncomputable section

namespace ExplicitBounds2

open Polynomial

section
variable {R : Type} [CommRing R]

def subOneAddOneMul (a N : ℕ) : ℕ := (N - 1 + 1) * (a * N + 1) + (2 * N + 1) * (2 * a * N + 1)

def subOneAdd2 (a N : ℕ) : ℕ := (N - 1 + 1) * (a * N + 1) + (N - 1 + 1) * (a * N + 1)

def coeffOneAddCasesMotiveEqGt (a N : ℕ) (G : R[X][X]) :
    Matrix (Fin ((3 * N + 1) * (3 * a * N + 1))) (Fin (subOneAddOneMul a N)) R := fun o c =>
  coeffOneCoeff
    (Fin.addCases (motive := fun _ => R[X][X])
      (fun memOneZeroOneUpperEnd => derivativeMulSub G (monomialOneMonomial (symmOneSymm (N - 1) (a * N) memOneZeroOneUpperEnd)))
      (fun x2 => -(G * monomialOneMonomial (symmOneSymm (2 * N) (2 * a * N) x2))) c)
    (symmOneSymm (3 * N) (3 * a * N) o)

def coeffOneAddCasesMotive (a N : ℕ) (G : R[X][X]) :
    Matrix (Fin ((2 * N + 1) * (2 * a * N + 1))) (Fin (subOneAdd2 a N)) R := fun o c =>
  coeffOneCoeff
    (Fin.addCases (motive := fun _ => R[X][X])
      (fun x2 => monomialOneMonomial (symmOneSymm (N - 1) (a * N) x2) * G)
      (fun x3 => monomialOneMonomial (symmOneSymm (N - 1) (a * N) x3) * derivative G) c)
    (symmOneSymm (2 * N) (2 * a * N) o)

theorem addCases_motive_eq_gt {S : Type} [CommRing S] (ψ : R[X] →+* S[X]) {m n : ℕ} (f₁ : Fin m → R[X][X])
    (f₂ : Fin n → R[X][X]) (c : Fin (m + n)) :
    (Fin.addCases (motive := fun _ => R[X][X]) f₁ f₂ c).map ψ =
      Fin.addCases (motive := fun _ => S[X][X]) (fun i => (f₁ i).map ψ) (fun i => (f₂ i).map ψ)
        c := by
  refine Fin.addCases (fun i => ?_) (fun i => ?_) c <;> simp

theorem coeffOne_map_eq_coeffOne_map_mapRingHom {K : Type} [CommRing K] (φ : R →+* K) (a N : ℕ) (G : R[X][X]) :
    (coeffOneAddCasesMotiveEqGt a N G).map φ = coeffOneAddCasesMotiveEqGt a N (G.map (mapRingHom φ)) := by
  ext o c
  simp only [Matrix.map_apply, coeffOneAddCasesMotiveEqGt]
  rw [← coeffOne_map_mapRingHom_eq]
  erw [addCases_motive_eq_gt]
  simp only [derivativeMul_map_mapRingHom_eq, monomialOne_map_mapRingHom_eq, Polynomial.map_neg, Polynomial.map_mul]

theorem coeffOne_map_eq_coeffOne {K : Type} [CommRing K] (φ : R →+* K) (a N : ℕ)
    (G : R[X][X]) :
    (coeffOneAddCasesMotive a N G).map φ =
      coeffOneAddCasesMotive a N (G.map (mapRingHom φ)) := by
  ext o c
  simp only [Matrix.map_apply, coeffOneAddCasesMotive]
  rw [← coeffOne_map_mapRingHom_eq]
  erw [addCases_motive_eq_gt]
  simp only [monomialOne_map_mapRingHom_eq, Polynomial.map_mul, derivative_map]

theorem coeffOne_mulVec_eq_coeffOne_derivativeMul_eqGt (a N : ℕ) (G : R[X][X]) (v : Fin (subOneAddOneMul a N) → R)
    (o : Fin ((3 * N + 1) * (3 * a * N + 1))) :
    (coeffOneAddCasesMotiveEqGt a N G).mulVec v o =
      coeffOneCoeff (derivativeMulSub G (eqGtCastAdd (N - 1) (a * N) (2 * N) (2 * a * N) v) -
          G * eqGtNatAdd (N - 1) (a * N) (2 * N) (2 * a * N) v)
        (symmOneSymm (3 * N) (3 * a * N) o) := by
  change ∑ c : Fin ((N - 1 + 1) * (a * N + 1) + (2 * N + 1) * (2 * a * N + 1)),
    coeffOneAddCasesMotiveEqGt a N G o c * v c = _
  rw [Fin.sum_univ_add]
  simp only [coeffOneAddCasesMotiveEqGt, Fin.addCases_left, Fin.addCases_right, eqGtCastAdd, eqGtNatAdd,
    sumMulMonomialOne, derivativeMul_sum_mem_mul, Finset.mul_sum, sub_eq_add_neg, ← Finset.sum_neg_distrib,
    coeffOne_add_eq_coeffOne, coeffOne_sum_mem_eq, coeffOne_sub_eq_sub, mul_left_comm G, coeffOne_mul_eq_mul]
  congr 1 <;> refine Finset.sum_congr rfl fun k _ => by ring

theorem coeffOne_mulVec_eq_coeffOne (a N : ℕ) (G : R[X][X])
    (v : Fin (subOneAdd2 a N) → R) (o : Fin ((2 * N + 1) * (2 * a * N + 1))) :
    (coeffOneAddCasesMotive a N G).mulVec v o =
      coeffOneCoeff (eqGtCastAdd (N - 1) (a * N) (N - 1) (a * N) v * G +
          eqGtNatAdd (N - 1) (a * N) (N - 1) (a * N) v * derivative G)
        (symmOneSymm (2 * N) (2 * a * N) o) := by
  change ∑ c : Fin ((N - 1 + 1) * (a * N + 1) + (N - 1 + 1) * (a * N + 1)),
    coeffOneAddCasesMotive a N G o c * v c = _
  rw [Fin.sum_univ_add]
  simp only [coeffOneAddCasesMotive, Fin.addCases_left, Fin.addCases_right, eqGtCastAdd,
    eqGtNatAdd, sumMulMonomialOne, Finset.sum_mul, mul_assoc, coeffOne_add_eq_coeffOne, coeffOne_sum_mem_eq]
  congr 1 <;> refine Finset.sum_congr rfl fun k _ => ?_ <;> rw [coeffOne_mul_eq_mul, mul_comm]

end

private theorem natDegree_sub_one_derivative2 {R : Type} [CommRing R] {A T : ℕ} {u : R[X][X]}
    (h : NatDegreeLeAnd A T u) : NatDegreeLeAnd (A - 1) T (derivative u) :=
  ⟨(natDegree_derivative_le u).trans (Nat.sub_le_sub_right h.1 1), h.derivative2.2⟩

section
variable {K : Type} [Field K]
variable {a N : ℕ} {G : K[X][X]}

theorem natDegree_mul_derivativeMul_sub (hG : NatDegreeLeAnd N (a * N) G) {u w : K[X][X]}
    (hu : NatDegreeLeAnd (N - 1) (a * N) u) (hw : NatDegreeLeAnd (2 * N) (2 * a * N) w) :
    NatDegreeLeAnd (3 * N) (3 * a * N) (derivativeMulSub G u - G * w) := by
  have hg := hG.derivative2
  have hu' : NatDegreeLeAnd (2 * N) (2 * a * N) (derivativeMulAux G u) :=
    ((hg.mul hu.aux13).mono (by omega) (by ring_nf; rfl)).aux36
      ((hG.aux13.mul hu.derivative2).mono (by omega) (by ring_nf; rfl))
  have hg' : NatDegreeLeAnd (2 * N) (2 * a * N) (derivativeMulAux G (derivative G)) :=
    ((hg.mul hg.aux13).mono (by omega) (by ring_nf; rfl)).aux36
      ((hG.aux13.mul hg.derivative2).mono (by omega) (by ring_nf; rfl))
  exact (((hg.mul hu').mono (by omega) (by ring_nf; rfl)).aux36
    ((hu.mul hg').mono (by omega) (by ring_nf; rfl))).aux36
      ((hG.mul hw).mono (by omega) (by ring_nf; rfl))

theorem natDegree_mul_add_mul (hG : NatDegreeLeAnd N (a * N) G) {x y : K[X][X]}
    (hx : NatDegreeLeAnd (N - 1) (a * N) x) (hy : NatDegreeLeAnd (N - 1) (a * N) y) :
    NatDegreeLeAnd (2 * N) (2 * a * N) (x * G + y * derivative G) :=
  ((hx.mul hG).mono (by omega) (by ring_nf; rfl)).add
    ((hy.mul hG.derivative2).mono (by omega) (by ring_nf; rfl))

theorem coeffOne_mulVec_eq_zero_iff_eqMul_eqGt (hG : NatDegreeLeAnd N (a * N) G)
    (v : Fin (subOneAddOneMul a N) → K) :
    (coeffOneAddCasesMotiveEqGt a N G).mulVec v = 0 ↔
      EqMulSection G (eqGtCastAdd (N - 1) (a * N) (2 * N) (2 * a * N) v)
        (eqGtNatAdd (N - 1) (a * N) (2 * N) (2 * a * N) v) := by
  refine ⟨fun h => sub_eq_zero.mp ?_, fun h => funext fun o => ?_⟩
  · refine eq_zero92 (natDegree_mul_derivativeMul_sub hG (natDegree_eqGt2 v)
      (natDegree_eqGt v)) fun o => ?_
    rw [← coeffOne_mulVec_eq_coeffOne_derivativeMul_eqGt, h, Pi.zero_apply]
  · rw [coeffOne_mulVec_eq_coeffOne_derivativeMul_eqGt, sub_eq_zero.mpr h, coeffOne_zero_eq_zero, Pi.zero_apply]

theorem coeffOne_mulVec_eq_zero (hG : NatDegreeLeAnd N (a * N) G)
    (v : Fin (subOneAdd2 a N) → K) :
    (coeffOneAddCasesMotive a N G).mulVec v = 0 ↔
      eqGtCastAdd (N - 1) (a * N) (N - 1) (a * N) v * G +
        eqGtNatAdd (N - 1) (a * N) (N - 1) (a * N) v * derivative G = 0 := by
  refine ⟨fun h => ?_, fun h => funext fun o => ?_⟩
  · refine eq_zero92 (natDegree_mul_add_mul hG (natDegree_eqGt2 v)
      (natDegree_eqGt v)) fun o => ?_
    rw [← coeffOne_mulVec_eq_coeffOne, h, Pi.zero_apply]
  · rw [coeffOne_mulVec_eq_coeffOne, h, coeffOne_zero_eq_zero, Pi.zero_apply]

theorem rank_add_finrank_ker {m n : ℕ} (M : Matrix (Fin m) (Fin n) K) :
    M.rank + Module.finrank K (LinearMap.ker M.mulVecLin) = n := by
  rw [Matrix.rank, LinearMap.finrank_range_add_finrank_ker, Module.finrank_fin_fun]

theorem le_finrank {V : Type} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (p : Submodule K V) {x y : V} (hx : x ∈ p) (hy : y ∈ p) (hli : LinearIndependent K ![x, y]) :
    2 ≤ Module.finrank K p := by
  have h := Submodule.finrank_mono (Submodule.span_le.mpr (Set.range_subset_iff.mpr
    (Fin.forall_fin_two.mpr ⟨hx, hy⟩)) : Submodule.span K (Set.range ![x, y]) ≤ p)
  rwa [finrank_span_eq_card hli, Fintype.card_fin] at h

theorem one_le_finrank {V : Type} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (p : Submodule K V) {x : V} (hx : x ∈ p) (h0 : x ≠ 0) : 1 ≤ Module.finrank K p := by
  have h := Submodule.finrank_mono ((Submodule.span_singleton_le_iff_mem _ _).mpr hx)
  rwa [finrank_span_singleton h0] at h

end

theorem natDegree_sub_one_mul :
    ∀ (a N : ℕ) (R : Type) [CommRing R] (G : R[X][X]) (K : Type) [Field K] (φ : R →+* K), 1 ≤ N →
      NatDegreeLeAnd N (a * N) (G.map (mapRingHom φ)) →
      ((∀ u w : K[X][X], NatDegreeLeAnd (N - 1) (a * N) u → NatDegreeLeAnd (2 * N) (2 * a * N) w →
        EqMulSection (G.map (mapRingHom φ)) u w →
          w = 0 ∧ ∃ c : K, u = C (C c) * derivative (G.map (mapRingHom φ))) →
        subOneAddOneMul a N ≤ ((coeffOneAddCasesMotiveEqGt a N G).map φ).rank + 1) ∧
      (derivative (G.map (mapRingHom φ)) ≠ 0 → ∀ u w : K[X][X], NatDegreeLeAnd (N - 1) (a * N) u →
        NatDegreeLeAnd (2 * N) (2 * a * N) w →
        EqMulSection (G.map (mapRingHom φ)) u w → (w ≠ 0 ∨ ∀ c : K, u ≠ C (C c) * derivative
          (G.map (mapRingHom φ))) →
        ((coeffOneAddCasesMotiveEqGt a N G).map φ).rank + 2 ≤ subOneAddOneMul a N) ∧
      ((∀ x y : K[X][X], NatDegreeLeAnd (N - 1) (a * N) x → NatDegreeLeAnd (N - 1) (a * N) y →
          x * G.map (mapRingHom φ) + y * derivative (G.map (mapRingHom φ)) = 0 → x = 0 ∧ y = 0) →
        subOneAdd2 a N ≤ ((coeffOneAddCasesMotive a N G).map φ).rank) ∧
      (∀ x y : K[X][X], NatDegreeLeAnd (N - 1) (a * N) x → NatDegreeLeAnd (N - 1) (a * N) y →
        x * G.map (mapRingHom φ) + y * derivative (G.map (mapRingHom φ)) = 0 → (x ≠ 0 ∨ y ≠ 0) →
        ((coeffOneAddCasesMotive a N G).map φ).rank < subOneAdd2 a N) := by
  intro a N R _ G K _ φ _ hG
  rw [coeffOne_map_eq_coeffOne_map_mapRingHom, coeffOne_map_eq_coeffOne]
  set H := G.map (mapRingHom φ)
  have x2 := rank_add_finrank_ker (coeffOneAddCasesMotiveEqGt a N H)
  have h6 := rank_add_finrank_ker (coeffOneAddCasesMotive a N H)
  have h8 : ∀ v, v ∈ LinearMap.ker (coeffOneAddCasesMotiveEqGt a N H).mulVecLin ↔
      EqMulSection H (eqGtCastAdd (N - 1) (a * N) (2 * N) (2 * a * N) v)
        (eqGtNatAdd (N - 1) (a * N) (2 * N) (2 * a * N) v) := fun v => by
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, coeffOne_mulVec_eq_zero_iff_eqMul_eqGt hG]
  have h9 : ∀ v, v ∈ LinearMap.ker (coeffOneAddCasesMotive a N H).mulVecLin ↔
      eqGtCastAdd (N - 1) (a * N) (N - 1) (a * N) v * H +
        eqGtNatAdd (N - 1) (a * N) (N - 1) (a * N) v * derivative H = 0 := fun v => by
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, coeffOne_mulVec_eq_zero hG]
  have hg := natDegree_sub_one_derivative2 hG
  set g : Fin (subOneAddOneMul a N) → K :=
    addCasesMotiveEq (N - 1) (a * N) (2 * N) (2 * a * N) (derivative H) 0
  have h10 : g ∈ LinearMap.ker (coeffOneAddCasesMotiveEqGt a N H).mulVecLin := by
    refine (h8 g).mpr ?_
    rw [eqGt_addCases_eq2 _ hg, eqGt_addCases_eq _ natDegree_zero2, EqMulSection,
      derivativeMul_derivative_eq_zero, mul_zero]
  refine ⟨fun h => ?_, fun hd u w hu hw hR h11 => ?_, fun h => ?_, fun x y hx hy hxy h11 => ?_⟩
  · have hle : LinearMap.ker (coeffOneAddCasesMotiveEqGt a N H).mulVecLin ≤ K ∙ g := fun v fn94 => by
      obtain ⟨hw0, c, hc⟩ := h _ _ (natDegree_eqGt2 v) (natDegree_eqGt v) ((h8 v).mp fn94)
      have e := addCases_eqGt_eq (A := N - 1) (T := a * N) (A' := 2 * N)
        (T' := 2 * a * N) v
      rw [hc, hw0, ← mul_zero (C (C c)), ← smul_addCases_eq_addCases] at e
      exact Submodule.mem_span_singleton.mpr ⟨c, e⟩
    have := (Submodule.finrank_mono hle).trans (finrank_span_le_card ({g} : Set _))
    simp only [Set.toFinset_singleton, Finset.card_singleton] at this
    omega
  · set p : Fin (subOneAddOneMul a N) → K := addCasesMotiveEq (N - 1) (a * N) (2 * N) (2 * a * N) u w
    have fn94 : p ∈ LinearMap.ker (coeffOneAddCasesMotiveEqGt a N H).mulVecLin :=
      (h8 p).mpr (by rwa [eqGt_addCases_eq2 _ hu, eqGt_addCases_eq _ hw])
    have hli : LinearIndependent K ![p, g] := by
      refine linearIndependent_fin2.mpr ⟨fun h0 => hd ?_, fun c hc => ?_⟩
      · exact (eq_and_eq9 hg natDegree_zero2 natDegree_zero2 natDegree_zero2
          (h0.trans addCases_zero_eq_zero.symm)).1
      · have huw := eq_and_eq9 (hg.mul22 c) (natDegree_zero2.mul22 c) hu hw
          ((smul_addCases_eq_addCases c _ _).symm.trans hc)
        rcases h11 with h | h
        · exact h (huw.2.symm.trans (mul_zero _))
        · exact h c huw.1.symm
    have := le_finrank _ fn94 h10 hli
    omega
  · have hbot : LinearMap.ker (coeffOneAddCasesMotive a N H).mulVecLin = ⊥ := by
      refine eq_bot_iff.mpr fun v fn94 => (Submodule.mem_bot K).mpr ?_
      obtain ⟨hx0, hy0⟩ := h _ _ (natDegree_eqGt2 v) (natDegree_eqGt v) ((h9 v).mp fn94)
      have e := addCases_eqGt_eq (A := N - 1) (T := a * N) (A' := N - 1)
        (T' := a * N) v
      rw [hx0, hy0, addCases_zero_eq_zero] at e
      exact e.symm
    rw [hbot, finrank_bot] at h6
    omega
  · set q : Fin (subOneAdd2 a N) → K := addCasesMotiveEq (N - 1) (a * N) (N - 1) (a * N) x y
    have fn94 : q ∈ LinearMap.ker (coeffOneAddCasesMotive a N H).mulVecLin :=
      (h9 q).mpr (by rwa [eqGt_addCases_eq2 _ hx, eqGt_addCases_eq _ hy])
    have h14 : q ≠ 0 := fun h0 => by
      obtain ⟨rfl, rfl⟩ := eq_and_eq9 hx hy natDegree_zero2 natDegree_zero2
        (h0.trans addCases_zero_eq_zero.symm)
      simp at h11
    have := one_le_finrank _ fn94 h14
    omega

end ExplicitBounds2
