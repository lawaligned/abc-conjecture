import Arithmetic.ExplicitBounds.RothTheorem.EvalEqZeroAnd
import Arithmetic.ExplicitBounds.RothTheorem.AevalOneVariable

section

noncomputable section
namespace ExplicitBounds2.RothTheorem2
open Arithmetic2 Arithmetic2.Roth2
open CoreLib CoreLib.JetTheory.Jet MvPolynomial

theorem mul_sub_mul_coeff (p : ℕ) [Fact p.Prime] (d : ℕ) (F : MvPolynomial (Fin 2) ℤ)
    (hd : 1 ≤ d) (hF : F.IsHomogeneous d) (hp : ¬ (p : ℤ) ∣ evalDefMvPolynomial F 1 0)
    (hsq : Squarefree (MvPolynomial.map (Int.castRingHom (ModP.Fbar p)) F)) :
    ∃ α β : Fin d → WittVector p (ModP.Fbar p),
      MvPolynomial.map (Int.castRingHom (WittVector p (ModP.Fbar p))) F =
        ∏ i, (C (α i) * X 0 + C (β i) * X 1) ∧
      (∀ i, (α i).coeff 0 ≠ 0) ∧ ∀ i j, i ≠ j → (α i * β j - α j * β i).coeff 0 ≠ 0 := by
  classical
  have hφ : ∀ x : WittVector p (ModP.Fbar p), WittVector.constantCoeff x = x.coeff 0 :=
      fun _ => rfl
  have hφc : (WittVector.constantCoeff : WittVector p (ModP.Fbar p) →+* ModP.Fbar p).comp
      (Int.castRingHom (WittVector p (ModP.Fbar p))) = Int.castRingHom (ModP.Fbar p) :=
    RingHom.ext_int _ _
  have hc : (aevalOneVariable ℤ F).coeff d = evalDefMvPolynomial F 1 0 := by
    rw [aevalOne_coeff_eq_coeff_single_zero_add hF le_rfl, evalDefMvPolynomial, eval_one_zero_eq hF]
    simp
  have hunit : Int.castRingHom (ModP.Fbar p) (evalDefMvPolynomial F 1 0) ≠ 0 := by
    rw [eq_intCast, Ne, CharP.intCast_eq_zero_iff (ModP.Fbar p) p]
    exact hp
  obtain ⟨h6, h8⟩ : ∃ g : Polynomial (ModP.Fbar p), g = (aevalOneVariable ℤ F).map
      (Int.castRingHom (ModP.Fbar p)) :=
    ⟨_, rfl⟩
  have h9 : (MvPolynomial.map (Int.castRingHom (ModP.Fbar p)) F).IsHomogeneous d := hF.map _
  have h10 : aevalOneVariable (ModP.Fbar p) (MvPolynomial.map (Int.castRingHom (ModP.Fbar p)) F) =
      h6 := by
    rw [aevalOne_map_eq_aevalOne, h8]
  have h11 : Squarefree h6 := by rw [← h10]; exact squarefree_aevalOne h9 hsq
  have h14 : h6.coeff d ≠ 0 := by rw [h8, Polynomial.coeff_map, hc]; exact hunit
  have h15 : h6.natDegree = d :=
    Polynomial.natDegree_eq_of_le_of_coeff_ne_zero
        (by rw [← h10]; exact aevalOne_natDegree_le h9) h14
  have hsep : h6.Separable := by
    first
    | exact PerfectField.separable_iff_squarefree.mpr h11
    | exact (PerfectField.separable_iff_squarefree (f := h6)).2 h11
  have hnd : h6.roots.Nodup := Polynomial.nodup_roots hsep
  have h16 : h6 ≠ 0 := fun h => h14 (by rw [h, Polynomial.coeff_zero])
  have hcard : Multiset.card h6.roots = d := by
    rw [← h15]
    first
    | exact IsAlgClosed.card_roots_eq_natDegree
    | exact Polynomial.splits_iff_card_roots.mp (IsAlgClosed.splits h6)
    | exact (Polynomial.arg15 (IsAlgClosed.splits h6)).symm
  have h17 : h6.roots.toFinset.card = d := by rw [Multiset.toFinset_card_of_nodup hnd, hcard]
  obtain ⟨r, h18⟩ : ∃ r : Fin d → ModP.Fbar p,
      r = fun i => ((h6.roots.toFinset.equivFinOfCardEq h17).symm i : ModP.Fbar p) := ⟨_, rfl⟩
  have h19 : Function.Injective r := by
    intro i j h
    rw [h18] at h
    exact (h6.roots.toFinset.equivFinOfCardEq h17).symm.injective (Subtype.ext h)
  have h20 : ∀ i, h6.IsRoot (r i) := by
    intro i
    have hm := ((h6.roots.toFinset.equivFinOfCardEq h17).symm i).2
    rw [Multiset.mem_toFinset, Polynomial.mem_roots h16] at hm
    rw [h18]
    exact hm
  have h22 : ∀ i, h6.derivative.eval (r i) ≠ 0 := fun i =>
    Polynomial.Separable.eval₂_derivative_ne_zero (RingHom.id _) hsep (h20 i)
  obtain ⟨h24, h25⟩ : ∃ g : Polynomial (WittVector p (ModP.Fbar p)),
      g = (aevalOneVariable ℤ F).map (Int.castRingHom (WittVector p (ModP.Fbar p))) := ⟨_, rfl⟩
  have h26 : h24.map WittVector.constantCoeff = h6 := by
    rw [h25, Polynomial.map_map, hφc, h8]
  have h27 : h24.coeff d = Int.castRingHom (WittVector p (ModP.Fbar p)) (evalDefMvPolynomial F 1 0) := by
    rw [h25, Polynomial.coeff_map, hc]
  have h28 : (h24.coeff d).coeff 0 = Int.castRingHom (ModP.Fbar p) (evalDefMvPolynomial F 1 0) := by
    rw [h27, ← hφ, ← RingHom.comp_apply, hφc]
  have h29 : IsUnit (h24.coeff d) := by
    refine WittVector.isUnit_of_coeff_zero_ne_zero (p := p) (k := ModP.Fbar p) _ ?_
    rw [h28]
    exact hunit
  have h30 : h24.natDegree = d :=
    Polynomial.natDegree_eq_of_le_of_coeff_ne_zero
      (by rw [h25]; exact Polynomial.natDegree_map_le.trans (aevalOne_natDegree_le hF))
          h29.ne_zero
  have h33 : h24.leadingCoeff = h24.coeff d := by rw [Polynomial.leadingCoeff, h30]
  have hlift : ∀ i, ∃ ρ : WittVector p (ModP.Fbar p), h24.eval ρ = 0 ∧ ρ.coeff 0 = r i := by
    intro i
    refine NSEvalEqZero.eval_eq_zero_and p h24 (by rw [h33]; exact h29)
        (r i) ?_ ?_
    · rw [h26]; exact h20 i
    · rw [h26]; exact h22 i
  choose ρ hρ hρr using hlift
  have h34 : Function.Injective ρ := fun i j h => h19 (by rw [← hρr i, ← hρr j, h])
  have h35 : h24 ≠ 0 := fun h => h29.ne_zero (by rw [h, Polynomial.coeff_zero])
  have hle : Finset.univ.val.map ρ ≤ h24.roots := by
    rw [Multiset.le_iff_subset (Finset.univ.nodup.map h34)]
    intro x hx
    obtain ⟨i, -, rfl⟩ := Multiset.mem_map.mp hx
    exact (Polynomial.mem_roots h35).mpr (hρ i)
  have h36 : Multiset.card (Finset.univ.val.map ρ) = d := by
    rw [Multiset.card_map, Finset.card_val, Finset.card_univ, Fintype.card_fin]
  have hroots : h24.roots = Finset.univ.val.map ρ := by
    refine (Multiset.eq_of_le_of_card_le hle ?_).symm
    rw [h36, ← h30]
    exact Polynomial.card_roots' h24
  have h37 : h24 = Polynomial.C (h24.coeff d) * ∏ i, (Polynomial.X - Polynomial.C (ρ i)) := by
    have h := Polynomial.C_leadingCoeff_mul_prod_multiset_X_sub_C (p := h24)
        (by rw [hroots, h36, h30])
    rw [hroots, Multiset.map_map, h33] at h
    rw [Finset.prod_eq_multiset_prod]
    exact h.symm
  obtain ⟨α, hα⟩ : ∃ α : Fin d → WittVector p (ModP.Fbar p),
      α = fun i => if i = ⟨0, hd⟩ then h24.coeff d else 1 := ⟨_, rfl⟩
  have hα0 : ∀ i, (α i).coeff 0 ≠ 0 := by
    intro i
    by_cases hi : i = ⟨0, hd⟩
    · have e : α i = h24.coeff d := by rw [hα]; exact if_pos hi
      rw [e, h28]
      exact hunit
    · have e : α i = 1 := by rw [hα]; exact if_neg hi
      rw [e, ← hφ, map_one]
      exact one_ne_zero
  have x2 : ∏ i, α i = h24.coeff d := by
    rw [hα]
    simp [Finset.prod_ite_eq']
  have h38 : ∀ i, aevalOneVariable (WittVector p (ModP.Fbar p))
      (C (α i) * X 0 + C (-(α i * ρ i)) * X 1) =
      Polynomial.C (α i) * (Polynomial.X - Polynomial.C (ρ i)) := by
    intro i
    simp [aevalOneVariable, Polynomial.algebraMap_apply] <;> ring
  refine ⟨α, fun i => -(α i * ρ i), ?_, hα0, ?_⟩
  · refine eq184 (hF.map _) ?_ ?_
    · have h := IsHomogeneous.prod Finset.univ
        (fun i => (C (α i) * X 0 + C (-(α i * ρ i)) * X 1 : MvPolynomial (Fin 2)
            (WittVector p (ModP.Fbar p))))
        (fun _ => 1)
        (fun i _ => (isHomogeneous_C_mul_X _ (0 : Fin 2)).add (isHomogeneous_C_mul_X _ (1 : Fin 2)))
      simpa using h
    · rw [aevalOne_map_eq_aevalOne, ← h25, map_prod]
      simp only [h38]
      rw [Finset.prod_mul_distrib, ← map_prod Polynomial.C, x2]
      exact h37
  · intro i j hij
    show (α i * -(α j * ρ j) - α j * -(α i * ρ i)).coeff 0 ≠ 0
    have e : α i * -(α j * ρ j) - α j * -(α i * ρ i) = α i * α j * (ρ i - ρ j) := by ring
    rw [e, ← hφ, map_mul, map_mul, map_sub]
    simp only [hφ, hρr]
    exact mul_ne_zero (mul_ne_zero (hα0 i) (hα0 j)) (sub_ne_zero.mpr (h19.ne hij))

end ExplicitBounds2.RothTheorem2
