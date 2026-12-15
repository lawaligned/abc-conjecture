module
public import Support.NSAux.Eq.TeichmullerMulCoeffEqPowMulCoeff

@[expose] public section

noncomputable section
namespace NSAux32
open MvPolynomial
open scoped Polynomial ENNReal

variable {p : ℕ} [Fact p.Prime] {n : ℕ} {k S S' : Type*} [CommRing k] [CommRing S] [CommRing S']
  [Algebra k S] [Algebra k S']

theorem eq_one_coeff_one (z : Fin n → WittVector p S) (v : V n) : ev k z (X v) = (z v.1).coeff v.2 := by
  simp [ev]
theorem eq_map_ringHom (φ : S →ₐ[k] S') (z : Fin n → WittVector p S) (P : MvPolynomial (V n) k) :
    φ (ev k z P) = ev k (fun i => WittVector.map (φ : S →+* S') (z i)) P := by
  have : φ.comp (ev k z) = ev k (fun i => WittVector.map (φ : S →+* S') (z i)) := by
    ext v; simp [ev]
  exact DFunLike.congr_fun this P
theorem map_genPt_eq (z : Fin n → WittVector p S) (i : Fin n) :
    WittVector.map (ev k z : MvPolynomial (V n) k →+* S) (genPt p k i) = z i := by
  ext j; simp [ev, genPt]
theorem map_ringHom_eq2 (φ : S →ₐ[k] S') (c : WittVector p k) :
    WittVector.map (φ : S →+* S') (fn274 p k S c) = fn274 p k S' c := by
  ext j; simp [fn274]
theorem map_ringHom_actOn_eq (φ : S →ₐ[k] S') (B : Matrix (Fin n) (Fin n) (WittVector p k))
    (z : Fin n → WittVector p S) (i : Fin n) :
    WittVector.map (φ : S →+* S') (actOn B z i) =
      actOn B (fun i => WittVector.map (φ : S →+* S') (z i)) i := by
  simp only [actOn, Matrix.mulVec, dotProduct, map_sum, map_mul, Matrix.map_apply, map_ringHom_eq2]
theorem map_eqGt_eq_eqGt_eq_gt (φ : S →+* S') (y : ℕ → S) :
    WittVector.map φ (eqGtEq p y) = eqGtEq p fun j => φ (y j) := by
  ext j; by_cases h : j = 0 <;> simp [eqGtEq, h]
theorem map_eq_map3 (φ : S →+* S') (e : Fin n → ℕ) (i0 : Fin n) (y : V n → S) (i : Fin n) :
    WittVector.map φ (fn282 p e i0 y i) = fn282 p e i0 (fun v => φ (y v)) i := by
  by_cases h : i = i0 <;> simp [fn282, h, map_eqGt_eq_eqGt_eq_gt]
theorem actOn_eq_actOn_mul (B' B : Matrix (Fin n) (Fin n) (WittVector p k)) (z : Fin n → WittVector p S) :
    actOn B' (actOn B z) = actOn (B' * B) z := by
  simp only [actOn, Matrix.mulVec_mulVec, Matrix.map_mul]
theorem actOn_one_matrix_eq2 (z : Fin n → WittVector p S) :
    actOn (1 : Matrix (Fin n) (Fin n) (WittVector p k)) z = z := by
  simp [actOn]
theorem actOn_add_eq_actOn_add_actOn (B : Matrix (Fin n) (Fin n) (WittVector p k)) (z z' : Fin n → WittVector p S) :
    actOn B (fun i => z i + z' i) = fun i => actOn B z i + actOn B z' i :=
  Matrix.mulVec_add _ z z'
theorem genPt_eq (P : MvPolynomial (V n) k) : ev k (genPt p k) P = P := by
  have : ev k (genPt p k) = AlgHom.id k (MvPolynomial (V n) k) := by
    ext v : 1; simp [ev, genPt]
  rw [this]; rfl
theorem eq152 {m : ℕ} {z z' : Fin n → WittVector p S} {P : MvPolynomial (V n) k}
    (hP : P ∈ supported k {v : V n | v.2 ≤ m})
    (h : ∀ i, WittVector.truncate (m + 1) (z i) = WittVector.truncate (m + 1) (z' i)) :
    ev k z P = ev k z' P := by
  rw [mem_supported] at hP
  refine MvPolynomial.hom_congr_vars (f₁ := (ev k z : MvPolynomial (V n) k →+* S))
    (f₂ := (ev k z' : MvPolynomial (V n) k →+* S)) ?_ ?_ rfl
  · ext c; simp [ev]
  · intro v fn94 _
    simpa [ev] using truncate_eq_truncate_iff_lt_coeff_eq.1 (h v.1) v.2 (hP fn94)
theorem truncate_actOn_eq_truncate {m : ℕ} (B : Matrix (Fin n) (Fin n) (WittVector p k))
    {z z' : Fin n → WittVector p S}
    (h : ∀ i, WittVector.truncate m (z i) = WittVector.truncate m (z' i)) (i : Fin n) :
    WittVector.truncate m (actOn B z i) = WittVector.truncate m (actOn B z' i) := by
  simp only [actOn, Matrix.mulVec, dotProduct, map_sum, map_mul, h]

end NSAux32
