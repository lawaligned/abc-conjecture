import Support.NSAux.LeCoeffMemMulPow

noncomputable section

namespace ExplicitBounds2

open MvPolynomial NSAux32

variable {Λ W σ : Type} [CommRing Λ] [CommRing W] [Fintype σ]

private def eqEval₂Add (c : Λ →+* W) (a h : σ → W) : MvPolynomial σ Λ →+ W where
  toFun P := eval₂ c (a + h) P - eval₂ c a P - ∑ i, eval₂ c a (pderiv i P) * h i
  map_zero' := by simp
  map_add' P Q := by
    simp only [eval₂_add, map_add, add_mul, Finset.sum_add_distrib]
    abel

private def Eval₂MemMul (c : Λ →+* W) (Ψ : RFiltration W) (κ δ : ℕ) (a h : σ → W) (d : ℕ)
    (P : MvPolynomial σ Λ) : Prop :=
  eval₂ c a P ∈ Ψ.F (κ * d) ∧ (∀ k, eval₂ c a (pderiv k P) ∈ Ψ.F (κ * d - κ)) ∧
    eqEval₂Add c a h P ∈ Ψ.F (κ * d - 2 * δ)

variable {c : Λ →+* W} {Ψ : RFiltration W} {κ δ : ℕ} {a h : σ → W}

private theorem Eval₂MemMul.add {d : ℕ} {P Q : MvPolynomial σ Λ}
    (hP : Eval₂MemMul c Ψ κ δ a h d P) (hQ : Eval₂MemMul c Ψ κ δ a h d Q) :
    Eval₂MemMul c Ψ κ δ a h d (P + Q) := by
  refine ⟨?_, fun k => ?_, ?_⟩
  · rw [eval₂_add]; exact add_mem hP.1 hQ.1
  · rw [map_add, eval₂_add]; exact add_mem (hP.2.1 k) (hQ.2.1 k)
  · rw [map_add]; exact add_mem hP.2.2 hQ.2.2

private theorem Eval₂MemMul.trivObj (d : ℕ) : Eval₂MemMul c Ψ κ δ a h d 0 := by
  refine ⟨?_, fun k => ?_, ?_⟩ <;> simp

private theorem Eval₂MemMul.mono (hΨ : Monotone Ψ.F) {d e : ℕ} (hde : d ≤ e)
    {P : MvPolynomial σ Λ} (hP : Eval₂MemMul c Ψ κ δ a h d P) :
    Eval₂MemMul c Ψ κ δ a h e P := by
  have hle : (κ : ℤ) * d ≤ κ * e := by gcongr
  exact ⟨hΨ hle hP.1, fun k => hΨ (by linarith) (hP.2.1 k), hΨ (by linarith) hP.2.2⟩

private theorem eval₂MemMul_zero (hc : ∀ x, c x ∈ Ψ.F 0) (r : Λ) :
    Eval₂MemMul c Ψ κ δ a h 0 (C r) :=
  ⟨by simpa using hc r, fun k => by simp, by simp [eqEval₂Add]⟩

private theorem Eval₂MemMul.eval₂MemMul_add_one_mul (hΨ : Monotone Ψ.F)
    (h6 : ∀ i, a i ∈ Ψ.F κ ∧ h i ∈ Ψ.F (-(δ : ℤ))) {d : ℕ} {Q : MvPolynomial σ Λ}
    (hQ : Eval₂MemMul c Ψ κ δ a h d Q) (i : σ) :
    Eval₂MemMul c Ψ κ δ a h (d + 1) (X i * Q) := by
  classical
  obtain ⟨hE, hD, hR⟩ := hQ
  obtain ⟨ha, hhi⟩ := h6 i
  have up {x : W} {m n : ℤ} (hx : x ∈ Ψ.F m) (hmn : m ≤ n) : x ∈ Ψ.F n := hΨ hmn hx
  have hderiv k : eval₂ c a (pderiv k (X i * Q)) =
      (if k = i then eval₂ c a Q else 0) + a i * eval₂ c a (pderiv k Q) := by
    rw [Derivation.leibniz, pderiv_X, smul_eq_mul, smul_eq_mul, eval₂_add, eval₂_mul, eval₂_mul,
      eval₂_X, add_comm]
    by_cases hki : k = i <;> simp [hki, Ne.symm]
  have hsum : ∑ k, eval₂ c a (pderiv k (X i * Q)) * h k =
      eval₂ c a Q * h i + a i * ∑ k, eval₂ c a (pderiv k Q) * h k := by
    simp only [hderiv, add_mul, ite_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true, Finset.mul_sum, mul_assoc]
  have h8 : eqEval₂Add c a h (X i * Q) =
      (a i + h i) * eqEval₂Add c a h Q + h i * ∑ k, eval₂ c a (pderiv k Q) * h k := by
    simp only [eqEval₂Add, AddMonoidHom.coe_mk, ZeroHom.coe_mk, hsum, eval₂_mul, eval₂_X,
      Pi.add_apply]
    ring
  refine ⟨?_, fun k => ?_, ?_⟩
  · rw [eval₂_mul, eval₂_X]
    exact up (Ψ.mul ha hE) (by push_cast; linarith)
  · rw [hderiv k]
    refine add_mem ?_ (up (Ψ.mul ha (hD k)) (by push_cast; linarith))
    split_ifs
    · exact up hE (by push_cast; linarith)
    · exact zero_mem _
  · rw [h8]
    refine add_mem (up (Ψ.mul (add_mem ha (up hhi (by linarith))) hR) (by push_cast; linarith)) ?_
    exact up (Ψ.mul hhi (sum_mem fun k _ => Ψ.mul (hD k) (h6 k).2)) (by push_cast; linarith)

private theorem eval₂MemMul_degree_monomial (hΨ : Monotone Ψ.F) (hc : ∀ x, c x ∈ Ψ.F 0)
    (h6 : ∀ i, a i ∈ Ψ.F κ ∧ h i ∈ Ψ.F (-(δ : ℤ))) (m : σ →₀ ℕ) (r : Λ) :
    Eval₂MemMul c Ψ κ δ a h m.degree (monomial m r) := by
  induction m using Finsupp.induction with
  | zero => simpa [← C_apply] using eval₂MemMul_zero hc r
  | single_add i b f _ hb ih =>
    clear hb
    rw [monomial_single_add, map_add, Finsupp.degree_single, add_comm b]
    induction b with
    | zero => simpa using ih
    | succ b ihb => simpa [pow_succ', mul_assoc, ← add_assoc] using ihb.eval₂MemMul_add_one_mul hΨ h6 i

theorem eval₂_mem_mul_and {Λ W σ : Type} [CommRing Λ] [CommRing W] [Fintype σ]
    (c : Λ →+* W) (Ψ : RFiltration W) (κ δ g : ℕ) (a h : σ → W) (P : MvPolynomial σ Λ)
    (hΨ : Monotone Ψ.F) (hc : ∀ x, c x ∈ Ψ.F 0) (h6 : ∀ i, a i ∈ Ψ.F κ ∧ h i ∈ Ψ.F (-(δ : ℤ)))
    (hP : P.totalDegree ≤ g) :
    eval₂ c a P ∈ Ψ.F ((κ * g : ℕ) : ℤ) ∧
      eval₂ c (a + h) P - eval₂ c a P - ∑ i, eval₂ c a (pderiv i P) * h i ∈
        Ψ.F ((κ * g : ℕ) - 2 * (δ : ℤ)) := by
  have hP' : Eval₂MemMul c Ψ κ δ a h g P := by
    rw [P.as_sum]
    refine Finset.sum_induction _ _ (fun _ _ => Eval₂MemMul.add) (.trivObj g) fun m hm => ?_
    exact (eval₂MemMul_degree_monomial hΨ hc h6 m _).mono hΨ ((le_totalDegree hm).trans hP)
  exact ⟨by exact_mod_cast hP'.1, by exact_mod_cast hP'.2.2⟩

end ExplicitBounds2
