import Arithmetic.ExplicitBounds.FactPrimeFieldCharPZero.AddOneVariable
import Arithmetic.ExplicitBounds.FactPrimeFieldCharPZero.SubMulWeight
import Arithmetic.ExplicitBounds.LeCoeffMem.LeCoeffMem
import Arithmetic.ExplicitBounds.EvalMemMulAnd

noncomputable section

namespace ExplicitBounds2.FactPrimeFieldCharPZero

open MvPolynomial NSAux32

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p]

section Ball

variable {S : Type} [CommRing S] {Φ : RFiltration S} {α m : ℕ}

private theorem teichmuller_coeff_zero_add (w : WittVector p S) :
    WittVector.teichmuller p (w.coeff 0) + eqGtCasesOn p 0 (fun k => w.coeff (k + 1)) = w := by
  ext n
  rw [WittVector.coeff_add_of_disjoint]
  · rcases n with _ | n
    · simp [eqGt_coeff_zero_eq]
    · rw [WittVector.teichmuller_coeff_pos _ _ _ n.succ_pos, eqGt_coeff_add_one_eq, zero_add]
  · rintro (_ | n)
    · exact Or.inr (eqGt_coeff_zero_eq _ _)
    · exact Or.inl (WittVector.teichmuller_coeff_pos _ _ _ n.succ_pos)

private theorem sum_mem_coeff_mem (hΦ : Monotone Φ.F) {ι : Type} (t : Finset ι)
    (c : ι → WittVector p S) {γ τ : ℤ} {j : ℕ} (hj : j ≤ m)
    (h : ∀ i ∈ t, LeCoeffMem p Φ α γ m (c i)) (hc : ∀ i ∈ t, (c i).coeff j ∈ Φ.F τ)
    (hτ : (γ - α + α * j) * (p : ℤ) ^ j ≤ τ) : (∑ i ∈ t, c i).coeff j ∈ Φ.F τ := by
  simpa using add_mem (hΦ hτ (LeCoeffMem.sum_mem_coeff_sub hΦ t c h hj)) (sum_mem hc)

private theorem leCoeff_mul_eval₂_and [CharP S p] (hΦ : Monotone Φ.F) {Λ σ : Type} [CommRing Λ]
    [Fintype σ] (c : Λ →+* WittVector p S) (hc : ∀ x, LeCoeffMem p Φ α 0 m (c x)) {κ δ g : ℕ}
    {a h : σ → WittVector p S} (ha : ∀ i, LeCoeffMem p Φ α κ m (a i))
    (hh : ∀ i, LeCoeffMem p Φ α (-(δ : ℤ)) m (h i)) (P : MvPolynomial σ Λ) (hP : P.totalDegree ≤ g) :
    LeCoeffMem p Φ α ((κ * g : ℕ) : ℤ) m (eval₂ c a P) ∧
      LeCoeffMem p Φ α ((κ * g : ℕ) - 2 * (δ : ℤ)) m
        (eval₂ c (a + h) P - eval₂ c a P - ∑ i, eval₂ c a (pderiv i P) * h i) := by
  simp only [← mem_eqCarrier_iff_leCoeff (p := p) hΦ] at *
  exact eval₂_mem_mul_and c _ κ δ g a h P (monotone_eqCarrier hΦ) hc
    (fun i => ⟨ha i, hh i⟩) hP

end Ball

section Sec136

variable {R : Type} [CommRing R] [Algebra K R] {s H m g : ℕ} {Φ : NSEq.SpaceImpSubmodule K R s
    H} {y : R}
  {ξ : Fin s → R}

private theorem eval₂DefEqGt_elimEq_addOne_coeff [CharP (NSEq.mvPolynomialFinDef R s m) p] (E :
    NSEq.FinMvPolynomialOption p K Φ g y ξ) {α : ℕ}
    (hα : 8 * g ≤ α) {Ψ : RFiltration (NSEq.mvPolynomialFinDef R s m)} (hΨ : Monotone Ψ.F)
    (h6 : ∀ (D : ℕ) r, r ∈ Φ.space D → C r ∈ Ψ.F D)
    (h8 : ∀ v : Fin s × Fin m,
      X v ∈ Ψ.F ((α * ((v.2 : ℕ) + 1) - eqMulDef g E.i₀ v.1 : ℤ) * (p : ℤ) ^ ((v.2 : ℕ) + 1)))
    {j : ℕ} (hj : j < m)
    (ih : ∀ k < j, addOneVariable p m E k ∈ Ψ.F ((α * (k + 1) - 3 * g : ℤ) * (p : ℤ) ^ (k + 1))) :
    (NSEq.eval₂DefEqGt p K (elimEqGtLtZero p m y ξ j (addOneVariable p m E)) E.P).coeff (j + 1) ∈
      Ψ.F ((α * (j + 1) - 5 * g : ℤ) * (p : ℤ) ^ (j + 1)) := by
  classical
  set z := elimEqGtLtZero p m y ξ j (addOneVariable p m E)
  set a : Option (Fin s) → WittVector p (NSEq.mvPolynomialFinDef R s m) :=
    fun o => WittVector.teichmuller p ((z o).coeff 0) with h9
  set h : Option (Fin s) → WittVector p (NSEq.mvPolynomialFinDef R s m) :=
    fun o => eqGtCasesOn p 0 (fun k => (z o).coeff (k + 1)) with h10
  have hz : z = a + h := funext fun o => (teichmuller_coeff_zero_add (z o)).symm
  have h11 : ∀ o, (z o).coeff 0 = C (o.elim y ξ) := by rintro (_ | i) <;> rfl
  have hα' : (8 * g : ℤ) ≤ α := by exact_mod_cast hα
  set τ : ℤ := (α * (j + 1) - 5 * g : ℤ) * (p : ℤ) ^ (j + 1)
  have hle : ∀ x : ℤ, x ≤ α * (j + 1) - 5 * g → x * (p : ℤ) ^ (j + 1) ≤ τ :=
    fun x hx => mul_le_mul_of_nonneg_right hx (by positivity)
  have hjm : j + 1 ≤ m := hj
  have hc : ∀ α' x, LeCoeffMem p Ψ α' 0 m (fn274 p K (NSEq.mvPolynomialFinDef R s m) x) := by
    intro α' x k _
    rw [fn274, WittVector.map_coeff, MvPolynomial.algebraMap_apply]
    exact hΨ (by positivity) (h6 0 _ (algebraMap_mem_space_zero Φ _))
  have ha : ∀ α' o, LeCoeffMem p Ψ α' ((1 : ℕ) : ℤ) m (a o) := by
    rintro α' o (_ | k) _
    · simp only [h9, WittVector.teichmuller_coeff_zero, h11]
      have : o.elim y ξ ∈ Φ.space 1 := by rcases o with _ | i; exacts [E.mem.1, E.mem.2.1 i]
      simpa using h6 1 _ this
    · rw [h9, WittVector.teichmuller_coeff_pos _ _ _ k.succ_pos]; exact zero_mem _
  have hh : ∀ o, LeCoeffMem p Ψ α (-((3 * g : ℕ) : ℤ)) m (h o) := by
    rintro o (_ | k) hk
    · exact zero_mem _
    rw [h10, eqGt_coeff_add_one_eq]
    rcases o with _ | i
    · change ltZeroDefCommRingFin j (addOneVariable p m E) k ∈ _
      by_cases hkj : k < j
      · rw [ltZeroDefCommRingFin, ite_eq_left hkj]; exact hΨ (le_of_eq (by push_cast; ring)) (ih k hkj)
      · rw [ltZeroDefCommRingFin, ite_eq_right hkj]; exact zero_mem _
    · change ltZeroDefCommRingFin j (ltZeroVariable m R i) k ∈ _
      by_cases hkj : k < j
      · rw [ltZeroDefCommRingFin, ite_eq_left hkj, ltZeroVariable, dite_eq_left (by omega)]
        refine hΨ ?_ (h8 (i, ⟨k, by omega⟩))
        have : (3 * g : ℤ) ≤ eqMulDef g E.i₀ i := by
          unfold eqMulDef; split_ifs <;> push_cast <;> omega
        push_cast
        exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      · rw [ltZeroDefCommRingFin, ite_eq_right hkj]; exact zero_mem _
  have h14 : ∀ o, (h o).coeff (j + 1) = 0 := by
    rintro (_ | i) <;> simp [h10, eqGt_coeff_add_one_eq, z, elimEqGtLtZero, ltZeroDefCommRingFin]
  have h15 : E.P.totalDegree ≤ g := E.totalDegreeLt.le
  have h16 : ∀ o, (pderiv o E.P).totalDegree ≤ g :=
    fun o => (pderiv_totalDegree_le_totalDegree o E.P).trans h15
  have hI : ∀ Q : MvPolynomial (Option (Fin s)) (WittVector p K), Q.totalDegree ≤ g →
      LeCoeffMemMulPow Ψ (g : ℤ) m (NSEq.eval₂DefEqGt p K a Q) := by
    intro Q hQ k hk
    have := (leCoeff_mul_eval₂_and hΨ (α := 0) (fn274 p K (NSEq.mvPolynomialFinDef R s m)) (hc 0) (κ := 1)
        (δ := 0)
      (h := 0) (ha 0) (fun _ => LeCoeffMem.trivObj) Q hQ).1 k hk
    simpa [NSEq.eval₂DefEqGt] using this
  have h17 : (NSEq.eval₂DefEqGt p K a E.P).coeff 0 = 0 := by
    rw [eval₂DefEqGt_coeff_zero_eq (IsScalarTower.toAlgHom K R (NSEq.mvPolynomialFinDef R s m)) a
        (fun o => o.elim y ξ)
      (fun o => by simp [h9, h11, MvPolynomial.algebraMap_eq]) E.P, E.eval₂AlgebraMapCompOptionFinEqGt, map_zero]
  have hPa : LeCoeffMem p Ψ α ((g : ℤ) - α) m (NSEq.eval₂DefEqGt p K a E.P) :=
    LeCoeffMem.leCoeff_sub hΨ (hI _ h15) h17
  set b : Option (Fin s) → WittVector p (NSEq.mvPolynomialFinDef R s m) :=
      fun o => NSEq.eval₂DefEqGt p K a (pderiv o E.P)
  set tb : Option (Fin s) → WittVector p (NSEq.mvPolynomialFinDef R s m) :=
    fun o => WittVector.teichmuller p ((b o).coeff 0) with h18
  set vb : Option (Fin s) → WittVector p (NSEq.mvPolynomialFinDef R s m) :=
    fun o => eqGtCasesOn p 0 (fun k => (b o).coeff (k + 1)) with h19
  have h20 : ∀ o, LeCoeffMem p Ψ α (g : ℤ) m (tb o) := by
    refine fun o => LeCoeffMem.leCoeff2 hΨ ?_
    rintro (_ | k) hk
    · simpa [h18] using hI _ (h16 o) 0 (Nat.zero_le _)
    · rw [h18, WittVector.teichmuller_coeff_pos _ _ _ k.succ_pos]; exact zero_mem _
  have hvb : ∀ o, LeCoeffMem p Ψ α ((g : ℤ) - α) m (vb o) := by
    refine fun o => LeCoeffMem.leCoeff_sub hΨ ?_ (eqGt_coeff_zero_eq _ _)
    rintro (_ | k) hk
    · rw [h19, eqGt_coeff_zero_eq]; exact zero_mem _
    · rw [h19, eqGt_coeff_add_one_eq]; exact hI _ (h16 o) (k + 1) hk
  set rem := eval₂ (fn274 p K (NSEq.mvPolynomialFinDef R s m)) (a + h) E.P - eval₂ (fn274 p K
      (NSEq.mvPolynomialFinDef R s m)) a E.P -
    ∑ o, eval₂ (fn274 p K (NSEq.mvPolynomialFinDef R s m)) a (pderiv o E.P) * h o
  have hR : LeCoeffMem p Ψ α ((1 * g : ℕ) - 2 * ((3 * g : ℕ) : ℤ)) m rem :=
    (leCoeff_mul_eval₂_and hΨ (fn274 p K (NSEq.mvPolynomialFinDef R s m)) (hc α) (ha α) hh E.P h15).2
  have hsplit : NSEq.eval₂DefEqGt p K z E.P = NSEq.eval₂DefEqGt p K a E.P + ∑ o, tb o * h o + ∑ o,
      vb o * h o + rem := by
    have e : ∀ o, eval₂ (fn274 p K (NSEq.mvPolynomialFinDef R s m)) a (pderiv o E.P) * h o = tb o * h
        o + vb o * h o :=
      fun o => by rw [← add_mul]; exact congrArg (· * h o) (teichmuller_coeff_zero_add (b o)).symm
    simp only [rem, e, Finset.sum_add_distrib, hz, NSEq.eval₂DefEqGt]
    abel
  have h2 : LeCoeffMem p Ψ α ((g : ℤ) + -((3 * g : ℕ) : ℤ)) m (∑ o, tb o * h o) :=
    LeCoeffMem.aux16 hΨ fun o _ => (h20 o).mul hΨ (hh o)
  have h3 : LeCoeffMem p Ψ α ((g : ℤ) - α + -((3 * g : ℕ) : ℤ)) m (∑ o, vb o * h o) :=
    LeCoeffMem.aux16 hΨ fun o _ => (hvb o).mul hΨ (hh o)
  have c2 : (∑ o, tb o * h o).coeff (j + 1) ∈ Ψ.F τ := by
    refine sum_mem_coeff_mem hΨ _ _ hjm (fun o _ => (h20 o).mul hΨ (hh o)) (fun o _ => ?_)
      (hle _ (by push_cast; linarith))
    rw [h18, teichmuller_mul_coeff_eq_pow_mul_coeff, h14, mul_zero]; exact zero_mem _
  have h22 : (∑ o, vb o * h o).coeff (j + 1) ∈ Ψ.F τ :=
    hΨ (hle _ (by push_cast; linarith)) (h3 (j + 1) hjm)
  rw [hsplit]
  have := sum_mem_coeff_mem hΨ (Finset.univ : Finset (Fin 4))
    ![NSEq.eval₂DefEqGt p K a E.P, ∑ o, tb o * h o, ∑ o, vb o * h o, rem] (γ := (g : ℤ)) hjm
    (by
      intro i _
      fin_cases i
      · exact hPa.mono hΨ (by linarith)
      · exact h2.mono hΨ (by push_cast; linarith)
      · exact h3.mono hΨ (by push_cast; linarith)
      · exact hR.mono hΨ (by push_cast; linarith))
    (by
      intro i _
      fin_cases i
      · exact hΨ (hle _ (by push_cast; linarith)) (hPa (j + 1) hjm)
      · exact c2
      · exact h22
      · exact hΨ (hle _ (by push_cast; linarith)) (hR (j + 1) hjm))
    (hle _ (by push_cast; linarith))
  simpa [Fin.sum_univ_four, add_assoc] using this

private theorem subMul_pow_add_one_mul_addOne_mem [CharP (NSEq.mvPolynomialFinDef R s m) p] (E : NSEq.FinMvPolynomialOption p K
    Φ g y ξ) {α : ℕ}
    (hα : 8 * g ≤ α) {Ψ : RFiltration (NSEq.mvPolynomialFinDef R s m)} (hΨ : Monotone Ψ.F)
    (h6 : ∀ (D : ℕ) r, r ∈ Φ.space D → C r ∈ Ψ.F D)
    (h8 : ∀ v : Fin s × Fin m,
      X v ∈ Ψ.F ((α * ((v.2 : ℕ) + 1) - eqMulDef g E.i₀ v.1 : ℤ) * (p : ℤ) ^ ((v.2 : ℕ) + 1)))
    (hg : 0 < g) (j : ℕ) (hj : j < m) :
    C (E.subMulEval₂AlgebraMapComp ^ p ^ (j + 1)) * addOneVariable p m E j ∈
        Ψ.F ((α * (j + 1) - 4 * g : ℤ) * (p : ℤ) ^ (j + 1)) ∧
      addOneVariable p m E j ∈ Ψ.F ((α * (j + 1) - 3 * g : ℤ) * (p : ℤ) ^ (j + 1)) := by
  induction j using Nat.strong_induction_on with
  | _ j IH =>
  have hT := eval₂DefEqGt_elimEq_addOne_coeff E hα hΨ h6 h8 hj fun k hk => (IH k hk (by omega)).2
  have h9 : ∀ o, eval₂AlgebraMapCompOptionFin p E o ∈ Φ.space (g - 1) := fun o =>
    Φ.mono (by have := pderiv_totalDegree_le_totalDegree o E.P; have := E.totalDegreeLt; omega)
      (eval₂AlgebraMapComp_mem_space_totalDegree Φ p (by rintro (_ | i); exacts [E.mem.1, E.mem.2.1 i]) _)
  have hw : -E.u' ∈ Φ.space 1 := neg_mem E.mem.2.2.2
  have h10 : E.subMulEval₂AlgebraMapComp * E.u = -E.u' := by
    have := E.mulEval₂AlgebraMapCompOption
    simp only [NSEq.FinMvPolynomialOption.subMulEval₂AlgebraMapComp]
    linear_combination (-E.u') * this
  set q := p ^ (j + 1) with h11
  set S := ∑ i, C (eval₂AlgebraMapCompOptionFin p E (some i) ^ q) * ltZeroVariable m R i j
  set T := (NSEq.eval₂DefEqGt p K (elimEqGtLtZero p m y ξ j (addOneVariable p m E)) E.P).coeff (j + 1)
  have key : C (E.subMulEval₂AlgebraMapComp ^ q) * addOneVariable p m E j = -(C ((-E.u') ^ q) * S + C ((-E.u') ^
      q) * T) := by
    rw [addOne_eq_subPow_addOne, subPowAddOneMul, ← h10, mul_pow, map_mul]; ring
  have hS : C ((-E.u') ^ q) * S ∈ Ψ.F ((α * (j + 1) - 4 * g : ℤ) * (p : ℤ) ^ (j + 1)) := by
    rw [Finset.mul_sum]
    refine sum_mem fun i _ => ?_
    rw [← mul_assoc, ← map_mul, ← mul_pow, ltZeroVariable, dite_eq_left hj]
    by_cases hi : i = E.i₀
    · subst hi
      have h1 : -E.u' * eval₂AlgebraMapCompOptionFin p E (some E.i₀) = -1 := by
        have := E.field106; simp only [eval₂AlgebraMapCompOptionFin]; linear_combination -this
      rw [h1]
      refine hΨ (le_of_eq ?_) (Ψ.mul (h6 _ _ (pow_mem_space_mul Φ (neg_mem Φ.one_mem) q)) (h8 _))
      simp [eqMulDef]
    · have hC := h6 _ _ (pow_mem_space_mul Φ
        (Φ.mono (show 1 + (g - 1) ≤ 4 * g by omega) (Φ.mul_mem hw (h9 (some i)))) q)
      refine hΨ (le_of_eq ?_) (Ψ.mul hC (h8 _))
      simp only [eqMulDef, ite_eq_right hi, h11]; push_cast; ring
  have h14 : C ((-E.u') ^ q) * T ∈ Ψ.F ((α * (j + 1) - 4 * g : ℤ) * (p : ℤ) ^ (j + 1)) := by
    refine hΨ ?_ (Ψ.mul (h6 _ _ (pow_mem_space_mul Φ hw q)) hT)
    have hg' : (1 : ℤ) ≤ g := by exact_mod_cast hg
    have hq : (0 : ℤ) ≤ (p : ℤ) ^ (j + 1) := by positivity
    rw [h11]; push_cast; nlinarith
  have h1 : C (E.subMulEval₂AlgebraMapComp ^ q) * addOneVariable p m E j ∈
      Ψ.F ((α * (j + 1) - 4 * g : ℤ) * (p : ℤ) ^ (j + 1)) := by
    rw [key]; exact neg_mem (add_mem hS h14)
  refine ⟨h1, ?_⟩
  have e : addOneVariable p m E j = C (E.subMulEval₂AlgebraMapCompOptionFin ^ q) * (C (E.subMulEval₂AlgebraMapComp ^ q) * addOneVariable p
      m E j) := by
    rw [← mul_assoc, ← map_mul, ← mul_pow, subMul_mul_subMul_eq, one_pow, map_one, one_mul]
  rw [e]
  refine hΨ (le_of_eq ?_) (Ψ.mul (h6 _ _ (pow_mem_space_mul Φ (subMul_mem_space E hg) q)) h1)
  rw [h11]; push_cast; ring

end Sec136

theorem coeff_add_one_eq_of_exists {s g H m : ℕ} {R : Type} [CommRing R] [Algebra K R] {Φ :
    NSEq.SpaceImpSubmodule K R s H}
    {y : R} {ξ : Fin s → R} (E : NSEq.FinMvPolynomialOption p K Φ g y ξ) (hg : 0 < g) :
    ∃ η : Fin m → NSEq.mvPolynomialFinDef R s m,
      (∀ α ≥ 8 * g, ∀ j : Fin m, LtZeroImp p K Φ g α E.i₀
        ((α * ((j : ℕ) + 1) - 4 * g : ℤ) * (p : ℤ) ^ ((j : ℕ) + 1))
        (C (E.subMulEval₂AlgebraMapComp ^ p ^ ((j : ℕ) + 1)) * η j)) ∧
      ∀ (A : Type) [CommRing A] [Algebra K A] (f : R →ₐ[K] A) (Y : WittVector p A)
        (x : Fin s → WittVector p A), Y.coeff 0 = f y → (∀ i, (x i).coeff 0 = f (ξ i)) →
        (∀ j ≤ m, (NSEq.eval₂DefEqGt p K (fun o : Option (Fin s) => o.elim Y x) E.P).coeff j = 0) →
        ∀ j : Fin m, Y.coeff ((j : ℕ) + 1) =
          eval₂ f.toRingHom (fun v => (x v.1).coeff ((v.2 : ℕ) + 1)) (η j) := by
  refine ⟨fun j => addOneVariable p m E j, fun α hα j => ?_, fun A _ _ f Y x hY hx hP j =>
    coeff_add_one_eq E f Y x hY hx hP (j + 1) j.isLt j (Nat.lt_succ_self _)⟩
  rw [← mem_eqCarrier_iff_ltZero]
  rcases subsingleton_or_nontrivial R with hR | hR
  · have : Subsingleton (NSEq.mvPolynomialFinDef R s m) :=
      ⟨fun a b => by ext; exact Subsingleton.elim _ _⟩
    rw [Subsingleton.elim (C _ * _) 0]
    exact zero_mem _
  have : CharP (NSEq.mvPolynomialFinDef R s m) p := charP_of_injective_algebraMap' K p
  exact (subMul_pow_add_one_mul_addOne_mem E hα (monotone_eqCarrier2 Φ m g α E.i₀) (mvPolynomial_mem_eqCarrier Φ m g α E.i₀)
    (mvPolynomial_mem_eqCarrier_mul Φ m g α E.i₀) hg j j.isLt).1

end ExplicitBounds2.FactPrimeFieldCharPZero
