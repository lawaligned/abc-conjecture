import Arithmetic.ExplicitBounds.RothTheorem.DefMapAlgebraFact
import Arithmetic.CoreLib.JetTheory.MemWtLEDepIff
import Arithmetic.CoreLib.JetTheory.InclOfDepMemWtEq
import Arithmetic.CoreLib.JetTheory.OneVariableImp

section

noncomputable section
namespace ExplicitBounds2.RothTheorem2
open Arithmetic2 Arithmetic2.Roth2
open CoreLib CoreLib.JetTheory.Jet MvPolynomial

private theorem spanWt_eq_spanWt {ι : Type} {p : ℕ} [Fact p.Prime] {K : Type} [Field K]
    {dep : ι → ℕ}
    {n : ℕ} {f g : WittVector p (Alg K dep)} (h : ∀ j < n, f.coeff j = g.coeff j) (t : ℝ) :
    spanWtGEUnit p K dep n f t = spanWtGEUnit p K dep n g t := by
  have he : ev K (fun _ : Unit => n) (fun _ => f) = ev K (fun _ : Unit => n) (fun _ => g) :=
    MvPolynomial.algHom_ext fun v => by
      simp only [ev, aeval_X]
      exact h v.1.2 v.2
  rw [spanWtGEUnit, spanWtGEUnit, he]

private theorem mem_wtLE_dep3 {ι : Type} {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {dep : ι → ℕ}
    {ω : ι → ℝ} {γ γ' : ℝ} (h : γ ≤ γ') {Q : Alg K dep}
        (hQ : Q ∈ wtLE p dep K ω γ) : Q ∈ wtLE p dep K ω γ' :=
  mem_wtLE_dep_iff.2 fun a ha => (mem_wtLE_dep_iff.1 hQ a ha).trans h

private theorem relSpan_le_relSpan2 {ι κ : Type} {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {n k k' : ℕ}
    (r : WittPt p κ (Alg K fun _ : ι => n)) (h : k ≤ k') : relSpan p K n k r ≤ relSpan p K n k' r := by
  have hk : (k : ℝ) ≤ k' := by exact_mod_cast h
  exact Submodule.map_mono (inf_le_inf_left _ fun x hx => mem_wtLE_dep3 hk hx)

private theorem mul_le_mul9 {ι : Type} {K : Type} [Field K] {dep : ι → ℕ}
    {M N M' N' : Submodule K (Alg K dep)}
    (hM : M ≤ M') (hN : N ≤ N') : M * N ≤ M' * N' :=
  Submodule.mul_le.2 fun m hm x hx => Submodule.mul_mem_mul (hM hm) (hN hx)

private theorem renameEq_inclOf_defMap_fbar {p : ℕ} [Fact p.Prime] {n : ℕ} (K : ℕ) :
    renameEqGtCastSuccOne p n (inclOf p (defMapAlgebraFact n) (ModP.Fbar p) (X 1) ^ K) =
      inclOf p (fun _ : Fin 3 => n) (ModP.Fbar p) (X 1) ^ K := by
  have hu : renameEqGtCastSuccOne p n ((genPt p (defMapAlgebraFact n) (ModP.Fbar p) 1).coeff 0) =
      (genPt p (fun _ : Fin 3 => n) (ModP.Fbar p) 1).coeff 0 := by
    have := congrArg (fun w => WittVector.coeff w 0)
      (NSEq30.map_rename_oneVariable_alg (p := p) (K := ModP.Fbar p) (φ := Fin.castSucc)
        (dep := fun _ : Fin 3 => n) (arg9 := defMapAlgebraFact n) (fun _ => rfl) 1)
    simp only [WittVector.map_coeff] at this
    exact this
  rw [map_pow, inclOf, inclOf, aeval_X, aeval_X, map_pow, hu]

theorem renameEq_inclOf_defMap_fbar_one_pow_mul (hS : FactPrimeMvPolynomialFinAlg) (f3 : FactPrimeFin)
    (h5 : FactPrimeWittVectorFbarAlg) {p : ℕ} [Fact p.Prime]
    {n d k K g e t₀ ν : ℕ} {κ lam s γ₁ : ℝ} {F : MvPolynomial (Fin 2) ℤ}
    {α β : Fin d → WittVector p (ModP.Fbar p)} {Q : Alg (ModP.Fbar p) (defMapAlgebraFact n)} {τ : Fin 3 → ℝ}
    (hn : 1 ≤ n) (hd : 1 ≤ d) (hF : F.IsHomogeneous d)
    (h6 : ∀ j < n, (aevalGenPtFbar p n F).coeff j = (∏ i, mapAlgebraMapFbar p n (α i) (β i)).coeff j)
    (hprim : ∀ i, (α i).coeff 0 ≠ 0 ∨ (β i).coeff 0 ≠ 0)
    (hind : ∀ i j, i ≠ j → (α i * β j - α j * β i).coeff 0 ≠ 0)
    (hQ : Q ∈ wtEq p (defMapAlgebraFact n) (ModP.Fbar p) 1 e)
    (h8 : ∀ i, Q ∈ spanWtGEUnit p (ModP.Fbar p) (defMapAlgebraFact n) n (mapAlgebraMapFbar p n (α i) (β i)) ν)
    (hK : (d - 1) * (n + 2) * (t₀ + 1) ≤ K) (hk : K + e ≤ k) (hκ : 0 ≤ κ) (isHomogeneousSubOne2 : 0 ≤ lam)
        (hs : 0 ≤ s)
    (h9 : 0 ≤ τ 0) (h10 : τ 0 ≤ (1 + s) * lam) (hτ1 : 0 ≤ τ 1) (h11 : τ 1 ≤ (1 + s) * lam)
    (hτ2 : 0 ≤ τ 2) (h14 : τ 2 ≤ (d * (1 + s) - κ) * lam)
    (I : Mon (defMapAlgebraFact n)) (hI : (t₀ : ℝ) + wdeg p 1 I ≤ ν) :
    ∃ P ∈ null p (ModP.Fbar p) n k (aevalGenPtFin p n F) τ
        (absZeroEqGtAbs (lam * ((1 + s) * (K + e) - κ * ((t₀ : ℝ) - 1))) γ₁)
            (fun j f => inclOf p _ _ (MvPolynomial.map (Int.castRingHom _) (absZeroEq3 j f)) ^ absZeroEqGtZero K
            g j f) 1,
      renameEqGtCastSuccOne p n
          (inclOf p (defMapAlgebraFact n) (ModP.Fbar p) (X 1) ^ K * D p (ModP.Fbar p) I Q) - P ∈
        relSpan p (ModP.Fbar p) n (K + e) (aevalGenPtFin p n F) * wtLE p (fun _ : Fin 3 => n)
            (ModP.Fbar p) 1 (K + e) := by
  have h0 : ∀ l, 1 ≤ defMapAlgebraFact n l := fun _ => hn
  have h15 : 0 ≤ wdeg p 1 I := zero_le36 (fun _ => zero_le_one) I
  have hk' : (K : ℝ) + e ≤ k := by exact_mod_cast hk
  have hK0 : (0 : ℝ) ≤ K := Nat.cast_nonneg K
  have h16 : ∀ i, D p (ModP.Fbar p) I Q ∈
      spanWtGEUnit p (ModP.Fbar p) (defMapAlgebraFact n) n (mapAlgebraMapFbar p n (α i) (β i)) (t₀ : ℝ) := by
    intro i
    have := h5 p n (α i) (β i) Q ν ((ν : ℝ) - t₀) I (h8 i) (by linarith)
    rwa [sub_sub_cancel] at this
  have h17 : D p (ModP.Fbar p) I Q ∈ wtEq p (defMapAlgebraFact n) (ModP.Fbar p) 1 ((e : ℝ) - wdeg p 1 I) :=
    mem_wtEq_dep_sub I hQ
  have hA : inclOf p (defMapAlgebraFact n) (ModP.Fbar p) (X 1) ^ K * D p (ModP.Fbar p) I Q ∈
      spanWtGEUnit p (ModP.Fbar p) (defMapAlgebraFact n) n (aevalGenPtFbar p n F) (t₀ : ℝ) := by
    rw [spanWt_eq_spanWt h6]
    have h18 := f3 p n d t₀ α β (D p (ModP.Fbar p) I Q)
        ((e : ℝ) - wdeg p 1 I) hn hd hprim hind h17 h16
    rw [← Nat.sub_add_cancel hK, pow_add, mul_assoc]
    exact Ideal.mul_mem_left _ _ h18
  have h19 : inclOf p (defMapAlgebraFact n) (ModP.Fbar p) (X 1) ^ K ∈ wtEq p (defMapAlgebraFact n) (ModP.Fbar p) 1
      (K : ℝ) := by
    rw [← map_pow]
    exact inclOf_dep_mem_wtEq h0 (isHomogeneous_X_pow _ _)
  have x2 := mul_mem_wtEq_dep h19 h17
  obtain ⟨P, hP, hR⟩ := hS p n d (K + e) t₀ F _ _ κ lam s τ hn hF x2
      (by push_cast; linarith) hA hκ isHomogeneousSubOne2 hs
    h9 h10 hτ1 h11 hτ2 h14
  rw [Nat.cast_add] at hP
  have h20 : (K : ℝ) + ((e : ℝ) - wdeg p 1 I) ≤ (K : ℝ) + e := by linarith
  refine ⟨P, ?_, mul_le_mul9 le_rfl (fun x hx => mem_wtLE_dep3 h20 hx) hR⟩
  have h22 : P ∈ wtLE p (fun _ : Fin 3 => n) (ModP.Fbar p) 1 (k : ℝ) :=
    mem_wtLE_dep3 hk' (Submodule.mem_inf.1 hP).1
  have hE : (1 + s) * ((K : ℝ) + ((e : ℝ) - wdeg p 1 I)) ≤ (1 + s) * ((K : ℝ) + e) :=
    mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  have h24 : P ∈ wtLE p (fun _ : Fin 3 => n) (ModP.Fbar p) τ
      (lam * ((1 + s) * ((K : ℝ) + e) - κ * ((t₀ : ℝ) - 1))) :=
    mem_wtLE_dep3 (mul_le_mul_of_nonneg_left (by linarith) isHomogeneousSubOne2) (Submodule.mem_inf.1 hP).2
  have h25 : renameEqGtCastSuccOne p n (D p (ModP.Fbar p) I Q) ∈ wtLE p (fun _ : Fin 3 => n)
      (ModP.Fbar p) 1 (k : ℝ) :=
    NSEq30.rename_oneVariable_mem_wtLE (φ := Fin.castSucc) (fun _ => rfl)
      (mem_wtLE_dep3 (by linarith) (mem_wtLE_dep_iff.2 fun a ha => (mem_wtEq_dep_iff.1 h17 a ha).le))
  have hcases : ∀ (M : Submodule (ModP.Fbar p) (Alg (ModP.Fbar p) fun _ : Fin 3 => n))
      (u : Alg (ModP.Fbar p) fun _ : Fin 3 => n),
      (u = inclOf p (fun _ : Fin 3 => n) (ModP.Fbar p) (X 1) ^ K ∨ u = 1) →
      P ∈ (Submodule.span (ModP.Fbar p) {u} ⊔ relSpan p (ModP.Fbar p) n k
          (aevalGenPtFin p n F) ⊔ M) *
        wtLE p (fun _ : Fin 3 => n) (ModP.Fbar p) 1 (k : ℝ) := by
    intro M u hu
    rcases hu with rfl | rfl
    · have h1 : renameEqGtCastSuccOne p n
        (inclOf p (defMapAlgebraFact n) (ModP.Fbar p) (X 1) ^ K * D p (ModP.Fbar p) I Q) ∈
          (Submodule.span (ModP.Fbar p) {inclOf p (fun _ : Fin 3 => n) (ModP.Fbar p) (X 1) ^ K} ⊔
            relSpan p (ModP.Fbar p) n k (aevalGenPtFin p n F) ⊔ M) * wtLE p (fun _ : Fin 3 => n)
                (ModP.Fbar p) 1 (k : ℝ) := by
        rw [map_mul, renameEq_inclOf_defMap_fbar]
        exact mul_le_mul9 (le_sup_left.trans le_sup_left) le_rfl
          (Submodule.mul_mem_mul (Submodule.mem_span_singleton_self _) h25)
      have h2 : renameEqGtCastSuccOne p n
          (inclOf p (defMapAlgebraFact n) (ModP.Fbar p) (X 1) ^ K * D p (ModP.Fbar p) I Q) - P ∈
          (Submodule.span (ModP.Fbar p) {inclOf p (fun _ : Fin 3 => n) (ModP.Fbar p) (X 1) ^ K} ⊔
            relSpan p (ModP.Fbar p) n k (aevalGenPtFin p n F) ⊔ M) * wtLE p (fun _ : Fin 3 => n)
                (ModP.Fbar p) 1 (k : ℝ) :=
        mul_le_mul9
            ((relSpan_le_relSpan2 (aevalGenPtFin p n F) hk).trans (le_sup_right.trans le_sup_left))
          (fun x hx => mem_wtLE_dep3 (h20.trans hk') hx) hR
      have h3 := sub_mem h1 h2
      rwa [sub_sub_cancel] at h3
    · have := Submodule.mul_mem_mul
        (Submodule.mem_span_singleton_self (1 : Alg (ModP.Fbar p) fun _ : Fin 3 => n)) h22
      rw [one_mul] at this
      exact mul_le_mul9 (le_sup_left.trans le_sup_left) le_rfl this
  first | simp only [null] | skip
  refine Submodule.mem_sup_right
      (Submodule.mem_inf.2 ⟨Submodule.mem_inf.2 ⟨h22, h24⟩, (Submodule.mem_iInf _).2 fun f => ?_⟩)
  refine hcases _ _ ?_
  fin_cases f <;> simp [absZeroEq3, absZeroEqGtZero]

end ExplicitBounds2.RothTheorem2
