import Arithmetic.ExplicitBounds.Abc.Basic
import Arithmetic.CoreLib.JetTheory.IsHomogeneousAndIsHomogeneousAdd
import Arithmetic.CoreLib.JetTheory.MonomialOneMemVanishAtDepIndWt

noncomputable section
namespace ExplicitBounds2.Abc.AbcReduction
open Arithmetic2
open MvPolynomial CoreLib.JetTheory.Jet
open CoreLib.ModP (Fbar)

section Lemmas
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {ι : Type} {dep : ι → ℕ}

private theorem mul_mem_mul_wtLE_one {S : Submodule K (Alg K dep)} {γ γ' : ℝ} {x y : Alg K dep}
    (hx : x ∈ S * wtLE p dep K 1 γ) (hy : y ∈ wtLE p dep K 1 γ') :
    x * y ∈ S * wtLE p dep K 1 (γ + γ') := by
  refine Submodule.mul_induction_on hx (fun a ha b hb => ?_) (fun x₁ x₂ h₁ h₂ => ?_)
  · rw [mul_assoc]
    exact Submodule.mul_mem_mul ha (mul_mem_wtLE_dep_add hb hy)
  · rw [add_mul]
    exact add_mem h₁ h₂

private theorem wtLE_le_wtLE {γ γ' : ℝ} (h : γ ≤ γ') : wtLE p dep K 1 γ ≤ wtLE p dep K 1 γ' :=
  fun _ hx => NSAevalSubZero.mem_wtLE_dep7 (fun _ => le_rfl) h hx

private theorem mul_le_mul3 {M N P Q : Submodule K (Alg K dep)} (h₁ : M ≤ P) (h₂ : N ≤ Q) :
    M * N ≤ P * Q :=
  Submodule.mul_le.2 fun _ ha _ hb => Submodule.mul_mem_mul (h₁ ha) (h₂ hb)

end Lemmas

theorem factPrime4 : FactPrimeImpFactPrime6 := by
  intro hU hF p _ r m D N κ k τ hC hm hDN hk hkp hτ
  have hk' : r + 4 * κ + 2 ≤ k := by
    have h1 : r + 2 ≤ (r + 2) ^ 3 := Nat.le_self_pow (by norm_num) _
    have h2 : (r + 2) ^ 3 ≤ (r + 2) ^ 3 * (N + 1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos N)
    unfold sizeBound at hk
    omega
  obtain ⟨h, δ, h0, hh, hδ, hmem⟩ := hC p (by omega) (by omega)
  have h6 : ∀ l : AbcVars r, 1 ≤ (fun _ : AbcVars r => m + 1) l := fun _ => Nat.le_add_left 1 m
  set T : Alg (Fbar p) (fun _ : AbcVars r => m + 1) :=
    inclOf p _ (Fbar p) ((X (.inl 1) * (X (.inl 0) + X (.inl 1))) ^ (2 * κ + 1)) with hT
  have h8 : T ∈ wtLE p _ (Fbar p) 1 ((2 * (2 * κ + 1) : ℕ) : ℝ) := by
    have hl : (X (.inl 1) * (X (.inl 0) + X (.inl 1)) : MvPolynomial (AbcVars r)
        (Fbar p)).IsHomogeneous 2 :=
      (isHomogeneous_X _ _).mul ((isHomogeneous_X _ _).add (isHomogeneous_X _ _))
    exact NSAevalSubZero.mem_wtLE_dep5 (inclOf_dep_mem_wtEq (p := p) (K := Fbar p) h6 (hl.pow (2 * κ + 1)))
  have h9 : T ∈ wtLE p _ (Fbar p) 1 k :=
    NSAevalSubZero.mem_wtLE_dep7 (fun _ => le_rfl) (by exact_mod_cast
                                                    (by omega : 2 * (2 * κ + 1) ≤ k)) h8
  have h10 : T ∈ wtLE p _ (Fbar p) τ ((2 * κ + 1) / 2) := by
    refine mem_wtLE_dep_iff.2 fun a ha => ?_
    have h1 := wdeg_le_wdeg2 (p := p) (ω' := fun _ => (1 / 4 : ℝ)) (fun l => (hτ l).2) a
    rw [NSAevalSubZero.wdeg_eq_gt_eq_mul_wdeg_one] at h1
    have h2 := mem_wtLE_dep_iff.1 h8 a ha
    push_cast at h2
    linarith
  have key : ∀ (ℓ : MvPolynomial (Fin 2) (Fbar p)) (q₁ q₂ : MvPolynomial (Fin 2) (Fbar p)),
      ℓ.IsHomogeneous 1 → q₁.IsHomogeneous (2 * (2 * κ + 1) - δ) → q₂.IsHomogeneous
          (2 * (2 * κ + 1) - (3 * κ + 2)) →
      (X 1 * (X 0 + X 1)) ^ (2 * κ + 1) = h * q₁ + ℓ ^ (3 * κ + 2) * q₂ →
      ∀ V, V = inclOf p _ (Fbar p) (rename Sum.inl ℓ) ^ (3 * κ + 2) →
      T ∈ (Submodule.span (Fbar p) {V} ⊔ relSpan p (Fbar p) (m + 1) k (relPt p (Fbar p) r m) ⊔
        abcNull p (Fbar p) r m D N κ k τ 1) * wtLE p _ (Fbar p) 1 k := by
    intro ℓ q₁ q₂ hℓ hq₁ hq₂ e V hV
    have h11 : T = toAbcJets p (Fbar p) r m (inclOf p _ (Fbar p) h) * inclOf p _ (Fbar p) (rename Sum.inl q₁) +
        V * inclOf p _ (Fbar p) (rename Sum.inl q₂) := by
      have e' := congrArg (fun f => inclOf p (fun _ : AbcVars r => m + 1) (Fbar p) (rename Sum.inl f)) e
      rw [hV, (hU p (Fbar p) r m).2, hT]
      simp only [map_add, map_mul, map_pow, rename_X] at e' ⊢
      linear_combination e'
    have hA : toAbcJets p (Fbar p) r m (inclOf p _ (Fbar p) h) ∈
        abcNull p (Fbar p) r m D N κ k τ 1 * wtLE p _ (Fbar p) 1 (δ : ℝ) := by
      have := Submodule.mem_map_of_mem (f := (toAbcJets p (Fbar p) r m).toLinearMap) hmem
      rw [Submodule.map_mul] at this
      refine mul_le_mul3 ?_ ?_ this
      · rintro _ ⟨P, hP, rfl⟩
        exact hF p (Fbar p) r m D N κ k τ hm hDN hk hτ P hP
      · rintro _ ⟨P, hP, rfl⟩
        exact (hU p (Fbar p) r m).1 1 δ P hP
    have h14 : inclOf p _ (Fbar p) (rename Sum.inl q₁) ∈ wtLE p _ (Fbar p) 1
        ((2 * (2 * κ + 1) - δ : ℕ) : ℝ) :=
      NSAevalSubZero.mem_wtLE_dep5 (inclOf_dep_mem_wtEq h6 (hq₁.rename_isHomogeneous))
    have h15 : inclOf p _ (Fbar p) (rename Sum.inl q₂) ∈ wtLE p _ (Fbar p) 1 k :=
      NSAevalSubZero.mem_wtLE_dep7 (fun _ => le_rfl) (by exact_mod_cast
                                                      (by omega : 2 * (2 * κ + 1) -
                                                            (3 * κ + 2) ≤ k))
        (NSAevalSubZero.mem_wtLE_dep5 (inclOf_dep_mem_wtEq h6 (hq₂.rename_isHomogeneous)))
    rw [h11]
    refine add_mem ?_ ?_
    · refine mul_le_mul3 le_sup_right (wtLE_le_wtLE ?_) (mul_mem_mul_wtLE_one hA h14)
      have : δ + (2 * (2 * κ + 1) - δ) ≤ k := by omega
      exact_mod_cast this.trans' (by omega)
    · exact Submodule.mul_mem_mul (Submodule.mem_sup_left (Submodule.mem_sup_left
        (Submodule.mem_span_singleton_self V))) h15
  refine Submodule.mem_sup_right ?_
  refine Submodule.mem_inf.2 ⟨Submodule.mem_inf.2 ⟨h9, h10⟩, Submodule.mem_iInf _ |>.2 fun f => ?_⟩
  rcases f with x | i
  · simpa [exponents] using Submodule.mul_mem_mul (Submodule.mem_sup_left (Submodule.mem_sup_left
      (Submodule.mem_span_singleton_self (1 : Alg (Fbar p) fun _ : AbcVars r => m + 1)))) h9
  · have h16 : δ ≤ 2 * κ + 1 := by omega
    have h17 : δ + (3 * κ + 2) ≤ 2  * (2 * κ + 1) := by omega
    fin_cases i
    · obtain ⟨q₁, q₂, hq₁, hq₂, e⟩ :=   NSAevalSubZero.isHomogeneous_mul_sub_and h0 hh h16 h17
      exact key (X 1) q₁ q₂ (isHomogeneous_X _ _) hq₁ hq₂ e _ (by simp [fam, exponents, linForm])
    · obtain ⟨q₁, q₂, hq₁, hq₂, e⟩ :=   NSAevalSubZero.isHomogeneous_mul_sub_and_isHomogeneous_mul_sub h0 hh h16 h17
      exact key (X 0 + X 1) q₁ q₂ ((isHomogeneous_X _ _).add (isHomogeneous_X _ _)) hq₁ hq₂ e _
        (by simp [fam, exponents, linForm])

end ExplicitBounds2.Abc.AbcReduction
