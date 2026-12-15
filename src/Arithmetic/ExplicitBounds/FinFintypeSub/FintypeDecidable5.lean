import Arithmetic.ExplicitBounds.FinFintypeSub.MvPolynomialImpImpFintypeImpImpFintype

section

noncomputable section
namespace ExplicitBounds2.NS393.FinFintypeSub
open Arithmetic2 MvPolynomial Arithmetic2.V Arithmetic2.V.EffectiveForm NS393.Zero4

private theorem bounded2_rename {σ τ : Type} {f : σ → τ}
    (hf : Function.Injective f) {g : ℕ}
    {P : MvPolynomial σ ℤ} (h : Bounded2 g P) : Bounded2 g (rename f P) := by
  classical
  refine ⟨(totalDegree_rename_le f P).trans h.1, ?_⟩
  rw [support_rename_of_injective hf,
    Finset.sum_image fun a _ b _ hab => Finsupp.mapDomain_injective hf hab]
  simpa only [coeff_rename_mapDomain f hf] using h.2

private theorem subst_elim_rename_map_inl_imp_fin {σ γ γ' : Type} {r : ℕ} (c : γ → ℚ) (c' : γ' → ℚ)
    (P : MvPolynomial (γ ⊕ σ) ℤ) :
    NSAlgOfSize.NSAndJumpOne.subst (Sum.elim c c') (rename (Sum.map Sum.inl (Sum.inl : σ → σ ⊕ Fin r))
        P) =
      rename Sum.inl (NSAlgOfSize.NSAndJumpOne.subst c P) := by
  simp only [NSAlgOfSize.NSAndJumpOne.subst, aeval_rename]
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => rcases i with k | l <;> simp [hp]

private theorem subst_elim_rename_map {ι γ γ' : Type} (c : γ → ℚ) (c' : γ' → ℚ)
    (P : MvPolynomial (γ ⊕ ι) ℤ) :
    NSAlgOfSize.NSAndJumpOne.subst (Sum.elim c c') (rename (Sum.map Sum.inl id) P) =
        NSAlgOfSize.NSAndJumpOne.subst c P := by
  have h : (Sum.elim (fun k => C (Sum.elim c c' k)) X ∘ Sum.map Sum.inl id : γ ⊕ ι →
      MvPolynomial ι ℚ) = Sum.elim (fun k => C (c k)) X := by
    funext i
    rcases i with k | l <;> rfl
  simp only [NSAlgOfSize.NSAndJumpOne.subst, aeval_rename, h]

private theorem aeval_subst_eq {γ ι : Type} (c : γ → ℚ) (x : ι → ℚ) (P : MvPolynomial (γ ⊕ ι) ℤ) :
    aeval x (NSAlgOfSize.NSAndJumpOne.subst c P) = field3 c x P := by
  have h : ((aeval x).toRingHom.comp (aeval (Sum.elim (fun k => C (c k)) X)).toRingHom :
      MvPolynomial (γ ⊕ ι) ℤ →+* ℚ) = field3 c x := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp [field3]
    · rintro (k | l) <;> simp [field3]
  exact RingHom.congr_fun h P

private theorem pderiv_inr_rename_inl {σ ν : Type} (Q : MvPolynomial σ ℚ) (j : ν) :
    pderiv (Sum.inr j : σ ⊕ ν) (rename Sum.inl Q) = 0 := by
  classical
  apply pderiv_eq_zero_of_notMem_vars
  intro h
  obtain ⟨k, -, hk⟩ := Finset.mem_image.1 (vars_rename _ _ h)
  exact Sum.inl_ne_inr hk

theorem fintypeDecidable29 : FintypeDecidableEqFintypeImpImpFin := by
  intro σ γ' _ _ r g 𝓛 c' x V A hS hA
  classical
  have hF : ∀ l, NSAlgOfSize.NSAndJumpOne.subst (Sum.elim 𝓛.c c') (absInlEqGtRename 𝓛 γ' (.inl l)) =
      rename Sum.inl (NSAlgOfSize.NSAndJumpOne.subst 𝓛.c (𝓛.R l)) :=
    fun l => subst_elim_rename_map_inl_imp_fin 𝓛.c c' (𝓛.R l)
  have hG : ∀ i, NSAlgOfSize.NSAndJumpOne.subst (Sum.elim 𝓛.c c') (absInlEqGtRename 𝓛 γ' (.inr i)) =
      NSAlgOfSize.NSAndJumpOne.subst 𝓛.c (𝓛.ρ i) :=
    fun i => subst_elim_rename_map 𝓛.c c' (𝓛.ρ i)
  have hT : ∀ l, Sum.inl l ∈ Finset.univ.map (𝓛.e.trans (Function.Embedding.inl (β := Fin r))) ↔
      l ∈ Finset.univ.map 𝓛.e := by
    intro l; simp [Finset.mem_map]
  have hT' : ∀ i, Sum.inr i ∉ Finset.univ.map
      (𝓛.e.trans (Function.Embedding.inl (β := Fin r))) := by
    intro i; simp [Finset.mem_map]
  refine ⟨?_, ?_, ?_⟩
  · rintro (l | i)
    · exact bounded2_rename (Sum.map_injective.2 ⟨Sum.inl_injective, Sum.inl_injective⟩)
          (hS.2.1 l)
    · exact bounded2_rename (Sum.map_injective.2
          ⟨Sum.inl_injective, Function.injective_id⟩)
        (hS.2.2 i)
  · rintro (l | i) hi <;> dsimp only
    · rw [hF, aeval_rename]
      exact hA.etale.1 l fun h => hi ((hT l).2 h)
    · rw [hG, aeval_subst_eq]
      exact hA.zero i
  · intro v fn94 hsum
    have h1 : v ∘ Sum.inl = 0 := by
      apply hA.etale.2
      · intro l hl
        exact fn94 _ ((hT l).2 hl)
      · intro l hl
        dsimp only
        have := hsum (.inl l) fun h => hl ((hT l).1 h)
        dsimp only at this
        rw [hF, Fintype.sum_sum_type] at this
        simpa [pderiv_rename Sum.inl_injective, aeval_rename, pderiv_inr_rename_inl] using this
    have h2 : v ∘ Sum.inr = 0 := by
      have h6 := hA.aevalEqGtEq
      rw [eqGt, AlgHom.map_det] at h6
      by_contra h8
      refine h6 (Matrix.exists_mulVec_eq_zero_iff.1 ⟨_, h8, ?_⟩)
      funext i
      have := hsum (.inr i) (hT' i)
      dsimp only at this
      rw [hG, Fintype.sum_sum_type] at this
      simpa [Matrix.mulVec, dotProduct, mul_comm, show ∀ l, v (.inl l) = 0 from congrFun h1]
          using this
    funext l
    rcases l with l | j
    · exact congrFun h1 l
    · exact congrFun h2 j

end ExplicitBounds2.NS393.FinFintypeSub
