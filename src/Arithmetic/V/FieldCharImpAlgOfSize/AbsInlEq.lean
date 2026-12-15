import Arithmetic.ExplicitBounds.NSDominates.OptionFinAbbrevEqOption

section

noncomputable section
namespace Arithmetic2.V.FieldCharImpAlgOfSize.NSAbsInlEq2
open CoreLib CoreLib.JetTheory.Jet MvPolynomial

section Substitution
variable {γ α α' ι S T : Type} [CommRing S] [CommRing T]

theorem rename_aeval_eq_aeval (k : α → α') (f : ι → MvPolynomial α S) (P : MvPolynomial ι ℤ) :
    rename k (aeval f P) = aeval (rename k ∘ f) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add P Q hP hQ => simp [hP, hQ]
  | mul_X P i hP => simp [hP]

theorem eval₂_specialize_eq_field (f : S →+* T) (c : γ → S) (y : α → T) (P : MvPolynomial (γ ⊕ α) ℤ) :
    eval₂ f y (ExplicitBounds2.NSDominates.FieldCharImpAlgOfSize.specialize c P) = ExplicitBounds2.field3 (f ∘ c) y P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [ExplicitBounds2.NSDominates.FieldCharImpAlgOfSize.specialize, ExplicitBounds2.field3]; exact map_intCast (eval₂Hom f y) a
  | add P Q hP hQ => simp_all [ExplicitBounds2.NSDominates.FieldCharImpAlgOfSize.specialize, ExplicitBounds2.field3]
  | mul_X P i hP =>
    rcases i with g | l <;> simp_all [ExplicitBounds2.NSDominates.FieldCharImpAlgOfSize.specialize, ExplicitBounds2.field3]

theorem eval_specialize_eq_field (c : γ → S) (y : α → S) (P : MvPolynomial (γ ⊕ α) ℤ) :
    eval y (ExplicitBounds2.NSDominates.FieldCharImpAlgOfSize.specialize c P) = ExplicitBounds2.field3 c y P := by
  exact eval₂_specialize_eq_field (RingHom.id S) c y P

theorem map_specialize_eq_specialize (f : S →+* T) (c : γ → S) (P : MvPolynomial (γ ⊕ α) ℤ) :
    map f (ExplicitBounds2.NSDominates.FieldCharImpAlgOfSize.specialize c P) = ExplicitBounds2.NSDominates.FieldCharImpAlgOfSize.specialize (f ∘ c) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [ExplicitBounds2.NSDominates.FieldCharImpAlgOfSize.specialize]
  | add P Q hP hQ => simp_all [ExplicitBounds2.NSDominates.FieldCharImpAlgOfSize.specialize]
  | mul_X P i hP =>
    rcases i with g | l <;> simp_all [ExplicitBounds2.NSDominates.FieldCharImpAlgOfSize.specialize]

theorem field_eq_field_eq (f : S →+* T) (c : γ → S) (x : α → S) (P : MvPolynomial (γ ⊕ α) ℤ) :
    f (ExplicitBounds2.field3 c x P) = ExplicitBounds2.field3 (f ∘ c) (f ∘ x) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [ExplicitBounds2.field3]
  | add P Q hP hQ => simp_all [ExplicitBounds2.field3]
  | mul_X P i hP =>
    rcases i with g | l <;> simp_all [ExplicitBounds2.field3]

theorem specialize_rename_map_eq (c : γ → S) (k : α → α') (P : MvPolynomial (γ ⊕ α) ℤ) :
    ExplicitBounds2.NSDominates.FieldCharImpAlgOfSize.specialize c (rename (Sum.map id k) P) = rename k (ExplicitBounds2.NSDominates.FieldCharImpAlgOfSize.specialize c P) := by
  simp only [ExplicitBounds2.NSDominates.FieldCharImpAlgOfSize.specialize, aeval_rename, rename_aeval_eq_aeval]
  refine congrArg (fun f => aeval f P) ?_
  funext x
  rcases x with g | a <;> simp

theorem specialize_rename_inr_comp {σ : Type} (c : γ → S) (k : σ → α) (Q : MvPolynomial σ ℤ) :
    ExplicitBounds2.NSDominates.FieldCharImpAlgOfSize.specialize c (rename (Sum.inr ∘ k) Q) = rename k (map (Int.castRingHom S) Q) := by
  induction Q using MvPolynomial.induction_on with
  | C a => simp [ExplicitBounds2.NSDominates.FieldCharImpAlgOfSize.specialize]
  | add P Q hP hQ => simp_all [ExplicitBounds2.NSDominates.FieldCharImpAlgOfSize.specialize]
  | mul_X P i hP => simp_all [ExplicitBounds2.NSDominates.FieldCharImpAlgOfSize.specialize]

end Substitution

section Struct16
variable {γ α β σ μ R : Type} [CommRing R]

def absInlEq10 (den : MvPolynomial (γ ⊕ α) ℤ) (num : β → MvPolynomial (γ ⊕ α) ℤ) (e : σ → α) (u : α) (a E : ℕ)
    (mon : μ → σ →₀ ℕ) : β ⊕ Bool ⊕ μ × μ → MvPolynomial (γ ⊕ ExplicitBounds2.NSDominates.FieldCharImpAlgOfSize.FinBoolDef α β μ) ℤ
  | .inl l => rename (Sum.map id (Sum.inl ∘ Sum.inl)) den * X (.inr (.inl (.inr l))) -
      rename (Sum.map id (Sum.inl ∘ Sum.inl)) (num l)
  | .inr (.inl false) => X (.inr (.inr (.inl 1))) - X (.inr (.inr (.inl 0))) * rename (Sum.map id (Sum.inl ∘ Sum.inl)) den
  | .inr (.inl true) => X (.inr (.inr (.inl 2))) - X (.inr (.inl (.inl u))) ^ a * X (.inr (.inr (.inl 1))) ^ E
  | .inr (.inr (b, i)) => X (.inr (.inr (.inr (.inr (b, i, true))))) -
      (X (.inr (.inr (.inr (.inl b)))) * rename (Sum.inr ∘ Sum.inl ∘ Sum.inl ∘ e) (monomial (mon i) 1) +
        X (.inr (.inr (.inl 3))) * X (.inr (.inr (.inr (.inr (b, i, false))))))

theorem specialize_absInl_eq_absInl (den : MvPolynomial (γ ⊕ α) ℤ) (num : β → MvPolynomial (γ ⊕ α) ℤ) (e : σ → α) (u : α)
    (a E : ℕ) (mon : μ → σ →₀ ℕ) (c : γ → R) (q : β ⊕ Bool ⊕ μ × μ) :
    ExplicitBounds2.NSDominates.FieldCharImpAlgOfSize.specialize c (absInlEq10 den num e u a E mon q) =
      ExplicitBounds2.NSDominates.FieldCharImpAlgOfSize.absInlEq (ExplicitBounds2.NSDominates.FieldCharImpAlgOfSize.specialize c den) (fun l => ExplicitBounds2.NSDominates.FieldCharImpAlgOfSize.specialize c (num l)) e u a E mon q := by
  have hX : ∀ v : ExplicitBounds2.NSDominates.FieldCharImpAlgOfSize.FinBoolDef α β μ, ExplicitBounds2.NSDominates.FieldCharImpAlgOfSize.specialize c (X (Sum.inr v) : MvPolynomial (γ ⊕ ExplicitBounds2.NSDominates.FieldCharImpAlgOfSize.FinBoolDef α β μ) ℤ) = X v := fun v => by
    simp [ExplicitBounds2.NSDominates.FieldCharImpAlgOfSize.specialize]
  have hsub : ∀ P Q : MvPolynomial (γ ⊕ ExplicitBounds2.NSDominates.FieldCharImpAlgOfSize.FinBoolDef α β μ) ℤ, ExplicitBounds2.NSDominates.FieldCharImpAlgOfSize.specialize c (P - Q) = ExplicitBounds2.NSDominates.FieldCharImpAlgOfSize.specialize c P - ExplicitBounds2.NSDominates.FieldCharImpAlgOfSize.specialize c Q :=
    fun P Q => map_sub _ P Q
  have h6 : ∀ P Q : MvPolynomial (γ ⊕ ExplicitBounds2.NSDominates.FieldCharImpAlgOfSize.FinBoolDef α β μ) ℤ, ExplicitBounds2.NSDominates.FieldCharImpAlgOfSize.specialize c (P + Q) = ExplicitBounds2.NSDominates.FieldCharImpAlgOfSize.specialize c P + ExplicitBounds2.NSDominates.FieldCharImpAlgOfSize.specialize c Q :=
    fun P Q => map_add _ P Q
  have hmul : ∀ P Q : MvPolynomial (γ ⊕ ExplicitBounds2.NSDominates.FieldCharImpAlgOfSize.FinBoolDef α β μ) ℤ, ExplicitBounds2.NSDominates.FieldCharImpAlgOfSize.specialize c (P * Q) = ExplicitBounds2.NSDominates.FieldCharImpAlgOfSize.specialize c P * ExplicitBounds2.NSDominates.FieldCharImpAlgOfSize.specialize c Q :=
    fun P Q => map_mul _ P Q
  have h8 : ∀ (P : MvPolynomial (γ ⊕ ExplicitBounds2.NSDominates.FieldCharImpAlgOfSize.FinBoolDef α β μ) ℤ) (m : ℕ), ExplicitBounds2.NSDominates.FieldCharImpAlgOfSize.specialize c (P ^ m) = ExplicitBounds2.NSDominates.FieldCharImpAlgOfSize.specialize c P ^ m :=
    fun P m => map_pow _ P m
  rcases q with l | b | ⟨b, i⟩
  · simp only [absInlEq10, ExplicitBounds2.NSDominates.FieldCharImpAlgOfSize.absInlEq, hsub, hmul, hX, specialize_rename_map_eq]
  · cases b <;> simp only [absInlEq10, ExplicitBounds2.NSDominates.FieldCharImpAlgOfSize.absInlEq, hsub, hmul, h8, hX, specialize_rename_map_eq]
  · simp only [absInlEq10, ExplicitBounds2.NSDominates.FieldCharImpAlgOfSize.absInlEq, hsub, h6, hmul, hX]
    rw [show (Sum.inr ∘ Sum.inl ∘ Sum.inl ∘ e : σ → γ ⊕ ExplicitBounds2.NSDominates.FieldCharImpAlgOfSize.FinBoolDef α β μ) = Sum.inr ∘ (Sum.inl ∘ Sum.inl ∘ e) from rfl,
      specialize_rename_inr_comp]
    simp

def absInlEq7 (z : α ⊕ β → R) (ζ G U w : R) (t : μ → R) (v : μ → μ → R) (y : μ → R) : ExplicitBounds2.NSDominates.FieldCharImpAlgOfSize.FinBoolDef α β μ → R
  | .inl l => z l
  | .inr (.inl j) => ![ζ, G, U, w] j
  | .inr (.inr (.inl b)) => t b
  | .inr (.inr (.inr (b, i, false))) => v b i
  | .inr (.inr (.inr (b, i, true))) => t b * y i + w * v b i

theorem eval_absInl_mul_eval (den : MvPolynomial α R) (num : β → MvPolynomial α R) (e : σ → α) (u : α) (a E : ℕ)
    (mon : μ → σ →₀ ℕ) (z : α ⊕ β → R) (ζ w : R) (t : μ → R) (v : μ → μ → R)
    (hrel : ∀ l, eval (z ∘ Sum.inl) den * z (.inr l) = eval (z ∘ Sum.inl) (num l)) (q : β ⊕ Bool ⊕ μ × μ) :
    eval (absInlEq7 z ζ (ζ * eval (z ∘ Sum.inl) den) (z (.inl u) ^ a * (ζ * eval (z ∘ Sum.inl) den) ^ E) w t v
      (fun i => eval (fun s => z (.inl (e s))) (monomial (mon i) 1))) (ExplicitBounds2.NSDominates.FieldCharImpAlgOfSize.absInlEq den num e u a E mon q) = 0 := by
  rcases q with l | b | ⟨b, i⟩
  · simp only [ExplicitBounds2.NSDominates.FieldCharImpAlgOfSize.absInlEq, map_sub, map_mul, eval_rename, eval_X]
    rw [sub_eq_zero]
    exact hrel l
  · cases b <;> simp [ExplicitBounds2.NSDominates.FieldCharImpAlgOfSize.absInlEq, eval_rename, absInlEq7, Function.comp_def]
  · simp [ExplicitBounds2.NSDominates.FieldCharImpAlgOfSize.absInlEq, eval_rename, absInlEq7, Function.comp_def]

end Struct16

end Arithmetic2.V.FieldCharImpAlgOfSize.NSAbsInlEq2
