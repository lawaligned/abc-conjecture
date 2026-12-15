module

public import Arithmetic.CoreLib.Networks.ImpImpFintypeZero

@[expose] public section

noncomputable section
namespace CoreLib.Networks.NSAux6

variable {ρ κ ρ' κ' α1 α2 : Type} {I : Finset BitIdx} {E : Finset ℝ}

theorem aux_andAnd [DecidableEq ρ] [DecidableEq ρ'] {Q : VarPath BitIdx → Prop} {s : ImpImp4 BitIdx ρ κ} {s' : ImpImp4 BitIdx ρ' κ'}
    (hs : s.AndAnd Q) (hs' : s'.AndAnd Q) : (s.aux16 s').AndAnd Q := by
  refine ⟨fun i => by cases i; exacts [hs.1 _, hs'.1 _], fun j => ?_⟩
  rcases j with j | j
  · obtain ⟨i, hi⟩ := hs.2 j
    exact ⟨.inl i, fun j' => by cases j' <;> simp [ImpImp4.aux16, ImpImp4.fn246, hi]⟩
  · obtain ⟨i, hi⟩ := hs'.2 j
    exact ⟨.inr i, fun j' => by cases j' <;> simp [ImpImp4.aux16, ImpImp4.fn246, hi]⟩

theorem andAnd [DecidableEq ρ] {Q : VarPath BitIdx → Prop} {x : ρ → VarPath BitIdx} (hx : ∀ j, Q (x j)) (β : ρ → ℝ) :
    (ImpImp4.fn264 x β).AndAnd Q := ⟨hx, fun j => ⟨j, fun _ => Matrix.one_apply⟩⟩

structure Eq8 (s : ImpImp4 BitIdx ρ κ) (s' : ImpImp4 BitIdx ρ' κ') (e : ρ → ρ') (g : κ → κ') : Prop where
  v : ∀ j i, s.v j i = s'.v (e j) (g i)
  x : ∀ i, s.x i = s'.x (g i)
  β : ∀ i, s.β i = s'.β (g i)

theorem Eq8.aux16 {ρ₁ κ₁ α3 α4 : Type} {s : ImpImp4 BitIdx ρ κ} {s' : ImpImp4 BitIdx ρ' κ'} {t : ImpImp4 BitIdx ρ₁ κ₁}
    {t' : ImpImp4 BitIdx α3 α4} {e : ρ → ρ'} {g : κ → κ'} {e₁ : ρ₁ → α3} {g₁ : κ₁ → α4} (h : Eq8 s s' e g)
    (h₁ : Eq8 t t' e₁ g₁) : Eq8 (s.aux16 t) (s'.aux16 t') (Sum.map e e₁) (Sum.map g g₁) where
  v j i := by cases j <;> cases i; exacts [h.v _ _, rfl, rfl, h₁.v _ _]
  x i := by cases i; exacts [h.x _, h₁.x _]
  β i := by cases i; exacts [h.β _, h₁.β _]

theorem Eq8.aux37 (s : ImpImp4 BitIdx ρ κ) : Eq8 s s id id := ⟨fun _ _ => rfl, fun _ => rfl, fun _ => rfl⟩

theorem Eq8.le [Fintype ρ] [DecidableEq ρ] [Fintype κ] [Fintype ρ'] [DecidableEq ρ'] [Fintype κ']
    {f : ImpImpImpStructure BitIdx} (hf : FintypeDecidableEqFintype11 I E f) {s : ImpImp4 BitIdx ρ κ} {s' : ImpImp4 BitIdx ρ' κ'} (hs : s.AndAnd (Local2 I E))
    (hs' : s'.AndAnd (Local2 I E)) {e : ρ ≃ ρ'} {g : κ → κ'} (h : Eq8 s s' e g) : f s ≤ f s' := by
  classical
  refine hf s' s ((1 : Matrix ρ' ρ' ℤ).submatrix e (Equiv.refl _)) ((1 : Matrix ρ' ρ' ℤ).submatrix (Equiv.refl _) e)
    ((1 : Matrix κ' κ' ℤ).submatrix (Equiv.refl _) g) hs' hs ?_ ?_ ?_ fun i i' hi => ?_
  · rw [Matrix.submatrix_mul_equiv, Matrix.one_mul, Matrix.submatrix_one_equiv]
  · rw [Matrix.submatrix_mul_equiv, Matrix.one_mul, Matrix.submatrix_one_equiv]
  · rw [Matrix.one_submatrix_mul, Matrix.mul_submatrix_one]
    ext j i
    exact h.v j i
  · obtain rfl : i = g i' := by
      by_contra h6
      exact hi (Matrix.one_apply_ne h6)
    exact ⟨(h.x i').symm, (h.β i').le⟩

def Eq2 (s : ImpImp4 BitIdx ρ κ) (s' : ImpImp4 BitIdx ρ' κ') : Prop := ∃ (e : ρ ≃ ρ') (g : κ ≃ κ'), Eq8 s s' e g

theorem Eq2.aux37 (s : ImpImp4 BitIdx ρ κ) : Eq2 s s := ⟨.refl _, .refl _, Eq8.aux37 s⟩

theorem Eq2.symm {s : ImpImp4 BitIdx ρ κ} {s' : ImpImp4 BitIdx ρ' κ'} (h : Eq2 s s') : Eq2 s' s := by
  obtain ⟨e, g, h⟩ := h
  exact ⟨e.symm, g.symm, fun j i => by simp [h.v], fun i => by simp [h.x], fun i => by simp [h.β]⟩

theorem Eq2.trans {s : ImpImp4 BitIdx ρ κ} {s' : ImpImp4 BitIdx ρ' κ'} {s'' : ImpImp4 BitIdx α1 α2} (h : Eq2 s s') (h' : Eq2 s' s'') :
    Eq2 s s'' := by
  obtain ⟨e, g, h⟩ := h
  obtain ⟨e', g', h'⟩ := h'
  exact ⟨e.trans e', g.trans g', fun j i => (h.v j i).trans (h'.v _ _), fun i => (h.x i).trans (h'.x _),
    fun i => (h.β i).trans (h'.β _)⟩

theorem Eq2.aux16 {ρ₁ κ₁ α3 α4 : Type} {s : ImpImp4 BitIdx ρ κ} {s' : ImpImp4 BitIdx ρ' κ'} {t : ImpImp4 BitIdx ρ₁ κ₁}
    {t' : ImpImp4 BitIdx α3 α4} (h : Eq2 s s') (h₁ : Eq2 t t') : Eq2 (s.aux16 t) (s'.aux16 t') := by
  obtain ⟨e, g, h⟩ := h
  obtain ⟨e₁, g₁, h₁⟩ := h₁
  exact ⟨e.sumCongr e₁, g.sumCongr g₁, h.aux16 h₁⟩

theorem aux390 (s : ImpImp4 BitIdx ρ κ) (s' : ImpImp4 BitIdx ρ' κ') : Eq2 (s.aux16 s') (s'.aux16 s) :=
  ⟨.sumComm _ _, .sumComm _ _, by rintro (j | j) (i | i) <;> rfl, by rintro (i | i) <;> rfl,
    by rintro (i | i) <;> rfl⟩

theorem aux397 (s : ImpImp4 BitIdx ρ κ) (s' : ImpImp4 BitIdx ρ' κ') (s'' : ImpImp4 BitIdx α1 α2) :
    Eq2 ((s.aux16 s').aux16 s'') (s.aux16 (s'.aux16 s'')) :=
  ⟨.sumAssoc _ _ _, .sumAssoc _ _ _, by rintro ((j | j) | j) ((i | i) | i) <;> rfl,
    by rintro ((i | i) | i) <;> rfl, by rintro ((i | i) | i) <;> rfl⟩

def fn283 : ImpImp4 BitIdx Empty Empty := ImpImp4.fn264 Empty.elim Empty.elim

theorem andAnd2 {Q : VarPath BitIdx → Prop} : fn283.AndAnd Q := andAnd (fun j => j.elim) _

theorem aux224 (s : ImpImp4 BitIdx ρ κ) : Eq2 (fn283.aux16 s) s :=
  ⟨.emptySum _ _, .emptySum _ _, by rintro (⟨⟨⟩⟩ | j) (⟨⟨⟩⟩ | i); rfl, by rintro (⟨⟨⟩⟩ | i); rfl,
    by rintro (⟨⟨⟩⟩ | i); rfl⟩

theorem Eq2.eq [Fintype ρ] [DecidableEq ρ] [Fintype κ] [Fintype ρ'] [DecidableEq ρ'] [Fintype κ']
    {f : ImpImpImpStructure BitIdx} (hf : FintypeDecidableEqFintype11 I E f) {s : ImpImp4 BitIdx ρ κ} {s' : ImpImp4 BitIdx ρ' κ'} (hs : s.AndAnd (Local2 I E))
    (hs' : s'.AndAnd (Local2 I E)) (h : Eq2 s s') : f s = f s' := by
  obtain ⟨_, _, h₁⟩ := h.symm
  obtain ⟨_, _, h₂⟩ := h
  exact le_antisymm (h₂.le hf hs hs') (h₁.le hf hs' hs)

variable (I E) in
structure FintypeDecidableEqFintypeImpImpBitIdx : Type 1 where
  {ρ : Type}
  {κ : Type}
  [arg51 : Fintype ρ]
  [arg40 : DecidableEq ρ]
  [arg28 : Fintype κ]
  {s : ImpImp4 BitIdx ρ κ}
  valid : s.AndAnd (Local2 I E)

attribute [instance] FintypeDecidableEqFintypeImpImpBitIdx.arg51 FintypeDecidableEqFintypeImpImpBitIdx.arg40 FintypeDecidableEqFintypeImpImpBitIdx.arg28

instance : Setoid (FintypeDecidableEqFintypeImpImpBitIdx I E) := ⟨fun a b => Eq2 a.s b.s, fun a => Eq2.aux37 a.s, Eq2.symm, Eq2.trans⟩

variable (I E) in
def And4 : Type 1 := Quotient (inferInstance : Setoid (FintypeDecidableEqFintypeImpImpBitIdx I E))

def eqEq6 [Fintype ρ] [DecidableEq ρ] [Fintype κ] {s : ImpImp4 BitIdx ρ κ} (hs : s.AndAnd (Local2 I E)) : And4 I E :=
  Quotient.mk _ ⟨hs⟩

@[elab_as_elim]
theorem And4.indic {p : And4 I E → Prop} (a : And4 I E) (h : ∀ {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ]
    {s : ImpImp4 BitIdx ρ κ} (hs : s.AndAnd (Local2 I E)), p (eqEq6 hs)) : p a :=
  Quotient.inductionOn a fun a => h a.valid

instance : Add (And4 I E) :=
  ⟨Quotient.map₂ (fun a b => ⟨aux_andAnd a.valid b.valid⟩) fun _ _ h _ _ h' => Eq2.aux16 h h'⟩

instance : Zero (And4 I E) := ⟨eqEq6 andAnd2⟩

theorem eqEq_add_eqEq_eq [Fintype ρ] [DecidableEq ρ] [Fintype κ] [Fintype ρ'] [DecidableEq ρ'] [Fintype κ'] {s : ImpImp4 BitIdx ρ κ}
    {s' : ImpImp4 BitIdx ρ' κ'} (hs : s.AndAnd (Local2 I E)) (hs' : s'.AndAnd (Local2 I E)) :
    eqEq6 hs + eqEq6 hs' = eqEq6 (aux_andAnd hs hs') := rfl

theorem And4.add_eq_add12 (a b c : And4 I E) : a + b + c = a + (b + c) :=
  Quotient.inductionOn₃ a b c fun _ _ _ => Quotient.sound (aux397 _ _ _)

theorem And4.add_eq_add13 (a b : And4 I E) : a + b = b + a :=
  Quotient.inductionOn₂ a b fun _ _ => Quotient.sound (aux390 _ _)

theorem And4.zero_add_eq (a : And4 I E) : 0 + a = a := Quotient.inductionOn a fun _ => Quotient.sound (aux224 _)

instance : AddCommMonoid (And4 I E) where
  add_assoc := And4.add_eq_add12
  zero_add := And4.zero_add_eq
  add_zero a := (And4.add_eq_add13 a 0).trans (And4.zero_add_eq a)
  add_comm := And4.add_eq_add13
  nsmul := nsmulRec

def outTheoremFintype (f : ImpImpImpStructure BitIdx) (a : And4 I E) : ℝ := f (Quotient.out a).s

theorem outTheorem_eqEq_eq [Fintype ρ] [DecidableEq ρ] [Fintype κ] {f : ImpImpImpStructure BitIdx} (hf : FintypeDecidableEqFintype11 I E f) {s : ImpImp4 BitIdx ρ κ}
    (hs : s.AndAnd (Local2 I E)) : outTheoremFintype f (eqEq6 hs) = f s :=
  Eq2.eq hf (Quotient.out (eqEq6 hs)).valid hs (Quotient.mk_out (⟨hs⟩ : FintypeDecidableEqFintypeImpImpBitIdx I E))

def epsilonZeroEq (Δ : And4 I E → ℝ) : ImpImpImpStructure BitIdx := fun {ρ κ} s =>
  Δ (@Classical.epsilon _ ⟨0⟩ fun a => ∃ (_ : Fintype ρ) (_ : DecidableEq ρ) (_ : Fintype κ)
    (hs : s.AndAnd (Local2 I E)), a = eqEq6 hs)

theorem epsilonZero_eq_eqEq [Fintype ρ] [DecidableEq ρ] [Fintype κ] (Δ : And4 I E → ℝ) {s : ImpImp4 BitIdx ρ κ}
    (hs : s.AndAnd (Local2 I E)) : epsilonZeroEq Δ s = Δ (eqEq6 hs) := by
  obtain ⟨_, _, _, hs', h⟩ := Classical.epsilon_spec (p := fun a => ∃ (_ : Fintype ρ) (_ : DecidableEq ρ)
    (_ : Fintype κ) (hs : s.AndAnd (Local2 I E)), a = eqEq6 hs) ⟨eqEq6 hs, _, _, _, hs, rfl⟩
  exact congrArg Δ (h.trans (Quotient.sound (Eq2.aux37 s)))

end CoreLib.Networks.NSAux6
