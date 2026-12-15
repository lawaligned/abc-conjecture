module

public import Arithmetic.CoreLib.Networks.EpsilonZeroEq
public import Arithmetic.CoreLib.Networks.Lemmas12
public import Arithmetic.CoreLib.Networks.Local2Add

@[expose] public section

open Finset
noncomputable section
namespace CoreLib.Networks.NSAux6

variable {ρ κ ρ' κ' : Type} {I : Finset BitIdx} {E : Finset ℝ} {q J : ImpImpImpStructure BitIdx} {ℓ : ℕ}

section rel
variable [Fintype ρ] [DecidableEq ρ] [Fintype κ] [Fintype ρ'] [DecidableEq ρ'] [Fintype κ'] {s : ImpImp4 BitIdx ρ κ}
  {s' : ImpImp4 BitIdx ρ' κ'}

theorem addLe_outTheorem_eqEq (hq : FintypeDecidableEqFintype11 I E q) (hs : s.AndAnd (Local2 I E)) (hs' : s'.AndAnd (Local2 I E)) {c : ℝ}
    (h : ∀ {ρ₁ κ₁ : Type} [Fintype ρ₁] [DecidableEq ρ₁] [Fintype κ₁] (t : ImpImp4 BitIdx ρ₁ κ₁), t.AndAnd (Local2 I E) →
      q (s.aux16 t) ≤ q (s'.aux16 t) + c) : AddLeAdd (outTheoremFintype q) (eqEq6 hs) (eqEq6 hs') c := fun u =>
  u.indic fun ht => by
    rw [eqEq_add_eqEq_eq, eqEq_add_eqEq_eq, outTheorem_eqEq_eq hq, outTheorem_eqEq_eq hq]
    exact h _ ht

theorem of_exists8 (hs : s.AndAnd (Local2 I E)) : ∃ (x : ρ → VarPath BitIdx) (β : ρ → ℝ) (hx : ∀ j, Local2 I E (x j)),
    ∀ q : ImpImpImpStructure BitIdx, FintypeDecidableEqFintype11 I E q → AddLeAdd (outTheoremFintype q) (eqEq6 (andAnd hx β)) (eqEq6 hs) 0 := by
  choose g hg using hs.2
  refine ⟨fun j => s.x (g j), fun j => s.β (g j), fun j => hs.1 _, fun q hq => addLe_outTheorem_eqEq hq _ _ fun t ht => ?_⟩
  have h : Eq8 (ImpImp4.fn264 (fun j => s.x (g j)) fun j => s.β (g j)) s id g :=
    ⟨fun j i => (Matrix.one_apply (α := ℤ)).trans (hg i j).symm, fun _ => rfl, fun _ => rfl⟩
  rw [add_zero]
  exact Eq8.le hq (aux_andAnd (andAnd (fun j => hs.1 _) _) ht) (aux_andAnd hs ht)
    (e := (Equiv.refl ρ).sumCongr (.refl _)) (h.aux16 (Eq8.aux37 t))

theorem aux254 (hq : FintypeDecidableEqFintype11 I E q) (hs : s.AndAnd (Local2 I E)) (hs' : s'.AndAnd (Local2 I E)) {p : Matrix ρ' ρ ℤ}
    {p' : Matrix ρ ρ' ℤ} {m : Matrix κ κ' ℤ} (h₁ : p * p' = 1) (h₂ : p' * p = 1) (fn94 : s'.v = p * s.v * m)
    (hm : ∀ i i', m i i' ≠ 0 → s.x i = s'.x i' ∧ s'.β i' ≤ s.β i) : AddLeAdd (outTheoremFintype q) (eqEq6 hs') (eqEq6 hs) 0 := by
  classical
  refine addLe_outTheorem_eqEq hq _ _ fun t ht => ?_
  rw [add_zero]
  refine hq (s.aux16 t) (s'.aux16 t) (Matrix.fromBlocks p 0 0 1) (Matrix.fromBlocks p' 0 0 1) (Matrix.fromBlocks m 0 0 1)
    (aux_andAnd hs ht) (aux_andAnd hs' ht) ?_ ?_ ?_ ?_
  · simp [Matrix.fromBlocks_multiply, h₁]
  · simp [Matrix.fromBlocks_multiply, h₂]
  · simp [ImpImp4.aux16, ImpImp4.fn246, Matrix.fromBlocks_multiply, fn94]
  · rintro (i | i) (i' | i') hi
    · exact hm i i' hi
    · exact absurd rfl hi
    · exact absurd rfl hi
    · obtain rfl : i = i' := by
        by_contra h6
        exact hi (Matrix.one_apply_ne h6)
      exact ⟨rfl, le_rfl⟩

theorem addLe_outTheorem_eqEq_auxAnd (hq : FintypeDecidableEqFintype11 I E q) (f3 : FintypeDecidableEqFintype12 I E q) (hs : s.AndAnd (Local2 I E)) (hs' : s'.AndAnd (Local2 I E))
    {u : Matrix ρ κ' ℤ} (hu : (s.fn246 u s').AndAnd (Local2 I E)) :
    AddLeAdd (outTheoremFintype q) (eqEq6 (aux_andAnd hs hs')) (eqEq6 hu) 0 := by
  refine addLe_outTheorem_eqEq hq _ _ fun {ρ₁ κ₁} _ _ _ t ht => ?_
  have hiso : Eq8 ((s.fn246 u s').aux16 t) (s.fn246 (Matrix.fromCols u 0) (s'.aux16 t)) (Equiv.sumAssoc _ _ _)
      (Equiv.sumAssoc _ _ _) :=
    ⟨by rintro ((j | j) | j) ((i | i) | i) <;> rfl, by rintro ((i | i) | i) <;> rfl,
      by rintro ((i | i) | i) <;> rfl⟩
  have fn94 : (s.fn246 (Matrix.fromCols u 0) (s'.aux16 t)).AndAnd (Local2 I E) := by
    refine ⟨(aux_andAnd hs (aux_andAnd hs' ht)).1, fun j => ?_⟩
    obtain ⟨i, hi⟩ := (aux_andAnd hu ht).2 ((Equiv.sumAssoc _ _ _).symm j)
    refine ⟨Equiv.sumAssoc _ _ _ i, fun j' => ?_⟩
    obtain ⟨j', rfl⟩ := (Equiv.sumAssoc ρ ρ' ρ₁).surjective j'
    rw [← hiso.v, hi]
    simp only [Equiv.eq_symm_apply]
  rw [add_zero, (aux397 s s' t).eq hq (aux_andAnd (aux_andAnd hs hs') ht) (aux_andAnd hs (aux_andAnd hs' ht)),
    Eq2.eq hq (aux_andAnd hu ht) fn94 ⟨_, _, hiso⟩]
  exact f3 _ _ _ hs (aux_andAnd hs' ht) fn94

theorem eqEq_one_aux_eq [DecidableEq κ] (hprime : FintypeDecidableEqFintypeDecidableEqImpImp I E q ℓ) (hs : s.AndAnd (Local2 I E))
    (hs' : s'.AndAnd (Local2 I E)) {i : κ} (hi : (s.eqEqEq2 i ℓ 1).AndAnd (Local2 I E)) :
    q ((s.eqEqEq2 i ℓ 1).aux16 s') = q (s.aux16 s') := by
  classical
  have e : (s.eqEqEq2 i ℓ 1).aux16 s' = (s.aux16 s').eqEqEq2 (.inl i) ℓ 1 := by
    simp only [ImpImp4.aux16, ImpImp4.fn246, ImpImp4.eqEqEq2]
    congr 1
    · ext (j | j) (i' | i') <;> simp <;> rfl
    · ext (i' | i') <;> simp
  rw [e]
  exact hprime _ _ (aux_andAnd hs hs') (e ▸ aux_andAnd hi hs')

end rel

variable {Δ : And4 I E →+ ℝ} (hΔ : ∀ a b c, AddLeAdd (outTheoremFintype q) a b c → Δ a ≤ Δ b + c)

theorem fintypeDecidable_epsilonZero (Δ : And4 I E →+ ℝ) : FintypeDecidableEqFintype18 I E (epsilonZeroEq Δ) := fun s s' hs hs' => by
  beta_reduce
  rw [epsilonZero_eq_eqEq _ (aux_andAnd hs hs'), epsilonZero_eq_eqEq _ hs, epsilonZero_eq_eqEq _ hs', ← eqEq_add_eqEq_eq, map_add]

include hΔ

theorem epsilonZero_eq_epsilonZero_add (hq : FintypeDecidableEqFintype11 I E q) [Fintype ρ] [DecidableEq ρ] [Fintype κ] {s₁ s₂ : ImpImp4 BitIdx ρ κ}
    (h₁ : s₁.AndAnd (Local2 I E)) (h₂ : s₂.AndAnd (Local2 I E)) {c : ℝ}
    (h : ∀ {ρ₁ κ₁ : Type} [Fintype ρ₁] [DecidableEq ρ₁] [Fintype κ₁] (t : ImpImp4 BitIdx ρ₁ κ₁), t.AndAnd (Local2 I E) →
      q (s₁.aux16 t) = q (s₂.aux16 t) + c) : epsilonZeroEq Δ s₁ = epsilonZeroEq Δ s₂ + c := by
  have h₃ := hΔ _ _ _ (addLe_outTheorem_eqEq hq h₁ h₂ fun t ht => (h t ht).le)
  have h₄ := hΔ _ _ (-c) (addLe_outTheorem_eqEq hq h₂ h₁ fun t ht => by linarith [h t ht])
  rw [epsilonZero_eq_eqEq _ h₁, epsilonZero_eq_eqEq _ h₂]
  linarith

theorem epsilonZero_aux_eq_epsilonZero (hq : FintypeDecidableEqFintype11 I E q) [Fintype ρ] [DecidableEq ρ] [Fintype κ] [Fintype ρ'] [DecidableEq ρ']
    [Fintype κ'] {s₁ s₂ : ImpImp4 BitIdx ρ κ} {s' : ImpImp4 BitIdx ρ' κ'} (h₁ : s₁.AndAnd (Local2 I E)) (h₂ : s₂.AndAnd (Local2 I E))
    (hs' : s'.AndAnd (Local2 I E)) {c : ℝ}
    (h : ∀ {ρ₁ κ₁ : Type} [Fintype ρ₁] [DecidableEq ρ₁] [Fintype κ₁] (t : ImpImp4 BitIdx ρ₁ κ₁), t.AndAnd (Local2 I E) →
      q (s₁.aux16 t) = q (s₂.aux16 t) + c) : epsilonZeroEq Δ (s₁.aux16 s') = epsilonZeroEq Δ (s₂.aux16 s') + c := by
  have e₁ : epsilonZeroEq Δ (s₁.aux16 s') = epsilonZeroEq Δ s₁ + epsilonZeroEq Δ s' := fintypeDecidable_epsilonZero Δ _ _ h₁ hs'
  have e₂ : epsilonZeroEq Δ (s₂.aux16 s') = epsilonZeroEq Δ s₂ + epsilonZeroEq Δ s' := fintypeDecidable_epsilonZero Δ _ _ h₂ hs'
  rw [e₁, e₂, epsilonZero_eq_epsilonZero_add hΔ hq h₁ h₂ h, add_right_comm]

theorem epsilonZero_le (hq : FintypeDecidableEqFintype11 I E q) (hsub : FintypeDecidableEqFintype19 I E q) [Fintype ρ] [DecidableEq ρ] [Fintype κ]
    {s : ImpImp4 BitIdx ρ κ} (hs : s.AndAnd (Local2 I E)) : epsilonZeroEq Δ s ≤ q s := by
  have h : AddLeAdd (outTheoremFintype q) (eqEq6 hs) 0 (q s) := fun u => u.indic fun ht => by
    rw [zero_add, eqEq_add_eqEq_eq, outTheorem_eqEq_eq hq, outTheorem_eqEq_eq hq, add_comm]
    exact hsub _ _ hs ht
  rw [epsilonZero_eq_eqEq _ hs]
  simpa using hΔ _ _ _ h

theorem monoPrime_epsilonZero (hq : MonoPrimeMove I E q J ℓ) (hsub : FintypeDecidableEqFintype19 I E q) : MonoPrimeMove I E (epsilonZeroEq Δ) J ℓ where
  mono s s' p p' m hs hs' h₁ h₂ fn94 hm := by
    beta_reduce
    rw [epsilonZero_eq_eqEq _ hs, epsilonZero_eq_eqEq _ hs']
    simpa using hΔ _ _ _ (aux254 hq.mono hs hs' h₁ h₂ fn94 hm)
  fn103 s u s' hs hs' hu := by
    beta_reduce
    rw [epsilonZero_eq_eqEq _ (aux_andAnd hs hs'), epsilonZero_eq_eqEq _ hu]
    simpa using hΔ _ _ _ (addLe_outTheorem_eqEq_auxAnd hq.mono hq.fn103 hs hs' hu)
  prime s i hs hi := by
    simpa using epsilonZero_eq_epsilonZero_add hΔ hq.mono hi hs (c := 0) fun t ht => by rw [eqEq_one_aux_eq hq.prime hs ht hi, add_zero]
  move s s' g hs hs' hg := by
    have fn94 : (s.eqGtDefDefRescaleImpImp (VarPath.move g)).AndAnd (Local2 I E) := ⟨fun i => local2_move (hs.1 i) hg, hs.2⟩
    simpa using epsilonZero_aux_eq_epsilonZero hΔ hq.mono fn94 hs hs' (c := 0) fun t ht =>
      (hq.move s t g hs ht hg).trans (add_zero _).symm
  context s s' I₁ I₂ x' hs hs' hon hx hx' hd h₁ h₂ := by
    have fn94 : (s.eqGtDefDefRescaleImpImp fun x => x.add x').AndAnd (Local2 I E) := ⟨fun i => local2_add (hs.1 i) hx, hs.2⟩
    simpa using epsilonZero_aux_eq_epsilonZero hΔ hq.mono fn94 hs hs' (c := 0) fun t ht =>
      (hq.context s t I₁ I₂ x' hs ht hon hx hx' hd h₁ h₂).trans (add_zero _).symm
  raise s s' c hs hs' :=
    epsilonZero_aux_eq_epsilonZero hΔ hq.mono (s₁ := s.defRescaleByImpImp fun i => s.β i + c) hs hs hs' fun t ht => hq.raise s t c hs ht
  le s hs := (epsilonZero_le hΔ hq.mono hsub hs).trans (hq.le s hs)

end CoreLib.Networks.NSAux6
