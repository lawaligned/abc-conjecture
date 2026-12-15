module

public import Arithmetic.CoreLib.SubUnitFintype.ShiftSubOne

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace CoreLib.NSPred12
variable {T : Type} [Preorder T] (τ : ImpMonotoneLe T) {ρ κ κ' : Type} [Fintype ρ] [Fintype κ] [Fintype κ']

theorem zero_matrix_le_zero (φ : ℝ) (l : κ → T) : τ.r φ (0 : Matrix ρ κ ℤ) l ≤ 0 := by
  have h := τ.aux60 φ (0 : Matrix ρ Empty ℤ) Empty.elim (0 : Matrix Empty κ ℤ) l fun i => i.elim
  rwa [τ.eq_zero2 (κ := Empty), Matrix.zero_mul] at h

theorem zero_le43 (φ : ℝ) (v : Matrix ρ κ ℤ) (l : κ → T) : 0 ≤ τ.r φ v l := by
  have h := τ.aux60 φ v l (0 : Matrix κ Empty ℤ) Empty.elim fun _ i => i.elim
  rwa [τ.eq_zero2] at h

theorem submatrix_le (φ : ℝ) (v : Matrix ρ κ ℤ) {l : κ → T} {l' : κ' → T} (f : κ' → κ) (h : ∀ i, l' i ≤ l (f i)) :
    τ.r φ (v.submatrix id f) l' ≤ τ.r φ v l := by
  classical
  have e : v * (Matrix.of fun i i' => if i = f i' then (1 : ℤ) else 0) = v.submatrix id f := by
    ext j i'
    simp [Matrix.mul_apply]
  rw [← e]
  refine τ.aux60 φ v l _ l' fun i i' hq => ?_
  obtain rfl : i = f i' := by simpa using hq
  exact h i'

theorem submatrix_comp_eq (φ : ℝ) (v : Matrix ρ κ ℤ) (l : κ → T) {f : κ' → κ} (hf : Function.Surjective f) :
    τ.r φ (v.submatrix id f) (l ∘ f) = τ.r φ v l := by
  refine le_antisymm (submatrix_le τ φ v f fun _ => le_rfl) ?_
  obtain ⟨g, hg⟩ := hf.hasRightInverse
  have h := submatrix_le τ φ (v.submatrix id f) (l := l ∘ f) (l' := l) g fun i => (congrArg l (hg i)).ge
  rwa [Matrix.submatrix_submatrix, hg.comp_eq_id, Function.id_comp, Matrix.submatrix_id_id] at h

def Pred2 (𝓛 : Finset T) (s : WithTop T) : Prop := ∃ m : 𝓛, s ≤ (m.1 : WithTop T)

open Classical in
def predUntopDOne (𝓛 : Finset T) (s : WithTop T) (m : 𝓛) : T := if Pred2 𝓛 s then s.untopD m.1 else m.1

variable {𝓛 : Finset T}

theorem predUntop_eq {l : T} (h : Pred2 𝓛 l) (m : 𝓛) : predUntopDOne 𝓛 l m = l := by
  rw [predUntopDOne, ite_eq_left h, WithTop.untopD_coe]

theorem predUntop_eq_one {s : WithTop T} (h : ¬ Pred2 𝓛 s) (m : 𝓛) : predUntopDOne 𝓛 s m = m.1 := ite_eq_right h

theorem Pred2.eq173 {s : WithTop T} (h : Pred2 𝓛 s) : ∃ l : T, s = l := by
  obtain ⟨m, hm⟩ := h
  obtain ⟨l, rfl, -⟩ := WithTop.le_coe_iff.1 hm
  exact ⟨l, rfl⟩

theorem predUntop_le_predUntop {s s' : WithTop T} (h : s ≤ s') (m : 𝓛) : ∃ m', predUntopDOne 𝓛 s m ≤ predUntopDOne 𝓛 s' m' := by
  by_cases h' : Pred2 𝓛 s'
  · have hs : Pred2 𝓛 s := h'.imp fun _ => h.trans
    obtain ⟨l, rfl⟩ := hs.eq173
    obtain ⟨l', rfl⟩ := h'.eq173
    exact ⟨m, by rw [predUntop_eq hs, predUntop_eq h']; exact WithTop.coe_le_coe.1 h⟩
  by_cases hs : Pred2 𝓛 s
  · obtain ⟨l, rfl⟩ := hs.eq173
    obtain ⟨m', hm'⟩ := id hs
    exact ⟨m', by rw [predUntop_eq hs, predUntop_eq_one h']; exact WithTop.coe_le_coe.1 hm'⟩
  · exact ⟨m, by rw [predUntop_eq_one hs, predUntop_eq_one h']⟩

def fn69 (𝓛 : Finset T) (φ : ℝ) (a : κ → WithTop T) (t : Matrix ρ κ ℤ) : ℝ :=
  τ.r φ (t.submatrix id (Prod.fst : κ × 𝓛 → κ)) fun p => predUntopDOne 𝓛 (a p.1) p.2

variable (𝓛) (φ : ℝ)

theorem zero_le56 (a : κ → WithTop T) (t : Matrix ρ κ ℤ) : 0 ≤ fn69 τ 𝓛 φ a t := zero_le43 τ φ _ _

theorem zero_matrix_eq_zero (a : κ → WithTop T) : fn69 τ 𝓛 φ a (0 : Matrix ρ κ ℤ) = 0 :=
  le_antisymm (zero_matrix_le_zero τ φ _) (zero_le56 τ 𝓛 φ a 0)

theorem mul_le13 {μ : Type} [Fintype μ] (a : κ → WithTop T) (s : Matrix μ ρ ℤ) (t : Matrix ρ κ ℤ) :
    fn69 τ 𝓛 φ a (s * t) ≤ fn69 τ 𝓛 φ a t :=
  τ.aux59 φ s (t.submatrix id (Prod.fst : κ × 𝓛 → κ)) _

theorem mul_le12 (b : κ → WithTop T) (a : κ' → WithTop T) (s : Matrix ρ κ ℤ) (t : Matrix κ κ' ℤ)
    (h : ∀ k i, t k i ≠ 0 → a i ≤ b k) : fn69 τ 𝓛 φ a (s * t) ≤ fn69 τ 𝓛 φ b s := by
  classical
  have dom : ∀ k i (m : 𝓛), ∃ m', t k i ≠ 0 → predUntopDOne 𝓛 (a i) m ≤ predUntopDOne 𝓛 (b k) m' := fun k i m => by
    by_cases ht : t k i = 0
    · exact ⟨m, fun h' => absurd ht h'⟩
    · exact (predUntop_le_predUntop (h k i ht) m).imp fun _ h' _ => h'
  choose σ hσ using dom
  let q : Matrix (κ × 𝓛) (κ' × 𝓛) ℤ := Matrix.of fun p p' => if p.2 = σ p.1 p'.1 p'.2 then t p.1 p'.1 else 0
  have e : s.submatrix id (Prod.fst : κ × 𝓛 → κ) * q = (s * t).submatrix id Prod.fst := by
    ext j p'
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    simp [q, Matrix.mul_apply]
  rw [fn69, ← e]
  refine τ.aux60 φ _ _ q _ fun p p' hq => ?_
  obtain ⟨h₁, h₂⟩ : p.2 = σ p.1 p'.1 p'.2 ∧ t p.1 p'.1 ≠ 0 := by simpa [q] using hq
  rw [h₁]
  exact hσ _ _ _ h₂

theorem elim_fromBlocks_zero_eq_fromBlocks_submatrix {ρ' : Type} [Fintype ρ'] (a : κ → WithTop T) (a' : κ' → WithTop T) (t : Matrix ρ κ ℤ)
    (w : Matrix ρ κ' ℤ) (t' : Matrix ρ' κ' ℤ) :
    fn69 τ 𝓛 φ (Sum.elim a a') (Matrix.fromBlocks t w 0 t') =
      τ.r φ (Matrix.fromBlocks (t.submatrix id (Prod.fst : κ × 𝓛 → κ)) (w.submatrix id (Prod.fst : κ' × 𝓛 → κ')) 0
        (t'.submatrix id Prod.fst))
        (Sum.elim (fun p => predUntopDOne 𝓛 (a p.1) p.2) fun p => predUntopDOne 𝓛 (a' p.1) p.2) := by
  rw [fn69, ← submatrix_comp_eq τ φ _ _ (Equiv.sumProdDistrib κ κ' 𝓛).symm.surjective]
  congr 1
  · ext (j | j) (p | p) <;> rfl
  · ext (p | p) <;> rfl

def eqZeroTrans : FintypeImpMatrixImpGe ℤ (WithTop T) where
  rk _ a t := ⟨fn69 τ 𝓛 φ a t, zero_le56 τ 𝓛 φ a t⟩
  fintypeImpZero _ a := NNReal.eq (zero_matrix_eq_zero τ 𝓛 φ a)
  fintypeImp2 _ b a s t _ h := ⟨mul_le12 τ 𝓛 φ b a s t h, mul_le13 τ 𝓛 φ a s t⟩
  fintypeImp _ _ a a' t t' w _ _ _ :=
    ⟨NNReal.eq ((elim_fromBlocks_zero_eq_fromBlocks_submatrix τ 𝓛 φ a a' t 0 t').trans (τ.aux62 φ _ _ _ _)),
      (τ.aux61 φ _ _ _ _ _).trans (elim_fromBlocks_zero_eq_fromBlocks_submatrix τ 𝓛 φ a a' t w t').ge⟩

theorem eq_gt_eq2 (h6 : 𝓛.Nonempty) {l : κ → T} (hl : ∀ i, Pred2 𝓛 (l i)) (v : Matrix ρ κ ℤ) :
    fn69 τ 𝓛 φ (fun i => l i) v = τ.r φ v l := by
  have : Nonempty 𝓛 := h6.coe_sort
  rw [fn69, ← submatrix_comp_eq τ φ v l (Prod.fst_surjective (β := 𝓛))]
  exact congrArg _ (funext fun p => predUntop_eq (hl p.1) p.2)

end CoreLib.NSPred12
