module

public import Arithmetic.CoreLib.Networks.LeElimFromRows

@[expose] public section

open Matrix
open scoped NNReal
noncomputable section
namespace CoreLib.Networks.NSColNeZero

structure FintypeImpMatrix2 (C R : Type) where
  v : C → ℚ
  p : Matrix R C ℚ

variable {C R : Type} [Preorder C] [Preorder R] [Fintype C] [Fintype R]

structure FintypeImpMatrix2.ColNeZero (τ τ' : FintypeImpMatrix2 C R) (f : Matrix C C ℚ) (g : Matrix R R ℚ) : Prop where
  col : ∀ c' c, f c' c ≠ 0 → c ≤ c'
  row : ∀ r' r, g r' r ≠ 0 → r ≤ r'
  out : τ'.v ᵥ* f = τ.v
  con : τ'.p * f = g * τ.p

theorem le56 {s t : Matrix C C ℚ} (hs : ∀ c' c, s c' c ≠ 0 → c ≤ c') (ht : ∀ c' c, t c' c ≠ 0 → c ≤ c')
    (c' c : C) (h : (s * t) c' c ≠ 0) : c ≤ c' := by
  obtain ⟨x, -, hx⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  exact (ht _ _ (right_ne_zero_of_mul hx)).trans (hs _ _ (left_ne_zero_of_mul hx))

omit [Fintype C] in
theorem le182 [DecidableEq C] (c' c : C) (h : (1 : Matrix C C ℚ) c' c ≠ 0) : c ≤ c' := by
  obtain rfl : c' = c := by simpa [one_apply] using h
  exact le_rfl

theorem FintypeImpMatrix2.colNe2 (τ : FintypeImpMatrix2 C R) : ∃ f g, τ.ColNeZero τ f g := by
  classical
  exact ⟨1, 1, le182, le182, vecMul_one _, by simp⟩

theorem FintypeImpMatrix2.colNe (τ τ' τ'' : FintypeImpMatrix2 C R) (h : ∃ f g, τ.ColNeZero τ' f g) (h' : ∃ f g, τ'.ColNeZero τ'' f g) :
    ∃ f g, τ.ColNeZero τ'' f g := by
  obtain ⟨f, g, h⟩ := h
  obtain ⟨f', g', h'⟩ := h'
  refine ⟨f' * f, g' * g, le56 h'.col h.col, le56 h'.row h.row, ?_, ?_⟩
  · rw [← vecMul_vecMul, h'.out, h.out]
  · rw [← Matrix.mul_assoc, h'.con, Matrix.mul_assoc, h.con, Matrix.mul_assoc]

instance : Preorder (FintypeImpMatrix2 C R) where
  le τ τ' := ∃ f g, τ.ColNeZero τ' f g
  le_refl := FintypeImpMatrix2.colNe2
  le_trans := FintypeImpMatrix2.colNe

theorem FintypeImpMatrix2.colNe_eq_gt_one (τ : FintypeImpMatrix2 C R) : ∃ f g, τ.ColNeZero ⟨fun _ => 1, 0⟩ f g := by
  classical
  refine ⟨diagonal τ.v, 0, fun c' c h => ?_, by simp, ?_, by simp⟩
  · exact (of_not_not fun e => h (diagonal_apply_ne _ e) : c' = c).ge
  · ext c
    simp [vecMul_diagonal]

instance : OrderTop (FintypeImpMatrix2 C R) where
  top := ⟨fun _ => 1, 0⟩
  le_top := FintypeImpMatrix2.colNe_eq_gt_one

variable (r : FintypeImpMatrix C R) {ι ι' κ κ' μ : Type} [Fintype ι] [Fintype ι'] [Fintype κ] [Fintype κ'] [Fintype μ]

open Classical in
def eqEq3 (τ : ι → FintypeImpMatrix2 C R) : Matrix (ι × R) (ι × C) ℚ :=
  of fun x y => if x.1 = y.1 then (τ x.1).p x.2 y.2 else 0
def eqOne3 (τ : ι → FintypeImpMatrix2 C R) (t : Matrix κ ι ℚ) : Matrix (κ × R) (ι × C) ℚ :=
  of fun x y => t x.1 y.1 * (τ y.1).v y.2
def eqEq16 (τ : ι → FintypeImpMatrix2 C R) : ℝ≥0 := r.N Prod.snd Prod.snd (eqEq3 τ)
def eq58 (τ : ι → FintypeImpMatrix2 C R) (t : Matrix κ ι ℚ) : ℝ≥0 :=
  r.N (Sum.elim Prod.snd Prod.snd) Prod.snd (fromRows (eqEq3 τ) (eqOne3 τ t))

theorem eqEq_le (τ : ι → FintypeImpMatrix2 C R) (t : Matrix κ ι ℚ) : eqEq16 r τ ≤ eq58 r τ t := le_elim_fromRows r _ _ _ _ _

theorem zero_matrix_le_eqEq (τ : ι → FintypeImpMatrix2 C R) : eq58 r τ (0 : Matrix κ ι ℚ) ≤ eqEq16 r τ := by
  classical
  refine le_add14 r (fromRows 1 0) 1 ?_ ?_ ?_
  · rintro (k | k) l h
    · obtain rfl : k = l := by simpa [one_apply] using h
      exact le_rfl
    · simp at h
  · intro i j h
    obtain rfl : i = j := by simpa [one_apply] using h
    exact le_rfl
  · rw [Matrix.mul_one, fromRows_mul, Matrix.one_mul, Matrix.zero_mul]
    ext (k | k) l <;> simp [eqOne3]

theorem mul_le10 (τ : ι → FintypeImpMatrix2 C R) (s : Matrix μ κ ℚ) (t : Matrix κ ι ℚ) : eq58 r τ (s * t) ≤ eq58 r τ t := by
  classical
  refine le_add14 r (fromBlocks 1 0 0 (of fun x y => if x.2 = y.2 then s x.1 y.1 else 0)) 1 ?_ ?_ ?_
  · rintro (k | k) (l | l) h
    · obtain rfl : k = l := by simpa [one_apply] using h
      exact le_rfl
    · simp at h
    · simp at h
    · exact (of_not_not fun e => h (by simp [e]) : k.2 = l.2).ge
  · intro i j h
    obtain rfl : i = j := by simpa [one_apply] using h
    exact le_rfl
  · rw [Matrix.mul_one, fromBlocks_mul_fromRows, Matrix.one_mul, Matrix.zero_mul, Matrix.zero_mul, add_zero,
      zero_add]
    congr 1
    ext k l
    simp [eqOne3, mul_apply, Fintype.sum_prod_type, Finset.sum_mul, mul_assoc]

theorem mul_add_eqEq_le (σ : κ → FintypeImpMatrix2 C R) (τ : ι → FintypeImpMatrix2 C R) (s : Matrix μ κ ℚ) (t : Matrix κ ι ℚ)
    (h : ∀ k i, t k i ≠ 0 → τ i ≤ σ k) : eq58 r τ (s * t) + eqEq16 r σ ≤ eqEq16 r τ + eq58 r σ s := by
  classical
  have h' : ∀ k i, ∃ f g, t k i ≠ 0 → (τ i).ColNeZero (σ k) f g := fun k i => by
    by_cases e : t k i = 0
    · exact ⟨0, 0, fun e' => absurd e e'⟩
    · obtain ⟨f, g, hfg⟩ := h k i e
      exact ⟨f, g, fun _ => hfg⟩
  choose f g hfg using h'
  have hout : eqOne3 σ s * (of fun (x : κ × C) (y : ι × C) => t x.1 y.1 * f x.1 y.1 x.2 y.2) = eqOne3 τ (s * t) := by
    ext ⟨m, b⟩ ⟨i, c⟩
    simp only [eqOne3, of_apply, mul_apply, Fintype.sum_prod_type, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    by_cases e : t k i = 0
    · simp [e]
    · rw [← (hfg k i e).out, vecMul, dotProduct, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by ring
  unfold eq58 eqEq16
  rw [← hout]
  refine fromRows_le_fromRows r _ _ _ (of fun x y => t x.1 y.1 * g x.1 y.1 x.2 y.2) ?_ ?_ ?_
  · exact fun x y e => (hfg _ _ (left_ne_zero_of_mul e)).col _ _ (right_ne_zero_of_mul e)
  · exact fun x y e => (hfg _ _ (left_ne_zero_of_mul e)).row _ _ (right_ne_zero_of_mul e)
  · ext ⟨k, b⟩ ⟨i, c⟩
    by_cases e : t k i = 0
    · simp [eqEq3, mul_apply, Fintype.sum_prod_type, e]
    · have := congrFun (congrFun (hfg k i e).con b) c
      simp only [mul_apply] at this
      simp [eqEq3, mul_apply, Fintype.sum_prod_type, mul_left_comm _ (t k i), mul_assoc,
        ← Finset.mul_sum, this]

omit [Preorder C] [Preorder R] [Fintype C] [Fintype R] [Fintype ι] [Fintype ι'] in
theorem eqEq_elim_eq_fromBlocks (τ : ι → FintypeImpMatrix2 C R) (τ' : ι' → FintypeImpMatrix2 C R) (x : (ι ⊕ ι') × R) (y : (ι ⊕ ι') × C) :
    eqEq3 (Sum.elim τ τ') x y =
      fromBlocks (eqEq3 τ) 0 0 (eqEq3 τ') (Equiv.sumProdDistrib _ _ _ x) (Equiv.sumProdDistrib _ _ _ y) := by
  obtain ⟨k | k, b⟩ := x <;> obtain ⟨i | i, c⟩ := y
  · by_cases h : k = i <;> simp [eqEq3, h]
  · simp [eqEq3]
  · simp [eqEq3]
  · by_cases h : k = i <;> simp [eqEq3, h]

theorem eqEq_elim_eq_eqEq (τ : ι → FintypeImpMatrix2 C R) (τ' : ι' → FintypeImpMatrix2 C R) : eqEq16 r (Sum.elim τ τ') = eqEq16 r τ + eqEq16 r τ' := by
  refine Eq.trans ?_ (r.block _ _ _ _ _ _ 0).1
  refine eq342 r (Equiv.sumProdDistrib _ _ _) (Equiv.sumProdDistrib _ _ _) ?_ ?_ ?_
  · rintro ⟨k | k, b⟩ <;> rfl
  · rintro ⟨k | k, b⟩ <;> rfl
  · exact eqEq_elim_eq_fromBlocks τ τ'

theorem elim_fromBlocks_zero_eq (τ : ι → FintypeImpMatrix2 C R) (τ' : ι' → FintypeImpMatrix2 C R) (t : Matrix κ ι ℚ) (t' : Matrix κ' ι' ℚ)
    (w : Matrix κ ι' ℚ) : eq58 r (Sum.elim τ τ') (fromBlocks t w 0 t') =
      r.N (Sum.elim (Sum.elim Prod.snd Prod.snd) (Sum.elim Prod.snd Prod.snd)) (Sum.elim Prod.snd Prod.snd)
        (fromBlocks (fromRows (eqEq3 τ) (eqOne3 τ t)) (fromRows 0 (eqOne3 τ' w)) 0 (fromRows (eqEq3 τ') (eqOne3 τ' t'))) := by
  refine eq342 r (((Equiv.sumProdDistrib _ _ _).sumCongr (Equiv.sumProdDistrib _ _ _)).trans
    (Equiv.sumSumSumComm _ _ _ _)) (Equiv.sumProdDistrib _ _ _) ?_ ?_ ?_
  · rintro (⟨k | k, b⟩ | ⟨k | k, b⟩) <;> rfl
  · rintro ⟨k | k, b⟩ <;> rfl
  · rintro (⟨k | k, b⟩ | ⟨k | k, b⟩) ⟨i | i, c⟩ <;> simp [eqEq_elim_eq_fromBlocks, eqOne3]

theorem elim_fromBlocks_zero_eq2 (τ : ι → FintypeImpMatrix2 C R) (τ' : ι' → FintypeImpMatrix2 C R) (t : Matrix κ ι ℚ) (t' : Matrix κ' ι' ℚ)
    (w : Matrix κ ι' ℚ) : eq58 r (Sum.elim τ τ') (fromBlocks t 0 0 t') = eq58 r τ t + eq58 r τ' t' ∧
      eq58 r τ t + eq58 r τ' t' ≤ eq58 r (Sum.elim τ τ') (fromBlocks t w 0 t') := by
  have h0 : (fromRows 0 (eqOne3 τ' (0 : Matrix κ ι' ℚ)) : Matrix (ι × R ⊕ κ × R) (ι' × C) ℚ) = 0 := by
    ext (k | k) l <;> simp [eqOne3]
  rw [elim_fromBlocks_zero_eq, elim_fromBlocks_zero_eq, h0]
  exact r.block _ _ _ _ _ _ _

def fn115 (τ : ι → FintypeImpMatrix2 C R) (t : Matrix κ ι ℚ) : ℝ≥0 := eq58 r τ t - eqEq16 r τ

theorem eq_sub_eqEq (τ : ι → FintypeImpMatrix2 C R) (t : Matrix κ ι ℚ) : (fn115 r τ t : ℝ) = eq58 r τ t - eqEq16 r τ :=
  NNReal.coe_sub (eqEq_le r τ t)

theorem zero_matrix_eq_zero2 (τ : ι → FintypeImpMatrix2 C R) : fn115 r τ (0 : Matrix κ ι ℚ) = 0 := tsub_eq_zero_of_le (zero_matrix_le_eqEq r τ)

theorem mul14 (σ : κ → FintypeImpMatrix2 C R) (τ : ι → FintypeImpMatrix2 C R) (s : Matrix μ κ ℚ) (t : Matrix κ ι ℚ)
    (h : ∀ k i, t k i ≠ 0 → τ i ≤ σ k) : fn115 r τ (s * t) ≤ fn115 r σ s ∧ fn115 r τ (s * t) ≤ fn115 r τ t := by
  refine ⟨?_, tsub_le_tsub_right (mul_le10 r τ s t) _⟩
  have := NNReal.coe_le_coe.2 (mul_add_eqEq_le r σ τ s t h)
  rw [← NNReal.coe_le_coe, eq_sub_eqEq, eq_sub_eqEq]
  push_cast at this
  linarith

theorem elim_fromBlocks_zero_eq_add_and_add (τ : ι → FintypeImpMatrix2 C R) (τ' : ι' → FintypeImpMatrix2 C R) (t : Matrix κ ι ℚ) (t' : Matrix κ' ι' ℚ)
    (w : Matrix κ ι' ℚ) : fn115 r (Sum.elim τ τ') (fromBlocks t 0 0 t') = fn115 r τ t + fn115 r τ' t' ∧
      fn115 r τ t + fn115 r τ' t' ≤ fn115 r (Sum.elim τ τ') (fromBlocks t w 0 t') := by
  obtain ⟨h₁, h₂⟩ := elim_fromBlocks_zero_eq2 r τ τ' t t' w
  have h₃ := NNReal.coe_le_coe.2 h₂
  rw [← NNReal.coe_inj, ← NNReal.coe_le_coe]
  simp only [NNReal.coe_add, eq_sub_eqEq, eqEq_elim_eq_eqEq, h₁] at h₃ ⊢
  constructor <;> linarith

def eq56 : FintypeImpMatrixImpGe ℚ (FintypeImpMatrix2 C R) where
  rk _ τ t := fn115 r τ t
  fintypeImpZero _ τ := zero_matrix_eq_zero2 r τ
  fintypeImp2 _ σ τ s t _ h := mul14 r σ τ s t h
  fintypeImp _ _ τ τ' t t' w _ _ _ := elim_fromBlocks_zero_eq_add_and_add r τ τ' t t' w

end CoreLib.Networks.NSColNeZero
