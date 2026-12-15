import Arithmetic.ExplicitBounds.FinFintypeSub.FintypeDecidableEqStruct

section

noncomputable section
namespace ExplicitBounds2.NS393.FinFintypeSub
open Arithmetic2 MvPolynomial Arithmetic2.V Arithmetic2.V.EffectiveForm NS393.Zero4 NS393.NSAddLePow
open Fintype (card)

namespace MvPolynomialImpImpFintype

theorem field_eq_aeval_elim {γ ι : Type} (c : γ → ℚ) (x : ι → ℚ) (P : MvPolynomial (γ ⊕ ι) ℤ) :
    field3 c x P = aeval (Sum.elim c x) P := by
  rw [field3, coe_eval₂Hom, aeval_def, algebraMap_int_eq]

theorem aeval_subst_eq {γ ι : Type} (c : γ → ℚ) (x : ι → ℚ) (q : MvPolynomial (γ ⊕ ι) ℤ) :
    aeval x (NSAlgOfSize.NSAndJumpOne.subst c q) = aeval (Sum.elim c x) q := by
  induction q using MvPolynomial.induction_on with
  | C a => simp [NSAlgOfSize.NSAndJumpOne.subst]
  | add q q' hq hq' => simp only [NSAlgOfSize.NSAndJumpOne.subst, map_add] at hq hq' ⊢; rw [hq, hq']
  | mul_X q n hq =>
    simp only [NSAlgOfSize.NSAndJumpOne.subst, map_mul, aeval_X] at hq ⊢
    rw [hq]
    rcases n with j | i <;> simp

theorem pderiv_subst_eq_subst_pderiv_inr {γ ι : Type} (c : γ → ℚ) (l : ι) (q : MvPolynomial (γ ⊕ ι) ℤ) :
    pderiv l (NSAlgOfSize.NSAndJumpOne.subst c q) = NSAlgOfSize.NSAndJumpOne.subst c (pderiv (Sum.inr l)
        q) := by
  classical
  induction q using MvPolynomial.induction_on with
  | C a => simp [NSAlgOfSize.NSAndJumpOne.subst]
  | add q q' hq hq' => simp only [NSAlgOfSize.NSAndJumpOne.subst, map_add] at hq hq' ⊢; rw [hq, hq']
  | mul_X q n hq =>
    simp only [NSAlgOfSize.NSAndJumpOne.subst] at hq ⊢
    rcases n with j | i
    · simp [hq]
    · by_cases h : i = l <;> simp [hq, h]

theorem aeval_pderiv_subst_eq {γ ι : Type} (c : γ → ℚ) (x : ι → ℚ) (l : ι)
    (q : MvPolynomial (γ ⊕ ι) ℤ) :
    aeval x (pderiv l (NSAlgOfSize.NSAndJumpOne.subst c q)) = aeval (Sum.elim c x) (pderiv (Sum.inr l)
        q) := by
  rw [pderiv_subst_eq_subst_pderiv_inr, aeval_subst_eq]

theorem quotOfSize (hB : MvPolynomialLeImp) {g g' : ℕ} (h : g ≤ g') {τ : Type} {w : τ → ℚ} {y : ℚ}
    (hy : QuotOfSize g w y) : QuotOfSize g' w y := by
  obtain ⟨a, b, ha, hb, h0, hab⟩ := hy
  exact ⟨a, b, (hB τ τ g g' a a).1 h ha, (hB τ τ g g' b b).1 h hb, h0, hab⟩

theorem bounded2_zero_mvPolynomial (hB : MvPolynomialLeImp) {τ : Type} (g : ℕ) : Bounded2 g (0 : MvPolynomial τ ℤ) :=
  (hB τ τ g g 0 0).2.1

theorem bounded2_mul_pderiv2 (hB : MvPolynomialLeImp) {τ : Type} {g : ℕ} {P : MvPolynomial τ ℤ}
    (h : Bounded2 g P) (i : τ) :
    Bounded2 (2 * g) (pderiv i P) :=
  (hB τ τ g g P P).2.2.2.2.2.2.2.2.1 h i

theorem bounded2_rename2 (hB : MvPolynomialLeImp) {τ τ' : Type} {g : ℕ} {P : MvPolynomial τ ℤ}
    (h : Bounded2 g P)
    (f : τ → τ') : Bounded2 g (rename f P) :=
  (hB τ τ' g g P P).2.2.2.2.2.2.2.2.2.1 h f

theorem bounded2_one_zero_mvPolynomial (hB : MvPolynomialLeImp) {τ : Type} (g : ℕ) (p : Prop) [Decidable p] :
    Bounded2 g (if p then 1 else 0 : MvPolynomial τ ℤ) := by
  split_ifs
  · simpa using (hB τ τ g g 0 0).2.2.2.1 1 (by simpa using Nat.one_le_two_pow)
  · exact bounded2_zero_mvPolynomial hB g

variable {σ : Type} [Fintype σ] [DecidableEq σ] {r : ℕ} (𝓛 : FintypeImpFin σ r)

def eqGtElimEqGt : Matrix (σ ⊕ Fin r) (σ ⊕ Fin r) (MvPolynomial (𝓛.γ ⊕ (σ ⊕ Fin r)) ℤ) :=
  Matrix.of fun a l => Sum.elim (fun j => if l = .inl j then 1 else 0)
      (fun i => pderiv (.inr l) (𝓛.ρ i)) a

def elimEqGtEqOne (i : σ) : σ ⊕ Fin r → MvPolynomial (𝓛.γ ⊕ (σ ⊕ Fin r)) ℤ :=
  Sum.elim (fun j => if i = j then 1 else 0) 0

def eqGtElim : Matrix (σ ⊕ Fin r) (σ ⊕ Fin r) (MvPolynomial (𝓛.γ ⊕ (σ ⊕ Fin r)) ℤ) :=
  Matrix.of fun a l => Sum.elim
    (fun j => if j ∈ Finset.univ.map 𝓛.e then (if l = .inl j then 1 else 0) else
      Sum.elim (fun l' => rename (Sum.map id Sum.inl) (pderiv (.inr l') (𝓛.R j))) 0 l)
    (fun i => pderiv (.inr l) (𝓛.ρ i)) a

def elimEqGt7 (k : Fin 𝓛.s) : σ ⊕ Fin r → MvPolynomial (𝓛.γ ⊕ (σ ⊕ Fin r)) ℤ :=
  Sum.elim (fun j => if j = 𝓛.e k then 1 else 0) 0

theorem eq_zero58 {x : σ ⊕ Fin r → ℚ} {V : Matrix σ (σ ⊕ Fin r) ℚ}
    {A : Matrix (Fin 𝓛.s) (σ ⊕ Fin r) ℚ}
    (h6 : 𝓛.Pred7 x V A) (u : σ ⊕ Fin r → ℚ) (hσ : ∀ j, u (.inl j) = 0)
    (htan : ∀ i, ∑ l, aeval (Sum.elim 𝓛.c x) (pderiv (.inr l) (𝓛.ρ i)) * u l = 0) : u = 0 := by
  set J : Matrix (Fin r) (Fin r) ℚ :=
    Matrix.of fun i m => aeval (Sum.elim 𝓛.c x) (pderiv (.inr (.inr m)) (𝓛.ρ i)) with tendstoAtTop
  have h8 : J.det ≠ 0 := by
    have h := h6.aevalEqGtEq
    rw [eqGt, ← AlgHom.coe_toRingHom, RingHom.map_det] at h
    convert h using 2
    ext i m
    simp only [tendstoAtTop, RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, AlgHom.coe_toRingHom]
    rw [aeval_pderiv_subst_eq]
  have fn94 : J.mulVec (u ∘ Sum.inr) = 0 := by
    funext i
    have h := htan i
    rw [Fintype.sum_sum_type] at h
    simpa [hσ, tendstoAtTop, Matrix.mulVec, dotProduct] using h
  have h0 := Matrix.eq_zero_of_mulVec_eq_zero h8 fn94
  funext l
  rcases l with j | m
  · exact hσ j
  · exact congrFun h0 m

variable {𝓛} {x : σ ⊕ Fin r → ℚ} {V : Matrix σ (σ ⊕ Fin r) ℚ} {A : Matrix (Fin 𝓛.s) (σ ⊕ Fin r) ℚ}

omit [Fintype σ] in
theorem bounded2_mul_eqGt2 (hB : MvPolynomialLeImp) {g : ℕ} (hS : 𝓛.Pred13 g) (a l : σ ⊕ Fin r) :
    Bounded2 (2 * g) (eqGtElimEqGt 𝓛 a l) := by
  rcases a with j | i
  · simp only [eqGtElimEqGt, Matrix.of_apply, Sum.elim_inl]
    exact bounded2_one_zero_mvPolynomial hB _ _
  · exact bounded2_mul_pderiv2 hB (hS.2.2 i) (.inr l)

omit [Fintype σ] in
theorem bounded2_mul_elimEq (hB : MvPolynomialLeImp) (g : ℕ) (i : σ) (a : σ ⊕ Fin r) :
    Bounded2 (2 * g) (elimEqGtEqOne 𝓛 i a) := by
  rcases a with j | i'
  · exact bounded2_one_zero_mvPolynomial hB _ _
  · exact bounded2_zero_mvPolynomial hB _

omit [Fintype σ] in
theorem bounded2_mul_eqGt (hB : MvPolynomialLeImp) {g : ℕ} (hS : 𝓛.Pred13 g) (a l : σ ⊕ Fin r) :
    Bounded2 (2 * g) (eqGtElim 𝓛 a l) := by
  rcases a with j | i
  · by_cases hj : j ∈ Finset.univ.map 𝓛.e
    · simp only [eqGtElim, Matrix.of_apply, Sum.elim_inl, hj, ↓reduceIte]
      exact bounded2_one_zero_mvPolynomial hB _ _
    · simp only [eqGtElim, Matrix.of_apply, Sum.elim_inl, hj, ↓reduceIte]
      rcases l with l' | m
      · exact bounded2_rename2 hB (bounded2_mul_pderiv2 hB (hS.2.1 j) (.inr l')) _
      · exact bounded2_zero_mvPolynomial hB _
  · exact bounded2_mul_pderiv2 hB (hS.2.2 i) (.inr l)

omit [Fintype σ] in
theorem bounded2_mul_elimEq2 (hB : MvPolynomialLeImp) (g : ℕ) (k : Fin 𝓛.s) (a : σ ⊕ Fin r) :
    Bounded2 (2 * g) (elimEqGt7 𝓛 k a) := by
  rcases a with j | i'
  · exact bounded2_one_zero_mvPolynomial hB _ _
  · exact bounded2_zero_mvPolynomial hB _

theorem sum_aeval_elim_eqGt_mul_eq_aeval (h6 : 𝓛.Pred7 x V A) (i : σ) (a : σ ⊕ Fin r) :
    ∑ l, aeval (Sum.elim 𝓛.c x) (eqGtElimEqGt 𝓛 a l) * V i l =
        aeval (Sum.elim 𝓛.c x) (elimEqGtEqOne 𝓛 i a) := by
  rcases a with j | i'
  · simp [eqGtElimEqGt, elimEqGtEqOne, apply_ite, h6.dual i j]
  · simpa [eqGtElimEqGt, elimEqGtEqOne, field_eq_aeval_elim] using h6.tangent i i'

theorem eq_zero71 (h6 : 𝓛.Pred7 x V A) (u : σ ⊕ Fin r → ℚ)
    (hu : ∀ a, ∑ l, aeval (Sum.elim 𝓛.c x) (eqGtElimEqGt 𝓛 a l) * u l = 0) : u = 0 := by
  refine eq_zero58 𝓛 h6 u (fun j => ?_) (fun i => ?_)
  · simpa [eqGtElimEqGt, apply_ite] using hu (.inl j)
  · simpa only [eqGtElimEqGt, Matrix.of_apply, Sum.elim_inr] using hu (.inr i)

theorem sum_aeval_elim_eqGt (h6 : 𝓛.Pred7 x V A) (k : Fin 𝓛.s) (a : σ ⊕ Fin r) :
    ∑ l, aeval (Sum.elim 𝓛.c x) (eqGtElim 𝓛 a l) * A k l =
        aeval (Sum.elim 𝓛.c x) (elimEqGt7 𝓛 k a) := by
  rcases a with j | i'
  · by_cases hj : j ∈ Finset.univ.map 𝓛.e
    · obtain ⟨i, -, rfl⟩ := Finset.mem_map.1 hj
      simp [eqGtElim, elimEqGt7, apply_ite, h6.inlEqOneZero k i, 𝓛.e.injective.eq_iff, eq_comm]
    · have h8 : j ≠ 𝓛.e k := fun h => hj (h ▸ Finset.mem_map_of_mem _ (Finset.mem_univ k))
      have h := (h6.sumFieldAnd k).2 j hj
      simp only [field_eq_aeval_elim] at h
      simp only [eqGtElim, Matrix.of_apply, Sum.elim_inl, hj, ↓reduceIte]
      simp [elimEqGt7, h8, Fintype.sum_sum_type, aeval_rename, Sum.elim_comp_map, h]
  · simpa [eqGtElim, elimEqGt7, field_eq_aeval_elim] using (h6.sumFieldAnd k).1 i'

theorem eq_zero33 (h6 : 𝓛.Pred7 x V A) (u : σ ⊕ Fin r → ℚ)
    (hu : ∀ a, ∑ l, aeval (Sum.elim 𝓛.c x) (eqGtElim 𝓛 a l) * u l = 0) : u = 0 := by
  have hσ : u ∘ Sum.inl = 0 := by
    refine h6.etale.2 _ (fun l hl => ?_) (fun i hi => ?_)
    · have h := hu (.inl l)
      simp only [eqGtElim, Matrix.of_apply, Sum.elim_inl, hl, ↓reduceIte] at h
      simpa [apply_ite] using h
    · have h := hu (.inl i)
      simp only [eqGtElim, Matrix.of_apply, Sum.elim_inl, hi, ↓reduceIte, Fintype.sum_sum_type,
        Sum.elim_inr, Pi.zero_apply, map_zero, zero_mul, Finset.sum_const_zero, add_zero,
        aeval_rename, Sum.elim_comp_map] at h
      simp only [aeval_pderiv_subst_eq, Function.comp_apply]
      rw [← h]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [mul_comm]
      rfl
  exact eq_zero58 𝓛 h6 u (fun j => congrFun hσ j)
    (fun i => by simpa only [eqGtElim, Matrix.of_apply, Sum.elim_inr] using hu (.inr i))

end MvPolynomialImpImpFintype

open MvPolynomialImpImpFintype in
theorem mvPolynomial5 : MvPolynomialImpImpFintype := by
  intro hB hC σ _ _ r g 𝓛 x V A hS h6 l
  have hsize : (card (σ ⊕ Fin r) + 1) * (2 * g + card (σ ⊕ Fin r) + 1) ≤
      addOneMulAddDef (card σ + r) g := by
    rw [Fintype.card_sum, Fintype.card_fin, addOneMulAddDef]
    exact Nat.mul_le_mul le_rfl (by omega)
  refine ⟨fun i => ?_, fun k => ?_⟩
  · exact quotOfSize hB hsize (hC hB (2 * g) (σ ⊕ Fin r) _ ℚ (Sum.elim 𝓛.c x) (eqGtElimEqGt 𝓛)
      (elimEqGtEqOne 𝓛 i) (V i) (bounded2_mul_eqGt2 hB hS) (bounded2_mul_elimEq hB g i) (eq_zero71 h6)
          (sum_aeval_elim_eqGt_mul_eq_aeval h6 i) l)
  · exact quotOfSize hB hsize (hC hB (2 * g) (σ ⊕ Fin r) _ ℚ (Sum.elim 𝓛.c x) (eqGtElim 𝓛)
      (elimEqGt7 𝓛 k) (A k) (bounded2_mul_eqGt hB hS) (bounded2_mul_elimEq2 hB g k) (eq_zero33 h6)
          (sum_aeval_elim_eqGt h6 k) l)

end ExplicitBounds2.NS393.FinFintypeSub
