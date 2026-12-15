import Arithmetic.ExplicitBounds.AbcSetup.CoeffZeroPowMemRelSpanAddOne
import Arithmetic.ExplicitBounds.NSDominates.OptionFinAbbrevEqOption
import Arithmetic.ExplicitBounds.NSDominates.IterateFrobeniusCompConstantCoeff
import Arithmetic.CoreLib.JetTheory.EqAndMemSupport
import Arithmetic.ExplicitBounds.NSEq.AbsOneNone

noncomputable section
namespace ExplicitBounds2.NSAddCardAdd.NSEqGtInl

open CoreLib CoreLib.JetTheory.Jet MvPolynomial
open ExplicitBounds2.NSDominates.FieldCharImpAlgOfSize (FinBoolDef absInlEq iterateFrobeniusCompConstantCoeff iterateFrobenius_eq_coeff_zero_pow iterateFrobenius_alg_eq_gt)

def eval₂MapEq (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (n : ℕ) {α β σ μ : Type} {d : ℕ}
    (den : Fin d → MvPolynomial α (WittVector p K))
    (num : Fin d → β → MvPolynomial α (WittVector p K)) (e : σ → α) (u : α) (a E : ℕ)
    (mon : μ → σ →₀ ℕ) :
    WittPt p ((β ⊕ Bool ⊕ μ × μ) × Fin d) (Alg K fun _ : FinBoolDef α β μ × Fin d => n) :=
  fun q => eval₂ (WittVector.map C)
    (fun l => genPt p (fun _ : FinBoolDef α β μ × Fin d => n) K (l, q.2))
    (absInlEq (den q.2) (num q.2) e u a E mon q.1)

def inlTheoremFin {α β μ : Type} {d : ℕ} (i : Fin d) : α ⊕ β → FinBoolDef α β μ × Fin d :=
  fun l => (.inl l, i)

theorem injective_inlTheorem_eq {α β μ : Type} {d : ℕ} (i : Fin d) :
    Function.Injective (inlTheoremFin (μ := μ) (α := α) (β := β) i) :=
  fun _ _ h => Sum.inl_injective (Prod.mk.inj h).1

section relations
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p] {α β σ μ : Type} {d : ℕ}
  (den : Fin d → MvPolynomial α (WittVector p K))
  (num : Fin d → β → MvPolynomial α (WittVector p K)) (e : σ → α) (u : α) (a E : ℕ)
  (mon : μ → σ →₀ ℕ)

theorem inclOf_finBool_fin_eq (m k : ℕ) (hk : 1 ≤ k) (q : (β ⊕ Bool ⊕ μ × μ) × Fin d) :
    inclOf p (fun _ : FinBoolDef α β μ × Fin d => m + 1) K
            (rename (fun l => (l, q.2))
                (map (iterateFrobeniusCompConstantCoeff K m) (absInlEq (den q.2) (num q.2) e u a E mon q.1))) ∈
      Arithmetic2.relSpan p K (m + 1) k (eval₂MapEq p K (m + 1) den num e u a E mon) := by
  have he : (eval₂MapEq p K (m + 1) den num e u a E mon q).coeff 0 ^ p ^ m =
      inclOf p (fun _ : FinBoolDef α β μ × Fin d => m + 1) K
        (rename (fun l => (l, q.2))
            (map (iterateFrobeniusCompConstantCoeff K m) (absInlEq (den q.2) (num q.2) e u a E mon q.1))) := by
    rw [← iterateFrobenius_eq_coeff_zero_pow]
    exact iterateFrobenius_alg_eq_gt m (fun l => (l, q.2)) _
  rw [← he]
  exact AbcSetup.coeff_zero_pow_mem_relSpan_add_one m _ k q hk

theorem inclOf_finBool_fin_eq2 (m k : ℕ) (hk : 1 ≤ k) (i : Fin d) :
    inclOf p (fun _ : FinBoolDef α β μ × Fin d => m + 1) K (X (.inr (.inl 1), i)) -
            inclOf p (fun _ : FinBoolDef α β μ × Fin d => m + 1) K (X (.inr (.inl 0), i)) *
              inclOf p (fun _ : FinBoolDef α β μ × Fin d => m + 1) K
                (rename (fun l => inlTheoremFin (μ := μ) i (Sum.inl l)) (map (iterateFrobeniusCompConstantCoeff K m) (den i))) ∈
      Arithmetic2.relSpan p K (m + 1) k (eval₂MapEq p K (m + 1) den num e u a E mon) := by
  simpa only [absInlEq, map_sub, map_mul, map_X, map_rename, rename_rename, rename_X,
    Function.comp_def, inlTheoremFin] using
    inclOf_finBool_fin_eq den num e u a E mon m k hk (.inr (.inl false), i)

theorem inclOf_finBool_fin_eq_gt_add_one (m k : ℕ) (hk : 1 ≤ k) (i : Fin d) :
    inclOf p (fun _ : FinBoolDef α β μ × Fin d => m + 1) K (X (.inr (.inl 2), i)) -
            inclOf p (fun _ : FinBoolDef α β μ × Fin d => m + 1) K (X (.inl (.inl u), i)) ^ a *
              inclOf p (fun _ : FinBoolDef α β μ × Fin d => m + 1) K (X (.inr (.inl 1), i)) ^ E ∈
      Arithmetic2.relSpan p K (m + 1) k (eval₂MapEq p K (m + 1) den num e u a E mon) := by
  simpa only [absInlEq, map_sub, map_mul, map_pow, map_X, rename_X] using
    inclOf_finBool_fin_eq den num e u a E mon m k hk (.inr (.inl true), i)

theorem inclOf_finBool_fin_eq3 (m k : ℕ) (hk : 1 ≤ k) (i : Fin d) (b j : μ) :
    inclOf p (fun _ : FinBoolDef α β μ × Fin d => m + 1) K (X (.inr (.inr (.inr (b, j, true))), i)) -
            (inclOf p (fun _ : FinBoolDef α β μ × Fin d => m + 1) K (X (.inr (.inr (.inl b)), i)) *
                inclOf p (fun _ : FinBoolDef α β μ × Fin d => m + 1) K
                  (rename (fun s => inlTheoremFin (μ := μ) i (Sum.inl (e s))) (monomial (mon j) (1 : K))) +
              inclOf p (fun _ : FinBoolDef α β μ × Fin d => m + 1) K (X (.inr (.inl 3), i)) *
                inclOf p (fun _ : FinBoolDef α β μ × Fin d => m + 1) K
                        (X (.inr (.inr (.inr (b, j, false))), i))) ∈
      Arithmetic2.relSpan p K (m + 1) k (eval₂MapEq p K (m + 1) den num e u a E mon) := by
  simpa only [absInlEq, map_sub, map_mul, map_add, map_X, map_rename, map_monomial, map_one,
    rename_rename, rename_X, Function.comp_def, inlTheoremFin] using
    inclOf_finBool_fin_eq den num e u a E mon m k hk (.inr (.inr (b, j)), i)

omit [CharP K p] in
private theorem map_eqGt_toRingHom_genPt {σ ι : Type} (n : ℕ) (e : σ → ι) (s : σ) :
    WittVector.map (NSEq.eqGt10 p K n e).toRingHom (genPt p (fun _ : σ => n) K s) =
      genPt p (fun _ : ι => n) K (e s) := by
  refine WittVector.ext fun j => ?_
  rw [WittVector.map_coeff]
  by_cases h : j < n
  · simp only [genPt, NSEq.eqGt10, ev, WittVector.coeff_mk, h, ↓reduceDIte]
    exact (aeval_X _ _).trans (by simp [h])
  · simp [genPt, h]

omit [CharP K p] in
private theorem map_eqGt_toRingHom_eval₂ {σ ι γ : Type} (n : ℕ) (e : σ → ι) (y : γ → σ)
    (P : MvPolynomial γ (WittVector p K)) :
    WittVector.map (NSEq.eqGt10 p K n e).toRingHom
        (eval₂ (WittVector.map C) (fun l => genPt p (fun _ : σ => n) K (y l)) P) =
      eval₂ (WittVector.map C) (fun l => genPt p (fun _ : ι => n) K (e (y l))) P := by
  rw [eval₂_comp_left]
  congr 1
  · refine RingHom.ext fun w => ?_
    ext j
    simp only [RingHom.coe_comp, Function.comp_apply, WittVector.map_coeff,
      AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, ← MvPolynomial.algebraMap_eq,
      AlgHom.commutes]
  · funext l
    exact map_eqGt_toRingHom_genPt n e (y l)

omit [CharP K p] in
theorem map_eqGt_inlTheorem_eq (n : ℕ) (i : Fin d) (l : β) :
    WittVector.map (NSEq.eqGt10 p K n (inlTheoremFin (μ := μ) i)).toRingHom
        (NSEq.eval₂HomMapAlgebraMapEqGtGenPtInl p K n (den i) (num i) l) =
      eval₂MapEq p K n den num e u a E mon (.inl l, i) := by
  simp only [NSEq.eval₂HomMapAlgebraMapEqGtGenPtInl, eval₂MapEq, NSEq.eval₂HomMapAlgebraMap, MvPolynomial.algebraMap_eq,
    coe_eval₂Hom, map_sub, map_mul, map_eqGt_toRingHom_eval₂, map_eqGt_toRingHom_genPt, absInlEq, eval₂_sub,
    eval₂_mul, eval₂_rename, eval₂_X, Function.comp_def, inlTheoremFin]

variable [Finite α] [Finite β] [Finite μ]

omit [CharP K p] in
theorem relSpan_eval₂HomMapAlgebraMapEqGtGenPtInl_den (n k : ℕ) (f3 : NSEq.FintypeImpInjective p K n) (i : Fin d) :
    (Arithmetic2.relSpan p K n k (NSEq.eval₂HomMapAlgebraMapEqGtGenPtInl p K n (den i) (num i))).map
        (NSEq.eqGt10 p K n (inlTheoremFin (μ := μ) i)).toLinearMap ≤
      Arithmetic2.relSpan p K n k (eval₂MapEq p K n den num e u a E mon) := by
  have := Fintype.ofFinite α
  have := Fintype.ofFinite β
  have := Fintype.ofFinite μ
  exact (f3 (inlTheoremFin i) (injective_inlTheorem_eq i)).2.2.2.2
    (fun l => ((Sum.inl l : β ⊕ Bool ⊕ μ × μ), i)) _ _ k
    (fun _ _ h => Sum.inl_injective (Prod.mk.inj h).1) fun l _ _ => by
      rw [map_eqGt_inlTheorem_eq den num e u a E mon n i l]

omit [CharP K p] in
theorem eqGt_inlTheorem_eq_inclOf (n : ℕ) (f3 : NSEq.FintypeImpInjective p K n) (i : Fin d) {γ : Type}
    (g : γ → α ⊕ β) (P : MvPolynomial γ K) :
    NSEq.eqGt10 p K n (inlTheoremFin (μ := μ) i) (inclOf p _ K (rename g P)) =
      inclOf p _ K (rename (fun x => inlTheoremFin (μ := μ) i (g x)) P) := by
  have := Fintype.ofFinite α
  have := Fintype.ofFinite β
  have := Fintype.ofFinite μ
  rw [(f3 (inlTheoremFin i) (injective_inlTheorem_eq i)).2.2.2.1, rename_rename]
  rfl

end relations

section values
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p]

omit [Fact p.Prime] [CharP K p] in
theorem eq_gt_inclOf_eq_gt (m : ℕ) {ι : Type} (x : WittPt p ι K) (P : MvPolynomial ι K) :
    ev K (fun _ : ι => m + 1) x (inclOf p (fun _ : ι => m + 1) K P) =
      eval (fun l => (x l).coeff 0 ^ p ^ m) P := by
  have h : (ev K (fun _ : ι => m + 1) x).comp (inclOf p (fun _ : ι => m + 1) K) =
      aeval fun l => (x l).coeff 0 ^ p ^ m := by
    refine MvPolynomial.algHom_ext fun l => ?_
    have hX : inclOf p (fun _ : ι => m + 1) K (X l) = X ⟨(l, 0), Nat.succ_pos m⟩ ^ p ^ m := by
      rw [inclOf, aeval_X]
      simp only [genPt, WittVector.coeff_mk, Nat.succ_pos m, Nat.add_sub_cancel]
      rfl
    rw [AlgHom.comp_apply, hX, map_pow, aeval_X, ev]
    exact congrArg (· ^ p ^ m) (aeval_X _ _)
  rw [← coe_aeval_eq_eval, ← h]
  rfl

theorem eval_coeff_zero_pow (m : ℕ) {γ : Type} (z : γ → WittVector p K)
    (P : MvPolynomial γ (WittVector p K)) :
    (eval z P).coeff 0 ^ p ^ m = eval (fun l => (z l).coeff 0 ^ p ^ m) (map (iterateFrobeniusCompConstantCoeff K m) P) := by
  rw [← iterateFrobenius_eq_coeff_zero_pow, ← eval₂_id, eval₂_comp_left, eval_map]
  rfl

theorem eq_sum_coeff_smul {σ μ : Type} [Fintype μ] {h : MvPolynomial σ K} {κ : ℕ}
    (mon : μ → σ →₀ ℕ)
    (h6 : Function.Injective mon) (hsurj : ∀ b, Finsupp.degree b = κ → b ∈ Set.range mon)
    (hh : h.IsHomogeneous κ) : h = ∑ j, h.coeff (mon j) • monomial (mon j) (1 : K) := by
  classical
  ext s
  simp only [coeff_sum, coeff_smul, coeff_monomial, smul_eq_mul, mul_ite, mul_one, mul_zero]
  by_cases hs : s ∈ Set.range mon
  · obtain ⟨j₀, rfl⟩ := hs
    rw [Finset.sum_eq_single j₀ (fun j _ hj => ite_eq_right fun h' => hj (h6 h'))
      (fun h' => absurd (Finset.mem_univ j₀) h'), ite_eq_left rfl]
  · rw [Finset.sum_eq_zero fun j _ => ite_eq_right fun h' => hs ⟨j, h'⟩]
    by_contra h0
    exact hs (hsurj s (by rw [Finsupp.degree_eq_weight_one]; exact hh h0))

end values

end ExplicitBounds2.NSAddCardAdd.NSEqGtInl
