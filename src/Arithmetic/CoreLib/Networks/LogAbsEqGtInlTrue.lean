module

public import Arithmetic.CoreLib.Networks.EvalMonoidHomCompCarrierEq

@[expose] public section

open Finset
noncomputable section
namespace CoreLib.Networks.NSTypeEqGt

section fn206
variable {E : Type} [Fintype E] [DecidableEq E] {X : Bool ⊕ E → Type} [∀ v, Fintype (X v)] {T : (∀ v, X v) → ℚ}

theorem zero_le_logAbs (T : (∀ v, X v) → ℚ) (v : Bool ⊕ E) : 0 ≤ logAbsExists T v := Real.log_natCast_nonneg _

theorem logAbs_le (h0 : T ≠ 0) {v : Bool ⊕ E} {α : Type} (S : Finset α) (f : α → X v)
    (h : ∀ x, T x ≠ 0 → ∃ a ∈ S, f a = x v) {c : ℝ} (hc : #S ≤ Real.exp c) : logAbsExists T v ≤ c := by
  classical
  obtain ⟨x₀, hx₀⟩ := Function.ne_iff.1 h0
  rw [logAbsExists, Real.log_le_iff_le_exp (Nat.cast_pos.2 (card_pos.2 ⟨x₀ v, by simpa using ⟨x₀, hx₀, rfl⟩⟩))]
  refine le_trans (Nat.cast_le.2 (card_le_card_of_surjOn f fun a ha => ?_)) hc
  obtain ⟨x, hx, rfl⟩ := (mem_filter.1 ha).2
  exact h x hx

theorem log_card_le_logAbs {v : Bool ⊕ E} {α : Type} [Fintype α] (f : α → X v) (hf : Function.Injective f)
    (h : ∀ a, ∃ x, T x ≠ 0 ∧ x v = f a) : Real.log (Fintype.card α) ≤ logAbsExists T v :=
  log_le_log3 (card_le_card_of_injOn f (fun a _ => by simpa using h a) hf.injOn)

end fn206

variable {ρ κ : Type} [Fintype ρ] [Fintype κ] {I : Finset BitIdx} {E : Finset ℝ} {j n : ℕ}
  {s : ImpImp4 BitIdx ρ κ} {τ : BoolAbbrevFinset E → κ ⊕ ρ → ℕ}

theorem card_fin_imp_eq_exp_mul_log (A : Type) [Fintype A] [Nonempty A] (n : ℕ) :
    (Fintype.card (Fin n → A) : ℝ) = Real.exp (n * Real.log (Fintype.card A)) := by
  rw [Real.exp_nat_mul, Real.exp_log (Nat.cast_pos.2 Fintype.card_pos)]
  simp

theorem nonempty_and_nonempty_and (hn : 0 < n) (h : eqGtEq7 s I E j n τ ≠ 0) :
    Nonempty ρ ∧ Nonempty κ ∧ Nonempty (CMFieldProperties I j) :=
  let ⟨r, i, ω, _⟩ := typeEq h
  ⟨⟨r ⟨0, hn⟩⟩, ⟨i ⟨0, hn⟩⟩, ⟨ω ⟨0, hn⟩⟩⟩

theorem logAbs_eqGt_inl_false (hn : 0 < n) (h : eqGtEq7 s I E j n τ ≠ 0) :
    logAbsExists (eqGtEq7 s I E j n τ) (.inl false) ≤ n * fn83 I j + n * Real.log (Fintype.card κ) := by
  obtain ⟨-, _, _⟩ := nonempty_and_nonempty_and hn h
  refine logAbs_le h (univ : Finset ((Fin n → CMFieldProperties I j) × (Fin n → κ)))
    (fun p k => (.inl (p.2 k), (p.1 k).fn225 ⊥)) (fun x hx => ?_) ?_
  · obtain ⟨r, i, ω, -, rfl⟩ := typeEq_and_eq hx
    exact ⟨(ω, i), mem_univ _, rfl⟩
  · rw [card_univ, Fintype.card_prod, Nat.cast_mul, card_fin_imp_eq_exp_mul_log, card_fin_imp_eq_exp_mul_log, Real.exp_add, fn83]

private theorem logAbs_eqGt_inl_true (hn : 0 < n) (h : eqGtEq7 s I E j n τ ≠ 0) (W : Finset (Fin n → ρ))
    (hW : ∀ r, abs3 (fun a => a) r = fn27 τ → r ∈ W) {c : ℝ} (hc : #W ≤ Real.exp c) :
    logAbsExists (eqGtEq7 s I E j n τ) (.inl true) ≤ n * fn83 I j + c := by
  obtain ⟨-, -, _⟩ := nonempty_and_nonempty_and hn h
  refine logAbs_le h ((univ : Finset (Fin n → CMFieldProperties I j)) ×ˢ W)
    (fun p k => (.inr (p.2 k), (p.1 k).fn225 ⊥)) (fun x hx => ?_) ?_
  · obtain ⟨r, i, ω, ho, rfl⟩ := typeEq_and_eq hx
    exact ⟨(ω, r), mem_product.2 ⟨mem_univ _, hW r ho.row⟩, rfl⟩
  · rw [card_product, card_univ, Nat.cast_mul, card_fin_imp_eq_exp_mul_log, Real.exp_add, fn83]
    exact mul_le_mul_of_nonneg_left hc (Real.exp_pos _).le

theorem logAbs_eqGt_inl_true_le_mul_add (hn : 0 < n) (h : eqGtEq7 s I E j n τ ≠ 0) :
    logAbsExists (eqGtEq7 s I E j n τ) (.inl true) ≤ n * fn83 I j + n * ∑ r, Real.negMulLog (fn27 τ r / n) := by
  classical
  exact logAbs_eqGt_inl_true hn h {r | abs3 (fun a => a) r = fn27 τ} (by simp)
    (le_exp_mul_sum hn _ _ fun _ hr => (mem_filter.1 hr).2)

theorem logAbs_eqGt_inl_true2 (hn : 0 < n) (h : eqGtEq7 s I E j n τ ≠ 0) :
    logAbsExists (eqGtEq7 s I E j n τ) (.inl true) ≤ n * fn83 I j + n * Real.log (Fintype.card ρ) := by
  classical
  obtain ⟨_, -, -⟩ := nonempty_and_nonempty_and hn h
  exact logAbs_eqGt_inl_true hn h univ (by simp) (card_fin_imp_eq_exp_mul_log ρ n).le

theorem mul_le_logAbs_eqGt (h : eqGtEq7 s I E j n τ ≠ 0) : n * fn83 I j ≤ logAbsExists (eqGtEq7 s I E j n τ) (.inl true) := by
  obtain ⟨r, i, -, ho⟩ := typeEq h
  have := log_card_le_logAbs (T := eqGtEq7 s I E j n τ) (fun ω : Fin n → CMFieldProperties I j => fn22 s E r i ω (.inl true))
    (fun _ _ e => (eq_and_eq4 e).2) fun ω => ⟨_, ho.eqGt_ne_zero3 ω, rfl⟩
  simpa [fn83] using this

theorem logAbs_eqGt_inr_le (hn : 0 < n) (h : eqGtEq7 s I E j n τ ≠ 0) (e : E) :
    logAbsExists (eqGtEq7 s I E j n τ) (.inr e) ≤
      n * Real.log (Fintype.card κ) + ∑ c, inlFalseInl τ c * logImageCMFieldProperties (s.x c e) I j := by
  classical
  obtain ⟨-, _, _⟩ := nonempty_and_nonempty_and hn h
  let fn225 : κ → Finset (Struct36 I j) := fun c => univ.image (CMFieldProperties.fn225 (s.x c e))
  let W : Finset (Fin n → κ) := {i | abs3 (fun a => a) i = inlFalseInl τ}
  refine logAbs_le h (W.sigma fun i => Fintype.piFinset fun k => fn225 (i k))
    (fun p k => (.inl (p.1 k), p.2 k)) (fun x hx => ?_) ?_
  · obtain ⟨r, i, ω, ho, rfl⟩ := typeEq_and_eq hx
    refine ⟨⟨i, fun k => (ω k).fn225 (s.x (i k) e)⟩, mem_sigma.2 ⟨by simpa [W] using ho.along, ?_⟩, rfl⟩
    exact Fintype.mem_piFinset.2 fun k => mem_image_of_mem _ (mem_univ _)
  · have x2 (c : κ) : (#(fn225 c) : ℝ) = Real.exp (logImageCMFieldProperties (s.x c e) I j) :=
      (Real.exp_log (Nat.cast_pos.2 (card_pos.2 (univ_nonempty.image _)))).symm
    have arg18 : ∀ i ∈ W, (#(Fintype.piFinset fun k => fn225 (i k)) : ℝ) =
        Real.exp (∑ c, inlFalseInl τ c * logImageCMFieldProperties (s.x c e) I j) := fun i hi => by
      rw [Fintype.card_piFinset, Nat.cast_prod, prod_congr rfl fun k _ => x2 (i k), ← Real.exp_sum,
        sum_eq_sum_mul_abs (fun a => a) i fun c => logImageCMFieldProperties (s.x c e) I j, (mem_filter.1 hi).2]
      simp only [mul_comm]
    rw [card_sigma, Nat.cast_sum, sum_congr rfl arg18, sum_const, nsmul_eq_mul, Real.exp_add, ← card_fin_imp_eq_exp_mul_log]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 (card_le_univ _)) (Real.exp_pos _).le

theorem logRatio_pow_eq_div_pow (j : ℕ) : logRatio j ^ 2 = 2 / 2 ^ j := Real.sq_sqrt (by positivity)

theorem logRatio_pow_le (j : ℕ) : logRatio j ^ 2 ≤ 2 := by
  rw [logRatio_pow_eq_div_pow]
  exact div_le_self zero_le_two (one_le_pow₀ one_le_two)

theorem logRatio_le (j : ℕ) : logRatio j ≤ 2 := by nlinarith [logRatio_pow_le j, zero_lt_logRatio j]

theorem mul_logRatio_pow_le (I : Finset BitIdx) (j : ℕ) : fn83 I j * logRatio j ^ 2 ≤ 2 * Real.log (Fintype.card (ImpFinSize I)) := by
  have h : fn83 I j ≤ 2 ^ j * Real.log (Fintype.card (ImpFinSize I)) := by
    have := log_le_log3 (Fintype.card_le_of_injective (fun ω : CMFieldProperties I j => ω.1) Subtype.val_injective)
    rwa [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, Real.log_pow, Nat.cast_pow, Nat.cast_two] at this
  rw [logRatio_pow_eq_div_pow]
  refine (mul_le_mul_of_nonneg_right h (by positivity)).trans_eq ?_
  field_simp

end CoreLib.Networks.NSTypeEqGt
