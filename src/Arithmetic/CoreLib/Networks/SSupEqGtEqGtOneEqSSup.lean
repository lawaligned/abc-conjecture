module

public import Arithmetic.CoreLib.Networks.EqGtGNonneg
import Arithmetic.CoreLib.Networks.SSupLe

@[expose] public section

open Finset
noncomputable section
namespace CoreLib.Networks.NSFinsetInlFalse
variable {V M : Type} {X : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [Fintype M] [DecidableEq M]

set_option linter.unusedSectionVars false

theorem ite_eq_ite {α : Type} {p q : Prop} {_ : Decidable p} {_ : Decidable q} (h : p ↔ q) {a b : α} :
    ite p a b = ite q a b := if_congr h rfl rfl

theorem aux154 {p : Prop} {_ : Decidable p} {a : ℚ} (h : ite p a 0 ≠ 0) : p := (ite_ne_right_iff.1 h).1

def eqGtOneOne (b : ∀ v, X v → Bool) (o : V) (S : Finset V) (m₀ : M) (T : (∀ v, X v) → ℚ) (z : ∀ v, X v × M) : ℚ :=
  T (fun v => (z v).1) * if b o (z o).1 then allEq S fun v => (z v).2 else if ∀ v, (z v).2 = m₀ then 1 else 0

private def theorem2 {A : Type} {n : ℕ} (b : A → Bool) (a : Fin n → A) : Finset (Fin n) := {i | b (a i)}

private theorem theorem_eq_abs_true {A : Type} [Fintype A] {n : ℕ} (b : A → Bool) (a : Fin n → A) :
    #(theorem2 b a) = abs3 b a true := by
  unfold theorem2 abs3
  congr

private theorem eq_iff_of_exists (m₀ : M) (n n₁ : ℕ) :
    ∃ (enc : Finset (Fin n) → (Fin n → M) → Fin n₁ → M) (dec : Finset (Fin n) → (Fin n₁ → M) → Fin n → M),
      ∀ P, #P = n₁ → (∀ μ μ', enc P μ = enc P μ' ↔ ∀ i ∈ P, μ i = μ' i) ∧
        (∀ ν ν', (∀ i ∈ P, dec P ν i = dec P ν' i) ↔ ν = ν') ∧ ∀ ν, ∀ i ∉ P, dec P ν i = m₀ := by
  refine ⟨fun P μ k => if h : #P = n₁ then μ ((P.equivFinOfCardEq h).symm k) else m₀,
    fun P ν i => if h : #P = n₁ ∧ i ∈ P then ν (P.equivFinOfCardEq h.1 ⟨i, h.2⟩) else m₀,
    fun P hP => ⟨fun μ μ' => ?_, fun ν ν' => ⟨fun h => funext fun k => ?_, ?_⟩, fun ν i hi => by simp [hi]⟩⟩
  · simp only [hP, dite_true, funext_iff]
    exact ⟨fun h i hi => by simpa using h (P.equivFinOfCardEq hP ⟨i, hi⟩), fun h k => h _ (Subtype.prop _)⟩
  · simpa [hP] using h _ ((P.equivFinOfCardEq hP).symm k).2
  · rintro rfl _ _
    rfl

variable {b : ∀ v, X v → Bool} {o : V} {S : Finset V} {m₀ : M} {T : (∀ v, X v) → ℚ} {n : ℕ}

private theorem powerOf_eqGt_eq_powerOf (z : ∀ v, Fin n → X v × M) :
    powerOf n (eqGtOneOne b o S m₀ T) z = powerOf n T (fun v i => (z v i).1) *
      if (∀ u ∈ S, ∀ v ∈ S, ∀ i ∈ theorem2 (b o) fun i => (z o i).1, (z u i).2 = (z v i).2) ∧
        ∀ v, ∀ i ∉ theorem2 (b o) fun i => (z o i).1, (z v i).2 = m₀ then 1 else 0 := by
  simp only [powerOf, eqGtOneOne, prod_mul_distrib]
  congr 1
  split_ifs with h
  · refine prod_eq_one fun i _ => ?_
    by_cases hi : b o (z o i).1 = true
    · rw [ite_eq_left hi, allEq, ite_eq_left fun u hu v fn94 => h.1 u hu v fn94 i (by simp [theorem2, hi])]
    · rw [ite_eq_right hi, ite_eq_left fun v => h.2 v i (by simp [theorem2, hi])]
  · by_contra h6
    have h1 := fun i => prod_ne_zero_iff.1 h6 i (mem_univ i)
    refine h ⟨fun u hu v fn94 i hi => ?_, fun v i hi => ?_⟩
    · have h2 := h1 i
      rw [ite_eq_left (by simpa [theorem2] using hi), allEq] at h2
      exact aux154 h2 u hu v fn94
    · have h2 := h1 i
      rw [ite_eq_right (by simpa [theorem2] using hi)] at h2
      exact aux154 h2 v

private theorem theorem_eq_theorem (hb : ∀ x, T x ≠ 0 → ∀ v, b v (x v) = b o (x o)) {x : ∀ v, Fin n → X v}
    (hx : powerOf n T x ≠ 0) (v : V) : theorem2 (b v) (x v) = theorem2 (b o) (x o) :=
  filter_congr fun i _ => by rw [hb _ (prod_ne_zero_iff.1 hx i (mem_univ i)) v]

private theorem sum_add_eq_and (wt : ∀ v, X v → ℝ) (c : ℝ) (x : ∀ v, Fin n → X v) :
    ∑ v, ∑ i, (wt v (x v i) + if v = o ∧ b v (x v i) then c else 0) =
      ∑ v, ∑ i, wt v (x v i) + #(theorem2 (b o) (x o)) * c := by
  simp only [sum_add_distrib]
  congr 1
  rw [sum_eq_single o (fun v _ fn94 => by simp [fn94]) (by simp)]
  simp [theorem2, ← sum_filter]

theorem eqGt_ne_zero (h0 : T ≠ 0) : eqGtOneOne b o S m₀ T ≠ 0 := by
  obtain ⟨x, hx⟩ := Function.ne_iff.1 h0
  exact Function.ne_iff.2 ⟨fun v => (x v, m₀), by simpa [eqGtOneOne, allEq] using hx⟩

private theorem log_card_fin_imp_eq_mul_log (n₁ : ℕ) :
    Real.log (Fintype.card (Fin n₁ → M)) = n₁ * Real.log (Fintype.card M) := by simp

private theorem sSup_eqGt_eq_gt (φ : ImpFintypeImp V) (h0 : T ≠ 0) (hb : ∀ x, T x ≠ 0 → ∀ v, b v (x v) = b o (x o))
    (wt : ∀ v, X v → ℝ) :
    φ.sSupAbsExistsImpZero (eqGtOneOne b o S m₀ T) (fun v a => wt v a.1) ≤
      φ.sSupAbsExistsImpZero T fun v a => wt v a + if v = o ∧ b v a then φ.g S * Real.log (Fintype.card M) else 0 := by
  have : Nonempty M := ⟨m₀⟩
  refine φ.sSup_le3 (eqGt_ne_zero h0) fun n σ hp => ?_
  obtain ⟨z, hz⟩ := Function.ne_iff.1 hp
  have hσ := abs_eq2 hz
  set τ : ∀ v, X v → ℕ := fun v => abs3 Prod.fst (z v)
  set n₁ := #(theorem2 (b o) fun i => (z o i).1) with hn₁
  obtain ⟨enc, _, h8⟩ := eq_iff_of_exists m₀ n n₁
  have h9 (x : ∀ v, Fin n → X v × M) (hx : ∀ v, abs3 (fun a => a) (x v) = σ v) :
      eq7 (fun _ a => a) T n τ (fun v i => (x v i).1) = powerOf n T fun v i => (x v i).1 :=
    eq_powerOf _ _ fun v => abs_eq_abs2 Prod.fst ((hx v).trans (hσ v).symm)
  have hτ : eq7 (fun _ a => a) T n τ (fun v i => (z v i).1) ≠ 0 := by
    have h1 := powerOf_ne_zero3 hz
    rw [powerOf_eqGt_eq_powerOf] at h1
    exact h9 z hσ ▸ left_ne_zero_of_mul h1
  have hτ' : eq7 (fun _ a => a) T n τ ≠ 0 := Function.ne_iff.2 ⟨_, hτ⟩
  have hres : ExistsImpEqGtDef (eq7 (fun _ a => a) (eqGtOneOne b o S m₀ T) n σ)
      (tensorProd (eq7 (fun _ a => a) T n τ) (allEq (A := Fin n₁ → M) S)) := by
    refine existsImp8 (fun v a => (fun i => (a i).1, enc (theorem2 (b v) fun i => (a i).1) fun i => (a i).2))
      (fun v a => abs3 (fun a => a) a = σ v ∧ ∀ i ∉ theorem2 (b v) fun i => (a i).1, (a i).2 = m₀)
      (fun x hx => ?_) fun x hx => ?_
    · rw [eq_powerOf _ _ fun v => (hx v).1, powerOf_eqGt_eq_powerOf, tensorProd, h9 x fun v => (hx v).1]
      refine mul_eq_mul_left_iff.2 (or_iff_not_imp_right.2 fun h6 => ?_)
      have hm := theorem_eq_theorem hb h6
      have hcard : #(theorem2 (b o) fun i => (x o i).1) = n₁ := by
        rw [hn₁, theorem_eq_abs_true, theorem_eq_abs_true]
        exact congrFun (abs_eq_abs2 (fun a : X o × M => b o a.1) ((hx o).1.trans (hσ o).symm)) true
      simp only [allEq, hm, (h8 _ hcard).1]
      exact ite_eq_ite (and_iff_left fun v => hm v ▸ (hx v).2)
    · by_contra h6
      have h1 := powerOf_ne_zero3 h6
      rw [powerOf_eqGt_eq_powerOf] at h1
      exact hx fun v => ⟨abs_eq2 h6 v, theorem_eq_theorem hb (left_ne_zero_of_mul h1) v ▸
        (ite_ne_right_iff.1 (right_ne_zero_of_mul h1)).1.2 v⟩
  have h1 := φ.mono hres hp
  have h2 := φ.add_sumMul_le_mul (fun _ a => a)
    (fun v a => wt v a + if v = o ∧ b v a then φ.g S * Real.log (Fintype.card M) else 0) T n τ hτ'
  rw [φ.unit S hτ', log_card_fin_imp_eq_mul_log] at h1
  rw [sumMul_eq_sum _ (abs_eq2 hτ), sum_add_eq_and] at h2
  rw [sumMul_eq_sum _ hσ]
  linarith

private theorem sSup_eq_gt_add (φ : ImpFintypeImp V) (h0 : T ≠ 0) (hb : ∀ x, T x ≠ 0 → ∀ v, b v (x v) = b o (x o))
    (wt : ∀ v, X v → ℝ) :
    (φ.sSupAbsExistsImpZero T fun v a => wt v a + if v = o ∧ b v a then φ.g S * Real.log (Fintype.card M) else 0) ≤
      φ.sSupAbsExistsImpZero (eqGtOneOne b o S m₀ T) fun v a => wt v a.1 := by
  have : Nonempty M := ⟨m₀⟩
  refine φ.sSup_le3 h0 fun n τ hp => ?_
  obtain ⟨z, hz⟩ := Function.ne_iff.1 hp
  have hτ := abs_eq2 hz
  set n₁ := #(theorem2 (b o) (z o)) with hn₁
  obtain ⟨_, dec, h8⟩ := eq_iff_of_exists m₀ n n₁
  have h1 := φ.unit (M := Fin n₁ → M) S hp
  have h2 := φ.add_le_mul_sSup3 (T := eqGtOneOne b o S m₀ T) (wt := fun v a => wt v a.1) (w := sumMulNamespace wt τ)
    (R := tensorProd (eq7 (fun _ a => a) T n τ) (allEq (A := Fin n₁ → M) S))
    (fun v a i => (a.1 i, dec (theorem2 (b v) a.1) a.2 i)) (fun v a => abs3 (fun a => a) a.1 = τ v)
    (fun x hx => ?_) (fun x hx => by rw [tensorProd, eq_zero53 _ T hx, zero_mul])
    (fun x hx => (sumMul_eq_sum wt hx).le) (tensorProd_ne_zero hp (allEq_eq_ne_zero S))
  · rw [log_card_fin_imp_eq_mul_log] at h1
    rw [sumMul_eq_sum _ hτ, sum_add_eq_and, ← sumMul_eq_sum wt hτ]
    linarith
  · rw [tensorProd, eq_powerOf _ T hx, powerOf_eqGt_eq_powerOf]
    refine mul_eq_mul_left_iff.2 (or_iff_not_imp_right.2 fun h6 => ?_)
    have hm := theorem_eq_theorem hb h6
    have hcard : #(theorem2 (b o) (x o).1) = n₁ := by
      refine Eq.trans ?_ hn₁.symm
      rw [theorem_eq_abs_true, theorem_eq_abs_true, abs_eq_abs2 (b o) ((hx o).trans (hτ o).symm)]
    simp only [allEq, hm, (h8 _ hcard).2.1]
    exact ite_eq_ite (and_iff_left fun v => (h8 _ hcard).2.2 _).symm

theorem sSup_eqGt_eq_gt_one_eq_sSup (φ : ImpFintypeImp V) (h0 : T ≠ 0) (hb : ∀ x, T x ≠ 0 → ∀ v, b v (x v) = b o (x o))
    (wt : ∀ v, X v → ℝ) :
    φ.sSupAbsExistsImpZero (eqGtOneOne b o S m₀ T) (fun v a => wt v a.1) =
      φ.sSupAbsExistsImpZero T fun v a => wt v a + if v = o ∧ b v a then φ.g S * Real.log (Fintype.card M) else 0 :=
  le_antisymm (sSup_eqGt_eq_gt φ h0 hb wt) (sSup_eq_gt_add φ h0 hb wt)

end CoreLib.Networks.NSFinsetInlFalse
