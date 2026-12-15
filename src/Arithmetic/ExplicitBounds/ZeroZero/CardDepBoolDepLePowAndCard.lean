import Arithmetic.ExplicitBounds.ZeroZero.ZeroLtDep
import Arithmetic.ExplicitBounds.ZeroZero.ZeroLtLamDef

open scoped NNReal BigOperators
noncomputable section
namespace ExplicitBounds2.ZeroZero2
open CoreLib CoreLib.NSAbsFinEq MetricCone Arithmetic2
open Arithmetic2.G (Struct4 bool)

variable {A : GlobalSystem} {d : DegreeFn A} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
  {K : LevelDefImp d n} {dep : ι → ℕ} {τ : ι → ℝ≥0}

omit [DecidableEq ι] [Fintype ι] in
private theorem mulPow_le_pow_add {l : ι} (hτ : τ l ≤ 1) : mulPowAdd K τ l ≤ K.Q ^ 13 + 1 := by
  have h : (τ l : ℝ) * (K.Q : ℝ) ^ 13 ≤ ((K.Q ^ 13 : ℕ) : ℝ) := by
    push_cast
    exact mul_le_of_le_one_left (by positivity) (by exact_mod_cast hτ)
  exact Nat.succ_le_succ (Nat.ceil_le.2 h)

omit [DecidableEq ι] in
theorem one_le_mulPow_and (hs : ZeroLtDep K dep τ) (l : ι) :
    1 ≤ mulPowAdd K τ l ∧ mulPowAdd K τ l ≤ K.Q ^ 13 + 1 ∧
      τ l * (K.Q : ℝ) ^ 13 + 1 ≤ mulPowAdd K τ l ∧ mulPowAdd K τ l ≤ τ l * (K.Q : ℝ) ^ 13 + 2 := by
  have hx : 0 ≤ (τ l : ℝ) * (K.Q : ℝ) ^ 13 := by positivity
  refine ⟨Nat.succ_pos _, mulPow_le_pow_add (hs.leOne l), ?_, ?_⟩ <;>
    simp only [mulPowAdd, Nat.cast_add, Nat.cast_one]
  · linarith [Nat.le_ceil ((τ l : ℝ) * (K.Q : ℝ) ^ 13)]
  · linarith [Nat.ceil_lt_add_one hx]

omit [DecidableEq ι] [Fintype ι] in
private theorem dep_add_one_eq (β : Struct4 dep) {i : ℕ} (hi : i ≤ K.Q ^ 13) :
    eq4 K dep β (i + 1) = .inl (β, ⟨i, Nat.lt_succ_of_le hi⟩) := by
  simp only [eq4, Sum.inl.injEq, Prod.mk.injEq, true_and]
  exact Fin.ext (Nat.mod_eq_of_lt (Nat.lt_succ_of_le hi))

omit [DecidableEq ι] [Fintype ι] in
theorem eq_and_eq5 {β β' : Struct4 dep} {i i' : ℕ} (hi : i ≤ K.Q ^ 13 + 1) (hi' : i' ≤ K.Q ^ 13 + 1)
    (he : eq4 K dep β i = eq4 K dep β' i') : β = β' ∧ i = i' := by
  rcases i with _ | i <;> rcases i' with _ | i'
  · simpa [eq4] using he
  · simp [eq4] at he
  · simp [eq4] at he
  · rw [dep_add_one_eq β (by omega), dep_add_one_eq β' (by omega)] at he
    simp only [Sum.inl.injEq, Prod.mk.injEq, Fin.mk.injEq] at he
    exact ⟨he.1, by rw [he.2]⟩

omit [DecidableEq ι] [Fintype ι] in
theorem dep_ne_inr_true (β β' : Struct4 dep) (i : ℕ) : eq4 K dep β i ≠ .inr (β', true) := by
  cases i <;> simp [eq4]

omit [DecidableEq ι] [Fintype ι] in
theorem dep_one_add_one (x : StructDepFin K dep) : eq4 K dep x.1 ((x.2 : ℕ) + 1) = .inl x :=
  dep_add_one_eq x.1 (Nat.le_of_lt_succ x.2.2)

omit [DecidableEq ι] [Fintype ι] in
theorem absInl_dep_eq_field (β : Struct4 dep) {i : ℕ} (hi : i ≤ K.Q ^ 13 + 1) :
    absInlEq20 K dep (eq4 K dep β i) = K.field50 + i * K.divPowDef := by
  cases i with
  | zero => simp [eq4, absInlEq20]
  | succ i =>
    rw [dep_add_one_eq β (by omega)]
    rfl

omit [DecidableEq ι] in
theorem absInl_dep_eq_eqLt (hs : ZeroLtDep K dep τ) (β : Struct4 dep) {i : ℕ}
    (hi : i ≤ mulPowAdd K τ (G.Struct4.eq38 β)) (j : Fin n) :
    absInlEqGtOneAdd K dep τ (eq4 K dep β i, j) = eqLtOneZeroSection (G.Struct4.eq40 β) i j := by
  cases i with
  | zero => rfl
  | succ i =>
    rw [dep_add_one_eq β (Nat.le_of_succ_le_succ (hi.trans (mulPow_le_pow_add (hs.leOne _))))]
    exact ite_eq_left hi

omit [DecidableEq ι] [Fintype ι] in
private theorem mulPow_eq_add_one (hτ : ∀ l, τ l ≤ 1) (β : Struct4 dep) :
    ∃ i : Fin (K.Q ^ 13 + 1), mulPowAdd K τ (G.Struct4.eq38 β) = (i : ℕ) + 1 ∧
      absFalseEqGtDep K dep τ (β, false) = .inl (β, i) := by
  have h := mulPow_le_pow_add (K := K) (hτ (G.Struct4.eq38 β))
  exact ⟨⟨_, Nat.lt_of_succ_le h⟩, rfl, dep_add_one_eq β (Nat.le_of_succ_le_succ h)⟩

omit [DecidableEq ι] [Fintype ι] in
@[simp] private theorem absFalse_dep_true_eq (β : Struct4 dep) :
    absFalseEqGtDep K dep τ (β, true) = .inr (β, true) := rfl

omit [DecidableEq ι] in
theorem absInl_dep_absFalse_dep (hs : ZeroLtDep K dep τ) (β : Struct4 dep) (j : Fin n) :
    absInlEqGtDep K dep τ (absFalseEqGtDep K dep τ (β, false), j) =
      eqLtOneZeroSection (G.Struct4.eq40 β) (mulPowAdd K τ (G.Struct4.eq38 β)) j := by
  obtain ⟨i, hi, hf⟩ := mulPow_eq_add_one (K := K) hs.leOne β
  rw [hf, hi]
  exact ite_eq_left hi.ge

omit [DecidableEq ι] [Fintype ι] in
private theorem eqLt_eq_fin_imp {o : ℕ} (ho : o < n) (i : ℕ) :
    (eqLtOneZeroSection (n := n) o i : Fin n → ℝ≥0) = eqLtOne ⟨o, ho⟩ i := by
  funext j
  unfold eqLtOneZeroSection eqLtOne
  by_cases h1 : (j : ℕ) = o <;> by_cases h2 : (j : ℕ) < o <;>
    simp [h1, h2, Fin.ext_iff, Fin.lt_def]

omit [DecidableEq ι] in
theorem field_eqLt_eq_add (hs : ZeroLtDep K dep τ) (β : Struct4 dep) (i : ℕ) :
    field33 (eqLtOneZeroSection (n := n) (G.Struct4.eq40 β) (i + 1)) (eqLtOneZeroSection (G.Struct4.eq40 β) i) := by
  have ho : G.Struct4.eq40 β < n := lt_of_lt_of_le β.2 (hs.zeroLtDep (G.Struct4.eq38 β)).2
  rw [eqLt_eq_fin_imp ho, eqLt_eq_fin_imp ho]
  exact field_eqLt_add_one _ i

omit [DecidableEq ι] in
theorem injective_absFalse_dep (hs : ZeroLtDep K dep τ) : Function.Injective (absFalseEqGtDep K dep τ) := by
  have hr := fun l => mulPow_le_pow_add (K := K) (hs.leOne l)
  rintro ⟨β, _ | _⟩ ⟨β', _ | _⟩ h
  · rw [(eq_and_eq5 (hr _) (hr _) h).1]
  · exact (dep_ne_inr_true β β' (mulPowAdd K τ (G.Struct4.eq38 β)) h).elim
  · exact (dep_ne_inr_true β' β (mulPowAdd K τ (G.Struct4.eq38 β')) h.symm).elim
  · simp only [absFalse_dep_true_eq, Sum.inr.injEq, Prod.mk.injEq, and_true] at h
    rw [h]

omit [DecidableEq ι] [Fintype ι] in
theorem absInl_dep_eq_zero (ω : ι → ℝ≥0) :
    (∀ α j, absInlEq22 K dep τ ω (absFalseEqGtDep K dep τ α, j) = absTrueEq K dep τ ω (α, j)) ∧
      ∀ x, x.1 ∉ Set.range (absFalseEqGtDep K dep τ) → absInlEq22 K dep τ ω x = 0 := by
  refine ⟨?_, ?_⟩
  · rintro ⟨β, _ | _⟩ j <;> rfl
  · rintro ⟨x | ⟨β, _ | _⟩, j⟩ hx
    · rfl
    · rfl
    · exact (hx ⟨(β, true), rfl⟩).elim

omit [DecidableEq ι] in
private theorem card_depBool_dep_le (h : K.LeZeroLt) (hs : ZeroLtDep K dep τ) :
    Fintype.card (DepBoolDep K dep) ≤ 2 * K.Q ^ 14 ∧
      Fintype.card (StructDepFin K dep) ≤ 2 * K.Q ^ 14 ∧ Fintype.card (bool dep) ≤ 2 * K.Q ^ 14 := by
  have h13 : K.Q ^ 13 + 3 ≤ 2 * K.Q ^ 13 := by
    have := h.mul_pow_le_pow3 (i := 0) (j := 13) (by norm_num)
    rw [pow_zero] at this
    omega
  have key : Fintype.card (Struct4 dep) * (K.Q ^ 13 + 3) ≤ 2 * K.Q ^ 14 :=
    calc Fintype.card (Struct4 dep) * (K.Q ^ 13 + 3) ≤ K.Q * (2 * K.Q ^ 13) :=
          Nat.mul_le_mul hs.cardStructDep h13
      _ = 2 * K.Q ^ 14 := by ring
  simp only [DepBoolDep, StructDepFin, Arithmetic2.G.bool, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin,
    Fintype.card_bool]
  refine ⟨?_, ?_, ?_⟩ <;> nlinarith [key, Nat.zero_le (Fintype.card (Struct4 dep))]

omit [DecidableEq ι] in
theorem card_depBool_dep_le_pow_and_card (h : K.LeZeroLt) (hs : ZeroLtDep K dep τ) :
    Fintype.card (DepBoolDep K dep) ≤ K.Q ^ 15 ∧ Fintype.card (StructDepFin K dep) ≤ K.Q ^ 15 ∧
      Fintype.card (bool dep) ≤ K.Q ^ 15 := by
  obtain ⟨h1, h2, h3⟩ := card_depBool_dep_le h hs
  have h6 : 2 * K.Q ^ 14 ≤ K.Q ^ 15 :=
    calc 2 * K.Q ^ 14 ≤ K.Q * K.Q ^ 14 := Nat.mul_le_mul_right _ (by linarith [h.le7])
      _ = K.Q ^ 15 := by ring
  exact ⟨h1.trans h6, h2.trans h6, h3.trans h6⟩

omit [DecidableEq ι] [Fintype ι] in
theorem absInl_dep_mem_sizes (h : K.LeZeroLt) (x : DepBoolDep K dep) :
    absInlEq20 K dep x ∈ K.level.sizes ∧ K.field79 ≤ absInlEq20 K dep x := by
  obtain ⟨hX, -, -, hW, -⟩ := h.field165
  have tendstoAtTop : 0 ≤ K.J / (K.Q : ℝ) ^ 12 := div_nonneg h.zero_lt24.le (h.zero_lt_pow3 12).le
  have h6 : K.field79 ≤ K.field50 := by linarith
  rcases x with y | ⟨β, _ | _⟩
  · refine ⟨h.mem7.2 _ (Nat.succ_le_of_lt y.2.2), ?_⟩
    have : 0 ≤ (((y.2 : ℕ) + 1 : ℕ) : ℝ) * K.divPowDef :=
      mul_nonneg (Nat.cast_nonneg _) h.zero_lt_divPow.le
    exact h6.trans (le_add_of_nonneg_right this)
  · refine ⟨?_, h6⟩
    simpa [absInlEq20] using h.mem7.2 0 (Nat.zero_le _)
  · exact ⟨h.mem7.1, le_rfl⟩

private theorem eqLt_le_eq_zero (o i : ℕ) (j : Fin n) :
    (eqLtOneZeroSection o i j : ℝ) ≤ (if (j : ℕ) = o then (i : ℝ) else 0) + 1 := by
  unfold eqLtOneZeroSection
  split_ifs <;> simp

private theorem sum_fin_eqLt_le_add (o i : ℕ) : ∑ j : Fin n, (eqLtOneZeroSection o i j : ℝ) ≤ i + n :=
  calc ∑ j : Fin n, (eqLtOneZeroSection o i j : ℝ)
      ≤ ∑ j : Fin n, ((if (j : ℕ) = o then (i : ℝ) else 0) + 1) :=
        Finset.sum_le_sum fun j _ => eqLt_le_eq_zero o i j
    _ = (if o ∈ Finset.range n then (i : ℝ) else 0) + n := by
        rw [Finset.sum_add_distrib, Fin.sum_univ_eq_sum_range (fun k => if k = o then (i : ℝ)
          else 0) n, Finset.sum_ite_eq']
        simp
    _ ≤ i + n := by split_ifs <;> simp

private theorem sum_fin_eqLt_le (h : K.LeZeroLt) {o i : ℕ} (hi : i ≤ K.Q ^ 13 + 1) :
    ∑ j : Fin n, (eqLtOneZeroSection o i j : ℝ) ≤ 3 * (K.Q : ℝ) ^ 13 := by
  have h1 := sum_fin_eqLt_le_add (n := n) o i
  have h2 : (i : ℝ) ≤ (K.Q : ℝ) ^ 13 + 1 := by exact_mod_cast hi
  have h3 : (K.Q : ℝ) ≤ (K.Q : ℝ) ^ 13 := by
    simpa using h.pow_le_pow2 (i := 1) (j := 13) (by norm_num)
  linarith [h.le191, h.one_le_pow2 13]

private theorem sum_le_card_mul {σ : Type} [Fintype σ] (f : σ × Fin n → ℝ≥0) (M : ℝ)
    (h : ∀ y, ∑ j, (f (y, j) : ℝ) ≤ M) : ∑ x, (f x : ℝ) ≤ Fintype.card σ * M := by
  rw [Fintype.sum_prod_type]
  simpa using Finset.sum_le_sum fun y (_ : y ∈ Finset.univ) => h y

omit [DecidableEq ι] [Fintype ι] in
private theorem sum_oneAdd_dep_le (h : K.LeZeroLt) (y : StructDepFin K dep) :
    ∑ j, (oneAddOneLeMulPow K dep τ (y, j) : ℝ) ≤ 3 * (K.Q : ℝ) ^ 13 := by
  by_cases hc : (y.2 : ℕ) + 1 ≤ mulPowAdd K τ (G.Struct4.eq38 y.1)
  · simpa only [oneAddOneLeMulPow, hc, ↓reduceIte] using
      sum_fin_eqLt_le h (Nat.succ_le_of_lt y.2.2)
  · simp [oneAddOneLeMulPow, hc]

omit [DecidableEq ι] [Fintype ι] in
private theorem sum_absInl_dep_le (h : K.LeZeroLt) (x : DepBoolDep K dep) :
    ∑ j, (absInlEqGtOneAdd K dep τ (x, j) : ℝ) ≤ 3 * (K.Q : ℝ) ^ 13 := by
  rcases x with y | ⟨β, _ | _⟩
  · exact sum_oneAdd_dep_le h y
  · exact sum_fin_eqLt_le h (Nat.zero_le _)
  · simp [absInlEqGtOneAdd]

omit [DecidableEq ι] [Fintype ι] in
private theorem sum_absTrue_dep_le (h : K.LeZeroLt) (hτ : ∀ l, τ l ≤ 1) (ω : ι → ℝ≥0)
    (x : bool dep) : ∑ j, (absTrueEq K dep τ ω (x, j) : ℝ) ≤ 3 * (K.Q : ℝ) ^ 13 := by
  rcases x with ⟨β, _ | _⟩
  · simp [absTrueEq]
  · by_cases hc : ω (G.Struct4.eq38 β) = τ (G.Struct4.eq38 β)
    · simpa only [absTrueEq, hc, ↓reduceIte] using
        sum_fin_eqLt_le h (mulPow_le_pow_add (hτ _))
    · simp [absTrueEq, hc]

private theorem mul_mul2 (h : K.LeZeroLt) {c : ℕ} (hc : c ≤ 2 * K.Q ^ 14) :
    (c : ℝ) * (3 * (K.Q : ℝ) ^ 13) ≤ (K.Q : ℝ) ^ 28 := by
  have hc' : (c : ℝ) ≤ 2 * (K.Q : ℝ) ^ 14 := by exact_mod_cast hc
  calc (c : ℝ) * (3 * (K.Q : ℝ) ^ 13) ≤ 2 * (K.Q : ℝ) ^ 14 * (3 * (K.Q : ℝ) ^ 13) := by gcongr
    _ = 6 * (K.Q : ℝ) ^ 27 := by ring
    _ ≤ K.Q * (K.Q : ℝ) ^ 27 := by gcongr; linarith [h.le197]
    _ = (K.Q : ℝ) ^ 28 := by ring

omit [DecidableEq ι] in
theorem sum_oneAdd_dep_le_pow_and_sum (h : K.LeZeroLt) (hs : ZeroLtDep K dep τ) :
    ∑ x, (oneAddOneLeMulPow K dep τ x : ℝ) ≤ (K.Q : ℝ) ^ 28 ∧
      ∑ x, (absInlEqGtOneAdd K dep τ x : ℝ) ≤ (K.Q : ℝ) ^ 28 ∧
      ∀ ω, ∑ x, (absTrueEq K dep τ ω x : ℝ) ≤ (K.Q : ℝ) ^ 28 := by
  obtain ⟨hI, hY, hN⟩ := card_depBool_dep_le h hs
  exact ⟨(sum_le_card_mul _ _ (sum_oneAdd_dep_le h)).trans (mul_mul2 h hY),
    (sum_le_card_mul _ _ (sum_absInl_dep_le h)).trans (mul_mul2 h hI),
    fun ω => (sum_le_card_mul _ _ (sum_absTrue_dep_le h hs.leOne ω)).trans
      (mul_mul2 h hN)⟩

private theorem addSum_dep_inr_false (y : ι → ℤ) (v : DepBoolDep K dep → ℤ) (β : Struct4 dep) :
    addSumStructDep K dep y v (.inr (β, false)) =
      v (.inr (β, false)) + y (G.Struct4.eq38 β) * v (.inr (β, true)) := by
  simp [addSumStructDep, addSumEq]

theorem addSum_dep_comp_absFalse (hs : ZeroLtDep K dep τ) (z : ι → ℤ)
    (v : DepBoolDep K dep → ℤ) :
    addSumStructDepEqGt K dep τ z v ∘ absFalseEqGtDep K dep τ = G.absEqGt dep z (v ∘ absFalseEqGtDep K dep τ) := by
  funext α
  rcases α with ⟨β, _ | _⟩
  · have hinj : ∀ b : Struct4 dep, absFalseEqGtDep K dep τ (b, false) = absFalseEqGtDep K dep τ (β, false) ↔ b = β :=
      fun b => ⟨fun h => by simpa using injective_absFalse_dep hs h, fun h => h ▸ rfl⟩
    simp [addSumStructDepEqGt, addSumEq, hinj, G.absEqGt]
  · have h6 : ∀ b : Struct4 dep, absFalseEqGtDep K dep τ (b, false) ≠ .inr (β, true) := fun b => by
      obtain ⟨i, -, hb⟩ := mulPow_eq_add_one (K := K) hs.leOne b
      rw [hb]
      exact Sum.inl_ne_inr
    simp [addSumStructDepEqGt, addSumEq, G.absEqGt, h6]

theorem addSum_dep_inl_eq (y : ι → ℤ) (v : DepBoolDep K dep → ℤ) (x : StructDepFin K dep) :
    addSumStructDep K dep y v (.inl x) = v (.inl x) := by
  simp [addSumStructDep, addSumEq]

theorem eqGt_dep_addSum_dep (hs : ZeroLtDep K dep τ) (u : ℤ) (y : ι → ℤ)
    (v : DepBoolDep K dep → ℤ) :
    eqGt11 K dep τ u (addSumStructDep K dep y v) ∘ absFalseEqGtDep K dep τ =
      G.absEqGt dep (fun l => y l * u ^ mulPowAdd K τ l) (eqGt11 K dep τ u v ∘ absFalseEqGtDep K dep τ) := by
  funext α
  rcases α with ⟨β, _ | _⟩
  · obtain ⟨i, hi, hb⟩ := mulPow_eq_add_one (K := K) hs.leOne β
    simp only [Function.comp_apply, G.absEqGt, smul_eq_mul, hb, absFalse_dep_true_eq, eqGt11, hi, le_refl,
      ↓reduceIte, Finset.sum_range_succ', eq4, addSum_dep_inl_eq, addSum_dep_inr_false, Nat.sub_zero]
    ring
  · simp [eqGt11, addSumStructDep, addSumEq, G.absEqGt]

omit [DecidableEq ι] in
theorem eqGt_dep_absFalse_dep (hs : ZeroLtDep K dep τ) (u : ℤ) (β : Struct4 dep) :
    ∃ f : (StructDepFin K dep → ℤ) → ℤ, ∀ v, eqGt11 K dep τ u v (absFalseEqGtDep K dep τ (β, false)) =
      f (v ∘ Sum.inl) + u ^ mulPowAdd K τ (G.Struct4.eq38 β) * v (.inr (β, false)) := by
  obtain ⟨i, hi, hb⟩ := mulPow_eq_add_one (K := K) hs.leOne β
  refine ⟨fun w => ∑ k ∈ Finset.range ((i : ℕ) + 1),
    u ^ ((i : ℕ) + 1 - (k + 1)) * w (β, Fin.ofNat _ k), fun v => ?_⟩
  simp only [hb, eqGt11, hi, le_refl, ↓reduceIte, Finset.sum_range_succ', eq4, Nat.sub_zero,
    Function.comp_apply]

end ExplicitBounds2.ZeroZero2
