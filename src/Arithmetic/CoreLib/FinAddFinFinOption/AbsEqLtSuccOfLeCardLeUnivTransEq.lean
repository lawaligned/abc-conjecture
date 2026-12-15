module

public import Arithmetic.CoreLib.FinAddFinFinOption.PowerOfEqTrueEq
public import Arithmetic.CoreLib.FinAddFinFinOption.Lemmas

@[expose] public section

open Finset

namespace CoreLib

namespace finAddFinFinOption.NSMemEqZero

section LeSumAdd
variable {P : Type} [Fintype P] [DecidableEq P] (f : P → Fin 3 → ℚ)

theorem fin_abs_eq_finset (S : Finset P) :
    ∑ w : P → Fin 3, (if ({p | w p = 2} : Finset P) = S then ∏ p, f p (w p) else 0) =
      ∏ p, if p ∈ S then f p 2 else f p 0 + f p 1 := by
  have hp : ∀ p, (if p ∈ S then f p 2 else f p 0 + f p 1) = ∑ c, if (c = 2 ↔ p ∈ S) then f p c else 0 := by
    intro p
    by_cases h : p ∈ S <;> simp [h, Fin.sum_univ_three]
  simp only [hp, Fintype.prod_sum, Fintype.prod_ite_zero]
  refine sum_congr rfl fun w _ => ?_
  congr 1
  simp [Finset.ext_iff]

theorem fin_le_abs_eq (hs : ∀ p, ∃ n : ℤ, f p 0 + f p 1 + f p 2 = n) (h2 : ∀ p, ∃ n : ℤ, f p 2 = 2 * n) (A : ℕ) :
    ∑ w : P → Fin 3, (if A ≤ #{p | w p = 2} then ∏ p, f p (w p) else 0) ∈ AddSubgroup.zmultiples (2 ^ A : ℚ) := by
  choose m hm using hs
  choose n hn using h2
  have f3 : ∑ w : P → Fin 3, (if A ≤ #{p | w p = 2} then ∏ p, f p (w p) else 0) =
      ∑ S : Finset P, if A ≤ #S then ∏ p, (if p ∈ S then f p 2 else f p 0 + f p 1) else 0 := by
    rw [← sum_fiberwise univ fun w : P → Fin 3 => ({p | w p = 2} : Finset P)]
    refine sum_congr rfl fun S _ => ?_
    rw [← fin_abs_eq_finset, sum_congr rfl fun w hw => by rw [(mem_filter.1 hw).2], sum_filter]
    split_ifs <;> simp
  rw [f3]
  refine sum_mem fun S _ => ?_
  split_ifs with hS
  · refine ⟨2 ^ (#S - A) * ∏ p, if p ∈ S then n p else m p - 2 * n p, ?_⟩
    have hp : ∀ p, (if p ∈ S then f p 2 else f p 0 + f p 1) =
        (if p ∈ S then 2 else 1) * ((if p ∈ S then n p else m p - 2 * n p : ℤ) : ℚ) := by
      intro p
      split_ifs
      · exact hn p
      · push_cast; linarith [hm p, hn p]
    simp only [hp, prod_mul_distrib, prod_ite_mem, univ_inter, prod_const, zsmul_eq_mul]
    rw [← pow_sub_mul_pow (2 : ℚ) hS]
    push_cast
    ring
  · exact zero_mem _

end LeSumAdd

theorem aux265 (θ : ℝ) (A : ℕ) :
    ∃ m t : ℤ, 0 ≤ (t : ℝ) / 2 ^ A ∧ (t : ℝ) / 2 ^ A ≤ 1 ∧ |θ - m - t / 2 ^ A| ≤ 1 / 2 ^ A := by
  have hp : (0 : ℝ) < 2 ^ A := by positivity
  have h0 := Int.fract_nonneg θ
  have h1 := Int.fract_lt_one θ
  have h2 := Int.floor_le (Int.fract θ * 2 ^ A)
  have h3 := Int.lt_floor_add_one (Int.fract θ * 2 ^ A)
  refine ⟨⌊θ⌋, ⌊Int.fract θ * 2 ^ A⌋, by positivity, ?_, ?_⟩
  · rw [div_le_one hp]; nlinarith
  · rw [Int.self_sub_floor, sub_div' hp.ne', abs_div, abs_of_pos hp, abs_of_nonneg (by linarith)]
    gcongr
    linarith

abbrev Struct70 (g k j : ℕ) := Fin j → Struct63 g → Fin k → Fin 3

abbrev Pred63 (g k j : ℕ) := Fin j × Struct63 g × Fin k

variable {g k j : ℕ} {Q : Type}

theorem card2 : Fintype.card (Pred63 g k j) = j * k * g ^ 2 := by
  simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_fun]
  ring

def flat : Struct70 g k j ≃ (Pred63 g k j → Fin 3) where
  toFun ω p := ω p.1 p.2.1 p.2.2
  invFun w i s l := w (i, s, l)

def fn78 (ω : Struct70 g k j) (c : Fin 3) : ℕ := #{p | flat ω p = c}

theorem eq_sum_abs_eq (ω : Struct70 g k j) (c : Fin 3) : fn78 ω c = ∑ i, ∑ s, #{l | ω i s l = c} := by
  simp only [fn78, card_filter, Fintype.sum_prod_type]
  rfl

def absEqLt_succ_of_leCard_le_univTrans_eq (ω : Struct70 g k j) (i : Fin j) : structImpFinImpFin g k := fun s c =>
  ⟨#{l | ω i s l = c}, Nat.lt_succ_of_le ((card_le_univ _).trans_eq (Fintype.card_fin k))⟩

theorem absEq_mem_aux_iff (ω : Struct70 g k j) (A A' : ℕ) :
    absEqLt_succ_of_leCard_le_univTrans_eq ω ∈ aux25 g k j A A' ↔ fn78 ω 2 < A ∧ fn78 ω 1 < A' := by
  have h : ∀ i s, ∑ c, #{l | ω i s l = c} = k := fun i s => by
    rw [← card_eq_sum_card_fiberwise (t := univ) fun _ _ => mem_univ _, card_univ, Fintype.card_fin]
  simp [aux25, absEqLt_succ_of_leCard_le_univTrans_eq, eq_sum_abs_eq, h]

variable [Fintype Q] [DecidableEq Q] (L : Fin 3 → (NS3 → Q) → ℚ)

def value2 (ω : Struct70 g k j) (x : LabelledNetwork g → Fin j → Fin k → Q) : ℚ :=
  ∏ i, eqEq12 (fun s => fn212 L (ω i s)) fun e => x e i

theorem powerOf_fin_imp_eq (h : L 0 + L 1 + L 2 = fn91 Q) (x : LabelledNetwork g → Fin j → Fin k → Q) :
    powerOf j (fn107 g (Fin k → Q)) x = ∑ ω : Struct70 g k j, value2 L ω x := by
  rw [← eqEq_struct_eq_gt, fin_of_fin_imp L h, eqEq_eq_gt_of_eqEq_eq]
  simp only [powerOf, Finset.sum_apply, Fintype.prod_sum, value2]

theorem zero_eq_sum2 (τ : structImpFinImpFin g k) : fn246 L τ = ∑ w : Struct63 g → Fin k → Fin 3,
    if ∀ s c, #{l | w s l = c} = τ s c then eqEq12 fun s => fn212 L (w s) else 0 := by
  simp only [fn246, fin_abs_eq_zero]
  rw [eqEq_eq_gt_of_eqEq_eq]
  refine sum_congr rfl fun w _ => ?_
  rw [eqEq_eq_gt_zero]

theorem aux_eq_gt_fin (τ : Fin j → structImpFinImpFin g k) (x : LabelledNetwork g → Fin j → Fin k → Q) :
    aux3 (X := fun _ _ => Fin k → Q) (fun i => fn246 L (τ i)) x =
      ∑ ω : Struct70 g k j, if absEqLt_succ_of_leCard_le_univTrans_eq ω = τ then value2 L ω x else 0 := by
  simp only [aux3, zero_eq_sum2, Finset.sum_apply, Fintype.prod_sum, ite_apply, Pi.zero_apply,
    Fintype.prod_ite_zero, value2]
  refine sum_congr rfl fun ω _ => ?_
  congr 1
  simp only [funext_iff, absEqLt_succ_of_leCard_le_univTrans_eq, Fin.ext_iff]

theorem sum_mem_aux_eq (A A' : ℕ) (x : LabelledNetwork g → Fin j → Fin k → Q) :
    ∑ τ ∈ aux25 g k j A A', aux3 (X := fun _ _ => Fin k → Q) (fun i => fn246 L (τ i)) x =
      ∑ ω : Struct70 g k j, if fn78 ω 2 < A ∧ fn78 ω 1 < A' then value2 L ω x else 0 := by
  simp only [aux_eq_gt_fin]
  rw [sum_comm]
  simp only [sum_ite_eq, absEq_mem_aux_iff]

theorem eq350 (ω : Struct70 g k j) (x : LabelledNetwork g → Fin j → Fin k → Q) :
    value2 L ω x = ∑ E : Fin j → Pred58 g → Fin k → Q, if ∀ i p, E i (oneLastZero p) = x p i then
      ∏ p : Pred63 g k j, L (flat ω p) (fun l => E p.1 (oneSuccOne p.2.1 l) p.2.2) else 0 := by
  simp only [value2, eqEq12, Fintype.prod_sum, Fintype.prod_ite_zero, Fintype.prod_prod_type, fn212]
  refine sum_congr rfl fun E _ => ?_
  congr

variable {L} {e b : ℝ}

theorem sum_struct_le_value2 (h : Struct42 L e b) (A : ℕ) (x : LabelledNetwork g → Fin j → Fin k → Q) :
    ∃ n : ℤ, ∑ ω : Struct70 g k j, (if A ≤ fn78 ω 2 then value2 L ω x else 0) = 2 ^ A * n := by
  have hs : ∀ z, ∃ n : ℤ, L 0 z + L 1 z + L 2 z = n := fun z => by
    refine ⟨if ∀ i, z (i, true) = z (i, false) then 1 else 0, (congrFun h.sum z).trans ?_⟩
    rw [fn91]
    split_ifs <;> simp
  suffices H : ∑ ω : Struct70 g k j, (if A ≤ fn78 ω 2 then value2 L ω x else 0) ∈ AddSubgroup.zmultiples (2 ^ A : ℚ) by
    obtain ⟨n, hn⟩ := H
    exact ⟨n, by rw [← hn, mul_comm]; exact zsmul_eq_mul ..⟩
  have hswap : ∑ ω : Struct70 g k j, (if A ≤ fn78 ω 2 then value2 L ω x else 0) =
      ∑ E : Fin j → Pred58 g → Fin k → Q, if ∀ i p, E i (oneLastZero p) = x p i then
        ∑ w : Pred63 g k j → Fin 3, (if A ≤ #{p | w p = 2} then
          ∏ p : Pred63 g k j, L (w p) (fun l => E p.1 (oneSuccOne p.2.1 l) p.2.2) else 0) else 0 := by
    simp only [eq350, ← flat.sum_comp, Finset.ite_sum_zero]
    rw [sum_comm]
    refine sum_congr rfl fun E _ => sum_congr rfl fun ω _ => ?_
    rw [fn78, ← ite_and, ← ite_and]
    exact if_congr and_comm rfl rfl
  rw [hswap]
  refine sum_mem fun E _ => ?_
  split_ifs
  · exact fin_le_abs_eq (fun (p : Pred63 g k j) c => L c fun l => E p.1 (oneSuccOne p.2.1 l) p.2.2) (fun _ => hs _)
      (fun _ => h.even _) A
  · exact zero_mem _

theorem Struct42.zero_le29 (h : Struct42 L e b) : 0 ≤ e := (sum_nonneg fun _ _ => abs_nonneg _).trans h.small

theorem abs_value2_abs_le (h : Struct42 L e b) {A' : ℕ} {ω : Struct70 g k j} (hω : A' ≤ fn78 ω 1)
    (x : LabelledNetwork g → Fin j → Fin k → Q) : |(value2 L ω x : ℝ)| ≤ e ^ A' * b ^ (j * k * g ^ 2 - A') := by
  have he := Struct42.zero_le29 h
  have hb := h.one_le
  obtain ⟨S, hS, rfl⟩ := exists_subset_card_eq hω
  have hnorm : ∀ p, ∑ z, |(L (flat ω p) z : ℝ)| ≤ if p ∈ S then e else b := by
    intro p
    split_ifs with hp
    · rw [(mem_filter.1 (hS hp)).2]; exact h.small
    · generalize flat ω p = c
      fin_cases c
      exacts [h.first, h.small.trans (h.le_one.trans hb), h.last]
  calc |(value2 L ω x : ℝ)| ≤ ∏ i, ∏ s, ∑ z, |(fn212 L (ω i s) z : ℝ)| := by
        rw [value2, Rat.cast_prod, abs_prod]
        exact prod_le_prod₀ (fun _ _ => abs_nonneg _) fun i _ => abs_eqEq_abs_le_prod_sum_abs _ _
    _ = ∏ p, ∑ z, |(L (flat ω p) z : ℝ)| := by
        simp only [sum_abs_eq_prod, Fintype.prod_prod_type]
        rfl
    _ ≤ ∏ p, if p ∈ S then e else b := prod_le_prod₀ (fun _ _ => by positivity) fun p _ => hnorm p
    _ = e ^ #S * b ^ (j * k * g ^ 2 - #S) := by
        rw [prod_ite, prod_const, prod_const, filter_mem_eq_inter, univ_inter, ← card2, ← card_compl]
        congr 3
        ext p
        simp

theorem aux257 (h : Struct42 L e b) (A A' : ℕ) (x : LabelledNetwork g → Fin j → Fin k → Q) :
    |((∑ ω : Struct70 g k j, if fn78 ω 2 < A ∧ A' ≤ fn78 ω 1 then value2 L ω x else 0 : ℚ) : ℝ)| ≤
      3 ^ (j * k * g ^ 2) * e ^ A' * b ^ (j * k * g ^ 2 - A') := by
  have he := Struct42.zero_le29 h
  have hb := zero_le_one.trans h.one_le
  have hcard : Fintype.card (Struct70 g k j) = 3 ^ (j * k * g ^ 2) := by
    rw [Fintype.card_congr flat, Fintype.card_fun, Fintype.card_fin, card2]
  rw [Rat.cast_sum]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul _ _ (e ^ A' * b ^ (j * k * g ^ 2 - A')) ?_).trans_eq ?_)
  · intro ω _
    split_ifs with hω
    · exact abs_value2_abs_le h hω.2 x
    · rw [Rat.cast_zero, abs_zero]; positivity
  · rw [card_univ, hcard, nsmul_eq_mul, ← mul_assoc]
    norm_cast

theorem aux294 (h : Struct42 L e b) (g k j A A' : ℕ) (θ : ℝ) :
    ∃ (θ₁ : ℝ) (Z : (LabelledNetwork g → Fin j → Fin k → Q) → ℤ), ∀ x,
      |θ * powerOf j (fn107 g (Fin k → Q)) x -
        θ₁ * ∑ τ ∈ aux25 g k j A A', (aux3 (X := fun _ _ => Fin k → Q) (fun i => fn246 L (τ i)) x : ℝ) - Z x| ≤
      1 / 2 ^ A + 3 ^ (j * k * g ^ 2) * e ^ A' * b ^ (j * k * g ^ 2 - A') := by
  obtain ⟨m, t, h6, x2, hθ⟩ := aux265 θ A
  choose n hn using fun x : LabelledNetwork g → Fin j → Fin k → Q => sum_struct_le_value2 h A x
  have hu : ∀ x : LabelledNetwork g → Fin j → Fin k → Q, ∃ u : ℤ, powerOf j (fn107 g (Fin k → Q)) x = u ∧ |(u : ℝ)| ≤ 1 := by
    intro x
    rw [powerOf_eq_true_eq]
    split_ifs
    exacts [⟨1, by simp⟩, ⟨0, by simp⟩]
  choose u hu hu1 using hu
  refine ⟨t / 2 ^ A, fun x => m * u x + t * n x, fun x => ?_⟩
  have x3 := aux257 h A A' x
  rw [← Rat.cast_sum, sum_mem_aux_eq]
  set imp4 := ∑ ω : Struct70 g k j, if fn78 ω 2 < A ∧ fn78 ω 1 < A' then value2 L ω x else 0 with hkp
  set relDim := ∑ ω : Struct70 g k j, if fn78 ω 2 < A ∧ A' ≤ fn78 ω 1 then value2 L ω x else 0 with hdr
  have h8 : (u x : ℚ) = 2 ^ A * n x + imp4 + relDim := by
    rw [← hu, powerOf_fin_imp_eq L h.sum, ← hn, hkp, hdr, ← sum_add_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun ω _ => ?_
    by_cases h2 : A ≤ fn78 ω 2 <;> by_cases h1 : A' ≤ fn78 ω 1 <;> simp only [← not_le, h1, h2] <;> simp
  have h9 : (imp4 : ℝ) = u x - 2 ^ A * n x - relDim := by
    have : ((u x : ℚ) : ℝ) = ((2 ^ A * n x + imp4 + relDim : ℚ) : ℝ) := congrArg _ h8
    push_cast at this
    linarith
  have fn99 : θ * ((powerOf j (fn107 g (Fin k → Q)) x : ℚ) : ℝ) - t / 2 ^ A * (imp4 : ℝ) - ((m * u x + t * n x : ℤ) : ℝ) =
      (θ - m - t / 2 ^ A) * u x + t / 2 ^ A * relDim := by
    rw [hu, h9]
    push_cast
    field_simp
    ring
  rw [fn99]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (hu1 x)).trans hθ
  · rw [abs_mul, abs_of_nonneg h6]
    exact (mul_le_of_le_one_left (abs_nonneg _) x2).trans x3

end finAddFinFinOption.NSMemEqZero

end CoreLib
