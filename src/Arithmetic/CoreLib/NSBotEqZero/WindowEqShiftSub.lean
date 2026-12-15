module

public import Arithmetic.CoreLib.Closed.EqMapAddPullbackBotImports
public import Arithmetic.CoreLib.FinSystem.FintypeSubImpImports

@[expose] public section

open scoped ENNReal
noncomputable section
namespace CoreLib.NSBotEqZero2
open LatticeSystem LatticeSystem.Sub
variable (T : Closed2) {ι κ : Type} [Fintype ι] [Fintype κ]

abbrev window (φ : ℝ) (ι : Type) [Fintype ι] : T.toLatticeSystem.Sub ι := T.powerOf φ (T.o.pow ι)

theorem shift_zero_eq (A : T.L ι) : T.shift 0 ι A = A :=
  (T.shift 0 ι).injective (by rw [← T.shift_add, add_zero])
theorem mem54 : T.o.pow ι ∈ T.C ι := T.fintypeLe ι (T.mem_unit ι)
theorem window_eq_shift_sub (φ : ℝ) : window T φ ι = (T.shift (-φ) ι ⟨_, T.mem_unit ι⟩).1 := T.fintypePowerOfOne φ ⟨_, T.mem_unit ι⟩
theorem powerOf_window_eq_window (ϑ φ : ℝ) : T.powerOf ϑ (window T φ ι) = window T (ϑ + φ) ι := by
  rw [window_eq_shift_sub, window_eq_shift_sub, T.fintypePowerOfOne, ← T.shift_add, neg_add]
theorem window_le_window {φ φ' : ℝ} (h : φ ≤ φ') : window T φ' ι ≤ window T φ ι := by
  have := (T.shift (-φ') ι).monotone (show (⟨_, T.mem_unit ι⟩ : T.L ι) ≤ T.shift (φ' - φ) ι ⟨_, T.mem_unit ι⟩ from
    (T.fintypeZeroLe (φ' - φ) ι (sub_nonneg.2 h)).1)
  rw [← T.shift_add, show -φ' + (φ' - φ) = -φ by ring] at this
  rw [window_eq_shift_sub, window_eq_shift_sub]
  exact this
theorem rel_pow_window_eq {φ : ℝ} (h : 0 ≤ φ) : T.rel (T.o.pow ι) (window T φ ι) = ENNReal.ofReal (φ * Fintype.card ι) := by
  have := T.fintypeRelShift φ ι ⟨_, T.mem_unit ι⟩ (T.shift (-φ) ι ⟨_, T.mem_unit ι⟩)
  rw [← T.shift_add, add_neg_cancel, shift_zero_eq, (T.fintypeZeroLe φ ι h).2] at this
  rw [window_eq_shift_sub, this]

variable {T}
theorem rel_eq_iSup_rel_window {X Y : T.toLatticeSystem.Sub ι} (hX : X ∈ T.C ι) (hY : Y ∈ T.C ι) :
    T.rel X Y = ⨆ φ : ℝ, T.rel (X ⊔ window T φ ι) (Y ⊔ window T φ ι) := by
  refine le_antisymm ?_ (iSup_le fun φ => T.rel_le_rel4 _ _ _)
  rw [T.field63 X hX Y hY]
  refine iSup_le fun n => le_iSup_of_le (n : ℝ) (le_of_eq ?_)
  rw [← T.rel_eq_rel8 (X ⊔ _), sup_sup_distrib_right X Y]
theorem le272 {X Y : T.toLatticeSystem.Sub ι} (hX : X ∈ T.C ι) (hY : Y ∈ T.C ι)
    (h : ∀ φ : ℝ, 0 ≤ φ → X ≤ Y ⊔ window T φ ι) : X ≤ Y := by
  refine T.strict ?_
  rw [T.field63 X hX Y hY]
  exact le_zero_iff.1 (iSup_le fun n =>
    (T.rel2 (sup_le (sup_le (h n n.cast_nonneg) le_sup_left) le_sup_right)).le)
theorem eq305 {X Y : T.toLatticeSystem.Sub ι} (hX : X ∈ T.C ι) (hY : Y ∈ T.C ι)
    (h : ∀ φ : ℝ, X ⊔ window T φ ι = Y ⊔ window T φ ι) : X = Y :=
  le_antisymm (le272 hX hY fun φ _ => h φ ▸ le_sup_left) (le272 hY hX fun φ _ => h φ ▸ le_sup_left)
theorem powerOf_window_eq_shift (ϑ φ : ℝ) {X : T.toLatticeSystem.Sub ι} (hX : X ∈ T.C ι) :
    T.powerOf ϑ X ⊔ window T φ ι = (T.shift (-ϑ) ι ⟨_, T.fintypeMemPowerOfPowMem (φ - ϑ) X hX⟩).1 :=
  (T.powerOfEq ϑ φ X hX).trans (T.fintypePowerOfOne ϑ ⟨_, T.fintypeMemPowerOfPowMem (φ - ϑ) X hX⟩)
theorem rel_powerOf_eq (ϑ : ℝ) {X Y : T.toLatticeSystem.Sub ι} (hX : X ∈ T.C ι) (hY : Y ∈ T.C ι) :
    T.rel (T.powerOf ϑ X) (T.powerOf ϑ Y) = T.rel X Y := by
  rw [rel_eq_iSup_rel_window (T.fintypeMemPowerOf ϑ X hX) (T.fintypeMemPowerOf ϑ Y hY), rel_eq_iSup_rel_window hX hY,
    ← (Equiv.subRight ϑ).iSup_comp (g := fun φ => T.rel (X ⊔ window T φ ι) (Y ⊔ window T φ ι))]
  refine iSup_congr fun φ => ?_
  rw [powerOf_window_eq_shift ϑ φ hX, powerOf_window_eq_shift ϑ φ hY, T.fintypeRelShift]
  rfl
theorem powerOf_le_powerOf_iff_le (ϑ : ℝ) {X Y : T.toLatticeSystem.Sub ι} (hX : X ∈ T.C ι) (hY : Y ∈ T.C ι) :
    T.powerOf ϑ X ≤ T.powerOf ϑ Y ↔ X ≤ Y :=
  ⟨fun h => T.strict (by rw [← rel_powerOf_eq ϑ hX hY, T.rel2 h]),
    fun h => T.strict (by rw [rel_powerOf_eq ϑ hX hY, T.rel2 h])⟩
theorem powerOf_bot_sub_eq_bot (ϑ : ℝ) : T.powerOf ϑ (⊥ : T.toLatticeSystem.Sub ι) = ⊥ :=
  eq305 (T.fintypeMemPowerOf ϑ _ (T.bot_mem' ι)) (T.bot_mem' ι) fun φ => by
    rw [T.powerOfEq ϑ φ _ (T.bot_mem' ι), bot_sup_eq, bot_sup_eq, powerOf_window_eq_window, add_sub_cancel]
theorem powerOf_eq_powerOf3 (ϑ h6 : ℝ) {X : T.toLatticeSystem.Sub ι} (hX : X ∈ T.C ι) : T.powerOf ϑ (T.powerOf h6 X) = T.powerOf (ϑ + h6) X :=
  eq305 (T.fintypeMemPowerOf _ _ (T.fintypeMemPowerOf _ _ hX)) (T.fintypeMemPowerOf _ _ hX) fun φ => by
    rw [T.powerOfEq ϑ φ _ (T.fintypeMemPowerOf _ _ hX), powerOf_window_eq_shift h6 _ hX, T.fintypePowerOfOne, ← T.shift_add, powerOf_window_eq_shift _ _ hX]
    simp only [neg_add, sub_sub]
theorem window_map_le_window (t : Matrix κ ι ℤ) (φ : ℝ) : (window T φ ι).map t ≤ window T φ κ := by
  have := T.fintypeMatrix4 (-φ) t ⟨_, T.mem_unit ι⟩ ⟨_, T.mem_unit κ⟩
  simp only [sup_eq_right.2 (pow_map_le_pow t T.o)] at this
  rw [window_eq_shift_sub, window_eq_shift_sub]
  exact le_sup_left.trans this.ge
theorem powerOf_map_eq_powerOf_map (ϑ : ℝ) (t : Matrix κ ι ℤ) {X : T.toLatticeSystem.Sub ι} (hX : X ∈ T.C ι) :
    T.powerOf ϑ (X.map t) = (T.powerOf ϑ X).map t :=
  eq305 (T.fintypeMemPowerOf _ _ (T.fintypeMatrixMemMapMem t X hX)) (T.fintypeMatrixMemMapMem t _ (T.fintypeMemPowerOf _ _ hX)) fun φ => by
    have e : ∀ (ψ : ℝ) (Z : T.toLatticeSystem.Sub ι), (Z ⊔ window T ψ ι).map t ⊔ window T ψ κ = Z.map t ⊔ window T ψ κ := fun ψ Z => by
      rw [Sub.map3, sup_assoc, sup_eq_right.2 (window_map_le_window t ψ)]
    have := T.fintypeMatrix4 (-ϑ) t ⟨_, T.fintypeMemPowerOfPowMem (φ - ϑ) X hX⟩ (T.shift (-(φ - ϑ)) κ ⟨_, T.mem_unit κ⟩)
    rw [← powerOf_window_eq_shift ϑ φ hX, ← T.shift_add, show -ϑ + -(φ - ϑ) = -φ by ring, ← window_eq_shift_sub T φ, e] at this
    rw [powerOf_window_eq_shift ϑ φ (T.fintypeMatrixMemMapMem t X hX), ← this]
    simp only [← window_eq_shift_sub, e]

theorem rel_window_ne {X : T.toLatticeSystem.Sub ι} (hX : T.MemAndLe X) {φ : ℝ} (h : 0 ≤ φ) : T.rel X (window T φ ι) ≠ ∞ :=
  ne_top_of_le_ne_top ENNReal.ofReal_ne_top ((T.rel_le_rel7 hX.2.1 _).trans (rel_pow_window_eq T h).le)
theorem rel_powerOf_eq_rel_window {X : T.toLatticeSystem.Sub ι} (hX : T.MemAndLe X) {φ : ℝ} (h : 0 ≤ φ) :
    T.rel X (T.powerOf φ X) = T.rel X (window T φ ι) := by rw [← hX.2.2 φ h, T.fintypeSubRelEqRel]
theorem powerOf_le {X : T.toLatticeSystem.Sub ι} (hX : T.MemAndLe X) {φ : ℝ} (h : 0 ≤ φ) : T.powerOf φ X ≤ X :=
  hX.2.2 φ h ▸ inf_le_left
theorem eq_mul_one2 {l : ℝ → ℝ} (h6 : ∀ a b, 0 ≤ a → 0 ≤ b → l (a + b) = l a + l b)
    (hpos : ∀ a, 0 ≤ a → 0 ≤ l a) {a : ℝ} (ha : 0 ≤ a) : l a = a * l 1 := by
  have h0 : l 0 = 0 := by simpa using h6 0 0 le_rfl le_rfl
  have hn : ∀ (n : ℕ) b, 0 ≤ b → l (n * b) = n * l b := fun n b hb => by
    induction n with
    | zero => simpa using h0
    | succ n ih => rw [Nat.cast_succ, add_one_mul, h6 _ _ (by positivity) hb, ih, add_one_mul]
  have mono : ∀ b c, 0 ≤ b → b ≤ c → l b ≤ l c := fun b c hb hbc => by
    have := h6 b (c - b) hb (sub_nonneg.2 hbc)
    rw [add_sub_cancel] at this
    linarith [hpos (c - b) (sub_nonneg.2 hbc)]
  have key : ∀ n : ℕ, n * |l a - a * l 1| ≤ l 1 := fun n => by
    have hna : 0 ≤ n * a := by positivity
    have h₁ := Nat.floor_le hna
    have h₂ := (Nat.lt_floor_add_one (n * a)).le
    have h₃ := mono _ _ (Nat.cast_nonneg _) h₁
    have h₄ := mono _ _ hna h₂
    have h₅ := hn ⌊n * a⌋₊ 1 zero_le_one
    have h₆ := h6 (⌊n * a⌋₊ : ℝ) 1 (Nat.cast_nonneg _) zero_le_one
    have h₇ := hpos 1 zero_le_one
    rw [mul_one] at h₅
    rw [hn n a ha] at h₃ h₄
    rw [← abs_of_nonneg (Nat.cast_nonneg n : (0 : ℝ) ≤ n), ← abs_mul, abs_le]
    constructor <;> nlinarith [mul_le_mul_of_nonneg_right h₁ h₇, mul_le_mul_of_nonneg_right h₂ h₇]
  by_contra h8
  obtain ⟨n, hlt⟩ := exists_nat_gt (l 1 / |l a - a * l 1|)
  exact (key n).not_gt ((div_lt_iff₀ (abs_pos.2 (sub_ne_zero.2 h8))).1 hlt)
theorem rel_window_eq_ofReal {X : T.toLatticeSystem.Sub ι} (hX : T.MemAndLe X) {φ : ℝ} (h : 0 ≤ φ) :
    T.rel X (window T φ ι) = ENNReal.ofReal (φ * T.fn262 X) := by
  have := eq_mul_one2 (l := fun a => (T.rel X (window T a ι)).toReal) (fun a b ha hb => ?_)
    (fun _ _ => ENNReal.toReal_nonneg) h
  · rw [Closed2.fn262, ← this, ENNReal.ofReal_toReal (rel_window_ne hX h)]
  · have hle : T.powerOf (a + b) X ≤ T.powerOf a X := by
      rw [← powerOf_eq_powerOf3 a b hX.1]
      exact (powerOf_le_powerOf_iff_le a (T.fintypeMemPowerOf _ _ hX.1) hX.1).2 (powerOf_le hX hb)
    rw [← ENNReal.toReal_add (rel_window_ne hX ha) (rel_window_ne hX hb), ← rel_powerOf_eq_rel_window hX ha,
      ← rel_powerOf_eq_rel_window hX hb, ← rel_powerOf_eq_rel_window hX (add_nonneg ha hb), T.rel_add hle (powerOf_le hX ha),
      ← powerOf_eq_powerOf3 a b hX.1, rel_powerOf_eq a hX.1 (T.fintypeMemPowerOf _ _ hX.1)]
theorem rel_powerOf_eq_ofReal_mul {X : T.toLatticeSystem.Sub ι} (hX : T.MemAndLe X) {φ : ℝ} (h : 0 ≤ φ) :
    T.rel X (T.powerOf φ X) = ENNReal.ofReal (φ * T.fn262 X) := by rw [rel_powerOf_eq_rel_window hX h, rel_window_eq_ofReal hX h]
theorem eq281 {X Y : T.toLatticeSystem.Sub ι} (hX : T.MemAndLe X) (hY : T.MemAndLe Y) (h : X ≤ Y) (hr : T.fn262 X = T.fn262 Y) :
    X = Y := by
  refine le_antisymm h (le272 hY.1 hX.1 fun φ hφ => T.strict ?_)
  have e := T.rel_add (le_sup_right : window T φ ι ≤ X ⊔ window T φ ι) (sup_le_sup_right h (window T φ ι))
  rw [T.rel_eq_rel8, T.rel_eq_rel8, rel_window_eq_ofReal hX hφ, rel_window_eq_ofReal hY hφ, hr] at e
  have e' : T.rel (Y ⊔ window T φ ι) (X ⊔ window T φ ι) = 0 :=
    (ENNReal.add_left_inj ENNReal.ofReal_ne_top).1 (by rw [← e, zero_add])
  exact le_zero_iff.1 ((T.rel_le_rel7 le_sup_left _).trans e'.le)
theorem memAnd_bot_sub_bot_sub : T.MemAndLe (⊥ : T.toLatticeSystem.Sub ι) :=
  ⟨T.bot_mem' ι, bot_le, fun ϑ _ => by rw [bot_inf_eq, powerOf_bot_sub_eq_bot]⟩
theorem bot_eq_zero : T.fn262 (⊥ : T.toLatticeSystem.Sub ι) = 0 := by rw [Closed2.fn262, T.rel2 bot_le, ENNReal.toReal_zero]
theorem memAnd_pow_pow : T.MemAndLe (T.o.pow ι) :=
  ⟨mem54 T, le_rfl, fun ϑ h => inf_eq_right.2 <| by
    have := window_le_window T (ι := ι) h
    rwa [window_eq_shift_sub T 0, neg_zero, shift_zero_eq] at this⟩
theorem pow_eq_card : T.fn262 (T.o.pow ι) = Fintype.card ι := by
  rw [Closed2.fn262, rel_pow_window_eq T zero_le_one, one_mul, ENNReal.toReal_ofReal (Nat.cast_nonneg _)]
theorem rel_map_powerOf_map (t : Matrix κ ι ℤ) {X : T.toLatticeSystem.Sub ι} (hX : T.MemAndLe X) (hK : T.MemAndLe (X ⊓ pullback t ⊥))
    {ϑ : ℝ} (h : 0 ≤ ϑ) : T.rel (X.map t) (T.powerOf ϑ (X.map t)) + ENNReal.ofReal (ϑ * T.fn262 (X ⊓ pullback t ⊥)) =
      ENNReal.ofReal (ϑ * T.fn262 X) := by
  rw [powerOf_map_eq_powerOf_map ϑ t hX.1, ← rel_powerOf_eq_ofReal_mul hX h, T.rel_eq_rel_map t (powerOf_le hX h),
    ← rel_window_eq_ofReal hK h, ← hX.2.2 ϑ h]
  congr 1
  exact T.rel_eq_rel9 (by rw [← inf_assoc, inf_right_comm X _ X, inf_idem])

end CoreLib.NSBotEqZero2
