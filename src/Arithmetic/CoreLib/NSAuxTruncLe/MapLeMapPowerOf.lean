module

public import Arithmetic.CoreLib.Closed.LimUnderAtTopEqGtPow
public import Arithmetic.CoreLib.NSBotEqZero.WindowEqShiftSub
public import Arithmetic.CoreLib.LatticeSystemRelFintypeSubImp.RelEqRel

@[expose] public section

open scoped ENNReal
noncomputable section
namespace CoreLib.NSAuxTruncLe
open LatticeSystem LatticeSystem.Sub Closed2
variable {T : Closed2} {ι κ : Type} [Fintype ι] [Fintype κ] {I I' Y Y' : T.Sub ι} {q : ℝ}

theorem map_add_le_map {R : Type} [CommRing R] {M : LatticeSystem.{0} R} (t t' : Matrix κ ι R) (S : M.Sub ι) :
    S.map (t + t') ≤ S.map t ⊔ S.map t' := by
  rintro _ ⟨x, hx, rfl⟩
  exact mem_one_iff_exists_mem_one_exists.2 ⟨_, ⟨x, hx, rfl⟩, _, ⟨x, hx, rfl⟩, (actOn_add_eq_actOn_add_actOn t t' x).symm⟩

theorem map_le_map_powerOf {ℓ : ℕ} (hT : T.FintypeDecidableEqMem ℓ) {c : ℤ} (hc : c ≠ 0) {t t' : Matrix κ ι ℤ}
    (h : ∀ k i, c ∣ t k i - t' k i) (hY : Y ≤ T.o.pow ι) :
    Y.map t ≤ Y.map t' ⊔ T.powerOf (padicValInt ℓ c) (T.o.pow κ) := by
  classical
  choose s hs using h
  have e : t = t' + (c • (1 : Matrix κ κ ℤ)) * Matrix.of s := by
    rw [Matrix.smul_mul, Matrix.one_mul]
    ext k i
    simp [← hs k i]
  rw [← hT _ mem54 c hc, e]
  refine (map_add_le_map _ _ _).trans (sup_le_sup_left ?_ _)
  rw [← map_eq_map_mul]
  exact map_le_map2 _ ((map_le_map2 _ hY).trans (pow_map_le_pow _ _))

theorem rel_powerOf_add_rel (hI : T.MemAndLe I) (hY : Y ≤ I) (hq : 0 ≤ q) :
    T.rel I (Y ⊔ T.powerOf q I) + T.rel Y (T.powerOf q (T.o.pow ι)) = ENNReal.ofReal (q * T.fn262 I) := by
  have e : T.rel Y (T.powerOf q (T.o.pow ι)) = T.rel Y (T.powerOf q I) :=
    T.rel_eq_rel9 (by rw [← hI.2.2 q hq, ← inf_assoc, inf_eq_left.2 hY])
  rw [e, ← T.rel_eq_rel8 Y, ← T.rel_add le_sup_right (sup_le hY (NSBotEqZero2.powerOf_le hI hq)),
    NSBotEqZero2.rel_powerOf_eq_ofReal_mul hI hq]

theorem rel_powerOf_eq_rel (hI : T.MemAndLe I) (hI' : T.MemAndLe I') (hr : T.fn262 I = T.fn262 I') (hY : Y ≤ I) (hY' : Y' ≤ I')
    (hq : 0 ≤ q) (h : Y ⊔ T.powerOf q (T.o.pow ι) = Y' ⊔ T.powerOf q (T.o.pow ι)) :
    T.rel I (Y ⊔ T.powerOf q I) = T.rel I' (Y' ⊔ T.powerOf q I') := by
  have e := rel_powerOf_add_rel hI hY hq
  have e' := rel_powerOf_add_rel hI' hY' hq
  have fin : T.rel Y' (T.powerOf q (T.o.pow ι)) ≠ ∞ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top (le_add_self.trans e'.le)
  rw [← T.rel_eq_rel8 Y (T.powerOf q (T.o.pow ι)), h, T.rel_eq_rel8, hr, ← e'] at e
  exact (ENNReal.add_left_inj fin).1 e

theorem rel_powerOf_mul_le (hI : I ∈ T.C ι) (hY : Y ∈ T.C ι) (hq : 0 ≤ q) (n : ℕ) :
    T.rel I (Y ⊔ T.powerOf (n * q) I) ≤ n * T.rel I (Y ⊔ T.powerOf q I) := by
  induction n with
  | zero => simp [T.rel2, powerOf_zero_eq2 hI]
  | succ n ih =>
    have eqGt8 : T.rel (Y ⊔ T.powerOf (n * q) I) (Y ⊔ T.powerOf ((n + 1 : ℕ) * q) I) ≤ T.rel I (Y ⊔ T.powerOf q I) := by
      have hC : Y ⊔ T.powerOf q I ∈ T.C ι := (T.C ι).sup_mem hY (T.fintypeMemPowerOf _ _ hI)
      rw [T.rel_eq_rel6 le_sup_left, ← rel_powerOf_eq (n * q) hI hC, powerOf_eq_powerOf _ hY (T.fintypeMemPowerOf _ _ hI), ← powerOf_add_powerOf _ _ hI,
        Nat.cast_succ, add_one_mul]
      exact T.rel_le_rel3 _ (sup_le_sup_right (T.zeroLeImpFintypeMem _ (by positivity) Y hY) _)
    refine (T.rel_le_rel_add_rel _ (Y ⊔ T.powerOf (n * q) I) _).trans ?_
    rw [Nat.cast_succ (R := ℝ≥0∞), add_one_mul]
    exact add_le_add ih eqGt8

theorem rel_add_ofReal_mul {H : ℕ → T.Sub ι} (pure : ∀ i, T.MemAndLe (H i)) (mono : ∀ i, H i ≤ H (i + 1))
    {Z : T.Sub ι} (h₀ : H 0 ≤ Z) (hq : 0 ≤ q) (step : ∀ i, T.powerOf q (H (i + 1)) ≤ H i ⊔ Z) (n : ℕ) :
    T.rel (H n) Z + ENNReal.ofReal (q * T.fn262 (H 0)) ≤ ENNReal.ofReal (q * T.fn262 (H n)) := by
  induction n with
  | zero => rw [T.rel2 h₀, zero_add]
  | succ n ih =>
    have eqGt8 := rel_powerOf_add_rel (pure (n + 1)) (mono n) hq
    rw [NSBotEqZero2.rel_window_eq_ofReal (pure n) hq] at eqGt8
    have h₁ : T.rel (H (n + 1)) (H n ⊔ Z) ≤ T.rel (H (n + 1)) (H n ⊔ T.powerOf q (H (n + 1))) :=
      T.rel_le_rel3 _ (sup_le le_sup_left (step n))
    have h₂ := T.rel_le_rel_add_rel (H (n + 1)) (H n ⊔ Z) Z
    rw [T.rel_eq_rel8] at h₂
    calc _ ≤ T.rel (H (n + 1)) (H n ⊔ Z) + T.rel (H n) Z + _ := add_le_add h₂ le_rfl
      _ = T.rel (H (n + 1)) (H n ⊔ Z) + (T.rel (H n) Z + _) := add_assoc _ _ _
      _ ≤ _ := (add_le_add h₁ ih).trans eqGt8.le

end CoreLib.NSAuxTruncLe
