module

public import Arithmetic.CoreLib.Counting.FintypeZeroIsValidImpLeLeImp

@[expose] public section

namespace CoreLib.Counting.NSAux
open Finset NSExistsFinsetLe Classical
open NSAux31 (BoolCube)
open W (F)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section

variable {D : Type} [Fintype D] {hyp : FintypeZeroPred → AbbrevTriEq → ℕ → Prop}

structure ResetMulAdd (c q C : ℕ) : Prop where
  reset : 2 * c + 412 ≤ q
  eq : C = 2 * 2 ^ q + c * (c + 8)

namespace ResetMulAdd
variable {c q C : ℕ} (h : ResetMulAdd c q C)
include h

lemma pow_le_pow4 : 2 * 2 ^ q ≤ C := h.eq ▸ Nat.le_add_right _ _
lemma mul_add_mul_le_mul : c * (c + 8) ≤ C := h.eq ▸ Nat.le_add_left _ _
lemma le282 : q ≤ C := by
  have := Nat.lt_two_pow_self (n := q)
  have := h.pow_le_pow4
  omega
lemma add_le_add6 : c + 8 ≤ C := by
  have := h.reset
  have := h.le282
  omega
lemma zero_lt_pow4 (I : ℕ) : 0 < C ^ I := Nat.pow_pos (lt_of_lt_of_le (by omega) h.add_le_add6)

lemma le_mul_mul_add (K : ℕ) : c * (K + 1) + 2 ≤ C * (K + 2) := by nlinarith [h.add_le_add6]

lemma mul_le6 (B : ℕ) : c * ((c + 8) * B) ≤ C * B := by
  rw [← mul_assoc]
  exact Nat.mul_le_mul_right _ h.mul_add_mul_le_mul

lemma add_pow_le_mul_add_pow {z : ℕ} [Fact (2 ≤ z)] (Γ : Struct51 (Fin z) z) : (Γ.up q).S + z ^ C ≤ C * (Γ.S + z ^ C) := by
  have hz : z ^ q ≤ z ^ C := pow_le_pow11 h.le282
  have hq : 1 ≤ 2 ^ q := Nat.one_le_two_pow
  calc (Γ.up q).S + z ^ C = 2 ^ q * (Γ.S + z ^ q) + 1 * (0 + z ^ C) := by simp [Struct51.up, Struct51.fn65]
    _ ≤ 2 ^ q * (Γ.S + z ^ C) + 2 ^ q * (Γ.S + z ^ C) := by gcongr; exact Nat.zero_le _
    _ = 2 * 2 ^ q * (Γ.S + z ^ C) := by ring
    _ ≤ C * (Γ.S + z ^ C) := Nat.mul_le_mul_right _ h.pow_le_pow4

lemma le285 {z : ℕ} [Fact (2 ≤ z)] (Γ : Struct51 (Fin z) z) : Γ.fn65 c ≤ C * (Γ.S + z ^ C) := by
  have hq : c ≤ q := by have := h.reset; omega
  exact (le286 hq).trans ((Nat.le_add_right _ _).trans (h.add_pow_le_mul_add_pow Γ))

end ResetMulAdd

structure AddMulLe (𝒜 : FintypeZeroFinFintype) (C e I nR K n2 s B : ℕ) (x : ℝ) : Prop where
  addMulLe : 𝒜.k + e * I ≤ 𝒜.km
  load : C ^ I * (K + 2) ≤ 𝒜.z
  mulLtPow : C ^ I * n2 < 2 ^ s
  nodes : x ≤ B
  index : nR + C * I * B * 𝒜.z ≤ 𝒜.nb
  size : C ^ (I + 1) * B * (𝒜.Γ.S + 𝒜.z ^ C) ≤ 𝒜.nb
  mulLe : (C * 2 ^ I * (𝒜.z * 𝒜.σ₁) : ℕ) ≤ x

namespace AddMulLe
variable {𝒜 : FintypeZeroFinFintype} {c q C e I nR K n2 s B : ℕ} {x : ℝ} (hc : ResetMulAdd c q C)
  (sd : AddMulLe 𝒜 C e (I + 1) nR K n2 s B x)
include hc sd

omit sd in
lemma add_mul_add_mul_add_mul_le (z : ℕ) : nR + c * ((c + 8) * B) * z + C * I * B * z ≤ nR + C * (I + 1) * B * z :=
  calc nR + c * ((c + 8) * B) * z + C * I * B * z ≤ nR + C * B * z + C * I * B * z := by
        have := hc.mul_le6 B
        gcongr nR + ?_ * z + _
    _ = nR + C * (I + 1) * B * z := by ring

omit sd in
lemma pow_mul_le_pow_add_one_mul : C ^ I * (c * n2) ≤ C ^ (I + 1) * n2 := by
  rw [pow_succ, mul_assoc]
  gcongr
  exact (Nat.le_add_right _ _).trans hc.add_le_add6

lemma pow_mul_add_one_add_le : C ^ I * (c * (K + 1) + 2) ≤ 𝒜.z := by
  refine le_trans ?_ sd.load
  rw [pow_succ, mul_assoc]
  exact Nat.mul_le_mul_left _ (hc.le_mul_mul_add K)

lemma move (s' : ℕ) : LoadMulAdd 𝒜 c nR K n2 (s + s') ((c + 8) * B) x where
  load := by
    have := Nat.le_mul_of_pos_left (c * (K + 1) + 2) (hc.zero_lt_pow4 I)
    have := sd.pow_mul_add_one_add_le hc
    omega
  mulLtPow := ((Nat.le_mul_of_pos_left _ (hc.zero_lt_pow4 I)).trans (pow_mul_le_pow_add_one_mul hc)).trans_lt
    (sd.mulLtPow.trans_le (pow_le_pow12 (Nat.le_add_right _ _)))
  nodes := sd.nodes.trans (Nat.cast_le.2 (Nat.le_mul_of_pos_left _ (by omega)))
  index := (Nat.le_add_right _ _).trans ((add_mul_add_mul_add_mul_le hc _).trans sd.index)
  size :=
    calc c * ((c + 8) * B) * 𝒜.Γ.fn65 c ≤ C * B * (C * (𝒜.Γ.S + 𝒜.z ^ C)) :=
          Nat.mul_le_mul (hc.mul_le6 B) (hc.le285 _)
      _ = C ^ 2 * B * (𝒜.Γ.S + 𝒜.z ^ C) := by ring
      _ ≤ C ^ (I + 1 + 1) * B * (𝒜.Γ.S + 𝒜.z ^ C) := by
          gcongr
          exacts [le_trans (by omega) hc.add_le_add6, by omega]
      _ ≤ 𝒜.nb := sd.size
  mulLe := by
    refine le_trans (Nat.cast_le.2 (Nat.mul_le_mul_right _ ?_)) sd.mulLe
    exact ((Nat.le_add_right _ _).trans hc.add_le_add6).trans (Nat.le_mul_of_pos_right _ (by positivity))

lemma aux29 : AddMulLe ((𝒜.next e).up q) C e I (nR + c * ((c + 8) * B) * 𝒜.z) (c * (K + 1)) (c * n2) s B (x / 2) where
  addMulLe := by simpa only [mul_add_one, add_assoc, add_comm e] using sd.addMulLe
  load := pow_mul_add_one_add_le (𝒜 := 𝒜) hc sd
  mulLtPow := (pow_mul_le_pow_add_one_mul hc).trans_lt sd.mulLtPow
  nodes := by
    have hx : 0 ≤ x := (Nat.cast_nonneg _).trans sd.mulLe
    linarith [sd.nodes]
  index := (add_mul_add_mul_add_mul_le hc _).trans sd.index
  size :=
    calc C ^ (I + 1) * B * ((𝒜.Γ.up q).S + 𝒜.z ^ C) ≤ C ^ (I + 1) * B * (C * (𝒜.Γ.S + 𝒜.z ^ C)) :=
          Nat.mul_le_mul_left _ (hc.add_pow_le_mul_add_pow _)
      _ = C ^ (I + 1 + 1) * B * (𝒜.Γ.S + 𝒜.z ^ C) := by ring
      _ ≤ 𝒜.nb := sd.size
  mulLe := by
    have mulLe := sd.mulLe
    push_cast at mulLe ⊢
    rw [pow_succ] at mulLe
    linarith

end AddMulLe

private lemma mul_add_mul_pow_add_mul_pow {c : ℕ} {l x : ℝ} (hl : l ≤ 1 / 8) :
    l * ((c + 8) * x) ^ 2 + c * x ^ 2 ≤ ((c + 8) * (x / 2)) ^ 2 := by
  have hc : (0 : ℝ) ≤ c := c.cast_nonneg
  calc l * ((c + 8) * x) ^ 2 + c * x ^ 2 ≤ 1 / 8 * ((c + 8) * x) ^ 2 + 1 / 8 * (c + 8) ^ 2 * x ^ 2 := by
        gcongr
        nlinarith [sq_nonneg (c : ℝ)]
    _ = ((c + 8) * (x / 2)) ^ 2 := by ring

lemma FintypeZeroIsValidImpLeLeImp.aux26 {c q C e f I : ℕ} {l w : ℝ} (h : FintypeZeroIsValidImpLeLeImp hyp D D e l w 0 c f) (hl : l ≤ 1 / 8) (hw : w ≤ 1 / 2)
    (hc : ResetMulAdd c q C) {𝒜 : FintypeZeroFinFintype} {nR N K n2 s s' B : ℕ} {x : ℝ} (ok : 𝒜.IsValid) (hy : 𝒜.LeLe hyp)
    (sd : AddMulLe 𝒜 C e (I + 1) nR K n2 s B x) (H : ExistsFintypeNonempty 𝒜 0 D nR N K n2 (s + s' + f) x (((c + 8) * x) ^ 2)) :
    ExistsFintypeNonempty ((𝒜.next e).up q) 0 D (nR + c * ((c + 8) * B) * 𝒜.z) (N + c * ((c + 8) * B)) (c * (K + 1)) (c * n2) (s + s')
      (x / 2) (((c + 8) * (x / 2)) ^ 2) := by
  have hx := H.zero_le68
  have addMulLe : 𝒜.k + e ≤ 𝒜.km := le_trans (by rw [mul_add_one]; omega) sd.addMulLe
  have field64 : ((c + 8) * x) ^ 2 ≤ ((c + 8) * B : ℕ) ^ 2 := by
    push_cast
    gcongr
    exact sd.nodes
  have one3 := h 𝒜 nR N K n2 (s + s') ((c + 8) * B) x _ ok hy addMulLe (sd.move hc s') field64 H
  exact (one3.up (sd.move hc s').load hc.reset).mono le_rfl le_rfl le_rfl le_rfl le_rfl (by nlinarith) (mul_add_mul_pow_add_mul_pow hl)

lemma FintypeZeroIsValidImpLeLeImp.aux121 {c q C e f : ℕ} {l w : ℝ} (h : FintypeZeroIsValidImpLeLeImp hyp D D e l w 0 c f) (hl : l ≤ 1 / 8) (hw : w ≤ 1 / 2)
    (hc : ResetMulAdd c q C) (I : ℕ) : ∀ (𝒜 : FintypeZeroFinFintype) (nR N K n2 s B k' : ℕ) (x : ℝ), 𝒜.IsValid → 𝒜.LeLe hyp →
    k' = 𝒜.k + e * I → AddMulLe 𝒜 C e I nR K n2 s B x → ExistsFintypeNonempty 𝒜 0 D nR N K n2 (s + f * I) x (((c + 8) * x) ^ 2) →
    ∃ Γ : Struct51 (Fin 𝒜.z) 𝒜.z, Γ.S ≤ C ^ I * (𝒜.Γ.S + 𝒜.z ^ C) ∧
      ExistsFintypeNonempty { 𝒜 with k := k', Γ := Γ } 0 D (nR + C * I * B * 𝒜.z) (N + C * I * B) (𝒜.z - 1) (C ^ I * n2) s
        (x / 2 ^ I) (((c + 8) * x / 2 ^ I) ^ 2) := by
  induction I with
  | zero =>
    rintro 𝒜 nR N K n2 s B _ x _ _ rfl sd H
    have load := sd.load
    rw [pow_zero, one_mul] at load
    exact ⟨𝒜.Γ, by simp, H.mono le_rfl (Nat.le_add_right _ _) (Nat.le_add_right _ _) (by omega) (by simp) (by simp)
      (by simp)⟩
  | succ I ih =>
    intro 𝒜 nR N K n2 s B k' x ok hy hk sd H
    obtain ⟨Γ, hΓ, H'⟩ := ih ((𝒜.next e).up q) _ _ _ _ s B k' (x / 2) ok hy
      (by simp only [hk, mul_add_one, add_assoc, add_comm e]) (sd.aux29 hc)
      (h.aux26 hl hw hc ok hy sd (by rwa [add_assoc]))
    refine ⟨Γ, hΓ.trans ?_, H'.mono le_rfl (AddMulLe.add_mul_add_mul_add_mul_le hc _) ?_ le_rfl (AddMulLe.pow_mul_le_pow_add_one_mul hc)
      (le_of_eq (by ring)) (le_of_eq (by ring))⟩
    · rw [pow_succ, mul_assoc]
      exact Nat.mul_le_mul_left _ (hc.add_pow_le_mul_add_pow _)
    · simpa only [mul_one] using AddMulLe.add_mul_add_mul_add_mul_le (nR := N) (I := I) (B := B) hc 1

lemma FintypeZeroIsValidImpLeLeImp.aux34 {c e f : ℕ} {l w : ℝ} (h : FintypeZeroIsValidImpLeLeImp hyp D D e l w 0 c f) (hl : l ≤ 1 / 8) (hw : w ≤ 1 / 2) :
    ∃ C, FintypeZeroIsValidImp hyp D C f e := by
  obtain ⟨C, hc⟩ : ∃ C, ResetMulAdd c (2 * c + 412) C := ⟨_, le_rfl, rfl⟩
  refine ⟨C, fun I 𝒜 nR N K n2 s B ok hy addMulLe load mulLtPow index size mulLe H => ?_⟩
  have start : (B : ℝ) ^ 2 ≤ ((c + 8) * B) ^ 2 := by
    gcongr
    exact le_mul_of_one_le_left B.cast_nonneg (by linarith [c.cast_nonneg (α := ℝ)])
  obtain ⟨Γ, hΓ, H'⟩ := h.aux121 hl hw hc I 𝒜 nR N K n2 s B _ B ok hy rfl
    ⟨addMulLe, load, mulLtPow, le_rfl, index, size, Nat.cast_le.2 mulLe⟩
    (H.mono le_rfl le_rfl le_rfl le_rfl le_rfl le_rfl start)
  refine ⟨Γ, hΓ, H'.mono le_rfl le_rfl le_rfl le_rfl le_rfl le_rfl ?_⟩
  gcongr
  exact_mod_cast hc.add_le_add6

end
end CoreLib.Counting.NSAux
