module

public import Arithmetic.CoreLib.Counting.CardFinDivLt

@[expose] public section

namespace CoreLib.Counting.NSAux
open Finset NSExistsFinsetLe Classical
open NSAux31 (BoolCube)
open W (F)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section

variable {D D' D'' : Type} [Fintype D] [Fintype D'] [Fintype D''] {hyp : FintypeZeroPred → AbbrevTriEq → ℕ → Prop}

lemma ExistsFintypeNonempty.mono {𝒜 c nR N K h6 s h8 Φ c' x2 N' K' x3 x4 Φ'} (h : ExistsFintypeNonempty 𝒜 c D nR N K h6 s h8 Φ) (hc : c ≤ c')
    (hR : nR ≤ x2) (hN : N ≤ N') (hK : K ≤ K') (hY : h6 ≤ x3) (hX : h8 ≤ x4) (hΦ : Φ ≤ Φ') :
    ExistsFintypeNonempty 𝒜 c' D x2 N' K' x3 s x4 Φ' := by
  obtain ⟨X, _, _, π, Ψ, h9, ⟨Y, _, e, h10, comm⟩, state, field18⟩ := h
  exact ⟨X, _, ‹_›, π, Ψ, h9.trans hX, ⟨Y, _, e, h10.trans hY, comm⟩, state.mono hc hR hN hK le_rfl,
    field18.trans hΦ⟩

lemma ExistsFintypeNonempty.zero_le68 {𝒜 c nR N K h6 s h8 Φ} (h : ExistsFintypeNonempty 𝒜 c D nR N K h6 s h8 Φ) : 0 ≤ h8 := by
  obtain ⟨X, _, _, _, _, h9, _⟩ := h
  exact le_trans (Nat.cast_nonneg _) h9

lemma ExistsFintypeNonempty.up {𝒜 c q nR N K h6 s h8 Φ} (h : ExistsFintypeNonempty 𝒜 c D nR N K h6 s h8 Φ) (hK : K < 𝒜.z) (hq : 2 * c + 412 ≤ q) :
    ExistsFintypeNonempty (𝒜.up q) 0 D nR N K h6 s h8 Φ := by
  obtain ⟨X, _, _, π, Ψ, h9, sym, state, field18⟩ := h
  exact ⟨X, _, ‹_›, π, Ψ, h9, sym, state.up hK hq, field18⟩

lemma FintypeZeroFinFintype.next_eq_next_add (𝒜 : FintypeZeroFinFintype) (e e' : ℕ) : (𝒜.next e).next e' = 𝒜.next (e + e') := by
  simp only [FintypeZeroFinFintype.next, Nat.add_assoc]

structure LoadMulAdd (𝒜 : FintypeZeroFinFintype) (c nR K h6 s B : ℕ) (h8 : ℝ) : Prop where
  load : c * (K + 1) < 𝒜.z
  mulLtPow : c * h6 < 2 ^ s
  nodes : h8 ≤ B
  index : nR + c * B * 𝒜.z ≤ 𝒜.nb
  size : c * B * 𝒜.Γ.fn65 c ≤ 𝒜.nb
  mulLe : (c * (𝒜.z * 𝒜.σ₁) : ℕ) ≤ h8

def FintypeZeroIsValidImpLeLeImp (hyp : FintypeZeroPred → AbbrevTriEq → ℕ → Prop) (D D' : Type) [Fintype D] [Fintype D'] (e : ℕ) (l w : ℝ)
    (c c' f : ℕ) : Prop :=
  ∀ (𝒜 : FintypeZeroFinFintype) nR N K h6 s (B : ℕ) (h8 Φ : ℝ), 𝒜.IsValid → 𝒜.LeLe hyp → 𝒜.k + e ≤ 𝒜.km →
    LoadMulAdd 𝒜 c' nR K h6 s B h8 → Φ ≤ B ^ 2 → ExistsFintypeNonempty 𝒜 c D nR N K h6 (s + f) h8 Φ →
    ExistsFintypeNonempty (𝒜.next e) c' D' (nR + c' * B * 𝒜.z) (N + c' * B) (c' * (K + 1)) (c' * h6) s (w * h8) (l * Φ + c' * h8 ^ 2)

lemma existsFintype_iff_exists_fintypeZero {e l w} : ExistsFintypeZeroIsValid hyp D D' e l w ↔ ∀ c, ∃ c' f, FintypeZeroIsValidImpLeLeImp hyp D D' e l w c c' f := by
  refine forall_congr' fun c => exists_congr fun c' => exists_congr fun f => ⟨fun h => ?_, fun h => ?_⟩
  · intro 𝒜 nR N K h6 s B h8 Φ ok hy hk sd hΦ
    exact h 𝒜 nR N K h6 s B h8 Φ ok hy hk sd.load sd.mulLtPow sd.nodes hΦ sd.index sd.size sd.mulLe
  · intro 𝒜 nR N K h6 s B h8 Φ ok hy hk h1 h2 h3 hΦ h4 h5 x2
    exact h 𝒜 nR N K h6 s B h8 Φ ok hy hk ⟨h1, h2, h3, h4, h5, x2⟩ hΦ

namespace LoadMulAdd
variable {𝒜 : FintypeZeroFinFintype} {t c nR K h6 s s' B : ℕ} {h8 : ℝ}

lemma mul_add_one_lt (h : LoadMulAdd 𝒜 t nR K h6 s B h8) (hc : c ≤ t) : c * (K + 1) < 𝒜.z :=
  (Nat.mul_le_mul_right _ hc).trans_lt h.load

lemma mul_lt_pow (h : LoadMulAdd 𝒜 t nR K h6 s B h8) (hc : c ≤ t) : c * h6 < 2 ^ s :=
  (Nat.mul_le_mul_right _ hc).trans_lt h.mulLtPow

lemma le284 (h : LoadMulAdd 𝒜 t nR K h6 s B h8) : nR ≤ 𝒜.nb := (Nat.le_add_right _ _).trans h.index

lemma mul_le23 (h : LoadMulAdd 𝒜 t nR K h6 s B h8) {n : ℕ} (hn : n ≤ t * B) (hc : c ≤ t) :
    n * 𝒜.Γ.fn65 c ≤ 𝒜.nb := (Nat.mul_le_mul hn (le286 hc)).trans h.size

lemma mul_le24 (h : LoadMulAdd 𝒜 t nR K h6 s B h8) (hc : c ≤ t) : (c * (𝒜.z * 𝒜.σ₁) : ℕ) ≤ h8 :=
  (Nat.cast_le.2 (Nat.mul_le_mul_right _ hc)).trans h.mulLe

lemma le_mul_mul (h : LoadMulAdd 𝒜 t nR K h6 s B h8) (ht : 1 ≤ t) : (𝒜.z * 𝒜.σ₁ : ℝ) ≤ h8 := by
  simpa using h.mul_le24 ht

lemma mono (h : LoadMulAdd 𝒜 t nR K h6 s B h8) (hc : c ≤ t) (hs : s ≤ s') : LoadMulAdd 𝒜 c nR K h6 s' B h8 where
  load := h.mul_add_one_lt hc
  mulLtPow := (h.mul_lt_pow hc).trans_le (pow_le_pow12 hs)
  nodes := h.nodes
  index := le_trans (by gcongr) h.index
  size := h.mul_le23 (by gcongr) hc
  mulLe := h.mul_le24 hc

end LoadMulAdd

structure One_leOneLeAddLe (l l' w : ℝ) (a b m t : ℕ) : Prop where
  one_le : 1 ≤ m
  field64 : l + a ≤ m
  mul2 : l' ≤ m
  load : a * b + b ≤ t
  count : a + b * m ≤ t
  field18 : a * m + b ≤ t
  mulLe : b ≤ w * t

lemma oneLe16 {l l' w : ℝ} (hl : 0 ≤ l) (hl' : 0 ≤ l') (hw : 0 < w) (a b : ℕ) :
    ∃ m t, One_leOneLeAddLe l l' w a b m t := by
  obtain ⟨m, hm⟩ := exists_nat_ge (l' + l + a + 1)
  obtain ⟨u, hu⟩ := exists_nat_ge (b / w)
  have ha : (0 : ℝ) ≤ a := a.cast_nonneg
  refine ⟨m, (a * b + b) + (a + b * m) + (a * m + b) + u, ?_, by linarith, by linarith, by omega, by omega,
    by omega, ?_⟩
  · exact_mod_cast (by linarith : (1 : ℝ) ≤ m)
  · rw [div_le_iff₀' hw] at hu
    refine hu.trans (mul_le_mul_of_nonneg_left ?_ hw.le)
    exact_mod_cast Nat.le_add_left _ _

namespace One_leOneLeAddLe
variable {l l' w : ℝ} {a b m t : ℕ} (h : One_leOneLeAddLe l l' w a b m t)
include h

lemma le_mul_mul_add (K : ℕ) : b * (a * (K + 1) + 1) ≤ t * (K + 1) :=
  le_trans (by nlinarith) (Nat.mul_le_mul_right _ h.load)

lemma mul_le_mul14 (h6 : ℕ) : b * (a * h6) ≤ t * h6 := by
  rw [← mul_assoc, mul_comm b]
  exact Nat.mul_le_mul_right _ ((Nat.le_add_right _ _).trans h.load)

lemma mul_le6 (B : ℕ) : a * B + b * (m * B) ≤ t * B := by
  rw [← mul_assoc, ← add_mul]
  exact Nat.mul_le_mul_right _ h.count

lemma le284 (nR B z : ℕ) : nR + a * B * z + b * (m * B) * z ≤ nR + t * B * z := by
  rw [add_assoc, ← add_mul]
  exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (h.mul_le6 B)) _

lemma fn192 {𝒜 : FintypeZeroFinFintype} {nR K h6 s B : ℕ} {h8 : ℝ} (sd : LoadMulAdd 𝒜 t nR K h6 s B h8) (e : ℕ) (hw0 : 0 ≤ w)
    (hw : w ≤ 1) (hX : 0 ≤ h8) :
    LoadMulAdd (𝒜.next e) b (nR + a * B * 𝒜.z) (a * (K + 1)) (a * h6) s (m * B) (w * h8) where
  load := (h.le_mul_mul_add K).trans_lt sd.load
  mulLtPow := (h.mul_le_mul14 h6).trans_lt sd.mulLtPow
  nodes := ((mul_le_of_le_one_left hX hw).trans sd.nodes).trans
    (Nat.cast_le.2 (Nat.le_mul_of_pos_left _ h.one_le))
  index := (h.le284 nR B 𝒜.z).trans sd.index
  size := sd.mul_le23 ((Nat.le_add_left _ _).trans (h.mul_le6 B)) ((Nat.le_add_left _ _).trans h.load)
  mulLe := by
    have mulLe := sd.mulLe
    push_cast at mulLe ⊢
    calc (b : ℝ) * (𝒜.z * 𝒜.σ₁) ≤ w * t * (𝒜.z * 𝒜.σ₁) := mul_le_mul_of_nonneg_right h.mulLe (by positivity)
      _ = w * (t * (𝒜.z * 𝒜.σ₁)) := mul_assoc ..
      _ ≤ w * h8 := mul_le_mul_of_nonneg_left mulLe hw0

lemma mul_add_mul_le_mul {B : ℕ} {h8 Φ : ℝ} (hl : 0 ≤ l) (h10 : 0 ≤ h8) (hX : h8 ≤ B) (hΦ : Φ ≤ B ^ 2) :
    l * Φ + a * h8 ^ 2 ≤ (m * B : ℕ) ^ 2 := by
  have hm : (1 : ℝ) ≤ m := by exact_mod_cast h.one_le
  calc l * Φ + a * h8 ^ 2 ≤ l * B ^ 2 + a * B ^ 2 := by gcongr
    _ = (l + a) * B ^ 2 := by ring
    _ ≤ m ^ 2 * B ^ 2 := by gcongr; exact h.field64.trans     (le_self_pow₀ hm two_ne_zero)
    _ = (m * B : ℕ) ^ 2 := by push_cast; ring

lemma mul_add_mul_pow2 {h8 Φ : ℝ} (hw0 : 0 ≤ w) (hw : w ≤ 1) (hX : 0 ≤ h8) :
    l' * (l * Φ + a * h8 ^ 2) + b * (w * h8) ^ 2 ≤ l' * l * Φ + t * h8 ^ 2 := by
  have h10 : w * h8 ≤ h8 := mul_le_of_le_one_left hX hw
  have ht : (a * m + b : ℝ) ≤ t := by exact_mod_cast h.field18
  calc l' * (l * Φ + a * h8 ^ 2) + b * (w * h8) ^ 2 = l' * l * Φ + (a * l' * h8 ^ 2 + b * (w * h8) ^ 2) := by ring
    _ ≤ l' * l * Φ + (a * m * h8 ^ 2 + b * h8 ^ 2) := by gcongr; exact h.mul2
    _ = l' * l * Φ + (a * m + b) * h8 ^ 2 := by ring
    _ ≤ l' * l * Φ + t * h8 ^ 2 := by gcongr

end One_leOneLeAddLe

lemma FintypeZeroIsValidImpLeLeImp.aux37 (c : ℕ) : FintypeZeroIsValidImpLeLeImp hyp D D 0 1 1 c (c + 1) 0 := by
  intro 𝒜 nR N K h6 s B h8 Φ _ _ _ _ _ h
  refine h.mono (Nat.le_succ c) (Nat.le_add_right _ _) (Nat.le_add_right _ _) (by nlinarith) (by nlinarith)
    (one_mul _).ge ?_
  rw [one_mul]
  exact le_add_of_nonneg_right (by positivity)

lemma FintypeZeroIsValidImpLeLeImp.trans {e e' c a b m t f g : ℕ} {l l' w w' : ℝ} (h : FintypeZeroIsValidImpLeLeImp hyp D D' e l w c a f)
    (h' : FintypeZeroIsValidImpLeLeImp hyp D' D'' e' l' w' a b g) (hc : One_leOneLeAddLe l l' w a b m t) (hl : 0 ≤ l) (hw0 : 0 ≤ w)
    (hw : w ≤ 1) : FintypeZeroIsValidImpLeLeImp hyp D D'' (e + e') (l' * l) (w' * w) c t (g + f) := by
  intro 𝒜 nR N K h6 s B h8 Φ ok hy hk sd hΦ H
  have hX := H.zero_le68
  have hat : a ≤ t := (Nat.le_add_right _ _).trans hc.count
  have first := h 𝒜 nR N K h6 (s + g) B h8 Φ ok hy (by omega) (sd.mono hat (Nat.le_add_right _ _)) hΦ
    (add_assoc s g f ▸ H)
  have second := h' (𝒜.next e) _ _ _ _ s (m * B) _ _ ok hy (by simpa only [add_assoc] using hk)
    (hc.fn192 sd e hw0 hw hX) (hc.mul_add_mul_le_mul hl hX sd.nodes hΦ) first
  rw [FintypeZeroFinFintype.next_eq_next_add] at second
  exact second.mono ((Nat.le_add_left _ _).trans hc.load) (hc.le284 ..)
    ((add_assoc ..).trans_le (Nat.add_le_add_left (hc.mul_le6 B) _)) (hc.le_mul_mul_add K) (hc.mul_le_mul14 h6)
    (mul_assoc ..).ge (hc.mul_add_mul_pow2 hw0 hw hX)

end
end CoreLib.Counting.NSAux
