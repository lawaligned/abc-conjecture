module

public import Arithmetic.CoreLib.Counting.FintypeZeroIsValidImpLeLeImp
public import Arithmetic.CoreLib.Counting.AbsCondOneEqLe

@[expose] public section

namespace CoreLib.Counting.NSAux
open Finset NSExistsFinsetLe Classical
open NSAux31 (BoolCube)
open W (F)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section

variable {hyp : FintypeZeroPred → AbbrevTriEq → ℕ → Prop}

lemma card_finElim_eq_mul (G₁ G : Type) [Fintype G₁] [Fintype G] : card (finElimCardNamespace G₁ G) = 3 * (card G₁ * card G) := by
  rw [Fintype.card_sigma]
  simp only [Fintype.card_fin]
  simp [elimCardMul]
  ring

private lemma pred_card_mul_eq {D Q X X' H : Type} [Fintype X] [Fintype X'] [Fintype H] {n2 s : ℕ}
    {π' : D → Equiv.Perm X'} (h : Pred30 n2 s π') (ε : X' × H ≃ X) {pm : Q → H → Equiv.Perm X'} (fl : Q → Equiv.Perm H)
    (h6 : ∀ q u, pm q u = 1 ∨ ∃ i, pm q u = π' i) : Pred30 (card H * n2) s fun q => transProdCongrLeftTrans ε (pm q) (fl q) := by
  obtain ⟨Y, _, e, h8, comm⟩ := h
  refine ⟨H × Y, inferInstance, ((Equiv.prodAssoc ..).trans
    ((Equiv.prodComm ..).trans (e.prodCongr (.refl _)))).trans ε, ?_, fun q => ?_⟩
  · rw [Fintype.card_prod]
    exact Nat.mul_le_mul_left _ h8
  · have mem : ∀ u, pm q u ∈ centralizerRangeEq e := fun u => by
      rcases h6 q u with h | ⟨i, h⟩ <;> rw [h]
      exacts [one_mem _, comm i]
    choose σ v fn94 using fun u => mem_centralizerRange_iff_exists.1 (mem u)
    exact mem_centralizerRange_iff_exists.2 ⟨fun y => (fl q y.1, σ y.1 y.2), fun y => v y.1 y.2, fun y w => by simp [fn94]⟩

private lemma mul_le_mul_add_mul_add_mul {x d h c t lam : ℕ} {g y Ψ h9 Φ h10 : ℝ} (hΨ : 0 ≤ Ψ) (hh : h ≤ 4 * d) (hx : x ≤ h10)
    (hy0 : 0 ≤ y) (hy : y ≤ h10) (hΦ : x * d * Ψ ≤ Φ) (ht : 6 * c ≤ t)
    (h11 : g * h9 ≤ (16 * lam + 2) * h * Ψ + c * x + c * y) :
    x * (3 * g) * h9 ≤ (192 * lam + 24) * Φ + t * h10 ^ 2 := by
  have hh' : (h : ℝ) ≤ 4 * d := by exact_mod_cast hh
  have ht' : (6 * c : ℝ) ≤ t := by exact_mod_cast ht
  have hX : 0 ≤ h10 := hy0.trans hy
  calc x * (3 * g) * h9 = 3 * x * (g * h9) := by ring
    _ ≤ 3 * x * ((16 * lam + 2) * h * Ψ + c * x +           c * y) := by gcongr
    _ ≤ 3 * x * ((16 * lam + 2) * (4 * d) * Ψ + c           * h10 + c * h10) := by gcongr
    _ = (192 * lam + 24) * (x * d * Ψ) + 6 * c * (x         * h10) := by ring
    _ ≤ (192 * lam + 24) * Φ + t * (h10 * h10) := by gcongr
    _ = (192 * lam + 24) * Φ + t * h10 ^ 2 := by ring

lemma fintypeZero_finElim_one_mul (D : Type) {G₁ G : Type} [Fintype D] [Fintype G₁] [Fintype G] [Nonempty G₁] [Nonempty G]
    {k lam β ld : ℕ} (hk : 2 ^ k ≤ 4 * card D) (port : D × Bool ↪ BoolCube k) {f₁ : G₁ → Equiv.Perm (BoolCube k)}
    {fl : G → Equiv.Perm (BoolCube k)} (hh : ∀ 𝓕 p j, hyp 𝓕 p j → ExistsImpBoolAdd 𝓕 p j fl β ld)
    (hR : exists2 f₁ (card G) β (ld + 1) lam) (c : ℕ) :
    ∃ t f, FintypeZeroIsValidImpLeLeImp hyp D (finElimCardNamespace G₁ G) 1 (192 * lam + 24) 1 c t f := by
  obtain ⟨c', h⟩ := eqOne D fl port hR c
  obtain ⟨t, hc, hd, h1⟩ : ∃ t, 6 * c' ≤ t ∧ 4 * card D ≤ t ∧ 1 ≤ t :=
    ⟨6 * c' + 4 * card D + 1, by omega, by omega, by omega⟩
  refine ⟨t, Module.finrank (ZMod 2) (BoolCube k), fun 𝒜 nR N K n2 s B h10 Φ ok hy x2 sd hΦ H => ?_⟩
  obtain ⟨X, _, _, π, Ψ, h11, sym, state, field18⟩ := H
  obtain ⟨X', _, _, π', ε, v, lift, sym'⟩ := unfold sym (sd.mul_lt_pow (by omega))
  have hXB : card X ≤ B := by exact_mod_cast h11.trans sd.nodes
  have mulLe := sd.le_mul_mul h1
  have hσ : 𝒜.σ₁ ≤ B := by
    have hz : 0 < 𝒜.z := lt_of_lt_of_le two_pos 𝒜.hz.out
    exact (Nat.le_mul_of_pos_left _ hz).trans (by exact_mod_cast mulLe.trans sd.nodes)
  have count : c' * (B + card X + 𝒜.σ₁) ≤ t * B :=
    calc c' * (B + card X + 𝒜.σ₁) ≤ c' * (6 * B) := Nat.mul_le_mul_left _ (by omega)
      _ = 6 * c' * B := by ring
      _ ≤ t * B := Nat.mul_le_mul_right _ hc
  obtain ⟨pm, x3, h9, h6, state', x4⟩ := h 𝒜 X X' π π' ε v nR N K B Ψ lift ok (by omega)
    (hh _ _ _ (hy _ (Nat.le_add_right _ _) (by omega))) state (sd.mul_add_one_lt (by omega)) (field18.trans hΦ)
    sd.le284 (sd.mul_le23 (le_trans (Nat.mul_le_mul_left _ (Nat.le_add_right _ _)) count) (by omega))
  have h14 : card (BoolCube k) = 2 ^ k := by simp
  obtain ⟨Y, _, e, h8, comm⟩ := pred_card_mul_eq sym' ε x3 h6
  refine ⟨X, _, ‹_›, _, h9, by rwa [one_mul], ⟨Y, _, e, h8.trans (Nat.mul_le_mul_right _ (by omega)), comm⟩,
    state'.mono (by omega) (by gcongr; omega) (Nat.add_le_add_left count _) (Nat.mul_le_mul_right _ (by omega))
      le_rfl, ?_⟩
  rw [card_finElim_eq_mul]
  push_cast
  exact mul_le_mul_add_mul_add_mul state.zero_le29 (h14 ▸ hk) h11 (by positivity) mulLe field18 hc x4

end
end CoreLib.Counting.NSAux
