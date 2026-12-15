module

public import Arithmetic.CoreLib.Counting.FinElimCardNamespace
import Arithmetic.CoreLib.Counting.ImpAddMulCard
import Arithmetic.CoreLib.Counting.SumBoolOneOneInv

@[expose] public section

namespace CoreLib.Counting.NSAux
open Finset NSExistsFinsetLe Classical
open NSAux31 (BoolCube)
open W (F)
open Comp (Unary encode invFunEncodeLemma_prj encode_invFun_eq_prj encode_lt_pow_prj injective_encode_eq_prj encode_eq_sum_mul_prj)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section

namespace NSDef4
variable {H D : Type} [Fintype H] [Fintype D]

lemma abs_condOne_eq_le (port : D × Bool ↪ H) (b : Bool) (u : H) : #{p | condOne port p b = u} ≤ card H := by
  cases b
  · exact card_le_card_of_injOn (t := univ) (fun p => port p.1) (by simp) fun p hp q hq h =>
      Prod.ext (port.injective h) (by simp [condOne] at hp hq; grind)
  · exact card_le_card_of_injOn (t := univ) (fun p => p.2) (by simp) fun p hp q hq h =>
      Prod.ext (port.injective (by simp [condOne] at hp hq; grind)) h

lemma sum_add_mul_pow {X' : Type} [Fintype X'] {d h lam C S T : ℕ} {w a M s : X' → ℕ}
    (h1 : ∀ o, w o + d * (h * (d * a o ^ 2)) ≤ 2 * lam * h * s o + C) (h2 : ∑ o, s o = 2 * S)
    (h3 : ∑ o, M o ^ 2 ≤ 2 * ∑ o, a o ^ 2 + T) :
    ∑ o, (w o + d * (h * (d * M o ^ 2))) ≤ 8 * lam * h * S + 2 * C * card X' + d * h * d * T := by
  have k := sum_le_sum fun o (_ : o ∈ univ) => h1 o
  simp only [sum_add_distrib, ← mul_sum, h2, sum_const, card_univ, smul_eq_mul] at k ⊢
  nlinarith [Nat.mul_le_mul_left (d * h * d) h3, Nat.zero_le (∑ o, w o)]

lemma mul_add_mul_add_one_add_one (cF h6 m K : ℕ) : cF * ((h6 + 11) * (m * (K + 1)) + 1) + (h6 * (m * (K + 1)) + 11 * (m * (K + 1))) ≤
    (cF + 1) * ((h6 + 11) * m + 1) * (K + 1) := by nlinarith [Nat.zero_le (cF * K)]

lemma mul_add_mul_add3 (a b c e f g B Y : ℕ) : a * (11 * B) + (b * (c * (B + Y)) + (e * (f * (B + Y)) + 6 * (g * (B + Y)))) ≤
    (a * 11 + b * c + e * f + 6 * g) * (B + Y) := by nlinarith [Nat.zero_le (a * Y)]

end NSDef4
open NSDef4

theorem eqOne {H G₁ G : Type} [Fintype H] [Fintype G₁] [Fintype G] (D : Type) [Fintype D] [AddCommGroup H]
    [Nonempty G₁] [Nonempty G] {f₁ : G₁ → Equiv.Perm H} (fl : G → Equiv.Perm H) {β ld lam : ℕ} (port : D × Bool ↪ H)
    (hR : exists2 f₁ (card G) β (ld + 1) lam) (c : ℕ) :
    ∃ c', ∀ (𝒜 : FintypeZeroFinFintype) (X X' : Type) [Fintype X] [Fintype X']
    (π : D → Equiv.Perm X) (π' : D → Equiv.Perm X') (ε : X' × H ≃ X) v nR N K (B : ℕ) (Ψ : ℝ), Lift π π' ε v →
    𝒜.IsValid → 𝒜.k < 𝒜.km → ExistsImpBoolAdd 𝒜.𝓕 𝒜.p (𝒜.P.i₀ + 𝒜.k) fl β ld → ExistsFintypeImpBoolImp 𝒜 c nR N (fn37 π) K Ψ → c' * (K + 1) < 𝒜.z →
    card X * card D * Ψ ≤ B ^ 2 → nR ≤ 𝒜.nb → c' * (B + card X) * 𝒜.Γ.fn65 c' ≤ 𝒜.nb →
    ∃ (pm : finElimCardNamespace G₁ G → H → Equiv.Perm X') (f3 : finElimCardNamespace G₁ G → Equiv.Perm H) (r3 : ℝ),
      (∀ k u, pm k u = 1 ∨ ∃ i, pm k u = π' i) ∧
      ExistsFintypeImpBoolImp (𝒜.next 1) c' (nR + c' * card X * 𝒜.z) (N + c' * (B + card X + 𝒜.σ₁))
        (fn37 fun k => transProdCongrLeftTrans ε (pm k) (f3 k)) (c' * (K + 1)) r3 ∧
      card G₁ * card G * r3 ≤ (16 * lam + 2) * card H * Ψ + c' * card X + c' * (𝒜.z * 𝒜.σ₁) := by
  obtain ⟨C, hp⟩ := impImp hR (abs_condOne_eq_le port)
  choose x2 be hr hb hE hP using hp
  obtain ⟨c₁, hc₁⟩ : ∃ c₁, c₁ = card H * (c + 2) + c := ⟨_, rfl⟩
  obtain ⟨c₂, hc₂⟩ : ∃ c₂, c₂ = card ((D × Bool) × H) * (c + 2) + c := ⟨_, rfl⟩
  obtain ⟨h6, x3, hep⟩ := card_le_card_add fl β ld (c + c₁ + (card D * (2 * card H + 2) + 2 * card H + 6) + c₂ +
    (2 * card H + 2 * β + card (H × G₁) + 9))
  obtain ⟨cF, hfin⟩ := finish port (Sum.elim f₁ fl) h6
  obtain ⟨m, hm⟩ : ∃ m, m = C * (card ((D × Bool) × H) + 1) + card H := ⟨_, rfl⟩
  obtain ⟨x4, h8⟩ : ∃ x4, x4 = (2 * card H + 2) * 11 + card H * (2 * β * card H + 1) * (2 * C) + h6 * (2 * C + 1) +
    6 * (1 + card (H × (G₁ ⊕ G)) * h6 * (2 * C)) := ⟨_, rfl⟩
  obtain ⟨t, ht⟩ : ∃ t, t = (cF + 1) * ((h6 + 11) * m + 1) + x4 + h6 + cF + 3 + (4 * C + card G₁ * card G * cF) +
    2 * (card G * card H * card G * h6) := ⟨_, rfl⟩
  refine ⟨t, fun 𝒜 X X' _ _ π π' ε v nR N K B Ψ hL ok hk hH ⟨R, Λ, _, _, cl, n, fn225, V, h1, hV, h2, h3, h4, h5⟩
    hz hB hnR hnb => ?_⟩
  have h9 : 0 < t := by omega
  obtain ⟨K₁, hK₁⟩ : ∃ K₁, K₁ = m * (K + 1) := ⟨_, rfl⟩
  have hK : cF * ((h6 + 11) * K₁ + 1) + (h6 * K₁ + 11 * K₁) ≤ t * (K + 1) :=
    le_trans (hK₁ ▸ mul_add_mul_add_one_add_one ..) (Nat.mul_le_mul_right _ (by omega : (cF + 1) * ((h6 + 11) * m + 1) ≤ t))
  have hX : card X' ≤ card X := by
    rw [← Fintype.card_congr ε, Fintype.card_prod]; exact Nat.le_mul_of_pos_right _ Fintype.card_pos
  have hW : ∀ ω, And3 𝒜.σ₁ fn225 ω → ∑ k, ∑ x, n k x ω ≤ B := fun ω hω => fn72 (h5 ω hω) hB
  have mulPowLe2 : ∀ k o ω, ∑ f, n k (ε (o, f)) ω ≤ K₁ := fun k o ω =>
    (sum_le_card_nsmul _ _ K fun _ _ => h4 ..).trans (hK₁ ▸ Nat.mul_le_mul (by simp; omega) (by omega))
  let al : X' → (R → F) → (D × Bool) × H → ℕ := fun o ω p => n p.1.1 (oneInvSub π' ε v o p) ω
  have mulPow2 : ∀ o ω, C * (∑ p, al o ω p + 1) ≤ K₁ := fun o ω => by
    have := Nat.succ_le_succ (sum_le_card_nsmul univ (al o ω) K fun p _ => h4 ..)
    refine (Nat.mul_le_mul_left _ (this.trans (mul_add_one_le_mul_add_one (Nat.lt_add_one _)))).trans ?_
    rw [← mul_assoc, hK₁]
    exact Nat.mul_le_mul_right _ (by rw [card_univ]; omega)
  have cardFinPowLePow : ∀ ω, And3 𝒜.σ₁ fn225 ω → ∑ o, C * (∑ p, al o ω p + 1) ≤ 2 * C * (B + card X) := fun ω hω => by
    have := hW ω hω
    rw [← mul_sum, sum_add_distrib, mul_comm 2, mul_assoc, sum_bool_one_oneInv π' ε v fun k x => n k x ω]
    exact Nat.mul_le_mul_left _ (by simp; omega)
  have oneLe10 : ∀ k o, AlgPowAdd 𝒜.Γ c₁ fun ω f => n k (ε (o, f)) ω := fun k o => hc₁ ▸ AlgPowAdd.piProd fun f => h3 k _
  have zeroAddLePow : ∀ o, AlgPowAdd 𝒜.Γ c₂ (al o) := fun o => hc₂ ▸ AlgPowAdd.piProd fun p : (D × Bool) × H => h3 p.1.1 _
  obtain ⟨Λ₁, _, ce, ci, s1⟩ := imp_add_card_mul port hL oneLe10 (fun k o ω => by have := mulPowLe2 k o ω; omega) hW h2
  obtain ⟨Λ₂, _, μ₂, x5, memOneZeroOneUpperEnd, s2⟩ := imp_add_mul_card hP ε zeroAddLePow (cl := ci)
    (fun o ω p => (h4 ..).trans ((K.le_succ.trans (Nat.le_mul_of_pos_left _ h9)).trans hz.le))
    (fun o ω => by have := mulPow2 o ω; omega) cardFinPowLePow s1
  obtain ⟨R', x6, _, _, elimEqGtElimEq, V', ι, μ₃, M, cm, hR', hV', hG, h10, hM, hM2, x7⟩ :=
    hep 𝒜 X X' R Λ₂ ε fn225 V _ (fun o ω => x2 (al o ω)) memOneZeroOneUpperEnd _ ((2 * C + 1) * (B + card X)) ok hk hH hV
      (fun o => ((zeroAddLePow o).map x2).mono (by omega))
      (fun o ω => (Nat.mul_le_mul_left _ ((hr _).trans (mulPow2 o ω))).trans (by omega)) (h1.trans hnR)
      ((Nat.mul_le_mul ((Nat.le_add_left ..).trans (Nat.le_mul_of_pos_left _ h9)) (le286 (by omega))).trans hnb)
      (fun ω hω => by
        have := (sum_le_sum fun o _ => hr (al o ω)).trans (cardFinPowLePow ω hω)
        rw [sum_add_distrib, add_mul]
        simp; omega) s2
  obtain ⟨x8, hbe⟩ : ∃ x8 : X' → (R' → F) → H × (G₁ ⊕ G) → ℕ,
    x8 = fun o ω p => p.2.elim (fun i => be (al o fun j => ω (ι j)) (p.1, i)) fun _ => M o ω := ⟨_, rfl⟩
  have addMulAddFieldAdd : ∀ o ω p, x8 o ω p ≤ h6 * (C * (∑ p, al o (fun j => ω (ι j)) p + 1)) := by
    rintro o ω ⟨u, i | i⟩
    · exact hbe ▸ (hb ..).trans (Nat.le_mul_of_pos_left _ (by omega))
    · exact hbe ▸ (hM ..).trans (Nat.mul_le_mul_left _ (hr _))
  have key := hfin (𝒜.next 1) X X' R' x6 π' ε elimEqGtElimEq V'
    (fun k o ω => ∑ f, n k (ε (o, f)) fun j => ω (ι j)) (fun k b j => μ₃ (μ₂ (ce k b j))) x8
    (fun u s => s.1.2.elim (fun i => μ₃ (x5 u ((s.1.1, i), s.2))) fun i => cm u ((s.1.1, i), s.2))
    ((h6 + 11) * K₁) _ ((1 + card (H × (G₁ ⊕ G)) * h6 * (2 * C)) * (B + card X))
    ((8 * lam + 1) * card H * Ψ + (2 * C * card X + card G * card H * card G * (h6 * (𝒜.z * 𝒜.σ₁)) : ℕ)) hV'
    (fun k o => (((oneLe10 k o).comp ι).map fun s => ∑ f, s f).mono (by omega)) ?_ (x7.congr fun ω a => ?_)
    (fun k o ω => (mulPowLe2 ..).trans (Nat.le_mul_of_pos_left _ (by omega)))
    (fun o ω p => (addMulAddFieldAdd ..).trans (Nat.mul_le_mul (by omega) (mulPow2 ..))) (by dsimp only; omega)
    (fun ω hω => ?_) fun ω hω => ?_
  · obtain ⟨pm, f3, x9, key⟩ := key
    refine ⟨pm, f3, _, x9, key.mono (by omega) (hR'.trans (add_le_add h1 ?_)) ?_ (by omega) le_rfl, ?_⟩
    · exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))
    · rw [add_assoc, add_assoc, add_assoc]
      refine Nat.add_le_add_left (le_trans ?_ (Nat.mul_le_mul (by omega : x4 ≤ t) (Nat.le_add_right ..))) _
      exact h8 ▸ mul_add_mul_add3 ..
    · have hG : (0 : ℝ) < card G₁ * card G := by exact_mod_cast Nat.mul_pos Fintype.card_pos Fintype.card_pos
      have h11 := (Nat.cast_le (α := ℝ)).2
        (Nat.mul_le_mul_right (card X) (by omega : 4 * C + card G₁ * card G * cF ≤ t))
      have h14 := (Nat.cast_le (α := ℝ)).2
        (Nat.mul_le_mul_right (𝒜.z * 𝒜.σ₁) (by omega : 2 * (card G * card H * card G * h6) ≤ t))
      rw [mul_add, mul_left_comm, mul_div_cancel₀ _ hG.ne']
      push_cast at h11 h14 ⊢
      linarith
  · rintro o ⟨u, i | i⟩
    · exact hbe ▸ (((zeroAddLePow o).comp ι).map (be · (u, i))).mono (by omega)
    · exact hbe ▸ h10 o
  · simp only [hbe, NSExistsFinsetLe.ImpEq, Prod.forall, Sum.forall, forall_and, and_assoc, Sum.elim_inl, Sum.elim_inr, condOneDef]
  · have h11 := hW _ (hG ω hω)
    simp only [← ε.sum_comp, Fintype.sum_prod_type] at h11
    have h14 := Nat.mul_le_mul_left (card (H × (G₁ ⊕ G)) * h6) (cardFinPowLePow _ (hG ω hω))
    rw [add_mul, one_mul, mul_assoc _ (2 * C)]
    refine add_le_add (h11.trans (Nat.le_add_right ..)) (le_trans ?_ h14)
    rw [mul_sum]
    exact sum_le_sum fun o _ => (sum_le_card_nsmul _ _ _ fun p _ => addMulAddFieldAdd o ω p).trans_eq (mul_assoc ..).symm
  · obtain ⟨S, hS⟩ : ∃ S, S = ∑ k, ∑ x, n k x (fun j => ω (ι j)) ^ 2 := ⟨_, rfl⟩
    have h15 : (S : ℝ) ≤ Ψ := by rw [hS]; exact_mod_cast h5 _ (hG ω hω)
    have h11 : ∑ k, ∑ o, (∑ f, n k (ε (o, f)) fun j => ω (ι j)) ^ 2 ≤ card H * S := by
      simp only [hS, ← ε.sum_comp, Fintype.sum_prod_type, mul_sum (s := (univ : Finset D)),
        mul_sum (s := (univ : Finset X'))]
      exact sum_le_sum fun k _ => sum_le_sum fun o _ => sq_sum_le_card_mul_sum_sq
    have h14 := sum_add_mul_pow (fun o => hE (al o fun j => ω (ι j)))
      (hS ▸ sum_bool_one_oneInv π' ε v fun k x => n k x (fun j => ω (ι j)) ^ 2) (hM2 ω hω)
    have h16 := (Nat.cast_le (α := ℝ)).2 (add_le_add h11 (h14.trans
      (Nat.add_le_add_right (Nat.add_le_add_left (Nat.mul_le_mul_left (2 * C) hX) _) _)))
    simp only [hbe, Sum.elim_inl, Sum.elim_inr, sum_const, card_univ, smul_eq_mul]
    refine h16.trans ?_
    push_cast
    linarith [mul_le_mul_of_nonneg_left h15 (by positivity : (0 : ℝ) ≤ (8 * lam + 1) * card H)]

end
end CoreLib.Counting.NSAux
