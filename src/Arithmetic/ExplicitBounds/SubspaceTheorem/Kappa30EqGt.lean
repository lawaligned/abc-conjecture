import Arithmetic.ExplicitBounds.SubspaceTheorem.FieldNumberKappa3
import Arithmetic.Roth.Subspace.SingleBound
import Arithmetic.ExplicitBounds.SubspaceTheorem.Lemmas5
import Arithmetic.ExplicitBounds.SubspaceTheorem.MulLogMulLeMulMul
import Arithmetic.ExplicitBounds.SubspaceTheorem.Lemmas15
import Arithmetic.ExplicitBounds.SubspaceTheorem.Lemmas6
import Arithmetic.ExplicitBounds.SubspaceTheorem.Lemmas16
import Arithmetic.ExplicitBounds.SubspaceTheorem.MulKappa11MulAddKappa11Add
import Arithmetic.ExplicitBounds.SubspaceTheorem.Lemmas7
import Arithmetic.ExplicitBounds.SubspaceTheorem.LeImpKappa2
import Arithmetic.ExplicitBounds.SubspaceTheorem.LeImpKappa3
import Arithmetic.ExplicitBounds.SubspaceTheorem.Lemmas
import Arithmetic.ExplicitBounds.SubspaceTheorem.ZeroLeAbsInl
import Arithmetic.ExplicitBounds.SubspaceTheorem.Lemmas12
import Arithmetic.ExplicitBounds.SubspaceTheorem.Lemmas11
import Arithmetic.ExplicitBounds.SubspaceTheorem.FactPrime19
import Arithmetic.ExplicitBounds.SubspaceTheorem.FactPrime2
import Arithmetic.Assembly.Main

namespace ExplicitBounds2.SubspaceTheorem2.NSLeCoeffEq
open Arithmetic2 Arithmetic2.Roth2 Arithmetic2.Roth2.Subspace2
open Assembly E E.LeImpThreshold

theorem leImp_kappa28_2 : LeImpField7 kappa28 :=
  impLe10 _ _ _ leImp_mulAdd
    (leImp_kappa26_2 (fieldNumber27 fieldNumber23 fieldNumber34))
    (leImp_kappa27 fieldLe2 fieldNumber5 fieldNumber49) leImp28
        leImp4 fieldNumber34

theorem aux328 (aux : FactPrimeFieldCharPFin) (fn282 : FactPrimeField13) : LeImpOne4 :=
  leImp27 (factPrime144 aux fn282 factPrime32 factPrime130
      factPrime133
    leImp32 factPrime136) factPrime141
        leImp22
    factPrime133

def kappa30EqGt : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ :=
  mulAddAddMulMul (kappa30 fun N q d t u => (2 ^ powMulMulMul N q d t u + 1) * (kappa28 N q d t u + 1))

theorem leImp_kappaEq (alg : LeImpOne4) : LeImpField3 kappa30EqGt := by
  refine impLe6 _ (impLe5 _
      (leImp_eq_gt_add (fun N q d t u hN hd => ?_)
    fintypeZero leImp6 fieldNumber3 leImp_kappa28_2 alg))
  obtain ⟨hL, hR, hs, hm, -⟩ := leImp6 N q d t u hN hd
  have bound := pow_add_add (N := N) (q := q) (d := d) (t := t) (u := u) (by omega)
  have card : Fintype.card (FinSubOne N q d) < Fintype.card (FinSubOneFinSub N q d) := by
    simp only [Fintype.card_sum, Fintype.card_fin]
    omega
  have h : addMulAddAddMulAddAdd N q d t u ≤ 5 * addMulAddAddMulAddAdd N q d t u ^ 2 :=
    (Nat.le_self_pow (by norm_num) _).trans (Nat.le_mul_of_pos_left _ (by norm_num))
  generalize 5 * addMulAddAddMulAddAdd N q d t u ^ 2 = k at bound h ⊢
  have sq : k * k ≤ NSOneLeOne.mulAddOne10 k :=
      sq k ▸ NSOneLeOne.powLe_mulAdd.1 k
  have hk := (Nat.le_mul_self k).trans sq
  have pos := Nat.mul_pos ((Nat.zero_le _).trans_lt card) hd
  refine fieldCriterion (NSOneLeOne.powLe_mulAdd.2 d _ _ _ _ k _ _ (by omega)
      (by omega) (by omega) (Nat.succ_pos _) (by omega) (by omega)
    (intCriterion_holds' _ _ Unit _ _ _ _ (by rw [Fintype.card_prod, Fintype.card_fin]) ?_ pos pos
      ((Nat.mul_le_mul (by omega) (by omega)).trans sq) (Nat.succ_pos _) (by omega) (by omega)))
    (((Nat.le_succ _).trans (Nat.le_mul_of_pos_right _ (by omega))).trans bound) bound
  rw [Fintype.card_prod, Fintype.card_fin]
  exact Nat.mul_le_mul_right d card.le

private theorem pred_zero6 {x a y : ℕ} (h : x ≤ 2 ^ a) (ha : a ≤ 2 ^ y) : Pred2 0 y 0 x :=
  h.trans (Nat.pow_le_pow_right two_pos ha)

theorem pred_zero_kappaEq {N q d t u y : ℕ} (hN : 1 ≤ N) (hy : 20 ≤ y)
    (h : powMulMulMul N q d (2 * t + 1) u ≤ 2 ^ y) : Pred2 0 y 14 (kappa30EqGt N q d t u) := by
  have s := pred_mulLog (q := q) (d := d) (t := 2 * t + 1) (u := u) hN
  obtain ⟨s₁, s₂⟩ := mulLog_mul_le_mulMul (q := q) (d := d) (t := 2 * t + 1) (u := u) hN
  have c := @pred_zero2 0 y hy
  have hQ := pred_zero6 le_rfl h
  rw [powMulMulMul] at h
  have hC := pred_zero6 (y := y) (s.aux12 mul_mulLog_mul_add).2 (by omega)
  have hu := pred_zero6 (y := y) s.lePow5 (by omega)
  have hd := pred_zero6 (y := y) ((Nat.le_succ d).trans s.addOneLePow) (by omega)
  have hN' := pred_zero6 (y := y) s.le21 (by omega)
  have hr := pred_zero6 (y := y) s.r_le (by omega)
  have ht := (pred_zero6 (y := y) s.lePow3 (by omega)).add (c 1)
  exact Pred2.mono ((((((hQ.add (c 1)).mul (hC.add (c 1))).add (hu.add (c 1))).add
      (((c 6).mul (hd.pow 2)).mul
    (hN'.pow 2))).add (ht.aux217 (by omega))).add ((((c 8).mul hN').mul hr).mul ht)) (by decide)

theorem kappaKappa_kappaEq_kappa34_kappa33 {n R d t : ℕ} (hn : 2 ≤ n) : kappa38Kappa37Def kappa30EqGt kappa34
    (kappa33 kappa32)
    (kappa35 kappa34) (fun _ _ d => d) kappa36 n R d t ≤ singleBound2 n R d t := by
  obtain ⟨W, hW⟩ : ∃ W, W = (d + 1) ^ 7 * (t + 1) ^ 6 * (Nat.log 2 ((d + 1) * (t + 1)) + 1) ^ 7 :=
      ⟨_, rfl⟩
  obtain ⟨G, hG⟩ : ∃ G, G = (16 * (n + R + 1)) ^ (3 * n + 38) * W := ⟨_, rfl⟩
  obtain ⟨y, hy⟩ : ∃ y, y = 109 + (Nat.log 2 G + 1) := ⟨_, rfl⟩
  have W₁ : (d + 1) * (t + 1) ≤ W := hW ▸ (Nat.mul_le_mul (Nat.le_self_pow (by norm_num) _)
    (Nat.le_self_pow (by norm_num) _)).trans (Nat.le_mul_of_pos_right _ (by positivity))
  have W₂ : d + t + 1 ≤ W := le_trans (by nlinarith only [Nat.zero_le (d * t)]) W₁
  have g₁ : (n + R + 1) ^ 2 ≤ G := hG ▸ ((Nat.pow_le_pow_left (by omega) 2).trans
    (Nat.pow_le_pow_right (by omega) (by omega))).trans (Nat.le_mul_of_pos_right _ (by omega))
  have g₂ : W ≤ G := hG ▸ Nat.le_mul_of_pos_left _ (pow_pos (by omega) _)
  have g₃ : n * n + R * n + 2 * n + R ≤ (n + R + 1) ^ 2 := by
    nlinarith only [Nat.zero_le (R * R), Nat.zero_le (R * n)]
  have s₁ : n ^ 2 * (t + 1) - 1 + 1 = n ^ 2 * (t + 1) :=
      Nat.sub_add_cancel (Nat.succ_le_of_lt (by positivity))
  have s₂ := Nat.sub_add_cancel (show 1 ≤ 2 * (n + R + 1) * (n ^ 2 * (t + 1)) from Nat.succ_le_of_lt
      (by positivity))
  have G₁ : 2 ^ 109 * G ≤ 2 ^ y := by
    rw [hy, pow_add]
    exact Nat.mul_le_mul_left _ (Nat.lt_pow_succ_log_self one_lt_two G).le
  have h : ∀ N t' u, 1 ≤ N → N ≤ 2 ^ n → t' + 1 ≤ 2 * (n + R + 1) * (n ^ 2 * (t + 1)) →
      u ≤ 2 * R ^ n * n ^ 2 * (n + R + 1) * (t + 1) →
          Pred2 0 y 14 (kappa30EqGt N (R ^ n) d t' u) :=
    fun N t' u h₁ h₂ h₃ h₄ => pred_zero_kappaEq h₁ (by omega)
      ((powMul_pow_le_pow hn h₁ h₂ (by linarith only [h₃]) h₄).trans (by rwa [← hW, ← hG]))
  generalize kappa30EqGt = x2 at h
  have sum := Finset.sum_le_card_nsmul (Finset.range n) _ _ fun k hk => h (n.choose k)
    (2 * (n + R + 1) * (n ^ 2 * (t + 1) - 1 + 1) - 1) _ (Nat.choose_pos (Finset.mem_range.1 hk).le)
    (Nat.choose_le_two_pow n k) (by rw [s₁, s₂]) (Nat.sub_le _ 1)
  rw [Finset.card_range, smul_eq_mul] at sum
  have c := @pred_zero2 0 y (by omega)
  have two : ∀ x : ℕ, x ≤ 2 ^ x := fun _ => Nat.lt_two_pow_self.le
  have pow : ∀ x : ℕ, x ^ n ≤ 2 ^ (x * n) := fun x =>
      (Nat.pow_le_pow_left (two x) n).trans_eq (pow_mul 2 x n).symm
  have hn' := pred_zero6 (y := y) (two n) (by omega)
  have hR := pred_zero6 (y := y) (two R) (by omega)
  have ht := pred_zero6 (y := y) (two t) (by omega)
  have hd := pred_zero6 (y := y) (two d) (by omega)
  have hq := pred_zero6 (y := y) (pow R) (by omega)
  have h₂ := pred_zero6 (y := y) (pow 2) (by omega)
  have h₄ := pred_zero6 (y := y) (pow 4) (by omega)
  have hF := pred_zero6 (y := y) ((Nat.factorial_le_pow n).trans (pow n)) (by omega)
  have hS := ((hn'.pow 2).mul (ht.add (c 1))).aux217 (Nat.sub_le _ 1)
  have hX := (hn'.mul (show Pred2 0 y 14 _ from le_rfl)).aux217 sum
  have hM : Pred2 0 y 12 (kappa34 n R d) := Pred2.mono
    ((c 6).mul ((((hn'.add (c 1)).pow 2).mul ((hd.add (c 1)).pow 2)).mul ((hq.add hd).add (c 2))))
        (by decide)
  have hΓ := Pred2.mono (c' := 30)
    (((((((hM.add (((h₂.mul hn').add (hn'.pow 2)).add
        (hn'.mul (((c 2).mul hd).mul (hd.add (c 1)))))).add (c 1)).mul
    (((hn'.add hR).add (c 2)).pow 2)).mul (hd.add (c 1))).mul (hF.add (c 1))).mul
        (hS.add (c 1))).mul ((c 1).add
    hX)) (by decide)
  refine le_trans (Pred2.mono (c' := 40)
    ((((((c 8).mul (hn'.pow 2)).mul (ht.add (c 1))).mul
        (((((((hM.add ((hn'.mul hM).add ((((c 16).mul (hq.add (c
    1))).mul h₂).mul ((hn'.add (c 1)).pow 3)))).add (((c 2).mul hd).add (c 2))).add (c 1)).mul
        (hd.add (c 1))).mul
    ((hn'.add hR).add (c 1))).mul (hd.add (c 1))).mul (hq.add (c 1)))).mul (hΓ.add (c 1))).add
        ((h₄.mul hn').mul
    ((((c 2).mul hd).add hn').add (c 1)))) (by decide))
    (Nat.pow_le_pow_right two_pos ?_)
  calc 2 ^ (y + 40) = (2 ^ 5) ^ 30 * 2 ^ Nat.log 2 G := by rw [hy]; ring
    _ ≤ (16 * (n + R + 1)) ^ 32 * G := Nat.mul_le_mul ((Nat.pow_le_pow_left (by omega) 30).trans
        (Nat.pow_le_pow_right (by omega) (by norm_num))) (Nat.pow_log_le_self 2 (by omega))
    _ = _ := by rw [hG, hW, ← mul_assoc, ← pow_add, add_comm 32]

theorem leImp37 (aux : FactPrimeFieldCharPFin) (fn282 : FactPrimeField13) : LeImpSingleBound2Eq :=
  fun n R d t hn K _ _ hd L T x2 x3 hF x hx h₁ h₂ =>
    leImp_kappaKappa_powMul2 (leImp_kappaEq (aux328 aux fn282)) impLe7
        impField10
    fieldNumber54 fieldNumber_kappa34_2 fieldNumber_kappa33_kappa32 commRing11 fieldAbsolute2 fieldAbsolute7 fieldNumber8 field120
    fieldNumber41 fieldNumber13 fieldNumber_eq_gt
        fieldNumber_kappa36 fieldNumber30
    n R d t hn K hd L T x2 x3 hF x hx h₁ (lt_of_le_of_lt
        (mul_le_mul_of_nonneg_right (Nat.cast_le.2 (kappaKappa_kappaEq_kappa34_kappa33 hn))
      (zero_le_one.trans (fieldNumber30.2.2.2.2.2.2.1 K n R L T).2.2.2)) h₂)

end ExplicitBounds2.SubspaceTheorem2.NSLeCoeffEq
