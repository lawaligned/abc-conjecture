import Arithmetic.ExplicitBounds.SubspaceTheorem.OneAddLogAbsDiscr
section

namespace ExplicitBounds2.SubspaceTheorem2
open Finset

theorem powersetCard_univ_finset_fin {n p : ℕ} (hp : 1 ≤ p) (i : Fin n) :
    ((powersetCard p (univ : Finset (Fin n))).filter fun S => i ∈ S).card =
      (n - 1).choose (p - 1) := by
  classical
  obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, by omega⟩
  have h9 : (univ : Finset (Fin n)) = insert i (univ.erase i) := (insert_erase (mem_univ i)).symm
  rw [h9, powersetCard_succ_insert (notMem_erase i univ), filter_union]
  have h1 : ((powersetCard (q + 1) (univ.erase i)).filter fun S => i ∈ S) = ∅ := by
    refine filter_eq_empty_iff.mpr fun S hS hiS => ?_
    exact notMem_erase i univ ((mem_powersetCard.mp hS).1 hiS)
  have h2 : (((powersetCard q (univ.erase i)).image (insert i)).filter fun S => i ∈ S) =
      (powersetCard q (univ.erase i)).image (insert i) :=
    filter_true_of_mem fun S hS => by
      obtain ⟨A, -, rfl⟩ := mem_image.mp hS
      exact mem_insert_self i A
  rw [h1, h2, empty_union, card_image_of_injOn, card_powersetCard, card_erase_of_mem (mem_univ i),
    card_univ, Fintype.card_fin, Nat.add_sub_cancel]
  intro A hA B hB hAB
  have h10 : i ∉ A := fun h => notMem_erase i univ ((mem_powersetCard.mp hA).1 h)
  have h11 : i ∉ B := fun h => notMem_erase i univ ((mem_powersetCard.mp hB).1 h)
  have := congrArg (fun S => S.erase i) hAB
  simpa [erase_insert h10, erase_insert h11] using this

theorem sum_fin_equivFin_eq {n p : ℕ} (φ : Fin n → ℝ) (S : finsetFinDiv n p) :
    ∑ a : Fin p, φ (fn207 n p (equivFinOfCardEqCard_finset_lenCard_fin n p S) a) = ∑ x ∈ S.1, φ x := by
  classical
  have hS : fn207 n p (equivFinOfCardEqCard_finset_lenCard_fin n p S) = S.1.orderEmbOfFin S.2 := by
    simp [fn207]
  rw [hS]
  conv_rhs => rw [← image_orderEmbOfFin_univ S.1 S.2]
  rw [sum_image fun a _ b _ h => (S.1.orderEmbOfFin S.2).injective h]

theorem sum_fin_sum_fin_eq_sub_one {n p : ℕ} (hp : 1 ≤ p) (φ : Fin n → ℝ) :
    ∑ I : Fin (n.choose p), ∑ a : Fin p, φ (fn207 n p I a) =
      ((n - 1).choose (p - 1) : ℝ) * ∑ i, φ i := by
  classical
  rw [← (equivFinOfCardEqCard_finset_lenCard_fin n p).sum_comp]
  simp_rw [sum_fin_equivFin_eq]
  rw [← sum_subtype (powersetCard p (univ : Finset (Fin n)))
    (fun S => by simp [mem_powersetCard]) (fun S => ∑ x ∈ S, φ x)]
  have : ∀ S : Finset (Fin n), ∑ x ∈ S, φ x = ∑ x, if x ∈ S then φ x else 0 := fun S => by
    rw [sum_ite_mem, univ_inter]
  simp_rw [this]
  rw [sum_comm, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [← sum_filter, sum_const, powersetCard_univ_finset_fin hp i, nsmul_eq_mul]
  simp only [mem_univ, if_true]

theorem add_le_add5 {p : ℕ} (f : Fin p → ℕ) (hf : StrictMono f) (a : Fin p) :
    ∀ j (hj : a.val + j < p), f a + j ≤ f ⟨a.val + j, hj⟩
  | 0, _ => le_of_eq (by simp)
  | j + 1, hj => by
    have ih := add_le_add5 f hf a j (by omega)
    have : f ⟨a.val + j, by omega⟩ < f ⟨a.val + (j + 1), hj⟩ := hf (Fin.mk_lt_mk.mpr (by omega))
    omega

theorem orderEmbOfFin_tendstoAt_add_le {n p : ℕ} (J : Finset (Fin n)) (tendstoAtTop : J.card = p) (a : Fin p) :
    (J.orderEmbOfFin tendstoAtTop a : ℕ) + p ≤ n + a := by
  have hmono : StrictMono fun b : Fin p => (J.orderEmbOfFin tendstoAtTop b : ℕ) :=
    fun b c hbc => (J.orderEmbOfFin tendstoAtTop).strictMono hbc
  have hb : a.val + (p - 1 - a.val) < p := by have := a.isLt; omega
  have h := add_le_add5 _ hmono a (p - 1 - a.val) hb
  have hlt := (J.orderEmbOfFin tendstoAtTop ⟨a.val + (p - 1 - a.val), hb⟩).isLt
  have := a.isLt
  omega

theorem prod_fin_orderEmbOfFin_tendstoAt {n k p : ℕ} (hkp : k + p = n) (h6 : 1 ≤ k) (hp : 1 ≤ p)
    (f : Fin n → ℝ) (h8 : ∀ i, 0 ≤ f i) (hmono : Monotone f) (J : Finset (Fin n))
    (tendstoAtTop : J.card = p) (h9 : ∃ i ∈ J, i.val < k) :
    (∏ a : Fin p, f (J.orderEmbOfFin tendstoAtTop a)) * f ⟨k, by omega⟩ ≤
      f ⟨k - 1, by omega⟩ * ∏ a : Fin p, f ⟨k + a.val, by have := a.isLt; omega⟩ := by
  obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, by omega⟩
  rw [Fin.prod_univ_succ, Fin.prod_univ_succ]
  have h0 : f (J.orderEmbOfFin tendstoAtTop 0) ≤ f ⟨k - 1, by omega⟩ := by
    apply hmono
    obtain ⟨i, x2, hik⟩ := h9
    have hz : J.orderEmbOfFin tendstoAtTop 0 = J.min' ⟨i, x2⟩ :=
      orderEmbOfFin_zero tendstoAtTop (Nat.succ_pos q)
    rw [hz, Fin.le_iff_val_le_val]
    have := J.min'_le i x2
    rw [Fin.le_iff_val_le_val] at this
    simp only
    omega
  have hs : ∏ a : Fin q, f (J.orderEmbOfFin tendstoAtTop a.succ) ≤
      ∏ a : Fin q, f ⟨k + (a.succ : Fin (q + 1)).val, by have := a.isLt; simp; omega⟩ := by
    refine Finset.prod_le_prod₀ (fun a _ => h8 _) fun a _ => hmono ?_
    rw [Fin.le_iff_val_le_val]
    have := orderEmbOfFin_tendstoAt_add_le J tendstoAtTop a.succ
    simp only [Fin.val_succ] at this ⊢
    omega
  have hk : f ⟨k, by omega⟩ = f ⟨k + (0 : Fin (q + 1)).val, by simp; omega⟩ := by simp
  have hA : 0 ≤ ∏ a : Fin q, f (J.orderEmbOfFin tendstoAtTop a.succ) := prod_nonneg fun a _ => h8 _
  rw [← hk]
  calc f (J.orderEmbOfFin tendstoAtTop 0) * (∏ a : Fin q, f (J.orderEmbOfFin tendstoAtTop a.succ)) * f ⟨k, by omega⟩
      ≤ f ⟨k - 1, by omega⟩ * (∏ a : Fin q, f ⟨k + (a.succ : Fin (q + 1)).val, by
          have := a.isLt; simp; omega⟩) * f ⟨k, by omega⟩ := by
        gcongr
        · exact h8 _
        · exact h8 _
    _ = f ⟨k - 1, by omega⟩ * (f ⟨k, by omega⟩ * ∏ a : Fin q, f ⟨k + (a.succ : Fin (q + 1)).val, by
          have := a.isLt; simp; omega⟩) := by ring

theorem injective5 (n s : ℕ) (I : Fin (n.choose s)) : Function.Injective (fn207 n s I) := by
  unfold fn207
  exact (Finset.orderEmbOfFin _ _).injective

theorem le_sub {n k : ℕ} (hk : k < n) (h6 : 1 ≤ k) : 2 ≤ n.choose (n - k) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  obtain ⟨q, hq⟩ : ∃ q, m + 1 - k = q + 1 := ⟨m - k, by omega⟩
  rw [hq, Nat.choose_succ_succ']
  have h1 := Nat.choose_pos (show q ≤ m by omega)
  have h2 := Nat.choose_pos (show q + 1 ≤ m by omega)
  omega

theorem mul_factorial_le_factorial {n p : ℕ} (hp : p ≤
    n) : n.choose p * p.factorial ≤ n.factorial := by
  have h := Nat.choose_mul_factorial_mul_factorial hp
  calc n.choose p * p.factorial ≤ n.choose p * p.factorial * (n - p).factorial :=
        Nat.le_mul_of_pos_right _ (Nat.factorial_pos _)
    _ = n.factorial := h

theorem add_one_add_factorial (n d C₃ h9 : ℕ) (hn : 1 ≤ n) :
    ((n : ℝ) + 1) + n.factorial + n * h9 + C₃ + n * ((d : ℝ) + 1) * (n.factorial + n) ≤
      ((C₃ : ℝ) + h9 + 1) * ((n : ℝ) + 2) ^ 2 * ((d : ℝ) + 1) * ((n.factorial : ℝ) + 1) := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hc : (1 : ℝ) ≤ (C₃ : ℝ) + h9 + 1 := by
    have := (Nat.cast_nonneg C₃ : (0 : ℝ) ≤ _); have := (Nat.cast_nonneg h9 : (0 : ℝ) ≤ _); linarith
  have hb : (1 : ℝ) ≤ (d : ℝ) + 1 := by have := (Nat.cast_nonneg d : (0 : ℝ) ≤ _); linarith
  have h8 : (0 : ℝ) ≤ n.factorial := Nat.cast_nonneg _
  have hf : (1 : ℝ) ≤ (n.factorial : ℝ) + 1 := by linarith
  set cc : ℝ := (C₃ : ℝ) + h9 + 1
  set field171 : ℝ := (d : ℝ) + 1
  set h10 : ℝ := (n.factorial : ℝ) + 1
  set Q := cc * field171 * h10
  have hcb : 1 ≤ cc * field171 := one_le_mul_of_one_le_of_one_le hc hb
  have hbf : 1 ≤ field171 * h10 := one_le_mul_of_one_le_of_one_le hb hf
  have h11 : 1 ≤ Q := one_le_mul_of_one_le_of_one_le hcb hf
  have h14 : cc ≤ Q := by
    have : cc * 1 ≤ cc * (field171 * h10) := mul_le_mul_of_nonneg_left hbf (by linarith)
    simp only [Q]; nlinarith
  have hQf : h10 ≤ Q := by
    have : 1 * h10 ≤ (cc * field171) * h10 := mul_le_mul_of_nonneg_right hcb (by linarith)
    simp only [Q]; linarith
  have h15 : field171 * h10 ≤ Q := by
    have : 1 * (field171 * h10) ≤ cc * (field171 * h10) := mul_le_mul_of_nonneg_right hc (by linarith)
    simp only [Q]; nlinarith
  have hQb : field171 ≤ Q := by
    have : field171 * 1 ≤ field171 * h10 := mul_le_mul_of_nonneg_left hf (by linarith)
    linarith
  have h16 : (0 : ℝ) ≤ n := by linarith
  have a1 : (n : ℝ) * cc ≤ n * Q := mul_le_mul_of_nonneg_left h14 h16
  have a2 : (n : ℝ) * (field171 * h10) ≤ n * Q := mul_le_mul_of_nonneg_left h15 h16
  have a3 : (n : ℝ) ^ 2 * field171 ≤ n ^ 2 * Q := mul_le_mul_of_nonneg_left hQb (by positivity)
  have h17 : ((n : ℝ) + 1) * 1 ≤ ((n : ℝ) + 1) * Q := mul_le_mul_of_nonneg_left h11 (by linarith)
  have h18 : (C₃ : ℝ) ≤ n * C₃ := le_mul_of_one_le_left (Nat.cast_nonneg _) hn'
  have h19 : (n : ℝ) * field171 * (n.factorial + n) = n * (field171 * h10) - n * field171 + n ^ 2 * field171 := by
    simp only [h10]; ring
  have a7 : (0 : ℝ) ≤ n * field171 := by positivity
  have h20 : cc * (n + 2) ^ 2 * field171 * h10 = Q * (n ^ 2 + 4 * n + 4) := by simp only [Q]; ring
  rw [h20]
  nlinarith

end ExplicitBounds2.SubspaceTheorem2
