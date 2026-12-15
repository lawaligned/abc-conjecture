import Arithmetic.ExplicitBounds.NSFactPrimeLt.Lemmas2
import Arithmetic.ExplicitBounds.NSAux.MulLogPlusZeroLe

open scoped NNReal BigOperators
noncomputable section
namespace ExplicitBounds2.NSFactPrimeLt
open Arithmetic2 Arithmetic2.ConstantTuple
open CoreLib MvPolynomial

variable [Pred13]

private theorem mul_le9 {Q Q' a J : ℝ} (hQ : 0 ≤ Q) (hQQ' : Q ≤ Q') (tendstoAtTop : 0 ≤ J)
    (h : Q' * a ≤ J) :
    Q * a ≤ J := by
  rcases le_or_gt 0 a with ha | ha
  · exact (mul_le_mul_of_nonneg_right hQQ' ha).trans h
  · have : Q * a ≤ 0 := by nlinarith
    linarith

theorem impFintype11 : ImpFintypeCard := by
  intro x2 ι κ φ _ _ _ n s k c1 c2 x3 falseTrueDef addMul2 x4 Q J pl w g τ γ M q y e ρ x tendstoAtTop hτ hw
      h6 x5 hρ
      h8 hA
  have hk : 1 ≤ k := by omega
  obtain ⟨x6, x7, x8, hL⟩ := le_and_div_le x4 hk
  have h9 : (0:ℝ) < Pred13.sz k := by linarith
  have hJ' : ((Q:ℝ) + 1) * (Pred13.sz k : ℝ) ≤ J := by exact_mod_cast tendstoAtTop
  have h10 : (0:ℝ) ≤ Q := Nat.cast_nonneg Q
  have h11 : (Pred13.sz k : ℝ) ≤ J := by nlinarith
  have h14 : (0:ℝ) < J := by linarith
  have h15 : (0:ℝ) ≤ J := h14.le
  have he1 : 1 / (Pred13.sz k : ℝ) ≤ NSAux11.oneDivMul2 k / k := by
    have : 1 / (Pred13.sz k : ℝ) ≤ 2 / (Pred13.sz k : ℝ) := by gcongr; norm_num
    linarith
  have h16 : ((Q:ℝ) + 1) * (Pred13.sz k : ℝ) ≤ (((Q + 1) * Pred13.sz k : ℕ) : ℝ) :=
      by push_cast; exact le_rfl
  have hQQ' : (Q:ℝ) ≤ (((Q + 1) * Pred13.sz k : ℕ) : ℝ) := by nlinarith
  have h17 : 0 < (Q + 1) * Pred13.sz k := Nat.mul_pos (Nat.succ_pos Q)
      (by have := Pred13.le24 k; omega)
  have h18 : ∀ l, 0 ≤ τ l := fun l => (hτ l).1
  obtain ⟨-, hA2, -⟩ := hA
  have h19 : ∀ m, 1 / (Pred13.sz k : ℝ) ≤ (maxOneGe x m : ℝ) := fun m =>
      by linarith [(hA2 m).1, h18 m]
  have htT : ∀ l, 1 / (Pred13.sz k : ℝ) ≤ (fn96 (κ := κ) x l : ℝ) := by
    have h1 : 1 / (Pred13.sz k : ℝ) ≤ ((1 : ℝ≥0) : ℝ) := by
      rw [NNReal.coe_one, div_le_one h9]; linarith
    intro l
    rcases l with m | c | ⟨j, f⟩ | ⟨j, m⟩ | _
    · exact h19 m
    · exact h1
    · exact h1
    · exact h19 m
    · exact h1
  have hgp : ∀ (gp : ι → Fin (NSAux11.cardFin ι n s k + 1)) m, ((gp m : ℕ)) ≤
      NSAux11.fn259 (Fintype.card ι) n k s :=
    fun gp m => Nat.lt_succ_iff.mp (gp m).isLt
  have h20 : ∀ l, (Q:ℝ) * (logPlus (y l) - e l * Real.log q) ≤ J := fun l =>
    mul_le9 h10 hQQ' h15 (x5 l).2
  have h22 : ∀ l : NSAux11.Struct16 ι κ φ s, ((0:ℕ):ℝ) * Real.log q ≤
      ((fn96 (κ := κ) x l : ℝ) - 1 /
      (Pred13.sz k : ℝ)) * J :=
    fun l => by rw [Nat.cast_zero, zero_mul]; exact mul_nonneg (by linarith [htT l]) h15
  have hs0 : ∀ a : ℤ, (Q:ℝ) * logPlus a ≤ J → (Q:ℝ) * (logPlus a - ((0:ℕ):ℝ) * Real.log q) ≤ J := fun a h =>
      by
    rw [Nat.cast_zero, zero_mul, sub_zero]; exact h
  have h24 : ∀ (j : Fin s) (f : φ), (e (pl j f) : ℝ) * Real.log q ≤ J / 4 := fun j f => by
    have h1 := (x5 (pl j f)).1
    have h2 := mul_le_mul_of_nonneg_right (hτ (pl j f)).2 h15
    linarith
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · funext l; rfl
  · intro v l
    change ((NSAbsInlEq3.absInrInl2 (κ := κ) (s := s) (k := k) n e pl v l : ℕ) :
        ℝ) * Real.log q ≤
        ((fn96 (κ := κ) x l : ℝ) - 1 / (Pred13.sz k : ℝ)) * J ∧
      (Q : ℝ) * (logPlus (NSAbsInlEq3.absInlEqGtZero (s := s) (k := k) n y w ρ pl v l) -
        ((NSAbsInlEq3.absInrInl2 (κ := κ) (s := s) (k := k) n e pl v l : ℕ) :
            ℝ) * Real.log q) ≤ J
    rcases v with _ | i | ⟨i, gp⟩ <;> rcases l with m | c | ⟨j, f⟩ | ⟨j, m⟩ | _
    · exact ⟨h22 _, hs0 _ (NSAux11.mul_logPlus_zero_le h15)⟩
    · exact ⟨h22 _, hs0 _ (NSAux11.mul_logPlus_zero_le h15)⟩
    · exact ⟨h22 _, hs0 _ (NSAux11.mul_logPlus_zero_le h15)⟩
    · exact ⟨h22 _, hs0 _ (NSAux11.mul_logPlus_zero_le h15)⟩
    · exact ⟨h22 _, hs0 _ (NSAux11.mul_logPlus_zero_le h15)⟩
    · exact ⟨NSAux11.le_sub_one_div_mul h15 (x5 m).1 (hA2 m).1 he1, h20 m⟩
    · exact ⟨h22 _, hs0 _ (NSAux11.mul_logPlus_zero_le h15)⟩
    · refine ⟨NSAux11.le_sub_one_div NNReal.coe_one h15 (h24 j f) x6, ?_⟩
      have h := h20 (pl j f)
      rw [h8 j j.2 f] at h
      exact h
    · by_cases hji : j ≤ i
      · have fn94 : NSAbsInlEq3.absInlEqGtZero (s := s) (k := k) n y w ρ pl (.inr (.inl i))
            (.inr (.inr (.inr (.inl (j,
          m))))) = y m :=
          if_pos hji
        have h25 : NSAbsInlEq3.absInrInl2 (κ := κ) (s := s) (k := k) n e pl
            (.inr (.inl i)) (.inr (.inr (.inr (.inl
            (j, m))))) =
            e m := if_pos hji
        rw [fn94, h25]; exact ⟨NSAux11.le_sub_one_div_mul h15 (x5 m).1 (hA2 m).1 he1, h20 m⟩
      · have fn94 : NSAbsInlEq3.absInlEqGtZero (s := s) (k := k) n y w ρ pl (.inr (.inl i))
            (.inr (.inr (.inr (.inl (j,
          m))))) = 0 :=
          if_neg hji
        have h25 : NSAbsInlEq3.absInrInl2 (κ := κ) (s := s) (k := k) n e pl
            (.inr (.inl i)) (.inr (.inr (.inr (.inl
            (j, m))))) =
            0 := if_neg hji
        rw [fn94, h25]; exact ⟨h22 _, hs0 _ (NSAux11.mul_logPlus_zero_le h15)⟩
    · exact ⟨h22 _, hs0 _ (NSAux11.mul_logPlus_zero_le h15)⟩
    · exact ⟨h22 _, hs0 _ (NSAux11.mul_le4 h10
          (NSAux11.logPlus_le_add_one k (hgp gp m)) hL x8 h9 hJ')⟩
    · exact ⟨h22 _, hs0 _ (NSAux11.mul_le8 h10
          (x2 ι k _ (NSAux11.fn259 (Fintype.card ι) n k s) J (ρ c)
          (fun m =>
        (gp m : ℕ)) c1
        h17 (hgp gp) (hρ c)) h16 x6 hL x8 hJ')⟩
    · have fn94 : NSAbsInlEq3.absInlEqGtZero (s := s) (k := k) n y w ρ pl
          (.inr (.inr (i, gp))) (.inr (.inr (.inl (j, f)))) =
          ((gp (pl j f) : ℕ) : ℤ) := by
        show eval (fun m => ((gp m : ℕ) : ℤ)) (X (pl j f) : MvPolynomial ι ℤ) = _
        rw [MvPolynomial.eval_X]
      rw [fn94]
      exact ⟨h22 _, hs0 _ (NSAux11.mul_le4 h10
          (NSAux11.logPlus_le_add_one k (hgp gp _)) hL x8 h9 hJ')⟩
    · by_cases hji : j ≤ i
      · have fn94 : NSAbsInlEq3.absInlEqGtZero (s := s) (k := k) n y w ρ pl
            (.inr (.inr (i, gp))) (.inr (.inr (.inr (.inl
          (j, m))))) =
            ((gp m : ℕ) : ℤ) := if_pos hji
        rw [fn94]; exact ⟨h22 _, hs0 _ (NSAux11.mul_le4 h10
            (NSAux11.logPlus_le_add_one k (hgp gp m)) hL x8 h9 hJ')⟩
      · have fn94 : NSAbsInlEq3.absInlEqGtZero (s := s) (k := k) n y w ρ pl
            (.inr (.inr (i, gp))) (.inr (.inr (.inr (.inl
          (j, m))))) =
            0 := if_neg hji
        rw [fn94]; exact ⟨h22 _, hs0 _ (NSAux11.mul_logPlus_zero_le h15)⟩
    · exact ⟨h22 _, hs0 _ (NSAux11.mul_logPlus_zero_le h15)⟩
  · intro v fn94
    rcases v with _ | i | ⟨i, gp⟩
    · funext l; rfl
    · exact absurd rfl (fn94 i)
    · funext l; rfl
  · intro r hr l
    obtain ⟨i, -, rfl⟩ := List.mem_map.1 hr
    change memFilterEqZero κ x i l = fn96 (κ := κ) x l ∨
      (memFilterEqZero κ x i l = 0 ∧ NSAbsInlEq3.absInlEqGtZero (s := s) (k := k) n y w ρ pl
          (.inr (.inl i)) l = 0)
    unfold memFilterEqZero
    split_ifs with hl
    · exact Or.inl rfl
    · refine Or.inr ⟨rfl, ?_⟩
      rcases l with m | c | ⟨j, f⟩ | ⟨j, m⟩ | _
      · exact absurd (by simp [NSAux11.filterEqGtAbsInr]) hl
      · exact absurd (by simp [NSAux11.filterEqGtAbsInr]) hl
      · exact absurd (by simp [NSAux11.filterEqGtAbsInr]) hl
      · have hji : ¬ j ≤ i := fun h => hl (by simp [NSAux11.filterEqGtAbsInr, h])
        exact if_neg hji
      · exact absurd (by simp [NSAux11.filterEqGtAbsInr]) hl
  · intro r hr
    obtain ⟨i, -, rfl⟩ := List.mem_map.1 hr
    refine ⟨?_, ?_⟩
    · intro pf hpf
      obtain ⟨f, -, rfl⟩ := List.mem_map.1 hpf
      obtain ⟨-, hw0, x9, x10⟩ := (hw i i.2).1 f
      change 0 < w i f ∧ ¬ (q : ℤ) ∣ w i f ∧ 2 * logPlus (w i f) ≤ (((1 : ℝ≥0) : ℝ) - 1 /
          (Pred13.sz k : ℝ)) * J
      exact ⟨hw0, fun hq => h6 (hq.trans x9),
          NSAux11.mul_le_sub_one NNReal.coe_one h15 x10 x6⟩
    · refine List.pairwise_map.2 ?_
      exact List.Pairwise.imp (fun hab => (hw i i.2).2 hab) (List.Nodup.filter _
          (Finset.nodup_toList _))

end ExplicitBounds2.NSFactPrimeLt
