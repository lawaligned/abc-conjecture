module

public import Arithmetic.CoreLib.Networks.EqGtEqRecEqGt
public import Arithmetic.CoreLib.Networks.PointOfEqExpDiv

@[expose] public section

open Finset
noncomputable section
namespace CoreLib.Networks.NS.Struct50
variable {H : ImpImp} {K : Type} [Fintype K] {F : Flat} {h s G R c : ℝ}

omit [Fintype K] in
theorem existsImp3 (A B C : Struct50 H K) : (A ⊞ B ⊞ C).ExistsImpEq (B ⊞ A ⊞ C) :=
  .existsImp (Sum.elim (.inr ∘ .inl) (Sum.map id .inr)) (Sum.elim (.inr ∘ .inl) (Sum.map id .inr))
    (by rintro (_ | _ | _) (_ | _ | _) <;> rfl) (by rintro (_ | _ | _) <;> exact le_rfl)

theorem Le.iterate {A B C : Struct50 H K} (h₁ : Le F h s G c (A ⊞ C) (B ⊞ C)) (hc : 0 ≤ c) (hG : 0 < G) (n : ℕ) :
    Le F h s G (c ^ n) (aux10 (Fin n) A ⊞ C) (aux10 (Fin n) B ⊞ C) := by
  induction n with
  | zero =>
    rw [pow_zero]
    exact (ExistsImpEq.aux103 (A := aux10 (Fin 0) A) (B := aux10 (Fin 0) B) (.existsImp (fun a => a.1.elim0)
      (fun b => b.1.elim0) (fun a => a.1.elim0)
      fun a => a.1.elim0) C).le hG
  | succ n ih =>
    have hn := pow_nonneg hc n
    have hn' := mul_nonneg hn hc
    have step : Le F h s G (c ^ n * c) (A ⊞ aux10 (Fin n) A ⊞ C) (B ⊞ aux10 (Fin n) B ⊞ C) :=
      (((ih.aux407 A hn hG).aux189 (existsImp3 _ _ _) hn hG).trans (h₁.aux407 _ hc hG) hn).aux189
        (existsImp3 _ _ _) hn' hG
    rw [pow_succ]
    refine ((aux_existsImp_aux A _ (finSuccEquiv n).injective).aux103 C).aux141 ?_ hG
    refine ((aux_option_existsImp_aux A).aux103 C).aux141 ((existsImp5 _ _ _).aux141 ?_ hG) hG
    refine Le.aux189 ?_ ((aux_existsImp_aux B _ (finSuccEquiv n).symm.injective).aux103 C) hn' hG
    exact (step.aux189 (existsImp6 _ _ _) hn' hG).aux189 ((aux_existsImp_aux_option B).aux103 C) hn' hG

variable [Nonempty K] {Y : Struct50 H K} {ι : Type} [Fintype ι] {J : ι → Y.O} {g : ℝ}

theorem aux327 (k₀ : K) (hY : (eq58 H K).ExistsImpEq Y) (hg : Y.ex F h h h ≤ (Y.aux36 J).ex F h h h + Real.exp (g / h))
    (hG : 0 < G) (hh : 0 < h) (hR : 0 ≤ R) (hd : ∀ l, ‖H.d l‖ ≤ R) :
    Le F h s G (mulDiv R G ^ 2) (eq58 H K ⊞ (Y.aux36 J).eqEq7 K) ((Y.aux36 J ⊞ (pointOf H k₀ g).eqEq7 K) ⊞ (Y.aux36 J).eqEq7 K) := by
  have hc : 0 ≤ mulDiv R G ^ 2 := sq_nonneg _
  have h0 : (Y.eqRecEqZ h h).T ≠ 0 := fun e =>
    (Real.exp_pos _).not_ge (((exp_mul_log_card F hh hh.le).trans (hY.le257 F hh)).trans_eq (ite_eq_left e))
  have fn94 : Y.ex F h h h ≤ (Y.aux36 J ⊞ pointOf H k₀ g).ex F h h h :=
    hg.trans (pointOf_eq_exp_div F k₀ g hh ▸ add_le9 F (Y.aux36 J) (pointOf H k₀ g) hh le_rfl)
  have h1 : Le F h s G (mulDiv R G ^ 2) (Y.eqEq7 K) ((pointOf H k₀ g).eqEq7 K ⊞ (Y.aux36 J).eqEq7 K) :=
    ((mulDiv_pow_eqEq F h0 fn94 hG hh hR hd).aux189 (eqEq_existsImp_eqEq _ _) hc hG).aux189 (existsImp11 _ _) hc hG
  have h2 := (frobIter Y J hG).trans (h1.aux103 (Y.aux36 J) hc hG) zero_le_one
  rw [one_mul] at h2
  exact (hY.aux103 _).aux141 ((h2.aux189 (existsImp11 _ _) hc hG).aux189 (existsImp6 _ _ _) hc hG) hG

theorem eq9 (hY : (eq58 H K).ExistsImpEq Y) (hg : Y.ex F h h h ≤ (Y.aux36 J).ex F h h h + Real.exp (g / h))
    (hh : 0 < h) (hs : h ≤ s) (hR : 0 ≤ R) (hd : ∀ l, ‖H.d l‖ ≤ R) (hG : s + Real.pi * R ≤ G) (n : ℕ) :
    Real.exp (h * Real.log (n + 1) / G) * Real.exp (s * Real.log (Fintype.card K) / G) ≤ (mulDiv R G ^ 2) ^ (n + 1) *
      (Real.exp (h * Real.log (n + 1) / G) *
        ((Y.aux36 J).ex F h s G + Real.exp (g / G) * Real.exp ((s - h) * Real.log (Fintype.card K) / G)) +
        2 * ((Y.aux36 J).ex F h h G * Real.exp ((s - h) * Real.log (Fintype.card K) / G))) := by
  obtain ⟨k₀⟩ := ‹Nonempty K›
  have h6 : 0 < G := by nlinarith [Real.pi_pos]
  have hV := (H.halfPerimeter_fam_le_add hh.le hs hR hd).trans hG
  have key := (aux327 (s := s) k₀ hY hg h6 hh hR hd).iterate (sq_nonneg _) h6 (n + 1) ((Y.aux36 J).eqEq7 K)
  have hcard : (Fintype.card (Fin (n + 1)) : ℝ) = n + 1 := by simp
  have low : Real.exp (h * Real.log (n + 1) / G) * Real.exp (s * Real.log (Fintype.card K) / G) ≤
      (aux10 (Fin (n + 1)) (eq58 H K)).ex F h s G := by
    rw [aux_eq_exp_mul F _ h6 hh.le, hcard]
    exact mul_le_mul_of_nonneg_left (exp_mul_log_card F h6 (hh.le.trans hs)) (Real.exp_pos _).le
  have hD := eqEq_le_mul_exp (K := K) F (Y.aux36 J) h6 hs
  have hp := eqEq_le_mul_exp (K := K) F (pointOf H k₀ g) h6 hs
  rw [pointOf_eq_exp_div F k₀ g h6] at hp
  have hX := (le_add7 F (Y.aux36 J) ((pointOf H k₀ g).eqEq7 K) h6 hV).trans (add_le_add le_rfl hp)
  have hC := mul_le_mul_of_nonneg_left hX (Real.exp_pos (h * Real.log (n + 1) / G)).le
  rw [← hcard, ← aux_eq_exp_mul F _ h6 hh.le, hcard] at hC
  refine low.trans ((((aux311 _ _).le257 F h6).trans ((aux311 _ _).le257 F h6)).trans (key.trans ?_))
  refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg (sq_nonneg _) _)
  refine (le_add7 F _ _ h6 hV).trans ((add_le_add (le_add7 F _ _ h6 hV) le_rfl).trans ?_)
  linarith

end CoreLib.Networks.NS.Struct50
