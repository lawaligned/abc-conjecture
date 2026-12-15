import Arithmetic.ExplicitBounds.SubspaceTheorem.MapInvCoeffZeroNe

noncomputable section
namespace ExplicitBounds2.SubspaceTheorem2.NSLeCoeffEq
open Arithmetic2 Arithmetic2.Roth2 Arithmetic2.Roth2.Subspace2
open CoreLib CoreLib.JetTheory.Jet MvPolynomial Arithmetic2 NSAevalZeroOne

private theorem aux171 (h6 : FactPrimeFieldCharPFin) {N q : ℕ} (d t : ℕ) (hN : 2 ≤ N) (p : ℕ)
    [Fact p.Prime] (K : Type) [Field K]
    [CharP K p] (fn221 : Fin q → Matrix (Fin N) (Fin N) (WittVector p K)) :
    ∃ (P₀ : Alg K fun _ : Fin N => mulAddPowMul N q t + 1) (γ : ℝ), P₀ ≠ 0 ∧ P₀ ∈ wtEq p _ K 1 γ ∧ γ ≤
        mulKappa9Add N q d t ∧ ∀ f i,
      ev K _ (sumMapRingHomAlgFin p K (mulAddPowMul N q t) N (fn221 f)) P₀ ∈ wtGE p _ K (indWt {i})
          ((kappa9 N q t + 1) * mulMulAddAdd N q d t) := by
  have h8 : (0 : ℝ) ≤ mulMulAddAdd N q d t := Nat.cast_nonneg _
  have hm0 : (0 : ℝ) ≤ mulAddPowMul N q t := Nat.cast_nonneg _
  have hr0 : (0 : ℝ) ≤ mulAddOne8 N q t := Nat.cast_nonneg _
  have h9 : (4 * mulAddPowMul N q t + 4) * (mulAddPowMul N q t + 1) * (mulAddOne8 N q t + 1) ≤ mulMulAddAdd N q d t := by
    unfold mulMulAddAdd; omega
  have hTm : ((4 * mulAddPowMul N q t + 4) * (mulAddPowMul N q t + 1) * (mulAddOne8 N q t + 1) : ℝ) ≤ mulMulAddAdd N q d t := by
    exact_mod_cast h9
  have hb : 8 * (q + 1) * N ≤ 2 ^ kappa6 N q := (Nat.lt_pow_succ_log_self (by norm_num) _).le
  have hX : 16 ≤ mulAddOneDefEq N t := by unfold mulAddOneDefEq; nlinarith
  have hm : mulAddPowMul N q t + 1 = mulAddOneDefEq N t ^ 2 * (2 * kappa6 N q) :=
    Nat.sub_add_cancel (Nat.mul_pos (pow_pos (by omega) 2) (by unfold kappa6; omega))
  have h10 : (16 : ℝ) ≤ mulAddOneDefEq N t := by exact_mod_cast hX
  have hx : (0 : ℝ) < 1 - 1 / mulAddOneDefEq N t := sub_pos.2 ((div_lt_one (by linarith)).2 (by linarith))
  have h11 : (0 : ℝ) ≤ kappa9 N q t := Nat.cast_nonneg _
  obtain ⟨θ, hθ⟩ : ∃ θ : ℝ, (mulAddPowMul N q t + 1) * (1 - 1 / mulAddOneDefEq N t) * θ =
      (kappa9 N q t + 1) * mulMulAddAdd N q d t :=
    ⟨_, mul_div_cancel₀ _ (by positivity)⟩
  have h14 : 8 * (N : ℝ) ≤ θ := by
    have h₁ : (N : ℝ) * 2 ≤ mulAddOne8 N q t := by
      have : 48 * N ≤ mulAddOne8 N q t := (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)).trans
          (Nat.le_mul_of_pos_right _ t.succ_pos)
      exact_mod_cast (by omega : N * 2 ≤ mulAddOne8 N q t)
    refine le_of_mul_le_mul_left ?_ (show 0 <
        (mulAddPowMul N q t + 1 : ℝ) * (1 - 1 / mulAddOneDefEq N t) by positivity)
    calc _ ≤ (mulAddPowMul N q t + 1 : ℝ) * 1 * ((4 * mulAddPowMul N q t + 4) * (mulAddOne8 N q t + 1)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left (sub_le_self _ (by positivity)) (by positivity))
            (by nlinarith only [h₁, hm0, hr0]) (by positivity) (by positivity)
      _ ≤ _ := by rw [hθ]; linarith only [mul_nonneg h11 h8, hTm]
  obtain ⟨P₀, γ, h₀, h₁, h₂, h₃⟩ := h6 p K N q (kappa6 N q) (mulAddOneDefEq N t) (mulAddPowMul N q t) θ fn221
      (by omega) hb hX hm h14
  refine ⟨P₀, γ, h₀, h₁, h₂.trans (le_of_mul_le_mul_left ?_ hx), hθ ▸ h₃⟩
  have hs : 8 ≤ kappa8 N q := by unfold kappa8 kappa7; omega
  have key : (kappa9 N q t + 1) * (mulAddOneDefEq N t + 2) + (kappa9 N q t + kappa8 N q) ≤
      (kappa9 N q t + kappa8 N q) * mulAddOneDefEq N t := by
    have y2 : 2 ≤ N * (t + 1) := hN.trans (Nat.le_mul_of_pos_right _ t.succ_pos)
    rw [kappa9, mulAddOneDefEq, mul_assoc 64, mul_right_comm _ (kappa8 N q), mul_assoc 16]
    generalize N * (t + 1) = y at y2
    nlinarith only [Nat.mul_le_mul_left y hs, Nat.mul_le_mul_right (kappa8 N q) y2, hs]
  have h15 : ((kappa9 N q t : ℝ) + 1) * (1 + 2 / mulAddOneDefEq N t) ≤
      (1 - 1 / mulAddOneDefEq N t) * (kappa9 N q t + kappa8 N q) := by
    have : ((kappa9 N q t : ℝ) + 1) * (mulAddOneDefEq N t + 2) + (kappa9 N q t + kappa8 N q) ≤
        (kappa9 N q t + kappa8 N q) * mulAddOneDefEq N t := by
      exact_mod_cast key
    refine le_of_mul_le_mul_right ?_ (show (0 : ℝ) < mulAddOneDefEq N t by linarith)
    field_simp
    linarith
  calc _ = N * (1 + 2 / mulAddOneDefEq N t) * ((mulAddPowMul N q t + 1) * (1 - 1 / mulAddOneDefEq N t) * θ) := by ring
    _ = N * mulMulAddAdd N q d t * ((kappa9 N q t + 1) * (1 + 2 / mulAddOneDefEq N t)) := by rw [hθ]; ring
    _ ≤ N * mulMulAddAdd N q d t * ((1 - 1 / mulAddOneDefEq N t) * (kappa9 N q t + kappa8 N q)) :=
        mul_le_mul_of_nonneg_left h15 (by positivity)
    _ = _ := by simp only [mulKappa9Add]; push_cast; ring

theorem factPrime144 : FactPrimeImpFactPrime4 := by
  intro h6 fn282 h10 x2 x3 h11 hDiv
  intro N q d t u hN hd p _ hp R _ σ B arg47 M M₀ x4 j₁ j₂ x5 hj hM x6 x7 c h' hc hh'
  classical
  obtain ⟨n1, h14, zeroDefGe, h15, x8, x9, x10⟩ := mul_le_and_mul2 (N := N) (q := q) (d := d) (t := t)
      (u := u) hN hd
  have h8 : (0 : ℝ) ≤ mulMulAddAdd N q d t := Nat.cast_nonneg _
  have h9 : (4 * mulAddPowMul N q t + 4) * (mulAddPowMul N q t + 1) * (mulAddOne8 N q t + 1) ≤ mulMulAddAdd N q d t := by
    unfold mulMulAddAdd; omega
  have h16 : (4 * mulAddPowMul N q t + 4 : ℝ) ≤ mulMulAddAdd N q d t := by
    have h1 : 4 * mulAddPowMul N q t + 4 ≤ (4 * mulAddPowMul N q t + 4) * ((mulAddPowMul N q t + 1) * (mulAddOne8 N q t + 1)) :=
      Nat.le_mul_of_pos_right _ (by positivity)
    rw [← mul_assoc] at h1
    exact_mod_cast h1.trans h9
  choose P0 γ x11 x12 hds x13 using fun i : Fin d =>
    aux171 h6 d t hN p (ModP.Fbar p) (mapInvDefFactPrime p N q d σ B i)
  have h17 : ∀ I : Mon fun _ : Fin N => mulAddPowMul N q t + 1, 0 ≤ wdeg p 1 I :=
    fun I => zero_le36 (fun _ => zero_le_one) I
  have hframe : ∀ i f (I : Mon fun _ : Fin N => mulAddPowMul N q t + 1), wdeg p 1 I ≤
      4 * (mulAddPowMul N q t : ℝ) + 3 → ∀ j,
      ev (ModP.Fbar p) (fun _ : Fin N => mulAddPowMul N q t + 1)
          (sumMapRingHomAlgFin p (ModP.Fbar p) (mulAddPowMul N q t) N (mapInvDefFactPrime p N q d σ B i f))
          (D p (ModP.Fbar p) I (P0 i)) ∈ wtGE p (fun _ : Fin N => mulAddPowMul N q t + 1) (ModP.Fbar p)
              (indWt {j})
        (kappa9 N q t * mulMulAddAdd N q d t + 1) := by
    intro i f I hI j
    exact mem_wtGE (h10 p (ModP.Fbar p) N _ _ (P0 i) _ _ (mapInv_coeff_zero_ne σ B i f (x7 i f))
        (x13 i f) I hI j) (by linarith)
  have h18 : ∀ i (I : Mon fun _ : Fin N => mulAddPowMul N q t + 1)
      (a : Fin (N - 1) → WittVector p (ModP.Fbar p)),
      wdeg p 1 I ≤ 4 * (mulAddPowMul N q t : ℝ) + 3 →
      (∃ R' : Alg (ModP.Fbar p) fun _ : FinSubOneFinSub N q d × Fin d => mulAddPowMul N q t + 1,
          R' ∈ wtLE p _ _ 1 (mulMulMulAdd N q d t) ∧
        R' ∈ wtLE p _ _ (fun x => absInlEq12 N q d t c h' x.1) (absZeroEq24 N q d t u h' 0 / d) ∧
        inclOfFbarPow p N q d t (mulAddPowMul N q t + 1) i a (D p (ModP.Fbar p) I (P0 i)) - R' ∈ relSpan p
            (ModP.Fbar p) (mulAddPowMul N q t + 1) (addMulAddAddMulAddAdd N q d t u)
          (eval₂MapCompEqGt p N q d t σ B arg47 M M₀ x4 j₁ j₂ (mulAddPowMul N q t + 1)) * wtLE p _ _ 1 (mulMulMulAdd N q d t)) ∧
      inclOfFbarPow p N q d t (mulAddPowMul N q t + 1) i a (D p (ModP.Fbar p) I (P0 i)) ∈
        (Submodule.span (ModP.Fbar p) {inclOf p _ (ModP.Fbar p) (X (FinSubOneFinSub.eq12, i)) ^ mulMulAddAdd N q d t} ⊔
            relSpan p (ModP.Fbar p) (mulAddPowMul N q t + 1) (addMulAddAddMulAddAdd N q d t u)
          (eval₂MapCompEqGt p N q d t σ B arg47 M M₀ x4 j₁ j₂ (mulAddPowMul N q t + 1))) * wtLE p _ _ 1 (mulMulMulAdd N q d t) ∧
      inclOfFbarPow p N q d t (mulAddPowMul N q t + 1) i a (D p (ModP.Fbar p) I (P0 i)) ∈
        wtLE p (fun _ : FinSubOneFinSub N q d × Fin d => mulAddPowMul N q t + 1) (ModP.Fbar p) 1
                (mulMulAddAdd N q d t + (mulKappa9Add N q d t : ℝ)) := by
    intro i I a hI
    have x14 := mem_wtEq_dep_sub I (x12 i)
    have hγ' : γ i - wdeg p 1 I ≤ mulKappa9Add N q d t := by linarith [hds i, h17 I]
    exact ⟨h11 N q d t u hN hd p hp R σ B arg47 M M₀ x4 j₁ j₂ x7 c h' hc hh' i a _ _ x14 hγ'
        (fun f j => mem_wtGE (hframe i f I hI j) (le_add_of_nonneg_right zero_le_one)),
      hDiv fn282 h10 N q d t u hN hd p hp R σ B arg47 M M₀ x4 j₁ j₂ hM x7 i a _ _ x14 hγ'
        (fun f j => hframe i f I hI j),
      mem_wtLE_dep7 (inclOf_mulAdd_add_one i a x14) (by linarith [h17 I])⟩
  choose R' hR1 x15 x16 using fun i I a hI => (h18 i I a hI).1
  have h19 : (d : ℝ) * mulMulMulAdd N q d t ≤ addMulAddAddMulAddAdd N q d t u := by exact_mod_cast n1
  have h20 : (d : ℝ) * (mulMulAddAdd N q d t + mulMulMulAdd N q d t) ≤ addMulAddAddMulAddAdd N q d t u := by exact_mod_cast h14
  have h22 : ∀ ch : Fin d → (Mon (fun _ : Fin N => mulAddPowMul N q t + 1) ×
      (Fin (N - 1) → WittVector p (ModP.Fbar p))),
      (∀ i, wdeg p 1 (ch i).1 ≤ 4 * (mulAddPowMul N q t : ℝ) + 3) →
      ∏ i, inclOfFbarPow p N q d t (mulAddPowMul N q t + 1) i (ch i).2 (D p (ModP.Fbar p) (ch i).1 (P0 i)) ∈
        (nullEqFin4 p N q d σ (mulAddPowMul N q t + 1) (addMulAddAddMulAddAdd N q d t u) (fieldKappaMulMulAdd N q d t R B arg47 M M₀ x4 j₁ j₂)
          (absInlEq12 N q d t c h') (absZeroEq24 N q d t u h') (absZeroEq13 N q d t u) 1 ⊔ relSpan p (ModP.Fbar p)
              (mulAddPowMul N q t + 1) (addMulAddAddMulAddAdd N q d t u)
          (eval₂MapCompEqGt p N q d t σ B arg47 M M₀ x4 j₁ j₂ (mulAddPowMul N q t + 1))) * wtLE p
          (fun _ : FinSubOneFinSub N q d × Fin d => mulAddPowMul N q t + 1) (ModP.Fbar p) 1
              (d * (mulMulAddAdd N q d t + (mulKappa9Add N q d t : ℝ) + mulMulMulAdd N q d t)) := by
    intro ch hch
    exact prod_mem_nullEq_add_one hd σ B arg47 M M₀ x4 j₁ j₂ c h' (Nat.cast_nonneg _) h19 h20 _
      (fun i => R' i (ch i).1 (ch i).2 (hch i)) (fun i => hR1 _ _ _ _) (fun i => x15 _ _ _ _)
      (fun i => x16 _ _ _ _) (fun i => (h18 i _ _ (hch i)).2.1)
          (fun i => (h18 i _ _ (hch i)).2.2)
  have hinj : ∀ i : Fin d,
      Function.Injective (fun x : Fin (N - 1) × Fin N => ((FinSubOneFinSub.y x.1 x.2 : FinSubOneFinSub N q d), i)) := by
    intro i x y hxy
    have h1 := congrArg Prod.fst hxy
    simp only [FinSubOneFinSub.y, Sum.inl.injEq, Prod.mk.injEq] at h1
    exact Prod.ext h1.1 h1.2
  obtain ⟨h, hG, x17⟩ := mvPolynomial_fin_mem_and_of_exists_fin (p := p)
      (dep := (fun _ : FinSubOneFinSub N q d × Fin d => mulAddPowMul N q t + 1)) (K := (ModP.Fbar p))
          (nullEqFin4 p N q d σ (mulAddPowMul N q t + 1) (addMulAddAddMulAddAdd N q d t u) (fieldKappaMulMulAdd N q d t R B arg47 M M₀ x4 j₁ j₂)
          (absInlEq12 N q d t c h') (absZeroEq24 N q d t u h') (absZeroEq13 N q d t u) 1 ⊔ relSpan p (ModP.Fbar p)
              (mulAddPowMul N q t + 1) (addMulAddAddMulAddAdd N q d t u)
          (eval₂MapCompEqGt p N q d t σ B arg47 M M₀ x4 j₁ j₂ (mulAddPowMul N q t + 1)))
    (fun ch : Mon (fun _ : Fin N => mulAddPowMul N q t + 1) × (Fin (N - 1) → WittVector p (ModP.Fbar p)) =>
      wdeg p 1 ch.1 ≤ 4 * (mulAddPowMul N q t : ℝ) + 3)
    (fun i => inclOf p (fun _ : FinSubOneFinSub N q d × Fin d => mulAddPowMul N q t + 1) (ModP.Fbar p)
        (X (FinSubOneFinSub.fn235, i)) ^ mulMulAddAdd N q d t)
    (fun i ch => ev (ModP.Fbar p) (fun _ : Fin N => mulAddPowMul N q t + 1)
        (sumMapFbar p N q d (mulAddPowMul N q t + 1) i ch.2)
      (D p (ModP.Fbar p) ch.1 (P0 i)))
    (fun _ => {h | h ≠ 0 ∧ ∃ δ, h.IsHomogeneous δ ∧ δ ≤ addMulMulAddDef N q d t})
    (fun i h => inclOf p (fun _ : FinSubOneFinSub N q d × Fin d => mulAddPowMul N q t + 1) (ModP.Fbar p)
        (aeval ![subOnePow2 (ModP.Fbar p) (fun b j' => ((FinSubOneFinSub.y b j' : FinSubOneFinSub N q d), i)) j₁,
            subOnePow2 (ModP.Fbar p) (fun b j' => ((FinSubOneFinSub.y b j' : FinSubOneFinSub N q d), i)) j₂] h))
    (δ₀ := d * (mulMulAddAdd N q d t + (mulKappa9Add N q d t : ℝ) + mulMulMulAdd N q d t))
        (b := mulAddOneMulAdd N (mulAddPowMul N q t) (mulKappa9Add N q d t))
    (fun ch hch => h22 ch hch)
        ⟨(0, 0), by
            simp only [wdeg, Finsupp.support_zero, Finset.sum_empty, Finsupp.sum_zero_index,
                map_zero]; positivity⟩
    (fun i x18 hNN => by
      obtain ⟨hb, h24, h25, h26, x19, x20⟩ :=
          x2 p (ModP.Fbar p) (FinSubOneFinSub N q d × Fin d) N (mulAddPowMul N q t)
        (mulKappa9Add N q d t) (fun b j => ((FinSubOneFinSub.y b j : FinSubOneFinSub N q d), i)) hN (hinj i)
        (lt_of_le_of_lt x8 hp) (P0 i) (γ i) (x11 i) (x12 i) (hds i) x18
        (fun a I hI => hNN (I, a) hI) j₁ j₂ hj
      exact ⟨hb, ⟨h25, h24, h26, x19⟩, x20⟩)
  choose δ x21 x22 using fun i => (hG i).2
  refine ⟨fun i => aevalZeroOneSubMul (x4 : (ModP.Fbar p)) (h i), δ,
    fun i => ⟨aevalZero_ne_zero _ (hG i).1, aevalZero_isHomogeneous _ (x21 i), x22 i⟩, ?_⟩
  have key := inclOf_mul_inclOf_eq_gt_aevalZero_fbar hN σ B arg47 M M₀ x4 j₁ j₂ c h' x3 x10 h δ x21 x22 x17
  refine mem_mul_wtLE_dep4 _ key ?_
  have hn3 : ((d * (mulMulAddAdd N q d t + mulKappa9Add N q d t + mulMulMulAdd N q d t) + d * mulAddOneMulAdd N (mulAddPowMul N q t)
      (mulKappa9Add N q d t) +
      d * addMulMulAddDef N q d t : ℕ) : ℝ) ≤ divDefEq N q d t u := by exact_mod_cast zeroDefGe
  have h27 : ((d * ((N + 1) * addMulMulAddDef N q d t) + d * (mulMulAddAdd N q d t + addMulMulAddDef N q d t) : ℕ) : ℝ) ≤
      divDefEq N q d t u := by
    exact_mod_cast h15
  push_cast at hn3 h27
  exact max_le (by linarith) (by linarith)

end ExplicitBounds2.SubspaceTheorem2.NSLeCoeffEq
