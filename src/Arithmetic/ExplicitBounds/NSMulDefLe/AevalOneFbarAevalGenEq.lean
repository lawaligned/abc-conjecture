import Arithmetic.ExplicitBounds.NSMulDefLe.WeightVarTEqGtEq

open scoped BigOperators
noncomputable section
namespace ExplicitBounds2.NSMulDefLe
open CoreLib CoreLib.JetTheory.Jet MvPolynomial

variable {ι κ φ : Type} {s : ℕ} {p : ℕ} [Fact p.Prime]
  {n : ℕ} (k : ℕ) (τ : ι → ℝ) (ρ : κ → MvPolynomial ι ℤ)

private theorem aeval_eq_aeval_eq_gt {A B σ : Type*} [CommRing A] [CommRing B] (g : A →+* B)
    (x : σ → A) (P : MvPolynomial σ ℤ) : g (aeval x P) = aeval (g ∘ x) P :=
  comp_aeval_apply x g.toIntAlgHom P

private theorem sub_one_pow_add (m i : ℕ) :
    (-1 : ℤ) ^ (i + 1) * ((m + 1 + (i + 1) - 1).choose (i + 1) : ℤ) +
        (-1) ^ i * ((m + 1 + i - 1).choose i : ℤ) =
      (-1) ^ (i + 1) * ((m + (i + 1) - 1).choose (i + 1) : ℤ) := by
  rw [show m + 1 + (i + 1) - 1 = m + i + 1 by omega, show m + 1 + i - 1 = m + i by omega,
    show m + (i + 1) - 1 = m + i by omega, Nat.choose_succ_succ, pow_succ]
  push_cast
  ring

private theorem sum_mem_range_add_one_mul_pow {R : Type*} [CommRing R] (x : R) (d : ℕ)
    (hx : x ^ (d + 1) = 0) (a b : ℕ → ℤ) (h0 : a 0 = b 0) (h : ∀ i, a (i + 1) + a i = b (i + 1)) :
    (∑ i ∈ Finset.range (d + 1), (a i : R) * x ^ i) * (1 + x) =
      ∑ i ∈ Finset.range (d + 1), (b i : R) * x ^ i := by
  have e : (∑ i ∈ Finset.range (d + 1), (a i : R) * x ^ i) * x =
      ∑ i ∈ Finset.range d, (a i : R) * x ^ (i + 1) := by
    rw [Finset.sum_mul, Finset.sum_range_succ, mul_assoc, ← pow_succ, hx, mul_zero, add_zero]
    exact Finset.sum_congr rfl fun i _ => by rw [mul_assoc, ← pow_succ]
  rw [mul_add, mul_one, e, Finset.sum_range_succ' (fun i => (a i : R) * x ^ i),
    Finset.sum_range_succ' (fun i => (b i : R) * x ^ i), ← h0]
  simp only [← h, Int.cast_add, add_mul, Finset.sum_add_distrib]
  ring

private theorem pow_coeff_eq_zero {S : Type*} [CommRing S] [CharP S p] (x : WittVector p S)
    (hx : x.coeff 0 = 0) (m : ℕ) : ∀ j < m, (x ^ m).coeff j = 0 := by
  induction m with
  | zero => intro j hj; omega
  | succ m ih =>
    intro j hj
    have e : x = (⇑(WittVector.verschiebung (p := p) (R := S)))^[1] (x.shift 1) :=
      WittVector.eq_iterate_verschiebung fun i hi => by
        obtain rfl : i = 0 := by omega
        exact hx
    rw [pow_succ, WittVector.eq_iterate_verschiebung ih, e, WittVector.iterate_verschiebung_mul]
    exact WittVector.iterate_verschiebung_coeff_eq_zero _ hj

omit [Fact p.Prime] in
private theorem eqGt_eq_coeff_zero (K : Type) [CommRing K] :
    (eqGtZeroLtAnd (ι := ι) (φ := φ) (s := s) p K n).coeff 0 = 0 := by
  simp [eqGtZeroLtAnd]

private theorem truncate_sumMem_eq_fbar (hn : 0 < n) (m : ℕ) :
    WittVector.truncate n (sumMemRange8 (ι := ι) (φ := φ) (s := s) p (ModP.Fbar p) n m) *
      WittVector.truncate n (1 + eqGtZeroLtAnd (ι := ι) (φ := φ) (s := s) p (ModP.Fbar p) n) ^ m =
        1 := by
  obtain ⟨d, rfl⟩ : ∃ d, n = d + 1 := ⟨n - 1, by omega⟩
  set N := WittVector.truncate (d + 1)
    (eqGtZeroLtAnd (ι := ι) (φ := φ) (s := s) p (ModP.Fbar p) (d + 1)) with hN
  have h6 : N ^ (d + 1) = 0 := by
    rw [hN, ← map_pow]
    refine TruncatedWittVector.ext fun i => ?_
    rw [WittVector.coeff_truncate, pow_coeff_eq_zero _ (eqGt_eq_coeff_zero _) (d + 1) i i.isLt]
    simp
  have hB : ∀ m, WittVector.truncate (d + 1)
      (sumMemRange8 (ι := ι) (φ := φ) (s := s) p (ModP.Fbar p) (d + 1) m) =
      ∑ i ∈ Finset.range (d + 1),
        (((-1 : ℤ) ^ i * ((m + i - 1).choose i : ℤ) : ℤ) : TruncatedWittVector p (d + 1) _) *
          N ^ i := by
    intro m
    rw [sumMemRange8, map_sum]
    simp only [map_mul, map_intCast, map_pow, hN]
  rw [map_add, map_one, ← hN]
  induction m with
  | zero =>
    rw [hB, pow_zero, mul_one, Finset.sum_range_succ']
    simp
  | succ m ih =>
    rw [hB] at ih ⊢
    have step := sum_mem_range_add_one_mul_pow N d h6
      (fun i => (-1 : ℤ) ^ i * ((m + 1 + i - 1).choose i : ℤ))
      (fun i => (-1 : ℤ) ^ i * ((m + i - 1).choose i : ℤ)) (by simp) (sub_one_pow_add m)
    beta_reduce at step
    rw [pow_succ, mul_comm ((1 + N) ^ m), ← mul_assoc, step, ih]

private theorem aeval_eq_gt_inl {R : Type*} [CommRing R] (w : ι → ℕ)
    (U : MvPolynomial ι ℤ) (x : UnitFinAbbrev ι φ s → R) (b : ℕ → R)
    (hb : ∀ m, b m * x inrInlDef ^ m = 1) :
    aeval (fun l => x (Sum.inl l) * b (w l)) U =
      b (supEqGtWeightDef w U) * aeval x (sumMem (s := s) w (supEqGtWeightDef w U) U) := by
  classical
  have h1 : x inrInlDef * b 1 = 1 := by rw [mul_comm, ← pow_one (x inrInlDef), hb]
  have hu : IsUnit (x inrInlDef) := IsUnit.of_mul_eq_one _ h1
  conv_lhs => rw [U.as_sum]
  rw [sumMem, map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a ha => ?_
  have hle : Finsupp.weight w a ≤ supEqGtWeightDef w U :=
    Finset.le_sup (f := fun a => Finsupp.weight w a) ha
  have hL : (a.prod fun i e => b (w i) ^ e) * x inrInlDef ^ Finsupp.weight w a = 1 := by
    rw [Finsupp.weight_apply, Finsupp.sum]
    simp only [smul_eq_mul]
    rw [← Finset.prod_pow_eq_pow_sum, Finsupp.prod, ← Finset.prod_mul_distrib]
    exact Finset.prod_eq_one fun i _ => by rw [mul_comm (a i), pow_mul, ← mul_pow, hb, one_pow]
  have hR : b (supEqGtWeightDef w U) * x inrInlDef ^ (supEqGtWeightDef w U - Finsupp.weight w a) *
      x inrInlDef ^ Finsupp.weight w a = 1 := by
    rw [mul_assoc, ← pow_add, Nat.sub_add_cancel hle, hb]
  have key : (a.prod fun i e => b (w i) ^ e) =
      b (supEqGtWeightDef w U) * x inrInlDef ^ (supEqGtWeightDef w U - Finsupp.weight w a) :=
    (hu.pow _).mul_right_cancel (hL.trans hR.symm)
  rw [monomial_add_single, ← rename_monomial, map_mul, aeval_rename, map_pow, aeval_X,
    aeval_monomial, aeval_monomial]
  simp only [mul_pow, Function.comp_apply]
  rw [Finsupp.prod_mul, key]
  ring

private theorem aevalOne_eq_inrInl_eq (K : Type) [Field K] (hn : 0 < n) :
    aevalOne (ι := ι) (φ := φ) (s := s) K n hn (X (inrInlZeroDef n hn)) = 1 := by
  rw [aevalOne, aeval_X, ite_eq_left rfl]

private theorem aevalOne_eq (K : Type) [Field K] (hn : 0 < n)
    {v : VarT (fun _ : UnitFinAbbrev ι φ s => n)} (fn94 : v ≠ inrInlZeroDef n hn) :
    aevalOne K n hn (X v) = X v := by
  rw [aevalOne, aeval_X, ite_eq_right fn94]

private theorem map_aevalOne_fbar_toRingHom (hn : 0 < n) (l : UnitFinAbbrev ι φ s) :
    WittVector.map (aevalOne (ModP.Fbar p) n hn).toRingHom
      (genPt p (fun _ : UnitFinAbbrev ι φ s => n) (ModP.Fbar p) l) =
        absInrInl3 p (ModP.Fbar p) n l := by
  have h6 : ∀ {l : UnitFinAbbrev ι φ s} {m : ℕ} (h : m < n), l ≠ inrInlDef ∨ m ≠ 0 →
      (⟨(l, m), h⟩ : VarT (fun _ : UnitFinAbbrev ι φ s => n)) ≠ inrInlZeroDef n hn := by
    rintro l m h hl he
    simp only [inrInlZeroDef, Subtype.mk.injEq, Prod.mk.injEq] at he
    tauto
  have huni : ∀ l, l ≠ inrInlDef → WittVector.map (aevalOne (ModP.Fbar p) n hn).toRingHom
      (genPt p (fun _ : UnitFinAbbrev ι φ s => n) (ModP.Fbar p) l) =
        genPt p (fun _ : UnitFinAbbrev ι φ s => n) (ModP.Fbar p) l := by
    intro l hl
    refine WittVector.ext fun m => ?_
    rw [WittVector.map_coeff]
    dsimp only [genPt, WittVector.coeff_mk]
    by_cases hm : m < n
    · rw [dite_eq_left hm]
      exact aevalOne_eq _ hn (h6 hm (Or.inl hl))
    · rw [dite_eq_right hm]
      exact map_zero _
  rcases l with l | (_ | q)
  · exact huni _ Sum.inl_ne_inr
  · refine WittVector.ext fun m => ?_
    have hd : ∀ m,
        (1 : WittVector p (Alg (ModP.Fbar p) (fun _ : UnitFinAbbrev ι φ s => n))).coeff m = 0 ∨
        (eqGtZeroLtAnd (ι := ι) (φ := φ) (s := s) p (ModP.Fbar p) n).coeff m = 0 := by
      rintro (_ | m)
      · exact Or.inr (eqGt_eq_coeff_zero _)
      · exact Or.inl (by simp)
    rw [WittVector.map_coeff, show absInrInl3 p (ModP.Fbar p) n (Sum.inr (Sum.inl ())) =
      1 + eqGtZeroLtAnd p _ n from rfl, WittVector.coeff_add_of_disjoint (h := hd)]
    dsimp only [genPt, eqGtZeroLtAnd, WittVector.coeff_mk]
    rcases m with _ | m
    · rw [dite_eq_left hn, WittVector.one_coeff_zero, dite_eq_right (by omega), add_zero]
      exact aevalOne_eq_inrInl_eq _ hn
    · rw [WittVector.one_coeff_eq_of_pos p _ _ m.succ_pos, zero_add]
      by_cases hm : m + 1 < n
      · rw [dite_eq_left hm, dite_eq_left ⟨m.succ_pos, hm⟩]
        exact aevalOne_eq _ hn (h6 hm (Or.inr m.succ_ne_zero))
      · rw [dite_eq_right hm, dite_eq_right fun h => hm h.2]
        exact map_zero _
  · exact huni _ (by simp [inrInlDef])

theorem map_eq_fbar_toRingHom (i : κ) {j : ℕ} (hj : j < n) :
    (WittVector.map (fn173 (s := s) (φ := φ) p (ModP.Fbar p) n k τ).toRingHom
        (aevalGenPtEq p n ρ i)).coeff j =
      (sumMemRange8 p (ModP.Fbar p) n (supEqGtWeightDef (mulDefSupEq n k τ) (ρ i)) *
        aeval (absInrInl3 p (ModP.Fbar p) n)
          (sumMem (s := s) (mulDefSupEq n k τ) (supEqGtWeightDef (mulDefSupEq n k τ) (ρ i))
            (ρ i))).coeff j := by
  have hn : 0 < n := by omega
  suffices h : WittVector.truncate n (WittVector.map
      (fn173 (s := s) (φ := φ) p (ModP.Fbar p) n k τ).toRingHom
        (aevalGenPtEq p n ρ i)) =
      WittVector.truncate n
        (sumMemRange8 p (ModP.Fbar p) n (supEqGtWeightDef (mulDefSupEq n k τ) (ρ i)) *
          aeval (absInrInl3 p (ModP.Fbar p) n)
            (sumMem (s := s) (mulDefSupEq n k τ) (supEqGtWeightDef (mulDefSupEq n k τ) (ρ i))
              (ρ i))) by
    have hc := congrArg (·.coeff ⟨j, hj⟩) h
    rwa [WittVector.coeff_truncate, WittVector.coeff_truncate] at hc
  have hx : ∀ l : ι, WittVector.truncate n (WittVector.map
      (fn173 (s := s) (φ := φ) p (ModP.Fbar p) n k τ).toRingHom
        (genPt p (fun _ : ι => n) (ModP.Fbar p) l)) =
      WittVector.truncate n (absInrInl3 (s := s) (φ := φ) p (ModP.Fbar p) n (Sum.inl l)) *
        WittVector.truncate n (sumMemRange8 p (ModP.Fbar p) n (mulDefSupEq n k τ l)) := by
    intro l
    rw [← map_mul]
    refine TruncatedWittVector.ext fun m => ?_
    rw [WittVector.coeff_truncate, WittVector.coeff_truncate, WittVector.map_coeff]
    have hm : (genPt p (fun _ : ι => n) (ModP.Fbar p) l).coeff m = X ⟨(l, (m : ℕ)), m.isLt⟩ := by
      simp [genPt, m.isLt]
    rw [hm, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, fn173, ev]
    exact aeval_X _ _
  calc _ = aeval (fun l => WittVector.truncate n
          (absInrInl3 (s := s) (φ := φ) p (ModP.Fbar p) n (Sum.inl l)) *
          WittVector.truncate n (sumMemRange8 p (ModP.Fbar p) n (mulDefSupEq n k τ l)))
          (ρ i) := by
        rw [aevalGenPtEq, aeval_eq_aeval_eq_gt, aeval_eq_aeval_eq_gt]
        exact congrArg (fun x => aeval x (ρ i)) (funext hx)
    _ = _ := by
        refine (aeval_eq_gt_inl (mulDefSupEq n k τ) (ρ i)
          (⇑(WittVector.truncate n) ∘ absInrInl3 p (ModP.Fbar p) n)
          (fun m => WittVector.truncate n (sumMemRange8 p (ModP.Fbar p) n m))
          (fun m => truncate_sumMem_eq_fbar hn m)).trans ?_
        rw [map_mul, aeval_eq_aeval_eq_gt]

theorem aevalOne_fbar_aevalGen_eq (hn : 0 < n) (u : ℕ → φ → MvPolynomial ι ℤ) (i : κ)
    {j : ℕ} (hj : j < n) :
    aevalOne (ModP.Fbar p) n hn ((aevalGenPtEqGtFbar (s := s) p n k τ ρ u (Sum.inl i)).coeff j) =
      (aeval (absInrInl3 p (ModP.Fbar p) n)
        (sumMem (s := s) (mulDefSupEq n k τ) (supEqGtWeightDef (mulDefSupEq n k τ) (ρ i))
          (ρ i))).coeff j := by
  rw [aevalGenPtEqGtFbar, absInlEqGtSumMem]
  refine (WittVector.map_coeff (aevalOne (ModP.Fbar p) n hn).toRingHom _ j).symm.trans ?_
  have h : ⇑(WittVector.map (aevalOne (ModP.Fbar p) n hn).toRingHom) ∘
      genPt p (fun _ : UnitFinAbbrev ι φ s => n) (ModP.Fbar p) = absInrInl3 p (ModP.Fbar p) n :=
    funext (map_aevalOne_fbar_toRingHom hn)
  rw [aeval_eq_aeval_eq_gt, h]

end ExplicitBounds2.NSMulDefLe
