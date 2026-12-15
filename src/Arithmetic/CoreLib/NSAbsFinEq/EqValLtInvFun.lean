module

public import Arithmetic.CoreLib.NSAbsFinEq.CoordIdxDefEqGt

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section

namespace CoreLib.NSAbsFinEq.NSAux18
open ModP

section IsUniform
variable {Γ Δ : Type} [Fintype Γ] [Fintype Δ]
theorem isUniform17 {E : Omega → Γ} (h : IsUniform E) (e : Γ ≃ Δ) : IsUniform fun ω => e (E ω) := h.comp (cardDiv e)
theorem isUniform15 {E : Omega → Γ} (h : IsUniform E) : IsUniform fun ω (_ : Unit) => E ω :=
  isUniform17 h (Equiv.funUnique Unit Γ).symm
theorem isUniform_eq_gt5 {E : Fin 2 → Omega → Γ} : (IsUniform fun ω α => E α ω) ↔ IsUniform (paired (E 0) (E 1)) := by
  refine ⟨fun h => isUniform17 h (finTwoArrowEquiv Γ), fun h => ?_⟩
  convert isUniform17 h (finTwoArrowEquiv Γ).symm using 1
  funext ω α
  fin_cases α <;> rfl
theorem isUniform_paired_eq_gt_add2 [AddCommGroup Γ] {A B : Omega → Γ} (h : IsUniform (paired A B)) : IsUniform (paired (fun ω => A ω + B ω) B) := by
  obtain ⟨hA, hB, hi⟩ := isUniform_paired_iff_isUniform.1 h
  obtain ⟨h₁, h₂⟩ := hi.eq_gt hA fun b => Equiv.addRight b
  exact isUniform_paired_iff_isUniform.2 ⟨h₁, hB, h₂⟩
theorem prOf_eq_gt_mem {E : Omega → Γ} (h : IsUniform E) (A : Finset Γ) :
    prOf (fun ω => E ω ∈ A) ≤ A.card / Fintype.card Γ := by
  have e : {ω | E ω ∈ A} = ⋃ c ∈ A, {ω | E ω = c} := by ext ω; simp
  have one : ∀ c, eqGt12.real {ω | E ω = c} = 1 / Fintype.card Γ := h.2
  rw [prOf, e]
  refine (measureReal_biUnion_finset_le _ _).trans_eq ?_
  simp [one, div_eq_mul_inv]
theorem le_log_card3 [AddCommGroup Γ] {Z : Omega → Γ} (h : Loc Z) : H Z ≤ Real.log (Fintype.card Γ) := by
  obtain ⟨E, hE, hi⟩ := isUniform_and_indep_of_exists_omega Γ h
  have hS : IsUniform fun ω => E ω + Z ω := (hi.eq_gt hE fun z => Equiv.addRight z).1
  have h₁ : H (paired E Z) ≤ H (paired E fun ω => E ω + Z ω) := le199 (hE.1.paired hS.1) fun ω ω' e => by
    obtain ⟨e₁, e₂⟩ := Prod.mk.inj e
    exact Prod.ext e₁ (add_left_cancel (e₂.trans (congrArg (· + Z ω') e₁.symm)))
  have h₂ := le_add10 hE.1 hS.1
  rw [hi.H, hE.H] at h₁
  rw [hE.H, hS.H] at h₂
  linarith
end IsUniform

theorem zero_le_prOf2 (A : Omega → Prop) : 0 ≤ prOf A := measureReal_nonneg
theorem prOf_le_prOf {A A' : Omega → Prop} (h : ∀ ω, A ω → A' ω) : prOf A ≤ prOf A' := measureReal_mono h

theorem sub_eq_gt_mod {S : Omega → ℕ} (h : Loc S) {q : ℕ} (hS : ∀ ω, S ω < 2 * q) :
    H S - H (fun ω => S ω % q) ≤ Real.log 2 := by
  have h6 : Loc fun ω => S ω % q := h.comp (· % q)
  have loc_eq_gt2 : Loc fun ω => ((S ω / q : ℕ) : ZMod 2) := h.comp fun s => ((s / q : ℕ) : ZMod 2)
  have h₁ : H S ≤ H (paired (fun ω => S ω % q) fun ω => ((S ω / q : ℕ) : ZMod 2)) :=
    le199 (h6.paired loc_eq_gt2) fun ω ω' e => by
      obtain ⟨e₁, e₂⟩ := Prod.mk.inj e
      have small : ∀ ω, S ω / q % 2 = S ω / q := fun ω =>
        Nat.mod_eq_of_lt (Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact hS ω))
      rw [ZMod.natCast_eq_natCast_iff', small, small] at e₂
      rw [← Nat.div_add_mod (S ω) q, ← Nat.div_add_mod (S ω') q, e₂, show S ω % q = S ω' % q from e₁]
  have h₂ := le_add10 h6 loc_eq_gt2
  have h₃ := le_log_card3 loc_eq_gt2
  rw [ZMod.card, Nat.cast_ofNat] at h₃
  linarith

theorem le_mul6 {π ε a b : ℝ} (h0 : 0 ≤ π) (h : π ≤ ε) (hε : ε ≤ 1 / 2) (ha : 0 ≤ a) (hab : a ≤ b) :
    Real.binEntropy π + π * a ≤ Real.binEntropy ε + ε * b :=
  add_le_add (Real.binEntropy_strictMonoOn.monotoneOn ⟨h0, by linarith⟩ ⟨h0.trans h, by linarith⟩ h)
    (mul_le_mul h hab ha (h0.trans h))

theorem coordIdx_lt {q : ℕ} (hq : 2 ≤ q) (l : ℕ) (ω : Omega) : coordIdxDefEqGt q l ω < q :=
  (ω (coordIdx q l)).2.trans_eq (Nat.sub_add_cancel hq)
def eqVal_ltInvFun (N : ℕ) [NeZero N] : ZMod N ≃ Fin N where
  toFun x := ⟨x.val, x.val_lt⟩
  invFun y := (y : ℕ)
  left_inv x := ZMod.natCast_zmod_val x
  right_inv y := Fin.ext (ZMod.val_cast_of_lt y.2)
def fn176 {q : ℕ} (hq : 2 ≤ q) (l : ℕ) (ω : Omega) : Fin q := ⟨coordIdxDefEqGt q l ω, coordIdx_lt hq l ω⟩
theorem isUniform_paired2 {q l₁ l₂ : ℕ} (hq : 2 ≤ q) (hl : l₁ ≠ l₂) : IsUniform (paired (fn176 hq l₁) (fn176 hq l₂)) := by
  have : NeZero q := ⟨by omega⟩
  have inj : Function.Injective ![l₁, l₂] := by
    intro a b e
    fin_cases a <;> fin_cases b <;> simp_all [eq_comm]
  have he : ∀ l ω, eqVal_ltInvFun q (coordOf q l ω) = fn176 hq l ω := fun l ω => Fin.ext (ZMod.val_cast_of_lt (coordIdx_lt hq l ω))
  have := isUniform17 (isUniform_eq_gt5.1 (isUniform_eq_gt_coordOf2 hq ⟨_, inj⟩)) ((eqVal_ltInvFun q).prodCongr (eqVal_ltInvFun q))
  simpa [he] using this

def eqOneLt {M q : ℕ} (h : M ≤ q) : Fin q × Fin M ≃ Fin M × Fin q where
  toFun x := if hx : x.1 < M then (⟨x.1, hx⟩, x.2.castLE h) else (x.2, x.1)
  invFun y := if hy : y.2 < M then (y.1.castLE h, ⟨y.2, hy⟩) else (y.2, y.1)
  left_inv x := by by_cases hx : (x.1 : ℕ) < M <;> simp [hx]
  right_inv y := by by_cases hy : (y.2 : ℕ) < M <;> simp [hy]

theorem aux448 {Γ Δ : Type} [Fintype Δ] {M q : ℕ} (hM : 0 < M) (h : M ≤ q) {E : Omega → Γ} {X : Omega → Fin q}
    {Z : Omega → Δ} (hu : IsUniform (paired X Z)) (hi : Indep E (paired X Z)) :
    ∃ Y : Omega → Fin M, IsUniform (paired Y Z) ∧ Indep E (paired Y Z) ∧ prOf (fun ω => (X ω : ℕ) ≠ Y ω) ≤ (q - M : ℕ) / q := by
  have : Nonempty (Fin M) := ⟨⟨0, hM⟩⟩
  obtain ⟨U, hU, x2⟩ := isUniform_and_indep_of_exists_omega (Fin M) (hi.1.paired hu.1)
  have h₁ : IsUniform (paired U (paired X Z)) :=
    isUniform_paired_iff_isUniform.2 ⟨hU, hu, x2.mono (fun _ _ e => e) fun _ _ e => congrArg Prod.snd e⟩
  let e : Fin M × Fin q × Δ ≃ (Fin M × Δ) × Fin q :=
    (Equiv.prodAssoc _ _ _).symm.trans (((Equiv.prodComm _ _).trans (eqOneLt h)).prodCongr (Equiv.refl Δ)) |>.trans
      ((Equiv.prodAssoc _ _ _).trans (((Equiv.refl _).prodCongr (Equiv.prodComm _ _)).trans
        (Equiv.prodAssoc _ _ _).symm))
  refine ⟨fun ω => (eqOneLt h (X ω, U ω)).1, ?_, ?_, ?_⟩
  · exact (isUniform_paired_iff_isUniform (E' := fun ω => (eqOneLt h (X ω, U ω)).2).1 (isUniform17 h₁ e)).1
  · refine (x2.eq520 hi).2.mono (fun _ _ e => e) fun ω ω' e => ?_
    simp only [paired, Prod.mk.injEq] at e ⊢
    exact ⟨by rw [e.1, e.2.1], e.2.2⟩
  · have hX := (isUniform_paired_iff_isUniform.1 hu).1
    refine (prOf_le_prOf fun ω hω => ?_).trans ((prOf_eq_gt_mem hX (Finset.univ.filter fun x => M ≤ (x : ℕ))).trans ?_)
    · rw [Finset.mem_filter_univ]
      by_contra hx
      exact hω (by simp [eqOneLt, not_le.1 hx])
    · rw [Fintype.card_fin, ← Nat.card_Ico]
      gcongr
      exact Finset.card_le_card_of_injOn Fin.val (fun x hx => by simpa using hx) Fin.val_injective.injOn

theorem of_exists_omega {Γ : Type} {N q l₁ l₂ : ℕ} [NeZero N] (hq : 2 ≤ q) (hl : l₁ ≠ l₂) (hN : N ≤ q) {E : Omega → Γ}
    (hi : Indep E (paired (coordIdxDefEqGt q l₁) (coordIdxDefEqGt q l₂))) : ∃ Y : Omega → ℕ, (∀ ω, Y ω < q) ∧ IsUniform (fun ω => (Y ω : ZMod N)) ∧
      Indep (fun ω => (Y ω : ZMod N)) (paired (fun ω => Y ω / N) (coordIdxDefEqGt q l₂)) ∧ Indep E (paired Y (coordIdxDefEqGt q l₂)) ∧
      prOf (fun ω => coordIdxDefEqGt q l₁ ω ≠ Y ω) ≤ N / q := by
  have x2 := NeZero.pos N
  obtain ⟨Y, hu, hY, imp2⟩ := aux448 (M := q / N * N) (Nat.mul_pos (Nat.div_pos hN x2) x2)
    (Nat.div_mul_le_self q N) (isUniform_paired2 hq hl) (hi.mono (fun _ _ e => e) fun ω ω' e => by
      simp only [paired, Prod.mk.injEq, fn176, Fin.mk.injEq] at e ⊢
      exact e)
  let e : Fin (q / N * N) × Fin q ≃ ZMod N × Fin (q / N) × Fin q :=
    ((finProdFinEquiv.symm.trans ((Equiv.prodComm _ _).trans
      ((eqVal_ltInvFun N).symm.prodCongr (Equiv.refl _)))).prodCongr (Equiv.refl _)).trans (Equiv.prodAssoc _ _ _)
  have res : ∀ ω, (eqVal_ltInvFun N).symm (Y ω).modNat = ((Y ω : ℕ) : ZMod N) := fun ω => ZMod.natCast_mod _ N
  obtain ⟨h₁, -, h₂⟩ := (isUniform_paired_iff_isUniform (E := fun ω => (eqVal_ltInvFun N).symm (Y ω).modNat)
    (E' := paired (fun ω => (Y ω).divNat) (fn176 hq l₂))).1 (isUniform17 hu e)
  simp only [res] at h₁ h₂
  refine ⟨fun ω => Y ω, fun ω => (Y ω).2.trans_le (Nat.div_mul_le_self q N), h₁,
    h₂.mono (fun _ _ e => e) fun ω ω' e => ?_, hY.mono (fun _ _ e => e) fun ω ω' e => ?_, imp2.trans ?_⟩
  · simpa only [paired, Prod.mk.injEq, fn176, Fin.ext_iff, Fin.coe_divNat] using e
  · simpa only [paired, Prod.mk.injEq, fn176, Fin.ext_iff] using e
  · gcongr
    have := Nat.lt_div_mul_add (a := q) x2
    omega

end CoreLib.NSAbsFinEq.NSAux18
