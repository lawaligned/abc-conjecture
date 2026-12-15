module

public import Arithmetic.CoreLib.Networks.ImpImpFintypeZero
import Arithmetic.CoreLib.Networks.SumMemLogMulCardMulEqGtTov

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace CoreLib.Networks
open NSNonnegZeroLe
variable {F : Flat} {I : Finset BitIdx} {E : Finset ℝ}

private theorem ImpImpFintypeZero.nonnegZero_and (Φ : ImpImpFintypeZero F I E) {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ]
    {s : ImpImp4 BitIdx ρ κ} (hs : s.AndAnd (Local2 I E)) : ∃ sh w, NonnegZeroLe2 s.v sh w ∧ AddSumMul Φ.q s sh := by
  rcases isEmpty_or_nonempty ρ with hρ | hρ
  · have h0 (β : κ → ℝ) : Φ.q (s.defRescaleByImpImp β) = 0 :=
      tendsto_nhds_unique (Φ.tendsto_eq_gt_cardMul (defRescale_andAnd hs β)) (by simp only [cardMul_eq_zero, tendsto_const_nhds])
    have hs0 : Φ.q s = 0 := h0 s.β
    exact ⟨0, 0, ⟨by simp, by simp, by simp, by simp⟩, fun β => by simp [h0, hs0]⟩
  have h : ∀ᶠ p in structureImpImpFlat, ∃ x : ℕ × (BoolAbbrevFinset E → κ ⊕ ρ → ℕ) × (ρ → κ → ℕ),
      PosZeroLt (Φ.Φ p) s I p.2 p.1 x.1 x.2.1 ∧ SuppEqZero s.v x.2.1 x.2.2 := by
    filter_upwards [structureImp_filter_le (le_one_and_le (I := I))] with p ⟨hL, hj⟩
    obtain ⟨n, τ, ht, -⟩ := posZero_and_mul_log (Φ.Φ p) hs hj (L := p.1) (by linarith) 0
    obtain ⟨π, hπ⟩ := suppEq ht.ne
    exact ⟨(n, τ, π), ht, hπ⟩
  obtain ⟨x, hx⟩ := h.choice
  obtain ⟨w, hw, h6, -⟩ := eq_gt_and_eq F hs Φ.Φ Φ.le Φ.q (fun β => Φ.tendsto_eq_gt_cardMul (defRescale_andAnd hs β)) hx
  exact ⟨_, w, hw, h6⟩

private theorem aux_andAnd {ρ κ ρ' κ' : Type} [DecidableEq ρ] [DecidableEq ρ'] {Q : VarPath BitIdx → Prop}
    {s : ImpImp4 BitIdx ρ κ} {s' : ImpImp4 BitIdx ρ' κ'} (hs : s.AndAnd Q) (hs' : s'.AndAnd Q) : (s.aux16 s').AndAnd Q := by
  refine ⟨by rintro (i | i); exacts [hs.1 i, hs'.1 i], ?_⟩
  rintro (r | r)
  · obtain ⟨i, hi⟩ := hs.2 r
    exact ⟨.inl i, by rintro (r' | r') <;> simp [ImpImp4.aux16, ImpImp4.fn246, hi]⟩
  · obtain ⟨i, hi⟩ := hs'.2 r
    exact ⟨.inr i, by rintro (r' | r') <;> simp [ImpImp4.aux16, ImpImp4.fn246, hi]⟩

private theorem sum_inl_eq_card {ρ κ ρ' κ' : Type} [Fintype ρ] [Fintype κ] [Fintype ρ'] [Fintype κ']
    {s : ImpImp4 BitIdx ρ κ} {s' : ImpImp4 BitIdx ρ' κ'} {sh w} (h : NonnegZeroLe2 (s.aux16 s').v sh w) :
    ∑ i, sh (.inl i) = Fintype.card ρ := by
  have h1 (r : ρ') (i : κ) : w (.inr r) (.inl i) = 0 := h.supp _ _ rfl
  have h2 (r : ρ) (i : κ') : w (.inl r) (.inr i) = 0 := h.supp _ _ rfl
  have h3 (r : ρ) : ∑ i, w (.inl r) (.inl i) = 1 := by simpa [h2] using h.row (.inl r)
  simp only [← h.col, Fintype.sum_sum_type, h1, sum_const_zero, add_zero]
  rw [sum_comm]
  simp [h3]

private theorem ImpImpFintypeZero.aux_add_card_mul (Φ : ImpImpFintypeZero F I E) {ρ κ ρ' κ' : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ]
    [Fintype ρ'] [DecidableEq ρ'] [Fintype κ'] {s : ImpImp4 BitIdx ρ κ} {s' : ImpImp4 BitIdx ρ' κ'} (c : ℝ)
    (hs : s.AndAnd (Local2 I E)) (hs' : s'.AndAnd (Local2 I E)) :
    Φ.q (s.aux16 s') + Fintype.card ρ * c ≤ Φ.q ((s.defRescaleByImpImp fun i => s.β i + c).aux16 s') := by
  obtain ⟨sh, w, hw, h6⟩ := Φ.nonnegZero_and (aux_andAnd hs hs')
  refine le_of_eq_of_le ?_ (h6 (Sum.elim (fun i => s.β i + c) s'.β))
  simp [ImpImp4.aux16, ImpImp4.fn246, ← sum_mul, sum_inl_eq_card hw]

theorem ImpImpFintypeZero.fintypeDecidable21 (Φ : ImpImpFintypeZero F I E) : FintypeDecidableEqFintype14 I E Φ.q := by
  intro ρ κ ρ' κ' _ _ _ _ _ _ s s' c hs hs'
  refine le_antisymm ?_ (Φ.aux_add_card_mul c hs hs')
  have h := Φ.aux_add_card_mul (-c) (defRescale_andAnd hs fun i => s.β i + c) hs'
  have e : ((s.defRescaleByImpImp fun i => s.β i + c).defRescaleByImpImp fun i => (s.defRescaleByImpImp fun i => s.β i + c).β i + -c) = s := by
    simp [ImpImp4.defRescaleByImpImp]
  rw [e] at h
  linarith

theorem ImpImpFintypeZero.field141 (Φ : ImpImpFintypeZero F I E) (Z : FinSystemZeroMassTotalOfEq F) : FintypeDecidableEqFintype21 I E Φ.q (finiteEqOfFinite Z.F) := by
  intro ρ κ _ _ _ s hs
  refine le_of_tendsto_of_tendsto (Φ.tendsto_eq_gt_cardMul hs) ((Z.link s I E hs).mono_left structureImp_filter_le) ?_
  filter_upwards [structureImp_filter_le (le_one_and_le (I := I))] with p hp
  exact cardMul_le_cardMul hs hp.2 _ (Φ.le p)

variable (C : SetFlatClosed) {ℓ : ℕ} (hℓ : ℓ.Prime)

def zeroLtHalfPerimeter (E : Finset ℝ) (p : ℕ × ℕ) : ImpFintypeImp (BoolAbbrevFinset E) :=
  if h : 0 < Flat.halfPerimeter (absInlFalse6 E p.2 p.1) then C.fn204 hℓ _ h else eqGtG_nonneg C.F.toImpZeroImp (absInlFalse6 E p.2 p.1)

theorem zeroLt_eq_halfPerimeter_absInl (p : ℕ × ℕ) : (zeroLtHalfPerimeter C hℓ E p).G = Flat.halfPerimeter (absInlFalse6 E p.2 p.1) := by
  unfold zeroLtHalfPerimeter; split_ifs
  · rfl
  · exact C.F.eq_halfPerimeter _

theorem zeroLt_eq_gt_absInl (p : ℕ × ℕ) (S : Finset (BoolAbbrevFinset E)) :
    (zeroLtHalfPerimeter C hℓ E p).g S = C.F.g fun v : S => absInlFalse6 E p.2 p.1 v := by
  unfold zeroLtHalfPerimeter; split_ifs <;> rfl

theorem zeroLt_le_defSum_absInl (p : ℕ × ℕ) {X : BoolAbbrevFinset E → Type} [∀ v, Fintype (X v)] (T : (∀ v, X v) → ℚ) (hT : Integral T)
    (h0 : T ≠ 0) : (zeroLtHalfPerimeter C hℓ E p).val T ≤ C.F.val (defSumLogStruct T (absInlFalse6 E p.2 p.1)) := by
  unfold zeroLtHalfPerimeter; split_ifs with h
  · exact sInf_le_defSum hℓ (C.F.eq_halfPerimeter _).le h (struct2 C hℓ _ le_rfl h) hT h0
  · exact le_rfl

private theorem zero_lt_halfPerimeter_absInl (F : Flat) (j : ℕ) {L : ℝ} (hL : 0 < L) : 0 < Flat.halfPerimeter (absInlFalse6 E j L) := by
  have h1 : F.g ![(0 : Plane), !₂[0, L]] ≤ F.g (absInlFalse6 E j L) := F.le84 <| by
    rintro _ ⟨i, rfl⟩
    fin_cases i
    exacts [⟨.inl false, rfl⟩, ⟨.inl true, rfl⟩]
  have h2 : 0 < dist (0 : Plane) !₂[0, L] := dist_pos.2 fun h => hL.ne (by simpa using congrArg (· 1) h)
  exact (F.eqDist _ _ ▸ h2).trans_le (h1.trans_eq (F.eq_halfPerimeter _))

private theorem zeroLt_eq_sInf_tov412880 (p : ℕ × ℕ) (hp : 0 < p.1) {X : BoolAbbrevFinset E → Type} [∀ v, Fintype (X v)]
    (T : (∀ v, X v) → ℚ) : (zeroLtHalfPerimeter C hℓ E p).val T =
      sInfAbsExistsFinImpEq C.F.toImpZeroImp ℓ (Flat.halfPerimeter (absInlFalse6 E p.2 p.1)) T (absInlFalse6 E p.2 p.1) := by
  rw [zeroLtHalfPerimeter, dite_eq_left (zero_lt_halfPerimeter_absInl C.F p.2 (Nat.cast_pos.2 hp))]
  rfl

theorem zeroLt_smul_eq_zeroLt (p : ℕ × ℕ) (hp : 0 < p.1) {X : BoolAbbrevFinset E → Type} [∀ v, Fintype (X v)]
    (T : (∀ v, X v) → ℚ) (h0 : T ≠ 0) :
    (zeroLtHalfPerimeter C hℓ E p).val ((ℓ : ℚ) • T) = (zeroLtHalfPerimeter C hℓ E p).val T - 1 := by
  have h := zero_lt_halfPerimeter_absInl (E := E) C.F p.2 (L := p.1) (Nat.cast_pos.2 hp)
  rw [zeroLt_eq_sInf_tov412880 C hℓ p hp, zeroLt_eq_sInf_tov412880 C hℓ p hp]
  exact sInf_smul_eq_sInf hℓ (C.F.eq_halfPerimeter _).le h (struct2 C hℓ _ le_rfl h) h0

private theorem posZero_eqGt_tov412880_absInl (Z : FinSystemZeroMassTotalOfEq C.F) {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ]
    [Nonempty ρ] {s : ImpImp4 BitIdx ρ κ} (hs : s.AndAnd (Local2 I E)) {P : Finset ℕ} (hP : ∀ ℓ ∈ P, ℓ.Prime)
    (ψ : ℕ → ℕ × ℕ → ImpFintypeImp (BoolAbbrevFinset E)) (hψ : ∀ ℓ (h : ℓ ∈ P), ψ ℓ = zeroLtHalfPerimeter C (hP ℓ h) E) :
    ∃ K : ℝ, ∀ᶠ p in fn242, ∃ x : ℕ × (BoolAbbrevFinset E → κ ⊕ ρ → ℕ) × (ρ → κ → ℕ),
      (PosZeroLt (eqGtG_nonneg C.F.toImpZeroImp (absInlFalse6 E p.2 p.1)) s I p.2 p.1 x.1 x.2.1 ∧ SuppEqZero s.v x.2.1 x.2.2) ∧
      ∑ ℓ ∈ P, Real.log ℓ * (cardMulSSup (eqGtG_nonneg C.F.toImpZeroImp (absInlFalse6 E p.2 p.1)) s I p.2 p.1 -
          cardMulSSup (ψ ℓ p) s I p.2 p.1) ≤
        Fintype.card ρ * (sumMulLog s.v (fn195 x.2.2 x.1) - sumNegMulLogSum (fn195 x.2.2 x.1)) + K / p.1 := by
  obtain ⟨K, hK⟩ := sum_mem_log_mul_cardMul_eqGt_tov412880 C hs (1 - finiteEqOfFinite Z.F s)
  refine ⟨Fintype.card ρ * (K + ∑ ℓ ∈ P, Real.log ℓ), ?_⟩
  filter_upwards [le_one_and_le (I := I), (Z.link s I E hs).eventually (lt_mem_nhds (sub_one_lt _))]
    with p ⟨hL, hj⟩ x2
  obtain ⟨n, τ, π, ht, hπ, h⟩ := hK p.2 p.1 hj hL (by linarith)
  refine ⟨(n, τ, π), ⟨ht, hπ⟩, h P (fun ℓ => ψ ℓ p) hP fun ℓ hℓ T => ?_⟩
  rw [hψ ℓ hℓ, zeroLt_eq_sInf_tov412880 C _ p (Nat.cast_pos.1 (zero_lt_two.trans_le hL))]

theorem abs_cardMul_zeroLt_one (Z : FinSystemZeroMassTotalOfEq C.F) {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] (s : ImpImp4 BitIdx ρ κ)
    (hs : s.AndAnd (Local2 I E)) : ∃ K : ℝ, ∀ᶠ p in fn242, |cardMulSSup (zeroLtHalfPerimeter C hℓ E p) s I p.2 p.1| ≤ K := by
  rcases isEmpty_or_nonempty ρ with hρ | hρ
  · exact ⟨0, by simp [cardMul_eq_zero]⟩
  obtain ⟨K, hK⟩ := posZero_eqGt_tov412880_absInl C Z hs (P := {ℓ}) (by simpa using hℓ) (fun _ => zeroLtHalfPerimeter C hℓ E)
    fun x3 h => by obtain rfl := mem_singleton.1 h; rfl
  have h8 : 0 < Real.log ℓ := Real.log_pos (by exact_mod_cast hℓ.one_lt)
  set B : ℝ := Fintype.card ρ * ∑ r, ∑ i, (abs (Real.log |(s.v r i : ℝ)|) + 1) + |K|
  refine ⟨|finiteEqOfFinite Z.F s| + 1 + |B / Real.log ℓ|, ?_⟩
  filter_upwards [hK, le_one_and_le (I := I), (Z.link s I E hs).eventually (lt_mem_nhds (sub_one_lt _)),
    (Z.link s I E hs).eventually (gt_mem_nhds (lt_add_one _))] with p ⟨x, ⟨ht, hπ⟩, h⟩ ⟨hL, hj⟩ x2 x4
  have h1 := cardMul_le_cardMul (ψ := eqGtG_nonneg C.F.toImpZeroImp (absInlFalse6 E p.2 p.1)) hs hj p.1 (zeroLt_le_defSum_absInl C hℓ p)
  have h2 := mul_le_mul_of_nonneg_left (hπ.nonnegZero2 ht.pos ht.ne).aux137 (Nat.cast_nonneg (Fintype.card ρ))
  have h3 : K / p.1 ≤ |K| :=
    (div_le_div_of_nonneg_right (le_abs_self K) (by linarith)).trans (div_le_self (abs_nonneg K) (by linarith))
  rw [sum_singleton] at h
  have h4 := (le_div_iff₀' h8).2 (h.trans (add_le_add h2 h3))
  rw [abs_le]
  constructor <;>
    linarith [le_abs_self (B / Real.log ℓ), abs_nonneg (B / Real.log ℓ), le_abs_self (finiteEqOfFinite Z.F s),
      neg_abs_le (finiteEqOfFinite Z.F s)]

def eqBddEq (Z : FinSystemZeroMassTotalOfEq C.F) (I : Finset BitIdx) (E : Finset ℝ) : ImpImpFintypeZero C.F I E where
  Φ := zeroLtHalfPerimeter C hℓ E
  zeroLtOne p _ := zeroLt_eq_halfPerimeter_absInl C hℓ p
  eqGtAbsInlOne := zeroLt_eq_gt_absInl C hℓ
  le := zeroLt_le_defSum_absInl C hℓ
  bdd := abs_cardMul_zeroLt_one C hℓ Z

open Classical in
def primeEqGt (Z : FinSystemZeroMassTotalOfEq C.F) (I : Finset BitIdx) (E : Finset ℝ) (ℓ : ℕ) : ImpImpImpStructure BitIdx :=
  if h : ℓ.Prime then (eqBddEq C h Z I E).q else fun _ => 0

theorem primeEq_eq_eqBdd (Z : FinSystemZeroMassTotalOfEq C.F) : @primeEqGt C Z I E ℓ = @ImpImpFintypeZero.q _ _ _ (eqBddEq C hℓ Z I E) := by
  funext ρ κ s
  simp only [primeEqGt, hℓ, dite_true]

theorem fintypeDecidable_finiteEq_primeEq (Z : FinSystemZeroMassTotalOfEq C.F) (P : Finset ℕ) (hP : ∀ ℓ ∈ P, ℓ.Prime) :
    FintypeDecidableEqFintype15 I E (finiteEqOfFinite Z.F) P (primeEqGt C Z I E) := by
  classical
  intro ρ κ _ _ _ s hs ε hε
  set ψ : ℕ → ℕ × ℕ → ImpFintypeImp (BoolAbbrevFinset E) := fun ℓ p =>
    if h : ℓ.Prime then zeroLtHalfPerimeter C h E p else eqGtG_nonneg C.F.toImpZeroImp (absInlFalse6 E p.2 p.1)
  have hψ (ℓ : ℕ) (h : ℓ ∈ P) : ψ ℓ = zeroLtHalfPerimeter C (hP ℓ h) E := funext fun p => dite_eq_left (hP ℓ h)
  have tendstoAtTop (β : κ → ℝ) := (Z.link _ I E (defRescale_andAnd hs β)).mono_left structureImp_filter_le
  have hlim : Tendsto (fun p : ℕ × ℕ => ∑ ℓ ∈ P, Real.log ℓ *
      (cardMulSSup (eqGtG_nonneg C.F.toImpZeroImp (absInlFalse6 E p.2 p.1)) s I p.2 p.1 - cardMulSSup (ψ ℓ p) s I p.2 p.1)) structureImpImpFlat
      (𝓝 (∑ ℓ ∈ P, Real.log ℓ * (finiteEqOfFinite Z.F s - primeEqGt C Z I E ℓ s))) := by
    refine tendsto_finsetSum _ fun ℓ h => ((tendstoAtTop s.β).sub ?_).const_mul _
    rw [hψ ℓ h, primeEq_eq_eqBdd C (hP ℓ h)]
    exact (eqBddEq C (hP ℓ h) Z I E).tendsto_eq_gt_cardMul hs
  rcases isEmpty_or_nonempty ρ with hρ | hρ
  · have h0 (β : κ → ℝ) : finiteEqOfFinite Z.F (s.defRescaleByImpImp β) = 0 :=
      tendsto_nhds_unique (tendstoAtTop β) (by simp only [cardMul_eq_zero, tendsto_const_nhds])
    have hs0 : finiteEqOfFinite Z.F s = 0 := h0 s.β
    refine ⟨0, 0, fun β => by simp [h0, hs0], ⟨by simp, by simp, by simp, by simp⟩, ?_⟩
    rw [tendsto_nhds_unique hlim (b := 0) (by simp [cardMul_eq_zero])]
    simpa [sumMulLog] using hε.le
  obtain ⟨K, hK⟩ := posZero_eqGt_tov412880_absInl C Z hs hP ψ hψ
  obtain ⟨x, hx⟩ := (hK.filter_mono structureImp_filter_le).choice
  obtain ⟨w, hw, h6, x3⟩ := eq_gt_and_eq C.F hs (fun p => eqGtG_nonneg C.F.toImpZeroImp (absInlFalse6 E p.2 p.1))
    (fun _ _ _ _ _ _ => le_rfl) (finiteEqOfFinite Z.F) tendstoAtTop (hx.mono fun _ h => h.1)
  refine ⟨_, w, h6, hw, ?_⟩
  have h := le_of_tendsto_of_tendsto hlim (x3.add (tendsto_eq_gt_div_one_structureImp_zero K)) (hx.mono fun _ h => h.2)
  linarith

end CoreLib.Networks
