import Arithmetic.ExplicitBounds.Zero.HeightResidueShort
import Arithmetic.ExplicitBounds.NSElimEqGt.SumMemLeSumMemLogAdd
import Arithmetic.ExplicitBounds.Zero.MonotoneEqGtPow
import Arithmetic.ExplicitBounds.NSDominates.FieldNumber

noncomputable section
namespace ExplicitBounds2.NS393.Zero4
open Arithmetic2 Arithmetic2.V CoreLib CoreLib.JetTheory.Jet MvPolynomial NumberField Module _root_.AbcStatement2
  Height Arithmetic2.V.EffectiveForm
open CoreLib.ModP (Fbar)
open Arithmetic2.NSFactPrimeField (logMaxOne oneAddLog4)
open Fintype (card)

theorem predImp18 : PredImpFintypeDen := by
  intro a G G' hS predImp2 merge field12 input x2 quot γ σ ν ζ φ _ _ _ _ _ 𝒜 I n k e d sz Q δ C0 r
    hW hn x3 x4 x5 hsize hcover h6 x6 x7
  classical
  have hW : 𝒜.W.natDegree = 1 := hW
  have denominator := NSDominates.FieldCharImpAlgOfSize.fieldNumber36
  have field133 := NSDominates.FieldCharImpAlgOfSize.fieldNumber69
  have h8 : 1 ≤ sz := Nat.one_le_iff_ne_zero.mpr fun h => by
    rw [h, Nat.cast_zero, zero_mul] at h6; linarith
  have hδ : 0 < δ := pos_of_mul_pos_right (by linarith) (Nat.cast_nonneg sz)
  have h9 : card γ ≤ sz := by omega
  obtain ⟨field77, hsa⟩ : ∃ field77 : ℕ, field77 = sz + a := ⟨_, rfl⟩
  have h10 : sz ≤ field77 := by omega
  have h11 : card γ ≤ field77 := by omega
  have h14 : card (σ ⊕ ν) ≤ field77 := by rw [Fintype.card_sum]; omega
  obtain ⟨x8, x9⟩ : ∃ x8 : ℕ, x8 = sz + n * k := ⟨_, rfl⟩
  obtain ⟨den, cof, num, x10, x11, hnum, hpres⟩ :=
    field12 γ (σ ⊕ ν) ζ φ 𝒜 (n * k) e x8 hW (by omega) (boundedAnd hcover (by omega))
  obtain ⟨h15, x12⟩ : ∃ h15 : ℕ, h15 = G x8 + field77 := ⟨_, rfl⟩
  obtain ⟨Hc, x13⟩ : ∃ Hc : ℕ, Hc = NS393.NSElimEqGt.NSZeroLtImp.addOneMulOneAdd G field77 := ⟨_, rfl⟩
  obtain ⟨g1, hg1⟩ : ∃ g1 : ℕ, g1 = Hc + field77 + n * k := ⟨_, rfl⟩
  obtain ⟨bool, x14, x15⟩ :=
    merge ζ φ d (n * k) g1 (Hc : ℝ) (by omega) (by exact_mod_cast (by omega : Hc ≤ g1))
  obtain ⟨km, x16⟩ : ∃ km : ℕ, km = G h15 + bool + 2 * d * field77 * field77 + d * field77 + 2 * field77 + k + 1 :=
    ⟨_, rfl⟩
  have h16 : G h15 ≤ km := by omega
  have h17 : k + 1 ≤ km := by omega
  have h18 : 0 < km := by omega
  have h19 : (bool : ℝ) ≤ km := by exact_mod_cast (show bool ≤ km by omega)
  have h20 : 2 * d * Fintype.card (σ ⊕ ν) * (sz : ℝ) ≤ km := by
    have h1 : 2 * d * Fintype.card (σ ⊕ ν) * sz ≤ 2 * d * field77 * field77 :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ h14) h10
    exact_mod_cast (show 2 * d * Fintype.card (σ ⊕ ν) * sz ≤ km by omega)
  have h22 : (d : ℝ) * Fintype.card γ ≤ km := by
    have h1 : d * Fintype.card γ ≤ d * field77 := Nat.mul_le_mul_left _ h11
    exact_mod_cast (show d * Fintype.card γ ≤ km by omega)
  have h24 : (0 : ℝ) < km := by exact_mod_cast h18
  have h25 : 1 / (km : ℝ) ≤ δ / 2 := by
    have h1 : (2 * sz : ℝ) ≤ km := by exact_mod_cast (show 2 * sz ≤ km by omega)
    rw [div_le_div_iff₀ h24 two_pos]
    nlinarith [mul_le_mul_of_nonneg_right h1 hδ.le]
  obtain ⟨x17, hg3⟩ : ∃ x17 : ℕ, x17 = km + G x8 + 8 * (field77 * field77) + 8 * field77 + 8 := ⟨_, rfl⟩
  have n2 : n + km + d + e + card (Option γ) + card (NSDominates.FieldCharImpAlgOfSize.OptionFinAbbrevEqOption (σ ⊕ ν) φ) + card
      (NSDominates.FieldCharImpAlgOfSize.OptionBoolDef ζ φ) +
      card (Option σ) ≤ x17 := by
    simp only [Fintype.card_option, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin,
      Fintype.card_bool]
    have h2 : card φ * (2 * card ζ) ≤ 2 * (field77 * field77) := by
      have := Nat.mul_le_mul (show card φ ≤ field77 by omega) (show card ζ ≤ field77 by omega)
      calc card φ * (2 * card ζ) = 2 * (card φ * card ζ) := by ring
        _ ≤ 2 * (field77 * field77) := by omega
    omega
  have h26 : card (Option σ) + d ≤ a := by rw [Fintype.card_option]; omega
  obtain ⟨x18, h27, x19⟩ := predImp2 (Option γ) (NSDominates.FieldCharImpAlgOfSize.OptionFinAbbrevEqOption (σ ⊕ ν) φ)
      (NSDominates.FieldCharImpAlgOfSize.OptionBoolDef ζ φ) (Option σ) den
    num NSDominates.FieldCharImpAlgOfSize.OptionFinAbbrevEqOption.fn42 (.inr (.inr 0)) n km d e x17 Q r h26 hn h18 n2
    (bounded2_4 x10 (by omega)) (fun l => bounded2_4 (hnum l) (by omega)) x7
  have hE := mul_add_mul_one_add_mul_add hS (arg23 := card γ) (show n ≤ a by omega) (show d ≤ a by omega)
    (show k ≤ sz by omega) h9 hsa x9 x13 hg1 x14 x12 x16 hg3
  have h28 : (Q + 2) ^ G x17 * (2 * d * card γ + 1) * ((2 * (d + 1) * bool + 1) * sz) ≤
      (Q + 2) ^ G' sz := by
    rw [mul_assoc]; exact add_pow_mul_le hE
  have h29 : 1 ≤ (((Q + 2) ^ G x17 : ℕ) : ℝ) * x18 := by push_cast; exact h27
  obtain ⟨x20, h30, h33, x21, h34, x22, x23⟩ :=
    one_le_mul_and (Nat.one_le_pow _ _ (by omega)) h8 h6 h29 h28
  refine ⟨x20, by push_cast at h30; exact h30, ?_⟩
  intro F _ _ hd J c t ϑ pa pb hdisc hI hc x24 h35 hD h36 hβ hfin hinf horder
  have h37 : oneAddLog4 F ≤ x20 * J := hdisc
  have h38 : 1 ≤ oneAddLog4 F := (field133 F).1
  have h39 : 0 < J := pos_of_mul_pos_right (by linarith) h33.le
  have hJ1 : 1 ≤ J := by
    have := mul_le_of_le_one_left h39.le x21
    linarith
  have h40 : oneAddLog4 F ≤ J := h37.trans (mul_le_of_le_one_left h39.le x21)
  have h41 : ∀ x : 𝓞 F, 0 ≤ logMaxOne x := fun x => ((field133 F).2 x 0).2.2.2.1
  have h42 : ∀ m : ℤ, logMaxOne (m : 𝓞 F) = Arithmetic2.logPlus m := fun m => ((field133 F).2 0 0).2.2.2.2.2.2.2.2.2 m
  have hdR : (finrank ℚ F : ℝ) = d := by rw [hd]
  have inj := IsFractionRing.injective (𝓞 F) F
  have h43 : C0 * J ≤ sz * J := mul_le_mul_of_nonneg_right x6 h39.le
  have h44 : (sz : ℝ) * J ≤ field77 * J :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast h10) h39.le
  have h45 : ∀ j, ht (c j) ≤ J := fun j => (hc j).trans (mul_le_of_le_one_left h39.le x21)
  have htJ : ∀ l, ht (t l) ≤ sz * J := fun l => (x24 l).trans h43
  have h46 : ht ϑ ≤ sz * J := h35.trans h43
  have hquot : ∀ P, NatDegreeLeAndBounded2Coeff sz P → ht (field8 c t ϑ P / field3 c t 𝒜.D) ≤ Hc
      * J :=
    fun P hP => x13 ▸ NS393.NSElimEqGt.NSZeroLtImp.field_div_field_le quot
        (bounded2_4 hcover.1 h10)
      (natDegree6 hP h10) h11 h14 c t ϑ J hJ1 h45 (fun l => (htJ l).trans h44)
      (h46.trans h44)
  have hz : ∀ f i, ht (field8 c t ϑ (𝒜.z f i) / field3 c t 𝒜.D) ≤ Hc * J :=
    fun f i => hquot _ (hcover.2.2.1 f i)
  have h47 : ∀ f, field8 c t ϑ (𝒜.β f) / field3 c t 𝒜.D ≠ 0 ∧
      ht (field8 c t ϑ (𝒜.β f) / field3 c t 𝒜.D) ≤ Hc * J :=
    fun f => ⟨div_ne_zero (hβ f) hD, hquot _ (hcover.2.2.2 f)⟩
  obtain ⟨finAddFinBool, x25, h48, h49, hyc⟩ := denominator F γ c
  obtain ⟨x26, x27, h50, h51, h52⟩ := denominator F (σ ⊕ ν) t
  have hSc : ∑ g, ht (c g) ≤ Fintype.card γ * (x20 * J) :=
    calc ∑ g, ht (c g) ≤ ∑ _g : γ, x20 * J := Finset.sum_le_sum fun g _ => hc g
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hSt : ∑ l, ht (t l) ≤ Fintype.card (σ ⊕ ν) * ((sz : ℝ) * J) :=
    calc ∑ l, ht (t l) ≤ ∑ _l : σ ⊕ ν, (sz : ℝ) * J :=
        Finset.sum_le_sum fun l _ => (x24 l).trans h43
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have h53 : Real.log finAddFinBool ≤ d * (Fintype.card γ * (x20 * J)) := by
    rw [← hdR]; exact h49.trans (mul_le_mul_of_nonneg_left hSc (Nat.cast_nonneg _))
  have h54 : ∀ g, logMaxOne (x25 g) ≤ 2 * d * (Fintype.card γ * (x20 * J)) := fun g => by
    rw [← hdR]; exact (hyc g).2.trans (mul_le_mul_of_nonneg_left hSc (by positivity))
  have h55 : Real.log x26 ≤ d * (Fintype.card (σ ⊕ ν) * ((sz : ℝ) * J)) := by
    rw [← hdR]; exact h51.trans (mul_le_mul_of_nonneg_left hSt (Nat.cast_nonneg _))
  have h56 : ∀ l, logMaxOne (x27 l) ≤ 2 * d * (Fintype.card (σ ⊕ ν) * ((sz : ℝ) * J)) := fun l => by
    rw [← hdR]; exact (h52 l).2.trans (mul_le_mul_of_nonneg_left hSt (by positivity))
  have h57 : logMaxOne (finAddFinBool : 𝓞 F) = Real.log finAddFinBool := by
    rw [← NSDominates.FieldCharImpAlgOfSize.logPlus_eq_log h48, ← h42]; norm_cast
  have h58 : logMaxOne (x26 : 𝓞 F) = Real.log x26 := by
    rw [← NSDominates.FieldCharImpAlgOfSize.logPlus_eq_log h50, ← h42]; norm_cast
  have h59 : 2 * d * (Fintype.card (σ ⊕ ν) * ((sz : ℝ) * J)) ≤ km * J := by
    have := mul_le_mul_of_nonneg_right h20 h39.le
    linarith
  obtain ⟨nn, ww, x28, gg, U, M, μ, x29, x30, h60, hyg, h61, h62, x31, h63, x32, h64, h65, hS0, fn99,
    hnorm⟩ :=
    x15 F hd J (fun f i => field8 c t ϑ (𝒜.z f i) / field3 c t 𝒜.D)
      (fun f => field8 c t ϑ (𝒜.β f) / field3 c t 𝒜.D) pa pb h40 hz h47
          hfin hinf
  obtain ⟨x33, -, -⟩ := Finset.exists_ne_zero_of_sum_ne_zero hS0
  have h66 : 0 ≤ x29 := (h41 _).trans (h60 x33 true).2.1
  have h67 : 0 ≤ x30 := (h41 _).trans (hyg x33).1
  let x : NSDominates.FieldCharImpAlgOfSize.OptionFinAbbrevEqOption (σ ⊕ ν) φ → 𝓞 F := Sum.elim (fun o => o.elim (x26 : 𝓞 F) x27)
    (Sum.elim
      (fun q => if q.2 = 2 then x28 q.1 else if q.2 = 3 then gg q.1 else nn q.1 (decide (q.2 = 1)))
      (fun j => if j = 0 then U else M))
  let w' : NSDominates.FieldCharImpAlgOfSize.OptionBoolDef ζ φ → 𝓞 F := fun o => o.elim μ fun q => ww q.1 q.2.1 q.2.2
  let impPolynomialMvPolynomial : NSDominates.FieldCharImpAlgOfSize.OptionFinAbbrevEqOption (σ ⊕ ν) φ ⊕ NSDominates.FieldCharImpAlgOfSize.OptionBoolDef ζ φ → 𝓞 F := Sum.elim x w'
  let c' : Option γ → 𝓞 F := fun o => o.elim (finAddFinBool : 𝓞 F) x25
  let τ : NSDominates.FieldCharImpAlgOfSize.OptionFinAbbrevEqOption (σ ⊕ ν) φ ⊕ NSDominates.FieldCharImpAlgOfSize.OptionBoolDef ζ φ → ℝ := Sum.elim
    (Sum.elim (fun _ => (km : ℝ))
      (Sum.elim (fun q => if q.2 = 2 then x30 / J else if q.2 = 3 then (km : ℝ) else x29 / J)
        (fun j => if j = 0 then (km : ℝ) else logMaxOne M / J)))
    (fun o => o.elim (km : ℝ) fun _ => x29 / J)
  have hxd : ∀ f s, x (NSDominates.FieldCharImpAlgOfSize.OptionFinAbbrevEqOption.fn117 f s) = nn f s :=
      by intro f s; cases s <;> rfl
  have hx2 : ∀ f, x (.inr (.inl (f, 2))) = x28 f := fun f => rfl
  have hx3 : ∀ f, x (.inr (.inl (f, 3))) = gg f := fun f => rfl
  have hP := (hpres F (fun o => algebraMap (𝓞 F) F (c' o))
    (fun v => algebraMap (𝓞 F) F (x v))).2 c t ϑ
    (fun g => by
      change algebraMap (𝓞 F) F (x25 g) = algebraMap (𝓞 F) F (finAddFinBool : 𝓞 F) * c g
      rw [map_natCast]; exact (hyc g).1)
    (fun l => by
      change algebraMap (𝓞 F) F (x27 l) = algebraMap (𝓞 F) F (x26 : 𝓞 F) * t l
      rw [map_natCast]; exact (h52 l).1) h36
  dsimp only at hP
  obtain ⟨h68, -, x34⟩ := hP
  have h69 :=
      fun j s => NSDominates.FieldCharImpAlgOfSize.sumInr_eq_prod_mul (n * k) (fun v => algebraMap (𝓞 F) F (x v))
          (field3 c t 𝒜.D)
    (fun f => field8 c t ϑ (𝒜.β f)) hD hβ j s
  have hS : ∑ f, algebraMap (𝓞 F) F (x (.inr (.inl (f, 2)))) *
      algebraMap (𝓞 F) F (x (NSDominates.FieldCharImpAlgOfSize.OptionFinAbbrevEqOption.fn117 f true)) ^ (n * k) /
        (field8 c t ϑ (𝒜.β f) / field3 c t 𝒜.D) =
      ∑ f, (x28 f : F) * nn f true ^ (n * k) / (field8 c t ϑ (𝒜.β f) / field3 c t
          𝒜.D) := by
    simp only [hx2, hxd]
    try rfl
  have x35 : ∑ f, algebraMap (𝓞 F) F (x (.inr (.inl (f, 3)))) *
      algebraMap (𝓞 F) F (x (NSDominates.FieldCharImpAlgOfSize.OptionFinAbbrevEqOption.fn117 f false)) ^ (n * k) /
        (field8 c t ϑ (𝒜.β f) / field3 c t 𝒜.D) =
      ∑ f, (gg f : F) * nn f false ^ (n * k) / (field8 c t ϑ (𝒜.β f) / field3 c
          t 𝒜.D) := by
    simp only [hx3, hxd]
    try rfl
  have x36 : ∏ f, field8 c t ϑ (𝒜.β f) ≠ 0 := Finset.prod_ne_zero_iff.mpr
      fun f _ => hβ f
  have h70 : ∀ {u : 𝓞 F}, u ≠ 0 → algebraMap (𝓞 F) F u ≠ 0 :=
    fun hu h => hu (inj (by rw [h, map_zero]))
  have hunit : IsUnit (field3 (fun o => algebraMap (𝓞 F) F (c' o))
      (fun v => algebraMap (𝓞 F) F (x v)) den) := by
    refine h68.mpr ⟨?_, ?_, isUnit_iff_ne_zero.mpr hD, fun f => isUnit_iff_ne_zero.mpr (hβ f),
      ?_, ?_, ?_⟩
    · exact isUnit_iff_ne_zero.mpr (h70 (Nat.cast_ne_zero.mpr h48.ne'))
    · exact isUnit_iff_ne_zero.mpr (h70 (Nat.cast_ne_zero.mpr h50.ne'))
    · intro f s
      rw [hxd]
      exact isUnit_iff_ne_zero.mpr (h70 (h60 f s).1)
    · intro j
      fin_cases j
      · exact isUnit_iff_ne_zero.mpr (h70 x31)
      · exact isUnit_iff_ne_zero.mpr (h70 x32)
    · rw [h69, hS]
      exact isUnit_iff_ne_zero.mpr (mul_ne_zero x36 hS0)
  have hden : algebraMap (𝓞 F) F (field3 c' x den) =
      field3 (fun o => algebraMap (𝓞 F) F (c' o)) (fun v => algebraMap (𝓞 F) F (x v)) den :=
    NSDominates.FieldCharImpAlgOfSize.algebraMap_field_eq_field _ _ _
  have hrel := (x34 hunit (fun l => algebraMap (𝓞 F) F (w' l))).mpr ⟨fun f s i => by
      change field3 c t 𝒜.D * algebraMap (𝓞 F) F (ww f s i) = _
      have hw : algebraMap (𝓞 F) F (ww f s i) = algebraMap (𝓞 F) F (nn f s) *
          (field8 c t ϑ (𝒜.z f i) / field3 c t 𝒜.D) := ((h60 f s).2.2 i).1
      rw [hxd, hw]
      field_simp, by
      rw [h69, h69, hS, x35]
      change algebraMap (𝓞 F) F M * _ = algebraMap (𝓞 F) F U * (_ + algebraMap (𝓞 F) F μ * _)
      linear_combination (∏ f, field8 c t ϑ (𝒜.β f)) * fn99⟩
  have h71 : (bool : ℝ) * J ≤ km * J := mul_le_mul_of_nonneg_right h19 h39.le
  have h45 : 2 * ((d : ℝ) * (Fintype.card γ * (x20 * J))) ≤ x18 * J := by
    have := mul_le_mul_of_nonneg_right x22 h39.le
    linear_combination this
  have h72 : 0 ≤ (d : ℝ) * (Fintype.card γ * (x20 * J)) := by positivity
  have hpost : 0 ≤ (d : ℝ) * (Fintype.card (σ ⊕ ν) * ((sz : ℝ) * J)) := by positivity
  have d4 : NSDominates.FieldCharImpAlgOfSize.DiscrLeMul den num km x18 J c' impPolynomialMvPolynomial τ (finAddFinBool : ℤ) := by
    refine ⟨h37.trans (mul_le_mul_of_nonneg_right ?_ h39.le), ?_, ?_, ?_, ?_, ?_⟩
    · exact h34
    · intro o
      cases o with
      | none =>
        change logMaxOne (finAddFinBool : 𝓞 F) ≤ x18 * J
        rw [h57]
        linear_combination h53 + h72 + h45
      | some g =>
        change logMaxOne (x25 g) ≤ x18 * J
        linear_combination h54 g + h45
    · rintro ((o | ⟨f, j⟩ | j) | o)
      · cases o with
        | none =>
          refine ⟨?_, le_rfl⟩
          change logMaxOne (x26 : 𝓞 F) ≤ km * J
          rw [h58]
          linear_combination h55 + hpost + h59
        | some l =>
          exact ⟨(h56 l).trans h59, le_rfl⟩
      · fin_cases j
        · refine ⟨?_, ?_⟩
          · change logMaxOne (nn f false) ≤ x29 / J * J
            rw [div_mul_cancel₀ _ h39.ne']; exact (h60 f false).2.1
          · change x29 / J ≤ km
            rw [div_le_iff₀ h39]; exact h61.trans h71
        · refine ⟨?_, ?_⟩
          · change logMaxOne (nn f true) ≤ x29 / J * J
            rw [div_mul_cancel₀ _ h39.ne']; exact (h60 f true).2.1
          · change x29 / J ≤ km
            rw [div_le_iff₀ h39]; exact h61.trans h71
        · refine ⟨?_, ?_⟩
          · change logMaxOne (x28 f) ≤ x30 / J * J
            rw [div_mul_cancel₀ _ h39.ne']; exact (hyg f).1
          · change x30 / J ≤ km
            rw [div_le_iff₀ h39]; exact h62.trans h71
        · refine ⟨?_, le_rfl⟩
          change logMaxOne (gg f) ≤ km * J
          exact (hyg f).2.trans h71
      · fin_cases j
        · refine ⟨?_, le_rfl⟩
          change logMaxOne U ≤ km * J
          exact h63.trans h71
        · refine ⟨?_, ?_⟩
          · change logMaxOne M ≤ logMaxOne M / J * J
            rw [div_mul_cancel₀ _ h39.ne']
          · change logMaxOne M / J ≤ km
            rw [div_le_iff₀ h39]
            exact (h64.trans (mul_le_mul_of_nonneg_left h40 (Nat.cast_nonneg bool))).trans h71
      · cases o with
        | none =>
          refine ⟨?_, le_rfl⟩
          change logMaxOne μ ≤ km * J
          exact h65.trans h71
        | some q =>
          obtain ⟨f, s, i⟩ := q
          refine ⟨?_, ?_⟩
          · change logMaxOne (ww f s i) ≤ x29 / J * J
            rw [div_mul_cancel₀ _ h39.ne']; exact ((h60 f s).2.2 i).2
          · change x29 / J ≤ km
            rw [div_le_iff₀ h39]; exact h61.trans h71
    · intro h0
      have h73 : field3 c' x den = 0 := h0
      exact hunit.ne_zero (by rw [← hden, h73, map_zero])
    · intro l
      change field3 c' x den * w' l = field3 c' x (num l)
      apply inj
      rw [map_mul, hden, NSDominates.FieldCharImpAlgOfSize.algebraMap_field_eq_field]
      exact hrel l
    · refine ⟨Nat.cast_ne_zero.mpr h48.ne', ?_⟩
      rw [NSDominates.FieldCharImpAlgOfSize.logPlus_eq_log h48]
      have h1 := mul_le_mul_of_nonneg_left (mul_le_of_le_one_left h39.le x21)
        (by positivity : (0 : ℝ) ≤ d * Fintype.card γ)
      have h2 := mul_le_mul_of_nonneg_right h22 h39.le
      linear_combination h53 + h1 + h2
  have h74 : 0 ≤ logMaxOne M / J + x30 / J + ((n * k : ℕ) : ℝ) * (x29 / J) := by
    have := h41 M
    positivity
  have h75 : ((d : ℝ) * (logMaxOne M / J + x30 / J + ((n * k : ℕ) : ℝ) * (x29 / J)) + 1 / km) * J ≤
      Arithmetic2.logPlus (Algebra.norm ℤ (impPolynomialMvPolynomial (.inl (.inr (.inr 0))))) := by
    change _ ≤ Arithmetic2.logPlus (Algebra.norm ℤ U)
    have expand : ((d : ℝ) * (logMaxOne M / J + x30 / J + ((n * k : ℕ) : ℝ) * (x29 / J)) + 1 / km) * J =
        d * logMaxOne M + d * (x30 + ((n * k : ℕ) : ℝ) * x29) + 1 / km * J := by
      field_simp
      ring
    rw [expand]
    have h_a : (d : ℝ) * logMaxOne M ≤ d * (bool * oneAddLog4 F) := mul_le_mul_of_nonneg_left h64 (Nat.cast_nonneg d)
    have h76 : ((d : ℝ) + 1) * bool * oneAddLog4 F ≤ ((d : ℝ) + 1) * bool * (x20 * J) :=
      mul_le_mul_of_nonneg_left h37 (by positivity)
    have h_c : ((d : ℝ) + 1) * bool * x20 * J ≤ δ / 2 * J := mul_le_mul_of_nonneg_right x23 h39.le
    have h_e : 1 / (km : ℝ) * J ≤ δ / 2 * J := mul_le_mul_of_nonneg_right h25 h39.le
    linear_combination hnorm + horder + h_a + h76 + h_c + h_e
  have h77 : ∀ (p : ℕ) [Fact p.Prime], km < p → ¬ (p : ℤ) ∣ (finAddFinBool : ℤ) →
      ∀ s : 𝓞 F →+* WittVector p (CoreLib.ModP.Fbar p), NSDominates.FieldCharImpAlgOfSize.Imp6 p _ n
          (NSDominates.FieldCharImpAlgOfSize.specialize (s ∘ c') den)
        (fun l => NSDominates.FieldCharImpAlgOfSize.specialize (s ∘ c') (num l)) NSDominates.FieldCharImpAlgOfSize.OptionFinAbbrevEqOption.fn42
            (.inr (.inr 0)) τ
        (logMaxOne M / J + x30 / J + ((n * k : ℕ) : ℝ) * (x29 / J)) e km := by
    intro p _ hp x37 s
    have h78 : ¬ p ∣ finAddFinBool := fun h => x37 (Int.natCast_dvd_natCast.mpr h)
    have hsN : IsUnit (s (finAddFinBool : 𝓞 F)) := by
      rw [map_natCast]
      apply WittVector.isUnit_of_coeff_zero_ne_zero
      have h1 : (finAddFinBool : WittVector p (CoreLib.ModP.Fbar p)).coeff 0 =
          WittVector.constantCoeff (finAddFinBool : WittVector p (CoreLib.ModP.Fbar p)) := rfl
      rw [h1, map_natCast]
      exact fun h0 => h78 ((CharP.cast_eq_zero_iff (CoreLib.ModP.Fbar p) p finAddFinBool).mp h0)
    have hu : s (finAddFinBool : 𝓞 F) * ↑hsN.unit⁻¹ = 1 := hsN.mul_val_inv
    have x38 := NSDominates.FieldCharImpAlgOfSize.memAeval_eq_gt_mul hI finAddFinBool x25 (fun g => (hyc g).1) s _ hu
    have himp := x5 p (by omega) _ x38
    have h79 : ∀ g, (s ∘ c') (some g) = (s ∘ c') none * (↑hsN.unit⁻¹ * s (x25 g)) := fun g => by
      change s (x25 g) = s (finAddFinBool : 𝓞 F) * (↑hsN.unit⁻¹ * s (x25 g))
      rw [← mul_assoc, hu, one_mul]
    have hτ : ∀ f, τ (.inl (NSDominates.FieldCharImpAlgOfSize.OptionFinAbbrevEqOption.fn117 f true)) ≤ x29 / J ∧
        τ (.inl (.inr (.inl (f, 2)))) ≤ x30 / J ∧ ∀ i, τ (.inr (some (f, true, i))) ≤ x29 / J :=
      fun f => ⟨le_of_eq rfl, le_of_eq rfl, fun i => le_of_eq rfl⟩
    have : Nonempty φ := ⟨x33⟩
    exact input γ σ ν ζ φ 𝒜 n k e h15 den cof num hn hW hpres (by omega)
      (boundedAnd hcover (by omega)) (bounded2_4 x10 (by omega))
      (bounded2_4 x11 (by omega)) (fun l => bounded2_4 (hnum l) (by omega)) p (s ∘ c') _
      h79 himp τ (x29 / J) (x30 / J) (div_nonneg h66 h39.le) hτ km h16
  have h81 := x19 F hd J _ c' impPolynomialMvPolynomial τ (finAddFinBool : ℤ) d4 h74 h75 h77
  exact NSDominates.FieldCharImpAlgOfSize.existsMv2 _ (x26 : 𝓞 F) (Nat.cast_ne_zero.mpr h50.ne')
    (fun l => x27 (.inl l)) (fun l => t (.inl l)) rfl (fun l => rfl)
    (fun l => by rw [map_natCast]; exact (h52 (.inl l)).1) h81

end ExplicitBounds2.NS393.Zero4
