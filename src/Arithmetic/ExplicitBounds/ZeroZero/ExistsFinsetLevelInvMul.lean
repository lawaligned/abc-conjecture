import Arithmetic.ExplicitBounds.ZeroZero.CardDepBoolDepLePowAndCard
import Arithmetic.ExplicitBounds.ZeroZero.AndLevelAbsEqSmulIff

open scoped NNReal BigOperators
noncomputable section
namespace ExplicitBounds2.ZeroZero2
open CoreLib CoreLib.NSAbsFinEq MetricCone Arithmetic2
open Arithmetic2.G (Struct4 bool)

variable {A : GlobalSystem} {d : DegreeFn A} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
  {K : LevelDefImp d n} {dep : ι → ℕ} {τ : ι → ℝ≥0}

private theorem isUnit_zMod_pow2 {q P : Nat.Primes} (h : P ≠ q) (k : ℕ) :
    IsUnit (((q : ℕ) : ZMod ((P : ℕ) ^ k))) :=
  (ZMod.isUnit_iff_coprime _ _).2 <|
    ((Nat.coprime_primes q.2 P.2).2 fun e => h (Subtype.ext e.symm)).pow_right k

theorem existsFinset_level_inv_mul (h : K.LeZeroLt) (hs : ZeroLtDep K dep τ)
    (R : FinsetCoordIdxFinset K dep τ) (q : Nat.Primes) (m : ℕ) (g : RenamingGroup)
    (hoff : Pred48 (permuteDefUpdateEq g R.Z) (eqGtDef (eqGt11 K dep τ (((q : ℕ) : ℤ) ^ m)) R.Z) (K.π
        / 4)) :
    NSEqGtImp.ExistsFinsetEqGt K.level R.I R.fn116 g⁻¹ (10 * K.π) 1 := by
  set u : ℤ := ((q : ℕ) : ℤ) ^ m
  set L : bool dep → omegaImpVariable :=
      fun β ω => eqGtDef (eqGt11 K dep τ u) R.Z (absFalseEqGtDep K dep τ β) ω
  have hπ : 0 < K.π := h.zeroLtAnd.1
  obtain ⟨B, hB, x2⟩ := (LevelDefImp.eqGt_level_zero_and h (g := 1) (Z' := R.Z ∘ Sum.inr)
    (fintypeImp25 R.Z (absInlEq20 K dep) 0 R.locAnd Function.Embedding.inr)
    (fun α => (absInl_dep_mem_sizes h (.inr α)).2) (card_depBool_dep_le_pow_and_card h hs).2.2).1
  have p3 : Pred48 L (permuteDefUpdateEq g R.fn116) (K.π / 4) :=
    fintypeImp15 _ _ _ (fintypeImp11 _ _ _ hoff fun β v => v (absFalseEqGtDep K dep τ β))
  refine ⟨insert q B, ?_, fun P hP h6 => ?_⟩
  · have : ((insert q B).card : ℝ) ≤ B.card + 1 := by exact_mod_cast Finset.card_insert_le q B
    linarith
  have h8 : P ≠ q := fun e => h6 (e ▸ Finset.mem_insert_self q B)
  obtain ⟨E₀, x3⟩ := x2 P hP fun h => h6 (Finset.mem_insert_of_mem h)
  obtain ⟨E, hE, hind⟩ := (NSEqGtImp.omegaImp4 fintypeImp39 oneLe15
      NSEqGtExists.globalSystem107).2.2.2.2.2.2.1 _
    (R.Z ∘ Sum.inr) R.I R.I' E₀ K.π (fun α => R.dependsOnInrSet α) R.field101 x3
  let U := (isUnit_zMod_pow2 h8 n).unit ^ m
  let f : Struct4 dep → (StructDepFin K dep → ℤ) → ℤ := fun β => (eqGt_dep_absFalse_dep hs u β).choose
  let Y : ModP.NSImpFinSize.ImpFinSizeCoordIdxTheorem R.I → StructDepFin K dep → ℤ :=
    fun c x => R.Z (.inl x) (extend2 R.I c)
  let w : bool dep → (ZMod ((P : ℕ) ^ n))ˣ := fun α =>
    if α.2 then 1 else U ^ mulPowAdd K τ (G.Struct4.eq38 α.1)
  let s : ModP.NSImpFinSize.ImpFinSizeCoordIdxTheorem R.I → bool dep → ZMod ((P : ℕ) ^ n) := fun c α =>
    if α.2 then 0 else ((f α.1 (Y c) : ℤ) : ZMod ((P : ℕ) ^ n))
  let e : ModP.NSImpFinSize.ImpFinSizeCoordIdxTheorem R.I →
      (bool dep → ZMod ((P : ℕ) ^ n)) ≃ (bool dep → ZMod ((P : ℕ) ^ n)) :=
    fun c => Equiv.piCongrRight fun α => (Units.mulLeft (w α)).trans (Equiv.addLeft (s c α))
  obtain ⟨hU, hI⟩ := ModP.Indep.eq_gt hE.1 hind e
  let E₁ : bool dep → Omega → ZMod ((P : ℕ) ^ n) := fun α ω =>
    e (ModP.coordsOn R.I ω) (fun α => E α ω) α
  have key : ∀ ω, (∀ α, E α ω = ((R.Z (.inr α) ω : ℤ) : ZMod ((P : ℕ) ^ n))) → ∀ β,
      E₁ β ω = ((L β ω : ℤ) : ZMod ((P : ℕ) ^ n)) := by
    rintro ω hω ⟨β, _ | _⟩
    · have hY : Y (ModP.coordsOn R.I ω) = (fun α => R.Z α ω) ∘ Sum.inl :=
        funext fun x => ModP.NSImpFinSize.extend2_coordsOn_eq (R.dependsOnInlSet x) ω
      change s (ModP.coordsOn R.I ω) (β, false) + (w (β, false) : ZMod ((P : ℕ) ^ n)) *
        E (β, false) ω = _
      simp only [s, w, L, U, eqGtDef, Bool.false_eq_true, ↓reduceIte, hY, hω,
        (eqGt_dep_absFalse_dep hs u β).choose_spec (fun α => R.Z α ω)]
      push_cast [Units.val_pow_eq_pow_val, IsUnit.unit_spec, u]
      ring
    · change s (ModP.coordsOn R.I ω) (β, true) + (w (β, true) : ZMod ((P : ℕ) ^ n)) *
        E (β, true) ω = _
      simp [s, w, L, hω, eqGtDef, absFalseEqGtDep, eqGt11]
  have i1 : IsUniformEqGt ((P : ℕ) ^ n) L E₁ K.π := by
    refine ⟨hU, le_trans (MeasureTheory.measureReal_mono fun ω hω => ?_) hE.2⟩
    simp only [Set.mem_ofPred_eq] at hω ⊢
    by_contra hc
    push Not at hc
    obtain ⟨α, hα⟩ := hω
    exact hα (key ω hc α)
  have h9 := fintypeDecidable18 _ (permuteDefUpdateEq g R.fn116) E₁ _ (fintypeDecidable31 _ _ _ E₁ K.π (K.π /
      4) i1 p3)
    (fun β => (R.locAnd.1 (absFalseEqGtDep K dep τ β)).permute g) g⁻¹
  have h10 : permuteDefUpdateEq g⁻¹ (permuteDefUpdateEq g R.fn116) = R.fn116 := by
    funext β
    change permute (g⁻¹ * g) (R.fn116 β) = R.fn116 β
    rw [inv_mul_cancel]
    rfl
  rw [h10] at h9
  refine ⟨fun α => permute g⁻¹ (E₁ α), fintypeDecidable37 _ _ _ _ _ h9 (by linarith), ?_⟩
  have hfix : (fun ω α => permute g⁻¹⁻¹ (permute g⁻¹ (E₁ α)) ω) = fun ω α => E₁ α ω := by
    funext ω α
    change permute (g⁻¹⁻¹ * g⁻¹) (E₁ α) ω = E₁ α ω
    rw [inv_mul_cancel]
    rfl
  rwa [hfix]

namespace MemPosZero
variable {R : FinsetCoordIdxFinset K dep τ} {q : Nat.Primes} {m : ℕ}

private theorem mul_le_mul_mulPow (h : K.LeZeroLt) (hs : ZeroLtDep K dep τ)
    (hg : MemPosZero R q m) (l : ι) :
    τ l * K.J ≤ (m * mulPowAdd K τ l : ℕ) * Real.log (q : ℕ) ∧
      (m * mulPowAdd K τ l : ℕ) * Real.log (q : ℕ) ≤ 2 * K.J := by
  obtain ⟨-, hr, hlo, hhi⟩ := one_le_mulPow_and hs l
  have h6 : (0 : ℝ) ≤ τ l := (τ l).coe_nonneg
  have hr' : (mulPowAdd K τ l : ℝ) ≤ (K.Q : ℝ) ^ 13 + 1 := by exact_mod_cast hr
  have hQ := h.mul_pow_le_pow2 (i := 0) (j := 13) (by norm_num)
  have tendstoAtTop : (K.Q : ℝ) ^ 13 * K.divPowDef = K.J := h.pow_mul_divPow_eq
  have hb : (K.Q : ℝ) ^ 13 * (K.J / (K.Q : ℝ) ^ 60) = K.J / (K.Q : ℝ) ^ 47 :=
    h.pow_mul_div_pow K.J (by norm_num)
  have hb' : 100 * (K.J / (K.Q : ℝ) ^ 47) ≤ K.divPowDef :=
    h.mul_div_pow_le h.zero_lt24.le (by norm_num)
  have hX := h.field165.1
  have hL := h.zero_lt_divPow
  rw [Nat.cast_mul, mul_comm (m : ℝ), mul_assoc]
  have hx0 : 0 ≤ (m : ℝ) * Real.log (q : ℕ) := by nlinarith [hg.lo]
  constructor
  · nlinarith [mul_le_mul hlo hg.lo (by nlinarith) (by positivity), mul_le_mul_of_nonneg_left
      (h.zero_lt_pow3 13).le h6]
  · nlinarith [mul_le_mul hr' (hg.hi.trans (by linarith : _ ≤ K.divPowDef)) hx0 (by positivity)]

private theorem aux386 (h : K.LeZeroLt) (hs : ZeroLtDep K dep τ)
    (hg : MemPosZero R q m) {z : ι → ℤ}
    (hz : AbsLePow K q (fun l => m * mulPowAdd K τ l) z) (β : Struct4 dep) :
    |(z (G.Struct4.eq38 β) : ℝ)| * Real.exp (absInlEq20 K dep (.inr (β, true)) + K.field79) ≤
      Real.exp (absInlEq20 K dep (absFalseEqGtDep K dep τ (β, false))) := by
  set r := mulPowAdd K τ (G.Struct4.eq38 β)
  have hW : absInlEq20 K dep (absFalseEqGtDep K dep τ (β, false)) = K.field50 + r * K.divPowDef :=
    absInl_dep_eq_field β (one_le_mulPow_and hs _).2.1
  have hr : (1 : ℝ) ≤ r := by exact_mod_cast (one_le_mulPow_and hs _).1
  have hq : (0 : ℝ) < (q : ℕ) := Nat.cast_pos.2 q.2.pos
  have h6 : ((q : ℕ) : ℝ) ^ (m * r) ≤ Real.exp (r * K.divPowDef) := by
    rw [← Real.exp_log (pow_pos hq _), Real.log_pow, Real.exp_le_exp, Nat.cast_mul]
    have := mul_le_mul_of_nonneg_left (hg.hi.trans (sub_le_self _ h.field165.1))
      (by positivity : (0 : ℝ) ≤ r)
    linarith
  rw [hW, show absInlEq20 K dep (.inr (β, true)) = K.field79 from rfl]
  calc |(z (G.Struct4.eq38 β) : ℝ)| * Real.exp (K.field79 + K.field79)
      ≤ Real.exp (r * K.divPowDef) * Real.exp (K.J / (K.Q : ℝ) ^ 12) *
          Real.exp (K.field79 + K.field79) := by gcongr; exact (hz _).trans (by gcongr)
    _ ≤ Real.exp (K.field50 + r * K.divPowDef) := by
      rw [← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
      linarith [h.field165.2.2.2.1]

theorem aux387 (h : K.LeZeroLt) (hs : ZeroLtDep K dep τ) (hg : MemPosZero R q m) :
    (∀ l, τ l * K.J ≤ (m * mulPowAdd K τ l : ℕ) * Real.log (q : ℕ) ∧
        (m * mulPowAdd K τ l : ℕ) * Real.log (q : ℕ) ≤ 2 * K.J) ∧
      ∃ mv : (ι → ℤ) → RenamingGroup, mv 0 = 1 ∧
        ∀ z, AbsLePow K q (fun l => m * mulPowAdd K τ l) z →
          Pred48 (permuteDefUpdateEq (mv z) R.Z) (eqGtDef (addSumStructDepEqGt K dep τ z) R.Z) K.π ∧
            Pred48 (permuteDefUpdateEq (mv z) R.fn116) (G.absEqGt dep z R.fn116) K.π := by
  refine ⟨hg.mul_le_mul_mulPow h hs, ?_⟩
  have hsep : InjectiveAndNe (fun β : Struct4 dep => absFalseEqGtDep K dep τ (β, false))
      fun β => (.inr (β, true) : DepBoolDep K dep) :=
    ⟨fun β β' e => (Prod.mk.inj (injective_absFalse_dep hs e)).1,
      fun β β' e => Bool.false_ne_true (Prod.mk.inj (injective_absFalse_dep hs e)).2⟩
  have hex : ∀ z, ∃ g : RenamingGroup, AbsLePow K q (fun l => m * mulPowAdd K τ l) z →
      Pred48 (permuteDefUpdateEq g R.Z) (eqGtDef (addSumStructDepEqGt K dep τ z) R.Z) K.π := fun z => by
    by_cases hz : AbsLePow K q (fun l => m * mulPowAdd K τ l) z
    · obtain ⟨g, hg'⟩ := h.pred_permuteDef_eqGt_addSum (fun β => z (G.Struct4.eq38 β)) hsep hs.cardStructDep
        R.locAnd (hg.aux386 h hs hz)
      exact ⟨g, fun _ => hg'.trans (by linarith [h.zeroLtAnd.1])⟩
    · exact ⟨1, fun h => absurd h hz⟩
  classical
  refine ⟨fun z => if z = 0 then 1 else (hex z).choose, by simp, fun z hz => ?_⟩
  have key : Pred48 (permuteDefUpdateEq (if z = 0 then 1 else (hex z).choose) R.Z)
      (eqGtDef (addSumStructDepEqGt K dep τ z) R.Z) K.π := by
    split_ifs with h0
    · subst h0
      have e : eqGtDef (addSumStructDepEqGt K dep τ 0) R.Z = R.Z := by
        funext x ω
        simp [eqGtDef, addSumStructDepEqGt, addSumEq]
      rw [e, show permuteDefUpdateEq 1 R.Z = R.Z from rfl]
      simp [Pred48, ModP.prOf, h.zeroLtAnd.1.le]
    · exact (hex z).choose_spec hz
  refine ⟨key, ?_⟩
  have e : G.absEqGt dep z R.fn116 =
      fun α ω => eqGtDef (addSumStructDepEqGt K dep τ z) R.Z (absFalseEqGtDep K dep τ α) ω := by
    funext α ω
    have e := congrFun (addSum_dep_comp_absFalse hs z fun x => R.Z x ω) α
    rcases α with ⟨β, _ | _⟩ <;> simpa [G.absEqGt, FinsetCoordIdxFinset.fn116, eqGtDef] using e.symm
  rw [e]
  exact fintypeImp11 _ _ _ key fun α v => v (absFalseEqGtDep K dep τ α)

end MemPosZero

end ExplicitBounds2.ZeroZero2
