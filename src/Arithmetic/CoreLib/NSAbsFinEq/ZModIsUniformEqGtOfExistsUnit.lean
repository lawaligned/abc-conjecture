module

public import Arithmetic.CoreLib.NSAbsFinEq.AlgebraMapZModAlgebraicClosure
public import Arithmetic.CoreLib.ModP.CombFintypeImp
public import Arithmetic.CoreLib.ModP.ToInt
public import Arithmetic.CoreLib.NSAbsFinEq.EqGtIffPrimesEq
public import Arithmetic.CoreLib.NSAbsFinEq.IntegralInCardMulAnd
import Arithmetic.CoreLib.NSAbsFinEq.AbsExpLtAbs

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section

namespace CoreLib.NSAbsFinEq.NSEq21
open MetricCone

theorem loc_toInt2 (z : ℝ) : Loc (ModP.toIntCoordOfMul z 0) := ⟨_, ModP.dependsOn_toInt_coordIdx_finset z 0⟩

theorem iSup_map_toInt_zero {z : ℝ} (hz : 0 ≤ z) : iSupSetAbs (eqGt12.map (ModP.toIntCoordOfMul z 0)) (fn34 z) ≤ 0 := by
  classical
  obtain ⟨I, hI, h⟩ := ModP.pred_toInt (J := 0) le_rfl hz 0
  refine ciSup_le fun S => ?_
  have dep : DependsOn (fun ω => ModP.toIntCoordOfMul z 0 ω ∈ S) (I : Set CoordIdx) := fun ω ω' e => by
    simp only [ModP.dependsOn_set_coordIdx_iff.2 hI e]
  have card : ((NSAbsExpLt.box z).card : ℝ) = 2 * ⌊Real.exp z⌋ + 1 := by
    have := Int.card_Icc_of_le (a := -⌊Real.exp z⌋) (b := ⌊Real.exp z⌋)
      (by linarith [Int.floor_nonneg.2 (Real.exp_pos z).le])
    rw [NSAbsExpLt.box, ← Int.cast_natCast, this]
    push_cast
    ring
  have inter : (NSAbsExpLt.box z : Set ℤ) ∩ S = ((NSAbsExpLt.box z).filter (· ∈ S) : Finset ℤ) := by
    ext x
    simp
  rw [map_measureReal_apply (measurable2 (loc_toInt2 z)) MeasurableSet.of_discrete, NSAbsExpLt.eq_uniformOn_box_set,
    uniformOn_real_eq_inter (Finset.finite_toSet _), inter, Set.ncard_coe_finset, Set.ncard_coe_finset, card]
  have := h S
  rw [← ModP.prOf_eq_prOf3 dep] at this
  simpa [prOf, NSAbsExpLt.box, Set.preimage] using this

theorem zMod_isUniform_eq_gt_of_exists_unit (z : ℝ) (q : ℕ) [NeZero q] : ∃ E : Unit → Omega → ZMod q, (IsUniform fun ω α => E α ω) ∧
    (0 ≤ z → (prOf fun ω => ∃ α, E α ω ≠ (ModP.toIntCoordOfMul z 0 ω : ZMod q)) ≤ 2 * q / Real.exp z) := by
  have hq : 1 ≤ q := Nat.one_le_iff_ne_zero.2 (NeZero.ne q)
  have := isProbabilityMeasure_uniformOn2 (u := q) (by exact_mod_cast hq)
  obtain ⟨E, hE, h⟩ := NSPred7.zMod_isUniform_eq_gt_of_exists (q := q) (Z := fun _ : Unit => ModP.toIntCoordOfMul z 0) fun _ => loc_toInt2 z
  refine ⟨E, hE, fun hz => h.trans ?_⟩
  rw [NSPred7.iSup_map_unit_eq (Z := fun ω => ModP.toIntCoordOfMul z 0 ω % (q : ℤ)) ((loc_toInt2 z).comp (· % (q : ℤ)))]
  refine (iSup_le_iSup_add _ ((fn34 z).map (· % (q : ℤ))) _).trans ?_
  linarith [NSPred7.iSup_map_eq_gt_map_le_iSup (loc_toInt2 z) (· % (q : ℤ)) (fn34 z), iSup_map_toInt_zero hz, iSup_map_eq_gt_mod_uniformOn_le z hq]

abbrev invPow (J : ℝ) : ℝ := (Real.log J)⁻¹ ^ 2
theorem zero_invPow_and_invPow_one {J : ℝ} (h : 3 ≤ Real.log J) : 0 < invPow J ∧ invPow J < 1 / 4 := by
  refine ⟨by positivity, ?_⟩
  rw [invPow, inv_pow, inv_lt_comm₀ (by positivity) (by norm_num)]
  nlinarith
abbrev fn268 (J : ℝ) : ℕ := ((Finset.Icc ⌈J ^ 10⌉₊ ⌊2 * J ^ 10⌋₊).filter Nat.Prime).card
abbrev PrimesPowLeImpLe (A : GlobalSystem) (n : ℕ) (J : ℝ) (Λ : Finset ℝ) : Type 1 :=
  ∀ p : Nat.Primes, J ^ 10 ≤ (p : ℕ) → (p : ℕ) ≤ 2 * J ^ 10 → ModP.CombFintypeImp (p := p) (A.res p) n (invPow J) Λ

variable {A : GlobalSystem} (d : DegreeFn A) {n : ℕ} {J : ℝ} {Λ : Finset ℝ} (𝒥 : PrimesPowLeImpLe A n J Λ)

open Classical in
def Eq20 (C : ℕ) (l : Λ) (j : Fin n) (z : ℝ) (L : Omega → ℤ) (y : A.M.F) (fn136 : Finset ℕ) : Prop :=
  A.RangeStepFinite y ∧ y.average = 0 ∧ y.step (Real.log J + 2) = ⊥ ∧ y.step (-(Real.log J + 2)) = ⊤ ∧
    d.D y ≤ (1 + 3 / √(Real.log J)) * (j + 1) * ModP.lo (invPow J) l * ModP.logRatio (invPow J) * z + Real.log J ^ C ∧
    (fn136.card : ℝ) ≤ (Real.log J)⁻¹ ^ 5 * fn268 J ∧
    ∀ (p : Nat.Primes) h h', p.1 ∉ fn136 → ∀ (E : Omega → ZMod ((p : ℕ) ^ n)) (I : Finset CoordIdx), IsUniform E →
      VarT.Supported (Setoid.ker E) I → VarT.Supported (Setoid.ker L) I → ModP.prOfImpFinSize I (fun ω => E ω ≠ L ω) ≤ J⁻¹ ^ 4 →
      dist (A.pushforwardEqRes p y) ((𝒥 p h h').comb (fun _ : Unit => E) fun q => if q.2 = (l, j) then 1 else 0) ≤
        2 * (Real.log J)⁻¹ ^ 5

abbrev pow2 (J : ℝ) (Λ : Finset ℝ) : ℝ := ∑ l ∈ Λ, ModP.lo (invPow J) l ^ 2 * ModP.logRatio (invPow J)
abbrev sumMemInvPowMulLogRatio (J : ℝ) (Λ : Finset ℝ) : ℝ := ∑ l ∈ Λ, ModP.lo (invPow J) l * ModP.logRatio (invPow J)

structure LeMemZeroLt (b C : ℕ) (J : ℝ) (Λ : Finset ℝ) (ζ : ∀ P : Nat.Primes, Struct71 (p := P) (A.res P) n) : Prop where
  field167 : 3 ≤ Real.log J
  mem : ∀ l ∈ Λ, 0 < l ∧ ModP.upperEnd (invPow J) l ≤ Real.log J ^ b
  card : (Λ.card : ℝ) ≤ 2 * Real.log J ^ 2
  eq32 : ∃ 𝒥 : PrimesPowLeImpLe A n J Λ, (∀ P h h', (𝒥 P h h').FinOmegaImp ∧ @ζ P = @eq21 _ _ _ _ _ _ _ (𝒥 P h h')) ∧
    ∀ (l : Λ) (j : Fin n) (z : ℝ) (L : Omega → ℤ), C * Real.log J ≤ z → z ≤ 2 * J → ModP.Pred45 J z L →
      ∃ y fn136, Eq20 d 𝒥 C l j z L y fn136

structure MeanAbsAverageAbsLe (c : ℝ) (b C : ℕ) (J κ : ℝ) (ζ : ∀ P : Nat.Primes, Struct71 (p := P) (A.res P) n) (j : Fin n) (z : ℝ)
    (L : Omega → ℤ) (y : A.M.F) (fn136 : Finset ℕ) (err : Nat.Primes → ℝ) : Prop where
  mean : |y.average| ≤ 4 * Real.log J ^ 2
  zeroLeErr : ∀ P, 0 ≤ err P
  height : ∀ T : Finset Nat.Primes, d.D y + ∑ P ∈ T, err P * Real.log P ≤
    (1 + 3 / √(Real.log J)) * (j + 1) * κ * z +
      2 * Real.log J ^ 2 * (Real.log J ^ b * Real.log J ^ C + 2 * c * (Real.log J ^ (b + 5)) ^ 2)
  cardLeMulInv : (fn136.card : ℝ) ≤ 2 * (Real.log J)⁻¹ ^ 3 * fn268 J
  red : ∀ P : Nat.Primes, J ^ 10 ≤ (P : ℕ) → (P : ℕ) ≤ 2 * J ^ 10 → P.1 ∉ fn136 →
    ∀ E : Unit → Omega → ZMod ((P : ℕ) ^ n), (IsUniform fun ω α => E α ω) →
    (prOf fun ω => ∃ α, E α ω ≠ (L ω : ZMod _)) ≤ J⁻¹ ^ 4 → dist (A.pushforwardEqRes P y) (ζ P E (Pi.single ((), j) 1)) ≤
      2 * Real.log J ^ 2 * (2 + Real.log J ^ b * (2 * (Real.log J)⁻¹ ^ 5) + √(8 * Real.log J ^ (b + 5) * err P))

variable {d 𝒥} {C : ℕ} {l : Λ} {j : Fin n} {z : ℝ} {L : Omega → ℤ} {y : A.M.F} {fn136 : Finset ℕ}

theorem Eq20.aux241 (h : Eq20 d 𝒥 C l j z L y fn136) : y.Eq5 (Real.log J + 2) :=
  ⟨fun _ ha => top_le_iff.1 (h.2.2.2.1.ge.trans (y.anti ha)),
    fun _ ha => le_bot_iff.1 ((y.anti ha.le).trans h.2.2.1.le)⟩

open Classical in
theorem Eq20.truncMod (h : Eq20 d 𝒥 C l j z L y fn136) (hL : Loc L) {P : Nat.Primes} (h₁ h₂) (hP : P.1 ∉ fn136)
    {E : Unit → Omega → ZMod ((P : ℕ) ^ n)} (hE : IsUniform fun ω α => E α ω)
    (hat : (prOf fun ω => ∃ α, E α ω ≠ (L ω : ZMod _)) ≤ J⁻¹ ^ 4) :
    dist (A.pushforwardEqRes P y) ((𝒥 P h₁ h₂).comb E fun q => if q.2 = (l, j) then 1 else 0) ≤ 2 * (Real.log J)⁻¹ ^ 5 := by
  have i1 : IsUniform (E ()) := (ModP.isUniform_eq_gt_iff.1 hE).1 ()
  obtain ⟨I, hI⟩ := i1.1.paired hL
  have oneVariableModPSystem : DependsOn (E ()) (I : Set CoordIdx) := fun _ _ e => congrArg Prod.fst (hI e)
  have d4 : DependsOn L (I : Set CoordIdx) := fun _ _ e => congrArg Prod.snd (hI e)
  have dep : DependsOn (fun ω => E () ω ≠ L ω) (I : Set CoordIdx) := fun _ _ e => by simp only [oneVariableModPSystem e, d4 e]
  refine h.2.2.2.2.2.2 P h₁ h₂ hP (E ()) I i1 (ModP.dependsOn_set_coordIdx_iff.1 oneVariableModPSystem) (ModP.dependsOn_set_coordIdx_iff.1 d4) ?_
  rw [← ModP.prOf_eq_prOf3 dep]
  exact (NSPred7.prOf_le_prOf fun ω hω => ⟨(), hω⟩).trans hat

open Classical in
theorem unit_fin_eq_gt (η : ℝ) (j : Fin n) :
    (fun q : Unit × Λ × Fin n => (Pi.single ((), j) 1 : Unit × Fin n → ℝ≥0) (q.1, q.2.2) * (ModP.lo η q.2.1).toNNReal) =
      ∑ l : Λ, (ModP.lo η l).toNNReal • fun q : Unit × Λ × Fin n => if q.2 = (l, j) then (1 : ℝ≥0) else 0 := by
  funext ⟨u, l, j'⟩
  rw [Finset.sum_apply, Finset.sum_eq_single l (fun l' _ ne => by simp [ne.symm]) (by simp)]
  by_cases e : j' = j <;> simp [e]

theorem le153 {t : ℝ} (ht : 3 ≤ t) (b : ℕ) {N : ℕ} (hN : (N : ℝ) ≤ 2 * t ^ 2) :
    N * (⌈t ^ b * (t + 2)⌉₊ + 1) ≤ ⌊t ^ (b + 5)⌋₊ := by
  have u : 1 ≤ t ^ b := one_le_pow₀ (by linarith)
  have ceil := (Nat.ceil_lt_add_one (show 0 ≤ t ^ b * (t + 2) by positivity)).le
  have eqGt23 : 2 * (t + 4) ≤ t ^ 3 := by nlinarith [mul_le_mul ht ht (by norm_num) (by linarith)]
  refine Nat.le_floor ?_
  push_cast
  calc (N : ℝ) * (⌈t ^ b * (t + 2)⌉₊ + 1) ≤ 2 * t ^ 2 * (t ^ b * (t + 4)) := by
        gcongr
        linarith
    _ = t ^ b * t ^ 2 * (2 * (t + 4)) := by ring
    _ ≤ t ^ b * t ^ 2 * t ^ 3 := by gcongr
    _ = t ^ (b + 5) := by ring

theorem LeMemZeroLt.rangeStep_and_integralIn_pow_add_and {c : ℝ} (hA : d.Struct65 c) {b : ℕ} {ζ} (h : LeMemZeroLt d b C J Λ ζ) (j : Fin n)
    (hz : C * Real.log J ≤ z) (hz' : z ≤ 2 * J) (size : ModP.Pred45 J z L) : ∃ y fn136 err,
      (A.RangeStepFinite y ∧ ProjLine.IntegralIn y ⌊Real.log J ^ (b + 5)⌋₊) ∧ MeanAbsAverageAbsLe d c b C J (pow2 J Λ) ζ j z L y fn136 err := by
  classical
  obtain ⟨ht, mem, card, 𝒥, hζ, h⟩ := h
  obtain ⟨hη, x2⟩ := zero_invPow_and_invPow_one ht
  have hΛ : ∀ l ∈ Λ, 0 ≤ ModP.lo (invPow J) l ∧ ModP.lo (invPow J) l ≤ Real.log J ^ b := fun l hl =>
    ⟨mul_nonneg (mem l hl).1.le (by linarith),
      le_trans (mul_le_mul_of_nonneg_left (by linarith) (mem l hl).1.le) (mem l hl).2⟩
  have hL := size.loc2
  choose y₀ x3 lift using fun l => h l j z L hz hz' size
  choose y₁ fin fn225 ht₁ imp2 using fun l : Λ =>
    rangeStep_and_integralIn_mul d (lift l).1 (lift l).aux241 (ModP.lo (invPow J) l).toNNReal
  have coe : ∀ l : Λ, ((ModP.lo (invPow J) l).toNNReal : ℝ) = ModP.lo (invPow J) l := fun l => Real.coe_toNNReal _ (hΛ l l.2).1
  simp only [coe] at fn225 ht₁
  set t := Real.log J
  have t₀ : 0 < t := by linarith
  have h6 : ((Finset.univ : Finset Λ).card : ℝ) ≤ 2 * t ^ 2 := by simpa using card
  have eq33 : ∀ {f : Λ → ℝ} {m : ℝ}, 0 ≤ m → (∀ l, f l ≤ m) → ∑ l, f l ≤ 2 * t ^ 2 * m := fun hm hf =>
    (Finset.sum_le_card_nsmul _ _ _ fun l _ => hf l).trans
      ((nsmul_eq_mul _ _).trans_le (mul_le_mul_of_nonneg_right h6 hm))
  have range := le153 ht b h6
  have floor : (⌊t ^ (b + 5)⌋₊ : ℝ) ≤ t ^ (b + 5) := Nat.floor_le (by positivity)
  obtain ⟨y, err, x4, sum⟩ := integralIn_card_mul_and d y₁ hA (r := ⌈t ^ b * (t + 2)⌉₊ + 1)
    (Nat.le_floor (by exact_mod_cast one_le_pow₀ (by linarith : 1 ≤ t))) fin
    (fun l => (fn225 l).aux217 (by gcongr; exact (hΛ l l.2).2)) Finset.univ range
  refine ⟨y, Finset.univ.biUnion x3, err, ⟨sum.fin, x4.aux217 range⟩, ?_, sum.zeroLeErr, fun T => ?_, ?_,
    fun P h₁ h₂ hP E hE hat => ?_⟩
  ·
    have one : ∀ l, |(y₁ l).average| ≤ 2 := fun l => by
      have := (RFiltration.abs_average_sub_average (NSAbsDivLam.totalOf_eq_one A) _ _).trans (imp2 l)
      rwa [RFiltration.smul_average_eq_mul, (lift l).2.1, mul_zero, sub_zero] at this
    rw [sum.mean]
    linarith [Finset.abs_sum_le_sum_abs (fun l => (y₁ l).average) Finset.univ, eq33 zero_le_two one]
  ·
    have one : ∀ l : Λ, d.D (y₁ l) - (1 + 3 / √t) * (j + 1) * (ModP.lo (invPow J) l ^ 2 * ModP.logRatio (invPow J)) * z ≤
        t ^ b * t ^ C := fun l => by
      linarith [ht₁ l, mul_le_mul_of_nonneg_left (lift l).2.2.2.2.1 (hΛ l l.2).1,
        mul_le_mul_of_nonneg_right (hΛ l l.2).2 (pow_pos t₀ C).le]
    have all := eq33 (by positivity) one
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.mul_sum,
      Finset.sum_coe_sort Λ fun l => ModP.lo (invPow J) l ^ 2 * ModP.logRatio (invPow J)] at all
    have mul_mul_add : (Finset.univ : Finset Λ).card * (2 * c * (⌊t ^ (b + 5)⌋₊ : ℝ) ^ 2) ≤
        2 * t ^ 2 * (2 * c * (t ^ (b + 5)) ^ 2) := by
      have := hA.nonneg
      gcongr
    linarith [sum.height T]
  ·
    have union : ((Finset.univ.biUnion x3).card : ℝ) ≤ ∑ l, ((x3 l).card : ℝ) := by
      exact_mod_cast Finset.card_biUnion_le
    refine union.trans ((eq33 (by positivity) fun l => (lift l).2.2.2.2.2.1).trans_eq ?_)
    change 2 * t ^ 2 * (t⁻¹ ^ 5 * _) = 2 * t⁻¹ ^ 3 * _
    field_simp
  ·
    have zero : (𝒥 P h₁ h₂).comb E 0 = 0 := by simpa using (𝒥 P h₁ h₂).smulEq2 E 0 0 hE
    have main := sum.red P ((𝒥 P h₁ h₂).comb E)
      (fun l => (ModP.lo (invPow J) l).toNNReal • fun q => if q.2 = (l, j) then (1 : ℝ≥0) else 0) zero
      fun u v => (𝒥 P h₁ h₂).add_eq_add E u v hE
    have one : ∀ l : Λ, dist (A.pushforwardEqRes P (y₁ l)) ((𝒥 P h₁ h₂).comb E
        ((ModP.lo (invPow J) l).toNNReal • fun q => if q.2 = (l, j) then (1 : ℝ≥0) else 0)) ≤
        2 + t ^ b * (2 * t⁻¹ ^ 5) := fun l => by
      have round := ((GlobalSystem.pushforwardEq P).dist_le_mul _ _).trans ((one_mul _).trans_le (imp2 l))
      have red := (lift l).truncMod hL h₁ h₂ (fun hb => hP (Finset.mem_biUnion.2 ⟨l, Finset.mem_univ l, hb⟩)) hE hat
      rw [(𝒥 P h₁ h₂).smulEq2 E _ _ hE]
      rw [GlobalSystem.pushforwardEq_smul_eq_smul] at round
      refine (dist_triangle _ _ _).trans (add_le_add round ?_)
      rw [MetricCone.dist_smul_eq_mul_dist, coe]
      exact mul_le_mul (hΛ l l.2).2 red dist_nonneg (by positivity)
    have sub5 : (Finset.univ : Finset Λ).card * √(8 * (⌊t ^ (b + 5)⌋₊ : ℝ) * err P) ≤
        2 * t ^ 2 * √(8 * t ^ (b + 5) * err P) := by
      have := sum.zeroLeErr P
      gcongr
    rw [(hζ P h₁ h₂).2, eq21, unit_fin_eq_gt]
    linarith [eq33 (by positivity) one]

end CoreLib.NSAbsFinEq.NSEq21
