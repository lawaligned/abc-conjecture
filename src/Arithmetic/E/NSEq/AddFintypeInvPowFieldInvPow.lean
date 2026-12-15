import Arithmetic.CoreLib.NSAbsFinEq.ZModIsUniformEqGtOfExistsUnit
import Arithmetic.CoreLib.JetTheory.AddFintypeLamStruct
import Arithmetic.NSDef.FinsetMemPow

section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section

namespace Arithmetic2.E.NSEq14
open CoreLib CoreLib.NSAbsFinEq CoreLib.NSAbsFinEq.NSEq21 MetricCone

abbrev invPow (t : ℝ) : ℝ := t⁻¹ ^ 2
theorem zero_invPow_and_invPow_one {t : ℝ} (h : 3 ≤ t) : 0 < invPow t ∧ invPow t < 1 / 4 := by
  refine ⟨by positivity, ?_⟩
  rw [invPow, inv_pow, inv_lt_comm₀ (by positivity) (by norm_num)]
  nlinarith
abbrev fn289 (b : ℕ) (t : ℝ) : ℕ := ⌈t ^ b⌉₊
theorem pow_le5 {b : ℕ} {t : ℝ} : t ^ b ≤ fn289 b t := Nat.le_ceil _
abbrev PrimesPowLeImpLe (A : GlobalSystem) (n : ℕ) (J t : ℝ) (Λ : Finset ℝ) : Type 1 :=
  ∀ p : Nat.Primes, J ^ 10 ≤ (p : ℕ) → (p : ℕ) ≤ 2 * J ^ 10 → ModP.CombFintypeImp (p := p) (A.res p) n (invPow t) Λ

variable {A : GlobalSystem} (d : DegreeFn A) {n : ℕ} {J t : ℝ} {Λ : Finset ℝ} (𝒥 : PrimesPowLeImpLe A n J t Λ)

open Classical in
def Eq20 (C : ℕ) (l : Λ) (j : Fin n) (z : ℝ) (L : Omega → ℤ) (y : A.M.F) (fn136 : Finset ℕ) : Prop :=
  A.RangeStepFinite y ∧ y.average = 0 ∧ y.step (t + 2) = ⊥ ∧ y.step (-(t + 2)) = ⊤ ∧
    d.D y ≤ (1 + 3 / √t) * (j + 1) * ModP.lo (invPow t) l * ModP.logRatio (invPow t) * z + t ^ C ∧
    (fn136.card : ℝ) ≤ t⁻¹ ^ 5 * fn268 J ∧
    ∀ (p : Nat.Primes) h h', p.1 ∉ fn136 → ∀ (E : Omega → ZMod ((p : ℕ) ^ n)) (I : Finset CoordIdx), IsUniform E →
      VarT.Supported (Setoid.ker E) I → VarT.Supported (Setoid.ker L) I → ModP.prOfImpFinSize I (fun ω => E ω ≠ L ω) ≤ J⁻¹ ^ 4 →
      dist (A.pushforwardEqRes p y) ((𝒥 p h h').comb (fun _ : Unit => E) fun q => if q.2 = (l, j) then 1 else 0) ≤
        2 * t⁻¹ ^ 5

abbrev pow2 (t : ℝ) (Λ : Finset ℝ) : ℝ := ∑ l ∈ Λ, ModP.lo (invPow t) l ^ 2 * ModP.logRatio (invPow t)
abbrev sumMemInvPowMulLogRatio (t : ℝ) (Λ : Finset ℝ) : ℝ := ∑ l ∈ Λ, ModP.lo (invPow t) l * ModP.logRatio (invPow t)

structure LeMemZeroLt (b C : ℕ) (J t : ℝ) (Λ : Finset ℝ) (ζ : ∀ P : Nat.Primes, Struct71 (p := P) (A.res P) n) : Prop where
  field167 : 3 ≤ t
  mem : ∀ l ∈ Λ, 0 < l ∧ ModP.upperEnd (invPow t) l ≤ t ^ b
  card : (Λ.card : ℝ) ≤ 2 * t ^ 2
  eq32 : ∃ 𝒥 : PrimesPowLeImpLe A n J t Λ, (∀ P h h', (𝒥 P h h').FinOmegaImp ∧ @ζ P = @eq21 _ _ _ _ _ _ _ (𝒥 P h h')) ∧
    ∀ (l : Λ) (j : Fin n) (z : ℝ) (L : Omega → ℤ), C * t ≤ z → z ≤ 2 * J → ModP.Pred45 J z L →
      ∃ y fn136, Eq20 d 𝒥 C l j z L y fn136

structure MeanAbsAverageAbsLe (c : ℝ) (b C : ℕ) (J t κ : ℝ) (ζ : ∀ P : Nat.Primes, Struct71 (p := P) (A.res P) n) (j : Fin n) (z : ℝ)
    (L : Omega → ℤ) (y : A.M.F) (fn136 : Finset ℕ) (err : Nat.Primes → ℝ) : Prop where
  mean : |y.average| ≤ 4 * t ^ 2
  zeroLeErr : ∀ P, 0 ≤ err P
  height : ∀ T : Finset Nat.Primes, d.D y + ∑ P ∈ T, err P * Real.log P ≤
    (1 + 3 / √t) * (j + 1) * κ * z +
      2 * t ^ 2 * (t ^ b * t ^ C + 2 * c * (t ^ (b + 5)) ^ 2)
  cardLeMulInv : (fn136.card : ℝ) ≤ 2 * t⁻¹ ^ 3 * fn268 J
  red : ∀ P : Nat.Primes, J ^ 10 ≤ (P : ℕ) → (P : ℕ) ≤ 2 * J ^ 10 → P.1 ∉ fn136 →
    ∀ E : Unit → Omega → ZMod ((P : ℕ) ^ n), (IsUniform fun ω α => E α ω) →
    (prOf fun ω => ∃ α, E α ω ≠ (L ω : ZMod _)) ≤ J⁻¹ ^ 4 → dist (A.pushforwardEqRes P y) (ζ P E (Pi.single ((), j) 1)) ≤
      2 * t ^ 2 * (2 + t ^ b * (2 * t⁻¹ ^ 5) + √(8 * t ^ (b + 5) * err P))

variable {d 𝒥} {C : ℕ} {l : Λ} {j : Fin n} {z : ℝ} {L : Omega → ℤ} {y : A.M.F} {fn136 : Finset ℕ}

theorem Eq20.aux241 (h : Eq20 d 𝒥 C l j z L y fn136) : y.Eq5 (t + 2) :=
  ⟨fun _ ha => top_le_iff.1 (h.2.2.2.1.ge.trans (y.anti ha)),
    fun _ ha => le_bot_iff.1 ((y.anti ha.le).trans h.2.2.1.le)⟩

open Classical in
theorem Eq20.truncMod (h : Eq20 d 𝒥 C l j z L y fn136) (hL : Loc L) {P : Nat.Primes} (h₁ h₂) (hP : P.1 ∉ fn136)
    {E : Unit → Omega → ZMod ((P : ℕ) ^ n)} (hE : IsUniform fun ω α => E α ω)
    (hat : (prOf fun ω => ∃ α, E α ω ≠ (L ω : ZMod _)) ≤ J⁻¹ ^ 4) :
    dist (A.pushforwardEqRes P y) ((𝒥 P h₁ h₂).comb E fun q => if q.2 = (l, j) then 1 else 0) ≤ 2 * t⁻¹ ^ 5 := by
  have i1 : IsUniform (E ()) := (ModP.isUniform_eq_gt_iff.1 hE).1 ()
  obtain ⟨I, hI⟩ := i1.1.paired hL
  have oneVariableModPSystem : DependsOn (E ()) (I : Set CoordIdx) := fun _ _ e => congrArg Prod.fst (hI e)
  have d4 : DependsOn L (I : Set CoordIdx) := fun _ _ e => congrArg Prod.snd (hI e)
  have dep : DependsOn (fun ω => E () ω ≠ L ω) (I : Set CoordIdx) := fun _ _ e => by simp only [oneVariableModPSystem e, d4 e]
  refine h.2.2.2.2.2.2 P h₁ h₂ hP (E ()) I i1 (ModP.dependsOn_set_coordIdx_iff.1 oneVariableModPSystem) (ModP.dependsOn_set_coordIdx_iff.1 d4) ?_
  rw [← ModP.prOf_eq_prOf3 dep]
  exact (NSPred7.prOf_le_prOf fun ω hω => ⟨(), hω⟩).trans hat

theorem LeMemZeroLt.rangeStep_and_integralIn_pow_add_and {c : ℝ} (hA : d.Struct65 c) {b : ℕ} {ζ} (h : LeMemZeroLt d b C J t Λ ζ) (j : Fin n)
    (hz : C * t ≤ z) (hz' : z ≤ 2 * J) (size : ModP.Pred45 J z L) : ∃ y fn136 err,
      (A.RangeStepFinite y ∧ ProjLine.IntegralIn y ⌊t ^ (b + 5)⌋₊) ∧ MeanAbsAverageAbsLe d c b C J t (pow2 t Λ) ζ j z L y fn136 err := by
  classical
  obtain ⟨ht, mem, card, 𝒥, hζ, h⟩ := h
  obtain ⟨hη, x2⟩ := zero_invPow_and_invPow_one ht
  have hΛ : ∀ l ∈ Λ, 0 ≤ ModP.lo (invPow t) l ∧ ModP.lo (invPow t) l ≤ t ^ b := fun l hl =>
    ⟨mul_nonneg (mem l hl).1.le (by linarith),
      le_trans (mul_le_mul_of_nonneg_left (by linarith) (mem l hl).1.le) (mem l hl).2⟩
  have hL := size.loc2
  choose y₀ x3 lift using fun l => h l j z L hz hz' size
  choose y₁ fin fn225 ht₁ imp2 using fun l : Λ =>
    rangeStep_and_integralIn_mul d (lift l).1 (lift l).aux241 (ModP.lo (invPow t) l).toNNReal
  have coe : ∀ l : Λ, ((ModP.lo (invPow t) l).toNNReal : ℝ) = ModP.lo (invPow t) l := fun l => Real.coe_toNNReal _ (hΛ l l.2).1
  simp only [coe] at fn225 ht₁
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
    have one : ∀ l : Λ, d.D (y₁ l) - (1 + 3 / √t) * (j + 1) * (ModP.lo (invPow t) l ^ 2 * ModP.logRatio (invPow t)) * z ≤
        t ^ b * t ^ C := fun l => by
      linarith [ht₁ l, mul_le_mul_of_nonneg_left (lift l).2.2.2.2.1 (hΛ l l.2).1,
        mul_le_mul_of_nonneg_right (hΛ l l.2).2 (pow_pos t₀ C).le]
    have all := eq33 (by positivity) one
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.mul_sum,
      Finset.sum_coe_sort Λ fun l => ModP.lo (invPow t) l ^ 2 * ModP.logRatio (invPow t)] at all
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
      (fun l => (ModP.lo (invPow t) l).toNNReal • fun q => if q.2 = (l, j) then (1 : ℝ≥0) else 0) zero
      fun u v => (𝒥 P h₁ h₂).add_eq_add E u v hE
    have one : ∀ l : Λ, dist (A.pushforwardEqRes P (y₁ l)) ((𝒥 P h₁ h₂).comb E
        ((ModP.lo (invPow t) l).toNNReal • fun q => if q.2 = (l, j) then (1 : ℝ≥0) else 0)) ≤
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

open CoreLib.JetTheory CoreLib.JetTheory.NSAddFintypeLam in
theorem addFintype_invPow_field_invPow {b : ℕ} {θ : ℝ} (h0 : 1 / 2 ≤ θ) (h1 : θ < 1) (hb : 3 ≤ b) (ht : 3 ≤ t)
    (small : 3 * invPow t < 1 - θ) (range : t ^ b ≤ J) (tendstoAtTop : 2 ≤ J)
    (eq32 : Arithmetic2.NSDef.FinsetMemPow d (fun p _ _ _ 𝒥 => NonemptyImpMem (p := p) 𝒥) n 10 2 b C J t) :
    ∃ ζ ζ' : ∀ P : Nat.Primes, Struct71 (p := P) (A.res P) n, LeMemZeroLt d b C J t (field24 θ (invPow t) (t ^ b)) ζ ∧
      ∀ P : Nat.Primes, J ^ 10 ≤ (P : ℕ) → (P : ℕ) ≤ 2 * J ^ 10 →
        AddFintypeLamStruct (invPow t) (field24 θ (invPow t) (t ^ b)) (fn289 b t) (ζ' P) (ζ P) := by
  classical
  obtain ⟨hη, x2⟩ := zero_invPow_and_invPow_one ht
  have hL : 0 < t ^ b := by positivity
  have mem := div_le_and_upperEnd h0 h1 hη x2 hL
  have pos : ∀ l ∈ field24 θ (invPow t) (t ^ b), 0 < l := fun l hl => (half_pos hL).trans_le (mem l hl).1
  obtain ⟨𝒥, hKN, lifts⟩ := eq32 (field24 θ (invPow t) (t ^ b)) (fun l hl => ⟨(mem l hl).1,
    le_trans (le_mul_of_one_le_right (pos l hl).le (by linarith)) (mem l hl).2⟩) (upperEnd_le h0 hη x2 hL)
  have low : 27 ≤ t ^ b :=
    le_trans (by norm_num) ((pow_le_pow_left₀ (by norm_num) ht 3).trans (pow_le_pow_right₀ (by linarith) hb))
  have high : 2 * t ^ b ≤ J ^ 10 := by
    nlinarith [pow_le_pow_right₀ (by linarith : 1 ≤ J) (by norm_num : 2 ≤ 10)]
  choose ζ' field38 using fun (P : Nat.Primes) (h : J ^ 10 ≤ (P : ℕ) ∧ (P : ℕ) ≤ 2 * J ^ 10) =>
    addFintype2 (hKN P h.1 h.2).2 hη.le (field_nonempty h0 h1 hη x2 hL small)
      (window_subset_iooDiv h0 h1 hη x2 low (high.trans h.1)) (field_card_mul_logRatio h0 h1 hη x2) (lam := (fn289 b t))
      fun l hl => (mem l hl).2.trans pow_le5
  refine ⟨fun P => if h : J ^ 10 ≤ (P : ℕ) ∧ (P : ℕ) ≤ 2 * J ^ 10 then eq21 (𝒥 P h.1 h.2) else fun _ _ => 0,
    fun P => if h : J ^ 10 ≤ (P : ℕ) ∧ (P : ℕ) ≤ 2 * J ^ 10 then ζ' P h else fun _ _ => 0,
    ⟨ht, fun l hl => ⟨pos l hl, (mem l hl).2⟩, (field_card_le_div h0 h1 hη x2).trans_eq ?_, 𝒥,
      fun P h h' => ⟨(hKN P h h').1, ?_⟩, lifts⟩, fun P h h' => ?_⟩
  · rw [invPow, inv_pow, div_inv_eq_mul]
  · funext σ _
    exact dite_eq_left ⟨h, h'⟩
  · refine (field38 P ⟨h, h'⟩).congr ?_ ?_ <;> funext σ _ <;> exact dite_eq_left ⟨h, h'⟩

end Arithmetic2.E.NSEq14
