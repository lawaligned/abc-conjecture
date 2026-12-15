import Arithmetic.Assembly.FactPrimeFintype

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.Assembly
open CoreLib
open CoreLib.JetTheory.TransferProp (Struct20 Def2 Struct39 mulSum add2 measurable_mulSum)
open CoreLib.JetTheory.Jet (VarT)

section Sec15
variable {B : Type} (P : Struct39)

private theorem sub_le_and_lt {ω : Def2 B} (h : ω ∈ P.interAbsZero) (β : B) :
    P.y ω β - P.Δ ≤ (ω β).2 ∧ (ω β).2 < P.y ω β := by
  simp only [Struct39.interAbsZero, Struct39.absLeAdd, Set.mem_inter_iff, Set.mem_ofPred_eq] at h
  have fn94 := (h.1 β)
  simp only [Struct39.y, add2] at fn94 ⊢
  constructor <;> linarith [fn94.1, fn94.2]

private theorem interAbs_set_def_subset_absLe : (P.interAbsZero : Set (Def2 B)) ⊆ P.absLeAddAndZero := by
  intro ω h
  simp only [Struct39.interAbsZero, Struct39.absLeAdd, Set.mem_inter_iff, Set.mem_ofPred_eq] at h
  exact fun β => ⟨(h.1 β).1, (h.2 β).1⟩

private theorem measurableSet_def_abs_sub [Finite B] (τ : B → ℝ) (r : ℝ) :
    MeasurableSet {ω : Def2 B | ∀ β, |P.y ω β - τ β| ≤ r} := by
  have := Fintype.ofFinite B
  rw [Set.ofPred_forall]
  exact MeasurableSet.iInter fun β =>
    measurableSet_le (continuous_abs.measurable.comp
      (((measurable_pi_apply β).comp P.measurable_def_imp).sub_const _)) measurable_const

end Sec15

variable {p : ℕ} {ι : Type} [Fintype ι] {dep : ι → ℕ}

private theorem sumOne_one_eq_sum (t : VarT dep → ℕ) : sumOneMul p 1 t = ∑ β, divPowOne p t β := by
  simp [sumOneMul]

private theorem mul_card_varT_dep_add_card_varT [Fact p.Prime] [DecidableEq ι] {n : ℕ} {a e σ : ℝ} (scale : StructImpEq)
    (S : DepthZeroLt p dep n a e σ) :
    3 * (Fintype.card (VarT dep) : ℝ) +
        Fintype.card (VarT dep) * (fn110 (Fintype.card (VarT dep)) n a e σ).Δ ≤
      e * (fn110 (Fintype.card (VarT dep)) n a e σ).N ∧
    0 ≤ (Fintype.card (VarT dep) : ℝ) * (fn110 (Fintype.card (VarT dep)) n a e σ).Δ ∧
    (fn110 (Fintype.card (VarT dep)) n a e σ).N ≤ (fn110 (Fintype.card (VarT dep)) n a e σ).R := by
  obtain ⟨h80, -, h2, x2, -, -, x3, -⟩ := scale _ n a e σ _ S.sizes rfl
  have hb : (1 : ℝ) ≤ Fintype.card (VarT dep) := by exact_mod_cast S.sizes.blocks
  have hn : (1 : ℝ) ≤ n := by exact_mod_cast S.sizes.order
  have hR : (fn110 (Fintype.card (VarT dep)) n a e σ).R = σ ^ 2 := rfl
  have hΔ : 3 ≤ (fn110 (Fintype.card (VarT dep)) n a e σ).Δ := by linarith
  have hσ : 1 ≤ σ := by nlinarith [one_le_mul_of_one_le_of_one_le hb hn]
  refine ⟨?_, by positivity, ?_⟩
  · nlinarith [mul_le_mul_of_nonneg_left hΔ (by linarith : (0 : ℝ) ≤ Fintype.card (VarT dep))]
  · rw [hR]
    nlinarith

private theorem sub_mul_card_varT {P : Struct39} {t : VarT dep → ℕ} {ω : Def2 (VarT dep)} (hO : ω ∈ P.absLeInterAbs)
    (hg : ω ∈ P.interAbsZero) (hω : ∀ β, |P.y ω β - divPowOne p t β| ≤ 3) :
    P.N - 3 * Fintype.card (VarT dep) ≤ sumOneMul p 1 t := by
  obtain ⟨-, x2⟩ := hO
  have hsum : P.N ≤ ∑ β, (ω β).2 := by
    rcases x2 with ⟨β, hβ⟩ | h
    · simp only [Struct39.interAbsZero, Struct39.absLeAdd, Set.mem_inter_iff, Set.mem_ofPred_eq] at hg
      exact absurd hβ (not_le.2 (hg.1 β).2)
    · exact h
  have key : ∑ β, ((ω β).2 - 3) ≤ ∑ β, divPowOne p t β := Finset.sum_le_sum fun β _ => by
    linarith [(sub_le_and_lt P hg β).2, (abs_le.1 (hω β)).2]
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at key
  rw [sumOne_one_eq_sum]
  linarith

theorem structImp7 : StructImpImpFactPrimeDefEq := by
  intro scale p _ ι _ _ dep n a e σ S
  obtain ⟨x2, x3, x4⟩ := mul_card_varT_dep_add_card_varT scale S
  have he := S.sizes.field32.1
  set P := fn110 (Fintype.card (VarT dep)) n a e σ
  have hO : ∀ {t : VarT dep → ℕ} {ω : Def2 (VarT dep)}, ω ∈ P.absLeInterAbs → ω ∈ P.interAbsZero →
      (∀ β, |P.y ω β - divPowOne p t β| ≤ 3) → (1 - e) * P.N ≤ sumOneMul p 1 t :=
    fun hO hg hω => by linarith [sub_mul_card_varT (p := p) hO hg hω]
  have h6 := P.measurableSet_absLe_set_def2 (B := VarT dep)
  have h8 := P.measurableSet_absLe_set_def (B := VarT dep)
  have x5 := P.measurableSet_interAbs_set_def (B := VarT dep)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · refine S.X.C.le174 (h6.diff x5) h8
      (LE.le.eventuallySubset fun ω ⟨hM, hg⟩ => ⟨hM, ?_⟩)
    by_contra h9
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_exists, not_le] at h9
    refine hg ⟨fun β => ⟨(hM β).1, h9.1 β⟩, fun β => ⟨(hM β).2, ?_⟩⟩
    have := Finset.single_le_sum (f := fun β => (ω β).2) (fun β _ => (hM β).2) (Finset.mem_univ β)
    linarith [h9.2]
  · exact S.X.C.le174 h8 h6 Set.inter_subset_left.eventuallyLE
  · refine S.Z.G.le245 fun t ht => (S.Z.L.le_lift t).trans (S.Z.L.mono ?_)
    refine S.X.C.le174 (x5.inter (measurableSet_def_abs_sub _ _ _)) h8
      (LE.le.eventuallySubset fun ω ⟨hg, hω⟩ => ⟨interAbs_set_def_subset_absLe _ hg, .inr ?_⟩)
    have key : ∑ β, (divPowOne p t β - (3 + P.Δ)) ≤ ∑ β, (ω β).2 :=
      Finset.sum_le_sum fun β _ => by
        linarith [(sub_le_and_lt _ hg β).1, (abs_le.1 (hω β)).1]
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at key
    have ht' : (1 + e) * P.N ≤ ∑ β, divPowOne p t β := by
      simpa [sumOne_one_eq_sum] using ht
    change P.N ≤ ∑ β, (ω β).2
    nlinarith
  · exact (S.Z.L.lift_le _ h8).trans
      (S.Z.G.aux_le_aux fun t ⟨ω, ⟨h9, hg⟩, hω⟩ _ => hO h9 hg hω)
  · intro w γ hw
    have h10 : MeasurableSet {ω : Def2 (VarT dep) | γ * P.N ≤ mulSum 0 (fun β => w β.1.1) ω} :=
      measurableSet_le measurable_const (measurable_mulSum _ _)
    have h11 : fn158 S.X.toStruct20 P (.c w γ) =
        S.X.C.cell (P.absLeAddAndZero ∩ {ω | γ * P.N ≤ mulSum 0 (fun β => w β.1.1) ω} ∪ P.absLeInterAbs) := by
      rw [fn158, S.X.zeroEqCell, Struct20.M, Struct20.Alg, ← S.X.C.measurableSetImpMeasurableSet _ _ h6 h10,
        ← S.X.C.measurableSetImpMeasurableSetImpCell _ _ (h6.inter h10) h8]
    rw [h11]
    refine (S.Z.L.lift_le _ ((h6.inter h10).union h8)).trans
      (S.Z.G.aux_le_aux fun t ⟨ω, ⟨hE, hg⟩, hω⟩ _ => ?_)
    rcases hE with ⟨-, hγ⟩ | h9
    · refine .inl ?_
      simp only [Set.mem_ofPred_eq, mulSum, Pi.zero_apply, NNReal.coe_zero, zero_mul, zero_add] at hγ
      have key : ∑ β, ((w β.1.1 : ℝ) * (ω β).2 - 3) ≤ ∑ β, (w β.1.1 : ℝ) * divPowOne p t β :=
        Finset.sum_le_sum fun β _ => by
          have h0 : (0 : ℝ) ≤ w β.1.1 := (w β.1.1).2
          have h1 : (w β.1.1 : ℝ) ≤ 1 := by exact_mod_cast hw β.1.1
          have hc : (ω β).2 - 3 ≤ divPowOne p t β := by
            linarith [(sub_le_and_lt _ hg β).2, (abs_le.1 (hω β)).2]
          nlinarith [mul_le_mul_of_nonneg_left hc h0]
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at key
      change _ ≤ sumOneMul p (fun l => (w l : ℝ)) t
      simp only [sumOneMul]
      nlinarith
    · exact .inr (hO h9 hg hω)

end Arithmetic2.Assembly
