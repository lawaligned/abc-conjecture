import Arithmetic.Assembly.FactPrimeFintype

open MeasureTheory
open scoped BigOperators
noncomputable section
namespace Arithmetic2.Assembly
open CoreLib CoreLib.FinSystem CoreLib.LatticeSystem
open CoreLib.JetTheory.TransferProp (Fpbar Struct39 Struct20 one11 fn61)
open CoreLib.JetTheory.Jet (VarT)

section Chain
variable {K : Type} [Field K] {M : FinSystem.{0} K} {κ : Type} [DecidableEq κ]

private theorem dimOf_oneComap_map_prod (V : Finset κ → M.Sub Unit) (f : κ → M.toLatticeSystem.carrierEqAbsExistsMemMul_mem') (c : ℝ)
    (short : ∀ I β, β ∉ I → dimOf (V I ⊓ Sub.oneComapCompLeft (f β) ⊥) ≤ c)
    (eq71 : ∀ I β, β ∉ I → (V I).mapEnd (f β) ≤ V (insert β I)) :
    ∀ l : List κ, l.Nodup → ∀ I, (∀ β ∈ l, β ∉ I) →
      dimOf (V I ⊓ Sub.oneComapCompLeft (l.map f).prod ⊥) ≤ l.length * c ∧
        (V I).mapEnd (l.map f).prod ≤ V (I ∪ l.toFinset)
  | [], _, I, _ => by
    have bot : Sub.oneComapCompLeft (1 : M.toLatticeSystem.carrierEqAbsExistsMemMul_mem') (⊥ : M.Sub Unit) = ⊥ :=
      le_bot_iff.1 ((Sub.mapEnd_one_eq _).ge.trans ((Sub.galoisConnection_mapEnd_eq_oneComap _).l_u_le _))
    simp [bot, dimOf_bot_sub_eq, Sub.mapEnd_one_eq]
  | β :: l, hl, I, hI => by
    obtain ⟨x2, hl⟩ := List.nodup_cons.1 hl
    obtain ⟨ih₁, ih₂⟩ :=
      dimOf_oneComap_map_prod V f c short eq71 l hl I fun β' h => hI β' (List.mem_cons_of_mem _ h)
    have hβ : β ∉ I ∪ l.toFinset := by
      simp only [Finset.mem_union, List.mem_toFinset, not_or]
      exact ⟨hI β List.mem_cons_self, x2⟩
    rw [List.map_cons, List.prod_cons]
    refine ⟨?_, ?_⟩
    · rw [dimOf_eq_dimOf_mapEnd_sub_add_dimOf (l.map f).prod, List.length_cons, Nat.cast_succ, add_one_mul, add_comm _ c]
      refine add_le_add ((dimOf_le_dimOf2 (le_inf ?_ ?_)).trans (short _ β hβ))
        ((dimOf_le_dimOf2 (inf_le_inf_right _ inf_le_left)).trans ih₁)
      · exact (Sub.mapEnd_le_mapEnd _ inf_le_left).trans ih₂
      · refine (Sub.galoisConnection_mapEnd_eq_oneComap _).le_u ?_
        rw [← Sub.mapEnd_mul_eq_mapEnd]
        exact (Sub.galoisConnection_mapEnd_eq_oneComap _).l_le inf_le_right
    · rw [Sub.mapEnd_mul_eq_mapEnd, List.toFinset_cons, Finset.union_insert]
      exact (Sub.mapEnd_le_mapEnd _ ih₂).trans (eq71 _ β hβ)
end Chain

section Shift
variable {p : ℕ} [Fact p.Prime] {ι : Type} [DecidableEq ι] {dep : ι → ℕ}

private theorem pow_mul_eq_add_smul_single_one (Z : FinSystemZeroFpbarVarTDep p dep) (β : VarT dep) (k : ℕ) (t : VarT dep → ℕ) :
    Z.ν β ^ k * Z.G.π t = Z.G.π (t + k • Pi.single β 1) * Z.ν β ^ k := by
  induction k generalizing t with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, mul_assoc, Z.eq71, ← mul_assoc, ih, mul_assoc, succ_nsmul, add_assoc,
      add_comm (Pi.single β 1)]

private theorem aux_abs_divPow_sub (Z : FinSystemZeroFpbarVarTDep p dep) (h : ℕ) (lo hi : ℝ)
    (I : Finset (VarT dep)) (β : VarT dep) (hβ : β ∉ I) :
    (Z.G.aux36 {t | ∀ β', divPowOne p t β' - (if β' ∈ I then (h : ℝ) else 0) ∈ Set.Ico lo hi}).mapEnd
        (Z.ν β ^ (p ^ β.1.2 * h)) ≤
      Z.G.aux36 {t | ∀ β',
        divPowOne p t β' - (if β' ∈ insert β I then (h : ℝ) else 0) ∈ Set.Ico lo hi} := by
  refine (Z.G.aux_mapEnd_le_aux4 (φ := fun t => t + (p ^ β.1.2 * h) • Pi.single β 1)
    (fun t => ?_) _).trans (Z.G.aux_le_aux ?_)
  · rw [pow_mul_eq_add_smul_single_one, mul_assoc, pow_mul_eq_add_smul_single_one, ← mul_assoc, Z.G.idem]
  · rintro _ ⟨t, ht, rfl⟩ - β'
    have hp : ((p : ℝ) ^ β.1.2) ≠ 0 :=
      pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)
    rcases eq_or_ne β' β with rfl | x2
    · have e : divPowOne p (t + (p ^ β'.1.2 * h) • Pi.single β' 1) β' = divPowOne p t β' + h := by
        simp only [divPowOne, Pi.add_apply, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one]
        push_cast
        field_simp
      have h₀ : divPowOne p t β' - (if β' ∈ I then (h : ℝ) else 0) ∈ Set.Ico lo hi := ht β'
      simp only [hβ, ↓reduceIte, sub_zero] at h₀
      change divPowOne p (t + (p ^ β'.1.2 * h) • Pi.single β' 1) β' - _ ∈ _
      simpa only [e, Finset.mem_insert_self, ↓reduceIte, add_sub_cancel_right] using h₀
    · have e : divPowOne p (t + (p ^ β.1.2 * h) • Pi.single β 1) β' = divPowOne p t β' := by
        simp [divPowOne, Pi.single_eq_of_ne x2]
      change divPowOne p (t + (p ^ β.1.2 * h) • Pi.single β 1) β' - _ ∈ _
      simp only [e, Finset.mem_insert, x2, false_or]
      exact ht β'
end Shift

theorem structImp4 : StructImpImpFintypeDecidableImpFactPrime := by
  intro _ box block p _ ι _ _ dep n a e σ S
  set P := fn110 (Fintype.card (VarT dep)) n a e σ
  obtain ⟨v, fn94, h6, x2, htail⟩ := box ι dep n a e σ P (fun l => (S.depth l).2) S.sizes rfl
  have hv₀ : 0 ≤ v := by
    refine le_trans ?_ fn94
    have : 0 ≤ prodVarTExp dep n a e := by
      unfold prodVarTExp
      exact div_nonneg (Finset.prod_nonneg fun _ _ => by positivity) zero_le_two
    linarith
  set E := P.interAbsZero ∩ {ω | ∀ β, P.Δ + 6 ≤ P.y ω β ∧ P.y ω β < 2 * P.Δ}
  have hE : MeasurableSet E := by
    have := P.measurable_def_imp (B := VarT dep)
    refine P.measurableSet_interAbs_set_def.inter ?_
    measurability
  have h8 : (fn61 (one11 dep) (σ ^ 2)).real E ≤ dimOf (S.Z.L.lift (S.X.C.cell E)) := by
    have dimOfUnitInclude : E ∩ P.absLeAddAndZero = E :=
      Set.inter_eq_left.2 fun ω hω β => ⟨(hω.1.1 β).1, (hω.1.2 β).1⟩
    have h9 : E ∩ (P.absLeAddAndZero \ P.interAbsZero) = ∅ :=
      Set.eq_empty_of_forall_notMem fun ω hω => hω.2.2 hω.1.1
    have cell : dimOf (S.X.C.cell E) = (fn61 (one11 dep) (σ ^ 2)).real E := by
      rw [← S.X.law]
      exact S.X.C.measurableSetImpCell E hE
    have len := (S.Z.L.length (S.X.C.cell E)).1
    rw [Struct20.M, Struct20.fn272, ← S.X.C.measurableSetImpMeasurableSet _ _ hE P.measurableSet_absLe_set_def2,
      ← S.X.C.measurableSetImpMeasurableSet _ _ hE (P.measurableSet_absLe_set_def2.diff P.measurableSet_interAbs_set_def), dimOfUnitInclude, h9,
      S.X.C.cell_empty_eq_bot, dimOf_bot_sub_eq, sub_zero, cell] at len
    linarith
  have h10 : v ≤ dimOf (S.Z.box (P.Δ + 3) (2 * P.Δ + 3)) := by
    refine h6.trans (h8.trans (dimOf_le_dimOf2 ((S.Z.L.lift_le _ hE).trans (S.Z.G.aux_le_aux ?_))))
    rintro t ⟨ω, ⟨⟨-, hω⟩, -⟩, hd⟩ - β
    have imp2 := abs_le.1 (hd β)
    have x3 := hω β
    constructor <;> linarith
  let V : Finset (VarT dep) → S.Z.N.Sub Unit := fun I => S.Z.G.aux36 {t | ∀ β',
    divPowOne p t β' - (if β' ∈ I then (⌈P.N⌉₊ : ℝ) else 0) ∈ Set.Ico (P.Δ + 3) (2 * P.Δ + 3)}
  let c := Real.exp (-(a - 1) ^ 2 / 4) * (3 * v) +
    (fn61 (one11 dep) (σ ^ 2)).real {ω | ∃ β', P.R ≤ (ω β').2} + 1 / (2 * σ)
  have short : ∀ I β, β ∉ I →
      dimOf (V I ⊓ Sub.oneComapCompLeft (S.Z.ν β ^ (p ^ β.1.2 * ⌈P.N⌉₊)) ⊥) ≤ c :=
    fun I β hβ => (block p ι dep n a e σ S I β hβ).trans
      (add_le_add (add_le_add
        (mul_le_mul_of_nonneg_left (x2 I) (Real.exp_pos _).le) le_rfl) le_rfl)
  have chain := (dimOf_oneComap_map_prod V (fun β => S.Z.ν β ^ (p ^ β.1.2 * ⌈P.N⌉₊)) c short
    (fun I β hβ => aux_abs_divPow_sub S.Z.toFinSystemZeroFpbarVarTDep _ _ _ I β hβ) _
    (Finset.nodup_toList Finset.univ) ∅ (by simp)).1
  have h11 : dimOf (S.Z.box (P.Δ + 3) (2 * P.Δ + 3) ⊓ S.Z.kernel ⌈P.N⌉₊) ≤
      Fintype.card (VarT dep) * c := by
    have box2 : S.Z.box (P.Δ + 3) (2 * P.Δ + 3) ≤ V ∅ := by
      refine S.Z.G.aux_le_aux fun t ht _ β' => ?_
      simpa using ht β'
    refine (dimOf_le_dimOf2 (inf_le_inf_right _ box2)).trans (chain.trans_eq ?_)
    rw [Finset.length_toList, Finset.card_univ]
  have hx : Real.exp (-(a - 1) ^ 2 / 4) * (6 * Fintype.card (VarT dep)) ≤ 1 := by
    calc Real.exp (-(a - 1) ^ 2 / 4) * (6 * Fintype.card (VarT dep))
        ≤ Real.exp (-(a - 1) ^ 2 / 4) * Real.exp ((a - 1) ^ 2 / 4) :=
          mul_le_mul_of_nonneg_left S.sizes.tail.2 (Real.exp_pos _).le
      _ = 1 := by rw [← Real.exp_add]; ring_nf; exact Real.exp_zero
  have hb : (0 : ℝ) ≤ Fintype.card (VarT dep) := Nat.cast_nonneg _
  have h₁ : (Fintype.card (VarT dep) : ℝ) * (Real.exp (-(a - 1) ^ 2 / 4) * (3 * v)) ≤ v / 2 := by
    nlinarith [mul_le_mul_of_nonneg_right hx hv₀]
  have h₂ : (Fintype.card (VarT dep) : ℝ) *
      (fn61 (one11 dep) (σ ^ 2)).real {ω | ∃ β', P.R ≤ (ω β').2} ≤ Fintype.card (VarT dep) * (1 / σ) :=
    mul_le_mul_of_nonneg_left htail hb
  have h₃ : (Fintype.card (VarT dep) : ℝ) * c ≤
      v / 2 + 3 / 2 * (Fintype.card (VarT dep) : ℝ) / σ := by
    have e₁ : (Fintype.card (VarT dep) : ℝ) * (1 / σ) = Fintype.card (VarT dep) / σ := by ring
    have e₂ : (Fintype.card (VarT dep) : ℝ) * (1 / (2 * σ)) = Fintype.card (VarT dep) / σ / 2 := by
      ring
    have e₃ : 3 / 2 * (Fintype.card (VarT dep) : ℝ) / σ =
        3 / 2 * (Fintype.card (VarT dep) / σ) := by ring
    simp only [c, mul_add]
    linarith
  linarith

end Arithmetic2.Assembly
