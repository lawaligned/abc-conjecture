import Arithmetic.Assembly.FactPrimeFintype
import Arithmetic.CoreLib.LatticeSystem.BotSubMapEndEq
import Arithmetic.CoreLib.ModularVal.SpreadEqAddSub

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.Assembly
open CoreLib CoreLib.FinSystem CoreLib.LatticeSystem
open CoreLib.JetTheory.TransferProp (Fpbar Def2 fn61 Eq6 Struct20 Struct39 one11 add2)
open CoreLib.JetTheory.Jet (VarT)

private theorem le_add2 {L : Type*} [ValLattice L] {V V' Y T E Z : L} (hV : IsCompl V V')
    (hY : Y = Y ⊓ V ⊔ Y ⊓ V') (hE : E ≤ V) (eqGt5 : Z ≤ Y ⊔ V' ⊔ T) :
    val (E ⊓ Z) ≤ val (E ⊓ Y) + val T := by
  have cut : V ⊓ (Y ⊔ V') ≤ Y := by
    have h : Y ⊔ V' ≤ Y ⊓ V ⊔ V' :=
      sup_le (hY.le.trans (sup_le_sup_left inf_le_right _)) le_sup_right
    refine (inf_le_inf_left V h).trans ?_
    rw [inf_comm, sup_inf_assoc_of_le _ inf_le_right, hV.symm.inf_eq_bot, sup_bot_eq]
    exact inf_le_left
  have h₁ : val (E ⊓ Z) ≤ val (E ⊓ (Y ⊔ V' ⊔ T)) := ModularVal.le79 (inf_le_inf_left E eqGt5)
  have h₂ := ModularVal.sub_le_sub4 E (le_sup_left : Y ⊔ V' ≤ Y ⊔ V' ⊔ T)
  have h₃ := ModularVal.modular (Y ⊔ V') T
  have h₄ := ValLattice.zero_le28 ((Y ⊔ V') ⊓ T)
  have h₅ : val (E ⊓ (Y ⊔ V')) ≤ val (E ⊓ Y) :=
    ModularVal.le79 (le_inf inf_le_left ((inf_le_inf_right _ hE).trans cut))
  linarith

private theorem measurableSet_abs3 {B Ω : Type} [Finite B] [MeasurableSpace Ω] {q : B → Ω → Prop}
    (h : ∀ β, MeasurableSet {ω | q β ω}) : MeasurableSet {ω | ∀ β, q β ω} := by
  rw [Set.ofPred_forall]
  exact MeasurableSet.iInter h

section Sec54
variable {K : Type} [Field K] {M : FinSystem.{0} K}

private theorem mapEnd_aeval_le {g : M.toLatticeSystem.carrierEqAbsExistsMemMul_mem'} (f : Polynomial K) {n : ℕ} {A B : M.Sub Unit}
    (hA : A ≤ Sub.oneComapCompLeft (g ^ n) ⊥) (h : ∀ i ≤ n, A.mapEnd (g ^ i) ≤ B) :
    A.mapEnd (Polynomial.aeval g f) ≤ B := by
  rw [Polynomial.aeval_eq_sum_range]
  refine Sub.mapEnd_sum_mem_le fun i _ => (Sub.mapEnd_smul_le_mapEnd _ _ _).trans ?_
  rcases le_total i n with hi | hi
  · exact h i hi
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hi
    rw [pow_add, Sub.mapEnd_mul_eq_mapEnd]
    exact ((Sub.mapEnd_le_mapEnd _ ((Sub.galoisConnection_mapEnd_eq_oneComap _).l_le hA)).trans (Sub.bot_sub_mapEnd_eq _).le).trans bot_le

private theorem mapEnd_aeval_le2 {g : M.toLatticeSystem.carrierEqAbsExistsMemMul_mem'} (f : Polynomial K) {A : M.Sub Unit}
    (hA : A.mapEnd g ≤ A) : A.mapEnd (Polynomial.aeval g f) ≤ A := by
  have pow : ∀ i : ℕ, A.mapEnd (g ^ i) ≤ A := by
    intro i
    induction i with
    | zero => rw [pow_zero, Sub.mapEnd_one_eq]
    | succ i ih =>
      rw [pow_succ, Sub.mapEnd_mul_eq_mapEnd]
      exact (Sub.mapEnd_le_mapEnd _ hA).trans ih
  rw [Polynomial.aeval_eq_sum_range]
  exact Sub.mapEnd_sum_mem_le fun i _ => (Sub.mapEnd_smul_le_mapEnd _ _ _).trans (pow i)

private theorem mapEnd_prOf_le2 {ι : Type} {G : Eq6 M ι} {S : M.Sub Unit} (hS : G.Pred3 S)
    (s : Set ι) : S.mapEnd (G.prOf s) ≤ S := by
  classical
  unfold Eq6.prOf Finsupp.sum
  refine Sub.mapEnd_sum_mem_le fun i _ => ?_
  dsimp only
  split_ifs
  · exact hS i
  · exact (Sub.mapEnd_zero_eq_bot S).trans_le bot_le
private theorem dimOf_eq_dimOf_mapEnd {ι : Type} {G : Eq6 M ι} {H U : Set ι} (hdisj : Disjoint H U)
    {g : M.toLatticeSystem.carrierEqAbsExistsMemMul_mem'} (hU : (G.aux36 U).mapEnd g ≤ G.aux36 U)
    (h6 : (G.aux36 (H ∪ U)).mapEnd g ≤ G.aux36 (H ∪ U))
    {f : Polynomial K} (hf : f.coeff 0 = 1) {h : ℕ} {A : M.Sub Unit} (h8 : A ≤ G.aux36 H)
    (hA : A ≤ Sub.oneComapCompLeft (g ^ h) ⊥) :
    dimOf A = dimOf ((A.mapEnd (Polynomial.aeval g f)).mapEnd (G.prOf H)) := by
  set F := Polynomial.aeval g f with hF
  have prOf_mul_prOf_eq_prOf : ∀ s, G.prOf s * G.prOf s = G.prOf s := fun s => by rw [G.prOf_mul_prOf_eq_prOf_inter, Set.inter_self]
  set B := A ⊓ Sub.oneComapCompLeft (G.prOf H * F) ⊥ with hB
  have h9 : B.mapEnd F ≤ G.aux36 U := by
    rw [Sub.mapEnd_le_iff_mem]
    intro x hx
    have h₁ := mapEnd_aeval_le2 f h6
      ⟨x, (inf_le_left.trans (h8.trans (G.aux_le_aux fun t ht _ => Or.inl ht))) hx, rfl⟩
    have h₂ : (G.prOf H).1 (F.1 (x ())) = 0 := congrFun (Sub.mem_bot_sub_one_iff_eq_zero.1 (Sub.mem_oneComap_one_iff.1 hx.2)) ()
    change _ ∈ (Sub.mapEnd (G.prOf (H ∪ U)) ⊤).1 at h₁
    change _ ∈ (Sub.mapEnd (G.prOf U) ⊤).1
    rw [Sub.mem_top_sub_mapEnd (prOf_mul_prOf_eq_prOf _)] at h₁ ⊢
    rintro ⟨⟩
    have h₃ := h₁ ()
    rw [G.prOf_union_eq_prOf hdisj] at h₃
    change (G.prOf H).1 (F.1 (x ())) + (G.prOf U).1 (F.1 (x ())) = F.1 (x ()) at h₃
    rw [h₂, zero_add] at h₃
    exact h₃
  have field42 : IsCoprime f Polynomial.X := ⟨1, -f.divX, by
    have e₀ := Polynomial.X_mul_divX_add f
    rw [hf, Polynomial.C_1] at e₀
    linear_combination -e₀⟩
  obtain ⟨u, w, huw⟩ := field42.pow_right (n := h)
  have one : Polynomial.aeval g u * F + Polynomial.aeval g w * g ^ h = 1 := by
    simpa [hF] using congrArg (Polynomial.aeval g) huw
  have h10 : B ≤ G.aux36 U := by
    refine (Sub.mapEnd_one_eq B).ge.trans ?_
    rw [← one]
    refine (Sub.mapEnd_add_le_mapEnd _ _ _).trans (sup_le ?_ ?_) <;> rw [Sub.mapEnd_mul_eq_mapEnd]
    · exact (Sub.mapEnd_le_mapEnd _ h9).trans (mapEnd_aeval_le2 u hU)
    · exact (Sub.mapEnd_le_mapEnd _ ((Sub.galoisConnection_mapEnd_eq_oneComap _).l_le (inf_le_left.trans hA))).trans
        ((Sub.bot_sub_mapEnd_eq _).trans_le bot_le)
  have hB0 : B = ⊥ := by
    have h₁ := le_inf (inf_le_left.trans h8) h10
    rwa [← G.aux_inter_eq_aux, hdisj.inter_eq, G.aux_empty_eq_bot, le_bot_iff] at h₁
  have h₁ := dimOf_eq_dimOf_mapEnd_sub_add_dimOf (G.prOf H * F) A
  rwa [← hB, hB0, dimOf_bot_sub_eq, add_zero, Sub.mapEnd_mul_eq_mapEnd] at h₁
end Sec54

section Struct55
variable {p : ℕ} [Fact p.Prime] {ι : Type} [DecidableEq ι] {dep : ι → ℕ}

private theorem divPow_add_single_pow (t : VarT dep → ℕ) (β β' : VarT dep) (i : ℕ) :
    divPowOne p (t + Pi.single β (p ^ β.1.2 * i)) β' =
      divPowOne p t β' + if β' = β then (i : ℝ) else 0 := by
  unfold divPowOne
  rcases eq_or_ne β' β with rfl | h
  · have hp : (p : ℝ) ^ β'.1.2 ≠ 0 :=
      pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)
    simp only [Pi.add_apply, Pi.single_eq_same, ite_true]
    push_cast
    field_simp
  · simp [h]

private theorem pow_mul_eq_add (Z : FinSystemZeroFpbarVarTDep p dep) (β : VarT dep) (k : ℕ) (t : VarT dep → ℕ) :
    Z.ν β ^ k * Z.G.π t = Z.G.π (t + Pi.single β k) * Z.ν β ^ k := by
  induction k generalizing t with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, mul_assoc, Z.eq71, ← mul_assoc, ih, mul_assoc, ← pow_succ, add_assoc,
      ← Pi.single_add, add_comm 1 k]

private theorem aux_mapEnd_pow_one (Z : FinSystemZeroFpbarVarTDep p dep) (β : VarT dep) (i : ℕ)
    {H H' : Set (VarT dep → ℕ)} (h : ∀ t ∈ H, ∀ t' : VarT dep → ℕ,
      (∀ β', divPowOne p t' β' = divPowOne p t β' + if β' = β then (i : ℝ) else 0) → t' ∈ H') :
    (Z.G.aux36 H).mapEnd ((Z.ν β ^ p ^ β.1.2) ^ i) ≤ Z.G.aux36 H' := by
  rw [← pow_mul]
  refine (Z.G.aux_mapEnd_le_aux4 (φ := (· + Pi.single β (p ^ β.1.2 * i))) (fun t => ?_) H).trans
    (Z.G.aux_le_aux ?_)
  · conv_lhs => rw [← Z.G.idem t, ← mul_assoc, pow_mul_eq_add]
  · rintro _ ⟨t, ht, rfl⟩ -
    exact h t ht _ (divPow_add_single_pow t β · i)
end Struct55

theorem structImp3 : StructImpImpFactPrime := by
  intro scale len p _ ι _ _ dep n a e σ S I β hβ
  set b := Fintype.card (VarT dep)
  set P := fn110 b n a e σ
  obtain ⟨x2, x3, -, x4, -, -, -, -⟩ := scale b n a e σ P S.sizes rfl
  have hb1 : (1 : ℝ) ≤ b := by exact_mod_cast S.sizes.blocks
  have ha : 3 ≤ a := S.sizes.tail.1
  have hA : P.A = n * a * σ := rfl
  set h := ⌈P.N⌉₊
  have hhN : (h : ℝ) < P.N + 1 := Nat.ceil_lt_add_one (by linarith)
  have oneAddListHeight2_2 : (0 : ℝ) ≤ h := Nat.cast_nonneg h
  have hσ : 0 < σ := by linarith
  have hn : (β.1.2 : ℝ) + 1 ≤ n := by
    have h₁ := β.2
    have h₂ := (S.depth β.1.1).2
    exact_mod_cast (by omega : β.1.2 + 1 ≤ n)
  have hn1 : (1 : ℝ) ≤ n := by linarith [Nat.cast_nonneg (α := ℝ) β.1.2]
  set q := p ^ β.1.2
  obtain ⟨f, x5, hf⟩ := S.Z.last β
  set g := S.Z.ν β ^ q with hg
  set F := Polynomial.aeval g f
  set H : Set (VarT dep → ℕ) := {t | ∀ β', divPowOne p t β' - (if β' ∈ I then (h : ℝ) else 0) ∈
    Set.Ico (P.Δ + 3) (2 * P.Δ + 3)}
  set U : Set (VarT dep → ℕ) := {t | (∀ β' ≠ β, divPowOne p t β' - (if β' ∈ I then (h : ℝ) else 0) ∈
    Set.Ico (P.Δ + 3) (2 * P.Δ + 3)) ∧ 2 * P.Δ + 3 ≤ divPowOne p t β}
  have h8 : ∀ t ∈ H, divPowOne p t β ∈ Set.Ico (P.Δ + 3) (2 * P.Δ + 3) := fun t ht => by
    simpa [hβ] using ht β
  have hdisj : Disjoint H U :=
    Set.disjoint_left.2 fun t ht hu => by linarith [(h8 t ht).2, hu.2]
  set V := S.Z.G.aux36 H ⊓ Sub.oneComapCompLeft (S.Z.ν β ^ (q * h)) ⊥
  have h9 : V ≤ Sub.oneComapCompLeft (g ^ h) ⊥ := by rw [hg, ← pow_mul]; exact inf_le_right
  have h10 : V ≤ S.Z.G.aux36 H := inf_le_left
  have h11 : (S.Z.G.aux36 U).mapEnd g ≤ S.Z.G.aux36 U := by
    have := aux_mapEnd_pow_one S.Z.toFinSystemZeroFpbarVarTDep β 1 (H := U) (H' := U) fun t ht t' ht' => by
      refine ⟨fun β' h14 => ?_, ?_⟩
      · simp only [ht' β', h14, ↓reduceIte, add_zero]
        exact ht.1 β' h14
      · simp only [ht' β, ↓reduceIte, Nat.cast_one]
        linarith [ht.2]
    rwa [pow_one] at this
  have h6 : (S.Z.G.aux36 (H ∪ U)).mapEnd g ≤ S.Z.G.aux36 (H ∪ U) := by
    have := aux_mapEnd_pow_one S.Z.toFinSystemZeroFpbarVarTDep β 1 (H := H ∪ U) (H' := H ∪ U) fun t ht t' ht' => by
      have other : ∀ β' ≠ β, divPowOne p t' β' = divPowOne p t β' := fun β' h14 => by
        simp only [ht' β', h14, ↓reduceIte, add_zero]
      have top : divPowOne p t' β = divPowOne p t β + 1 := by
        simp only [ht' β, ↓reduceIte, Nat.cast_one]
      rcases ht with ht | ht
      · by_cases hlt : divPowOne p t' β < 2 * P.Δ + 3
        · refine Or.inl fun β' => ?_
          rcases eq_or_ne β' β with rfl | h14
          · simp only [hβ, ↓reduceIte, sub_zero]
            exact ⟨by linarith [(h8 t ht).1], hlt⟩
          · rw [other β' h14]
            exact ht β'
        · exact Or.inr ⟨fun β' h14 => (other β' h14).symm ▸ ht β', not_lt.1 hlt⟩
      · exact Or.inr ⟨fun β' h14 => (other β' h14).symm ▸ ht.1 β' h14, by linarith [ht.2]⟩
    rwa [pow_one] at this
  have step₁ : dimOf V = dimOf ((V.mapEnd F).mapEnd (S.Z.G.prOf H)) :=
    dimOf_eq_dimOf_mapEnd hdisj h11 h6 x5 h10 h9
  set a' := P.A - P.Δ - 9 with ha'
  set a₀ := P.A - P.Δ - h - 6 with ha₀
  set h15 := S.X.Y (Pi.single β (p ^ β.1.2)) (Pi.single β 1) 0 a'
  set Ξ := S.X.Ξ β (a₀ + a')
  set E := P.interAbsZero ∩ {ω : Def2 (VarT dep) | a₀ ≤ (ω β).1}
  set x6 := P.interAbsZero ∩ {ω : Def2 (VarT dep) | ∀ β', P.y ω β' - (if β' ∈ I then (h : ℝ) else 0) ∈
    Set.Icc P.Δ (2 * P.Δ + 6)}
  set T := {ω : Def2 (VarT dep) | ∃ β', P.R ≤ (ω β').2} with hT
  have m2 : MeasurableSet (P.interAbsZero : Set (Def2 (VarT dep))) := P.measurableSet_interAbs_set_def
  have m3 : MeasurableSet (P.absLeAddAndZero : Set (Def2 (VarT dep))) := P.measurableSet_absLe_set_def2
  have m4 : MeasurableSet (P.absLeAdd : Set (Def2 (VarT dep))) := P.measurableSet_absLe_set_def3
  have impPolynomialMvPolynomial2 : MeasurableSet {ω : Def2 (VarT dep) | a₀ ≤ (ω β).1} :=
    measurableSet_le measurable_const (by fun_prop)
  have m5 : MeasurableSet E := m2.inter impPolynomialMvPolynomial2
  have my := P.measurable_def_imp (B := VarT dep)
  have h16 : ∀ β', Measurable fun ω : Def2 (VarT dep) => P.y ω β' :=
    fun β' => (measurable_pi_apply β').comp my
  have m6 : MeasurableSet x6 :=
    m2.inter (measurableSet_abs3 fun β' => (h16 β').sub_const _ measurableSet_Icc)
  have h17 : ∀ τ : VarT dep → ℝ,
      MeasurableSet (P.interAbsZero ∩ {ω : Def2 (VarT dep) | ∀ β', |P.y ω β' - τ β'| ≤ 3}) :=
    fun τ => m2.inter (measurableSet_abs3 fun β' =>
      measurableSet_le (continuous_abs.measurable.comp ((h16 β').sub_const _)) measurable_const)
  have m7 : MeasurableSet T := by
    rw [hT, Set.ofPred_exists]
    exact MeasurableSet.iUnion fun β' => measurableSet_le measurable_const (by fun_prop)
  have h18 : P.interAbsZero ⊆ (P.absLeAddAndZero : Set (Def2 (VarT dep))) := fun ω hω β' => ⟨(hω.1 β').1, (hω.2 β').1⟩
  have h19 : S.X.C.cell E ≤ S.X.M P :=
    S.X.C.le174 m5 m3 (LE.le.eventuallySubset (Set.inter_subset_left.trans h18))
  set W := V.mapEnd F
  set x7 := S.Z.L.lift Ξ
  have hWY : W ≤ S.Z.L.lift h15 := by
    refine (Sub.mapEnd_le_mapEnd _ h10).trans (S.Z.G.mapEnd_le4 fun t ht => hf t a' ?_)
    linarith [(h8 t ht).2]
  have h20 : W ≤ S.Z.L.lift (S.X.C.cell E) := by
    refine mapEnd_aeval_le f h9 fun i hi => ?_
    refine (Sub.mapEnd_le_mapEnd _ h10).trans ((aux_mapEnd_pow_one S.Z.toFinSystemZeroFpbarVarTDep β i
      (H' := {t' | ∃ t ∈ H, ∀ β',
        divPowOne p t' β' = divPowOne p t β' + if β' = β then (i : ℝ) else 0})
      fun t ht t' ht' => ⟨t, ht, ht'⟩).trans (S.Z.G.le245 fun t' ht' => ?_))
    obtain ⟨t, ht, ht'⟩ := ht'
    refine (S.Z.L.le_lift t').trans (S.Z.L.mono (S.X.C.le174 (h17 _) m5
      (LE.le.eventuallySubset fun ω hω => ⟨hω.1, ?_⟩)))
    have h₁ := (abs_le.1 (hω.2 β)).2
    simp only [ht' β, ↓reduceIte, Struct39.y] at h₁
    have h₂ := (h8 t ht).2
    have h₃ : (i : ℝ) ≤ h := by exact_mod_cast hi
    change a₀ ≤ (ω β).1
    linarith
  have h22 : S.X.fn272 P ≤ S.X.C.cell P.absLeAddᶜ ⊔ S.X.C.cell T := by
    rw [← S.X.C.measurableSetImpMeasurableSetImpCell _ _ m4.compl m7]
    refine S.X.C.le174 (m3.diff m2) (m4.compl.union m7)
      (LE.le.eventuallySubset fun ω hω => ?_)
    by_contra h24
    simp only [Set.mem_union, Set.mem_compl_iff, not_or, not_not, hT, Set.mem_ofPred_eq, not_exists,
      not_le] at h24
    exact hω.2 ⟨h24.1, fun β' => ⟨(hω.1 β').2, h24.2 β'⟩⟩
  have keep : h15 = h15 ⊓ S.X.C.cell P.absLeAdd ⊔ h15 ⊓ S.X.C.cell P.absLeAddᶜ :=
    S.X.field72 β a' {v | ∀ β', P.A ≤ v β' ∧ v β' < P.A + P.Δ} (measurableSet_abs3 fun β' =>
      (measurableSet_le measurable_const (measurable_pi_apply β')).inter
        (measurableSet_lt (measurable_pi_apply β') measurable_const))
  set Q := S.X.C.cell E ⊓ (h15 ⊓ S.X.M P ⊔ S.X.fn272 P)
  have h25 : Q ≤ S.X.M P := inf_le_left.trans h19
  have h26 : dimOf Q ≤ dimOf (S.X.C.cell E ⊓ h15) + dimOf (S.X.C.cell T) :=
    le_add2 (S.X.C.isCompl_cell m4) keep
      (S.X.C.le174 m5 m4 (LE.le.eventuallySubset fun ω hω => hω.1.1))
      (by rw [sup_assoc]; exact sup_le_sup inf_le_left h22)
  have h27 : dimOf (S.X.C.cell T) = (fn61 (one11 dep) (σ ^ 2)).real T := by
    rw [← FinSystem.eq_dimOf, S.X.C.measurableSetImpCell T m7, S.X.law]
  have h28 : S.X.C.cell E ⊓ h15 ≤ Q ⊓ Ξ :=
    le_inf (le_inf inf_le_left (le_sup_of_le_left (le_inf inf_le_right (inf_le_left.trans h19))))
      ((inf_le_inf_right _
        (S.X.C.le174 m5 impPolynomialMvPolynomial2 (LE.le.eventuallySubset Set.inter_subset_right))).trans
          (S.X.inf_le β a₀ a'))
  have h29 : dimOf W - dimOf (W ⊓ x7) ≤ (fn61 (one11 dep) (σ ^ 2)).real T + 1 / (4 * σ) := by
    have h30 : W ≤ S.Z.L.lift Q := by
      have h₁ := le_inf h20 hWY
      rwa [← S.Z.L.liftEqLift2 h15, ← S.Z.L.lift_inf _ _ le_sup_right] at h₁
    have m₁ := dimOf_add_dimOf_eq_dimOf_add_dimOf W x7
    have m₂ := dimOf_add_dimOf_eq_dimOf_add_dimOf (S.Z.L.lift Q) x7
    have m₃ := dimOf_le_dimOf2 (sup_le_sup_right h30 x7)
    have m₄ := dimOf_le_dimOf2 (le_inf (S.Z.L.mono inf_le_left) (S.Z.L.mono inf_le_right) :
      S.Z.L.lift (Q ⊓ Ξ) ≤ S.Z.L.lift Q ⊓ x7)
    have x8 := (len p (VarT dep) (one11 dep) S.Ω S.Z.N (σ ^ 2) (1 / (4 * σ)) 3 S.X.toStruct20 P S.Z.G
      (divPowOne p) S.Z.L Q (Q ⊓ Ξ) h25).2 inf_le_left
    have x9 := dimOf_le_dimOf2 h28
    linarith
  have h33 : dimOf (x7 ⊓ S.Z.G.aux36 H) ≤
      Real.exp (-(a - 1) ^ 2 / 4) * (fn61 (one11 dep) (σ ^ 2)).real x6 + 1 / (4 * σ) := by
    have h34 : S.Z.G.aux36 H ≤ S.Z.L.lift (S.X.C.cell x6) := by
      refine S.Z.G.le245 fun t ht => (S.Z.L.le_lift t).trans (S.Z.L.mono (S.X.C.le174
        (h17 _) m6 (LE.le.eventuallySubset fun ω hω => ⟨hω.1, fun β' => ?_⟩)))
      have h₁ := abs_le.1 (hω.2 β')
      have h₂ := ht β'
      exact ⟨by linarith [h₂.1], by linarith [h₂.2]⟩
    have h35 : S.X.fn272 P ≤ S.X.C.cell x6ᶜ :=
      S.X.C.le174 (m3.diff m2) m6.compl (LE.le.eventuallySubset fun ω hω h24 => hω.2 h24.1)
    set S₂ := S.X.C.cell x6 ⊓ (Ξ ⊓ S.X.M P ⊔ S.X.fn272 P) with hS₂
    have h₁ : x7 ⊓ S.Z.G.aux36 H ≤ S.Z.L.lift S₂ := by
      rw [hS₂, S.Z.L.lift_inf _ _ le_sup_right, S.Z.L.liftEqLift2]
      exact le_inf (inf_le_right.trans h34) inf_le_left
    have h₂ := (Set.mem_Icc.1 (S.Z.L.length S₂)).2
    have h₃ : dimOf S₂ ≤ dimOf (S.X.C.cell x6 ⊓ Ξ) + dimOf (⊥ : S.Ω.Sub Unit) :=
      le_add2 (S.X.C.isCompl_cell m6) (S.X.pred5 β _ x6 m6) le_rfl
        (sup_le (inf_le_left.trans (le_sup_left.trans le_sup_left))
          (h35.trans (le_sup_right.trans le_sup_left)))
    rw [dimOf_bot_sub_eq, add_zero] at h₃
    have h₄ := S.X.tail β x6 (a₀ + a') ((a - 1) * σ) m6 (mul_nonneg (by linarith) hσ.le)
      fun ω hω => by
      obtain ⟨h36, hy⟩ := hω
      have h37 := hy β
      simp only [hβ, ↓reduceIte, sub_zero, Struct39.y, Set.mem_Icc] at h37
      have fn94 := (h36.1 β).2
      simp only [add2] at fn94
      have tendstoAtTop : (one11 dep β : ℝ) = β.1.2 := rfl
      rw [tendstoAtTop]
      have h38 : (0 : ℝ) ≤ β.1.2 := Nat.cast_nonneg _
      have hJ1 : (0 : ℝ) < β.1.2 + 1 := by linarith
      suffices (β.1.2 * (ω β).1 + (ω β).2) / (β.1.2 + 1) ≤ a₀ + a' - (a - 1) * σ - (ω β).1 by
        linarith
      rw [div_le_iff₀ hJ1]
      have hQ : 0 ≤ 2 * P.Δ + h + 15 + (a - 1) * σ := by
        linarith [mul_nonneg (by linarith : (0 : ℝ) ≤ a - 1) hσ.le]
      have p₁ : 0 ≤ (n - (β.1.2 + 1)) * (2 * P.Δ + h + 15 + (a - 1) * σ) :=
        mul_nonneg (by linarith) hQ
      have p₂ : 0 ≤ (n - 1) * (σ - 2 * P.Δ - h - 15) := mul_nonneg (by linarith) (by linarith)
      have p₃ : 0 ≤ (2 * β.1.2 + 1) * (n * a * σ - (ω β).1) :=
        mul_nonneg (by linarith) (by linarith)
      have lin : (ω β).2 ≤ σ - 2 * P.Δ - h - 15 := by linarith
      rw [ha₀, ha', hA]
      linear_combination p₁ + p₂ + p₃ + lin
    rw [S.X.law] at h₄
    have h39 : -((a - 1) * σ) ^ 2 / (4 * σ ^ 2) = -(a - 1) ^ 2 / 4 := by
      have := hσ.ne'
      field_simp
    rw [h39] at h₄
    have h₅ := dimOf_le_dimOf2 h₁
    have h₆ := zero_le_dimOf (S₂ ⊓ S.X.fn272 P)
    have h₇ := dimOf_le_dimOf2 (inf_le_left : S₂ ⊓ S.X.M P ≤ S₂)
    have h₈ := dimOf_le_dimOf2 (inf_comm (S.X.C.cell x6) Ξ ▸ le_rfl : S.X.C.cell x6 ⊓ Ξ ≤ S.X.C.cell x6 ⊓ Ξ)
    linarith
  have hη : 1 / (4 * σ) + 1 / (4 * σ) = 1 / (2 * σ) := by
    have := hσ.ne'
    field_simp
    ring
  have e₁ := dimOf_eq_dimOf_mapEnd_sub_add_dimOf (S.Z.G.prOf H) W
  have e₂ := dimOf_eq_dimOf_mapEnd_sub_add_dimOf (S.Z.G.prOf H) (W ⊓ x7)
  have e₃ := dimOf_le_dimOf2 (inf_le_inf_right (Sub.oneComapCompLeft (S.Z.G.prOf H) ⊥) (inf_le_left : W ⊓ x7 ≤ W))
  have e₄ : (W ⊓ x7).mapEnd (S.Z.G.prOf H) ≤ x7 ⊓ S.Z.G.aux36 H :=
    le_inf ((Sub.mapEnd_le_mapEnd _ inf_le_right).trans
      (mapEnd_prOf_le2 (S.Z.L.field17 _ (S.X.pred5 β _)) H)) (Sub.mapEnd_le_mapEnd _ le_top)
  have e₅ := dimOf_le_dimOf2 e₄
  have e₆ := zero_le_dimOf (W ⊓ x7 ⊓ Sub.oneComapCompLeft (S.Z.G.prOf H) ⊥)
  rw [step₁]
  linarith

end Arithmetic2.Assembly
