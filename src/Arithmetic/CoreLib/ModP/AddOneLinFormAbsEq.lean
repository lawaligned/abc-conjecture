module

public import Arithmetic.CoreLib.ModP.EqvIsAddOne

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace CoreLib.ModP.NSFn2
open MetricCone Convexity
variable {p : ℕ} [Fact p.Prime] {W : ModPSystem p} {j : ℕ} {η l : ℝ} {D : ImpGeZeroImpOmega W} {G : OmegaImpZMod W j}

section FinSystemZeroFbarMassTotalOf
variable {M : FinSystem.{0} (Fbar p)} {B : FinSystemZeroFbarMassTotalOf p M} {γ : ℝ → ℝ≥0} {y y' : M.F} {d d' : Vec p}
theorem isFinCovec_lapply (i : ℕ) : IsFinCovec p (Finsupp.lapply i) :=
  ⟨fun e => by simpa using LinearMap.congr_fun e (Finsupp.single i 1),
    (eventually_gt_atTop i).mono fun n hn => by simp [e, hn.ne']⟩
theorem struct_lapply (hγ : AdmissibleWt p γ) (hy : B.IsFinCovecImpNe y) {i : ℕ} (hd : d i ≠ 0) :
    MetricCone.Struct39 (B.F γ d) (B.H γ (Finsupp.lapply i)) y :=
  struct57 (B.opposite2 hγ (isFinCovec_lapply i) hd) ((hy.field44 hγ).2.2 d _ (isFinCovec_lapply i) hd)
theorem eq469 (hγ : AdmissibleWt p γ) (hy : B.IsFinCovecImpNe y) (hy' : B.IsFinCovecImpNe y') (hd : d ≠ 0) :
    (y ⊞₂ B.F γ d) ⊞₂ y' = (y ⊞₂ y') ⊞₂ B.F γ d := by
  obtain ⟨i, hi⟩ := DFunLike.ne_iff.1 hd
  rw [eq70 _ y', eq70 y y', MetricCone.Struct39.eq520 (B.opposite2 hγ (isFinCovec_lapply i) hi) (struct_lapply hγ hy' hi)
    (struct_lapply hγ hy hi)]
theorem eq352 (hγ : AdmissibleWt p γ) (hy : B.IsFinCovecImpNe y) (hy' : B.IsFinCovecImpNe y')
    (ind : LinearIndependent (ZMod p) ![d, d']) {i : ℕ} (hd : d i ≠ 0) (hd' : d' i = 0) :
    (y ⊞₂ B.F γ d) ⊞₂ (y' ⊞₂ B.F γ d') = (y ⊞₂ y') ⊞₂ (B.F γ d ⊞₂ B.F γ d') := by
  have ne : d' ≠ 0 := ind.ne_zero 1
  have opposite2 := B.opposite2 hγ (isFinCovec_lapply i) hd
  have par : MetricCone.Struct39 (B.F γ d) (B.H γ (Finsupp.lapply i)) (B.F γ d') := by
    rw [MetricCone.Struct39, inner__eq_inner_, B.inner__eq_zero13 hγ hγ ind, B.inner__eq_zero17 hγ hγ (isFinCovec_lapply i) ne hd', add_zero]
  rw [eq70, ← MetricCone.Struct39.eq520 opposite2 (MetricCone.Struct39.box opposite2 (struct_lapply hγ hy' hd) par) (struct_lapply hγ hy hd),
    eq469 hγ hy' hy ne, eq70 y' y, eq70 (B.F γ d),
    MetricCone.Struct39.eq520 opposite2 (struct_lapply hγ (B.coneClosed_abs_isFin.cone.box _ hy _ hy') hd) par]
end FinSystemZeroFbarMassTotalOf

omit [Fact p.Prime] in
theorem offPart_one {γ : Ren} {I J : Finset CoordIdx} (hγ : Renaming γ.1 I) (hd : Disjoint J I) {a b : Omega}
    (h : offPart J a b) : offPart J (γ.1 a) (γ.1 b) := funext fun n => by
  by_cases hn : n.1 ∈ I
  · exact congrFun (hγ.2 a b (funext fun m => congrFun h ⟨m.1, Finset.disjoint_right.1 hd m.2⟩)) ⟨n.1, hn⟩
  · exact (congrFun (hγ.1 a) ⟨n.1, hn⟩).trans ((congrFun h n).trans (congrFun (hγ.1 b) ⟨n.1, hn⟩).symm)

variable [W.IsDense] {O : FinSystemVecNe D η l G} (h : Struct39 p η l) (hG : And3 D η l j G) {u Φ : W.M.F}
omit h hG in
theorem ZeroEq.inPolar (hΦ : ZeroEq O u Φ) : InPolar Φ := by
  obtain ⟨Ξ, x2, R⟩ := inner2 W j 2
  have p₁ := admissibleWt_ltSmul (η := η) (l := l) (j := j) (ϱ := upperEndToNNRealDef η l) (admissibleWt3 (p := p) η l)
  have p₂ := admissibleWt_ltSmul (η := η) (l := l) (j := j) (ϱ := upperEndToNNRealDef η l) (AdmissibleWt.const (p := p) 0)
  have g₀ := generalPosition_unionOmit_paired_basisVec (p := p) (j := j) zero_ne_one
  have imp2 : Eq7 Ξ Φ (upperEndZeroUpperEndZeroOne D η l j) := (R.two 0 two_pos 1 one_lt_two zero_ne_one _ _ hΦ.on
    (g₀.supportedIn5 (dependsOnRV_paired (eqvIs4 p₁).eqv (eqvIs4 p₂).eqv g₀.isUniform))).trans hΦ.imp2
  simpa using imp2.inPolar R.opposite2 ((zeroZero_abs_pred R.opposite2).box _ (R.pred_add_one_basisVec D p₁ two_pos) _ (R.pred_add_one_basisVec D p₂ one_lt_two))
    (inPolar10 (eqvIs4 p₁) (eqvIs4 p₂) g₀.isUniform) R.inv 0

include h hG
theorem unit_eq_one3 (g : fn85 p j) {a : VecPow p j} (ha : mapRangePDigitZero a ≠ 0) : O.T.b.unit2 g (O.G' a) = O.G' (g.1 a) := by
  rw [O.T.unit_eq_unit3, theoremUnit_unit_eq_evens, (eqvIs_add_one2 h hG).eqv _ _ (isUniform_linForm2 ha), permute_evens_linForm_eq]
theorem ZeroEq.move (hΦ : ZeroEq O u Φ) (g : fn85 p j) : fn258 _ evens g • Φ ∈ fn228 G g {0, 1} (upperEndToNNRealDef η l) ∧
    O.eq53 (fn258 _ evens g • Φ) = upperEndSmulMapRangeDefImpGe O (absEqGt g 0) (absEqGt g 1) ∧ (evensUnionOmitTheorem g 0 1).Supported (fn258 _ evens g • Φ) := by
  refine ⟨by simpa using fn228.move h hG hΦ.memOneZeroOneUpperEnd g, ?_, by simpa [Struct4.Supported, evensUnionOmitTheorem] using hΦ.on⟩
  rw [FinSystemVecNe.eq53, ← theoremUnit_unit_eq_evens, ← O.T.unit_eq_unit3, ← FinSystemVecNe.eq53, hΦ.eq53, upperEndSmulMapRangeDefImpGe, upperEndSmulMapRangeDefImpGe, ← unit_eq_one3 h hG g (mapRange_basisVec_vecPow_ne_zero 0),
    ← unit_eq_one3 h hG g (mapRange_basisVec_vecPow_ne_zero 1), ← O.aux68 h hG (admissibleWt3 η l) g (mapRange_basisVec_vecPow_ne_zero 0)]
  simp only [SysAction.unit2, FinSystem.eq551, FinSystem.smul_eq_smul42]

theorem add_one_linForm_absEq (O : FinSystemVecNe D η l G) (g : fn85 p j) (a : ℕ) : G.up (j + 1) (linFormEvensAbbrev (absEqGt g a)) ∈ closureAbsExistsTheoremModPSystem G g :=
  mem_closureAbs ((O.lift_one_zero_add h hG).atTop2 h hG g a)
theorem absEq_eq_add_one (g : fn85 p j) (a b c d : ℕ) : (O.G' (absEqGt g a) ⊞₂ O.G' (absEqGt g b)) ⊞₂ (O.G' (absEqGt g c) ⊞₂ O.G' (absEqGt g d)) =
    O.eq53 ((G.up (j + 1) (linFormEvensAbbrev (absEqGt g a)) ⊞₂ G.up (j + 1) (linFormEvensAbbrev (absEqGt g b))) ⊞₂
      (G.up (j + 1) (linFormEvensAbbrev (absEqGt g c)) ⊞₂ G.up (j + 1) (linFormEvensAbbrev (absEqGt g d)))) := by
  have mem := add_one_linForm_absEq h hG O g
  have cone := (zeroZero_closureAbs_and_isClosed h hG g).1
  rw [FinSystemVecNe.eq53, (dist_unit_eq_dist3 h hG O.T (cone.box _ (mem a) _ (mem b)) (cone.box _ (mem c) _ (mem d))).2.1,
    (dist_unit_eq_dist3 h hG O.T (mem a) (mem b)).2.1, (dist_unit_eq_dist3 h hG O.T (mem c) (mem d)).2.1]

theorem upperEnd_basisVec_zero_add_basisVec_mul_add (i : ℕ) :
    upperEndSmulMapRangeDefImpGe O (basisVec 0 + basisVec (2 * i + 2)) (basisVec 1 + basisVec (2 * i + 3)) ⊞₂ upperEndSmulMapRangeDefImpGe O (basisVec (2 * i + 2)) (basisVec (2 * i + 3)) =
      upperEndSmulMapRangeDefImpGe O (basisVec 0) (basisVec 1) ⊞₂ upperEndSmulMapRangeDefImpGe O (basisVec (2 * i + 2)) (basisVec (2 * i + 3)) := by
  have hψ := admissibleWt3 (p := p) η l
  obtain ⟨b₀, b₁, b₂⟩ := absEq_eqZero_eq_basisVec (p := p) (j := j) i
  have b₃ := b₂ (2 * i + 2) (by omega) (by omega)
  have b₄ := b₂ (2 * i + 3) (by omega) (by omega)
  have aux25 : ∀ {a b : VecPow p j}, mapRangePDigitZero a ≠ 0 → mapRangePDigitZero b ≠ 0 → O.Z.IsFinCovecImpNe (upperEndToNNRealDef η l • (O.G' a ⊞₂ O.G' b)) :=
    fun ha hb => O.Z.coneClosed_abs_isFin.cone.smul _ _ (isFin5 O h hG ha hb)
  have ind := absEq_absEq (eqZeroEq p j i) (a := 0) (b := 2 * i + 2) (by omega)
  have l2 : LinearIndependent (ZMod p) ![mapRangePDigitZero (basisVec 0 : VecPow p j), mapRangePDigitZero (basisVec (2 * i + 2) : VecPow p j)] :=
    absEq_absEq 1 (by omega)
  have V := absEq_eq_add_one (O := O) h hG (eqZeroEq p j i) 0 1 (2 * i + 2) (2 * i + 3)
  have V' := absEq_eq_add_one (O := O) h hG 1 0 1 (2 * i + 2) (2 * i + 3)
  have flat := (hG.bigSum_eq_gt_lt h j.le_succ).2.1
  have e := aux393 (eqvIs_add_one2 h hG) (eqvIs_add_one2 h hG) (eqvIs_add_one2 h hG).eqv (eqvIs_add_one2 h hG).eqv flat flat _ _
    ((generalPosition_unionOmit_paired_basisVec zero_ne_one).paired (generalPosition_unionOmit_paired_basisVec (a := 2 * i + 2) (b := 2 * i + 3) (by omega)) (disjoint_unionOmit (by omega))).isUniform
  rw [b₀, b₃] at ind
  rw [b₀, b₁, b₃, b₄, linFormEvensAbbrev, linFormEvensAbbrev, linForm_add_eq_linForm_add_linForm, linForm_add_eq_linForm_add_linForm] at V
  rw [upperEndSmulMapRangeDefImpGe, upperEndSmulMapRangeDefImpGe, upperEndSmulMapRangeDefImpGe, eq352 hψ (aux25 (b₀ ▸ mapRange_absEq_ne_zero _ 0) (b₁ ▸ mapRange_absEq_ne_zero _ 1))
      (aux25 (mapRange_basisVec_vecPow_ne_zero _) (mapRange_basisVec_vecPow_ne_zero _)) ind (i := 0) (by simp [mapRange_add_eq_mapRange_add_mapRange, mapRange_basisVec_vecPow_eq_single_one]) (by simp [mapRange_basisVec_vecPow_eq_single_one]),
    eq352 hψ (aux25 (mapRange_basisVec_vecPow_ne_zero _) (mapRange_basisVec_vecPow_ne_zero _)) (aux25 (mapRange_basisVec_vecPow_ne_zero _) (mapRange_basisVec_vecPow_ne_zero _)) l2 (i := 0)
      (by simp [mapRange_basisVec_vecPow_eq_single_one]) (by simp [mapRange_basisVec_vecPow_eq_single_one]), mapRange_add_eq_mapRange_add_mapRange, O.Z.zeroAddOneEqZero hψ l2, ← smul_eq_smul, ← smul_eq_smul, V]
  exact congrArg₂ (fun x y => upperEndToNNRealDef η l • x ⊞₂ y) ((congrArg O.eq53 e).trans V'.symm) rfl

theorem ZeroEq.flat (hΦ : ZeroEq O u Φ) (i : ℕ) : fn258 _ evens (eqMulAdd p j i * zeroMulAdd p j i) • Φ ⊞₂ fn258 _ evens (zeroMulAdd p j i) • Φ =
    Φ ⊞₂ fn258 _ evens (zeroMulAdd p j i) • Φ := by
  obtain ⟨a₀, a₁, -⟩ := absEq_eqMul_eq_basisVec (p := p) (j := j) i
  obtain ⟨b₀, b₁, b₂⟩ := absEq_eqZero_eq_basisVec (p := p) (j := j) i
  obtain ⟨c₀, c₁, -⟩ := absEq_zeroMul_eq_basisVec (p := p) (j := j) i
  have b₃ := b₂ (2 * i + 2) (by omega) (by omega)
  have b₄ := b₂ (2 * i + 3) (by omega) (by omega)
  have e₀ : absEqGt (eqMulAdd p j i * zeroMulAdd p j i) 0 = basisVec 0 + basisVec (2 * i + 2) := by rw [absEq_mul_eq_one, c₀, ← a₀]
  have e₁ : absEqGt (eqMulAdd p j i * zeroMulAdd p j i) 1 = basisVec 1 + basisVec (2 * i + 3) := by rw [absEq_mul_eq_one, c₁, ← a₁]
  obtain ⟨m₁, g₁, -⟩ := hΦ.move h hG (eqMulAdd p j i * zeroMulAdd p j i)
  obtain ⟨m₂, g₂, -⟩ := hΦ.move h hG (zeroMulAdd p j i)
  have field101 : Disjoint ({0, 1} : Finset ℕ) {2 * i + 2, 2 * i + 3} := by simp
  have m₃ := fn228.fn287 h hG (struct_eq_struct2 (e₀.trans b₀.symm) (e₁.trans b₁.symm)) m₁
  have m₄ := fn228.fn287 h hG (struct_eq_struct2 (c₀.trans b₃.symm) (c₁.trans b₄.symm)) m₂
  have x2 := fn228.fn287 h hG (struct_eq_struct2 (g' := 1) c₀ c₁) m₂
  have sp : Struct14 (eqZeroEq p j i) ({0, 1} ∪ {2 * i + 2, 2 * i + 3}) = Struct14 1 ({0, 1} ∪ {2 * i + 2, 2 * i + 3}) := by
    have one := fun l (hl : l ∈ ({0, 1} ∪ {2 * i + 2, 2 * i + 3} : Finset ℕ)) => mem38 (1 : fn85 p j) hl
    have h6 := fun l (hl : l ∈ ({0, 1} ∪ {2 * i + 2, 2 * i + 3} : Finset ℕ)) => mem38 (eqZeroEq p j i) hl
    refine struct_eq_struct ?_ ?_ <;>
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, or_imp, forall_and, forall_eq] at one h6 ⊢
    · rw [b₀, b₁, b₃, b₄]
      exact ⟨⟨add_mem one.1.1 one.2.1, add_mem one.1.2 one.2.2⟩, one.2⟩
    · rw [b₀, b₁, b₃, b₄] at h6
      exact ⟨⟨(Submodule.add_mem_iff_left _ h6.2.1).1 h6.1.1,
        (Submodule.add_mem_iff_left _ h6.2.2).1 h6.1.2⟩, h6.2⟩
  rw [← dist_eq_zero, ← (dist_unit_eq_dist3 h hG O.T (fn228.mem_closureAbs2 (fn228.fn287 h hG sp (fn228.box h hG field101 m₃ m₄)))
      (fn228.mem_closureAbs2 (fn228.box h hG field101 hΦ.memOneZeroOneUpperEnd x2))).1, (dist_unit_eq_dist3 h hG O.T (fn228.mem_closureAbs2 m₃) (fn228.mem_closureAbs2 m₄)).2.1,
    (dist_unit_eq_dist3 h hG O.T (fn228.mem_closureAbs2 hΦ.memOneZeroOneUpperEnd) (fn228.mem_closureAbs2 x2)).2.1, dist_eq_zero]
  change O.eq53 _ ⊞₂ O.eq53 _ = O.eq53 _ ⊞₂ O.eq53 _
  rw [g₁, g₂, hΦ.eq53, e₀, e₁, c₀, c₁, upperEnd_basisVec_zero_add_basisVec_mul_add h hG]

theorem ZeroEq.dependsOnRV (hΦ : ZeroEq O u Φ) : DependsOnRV (fn280 p j 0 1) Φ := fun γ hγ => by
  obtain ⟨I, hI⟩ := γ.2
  obtain ⟨i, field35⟩ := zero_eq7 (p := p) (j := j) I
  replace field35 := field35 i le_rfl
  obtain ⟨a₀, a₁, a₂⟩ := absEq_eqMul_eq_basisVec (p := p) (j := j) i
  obtain ⟨c₀, c₁, c₂, c₃, c₄⟩ := absEq_zeroMul_eq_basisVec (p := p) (j := j) i
  have x2 := generalPosition_unionOmit_paired_basisVec (p := p) (j := j) (a := 2 * i + 2) (b := 2 * i + 3) (by omega)
  have keep : ∀ {Γ : Type} {Z : Omega → Γ}, permute γ Z = Z → ∀ ω, Z (γ.1 ω) = Z ω := fun e ω => by
    simpa using (congrFun e (γ.1 ω)).symm
  have k₀ := keep hγ
  have k₁ := keep (Renaming.permute_eq4 hI field35.symm x2.fn24)
  have moveOneOffPart := evensUnion_zero_one_moveOne (g := zeroMulAdd p j i) (by omega) c₂ c₃ c₄
  have cov' := evensUnion_zero_one_moveOne (g := eqMulAdd p j i * zeroMulAdd p j i) (m := 2 * i + 2) (m' := 2 * i + 3) (by omega)
    (by rw [absEq_mul_eq_one, c₂]; exact a₂ 0 (by omega) (by omega)) (by rw [absEq_mul_eq_one, c₃]; exact a₂ 1 (by omega) (by omega))
    fun l h₀ h₁ h₂ h₃ => by rw [absEq_mul_eq_one, c₄ l h₀ h₁ h₂ h₃]; exact a₂ l h₂ h₃
  have is := evensUnion_paired_linForm_absEq (zeroMulAdd p j i) zero_ne_one
  have is' := evensUnion_paired_linForm_absEq (eqMulAdd p j i * zeroMulAdd p j i) zero_ne_one
  rw [c₀, c₁] at is
  rw [absEq_mul_eq_one, absEq_mul_eq_one, c₀, c₁, ← absEqGt, ← absEqGt, a₀, a₁, linFormEvensAbbrev, linFormEvensAbbrev, linForm_add_eq_linForm_add_linForm, linForm_add_eq_linForm_add_linForm] at is'
  have on : SupportedIn (unionOmitFact p j (2 * i + 2) (2 * i + 3)) (fn258 _ evens (zeroMulAdd p j i) • Φ) :=
    oneEq_supported_iff_supportedIn2.1 ((Struct4.iff2 (is.symm.trans x2.is) moveOneOffPart _).1 (hΦ.move h hG _).2.2)
  have fixed : γ • fn258 _ evens (eqMulAdd p j i * zeroMulAdd p j i) • Φ = fn258 _ evens (eqMulAdd p j i * zeroMulAdd p j i) • Φ :=
    smul_eq (hΦ.move h hG _).2.2 (fun ω => is' ▸ Prod.ext
        (congrArg₂ (· + ·) (congrArg Prod.fst (k₀ ω)) (congrArg Prod.fst (k₁ ω)))
        (congrArg₂ (· + ·) (congrArg Prod.snd (k₀ ω)) (congrArg Prod.snd (k₁ ω))))
      fun a b e => cov' ▸ offPart_one hI field35 (cov' ▸ e)
  have e := congrArg (γ • ·) (hΦ.flat h hG i)
  simp only [smulEqSmul] at e
  rw [fixed, on γ I hI field35, hΦ.flat h hG i] at e
  have off := hΦ.on.offPart (W := W) (disjoint_unionOmit (a := 2 * i + 2) (b := 2 * i + 3) (by omega))
  rw [← dist_eq_zero, ← (dist_eq_dist_and (hΦ.inPolar.g _) (oneEq_supported_iff_supportedIn2.2 on) (oneEq_pred_iff_stepDef.2 (off.g hI field35)) (oneEq_pred_iff_stepDef.2 off)).1,
    eq70, ← e, eq70, dist_self]

end CoreLib.ModP.NSFn2
