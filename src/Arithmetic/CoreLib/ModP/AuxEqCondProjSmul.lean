module

public import Arithmetic.CoreLib.ModP.EqvIsUniformImp
import Arithmetic.CoreLib.ModP.IndepPaired
import Arithmetic.CoreLib.ModP.FactorsThruCoordsOn

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace CoreLib.ModP
open MetricCone Convexity
variable {K : Type} [Field K] (W : FieldSystem K) {Γ Δ Θ : Type}

open Classical in
def zero3 (θ : ℝ≥0) (u : W.M.F) : W.M.F :=
  if h : ExistsDependsOnRVCoordsOn u then condProj (coordsOn h.choose) (u ⊞₂ θ • leSubTopDef W h.choose) else u
open Classical in
def aux28 [Fintype Γ] [AddCommGroup Γ] (l : ℝ≥0) (y : (Omega → Γ) → W.M.F) (E : Omega → Γ) : W.M.F :=
  if h : ∃ E' : Omega → Γ, IsUniform (paired E E') then condProj E (y h.choose ⊞₂ l • ofRV W fun ω => E ω + h.choose ω) else 0

variable {W} [W.IsDense]
private theorem zero_eq_condProj_coordsOn {I : Finset CoordIdx} {u : W.M.F} (hu : ExistsDependsOnRVCoordsOn u) (hI : SupportedIn I u) (θ : ℝ≥0) :
    zero3 W θ u = condProj (coordsOn I) (u ⊞₂ θ • leSubTopDef W I) := by
  rw [zero3, dite_eq_left hu]
  exact NSCondProjCoords.condProj_coordsOn_smul_leSub_eq_condProj (hu.choose_spec.supportedIn5 (NSCondProjCoords.dependsOn_coordsOn_set_coordIdx _)) hI θ
omit [W.IsDense] in
private theorem ExistsDependsOnRVCoordsOn.g {u : W.M.F} (hu : ExistsDependsOnRVCoordsOn u) (g : Ren) : ExistsDependsOnRVCoordsOn (g • u) :=
  let ⟨I, hI⟩ := hu
  (hI.smul g).existsDepends ((isUniform_coordsOn I).1.permute g)
omit [W.IsDense] in
private theorem factorsThru_and_factorsThru {Z : Omega → Γ} {Z' : Omega → Δ} (h : Setoid.ker Z = Setoid.ker Z') :
    FactorsThru Z Z' ∧ FactorsThru Z' Z := ⟨fun _ _ e => h.ge e, fun _ _ e => h.le e⟩

theorem smul_zero_eq_zero_smul (g : Ren) {u : W.M.F} (hu : ExistsDependsOnRVCoordsOn u) (θ : ℝ≥0) : g • zero3 W θ u = zero3 W θ (g • u) := by
  obtain ⟨J, tendstoAtTop⟩ := g.2
  obtain ⟨I, hI⟩ := id hu
  have hg := tendstoAtTop.mono (Finset.subset_union_right (s₁ := I))
  have on := (hI.supportedIn5 (NSCondProjCoords.dependsOn_coordsOn_set_coordIdx I)).mono (Finset.subset_union_left (s₂ := J))
  have statement_eq := factorsThru_and_factorsThru ((ker_permute_eq_move g (coordsOn (I ∪ J))).trans (hg.ofCoords_move_eq_ofCoords_move.1.trans (ker_coordsOn_eq_ofCoords _).symm))
  rw [zero_eq_condProj_coordsOn hu on, zero_eq_condProj_coordsOn (hu.g g) (on.renaming hg), smul_condProj_eq_condProj, smulEqSmul, smul_comm, NSCondProjCoords.smul_leSub_eq_leSub2 hg,
    condProj_eq_condProj statement_eq.1 statement_eq.2]
theorem zero_eq_zero11 {B : Struct4} {T : Omega → Γ} (hB : B.Is T) {u : W.M.F} (hu : DependsOnRV T u) (θ : ℝ≥0) :
    zero3 W θ u = condProj T (u ⊞₂ θ • B.sub6 W) := by
  have plus := (hu.existsDepends hB.loc2).g B.g⁻¹
  have statement_eq := factorsThru_and_factorsThru ((ker_permute_eq_move B.g (coordsOn B.I)).trans hB.symm)
  rw [← smul_inv_smul B.g (zero3 W θ u), smul_zero_eq_zero_smul _ (hu.existsDepends hB.loc2), zero_eq_condProj_coordsOn plus (hu.on hB.ge), smul_condProj_eq_condProj, smulEqSmul,
    smul_inv_smul, smul_comm, condProj_eq_condProj statement_eq.1 statement_eq.2, Struct4.sub6]
theorem dist_zero_le_dist {u u' : W.M.F} (hu : ExistsDependsOnRVCoordsOn u) (hu' : ExistsDependsOnRVCoordsOn u') (θ : ℝ≥0) :
    dist (zero3 W θ u) (zero3 W θ u') ≤ dist u u' := by
  obtain ⟨I, hI⟩ := id hu
  obtain ⟨J, tendstoAtTop⟩ := id hu'
  rw [zero_eq_condProj_coordsOn hu ((hI.supportedIn5 (NSCondProjCoords.dependsOn_coordsOn_set_coordIdx I)).mono (Finset.subset_union_left (s₂ := J))),
    zero_eq_condProj_coordsOn hu' ((tendstoAtTop.supportedIn5 (NSCondProjCoords.dependsOn_coordsOn_set_coordIdx J)).mono (Finset.subset_union_right (s₁ := I)))]
  refine ((lipschitzWith_one_proj ((zeroZero_abs_dependsOnRV_and _).1.isClosedConvex (zeroZero_abs_dependsOnRV_and _).2)).dist_le_mul _ _).trans ?_
  simpa using dist_dist2 u (θ • leSubTopDef W (I ∪ J)) u' (θ • leSubTopDef W (I ∪ J))
theorem dependsOnRV_zero2 {Z : Omega → Γ} (eqGt5 : Loc Z) {u : W.M.F} (hu : DependsOnRV Z u) (θ : ℝ≥0) : DependsOnRV Z (zero3 W θ u) :=
  fun g hg => by rw [smul_zero_eq_zero_smul g (hu.existsDepends eqGt5), hu g hg]

private theorem dist_zero_powMul_zero_powMul_pow_le {B : Struct4} {T₁ : Omega → Γ} {Z : Omega → Δ} (hB : B.Is T₁) (eqGt5 : B.LocAndLe Z) {u₁ powMulAddPowAdd : W.M.F}
    (h₁ : DependsOnRV T₁ u₁) (h₂ : DependsOnRV Z powMulAddPowAdd) (θ : ℝ≥0) (n₁ : InPolar u₁) (n₁' : InPolar (zero3 W θ u₁)) :
    dist (zero3 W θ (u₁ ⊞₂ powMulAddPowAdd)) (zero3 W θ u₁ ⊞₂ zero3 W θ powMulAddPowAdd) ^ 2 ≤
      2 * dist (u₁ ⊞₂ θ • B.sub6 W) (zero3 W θ u₁) * nrm (projAbsRenSmul (zero3 W θ powMulAddPowAdd)) := by
  obtain ⟨A, hA⟩ := (eqGt5.1.permute B.g⁻¹).aux258
  have moveOneOffPart : offPart B.I ≤ Setoid.ker (permute B.g⁻¹ Z) := by
    rw [← VarT.move_le_move_iff B.g.1, ker_permute_eq_move, ← VarT.move_mul, ← Subgroup.coe_mul, mul_inv_cancel]
    exact eqGt5.2
  have s3 : SupportedIn B.I (B.g⁻¹ • u₁) := h₁.on hB.ge
  have s4 : SupportedIn (A \ B.I) (B.g⁻¹ • powMulAddPowAdd) :=
    (h₂.smul B.g⁻¹).supportedIn5 (dependsOn_set_coordIdx_iff.2 ((ofCoords_eq_ofCoords_offPart A B.I).le.trans (sup_le hA moveOneOffPart)))
  have p₁ := h₁.existsDepends hB.loc2
  have p₂ := h₂.existsDepends eqGt5.1
  have p : ExistsDependsOnRVCoordsOn (u₁ ⊞₂ powMulAddPowAdd) := DependsOnRV.existsDepends ((zeroZero_abs_dependsOnRV_and _).1.box _ (h₁.mono (NSPred10.factorsThru_paired3 T₁ Z)) _
    (h₂.mono (NSPred10.factorsThru_paired T₁ Z))) (hB.loc2.paired eqGt5.1)
  have on : SupportedIn (B.I ∪ A \ B.I) (B.g⁻¹ • u₁ ⊞₂ B.g⁻¹ • powMulAddPowAdd) := (zeroZero_abs_supportedIn_and _).1.box
    _ (s3.mono Finset.subset_union_left) _ (s4.mono Finset.subset_union_right)
  have key := NSCondProjCoords.dist_condProj_coordsOn_union Finset.disjoint_sdiff s3 s4 θ (n₁.g _)
    (by rw [← zero_eq_condProj_coordsOn (p₁.g _) s3, ← smul_zero_eq_zero_smul _ p₁]; exact n₁'.g _)
  have neg : θ • leSubTopDef W B.I = B.g⁻¹ • θ • B.sub6 W := by rw [smul_comm, Struct4.sub6, inv_smul_smul]
  rwa [← zero_eq_condProj_coordsOn (smulEqSmul B.g⁻¹ u₁ powMulAddPowAdd ▸ p.g B.g⁻¹) on, ← zero_eq_condProj_coordsOn (p₁.g _) s3, ← zero_eq_condProj_coordsOn (p₂.g _) s4, ← smulEqSmul,
    ← smul_zero_eq_zero_smul _ p, ← smul_zero_eq_zero_smul _ p₁, ← smul_zero_eq_zero_smul _ p₂, neg, ← smulEqSmul, ← smulEqSmul, _root_.dist_smul, _root_.dist_smul,
    (projAbs_smul_eq_projAbs_and_smul_projAbs _ _).1] at key
theorem dist_zero_powMul_zero [Fintype Γ] {T₁ : Omega → Γ} {Z : Omega → Δ} (hT : IsUniform T₁) (h : Indep T₁ Z) {u₁ powMulAddPowAdd : W.M.F}
    (h₁ : DependsOnRV T₁ u₁) (h₂ : DependsOnRV Z powMulAddPowAdd) (θ : ℝ≥0) (n₁ : InPolar u₁) (n₁' : InPolar (zero3 W θ u₁)) :
    dist (zero3 W θ (u₁ ⊞₂ powMulAddPowAdd)) (zero3 W θ u₁ ⊞₂ zero3 W θ powMulAddPowAdd) ^ 2 ≤
      2 * (nrm u₁ + θ * √(H T₁)) * nrm (projAbsRenSmul (zero3 W θ powMulAddPowAdd)) := by
  obtain ⟨B, hB, eqGt5⟩ := hT.aux426 h
  refine (dist_zero_powMul_zero_powMul_pow_le hB eqGt5 h₁ h₂ θ n₁ n₁').trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ zero_le_two) (zero_le_nrm _))
  have neg : nrm (B.sub6 W) = √(H T₁) := by
    rw [(nrm_eq_nrm_and B.opposite2).1, hB.top, ← nrm_ofRV_pow_eq (W := W) hT.1, Real.sqrt_sq (zero_le_nrm _)]
  have fn103 := dist_triangle_left (u₁ ⊞₂ θ • B.sub6 W) 0 u₁
  rw [dist_eq_nrm2, nrm_smul_eq_mul_nrm, neg, add_comm] at fn103
  rw [zero_eq_zero11 hB h₁]
  exact (dist_proj_le_dist ((zeroZero_abs_dependsOnRV_and T₁).1.isClosedConvex (zeroZero_abs_dependsOnRV_and T₁).2) _ (zeroZero_abs_dependsOnRV_and T₁).1.zero).trans fn103
theorem zero_smul_ofRV_powMul [Fintype Γ] {T₁ : Omega → Γ} {Z : Omega → Δ} (hT : IsUniform T₁) (h : Indep T₁ Z) {powMulAddPowAdd : W.M.F} (h₂ : DependsOnRV Z powMulAddPowAdd)
    {θ ϱ : ℝ≥0} (hθ : θ ≤ ϱ) : zero3 W θ (ϱ • ofRV W T₁ ⊞₂ powMulAddPowAdd) = (ϱ - θ) • ofRV W T₁ ⊞₂ zero3 W θ powMulAddPowAdd := by
  obtain ⟨B, hB, eqGt5⟩ := hT.aux426 h
  have fix : ∀ c : ℝ≥0, DependsOnRV T₁ (c • ofRV W T₁) := fun c => (zeroZero_abs_dependsOnRV_and T₁).1.smul c _ (dependsOnRV_ofRV hT.1)
  have level : ϱ • ofRV W T₁ ⊞₂ θ • B.sub6 W = (ϱ - θ) • ofRV W T₁ := by
    have := ((struct_zero3 _ _).smul_eq_add_smul_and_add_smul (B.opposite2 (W := W)) (ϱ - θ) θ).2
    rwa [tsub_add_cancel_of_le hθ, zero_eq10, zero_eq10, hB.top] at this
  have h6 : zero3 W θ (ϱ • ofRV W T₁) = (ϱ - θ) • ofRV W T₁ := by
    rw [zero_eq_zero11 hB (fix ϱ), level]
    exact proj_eq3 ((zeroZero_abs_dependsOnRV_and T₁).1.isClosedConvex (zeroZero_abs_dependsOnRV_and T₁).2) (fix _)
  have key := dist_zero_powMul_zero_powMul_pow_le hB eqGt5 (fix ϱ) h₂ θ ((inPolar_ofRV3 hT.1).smul ϱ) (h6 ▸ (inPolar_ofRV3 hT.1).smul _)
  rw [level, h6, dist_self, mul_zero, zero_mul] at key
  exact dist_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm key (sq_nonneg _)))

variable [Fintype Γ] [AddCommGroup Γ]
omit [W.IsDense] in
private theorem smul_condProj_smul_ofRV {y : (Omega → Γ) → W.M.F} (hy : Eqv y) (l : ℝ≥0) {E E' : Omega → Γ} (h : IsUniform (paired E E'))
    (g : Ren) : g • condProj E (y E' ⊞₂ l • ofRV W fun ω => E ω + E' ω) =
      condProj (permute g E) (y (permute g E') ⊞₂ l • ofRV W fun ω => permute g E ω + permute g E' ω) := by
  rw [smul_condProj_eq_condProj, smulEqSmul, hy g E' (isUniform_paired_iff_isUniform.1 h).2.1, smul_comm,
    smul_ofRV_eq_ofRV g (show Loc fun ω => E ω + E' ω from h.1.comp fun p => p.1 + p.2)]
  rfl
omit [W.IsDense] in
theorem aux_eq_condProj_smul {y : (Omega → Γ) → W.M.F} (hy : Eqv y) (l : ℝ≥0) {E E' : Omega → Γ} (h : IsUniform (paired E E')) :
    aux28 W l y E = condProj E (y E' ⊞₂ l • ofRV W fun ω => E ω + E' ω) := by
  have ex : ∃ E' : Omega → Γ, IsUniform (paired E E') := ⟨E', h⟩
  obtain ⟨-, u₀, i₀⟩ := isUniform_paired_iff_isUniform.1 ex.choose_spec
  obtain ⟨-, u, i⟩ := isUniform_paired_iff_isUniform.1 h
  obtain ⟨g, move, keep⟩ := NSPred10.permute_eq5 u₀ u i₀.symm i.symm
  have := smul_condProj_smul_ofRV hy l ex.choose_spec g
  rw [move, keep] at this
  rw [aux28, dite_eq_left ex, ← this]
  exact ((proj_mem_and_inner_ (zeroZero_abs_dependsOnRV_and E).1 (zeroZero_abs_dependsOnRV_and E).2 _).1 g keep).symm
omit [W.IsDense] in
theorem eqv_aux3 {y : (Omega → Γ) → W.M.F} (hy : Eqv y) (l : ℝ≥0) : Eqv (aux28 W l y) := fun g E hE => by
  obtain ⟨E', x2, ind⟩ := isUniform_and_indep_of_exists_omega Γ hE.1
  have h := isUniform_paired_iff_isUniform.2 ⟨hE, x2, ind.symm⟩
  rw [aux_eq_condProj_smul hy l h, smul_condProj_smul_ofRV hy l h, aux_eq_condProj_smul hy l (E := permute g E) (E' := permute g E') (h.permute g)]

private theorem smul_ofRV_aux_eq {y : (Omega → Γ) → W.M.F} (hy : Eqv y) (l : ℝ≥0) {A D E' : Omega → Γ} (t : NSPred10.Pred9 A D E')
    (x2 : IsUniform E') : l • ofRV W D ⊞₂ aux28 W l y A =
      condProj (paired D A) (y E' ⊞₂ l • ofRV W (paired D fun ω => A ω + E' ω)) := by
  have sum : FactorsThru (fun ω => A ω + E' ω) (paired A E') := NSPred10.factorsThru (fun p : Γ × Γ => p.1 + p.2) (paired A E')
  have n := (inPolar_ofRV3 (W := W) t.isUniform3.1).smul l
  have mulVarWtZero : DependsOnRV D (l • ofRV W D) := (zeroZero_abs_dependsOnRV_and D).1.smul l _ (dependsOnRV_ofRV t.isUniform3.1)
  have d4 : DependsOnRV (paired A E') (y E') := (hy.dependsOnRV x2).mono (NSPred10.factorsThru_paired A E')
  have h6 : DependsOnRV (paired A E') (l • ofRV W fun ω => A ω + E' ω) :=
    (zeroZero_abs_dependsOnRV_and _).1.smul l _ ((dependsOnRV_ofRV (t.indep_paired2.2.1.aux405 sum)).mono sum)
  rw [aux_eq_condProj_smul hy l (isUniform_paired_iff_isUniform.2 ⟨t.isUniform2, x2, t.indep9⟩),
    ← condProj_paired_eq_condProj t.indep_paired2 (NSPred10.factorsThru_paired3 A E') n mulVarWtZero ((zeroZero_abs_dependsOnRV_and _).1.box _ d4 _ h6), eq70 (y E'),
    (dist_eq_dist_and_eq t.indep_paired2 n mulVarWtZero h6 d4).2, ← smul_eq_smul, ← (ofRV_paired_eq_ofRV (t.indep_paired2.mono (NSPred10.factorsThru3 D) sum)).1, eq70]
theorem aux298 {y : (Omega → Γ) → W.M.F} (hy : Eqv y) (l : ℝ≥0) : Le (aux28 W l y) fun E => l • ofRV W E := by
  intro E D h
  obtain ⟨hE, hD, ind⟩ := isUniform_paired_iff_isUniform.1 h
  obtain ⟨E', x2, x3⟩ := isUniform_and_indep_of_exists_omega Γ h.1
  have t : NSPred10.Pred9 E D E' := ⟨hE, hD, (x3.eq520 ind).2.mono (NSPred10.factorsThru3 E)
    (NSPred10.factorsThru Prod.swap (paired E' D)), (NSPred10.indep8 x3).symm⟩
  have eq_gt : ∀ A : Omega → Γ, FactorsThru (paired D fun ω => A ω + D ω) (paired D A) ∧
      FactorsThru (paired D A) (paired D fun ω => A ω + D ω) := fun A =>
    ⟨NSPred10.factorsThru (fun p : Γ × Γ => (p.1, p.2 + p.1)) (paired D A), fun ω ω' e => by
      obtain ⟨e₁, e₂⟩ := Prod.ext_iff.1 e
      exact Prod.ext e₁ (add_right_cancel (e₂.trans (congrArg _ e₁.symm)))⟩
  have sum : (fun ω => E ω + D ω + E' ω) = fun ω => E ω + E' ω + D ω := funext fun _ => add_right_comm _ _ _
  rw [eq70, eq70 (aux28 W l y E), smul_ofRV_aux_eq hy l t x2, smul_ofRV_aux_eq hy l (t.left Prod.fst) x2, sum,
    condProj_eq_condProj (eq_gt E).1 (eq_gt E).2, ofRV_eq_ofRV3 (eq_gt fun ω => E ω + E' ω).1 (eq_gt _).2]

end CoreLib.ModP
