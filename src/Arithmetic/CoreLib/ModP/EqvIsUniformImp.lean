module

public import Arithmetic.CoreLib.ModP.InPolarOfRV
import Arithmetic.CoreLib.ModP.NrmPowEqNrm

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace CoreLib.ModP
open MetricCone Convexity NSPred10
variable {K : Type} [Field K] {W : FieldSystem K} {Γ Δ Θ Γ' Δ' : Type}

def IsUniformImpIndep [Fintype Γ] [AddCommGroup Γ] (δ : ℝ) (x : (Omega → Γ) → W.M.F) (Z : Omega → Δ) (f : Δ → Γ)
    (y : W.M.F) : Prop :=
  ∀ E, IsUniform E → Indep E Z → dist (x (fun ω => E ω + f (Z ω)) ⊞₂ y) (x E ⊞₂ y) ≤ δ
def IsUniformPairedImp [Fintype Γ] [AddCommGroup Γ] (δ : ℝ) (x y : (Omega → Γ) → W.M.F) : Prop :=
  ∀ E E', IsUniform (paired E E') → dist (x (fun ω => E ω + E' ω) ⊞₂ y E') (x E ⊞₂ y E') ≤ δ
def Le [Fintype Γ] [AddCommGroup Γ] (x y : (Omega → Γ) → W.M.F) : Prop :=
  ∀ E E', IsUniform (paired E E') → x (fun ω => E ω + E' ω) ⊞₂ y E' = x E ⊞₂ y E'
structure EqvIsUniformImp [Fintype Γ] (x : (Omega → Γ) → W.M.F) : Prop where
  eqv : Eqv x
  inPolar : ∀ E, IsUniform E → InPolar (x E)

variable [W.IsDense]
private theorem inner__eq_inner_3 {Z : Omega → Γ} {Z' : Omega → Δ} (h : Indep Z Z') {x y u : W.M.F} (hN : InPolar x) (hx : DependsOnRV Z x)
    (hy : DependsOnRV Z' y) (hu : DependsOnRV Z' u) : inner_ (x ⊞₂ y) u = inner_ y u := by
  have zero : InPolar (0 : W.M.F) := fun p _ => (inner__zero_eq_zero4 p).le
  simpa using (dist_pow_eq_dist4 h hN zero ((zero_eq x).symm ▸ hN) hx (zeroZero_abs_dependsOnRV_and Z).1.zero hy hu).2.1

private theorem dist_condProj_sub_nrm {I I' : Finset CoordIdx} (hd : Disjoint I I') {Z : Omega → Γ} {Z' : Omega → Δ}
    (eqGt5 : DependsOn Z (I : Set CoordIdx)) (hZ' : DependsOn Z' (I' : Set CoordIdx)) {x y u : W.M.F} (hx : SupportedIn I x)
    (hy : SupportedIn I' y) (hN : InPolar x) (hu : DependsOnRV (paired Z Z') u) :
    dist x (condProj Z x) - nrm (projAbsRenSmul y) ≤ dist (x ⊞₂ y) u := by
  have cc := (zeroZero_abs_dependsOnRV_and (X := W.M.F) Z).1.isClosedConvex (zeroZero_abs_dependsOnRV_and Z).2
  have subLe := (lipschitzWith_one_proj ((zeroZero_abs_supportedIn_and (X := W.M.F) I).1.isClosedConvex (zeroZero_abs_supportedIn_and I).2)).dist_le_mul (x ⊞₂ y) u
  change dist (projAbsSupportedIn I _) (projAbsSupportedIn I _) ≤ _ at subLe
  rw [projAbs_eq_projAbs2 hd hN hx hy, projAbs_eq_condProj hd eqGt5 hZ' hu, NNReal.coe_one, one_mul] at subLe
  have imp2 : dist x (condProj Z x) ≤ dist x (condProj Z u) := dist_proj_le_dist cc x (proj_mem cc u)
  have fn103 := dist_triangle x (x ⊞₂ projAbsRenSmul y) (condProj Z u)
  rw [dist_eq_nrm2] at fn103
  linarith

theorem dist_condProj_paired_condProj2 {I I' : Finset CoordIdx} (hd : Disjoint I I') {Z : Omega → Γ} {Z' : Omega → Δ} (eqGt5 : DependsOn Z (I : Set CoordIdx))
    (hZ' : DependsOn Z' (I' : Set CoordIdx)) {x y : W.M.F} (hx : SupportedIn I x) (hy : SupportedIn I' y) (hN : InPolar x)
    (hN₀ : InPolar (condProj Z x)) : dist (condProj (paired Z Z') (x ⊞₂ y)) (condProj Z x ⊞₂ condProj Z' y) ^ 2 ≤
      2 * dist x (condProj Z x) * nrm (projAbsRenSmul (condProj Z' y)) := by
  obtain ⟨cone, closed⟩ := zeroZero_abs_dependsOnRV_and (X := W.M.F) (paired Z Z')
  obtain ⟨fx, h9, -⟩ := proj_mem_and_inner_ (zeroZero_abs_dependsOnRV_and Z).1 (zeroZero_abs_dependsOnRV_and Z).2 x
  obtain ⟨h6, h10, -⟩ := proj_mem_and_inner_ (zeroZero_abs_dependsOnRV_and Z').1 (zeroZero_abs_dependsOnRV_and Z').2 y
  have eq31 := nrm_pow_eq_nrm (zeroZero_abs_dependsOnRV_and Z).1 (zeroZero_abs_dependsOnRV_and Z).2 x
  change DependsOnRV Z (condProj Z x) at fx
  change DependsOnRV Z' (condProj Z' y) at h6
  change inner_ x (condProj Z x) = nrm (condProj Z x) ^ 2 at h9
  change inner_ y (condProj Z' y) = nrm (condProj Z' y) ^ 2 at h10
  change _ = nrm (condProj Z x) ^ 2 + dist x (condProj Z x) ^ 2 at eq31
  generalize hx₀ : condProj Z x = x₀ at *
  generalize hy₀ : condProj Z' y = y₀ at *
  have h11 := fx.supportedIn5 eqGt5
  have h14 := h6.supportedIn5 hZ'
  have step₁ : nrm (condProj (paired Z Z') (x ⊞₂ y)) ≤ nrm (condProj (paired Z Z') (x ⊞₂ y₀)) :=
    nrm_proj_le_nrm cone closed fun u hu => hy₀ ▸ inner__le_inner__condProj hd hZ' hN hx hy fun g J hg r tendstoAtTop =>
      hu g (funext fun ω => Prod.ext (congrFun (Renaming.permute_eq4 r tendstoAtTop eqGt5) ω) (congrFun hg ω))
  have field35 := dist_condProj_sub_nrm hd eqGt5 hZ' hx h14 hN (proj_mem (cone.isClosedConvex closed) (x ⊞₂ y₀))
  have elimZeroEq3 := nrm_pow_eq_nrm cone closed (x ⊞₂ y₀)
  rw [hx₀] at field35
  rw [nrm_pow_eq_nrm_pow_add_nrm, inner__eq_zero22 hd hN hx h14] at elimZeroEq3
  have step₂ : nrm (condProj (paired Z Z') (x ⊞₂ y₀)) ^ 2 ≤
      nrm x₀ ^ 2 + nrm y₀ ^ 2 + 2 * dist x x₀ * nrm (projAbsRenSmul y₀) := by
    have a₀ : 0 ≤ dist x x₀ := dist_nonneg
    have b₀ := zero_le_nrm (projAbsRenSmul y₀)
    have d₀ : 0 ≤ dist (x ⊞₂ y₀) (proj {y | DependsOnRV (paired Z Z') y} (x ⊞₂ y₀)) := dist_nonneg
    rw [condProj]
    rcases le_total (dist x x₀) (nrm (projAbsRenSmul y₀)) with h | h <;> nlinarith
  have h15 : nrm x₀ ^ 2 + nrm y₀ ^ 2 ≤ inner_ (x ⊞₂ y) (x₀ ⊞₂ y₀) := by
    have h₁ := inner__add_inner__inner_ (x ⊞₂ y) x₀ y₀
    have h₂ := inner__add_inner__inner_ x₀ x y
    have h₃ := inner__add_inner__inner_ y₀ x y
    rw [inner__eq_zero22 hd hN₀ h11 hy, inner__eq_inner_ x₀, inner__eq_inner_ x₀] at h₂
    rw [inner__eq_inner_ y₀, inner__eq_inner_ y₀, inner__eq_inner_ y₀, inner__eq_zero22 hd hN hx h14] at h₃
    linarith
  have mem : x₀ ⊞₂ y₀ ∈ {v : W.M.F | DependsOnRV (paired Z Z') v} :=
    cone.box _ (fx.mono (factorsThru_paired3 Z Z')) _ (h6.mono (factorsThru_paired Z Z'))
  have imp2 := (proj_mem_and_inner_ cone closed (x ⊞₂ y)).2.2.2.2 _ mem
  rw [nrm_pow_eq_nrm_pow_add_nrm, inner__eq_zero22 hd hN₀ h11 h14, dist_comm] at imp2
  have sq := pow_le_pow_left₀ (zero_le_nrm _) step₁ 2
  rw [condProj] at sq ⊢
  linarith
theorem dist_condProj_paired_condProj_pow_le_mul {Z₁ : Omega → Γ'} {Z₂ : Omega → Δ'} (h : Indep Z₁ Z₂) {Z : Omega → Γ} {Z' : Omega → Δ} (eqGt5 : FactorsThru Z Z₁)
    (hZ' : FactorsThru Z' Z₂) {x y : W.M.F} (hx : DependsOnRV Z₁ x) (hy : DependsOnRV Z₂ y) (hN : InPolar x) (hN₀ : InPolar (condProj Z x)) :
    dist (condProj (paired Z Z') (x ⊞₂ y)) (condProj Z x ⊞₂ condProj Z' y) ^ 2 ≤
      2 * dist x (condProj Z x) * nrm (projAbsRenSmul (condProj Z' y)) := by
  obtain ⟨g, I, I', hd, h₁, h₂⟩ := and_permute h
  have := dist_condProj_paired_condProj2 hd (dependsOn2 h₁ (factorsThru_permute eqGt5 g)) (dependsOn2 h₂ (factorsThru_permute hZ' g))
    ((hx.smul g).supportedIn5 h₁) ((hy.smul g).supportedIn5 h₂) (hN.g g) (smul_condProj_eq_condProj g Z x ▸ hN₀.g g)
  rwa [← smulEqSmul, ← smul_condProj_eq_condProj, ← smul_condProj_eq_condProj, ← smulEqSmul, (projAbs_smul_eq_projAbs_and_smul_projAbs g _).1, _root_.dist_smul g,
    show paired (permute g Z) (permute g Z') = permute g (paired Z Z') from rfl, ← smul_condProj_eq_condProj, _root_.dist_smul g] at this
omit [W.IsDense] in
private theorem condProj_eq2 {Z : Omega → Γ} {x : W.M.F} (h : DependsOnRV Z x) : condProj Z x = x :=
  proj_eq3 ((zeroZero_abs_dependsOnRV_and Z).1.isClosedConvex (zeroZero_abs_dependsOnRV_and Z).2) h
theorem condProj_paired_eq_condProj {Z₁ : Omega → Γ} {Z₃ : Omega → Θ} {Z : Omega → Γ'} (h : Indep Z₁ Z₃) (eqGt5 : FactorsThru Z Z₃) {x₁ u : W.M.F}
    (n₁ : InPolar x₁) (f₁ : DependsOnRV Z₁ x₁) (hu : DependsOnRV Z₃ u) : condProj (paired Z₁ Z) (x₁ ⊞₂ u) = x₁ ⊞₂ condProj Z u := by
  have := dist_condProj_paired_condProj_pow_le_mul h (factorsThru3 Z₁) eqGt5 f₁ hu n₁ ((condProj_eq2 f₁).symm ▸ n₁)
  rw [condProj_eq2 f₁, dist_self, mul_zero, zero_mul] at this
  exact dist_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm this (sq_nonneg _)))
theorem condProj_eq_condProj4 {Z₂ : Omega → Δ} {Z₃ : Omega → Θ} {Z : Omega → Γ'} (h : Indep Z₂ Z₃) (eqGt5 : FactorsThru Z Z₃) {x₂ u : W.M.F}
    (n₂ : InPolar x₂) (f₂ : DependsOnRV Z₂ x₂) (hu : DependsOnRV Z₃ u) : condProj Z (x₂ ⊞₂ u) = condProj Z u :=
  proj_eq_proj2 (zeroZero_abs_dependsOnRV_and Z).1 (zeroZero_abs_dependsOnRV_and Z).2 fun _ fn94 => inner__eq_inner_3 h n₂ f₂ hu (DependsOnRV.mono fn94 eqGt5)
theorem condProj_paired_eq_condProj2 {Z₁ : Omega → Γ} {Z₂ : Omega → Δ} {Z₃ : Omega → Θ} {Z : Omega → Γ'} (h₁ : Indep Z₁ (paired Z₂ Z₃)) (h₂ : Indep Z₂ Z₃)
    (eqGt5 : FactorsThru Z Z₃) {x₁ x₂ u : W.M.F} (n₁ : InPolar x₁) (f₁ : DependsOnRV Z₁ x₁) (n₂ : InPolar x₂) (f₂ : DependsOnRV Z₂ x₂)
    (hu : DependsOnRV Z₃ u) : condProj (paired Z₁ Z) (x₁ ⊞₂ (x₂ ⊞₂ u)) = x₁ ⊞₂ condProj Z u := by
  rw [condProj_paired_eq_condProj h₁ (fun _ _ e => eqGt5 _ _ (congrArg Prod.snd e)) n₁ f₁
    ((zeroZero_abs_dependsOnRV_and _).1.box _ (f₂.mono (factorsThru_paired3 Z₂ Z₃)) _ (hu.mono (factorsThru_paired Z₂ Z₃))), condProj_eq_condProj4 h₂ eqGt5 n₂ f₂ hu]

variable [Fintype Γ] [AddCommGroup Γ]
omit [W.IsDense] in
theorem le_iff_le3 {x y : (Omega → Γ) → W.M.F} : Le x y ↔ IsUniformPairedImp 0 x y := by simp only [Le, IsUniformPairedImp, dist_le_zero]
omit [W.IsDense] in
theorem isUniform_of_isUniform_iff {δ : ℝ} {x y : (Omega → Γ) → W.M.F} : IsUniformPairedImp δ x y ↔ ∀ E', IsUniform E' → IsUniformImpIndep δ x E' id (y E') :=
  ⟨fun h E' x2 E hE hi => h E E' (isUniform_paired_iff_isUniform.2 ⟨hE, x2, hi⟩),
    fun h E E' hE => let ⟨a, b, c⟩ := isUniform_paired_iff_isUniform.1 hE; h E' b E a c⟩
omit [W.IsDense] in
theorem isUniform10 {δ : ℝ} {x : (Omega → Γ) → W.M.F} (hx : Eqv x) {Z : Omega → Δ} {f : Δ → Γ} {y : W.M.F}
    (hy : DependsOnRV Z y) {E : Omega → Γ} (hE : IsUniform E) (hi : Indep E Z)
    (h : dist (x (fun ω => E ω + f (Z ω)) ⊞₂ y) (x E ⊞₂ y) ≤ δ) : IsUniformImpIndep δ x Z f y := by
  intro E' x2 hi'
  obtain ⟨g, rfl, keep⟩ := NSPred10.permute_eq5 hE x2 hi hi'
  rw [← _root_.dist_smul g, smulEqSmul, smulEqSmul, hy g keep, hx g E hE, hx g _ (shift hE hi f).1] at h
  have one3 : permute g (fun ω => E ω + f (Z ω)) = fun ω => permute g E ω + f (permute g Z ω) := rfl
  rwa [one3, keep] at h
omit [W.IsDense] in
theorem Le.smul {x y : (Omega → Γ) → W.M.F} (h : Le x y) (c : ℝ≥0) : Le (fun E => c • x E) fun E => c • y E :=
  fun E E' hE => by rw [← smul_eq_smul, ← smul_eq_smul, h E E' hE]
omit [W.IsDense] in
theorem ofRV_omega_imp_ofRV : Le (ofRV W : (Omega → Γ) → W.M.F) (ofRV W) := fun E E' hE => by
  obtain ⟨u, -, ind⟩ := isUniform_paired_iff_isUniform.1 hE
  rw [← (ofRV_paired_eq_ofRV ind).1, ← (ofRV_paired_eq_ofRV (shift u ind fun c => c).2).1]
  exact ofRV_eq_ofRV3 (factorsThru (fun p : Γ × Γ => (p.1 + p.2, p.2)) (paired E E')) fun ω ω' e => by
    obtain ⟨e₁, e₂⟩ := Prod.ext_iff.1 e
    exact Prod.ext (add_right_cancel (e₁.trans (congrArg _ e₂.symm))) e₂
set_option linter.unusedSectionVars false in
omit [W.IsDense] in
theorem eqvIs_ofRV_omega_imp : EqvIsUniformImp (ofRV W : (Omega → Γ) → W.M.F) := ⟨eqv_ofRV_omega_imp, fun _ hE => inPolar_ofRV3 hE.1⟩
set_option linter.unusedVariables false in
set_option linter.unusedSectionVars false in
theorem Le.smul_mul2 {x y : (Omega → Γ) → W.M.F} (hx : Eqv x) (hy : Eqv y) (h : Le x y) (m : ℕ) {E E' : Omega → Γ}
    (hE : IsUniform (paired E E')) : x (fun ω => E ω + m • E' ω) ⊞₂ y E' = x E ⊞₂ y E' := by
  obtain ⟨u, u', ind⟩ := isUniform_paired_iff_isUniform.1 hE
  induction m with
  | zero => simp
  | succ m ih =>
    obtain ⟨v, x3⟩ := shift u ind (m • ·)
    simp only [succ_nsmul, ← add_assoc]
    exact (h _ E' (isUniform_paired_iff_isUniform.2 ⟨v, u', x3⟩)).trans ih
theorem IsUniformImpIndep.box {δ : ℝ} {x : (Omega → Γ) → W.M.F} (hx : EqvIsUniformImp x) {Z : Omega → Δ} {f : Δ → Γ} {y y' : W.M.F}
    (hy : DependsOnRV Z y) (hy' : DependsOnRV Z y') (h : IsUniformImpIndep δ x Z f y) : IsUniformImpIndep δ x Z f (y ⊞₂ y') := by
  intro E hE hi
  obtain ⟨v, ind⟩ := shift hE hi f
  rw [(dist_eq_dist_and_eq hi (hx.inPolar E hE) (hx.eqv.dependsOnRV hE) hy hy').2,
    (dist_eq_dist_and_eq ind (hx.inPolar _ v) (hx.eqv.dependsOnRV v) hy hy').2]
  exact (dist_dist2 _ _ _ _).trans (by rw [dist_self, add_zero]; exact h E hE hi)
set_option linter.unusedVariables false in
set_option linter.unusedSectionVars false in
theorem Le.eq_gt_smul_ofRV {x : (Omega → Γ) → W.M.F} (hx : Eqv x) {ϱ arg38 : ℝ≥0} (h : Le x fun E => ϱ • ofRV W E) (h9 : ϱ ≤ arg38) :
    Le x fun E => arg38 • ofRV W E := fun E E' hE => by
  obtain ⟨c, rfl⟩ := exists_add_of_le h9
  rw [← smul_eq_add_smul6, ← smul_eq_add_smul6, h E E' hE]
theorem zero_le_inner_9 {x : (Omega → Γ) → W.M.F} (hx : EqvIsUniformImp x) (hf : Le x x) {E : Omega → Γ} (hE : IsUniform E) {u : W.M.F}
    (hu : ExistsDependsOnRVCoordsOn u) : 0 ≤ inner_ (x E) u := by
  obtain ⟨I, hI⟩ := hu
  obtain ⟨D, hD, ind⟩ := isUniform_and_indep_of_exists_omega Γ (hE.1.paired (isUniform_coordsOn I).1)
  obtain ⟨v, x3⟩ := shift hD ind Prod.fst
  have x5 := hI.mono (factorsThru_paired E (coordsOn I))
  have sum : (fun ω => D ω + E ω) = fun ω => E ω + D ω := funext fun _ => add_comm _ _
  have flat := hf E D (isUniform_paired_iff_isUniform.2 ⟨hE, hD, (indep10 ind).symm⟩)
  have low := inner__add_inner__inner_ u (x fun ω => D ω + E ω) (x D)
  rw [inner__eq_inner_ u, inner__eq_inner_ u, inner__eq_inner_ u, inner__eq_zero8 x3 (hx.inPolar _ v) (hx.eqv.dependsOnRV v) x5,
    inner__eq_zero8 ind (hx.inPolar _ hD) (hx.eqv.dependsOnRV hD) x5, sum, flat, eq70,
    inner__eq_inner_3 ind (hx.inPolar _ hD) (hx.eqv.dependsOnRV hD) ((hx.eqv.dependsOnRV hE).mono (factorsThru_paired3 E _)) x5] at low
  simpa using low

omit [W.IsDense] [Fintype Γ] [AddCommGroup Γ] in
private theorem dependsOnRV_smul_ofRV {Z : Omega → Δ} (eqGt5 : Loc Z) (ϱ : ℝ≥0) : DependsOnRV Z (ϱ • ofRV W Z) :=
  (zeroZero_abs_dependsOnRV_and Z).1.smul ϱ _ (dependsOnRV_ofRV eqGt5)
omit [Fintype Γ] [AddCommGroup Γ] in
private theorem smul_ofRV_paired_eq {D : Omega → Γ} {T : Omega → Θ} {Z : Omega → Δ} (h : Indep D T) (eqGt5 : FactorsThru Z T) {a : W.M.F}
    (ha : DependsOnRV T a) (ϱ : ℝ≥0) : a ⊞₂ ϱ • ofRV W (paired D Z) = (a ⊞₂ ϱ • ofRV W D) ⊞₂ ϱ • ofRV W Z ∧
      a ⊞₂ ϱ • ofRV W (paired D Z) = ϱ • ofRV W D ⊞₂ (a ⊞₂ ϱ • ofRV W Z) := by
  have n := (inPolar_ofRV3 (W := W) h.1).smul ϱ
  have x4 := (dependsOnRV_smul_ofRV (W := W) (h.2.1.aux405 eqGt5) ϱ).mono eqGt5
  have e₁ := (dist_eq_dist_and_eq h n (dependsOnRV_smul_ofRV h.1 ϱ) ha x4).2
  have e₂ := (dist_eq_dist_and_eq h n (dependsOnRV_smul_ofRV h.1 ϱ) x4 ha).2
  rw [← smul_eq_smul, ← (ofRV_paired_eq_ofRV (h.mono (factorsThru3 D) eqGt5)).1, eq70 _ a, eq70 _ a] at e₂
  exact ⟨by rw [← e₂, e₁, eq70 _ a], e₂.symm⟩
private theorem dist_eq_gt_add_smul_ofRV_paired {δ : ℝ} {x : (Omega → Γ) → W.M.F} (hx : Eqv x) {ϱ : ℝ≥0}
    (h : IsUniformPairedImp δ x fun E => ϱ • ofRV W E) {A D : Omega → Γ} {Z : Omega → Δ} (t : Pred9 A D Z) :
    dist (x (fun ω => A ω + D ω) ⊞₂ ϱ • ofRV W (paired D Z)) (x A ⊞₂ ϱ • ofRV W (paired D Z)) ≤ δ := by
  have t' := t.left Prod.fst
  rw [(smul_ofRV_paired_eq t.indep_paired2 (factorsThru_paired _ Z) ((hx.dependsOnRV t.isUniform2).mono (factorsThru_paired3 _ Z)) ϱ).1,
    (smul_ofRV_paired_eq t'.indep_paired2 (factorsThru_paired _ Z) ((hx.dependsOnRV t'.isUniform2).mono (factorsThru_paired3 _ Z)) ϱ).1]
  exact (dist_dist2 _ _ _ _).trans (by rw [dist_self, add_zero]; exact h A D t.isUniform)
theorem isUniform_mul_smul_ofRV {δ : ℝ} {x : (Omega → Γ) → W.M.F} (hx : Eqv x) {ϱ : ℝ≥0} (h : IsUniformPairedImp δ x fun E => ϱ • ofRV W E)
    {Z : Omega → Δ} (eqGt5 : Loc Z) (κ : Δ → Γ) : IsUniformImpIndep (2 * δ) x Z κ (ϱ • ofRV W Z) := by
  intro E hE hi
  obtain ⟨D, t⟩ := pred62 hE hi
  have h8 := dist_eq_gt_add_smul_ofRV_paired hx h t
  have move₂ := dist_eq_gt_add_smul_ofRV_paired hx h ((t.left fun p => κ p.2).right fun z => -κ z)
  have statement_eq : ofRV W (paired (fun ω => D ω + -κ (Z ω)) Z) = ofRV W (paired D Z) :=
    ofRV_eq_ofRV3 (factorsThru (fun p : Γ × Δ => (p.1 + -κ p.2, p.2)) (paired D Z)) fun ω ω' e => by
      obtain ⟨e₁, e₂⟩ := Prod.ext_iff.1 e
      exact Prod.ext (add_right_cancel (e₁.trans (congrArg (fun z => D ω' + -κ z) e₂.symm))) e₂
  have sum : (fun ω => E ω + κ (Z ω) + (D ω + -κ (Z ω))) = fun ω => E ω + D ω := funext fun _ => by abel
  rw [statement_eq, sum] at move₂
  have f₁ : DependsOnRV (paired E Z) (x fun ω => E ω + κ (Z ω)) :=
    (hx.dependsOnRV (shift hE hi κ).1).mono (factorsThru (fun p : Γ × Δ => p.1 + κ p.2) (paired E Z))
  have f₂ : DependsOnRV (paired E Z) (x E) := (hx.dependsOnRV hE).mono (factorsThru_paired3 E Z)
  have x4 := (dependsOnRV_smul_ofRV (W := W) eqGt5 ϱ).mono (factorsThru_paired E Z)
  rw [← (dist_eq_dist_and_eq t.indep_paired2 ((inPolar_ofRV3 t.isUniform3.1).smul ϱ) (dependsOnRV_smul_ofRV t.isUniform3.1 ϱ)
      ((zeroZero_abs_dependsOnRV_and _).1.box _ f₁ _ x4) ((zeroZero_abs_dependsOnRV_and _).1.box _ f₂ _ x4)).1,
    ← (smul_ofRV_paired_eq t.indep_paired2 (factorsThru_paired E Z) f₁ ϱ).2, ← (smul_ofRV_paired_eq t.indep_paired2 (factorsThru_paired E Z) f₂ ϱ).2]
  exact (dist_triangle_left _ _ _).trans (by linarith)
theorem eq_gt_add_smul {x : (Omega → Γ) → W.M.F} (hx : Eqv x) {ϱ : ℝ≥0} (h : Le x fun E => ϱ • ofRV W E) {E : Omega → Γ}
    {Z : Omega → Δ} (hE : IsUniform E) (hi : Indep E Z) (κ : Δ → Γ) :
    x (fun ω => E ω + κ (Z ω)) ⊞₂ ϱ • ofRV W Z = x E ⊞₂ ϱ • ofRV W Z :=
  dist_le_zero.1 ((isUniform_mul_smul_ofRV hx (le_iff_le3.1 h) hi.2.1 κ E hE hi).trans_eq (mul_zero 2))

omit [AddCommGroup Γ] in
private theorem eq_and_eq10 {x y : (Omega → Γ) → W.M.F} (hx : Eqv x) (hy : EqvIsUniformImp y) {A D : Omega → Γ} {Z : Omega → Δ}
    {z : W.M.F} (hz : DependsOnRV Z z) (t : Pred9 A D Z) :
    y D ⊞₂ (x A ⊞₂ z) = (x A ⊞₂ y D) ⊞₂ z ∧ y D ⊞₂ (x A ⊞₂ z) = (y D ⊞₂ z) ⊞₂ x A := by
  have fx := (hx.dependsOnRV t.isUniform2).mono (factorsThru_paired3 A Z)
  have x4 := hz.mono (factorsThru_paired A Z)
  have n := hy.inPolar D t.isUniform3
  have h6 := hy.eqv.dependsOnRV t.isUniform3
  exact ⟨by rw [(dist_eq_dist_and_eq t.indep_paired2 n h6 fx x4).2, eq70 (y D)],
    by rw [eq70 (x A), (dist_eq_dist_and_eq t.indep_paired2 n h6 x4 fx).2]⟩
set_option linter.unusedVariables false in
theorem isUniform_zero {x y : (Omega → Γ) → W.M.F} (hx : Eqv x) (hy : EqvIsUniformImp y) (h : Le x y) {Z : Omega → Δ} (eqGt5 : Loc Z) {f : Δ → Γ}
    {z : W.M.F} (hz : DependsOnRV Z z) (h' : IsUniformImpIndep 0 y Z f z) : IsUniformImpIndep 0 x Z f z := by
  have h8 : ∀ {A D : Omega → Γ}, Pred9 A D Z →
      y D ⊞₂ (x (fun ω => A ω + D ω) ⊞₂ z) = y D ⊞₂ (x A ⊞₂ z) := fun t => by
    rw [(eq_and_eq10 hx hy hz t).1, (eq_and_eq10 hx hy hz (t.left Prod.fst)).1, h _ _ t.isUniform]
  have move₂ : ∀ {A D : Omega → Γ}, Pred9 A D Z →
      y (fun ω => D ω + f (Z ω)) ⊞₂ (x A ⊞₂ z) = y D ⊞₂ (x A ⊞₂ z) := fun t => by
    rw [(eq_and_eq10 hx hy hz t).2, (eq_and_eq10 hx hy hz (t.right f)).2, dist_le_zero.1 (h' _ t.isUniform3 t.indep2)]
  intro E hE hi
  obtain ⟨D, t⟩ := pred62 hE hi
  have sum : (fun ω => E ω + f (Z ω) + D ω) = fun ω => E ω + (D ω + f (Z ω)) := funext fun _ => by abel
  have comm : y D ⊞₂ (x (fun ω => E ω + f (Z ω)) ⊞₂ z) = y D ⊞₂ (x E ⊞₂ z) := by
    rw [← h8 (t.left fun p => f p.2), ← move₂ ((t.left fun p => f p.2).left Prod.fst), sum,
      h8 (t.right f), move₂ t]
  have f₁ : DependsOnRV (paired E Z) (x fun ω => E ω + f (Z ω)) :=
    (hx.dependsOnRV (shift hE hi f).1).mono (factorsThru (fun p : Γ × Δ => p.1 + f p.2) (paired E Z))
  have x4 := hz.mono (factorsThru_paired E Z)
  rw [← (dist_eq_dist_and_eq t.indep_paired2 (hy.inPolar D t.isUniform3) (hy.eqv.dependsOnRV t.isUniform3) ((zeroZero_abs_dependsOnRV_and _).1.box _ f₁ _ x4)
    ((zeroZero_abs_dependsOnRV_and _).1.box _ ((hx.dependsOnRV hE).mono (factorsThru_paired3 E Z)) _ x4)).1, comm, dist_self]
theorem Le.trans {x y z : (Omega → Γ) → W.M.F} (hx : Eqv x) (hy : EqvIsUniformImp y) (hz : Eqv z) (h : Le x y) (h' : Le y z) :
    Le x z := le_iff_le3.2 (isUniform_of_isUniform_iff.2 fun E hE => isUniform_zero hx hy h hE.1 (hz.dependsOnRV hE) (isUniform_of_isUniform_iff.1 (le_iff_le3.1 h') E hE))

omit [W.IsDense] in
private theorem dist_ofRV_eq_gt {D V : Omega → Γ} (hD : IsUniform D) (hV : Loc V) (hD' : IsUniform fun ω => D ω + V ω) :
    dist (ofRV W fun ω => D ω + V ω) (ofRV W D) ≤ 2 * √(H V) := by
  have fn202 : H (paired (fun ω => D ω + V ω) D) ≤ H D + H V :=
    (le199 (hD.1.paired hV) (factorsThru (fun p : Γ × Γ => (p.1 + p.2, p.1)) (paired D V))).trans (le_add10 hD.1 hV)
  have statement_eq : H (fun ω => D ω + V ω) = H D := hD'.H.trans hD.H.symm
  have root : √(H (paired (fun ω => D ω + V ω) D) - H D) ≤ √(H V) := Real.sqrt_le_sqrt (by linarith)
  have := dist_ofRV_le_sqrt (W := W) hD'.1 hD.1
  rw [statement_eq] at this
  linarith
theorem Struct19 {δ : ℝ} {x : (Omega → Γ) → W.M.F} (hx : Eqv x) {ϱ : ℝ≥0} (h : IsUniformPairedImp δ x fun E => ϱ • ofRV W E)
    {E₁ E₂ : Omega → Γ} (h₁ : IsUniform E₁) (h₂ : IsUniform E₂) :
    dist (x E₁) (x E₂) ≤ 2 * δ + 4 * ϱ * √(H fun ω => E₁ ω - E₂ ω) := by
  obtain ⟨D, hD, ind⟩ := isUniform_and_indep_of_exists_omega Γ (h₁.1.paired h₂.1)
  obtain ⟨hD', x3⟩ := shift hD ind fun p => p.1 - p.2
  have imp2 := dist_ofRV_eq_gt (W := W) hD ((h₁.1.paired h₂.1).comp fun p => p.1 - p.2) hD'
  have h8 := h E₁ D (isUniform_paired_iff_isUniform.2 ⟨h₁, hD, (indep10 ind).symm⟩)
  have move₂ := h E₂ _ (isUniform_paired_iff_isUniform.2 ⟨h₂, hD', (indep8 x3).symm⟩)
  have sum : (fun ω => E₂ ω + (D ω + (E₁ ω - E₂ ω))) = fun ω => E₁ ω + D ω := funext fun _ => by abel
  have swap : ∀ a : W.M.F, dist (a ⊞₂ ϱ • ofRV W fun ω => D ω + (E₁ ω - E₂ ω)) (a ⊞₂ ϱ • ofRV W D) ≤
      ϱ * (2 * √(H fun ω => E₁ ω - E₂ ω)) := fun a =>
    (dist_dist2 _ _ _ _).trans (by
      rw [dist_self, zero_add, MetricCone.dist_smul_eq_mul_dist]
      exact mul_le_mul_of_nonneg_left imp2 ϱ.2)
  have cancel := (dist_eq_dist_and_eq ind ((inPolar_ofRV3 (W := W) hD.1).smul ϱ) (dependsOnRV_smul_ofRV hD.1 ϱ)
    ((hx.dependsOnRV h₁).mono (factorsThru_paired3 E₁ E₂)) ((hx.dependsOnRV h₂).mono (factorsThru_paired E₁ E₂))).1
  rw [sum] at move₂
  rw [← cancel, eq70 _ (x E₁), eq70 _ (x E₂)]
  have x5 := dist_triangle_left (x E₁ ⊞₂ ϱ • ofRV W D) (x E₂ ⊞₂ ϱ • ofRV W D)
    (x (fun ω => E₁ ω + D ω) ⊞₂ ϱ • ofRV W D)
  have x6 := dist_triangle4 (x (fun ω => E₁ ω + D ω) ⊞₂ ϱ • ofRV W D)
    (x (fun ω => E₁ ω + D ω) ⊞₂ ϱ • ofRV W fun ω => D ω + (E₁ ω - E₂ ω))
    (x E₂ ⊞₂ ϱ • ofRV W fun ω => D ω + (E₁ ω - E₂ ω)) (x E₂ ⊞₂ ϱ • ofRV W D)
  have x7 := (dist_comm _ _).trans_le (swap (x fun ω => E₁ ω + D ω))
  have swap₂ := swap (x E₂)
  linarith
theorem nrm_comp_pow_sub {δ : ℝ} {q : (Omega → Γ) → W.M.F} (hq : EqvIsUniformImp q) {ϱ : ℝ≥0} (h : Le q fun E => ϱ • ofRV W E) {Z : Omega → Δ}
    (eqGt5 : Loc Z) {f : Δ → Γ} (hf : IsUniform (f ∘ Z)) {y : W.M.F} (hy : DependsOnRV Z y) (h' : IsUniformImpIndep δ q Z f y) :
    nrm (q (f ∘ Z)) ^ 2 - δ * nrm (q (f ∘ Z)) ≤ inner_ (q (f ∘ Z)) y := by
  obtain ⟨E, hE, ind⟩ := isUniform_and_indep_of_exists_omega Γ eqGt5
  obtain ⟨hS, x3⟩ := shift hE ind f
  obtain ⟨B, hB, hB'⟩ := hE.aux426 ind
  have d4 : DependsOnRV Z (q (f ∘ Z)) := (hq.eqv.dependsOnRV hf).mono (factorsThru f Z)
  have flat := h (f ∘ Z) E (isUniform_paired_iff_isUniform.2 ⟨hf, hE, (ind.mono (factorsThru3 E) (factorsThru f Z)).symm⟩)
  have sum : (fun ω => (f ∘ Z) ω + E ω) = fun ω => E ω + f (Z ω) := funext fun _ => add_comm _ _
  rw [sum] at flat
  beta_reduce at flat
  generalize hs : q (fun ω => E ω + f (Z ω)) = s at flat
  have norm : nrm s = nrm (q (f ∘ Z)) := hs ▸ nrm_eq_nrm2 hq.eqv hS hf
  have low := inner__add_inner__inner_ s s y
  have neImpImp : inner_ s y = 0 := hs ▸ inner__eq_zero8 x3 (hq.inPolar _ hS) (hq.eqv.dependsOnRV hS) hy
  have subLe := (inner__sub_inner__le_nrm_mul_dist s (s ⊞₂ y) (q E ⊞₂ y)).trans
    (mul_le_mul_of_nonneg_left (hs ▸ h' E hE ind) (zero_le_nrm s))
  rw [inner__eq_nrm_pow2, neImpImp, norm] at low
  rw [norm] at subLe
  have up := inner__add_inner__inner_ (q E ⊞₂ y) s (ϱ • ofRV W E)
  have off : ∀ v : W.M.F, DependsOnRV Z v → Struct39 (B.top W) (B.sub6 W) v := fun v fn94 =>
    (B.opposite2.eq_pred_iff v).1 (Struct4.pred58 (fn94.offPart hB'))
  have aux25 : Struct39 (B.top W) (B.sub6 W) (q E ⊞₂ y) :=
    Struct39.box B.opposite2 ((B.opposite2.eq_pred_iff _).1 (Struct4.pred_top_sub2 ((hq.eqv.dependsOnRV hE).on hB.ge))) (off y hy)
  rw [flat, ← hB.top, Struct39.inner__add_inner__inner_ (smul_zero2 B.opposite2 ϱ) ((off _ d4).smul8 ϱ) (aux25.smul8 ϱ),
    inner__eq_inner_3 ind (hq.inPolar E hE) (hq.eqv.dependsOnRV hE) hy d4, inner__eq_inner_ _ s, inner__eq_inner_ y] at up
  linarith
theorem nrm_le_nrm_add {δ : ℝ} {y q : (Omega → Γ) → W.M.F} (hy : Eqv y) (hq : EqvIsUniformImp q) (h : IsUniformPairedImp δ y q) {E : Omega → Γ} (hE : IsUniform E) :
    nrm (y E) ≤ nrm (q E) + nrm (projAbsRenSmul (y E)) + δ := by
  obtain ⟨E', x2, ind⟩ := isUniform_and_indep_of_exists_omega Γ hE.1
  obtain ⟨hS, h9⟩ := shift hE ind.symm fun c => c
  have h10 : Indep E fun ω => E ω + E' ω := by
    simpa only [add_comm] using (shift x2 ind fun c => c).2.symm
  have n := hq.inPolar E' x2
  have d4 := hq.eqv.dependsOnRV x2
  have field138 : ∀ v : W.M.F, DependsOnRV (fun ω => E ω + E' ω) v → RenSmulEq (condProj E v) := fun v fn94 => by
    rw [condProj_eq_projAbs h10 fn94]
    exact fun g => (projAbs_smul_eq_projAbs_and_smul_projAbs g v).2
  have key := one_one2 zeroZero_abs_renSmul_and.1 zeroZero_abs_renSmul_and.2 (zeroZero_abs_dependsOnRV_and E).1 (zeroZero_abs_dependsOnRV_and E).2 (zeroZero_abs_dependsOnRV_and fun ω => E ω + E' ω).1
    (zeroZero_abs_dependsOnRV_and _).2 field138 (q E' ⊞₂ y E)
  change nrm (condProj E _) ^ 2 + nrm (condProj _ _) ^ 2 ≤ _ + nrm (projAbsRenSmul _) ^ 2 at key
  rw [condProj_eq_condProj4 ind (factorsThru3 E) n d4 (hy.dependsOnRV hE), condProj_eq2 (hy.dependsOnRV hE), (projAbs_eq_projAbs_and ind n d4 (hy.dependsOnRV hE)).1,
    nrm_pow_eq_nrm_pow_add_nrm, inner__eq_zero8 ind n d4 (hy.dependsOnRV hE), nrm_eq_nrm2 hq.eqv x2 hE] at key
  have subLe := (lipschitzWith_one_proj ((zeroZero_abs_dependsOnRV_and (X := W.M.F) fun ω => E ω + E' ω).1.isClosedConvex (zeroZero_abs_dependsOnRV_and _).2)).dist_le_mul
    (q E' ⊞₂ y fun ω => E ω + E' ω) (q E' ⊞₂ y E)
  change dist (condProj _ _) (condProj _ _) ≤ _ at subLe
  have imp2 := h E E' (isUniform_paired_iff_isUniform.2 ⟨hE, x2, ind.symm⟩)
  rw [eq70 _ (q E'), eq70 _ (q E')] at imp2
  rw [condProj_eq_condProj4 h9.symm (factorsThru3 _) n d4 (hy.dependsOnRV hS), condProj_eq2 (hy.dependsOnRV hS), NNReal.coe_one, one_mul] at subLe
  have fn103 := dist_triangle (y fun ω => E ω + E' ω) (condProj (fun ω => E ω + E' ω) (q E' ⊞₂ y E)) 0
  have statement_eq := nrm_eq_nrm2 hy hS hE
  have short : nrm (condProj (fun ω => E ω + E' ω) (q E' ⊞₂ y E)) ≤ nrm (q E) + nrm (projAbsRenSmul (y E)) :=
    abs_le_of_sq_le_sq' (by nlinarith [mul_nonneg (zero_le_nrm (q E)) (zero_le_nrm (projAbsRenSmul (y E)))])
      (add_nonneg (zero_le_nrm _) (zero_le_nrm _)) |>.2
  change nrm _ ≤ _ + nrm _ at fn103
  linarith

end CoreLib.ModP
