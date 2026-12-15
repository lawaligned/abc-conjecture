module

public import Arithmetic.CoreLib.ModP.AddOneDefBoxOmega
public import Arithmetic.CoreLib.ModP.InjectiveEqGtZeroDefAlgebraicClosureZMod
public import Arithmetic.CoreLib.ModP.DistLeMul

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace CoreLib.ModP
open MetricCone NSLam

variable {p : ℕ} [Fact p.Prime] {W : ModPSystem p} {Γ Δ : Type}

namespace NSIsValid
section FactPrimeNeZero31
variable {m : ℕ} [NeZero m] {E₁ E₂ : Omega → ZMod m}
omit [NeZero m] in
theorem factorsThru_addMul {Z : Omega → Δ} (h₁ : FactorsThru E₁ Z) (h₂ : FactorsThru E₂ Z) (s : ℤ) : FactorsThru (addMul E₁ E₂ s) Z :=
  fun ω ω' e => by rw [addMul, addMul, h₁ ω ω' e, h₂ ω ω' e]
theorem isUniform_paired_addMul (h : IsUniform (paired E₁ E₂)) (s : ℤ) : IsUniform (paired (addMul E₁ E₂ s) E₂) := by
  obtain ⟨u₁, powMulAddPowAdd, i⟩ := isUniform_paired_iff_isUniform.1 h
  obtain ⟨u, i'⟩ := shift (f := fun ω => (s : ZMod m) * E₂ ω) u₁ i fun _ _ e => congrArg _ e
  exact isUniform_paired3 u powMulAddPowAdd i'
omit [NeZero m] in
theorem indep_paired_addMul {Z : Omega → Δ} (h : Indep (paired E₁ E₂) Z) (s : ℤ) : Indep (paired (addMul E₁ E₂ s) E₂) Z :=
  indep7 h (factorsThru_paired4 (factorsThru_addMul (factorsThru_paired3 _ _) (factorsThru_paired _ _) s) (factorsThru_paired _ _))
omit [NeZero m] in
theorem addMul_eq_gt_add (V₁ V₂ : Omega → ZMod m) (s : ℤ) : addMul (fun ω => E₁ ω + V₁ ω) (fun ω => E₂ ω + V₂ ω) s =
    fun ω => addMul E₁ E₂ s ω + addMul V₁ V₂ s ω := funext fun ω => by simp only [addMul]; ring
omit [NeZero m] in
theorem permute_addMul_eq_addMul (g : Ren) (s : ℤ) : permute g (addMul E₁ E₂ s) = addMul (permute g E₁) (permute g E₂) s := rfl
end FactPrimeNeZero31

abbrev fn295 (θ : ℝ≥0) (y : Fin 3 → W.M.F) : W.M.F := zero3 W θ (eqGt5 p (fun v => (zeroDefGe v : ℤ)) y 6)
variable [W.IsDense] (hp : 7 ≤ p)
include hp
theorem dependsOnRV4 {Z : Omega → Γ} (eqGt5 : Loc Z) {y : Fin 3 → W.M.F} (hy : ∀ v, DependsOnRV Z (y v)) (θ : ℝ≥0) :
    DependsOnRV Z (fn295 θ y) := dependsOnRV_zero2 eqGt5 (dependsOnRV_eqGt (injective_eq_gt_zeroDef_algebraicClosure_zMod hp) hy 6) θ
theorem smul_eq_gt_smul {Z : Omega → Γ} (eqGt5 : Loc Z) {y : Fin 3 → W.M.F} (hy : ∀ v, DependsOnRV Z (y v)) (θ : ℝ≥0) (g : Ren) :
    g • fn295 θ y = fn295 θ fun v => g • y v := by
  rw [smul_zero_eq_zero_smul g ((dependsOnRV_eqGt (injective_eq_gt_zeroDef_algebraicClosure_zMod hp) hy 6).existsDepends eqGt5), smul_eqGt_eq_eqGt (injective_eq_gt_zeroDef_algebraicClosure_zMod hp)]
theorem dist_le_sum_dist5 {Z : Omega → Γ} {Z' : Omega → Δ} (eqGt5 : Loc Z) (hZ' : Loc Z') {y y' : Fin 3 → W.M.F}
    (hy : ∀ v, DependsOnRV Z (y v)) (hy' : ∀ v, DependsOnRV Z' (y' v)) (θ : ℝ≥0) :
    dist (fn295 θ y) (fn295 θ y') ≤ ∑ v, dist (y v) (y' v) :=
  (dist_zero_le_dist ((dependsOnRV_eqGt (injective_eq_gt_zeroDef_algebraicClosure_zMod hp) hy 6).existsDepends eqGt5) ((dependsOnRV_eqGt (injective_eq_gt_zeroDef_algebraicClosure_zMod hp) hy' 6).existsDepends hZ') θ).trans
    (dist_eqGt_le_sum_dist p (injective_eq_gt_zeroDef_algebraicClosure_zMod hp) y y' 6)
theorem dist_smul_le_sum {Z : Omega → Γ} (eqGt5 : Loc Z) {y : Fin 3 → W.M.F} (hy : ∀ v, DependsOnRV Z (y v)) (θ : ℝ≥0) (g : Ren) :
    dist (g • fn295 θ y) (fn295 θ y) ≤ ∑ v, dist (g • y v) (y v) := by
  rw [smul_eq_gt_smul hp eqGt5 hy]
  exact dist_le_sum_dist5 hp (eqGt5.permute g) eqGt5 (fun v => (hy v).smul g) hy θ

omit hp [W.IsDense] in
theorem eqvIs_and_ofRV [NeZero p] {n : ℕ} {lam η : ℝ} {T : TowerConstants2 W n lam η} {j : ℕ} (hj : j < n)
    {r : (Omega → ZMod (p ^ n)) → W.M.F} (hr : r = T.f j ∨ r = T.G (j + 1)) : EqvIsUniformImp r ∧ Le r (ofRV W) := by
  rcases hr with rfl | rfl
  exacts [⟨T.eqvIs j hj, T.ltOfRV j hj⟩, ⟨T.eqvIs3 _ hj, T.field126 _ hj⟩]
end NSIsValid
open NSIsValid

variable [NeZero p] [W.IsDense] {n : ℕ} {lam η : ℝ} {T : TowerConstants2 W n lam η}
theorem aux367 (hp : 7 ≤ p) {j : ℕ} (hj : j < n) {r : (Omega → ZMod (p ^ n)) → W.M.F} (hr : r = T.f j ∨ r = T.G (j + 1))
    {E₁ E₂ : Omega → ZMod (p ^ n)} (hE : IsUniform (paired E₁ E₂)) {Z : Omega → Δ} (hi : Indep (paired E₁ E₂) Z)
    {y : Fin 3 → W.M.F} (hy : ∀ v, DependsOnRV Z (y v)) (σ : Ren) {δ : ℝ} :
    let x := fun v : Fin 3 => lam.toNNReal • r (addMul E₁ E₂ (zeroDefGe v)) ⊞₂ lam.toNNReal • T.G j E₂
    let x2 := zero3 W (mulSubDiv η lam) (eqGt5 p (fun v => (zeroDefGe v : ℤ)) y 6)
    let Φ := T.q j (addMul E₁ E₂ 6) ⊞₂ upperEndToNNRealDefToNNGe η lam • T.G j E₂
    ∑ v, dist (σ • (x v ⊞₂ y v)) (x v ⊞₂ y v) ≤ δ → dist (σ • (Φ ⊞₂ x2)) (Φ ⊞₂ x2) ≤
      δ + 2 * √(2 * (∑ v, nrm (x v) + mulSubDiv η lam * √(H (paired E₁ E₂))) * nrm (projAbsRenSmul x2)) := by
  intro x x2 Φ hδ
  obtain ⟨nu, h11, add⟩ := T.field163 j hj r hr E₁ E₂ hE
  have x3 := (isUniform_paired_iff_isUniform.1 hE).2.1
  have d4 : DependsOnRV E₂ (T.G j E₂) := (T.eqvIs3 j hj.le).eqv.dependsOnRV x3
  have fx : ∀ v, DependsOnRV (paired E₁ E₂) (x v) := fun v => dependsOnRV2
    (dependsOnRV_smul2 (((eqvIs_and_ofRV hj hr).1.eqv.dependsOnRV (isUniform_paired_iff_isUniform.1 (isUniform_paired_addMul hE _)).1).mono
      (factorsThru_addMul (factorsThru_paired3 _ _) (factorsThru_paired _ _) _)) _) (dependsOnRV_smul2 (d4.mono (factorsThru_paired _ _)) _)
  obtain ⟨h6, -, iL⟩ := isUniform_paired_iff_isUniform.1 (isUniform_paired_addMul hE 6)
  have i1 : InPolar Φ := (projAbs_eq_projAbs_and iL ((T.ltEqvIs j hj).inPolar _ h6) ((T.ltEqvIs j hj).eqv.dependsOnRV h6) (dependsOnRV_smul2 d4 _)).2
    (((T.eqvIs3 j hj.le).inPolar _ x3).smul _)
  have move := (dist_smul_le_sum hp (hE.1.paired hi.2.1) (y := fun v => x v ⊞₂ y v)
    (fun v => dependsOnRV2 ((fx v).mono (factorsThru_paired3 _ _)) ((hy v).mono (factorsThru_paired _ _))) (mulSubDiv η lam) σ).trans hδ
  have imp2 := dist_zero_powMul_zero hE hi (dependsOnRV_eqGt (injective_eq_gt_zeroDef_algebraicClosure_zMod hp) fx 6) (dependsOnRV_eqGt (injective_eq_gt_zeroDef_algebraicClosure_zMod hp) hy 6) (mulSubDiv η lam) nu (h11 ▸ i1)
  rw [← add Z y hi hy, h11] at imp2
  set w := fn295 (mulSubDiv η lam) fun v => x v ⊞₂ y v
  have distFrobIterInv : dist w (Φ ⊞₂ x2) ≤ √(2 * (∑ v, nrm (x v) + mulSubDiv η lam * √(H (paired E₁ E₂))) * nrm (projAbsRenSmul x2)) := by
    refine Real.le_sqrt_of_sq_le (imp2.trans ?_)
    gcongr
    exacts [zero_le_nrm _, nrm_eqGt_le_sum p (injective_eq_gt_zeroDef_algebraicClosure_zMod hp) x 6]
  have fn103 := dist_triangle4 (σ • (Φ ⊞₂ x2)) (σ • w) w (Φ ⊞₂ x2)
  rw [_root_.dist_smul, dist_comm (Φ ⊞₂ x2) w] at fn103
  linarith

namespace NSIsValid
structure IsValid (m : ℕ) [NeZero m] (lam η τ κ ℓ : ℝ) : Prop where
  zeroLeLam : 0 ≤ lam
  zeroLe2 : 0 ≤ η
  le_one2 : η ≤ 1
  field119 : LeOneDiv (ZMod m) τ κ
  fn87 : √(Real.log (Fintype.card (ZMod m))) ≤ ℓ

namespace IsValid
variable {m : ℕ} [NeZero m] {τ κ ℓ : ℝ} (h : IsValid m lam η τ κ ℓ)
include h
theorem toNNReal_eq_lam : (lam.toNNReal : ℝ) = lam := Real.coe_toNNReal _ h.zeroLeLam
theorem eq354 : (mulSubDiv η lam : ℝ) = lam * (2 - η / 2) :=
  Real.coe_toNNReal _ (mul_nonneg h.zeroLeLam (by linarith [h.le_one2]))
theorem upperEnd_lam_eq_lam : (upperEndToNNRealDefToNNGe η lam : ℝ) = lam * (1 + η / 2) :=
  Real.coe_toNNReal _ (mul_nonneg h.zeroLeLam (by linarith [h.zeroLe2]))
theorem zero_le50 : 0 ≤ κ := le_trans (by positivity) h.field119.2
theorem upperEnd_le_mul : (upperEndToNNRealDefToNNGe η lam : ℝ) ≤ 2 * lam := by rw [h.upperEnd_lam_eq_lam]; nlinarith [h.zeroLeLam, h.le_one2]
theorem mulSub_lam_le_mul : (mulSubDiv η lam : ℝ) ≤ 2 * lam := by rw [h.eq354]; nlinarith [h.zeroLeLam, h.zeroLe2]
theorem mulSub_lam_add_upperEnd : mulSubDiv η lam + upperEndToNNRealDefToNNGe η lam = 3 * lam.toNNReal :=
  NNReal.eq (by push_cast; rw [h.eq354, h.upperEnd_lam_eq_lam, h.toNNReal_eq_lam]; ring)
end IsValid

variable {τ κ ℓ : ℝ} (ok : IsValid (p ^ n) lam η τ κ ℓ) (hp : 7 ≤ p) {j : ℕ} (hj : j < n)
include ok hp hj
theorem dist_smul_addMul_upperEnd {r : (Omega → ZMod (p ^ n)) → W.M.F} (hr : r = T.f j ∨ r = T.G (j + 1))
    {A₁ A₂ D : Omega → ZMod (p ^ n)} (hA : IsUniform (paired A₁ A₂)) {Z : Omega → Δ} (hi : Indep (paired A₁ A₂) Z) (hD : IsUniform D)
    (h8 : FactorsThru D Z) {c : Fin 3 → W.M.F} (hc : ∀ v, DependsOnRV Z (c v)) (σ : Ren) {δ π : ℝ}
    (flat : σ • (T.G j A₂ ⊞₂ T.G j D) = T.G j A₂ ⊞₂ T.G j D)
    (move : ∀ v, dist (σ • (lam.toNNReal • r (addMul A₁ A₂ (zeroDefGe v)) ⊞₂ c v))
      (lam.toNNReal • r (addMul A₁ A₂ (zeroDefGe v)) ⊞₂ c v) ≤ δ)
    {x2 : W.M.F} (h9 : x2 = fn295 (mulSubDiv η lam) fun v => c v ⊞₂ lam.toNNReal • T.G j D) (hπ : nrm (projAbsRenSmul x2) ≤ π) :
    dist (σ • ((T.q j (addMul A₁ A₂ 6) ⊞₂ upperEndToNNRealDefToNNGe η lam • T.G j A₂) ⊞₂ x2))
      ((T.q j (addMul A₁ A₂ 6) ⊞₂ upperEndToNNRealDefToNNGe η lam • T.G j A₂) ⊞₂ x2) ≤ 3 * δ + 2 * √(20 * lam * ℓ * π) := by
  subst h9
  have hG := T.eqvIs3 j hj.le
  obtain ⟨hr₁, hr₂⟩ := eqvIs_and_ofRV hj hr
  have h10 := (isUniform_paired_iff_isUniform.1 hA).2.1
  have mulVarWtZero : DependsOnRV Z (lam.toNNReal • T.G j D) := dependsOnRV_smul2 ((hG.eqv.dependsOnRV hD).mono h8) _
  refine (aux367 hp hj hr hA hi (fun v => dependsOnRV2 (hc v) mulVarWtZero) σ (δ := 3 * δ) ?_).trans ?_
  · refine (Finset.sum_le_card_nsmul _ _ δ fun v _ => ?_).trans_eq (by simp)
    obtain ⟨h6, -, iL⟩ := isUniform_paired_iff_isUniform.1 (isUniform_paired_addMul hA (zeroDefGe v))
    rw [eq504 iL (indep_paired_addMul hi _) ((hr₁.inPolar _ h6).smul _) (dependsOnRV_smul2 (hr₁.eqv.dependsOnRV h6) _) ((hG.inPolar _ h10).smul _)
      (dependsOnRV_smul2 (hG.eqv.dependsOnRV h10) _) (hc v) mulVarWtZero, smulEqSmul, ← smul_eq_smul, smul_comm σ, flat]
    exact (dist_le_dist3 _ _ _).trans (move v)
  · have h0 := ok.zeroLeLam
    have hℓ : 0 ≤ ℓ := (Real.sqrt_nonneg _).trans ok.fn87
    have fn225 : ∀ v : Fin 3, nrm (lam.toNNReal • r (addMul A₁ A₂ (zeroDefGe v)) ⊞₂ lam.toNNReal • T.G j A₂) ≤ 2 * lam * ℓ :=
      fun v => by
        have h₁ := (nrm_le_sqrt_log hr₁ hr₂ (isUniform_paired_iff_isUniform.1 (isUniform_paired_addMul hA (zeroDefGe v))).1).trans ok.fn87
        have h₂ := (nrm_le_sqrt_log hG (T.field126 j hj.le) h10).trans ok.fn87
        refine (nrm_le_nrm_add_nrm _ _).trans ?_
        rw [nrm_smul_eq_mul_nrm, nrm_smul_eq_mul_nrm, ok.toNNReal_eq_lam]
        nlinarith
    have entropy : √(H (paired A₁ A₂)) ≤ 2 * ℓ := by
      have sq := Real.sqrt_le_iff.1 ok.fn87
      rw [(isUniform_paired_iff_isUniform.1 hA).2.2.H, (isUniform_paired_iff_isUniform.1 hA).1.H, h10.H]
      exact Real.sqrt_le_iff.2 ⟨by positivity, by nlinarith [sq.2]⟩
    have sum := Finset.sum_le_card_nsmul Finset.univ _ _ fun v _ => fn225 v
    have fn55 := mul_le_mul ok.mulSub_lam_le_mul entropy (Real.sqrt_nonneg _) (by positivity)
    simp only [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat] at sum
    gcongr 3 * δ + 2 * √(?_)
    exact mul_le_mul (by linarith) hπ (zero_le_nrm _) (by positivity)

theorem isUniform_mul_add_mul {r : (Omega → ZMod (p ^ n)) → W.M.F} (hr : r = T.f j ∨ r = T.G (j + 1))
    {V D : Omega → ZMod (p ^ n)} {Z : Omega → Δ} (eqGt5 : Loc Z) (hD : IsUniform D) (h8 : FactorsThru D Z) (f3 : FactorsThru V Z)
    {c : Fin 3 → W.M.F} (hc : ∀ v, DependsOnRV Z (c v)) {δ π : ℝ}
    (move : ∀ (v : Fin 3) L, IsUniform L → Indep L Z →
      dist (lam.toNNReal • r (fun ω => L ω + addMul V D (zeroDefGe v) ω) ⊞₂ c v) (lam.toNNReal • r L ⊞₂ c v) ≤ δ)
    {x2 : W.M.F} (h9 : x2 = fn295 (mulSubDiv η lam) fun v => c v ⊞₂ lam.toNNReal • T.G j D) (hπ : nrm (projAbsRenSmul x2) ≤ π)
    {C : Omega → Γ} (hC : FactorsThru C Z) {f : Γ → ZMod (p ^ n)} (hf : prOf (fun ω => addMul V D 6 ω ≠ f (C ω)) ≤ τ) :
    IsUniformImpIndep (3 * δ + 2 * √(20 * lam * ℓ * π) + 2 * lam * κ) (T.q j) C f (condProj C x2) := by
  have hG := T.eqvIs3 j hj.le
  have hq := T.ltEqvIs j hj
  obtain ⟨A, hA, hi⟩ := isUniform_and_indep_of_exists_omega (ZMod (p ^ n) × ZMod (p ^ n)) eqGt5
  set A₁ : Omega → ZMod (p ^ n) := fun ω => (A ω).1
  set A₂ : Omega → ZMod (p ^ n) := fun ω => (A ω).2
  replace hA : IsUniform (paired A₁ A₂) := hA
  replace hi : Indep (paired A₁ A₂) Z := hi
  obtain ⟨σ, σ₁, σ₂, x3⟩ := permute_eq_gt_add_and_permute_eq hA hi f3 h8
  have h10 := (isUniform_paired_iff_isUniform.1 hA).2.1
  have h6 : ∀ s, IsUniform (addMul A₁ A₂ s) := fun s => (isUniform_paired_iff_isUniform.1 (isUniform_paired_addMul hA s)).1
  have iL : ∀ s, Indep (addMul A₁ A₂ s) Z := fun s => indep7 (indep_paired_addMul hi s) (factorsThru_paired3 _ _)
  have h11 : ∀ s, permute σ (addMul A₁ A₂ s) = fun ω => addMul A₁ A₂ s ω + addMul V D s ω := fun s => by rw [permute_addMul_eq_addMul, σ₁, σ₂, addMul_eq_gt_add]
  have d4 : DependsOnRV Z x2 := h9 ▸ dependsOnRV4 hp eqGt5 (fun v => dependsOnRV2 (hc v) (dependsOnRV_smul2 ((hG.eqv.dependsOnRV hD).mono h8) _)) _
  have main := dist_smul_addMul_upperEnd ok hp hj hr hA hi hD h8 hc σ (δ := δ) ?_ (fun v => ?_) h9 hπ
  rotate_left
  · rw [smulEqSmul, hG.eqv σ _ h10, hG.eqv σ _ hD, σ₂, permute_eq3 x3 h8]
    exact T.le15 j hj.le _ _ (isUniform_paired3 h10 hD (indep4 (indep7 hi (factorsThru_paired _ _)) h8))
  · rw [smulEqSmul, smul_comm σ, (eqvIs_and_ofRV hj hr).1.eqv σ _ (h6 _), h11, hc v σ x3]
    exact move v _ (h6 _) (iL _)
  rw [smulEqSmul, smulEqSmul, hq.eqv σ _ (h6 _), h11, smul_comm σ, hG.eqv σ _ h10, σ₂, d4 σ x3] at main
  have f4 : FactorsThru (f ∘ C) Z := fun ω ω' e => congrArg f (hC ω ω' e)
  obtain ⟨u', i'⟩ := shift (f := paired (f ∘ C) D) (isUniform_paired_addMul hA 6) (indep_paired_addMul hi 6) (factorsThru_paired4 f4 h8)
  replace u' : IsUniform (paired (fun ω => addMul A₁ A₂ 6 ω + f (C ω)) fun ω => A₂ ω + D ω) := u'
  replace i' : Indep (paired (fun ω => addMul A₁ A₂ 6 ω + f (C ω)) fun ω => A₂ ω + D ω) Z := i'
  obtain ⟨u₁, powMulAddPowAdd, i₁₂⟩ := isUniform_paired_iff_isUniform.1 u'
  have fn224 : dist (T.q j fun ω => addMul A₁ A₂ 6 ω + f (C ω)) (T.q j fun ω => addMul A₁ A₂ 6 ω + addMul V D 6 ω) ≤
      2 * lam * κ := (ok.field119.dist_le_mul5 hq.eqv (T.field141 j hj) u₁ (h11 6 ▸ (h6 6).permute σ)
    ((prOf_le_prOf fun ω h (e : addMul V D 6 ω = f (C ω)) => h (by rw [e])).trans hf)).trans
    (mul_le_mul_of_nonneg_right ok.upperEnd_le_mul ok.zero_le50)
  refine isUniform10 hq.eqv (dependsOnRV_condProj C x2) (h6 6) (indep4 (iL 6) hC) ?_
  rw [← condProj_paired_eq_condProj3 i₁₂ i' hC (hq.inPolar _ u₁) (hq.eqv.dependsOnRV u₁) ((hG.inPolar _ powMulAddPowAdd).smul (upperEndToNNRealDefToNNGe η lam))
      (dependsOnRV_smul2 (hG.eqv.dependsOnRV powMulAddPowAdd) _) d4,
    ← condProj_paired_eq_condProj3 (isUniform_paired_iff_isUniform.1 (isUniform_paired_addMul hA 6)).2.2 (indep_paired_addMul hi 6) hC (hq.inPolar _ (h6 6)) (hq.eqv.dependsOnRV (h6 6))
      ((hG.inPolar _ h10).smul (upperEndToNNRealDefToNNGe η lam)) (dependsOnRV_smul2 (hG.eqv.dependsOnRV h10) _) d4,
    condProj_eq_condProj (Z' := paired (addMul A₁ A₂ 6) C) (by tac4) ?_]
  · rw [add_comm _ (2 * lam * κ)]
    exact (dist_condProj_le_dist _ _ _).trans ((dist_triangle _ _ _).trans
      (add_le_add (((dist_le_dist _ _ _).trans (dist_le_dist _ _ _)).trans fn224) main))
  · intro ω ω' e
    obtain ⟨e₁, e₂⟩ := Prod.mk.inj e
    exact Prod.ext (add_right_cancel (e₁.trans (by rw [e₂]))) e₂

end NSIsValid
end CoreLib.ModP
