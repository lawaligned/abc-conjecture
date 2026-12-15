module

public import Arithmetic.CoreLib.ModP.FactorsThruEqGtPaired

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace CoreLib.ModP.FintypeZeroIsValidImp
open MetricCone

variable {Γ Δ Θ : Type}

theorem factorsThru_paired4 {Γ' : Type} {A : Omega → Γ} {B : Omega → Δ} {Z : Omega → Γ'} (hA : FactorsThru A Z) (hB : FactorsThru B Z) :
    FactorsThru (paired A B) Z := fun _ _ e => Prod.ext (hA _ _ e) (hB _ _ e)

theorem eq525 {K : Type} [Field K] {W : FieldSystem K} [W.IsDense] {A : Omega → Γ} {B : Omega → Δ} {Z : Omega → Θ}
    (hA : Indep A (paired B Z)) (hB : Indep B Z) {a b y d : W.M.F} (field57 : InPolar a) (fa : DependsOnRV A a) (nb : InPolar b)
    (fb : DependsOnRV B b) (h6 : DependsOnRV Z y) (fd : DependsOnRV Z d) : (a ⊞₂ b) ⊞₂ (y ⊞₂ d) = (a ⊞₂ y) ⊞₂ (b ⊞₂ d) := by
  have d4 : DependsOnRV (paired B Z) b := fb.mono factorsThru_paired3
  have d5 : DependsOnRV (paired B Z) y := h6.mono factorsThru_paired
  have d6 : DependsOnRV (paired B Z) d := fd.mono factorsThru_paired
  rw [← (dist_eq_dist_and_eq hA field57 fa d4 (dependsOnRV2 d5 d6)).2, ← (dist_eq_dist_and_eq hA field57 fa d5 (dependsOnRV2 d4 d6)).2,
    eq70 y (b ⊞₂ d), ← (dist_eq_dist_and_eq hB nb fb fd h6).2, eq70 d]

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : ModPSystem p} [W.IsDense] {n : ℕ} {lam η : ℝ} {T : TowerConstants2 W n lam η}
  {j : ℕ} {E₁ E₂ : Omega → ZMod (p ^ n)}

abbrev fn257 (T : TowerConstants2 W n lam η) (j : ℕ) (E₁ E₂ : Omega → ZMod (p ^ n)) (s : ℤ) : W.M.F :=
  T.q j (addMul E₁ E₂ s) ⊞₂ upperEndToNNRealDefToNNGe η lam • T.G j E₂

omit [Fact p.Prime] in
theorem isUniform_addMul_and_indep {Z : Omega → Θ} (h₁ : IsUniform E₁) (hi : Indep E₁ (paired E₂ Z)) (s : ℤ) :
    IsUniform (addMul E₁ E₂ s) ∧ Indep (addMul E₁ E₂ s) (paired E₂ Z) :=
  hi.eq_gt h₁ fun c => Equiv.addRight ((s : ZMod (p ^ n)) * c.1)

theorem isUniform_paired_addMul (h : IsUniform (paired E₁ E₂)) (s : ℤ) : IsUniform (paired (addMul E₁ E₂ s) E₂) := by
  obtain ⟨h₁, h₂, hi⟩ := isUniform_paired_iff_isUniform.1 h
  obtain ⟨u, i⟩ := isUniform_addMul_and_indep h₁ (hi.mono factorsThru3 (factorsThru_paired4 factorsThru3 factorsThru3)) s
  exact isUniform_paired_iff_isUniform.2 ⟨u, h₂, i.mono factorsThru3 factorsThru_paired3⟩

theorem inPolar_and_dependsOnRV_paired (hj : j < n) (h : IsUniform (paired E₁ E₂)) (s : ℤ) :
    InPolar (fn257 T j E₁ E₂ s) ∧ DependsOnRV (paired E₁ E₂) (fn257 T j E₁ E₂ s) := by
  obtain ⟨u, h₂, i⟩ := isUniform_paired_iff_isUniform.1 (isUniform_paired_addMul h s)
  have x3 := (T.ltEqvIs j hj).eqv.dependsOnRV u
  have x2 := dependsOnRV_smul2 ((T.eqvIs3 j hj.le).eqv.dependsOnRV h₂) (upperEndToNNRealDefToNNGe η lam)
  refine ⟨(projAbs_eq_projAbs_and i ((T.ltEqvIs j hj).inPolar _ u) x3 x2).2 (((T.eqvIs3 j hj.le).inPolar _ h₂).smul _),
    dependsOnRV2 (x3.mono fun _ _ e => ?_) (x2.mono factorsThru_paired)⟩
  simp only [addMul, (Prod.mk.inj e).1, (Prod.mk.inj e).2]

variable {q : ℕ} [NeZero q] {δ : ℝ} {yo : (Omega → ZMod q) → W.M.F} {X : Omega → ZMod q} {Z : Omega → Θ}

abbrev eq52 (p n : ℕ) {q : ℕ} (x : ZMod q) : ZMod (p ^ n) := (x.val : ZMod (p ^ n))

theorem dist_smul_eq_gt (hj : j < n) (h : Struct49 T j δ yo) (hX : IsUniform X) (hi : Indep X Z) {E : Omega → ZMod (p ^ n)} (hE : IsUniform E)
    (linFormEvensAbbrev : FactorsThru E Z) (h₁ : IsUniform E₁) (h₂ : IsUniform E₂) (i₁ : Indep E₁ (paired E₂ (paired X Z))) (i₂ : Indep E₂ (paired X Z))
    {g : Ren} (g₁ : permute g E₁ = fun ω => E₁ ω + eq52 p n (X ω)) (g₂ : permute g E₂ = fun ω => E₂ ω + E ω)
    (h8 : permute g (paired X Z) = paired X Z) (s : ℤ) (f : Θ → ℤ) {τ κ : ℝ}
    (wrap : prOf (fun ω => eq52 p n (X ω) + s * E ω ≠ eq52 p n (fn210 X (fun ω => f (Z ω)) ω)) ≤ τ)
    (mod : ∀ L L', IsUniform L → IsUniform L' → prOf (fun ω => L ω ≠ L' ω) ≤ τ → dist (T.q j L) (T.q j L') ≤ κ) :
    dist (g • (fn257 T j E₁ E₂ s ⊞₂ (yo (fn210 X fun ω => f (Z ω)) ⊞₂ upperEndToNNRealDefToNNGe η lam • T.G j E)))
      (fn257 T j E₁ E₂ s ⊞₂ (yo (fn210 X fun ω => f (Z ω)) ⊞₂ upperEndToNNRealDefToNNGe η lam • T.G j E)) ≤ δ + κ := by
  obtain ⟨hV, -⟩ := isUniform_eq_gt_and_indep_eq_gt hX hi f
  obtain ⟨hL, iL⟩ := isUniform_addMul_and_indep h₁ i₁ s
  set V := fn210 X fun ω => f (Z ω)
  have f3 : FactorsThru V (paired X Z) := factorsThru_eq_gt_paired f
  have f4 : FactorsThru E (paired X Z) := fun _ _ e => linFormEvensAbbrev _ _ (Prod.mk.inj e).2
  have i1 : Indep (addMul E₁ E₂ s) V := iL.mono factorsThru3 fun _ _ e => f3 _ _ (Prod.mk.inj e).2
  have q := T.ltEqvIs j hj
  have G := T.eqvIs3 j hj.le
  have h6 : DependsOnRV (paired X Z) (yo V) := (h.eqv.dependsOnRV hV).mono f3
  have fd : DependsOnRV (paired X Z) (upperEndToNNRealDefToNNGe η lam • T.G j E) := dependsOnRV_smul2 ((G.eqv.dependsOnRV hE).mono f4) _
  have flat := (T.le15 j hj.le).smul (upperEndToNNRealDefToNNGe η lam) E₂ E (isUniform_paired_iff_isUniform.2 ⟨h₂, hE, i₂.mono factorsThru3 f4⟩)
  rw [eq525 iL i₂ (q.inPolar _ hL) (q.eqv.dependsOnRV hL) ((G.inPolar _ h₂).smul _) (dependsOnRV_smul2 (G.eqv.dependsOnRV h₂) _) h6 fd,
    smulEqSmul, smulEqSmul, smulEqSmul, h6 g h8, fd g h8, q.eqv g _ hL, smul_comm g, G.eqv g _ h₂, g₂, flat]
  refine (dist_dist2 _ _ _ _).trans ?_
  have shift := h.field98 V hV _ hL i1
  have hL' : IsUniform fun ω => addMul E₁ E₂ s ω + eq52 p n (V ω) := (i1.eq_gt hL fun c => Equiv.addRight (eq52 p n c)).1
  have imp2 := mod _ _ (hL.permute g) hL' (le_of_eq_of_le (congrArg prOf (funext fun ω => ?_)) wrap)
  · have fn103 := dist_dist2 (T.q j (permute g (addMul E₁ E₂ s))) (yo V) (T.q j fun ω => addMul E₁ E₂ s ω + eq52 p n (V ω)) (yo V)
    rw [dist_self] at fn103 ⊢
    linarith [dist_triangle (T.q j (permute g (addMul E₁ E₂ s)) ⊞₂ yo V)
      ((T.q j fun ω => addMul E₁ E₂ s ω + eq52 p n (V ω)) ⊞₂ yo V) (T.q j (addMul E₁ E₂ s) ⊞₂ yo V)]
  · have e₁ : E₁ (g.1.symm ω) = E₁ ω + eq52 p n (X ω) := congrFun g₁ ω
    have e₂ : E₂ (g.1.symm ω) = E₂ ω + E ω := congrFun g₂ ω
    have e : permute g (addMul E₁ E₂ s) ω = addMul E₁ E₂ s ω + (eq52 p n (X ω) + s * E ω) := by
      simp only [addMul, Function.comp, e₁, e₂]
      ring
    rw [e, ne_eq, add_right_inj]

omit [NeZero q] in
theorem dist_eq_gt_add_condProj_le_dist (hj : j < n) (h₁ : IsUniform E₁) (h₂ : IsUniform E₂) (i₁ : Indep E₁ (paired E₂ (paired X Z)))
    (i₂ : Indep E₂ (paired X Z)) {g : Ren} (g₁ : permute g E₁ = fun ω => E₁ ω + eq52 p n (X ω)) (permuteCoordOfFieldEqCoordOf : permute g X = X)
    {u : W.M.F} (hu : DependsOnRV (paired X Z) u) :
    dist (T.q j (fun ω => E₁ ω + eq52 p n (X ω)) ⊞₂ condProj X u) (T.q j E₁ ⊞₂ condProj X u) ≤
      dist (g • (fn257 T j E₁ E₂ 0 ⊞₂ u)) (fn257 T j E₁ E₂ 0 ⊞₂ u) := by
  have q := T.ltEqvIs j hj
  have G := T.eqvIs3 j hj.le
  have x2 : DependsOnRV E₂ (upperEndToNNRealDefToNNGe η lam • T.G j E₂) := dependsOnRV_smul2 (G.eqv.dependsOnRV h₂) _
  have zero : addMul E₁ E₂ 0 = E₁ := funext fun ω => by simp [addMul]
  have h9 : permute g (paired E₁ X) = paired (fun ω => E₁ ω + eq52 p n (X ω)) X :=
    funext fun ω => Prod.ext (congrFun g₁ ω) (congrFun permuteCoordOfFieldEqCoordOf ω)
  have proj := dist_smul_condProj_le_dist_smul (g := g) (Z := paired E₁ X) (h9 ▸ fun ω ω' e => by
    obtain ⟨e₁, e₂⟩ := Prod.mk.inj e
    exact Prod.ext (add_right_cancel (e₁.trans (congrArg _ (congrArg _ e₂.symm)))) e₂) (h9 ▸ fun ω ω' e => by
    obtain ⟨e₁, e₂⟩ := Prod.mk.inj e
    exact Prod.ext (congrArg₂ _ e₁ (congrArg _ e₂)) e₂) (fn257 T j E₁ E₂ 0 ⊞₂ u)
  refine le_of_eq_of_le ?_ proj
  rw [fn257, zero, ← (dist_eq_dist_and_eq i₁ (q.inPolar _ h₁) (q.eqv.dependsOnRV h₁) (x2.mono factorsThru_paired3) (hu.mono factorsThru_paired)).2,
    condProj_paired_eq_condProj2 i₁ i₂ factorsThru_paired3 (q.inPolar _ h₁) (q.eqv.dependsOnRV h₁) ((G.inPolar _ h₂).smul _) x2 hu, smulEqSmul, q.eqv g _ h₁, g₁,
    dependsOnRV_condProj X u g permuteCoordOfFieldEqCoordOf]

theorem isUniform_add_mul_add (hj : j < n) (h : Struct49 T j δ yo) (hX : IsUniform X) (hi : Indep X Z) {ε : Θ → ZMod (p ^ n)}
    (hE : IsUniform fun ω => ε (Z ω)) {ι : Type} [Fintype ι] (c : ι → ℤ) (f : ι → Θ → ℤ) {y : W.M.F}
    {L : ValLatticeTotalOfEq W.M W.mass} {ν : ι → AlgebraicClosure (ZMod p)} (hν : ∀ i, ν i = c i) {ϑ R τ τ' κ D : ℝ}
    {u : W.M.F} (hu : DependsOnRV (paired X Z) u)
    (hs : Pred54 L ν ϑ R τ D (paired X Z) (fun i => yo (fn210 X fun ω => f i (Z ω)) ⊞₂ y) u)
    (hy : dist y (upperEndToNNRealDefToNNGe η lam • T.G j fun ω => ε (Z ω)) ≤ τ) {a : ℝ≥0} (ha : (a : ℝ) ≤ R)
    (clip : ∀ E₁ E₂ s, IsUniform (paired E₁ E₂) → dist (fn257 T j E₁ E₂ s) ((fn257 T j E₁ E₂ s).aux11 a) ≤ τ)
    (aux46 : ∀ E₁ E₂, IsUniform (paired E₁ E₂) → ∃ χ : RFiltration L.S, StepSubEq χ R ∧ L.integralStepTheorem χ ≠ ∞ ∧ ϑ * (L.integralStepTheorem χ).toReal ≤ 1 ∧
      ∀ s : ℤ, dist (L.pushforwardDefRFiltration (s : AlgebraicClosure (ZMod p)) χ) (fn257 T j E₁ E₂ s) ≤ 3)
    (wrap : ∀ i, prOf (fun ω => eq52 p n (X ω) + c i * ε (Z ω) ≠ eq52 p n (fn210 X (fun ω => f i (Z ω)) ω)) ≤ τ')
    (mod : ∀ L L', IsUniform L → IsUniform L' → prOf (fun ω => L ω ≠ L' ω) ≤ τ' → dist (T.q j L) (T.q j L') ≤ κ)
    (X' : Omega → ZMod q) (hX' : IsUniform X') :
    IsUniformImpIndep (δ + κ + 4 * τ + D) (T.q j) X' (eq52 p n) (existsRenPermute X (condProj X u) X') := by
  obtain ⟨E₂, h₂, i₂⟩ := isUniform_and_indep_of_exists_omega (ZMod (p ^ n)) (hX.1.paired hi.2.1)
  obtain ⟨E₁, h₁, i₁⟩ := isUniform_and_indep_of_exists_omega (ZMod (p ^ n)) (h₂.1.paired i₂.2.1)
  have h₁₂ : IsUniform (paired E₁ E₂) := isUniform_paired_iff_isUniform.2 ⟨h₁, h₂, i₁.mono factorsThru3 factorsThru_paired3⟩
  have i₁₂ := (i₁.eq520 i₂).1
  obtain ⟨g, addOneMulDefEq, h8⟩ := eq_and_eq13 h₁₂ i₁₂ fun z => Equiv.addRight (eq52 p n z.1, ε z.2)
  have g₁ : permute g E₁ = fun ω => E₁ ω + eq52 p n (X ω) := congrArg (Prod.fst ∘ ·) addOneMulDefEq
  have g₂ : permute g E₂ = fun ω => E₂ ω + ε (Z ω) := congrArg (Prod.snd ∘ ·) addOneMulDefEq
  obtain ⟨χ, range, fin, dg, imp2⟩ := aux46 E₁ E₂ h₁₂
  have one3 := hs (paired E₁ E₂) (fun i => fn257 T j E₁ E₂ (c i)) (fun i => (fn257 T j E₁ E₂ (c i)).aux11 a)
    (fn257 T j E₁ E₂ 0) χ g (δ + κ + 4 * τ) h₁₂ i₁₂ (fun i => ⟨(inPolar_and_dependsOnRV_paired hj h₁₂ _).1, (inPolar_and_dependsOnRV_paired hj h₁₂ _).2,
      (stepSub_aux a _).mono ha, dist_comm _ _ |>.trans_le (clip E₁ E₂ _ h₁₂)⟩) (inPolar_and_dependsOnRV_paired hj h₁₂ 0).1
    (inPolar_and_dependsOnRV_paired hj h₁₂ 0).2 range fin dg (fun i => hν i ▸ imp2 (c i)) (by simpa using imp2 0) fun i => by
      set v := yo (fn210 X fun ω => f i (Z ω))
      have inner := dist_dist2 v y v (upperEndToNNRealDefToNNGe η lam • T.G j fun ω => ε (Z ω))
      have hyperfilterDefTheoremImp := dist_dist2 ((fn257 T j E₁ E₂ (c i)).aux11 a) (v ⊞₂ y) (fn257 T j E₁ E₂ (c i))
        (v ⊞₂ upperEndToNNRealDefToNNGe η lam • T.G j fun ω => ε (Z ω))
      rw [dist_self] at inner
      rw [dist_comm (RFiltration.aux11 _ _)] at hyperfilterDefTheoremImp
      linarith [dist_smul_le_dist g ((fn257 T j E₁ E₂ (c i)).aux11 a ⊞₂ (v ⊞₂ y))
        (fn257 T j E₁ E₂ (c i) ⊞₂ (v ⊞₂ upperEndToNNRealDefToNNGe η lam • T.G j fun ω => ε (Z ω))), clip E₁ E₂ (c i) h₁₂,
        dist_smul_eq_gt hj h hX hi hE (fun _ _ e => congrArg ε e) h₁ h₂ i₁ i₂ g₁ g₂ h8 (c i) (f i) (wrap i) mod]
  obtain ⟨eqv, self⟩ := eqv_existsRen_and_existsRen hX (dependsOnRV_condProj X u)
  refine isUniform7 (T.ltEqvIs j hj).eqv eqv (E := E₁) (X := X) (isUniform_paired_iff_isUniform.2 ⟨h₁, hX, i₁.mono factorsThru3
    fun _ _ e => (Prod.mk.inj (Prod.mk.inj e).2).1⟩) ?_ X' hX'
  rw [self]
  exact (dist_eq_gt_add_condProj_le_dist hj h₁ h₂ i₁ i₂ g₁ (congrArg (Prod.fst ∘ ·) h8) hu).trans one3

end CoreLib.ModP.FintypeZeroIsValidImp
