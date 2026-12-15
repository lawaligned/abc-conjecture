import Arithmetic.E.NSIsUniformP.EqCastSuccAdd
import Arithmetic.CoreLib.MetricCone.InnerSmulEqInnerAddMulNrm
import Arithmetic.CoreLib.ModP.TruncModEqTruncModIff
import Arithmetic.CoreLib.ModP.IndepPaired

open scoped NNReal
noncomputable section
namespace Arithmetic2.E.NSIsUniformP
open CoreLib CoreLib.ModP CoreLib.ModP.NSIsValid MetricCone

private theorem isUniform_eq_gt3 {α β : Type} [Fintype α] [Fintype β] {V : Omega → α} (h : IsUniform V) (f : α → β) (g : β → α)
    (hl : ∀ x, g (f x) = x) (hr : ∀ y, f (g y) = y) : IsUniform fun ω => f (V ω) :=
  NSAux16.isUniform_comp h (Function.bijective_iff_has_inverse.2 ⟨g, hl, hr⟩)

private theorem eq317 {Γ Δ : Type} {K : Type} [Field K] {W : FieldSystem K} [W.IsDense] {Z : Omega → Γ} {Z' : Omega → Δ}
    (h : Indep Z Z') {x y y' : W.M.F} (hN : InPolar x) (hx : DependsOnRV Z x) (hy : DependsOnRV Z' y) (hy' : DependsOnRV Z' y') :
    y' ⊞₂ (x ⊞₂ y) = x ⊞₂ (y ⊞₂ y') := by
  rw [eq70 y' (x ⊞₂ y), (dist_eq_dist_and_eq h hN hx hy hy').2]

theorem factPrime98 : FactPrimeNeZero19 := by
  intro p _ _ W _ j l R ρ q hl hq E hE
  obtain ⟨E', x2, ind⟩ := isUniform_and_indep_of_exists_omega (ZMod (p ^ (j + 1))) hE.1
  have u : IsUniform (paired E E') := isUniform_paired_iff_isUniform.2 ⟨hE, x2, ind.symm⟩
  obtain ⟨κ, hκ⟩ := zMod_pow_zMod_pow (p := p) j
  have four : IsUniform fun ω => ((pDigit p 0 (E ω), pDigit p 0 (E' ω)), (divZModPow p j (E ω), divZModPow p j (E' ω))) :=
    (NSAux16.isUniform_comp u ((bijective_zMod_pow_add_one_eq_gt j).prodMap (bijective_zMod_pow_add_one_eq_gt j))).comp
      (cardDiv (Equiv.prodProdProdComm _ _ _ _))
  let N : Omega → ZMod p := pDigit p 0 ∘ E
  let N' : Omega → ZMod p := pDigit p 0 ∘ E'
  let L : Omega → ZMod (p ^ j) := divZModPow p j ∘ E
  let L' : Omega → ZMod (p ^ j) := divZModPow p j ∘ E'
  let S : Omega → ZMod (p ^ j) := fun ω => L ω + L' ω
  have hA : IsUniform (paired N (paired N' (paired L' S))) := isUniform_eq_gt3 four (fun x => (x.1.1, (x.1.2, (x.2.2, x.2.1 + x.2.2))))
    (fun y => ((y.1, y.2.1), (y.2.2.2 - y.2.2.1, y.2.2.1))) (fun x => by simp) (fun y => by simp)
  have hB : IsUniform (paired N' (paired N (paired S L'))) := isUniform_eq_gt3 four (fun x => (x.1.2, (x.1.1, (x.2.1 + x.2.2, x.2.2))))
    (fun y => ((y.2.1, y.1), (y.2.2.1 - y.2.2.2, y.2.2.2))) (fun x => by simp) (fun y => by simp)
  have hC : IsUniform (paired N (paired N' (paired L L'))) := isUniform_eq_gt3 four (fun x => (x.1.1, (x.1.2, x.2)))
    (fun y => ((y.1, y.2.1), y.2.2)) (fun x => by simp) (fun y => by simp)
  obtain ⟨h6, hA₁, iA⟩ := isUniform_paired_iff_isUniform.1 hA
  obtain ⟨h8, hA₂, x3⟩ := isUniform_paired_iff_isUniform.1 hA₁
  obtain ⟨x4, uS, -⟩ := isUniform_paired_iff_isUniform.1 hA₂
  obtain ⟨-, hB₁, arg50⟩ := isUniform_paired_iff_isUniform.1 hB
  obtain ⟨-, -, iB'⟩ := isUniform_paired_iff_isUniform.1 hB₁
  obtain ⟨-, hC₁, iC⟩ := isUniform_paired_iff_isUniform.1 hC
  obtain ⟨-, h9, x5⟩ := isUniform_paired_iff_isUniform.1 hC₁
  obtain ⟨h10, -, h11⟩ := isUniform_paired_iff_isUniform.1 (NSAux16.isUniform_paired_eq_gt_add2 u)
  have h14 : FactorsThru (paired N' fun ω => E ω + E' ω) (paired N' (paired N S)) := fun ω ω' e => by
    simp only [paired, Prod.mk.injEq, N, N', S, L, L', Function.comp] at e ⊢
    refine ⟨e.1, (bijective_zMod_pow_add_one_eq_gt j).1 ?_⟩
    simp only [Prod.mk.injEq, pDigit_zero_add_eq, hκ]
    rw [e.2.2, e.1, e.2.1]
    exact ⟨rfl, rfl⟩
  have h15 : FactorsThru (paired N' (paired N S)) (paired N' fun ω => E ω + E' ω) := fun ω ω' e => by
    simp only [paired, Prod.mk.injEq, N, N', S, L, L', Function.comp] at e ⊢
    have d := congrArg (pDigit p 0) e.2
    have h := congrArg (divZModPow p j) e.2
    rw [pDigit_zero_add_eq, pDigit_zero_add_eq, e.1] at d
    have h16 := add_right_cancel d
    rw [hκ, hκ, e.1, h16] at h
    exact ⟨e.1, h16, add_right_cancel h⟩

  have eqv : Eqv fun E => ρ • q E := fun g E hE => by
    show g • ρ • q E = ρ • q (permute g E)
    rw [smul_comm, hq.eqv g E hE]
  have h17 : Eqv fun E => ρ • pre R q E := fun g E hE => by
    obtain ⟨e, L₁, -⟩ := (isUniform_paired_iff_isUniform (E := pDigit p 0 ∘ E) (E' := divZModPow p j ∘ E)).1
      (NSAux16.isUniform_comp hE (bijective_zMod_pow_add_one_eq_gt j))
    show g • ρ • pre R q E = ρ • pre R q (permute g E)
    rw [smul_comm, pre, pre, smulEqSmul, smul_comm g R, smul_ofRV_eq_ofRV g e.1, hq.eqv g _ L₁]
    rfl
  obtain ⟨s, hs⟩ : ∃ s : ℝ≥0, s + l = ρ * R := ⟨ρ * R - l, tsub_add_cancel_of_le hl⟩
  set a := ofRV W N'
  set Q := ρ • q L'
  set F' := l • ofRV W fun ω => E ω + E' ω with hF'
  have field57 : InPolar a := inPolar_ofRV3 h8.1
  have fa : DependsOnRV N' a := dependsOnRV_ofRV h8.1
  have nb : InPolar (l • ofRV W N) := (inPolar_ofRV3 h6.1).smul l
  have fb : DependsOnRV N (l • ofRV W N) := (zeroZero_abs_dependsOnRV_and N).1.smul l _ (dependsOnRV_ofRV h6.1)
  have d4 : DependsOnRV S (l • ofRV W S) := (zeroZero_abs_dependsOnRV_and S).1.smul l _ (dependsOnRV_ofRV uS.1)
  have d5 : DependsOnRV L' Q := (zeroZero_abs_dependsOnRV_and L').1.smul ρ _ (hq.eqv.dependsOnRV x4)
  have i1 : InPolar F' := (inPolar_ofRV3 h10.1).smul l
  have h18 : DependsOnRV (fun ω => E ω + E' ω) F' := (zeroZero_abs_dependsOnRV_and _).1.smul l _ (dependsOnRV_ofRV h10.1)
  have f3 : FactorsThru N' E' := fun _ _ e => congrArg (pDigit p 0) e
  have f4 : FactorsThru L' E' := fun _ _ e => congrArg (divZModPow p j) e
  have h19 : ∀ c : ℝ≥0, DependsOnRV N' (c • a) := fun c => (zeroZero_abs_dependsOnRV_and N').1.smul c _ fa
  have d6 : DependsOnRV E' (Q ⊞₂ s • a) := (zeroZero_abs_dependsOnRV_and E').1.box _ (d5.mono f4) _ ((h19 s).mono f3)
  have key : ρ • pre R q E' ⊞₂ F' = l • ofRV W N ⊞₂ ((ρ * R) • a ⊞₂ (Q ⊞₂ l • ofRV W S)) := by
    have i2 : Indep N' (paired N S) := arg50.mono (NSPred10.factorsThru3 _) fun _ _ e => by
      simp only [paired, Prod.mk.injEq] at e ⊢
      exact ⟨e.1, e.2.1⟩
    have split : l • a ⊞₂ F' = l • a ⊞₂ (l • ofRV W N ⊞₂ l • ofRV W S) := by
      rw [hF', ← smul_eq_smul, ← smul_eq_smul, ← smul_eq_smul, ← (ofRV_paired_eq_ofRV (h11.symm.mono f3 (NSPred10.factorsThru3 _))).1,
        ofRV_eq_ofRV3 h14 h15, (ofRV_paired_eq_ofRV i2).1, (ofRV_paired_eq_ofRV (iB'.mono (NSPred10.factorsThru3 _) (NSPred10.factorsThru_paired3 _ _))).1]
    have o₁ : FactorsThru S (paired N' (paired L' S)) := fun _ _ e => congrArg (fun x => x.2.2) e
    have o₂ : FactorsThru N' (paired N' (paired L' S)) := fun _ _ e => congrArg (fun x => x.1) e
    have f5 : FactorsThru L' (paired N' (paired L' S)) := fun _ _ e => congrArg (fun x => x.2.1) e
    have d7 : DependsOnRV (paired N' (paired L' S)) (l • ofRV W S ⊞₂ l • a) := (zeroZero_abs_dependsOnRV_and _).1.box _ (d4.mono o₁) _ ((h19 l).mono o₂)
    have d8 : DependsOnRV (paired N' (paired L' S)) (Q ⊞₂ s • a) := (zeroZero_abs_dependsOnRV_and _).1.box _ (d5.mono f5) _ ((h19 s).mono o₂)
    have prod := (dist_pow_eq_dist4 x3 (field57.smul l) (field57.smul s) (by rw [smul_eq_add_smul5]; exact field57.smul _) (h19 l) (h19 s)
      (d4.mono (NSPred10.factorsThru_paired _ _)) (d5.mono (NSPred10.factorsThru_paired3 _ _))).2.2
    rw [pre, smul_eq_smul, smul_smul, eq70 _ Q, ← hs, ← NSAbsZeroEq.smul_eq_add_smul4,
      eq70 (Q ⊞₂ s • a ⊞₂ l • a) F', eq70 (Q ⊞₂ s • a) (l • a),
      ← eq317 h11 i1 h18 ((h19 l).mono f3) d6, eq70 F' (l • a), split,
      eq317 iA nb fb (d4.mono o₁) ((h19 l).mono o₂), eq317 iA nb fb d7 d8, eq70 (l • ofRV W S) (l • a),
      eq70 Q (s • a), prod, smul_eq_add_smul5, add_comm l s, eq70 (l • ofRV W S) Q]

  have fU : DependsOnRV (paired L L') (Q ⊞₂ l • ofRV W S) := (zeroZero_abs_dependsOnRV_and _).1.box _ (d5.mono (NSPred10.factorsThru_paired _ _)) _
    (d4.mono fun _ _ e => by simp only [paired, Prod.mk.injEq] at e; simp only [S, e.1, e.2])
  have f6 : FactorsThru E (paired N L) := fun _ _ e => (bijective_zMod_pow_add_one_eq_gt j).1 e
  have f7 : FactorsThru (paired N L) E := fun _ _ e => by simp only [paired, N, L, Function.comp, e]
  calc aux28 W l (fun E => ρ • pre R q E) E = condProj E (ρ • pre R q E' ⊞₂ F') := aux_eq_condProj_smul h17 l u
    _ = condProj (paired N L) (l • ofRV W N ⊞₂ ((ρ * R) • a ⊞₂ (Q ⊞₂ l • ofRV W S))) := by rw [key, condProj_eq_condProj f6 f7]
    _ = l • ofRV W N ⊞₂ condProj L (Q ⊞₂ l • ofRV W S) :=
      condProj_paired_eq_condProj2 iC x5 (NSPred10.factorsThru_paired3 _ _) nb fb (field57.smul _) (h19 _) fU
    _ = pre l (aux28 W l fun E => ρ • q E) E := by rw [pre, aux_eq_condProj_smul eqv l h9]

end Arithmetic2.E.NSIsUniformP
