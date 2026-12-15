module

public import Arithmetic.CoreLib.ModP.EqvIsUniformImp

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace CoreLib.ModP.FintypeZeroIsValidImp
open MetricCone

variable {Γ Δ : Type}

theorem permute_eq2 [Fintype Γ] {E E' : Omega → Γ} (h : IsUniform E) (h' : IsUniform E') : ∃ g : Ren, permute g E = E' :=
  conj' h.1 h'.1 fun c => (h.2 c).trans (h'.2 c).symm

theorem permute_eq_and_permute [Fintype Γ] {E E' : Omega → Γ} {Z : Omega → Δ} (h : IsUniform E) (h' : IsUniform E') (i : Indep E Z)
    (i' : Indep E' Z) : ∃ g : Ren, permute g E = E' ∧ permute g Z = Z := by
  have law : EqGt (paired E Z) (paired E' Z) := fun c => by
    simp only [Prod.ext_iff]
    rw [i.2.2, i'.2.2, h.2, h'.2]
  obtain ⟨g, hg⟩ := conj' (h.1.paired i.2.1) (h'.1.paired i.2.1) law
  exact ⟨g, congrArg (Prod.fst ∘ ·) hg, congrArg (Prod.snd ∘ ·) hg⟩

theorem permute_eq6 {g : Ren} {Z : Omega → Γ} {E : Omega → Δ} (h : FactorsThru E Z) (hg : permute g Z = Z) : permute g E = E :=
  funext fun ω => h _ _ (congrFun hg ω)

theorem dependsOn_coordsOn_set_coordIdx (I : Finset CoordIdx) : DependsOn (coordsOn I) (I : Set CoordIdx) :=
  fun _ _ h => funext fun n => h n n.2

theorem disjoint_and_isUniform_and (Γ : Type) [Fintype Γ] [Nonempty Γ] (I : Finset CoordIdx) :
    ∃ (E : Omega → Γ) (J : Finset CoordIdx), Disjoint I J ∧ IsUniform E ∧ DependsOn E (J : Set CoordIdx) := by
  obtain ⟨E, J, hd, hE, hB⟩ := disjoint_and_isUniform_and_oneEq Γ I
  refine ⟨E, J, hd, hE, fun ω ω' h => ?_⟩
  have ker : Setoid.ker E = Setoid.ker (coordsOn J) := hB.trans (ker_permute_eq_move 1 (coordsOn J)).symm
  have : Setoid.ker E ω ω' := ker ▸ dependsOn_coordsOn_set_coordIdx J h
  exact this

theorem keepPermute_zero_eq [Fintype Γ] {E : Omega → Γ} {Z : Omega → Δ} (hE : IsUniform E) (hi : Indep E Z) :
    ∃ (f3 : ℕ → Omega → Γ) (g : ℕ → Ren), f3 0 = E ∧ KeepPermuteEq Z f3 g := by
  classical
  have : Nonempty Γ := ⟨E default⟩
  obtain ⟨I, hI⟩ := hE.1.paired hi.2.1
  obtain ⟨f, hf, field101⟩ := exists_seq_of_forall_finset_exists
    (fun x : (Omega → Γ) × Finset CoordIdx => IsUniform x.1 ∧ DependsOn x.1 (x.2 : Set CoordIdx) ∧ Disjoint I x.2)
    (fun x y => Disjoint x.2 y.2) fun s _ => by
      obtain ⟨E', J, hd, h6, dep⟩ := disjoint_and_isUniform_and Γ (I ∪ s.biUnion Prod.snd)
      rw [Finset.disjoint_union_left, Finset.disjoint_biUnion_left] at hd
      exact ⟨(E', J), ⟨h6, dep, hd.1⟩, hd.2⟩
  let f3 : ℕ → Omega → Γ := fun l => Nat.casesOn l E fun l => (f l).1
  have isUniform : ∀ l, IsUniform (f3 l) := fun l => by cases l; exacts [hE, (hf _).1]
  have ind : ∀ i, Indep (f3 i) (paired Z fun ω (l : Fin i) => f3 l ω) := by
    rintro (_ | i)
    · exact hi.mono (fun _ _ h => h) fun _ _ h => Prod.ext h (funext fun l => l.elim0)
    · refine indep11 (I' := I ∪ (Finset.range i).biUnion fun l => (f l).2) (hf i).2.1 ?_ ?_
      · intro ω ω' h
        have e := hI fun n hn => h n (by simp [Finset.mem_coe.1 hn])
        refine Prod.ext (congrArg Prod.snd e) (funext fun ⟨l, hl⟩ => ?_)
        cases l with
        | zero => exact congrArg Prod.fst e
        | succ l =>
          refine (hf l).2.1 fun n hn => h n ?_
          simp only [Finset.coe_union, Finset.coe_biUnion, Set.mem_union, Set.mem_iUnion]
          exact .inr ⟨l, by simpa using hl, hn⟩
      · rw [Finset.disjoint_union_right, Finset.disjoint_biUnion_right]
        exact ⟨(hf i).2.2.symm, fun l hl => (field101 l i (Finset.mem_range.1 hl)).symm⟩
  choose g move keep using fun l => permute_eq_and_permute hE (isUniform l) hi
    ((ind l).mono (fun _ _ h => h) fun _ _ h => congrArg Prod.fst h)
  exact ⟨f3, g, rfl, keep, move, ind⟩

variable {K : Type} [Field K] {W : FieldSystem K} [Fintype Γ] [AddCommGroup Γ] {δ : ℝ}

theorem isUniform8 {x y : (Omega → Γ) → W.M.F} (hx : Eqv x) (hy : Eqv y) {E E' : Omega → Γ} (h : IsUniform (paired E E'))
    (hd : dist (x (fun ω => E ω + E' ω) ⊞₂ y E') (x E ⊞₂ y E') ≤ δ) : IsUniformPairedImp δ x y := fun F F' hF => by
  obtain ⟨g, hg⟩ := permute_eq2 h hF
  obtain rfl : permute g E = F := congrArg (Prod.fst ∘ ·) hg
  obtain rfl : permute g E' = F' := congrArg (Prod.snd ∘ ·) hg
  obtain ⟨hE, h6, hi⟩ := isUniform_paired_iff_isUniform.1 h
  have sum : IsUniform fun ω => E ω + E' ω := (hi.eq_gt hE fun c => Equiv.addRight c).1
  rw [← dist_smul g, smulEqSmul, smulEqSmul, hx g _ sum, hx g _ hE, hy g _ h6] at hd
  exact hd

theorem isUniform7 [Fintype Δ] {x : (Omega → Γ) → W.M.F} {y : (Omega → Δ) → W.M.F} (hx : Eqv x) (hy : Eqv y)
    {f : Δ → Γ} {E : Omega → Γ} {X : Omega → Δ} (h : IsUniform (paired E X))
    (hd : dist (x (fun ω => E ω + f (X ω)) ⊞₂ y X) (x E ⊞₂ y X) ≤ δ) (X' : Omega → Δ) (hX' : IsUniform X') :
    IsUniformImpIndep δ x X' f (y X') := fun F hF hi' => by
  obtain ⟨g, hg⟩ := permute_eq2 h (isUniform_paired_iff_isUniform.2 ⟨hF, hX', hi'⟩)
  obtain rfl : permute g E = F := congrArg (Prod.fst ∘ ·) hg
  obtain rfl : permute g X = X' := congrArg (Prod.snd ∘ ·) hg
  obtain ⟨hE, hX, hi⟩ := isUniform_paired_iff_isUniform.1 h
  have sum : IsUniform fun ω => E ω + f (X ω) := (hi.eq_gt hE fun c => Equiv.addRight (f c)).1
  rw [← dist_smul g, smulEqSmul, smulEqSmul, hx g _ sum, hx g _ hE, hy g _ hX] at hd
  exact hd

theorem dist_smul_condProj_le_dist_smul {g : Ren} {Z : Omega → Δ} (h : FactorsThru Z (permute g Z)) (h' : FactorsThru (permute g Z) Z) (v : W.M.F) :
    dist (g • condProj Z v) (condProj Z v) ≤ dist (g • v) v := by
  rw [smul_condProj_eq_condProj, ← condProj_eq_condProj h h']
  simpa [condProj] using (Convexity.lipschitzWith_one_proj ((zeroZero_abs_dependsOnRV_and Z).1.isClosedConvex (zeroZero_abs_dependsOnRV_and Z).2)).dist_le_mul (g • v) v

theorem dependsOnRV_condProj (Z : Omega → Δ) (v : W.M.F) : DependsOnRV Z (condProj Z v) := (proj_mem_and_inner_ (zeroZero_abs_dependsOnRV_and Z).1 (zeroZero_abs_dependsOnRV_and Z).2 v).1

theorem condProj_eq {Z : Omega → Δ} {v : W.M.F} (h : DependsOnRV Z v) : condProj Z v = v :=
  Convexity.proj_eq3 ((zeroZero_abs_dependsOnRV_and Z).1.isClosedConvex (zeroZero_abs_dependsOnRV_and Z).2) h

theorem dependsOnRV2 {Z : Omega → Δ} {x y : W.M.F} (hx : DependsOnRV Z x) (hy : DependsOnRV Z y) : DependsOnRV Z (x ⊞₂ y) :=
  (zeroZero_abs_dependsOnRV_and Z).1.box x hx y hy

theorem dependsOnRV_smul2 {Z : Omega → Δ} {x : W.M.F} (hx : DependsOnRV Z x) (c : ℝ≥0) : DependsOnRV Z (c • x) := (zeroZero_abs_dependsOnRV_and Z).1.smul c x hx

end CoreLib.ModP.FintypeZeroIsValidImp
