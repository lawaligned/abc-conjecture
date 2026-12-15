module

public import Arithmetic.CoreLib.ModP.ImpGeZeroImpOmega
public import Arithmetic.CoreLib.FinSystem.DimOfEqAppEqApp
public import Arithmetic.CoreLib.MetricCone.BigSumMem

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace CoreLib.ModP.NSExistsVarPath
open MetricCone

section Graph
variable {K : Type} [Field K] {M N : FinSystem.{0} K}
def dimOfEqISup {ρ κ : Type} [Fintype ρ] (v : Matrix ρ κ K) (y : κ → M.F) (a : κ → ℝ) : ℝ :=
  FinSystem.dimOf (M := M) (⨆ i, LatticeSystem.Sub.along (fun r => v r i) ((y i).step (a i)))

theorem dimOf_eq_app_eq_dimOf_eq_app (R : Set (M.F × N.F)) (h0 : (0, 0) ∈ R)
    (h : ∀ {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ K) (z : κ → M.F × N.F) (a : κ → ℝ), (∀ i, z i ∈ R) →
      dimOfEqISup v (fun i => (z i).1) a = dimOfEqISup v (fun i => (z i).2) a) :
    ∃ (M₀ : FinSystem.{0} K) (φ : M₀.toLatticeSystem.Hom M.toLatticeSystem) (ψ : M₀.toLatticeSystem.Hom N.toLatticeSystem)
      (hφ : ∀ S : M₀.Sub Unit, FinSystem.dimOf (M := M) (φ.app Unit S) = FinSystem.dimOf S)
      (hψ : ∀ S : M₀.Sub Unit, FinSystem.dimOf (M := N) (ψ.app Unit S) = FinSystem.dimOf S),
      ∀ z ∈ R, ∃ x, FinSystem.fn101 φ hφ x = z.1 ∧ FinSystem.fn101 ψ hψ x = z.2 := by
  let tag : Option (R × ℝ) → R × ℝ := fun j => j.getD (⟨_, h0⟩, 0)
  let 𝒰 : Set (M.Sub Unit) := Set.range fun j : R × ℝ => j.1.1.1.step j.2
  have mem : ∀ j : R × ℝ, j.1.1.1.step j.2 ∈ Set.range ((M.appEqOneMap_sup'Eq 𝒰).app Unit) := fun j =>
    (M.mem_range_appEq_app 𝒰).2 (M.mem_exists2 𝒰 (.gen ⟨j, rfl⟩))
  have inj := FinSystem.injective_app (ι := Unit) _ (M.dimOf_eq_appEq_app 𝒰)
  choose U hU using id mem
  obtain ⟨ψ, h6, hψ⟩ := FinSystem.app_eq9 (M.gen 𝒰) N (U ∘ tag) (fun j => (tag j).1.1.2.step (tag j).2)
    (inj ((hU _).trans (RFiltration.const_rFiltration_step_eq_top le_rfl))) (RFiltration.const_rFiltration_step_eq_top le_rfl)
    (fun ι _ => FinSystem.gen_exists_eq_univ (by rintro _ ⟨j, rfl⟩; exact ⟨_, ⟨some j, rfl⟩, hU j⟩)) fun a t => by
      rw [← M.dimOf_eq_appEq_app 𝒰, FinSystem.app_iSup_sub_eq]
      simp only [LatticeSystem.Hom.app_along_eq_app, Function.comp_apply, hU]
      exact h t (fun i => (tag (a i)).1.1) (fun i => (tag (a i)).2) fun i => (tag (a i)).1.2
  refine ⟨_, M.appEqOneMap_sup'Eq 𝒰, ψ, M.dimOf_eq_appEq_app 𝒰, hψ Unit, fun z hz => ?_⟩
  obtain ⟨x, hx⟩ := FinSystem.eq143 _ (M.dimOf_eq_appEq_app 𝒰) (y := z.1) fun a => mem (⟨z, hz⟩, a)
  refine ⟨x, hx, RFiltration.ext (funext fun a => ?_)⟩
  have : x.step a = U (⟨z, hz⟩, a) := inj ((congrArg (·.step a) hx).trans (hU (⟨z, hz⟩, a)).symm)
  rw [FinSystem.step_eq_app_unit, this]
  exact h6 (some (⟨z, hz⟩, a))
end Graph

theorem zeroMem_eq {p : ℕ} [Fact p.Prime] {M₀ M N : FinSystem.{0} (Fbar p)} (φ : M₀.toLatticeSystem.Hom M.toLatticeSystem)
    (ψ : M₀.toLatticeSystem.Hom N.toLatticeSystem) (hφ) (hψ) : ZeroMemSmul (Set.range fun x => (FinSystem.fn101 φ hφ x, FinSystem.fn101 ψ hψ x)) where
  zero := ⟨0, Prod.ext (zero_eq_zero29 φ hφ) (zero_eq_zero29 ψ hψ)⟩
  smul c _ _ := by
    rintro ⟨x, ⟨⟩⟩
    exact ⟨c • x, Prod.ext (smul_eq_smul42 φ hφ c x) (smul_eq_smul42 ψ hψ c x)⟩
  box _ _ _ _ := by
    rintro ⟨x, ⟨⟩⟩ ⟨y, ⟨⟩⟩
    exact ⟨x ⊞₂ y, Prod.ext (eq551 φ hφ x y) (eq551 ψ hψ x y)⟩
  closed := (Isometry.of_dist_eq fun x y => by
    rw [Prod.dist_eq, (isometry5 φ hφ).dist_eq, (isometry5 ψ hψ).dist_eq, max_self]).isClosedEmbedding.2
  fib C z z' s h := by
    choose! x hx using h
    have node : ∀ v ∈ C.map (ptEmb p), Function.invFun (ptEmb (K := Fbar p) p) v ∈ C := fun v fn94 => by
      obtain ⟨w, hw, rfl⟩ := Finset.mem_map.1 fn94
      rwa [Function.leftInverse_invFun (ptEmb p).injective]
    refine ⟨eqGtEq5 p C x s, Prod.ext ?_ ?_⟩
    · exact (frobLimit_eq_gt_eq2 p _ _ _ φ hφ).symm.trans (frobLimit_eq_frobLimit2 p _ _ _ _ fun v fn94 => congrArg Prod.fst (hx _ (node v fn94)))
    · exact (frobLimit_eq_gt_eq2 p _ _ _ ψ hψ).symm.trans (frobLimit_eq_frobLimit2 p _ _ _ _ fun v fn94 => congrArg Prod.snd (hx _ (node v fn94)))

section Power
variable {K : Type} [Field K] {W : FieldSystem K}
theorem aux_eq_bigSum_eq {J : Type} (s : Finset J) (x : J → VarPath CoordIdx) (A : J → Finset CoordIdx) (h : ∀ j, (x j).Tame (A j))
    (hd : Pairwise fun i j => Disjoint (A i) (A j)) : W.F (VarPath.aux16 s x) = bigSum s fun j => W.F (x j) := by
  classical
  have list : ∀ l : List J, l.Nodup →
      W.F (VarPath.aux16 l.toFinset x) = (l.map fun j => W.F (x j)).foldr (· ⊞₂ ·) 0 := fun l hl => by
    induction l with
    | nil => rw [List.toFinset_nil, VarPath.aux_empty_eq_trivObj, W.zero_eq_zero]; rfl
    | cons j l ih =>
      obtain ⟨hj, hl⟩ := List.nodup_cons.1 hl
      rw [List.toFinset_cons, VarPath.aux_insert_eq_add, List.map_cons, List.foldr_cons, ← ih hl]
      refine W.add _ _ _ _ (h j) (VarPath.aux_tame_biUnion _ x A (fun i _ => h i) fun _ _ _ _ ne => hd ne) ?_
      exact (Finset.disjoint_biUnion_right ..).2 fun i hi => hd fun e => hj (e ▸ List.mem_toFinset.1 hi)
  simpa only [Finset.toList_toFinset, bigSum] using list _ s.nodup_toList

theorem aux102 {J : Type} [Fintype J] [DecidableEq J] (j : J) {x : J → VarPath CoordIdx}
    (h : ∀ i ≠ j, x i = VarPath.trivObj) : VarPath.aux16 Finset.univ x = x j := by
  have zero : ∀ s : Finset J, j ∉ s → VarPath.aux16 s x = VarPath.trivObj := fun s hs => by
    induction s using Finset.induction_on with
    | empty => exact VarPath.aux_empty_eq_trivObj x
    | insert i s _ ih =>
      rw [VarPath.aux_insert_eq_add, ih fun h' => hs (Finset.mem_insert_of_mem h'), VarPath.add_trivObj_eq]
      exact h i fun e => hs (e ▸ Finset.mem_insert_self i s)
  rw [← Finset.insert_erase (Finset.mem_univ j), VarPath.aux_insert_eq_add, zero _ (Finset.notMem_erase _ _), VarPath.add_trivObj_eq]

theorem pow_update_eq_gt {m : ℕ} (c : FinImpFinset m) (j : Fin m) {x : VarPath CoordIdx} (hx : x.Tame (c.I j)) :
    W.F (c.pow (Function.update (fun _ => .trivObj) j x)) =
      (NNReal.sqrt (c.q j))⁻¹ • bigSum Finset.univ fun k => c.g j k • W.F x := by
  have pos : ∀ i, 0 < 1 / √(c.q i) := fun i => by have := c.pos i; positivity
  have on : ∀ k, (x.move (c.g j k).1).Tame (c.I' j k) := fun k => hx.move (c.eq71 j k) (c.offPartMoveEqOffPart j k)
  have field101 : Pairwise fun k k' => Disjoint (c.I' j k) (c.I' j k') := fun k k' ne =>
    c.pairwiseFinEq (i := ⟨j, k⟩) (j := ⟨j, k'⟩) (by simpa using ne)
  have scale : 1 / √(c.q j) = ((NNReal.sqrt (c.q j))⁻¹ : ℝ≥0) := by simp
  rw [FinImpFinset.pow, VarPath.foldrAdd_ofFn_eq_aux, aux102 j fun i hi => ?_, Function.update_self, VarPath.foldrAdd_ofFn_eq_aux, scale,
    W.scale _ _ (by simpa using (c.pos j).ne') ⟨_, VarPath.aux_tame_biUnion _ _ _ (fun k _ => on k) fun _ _ _ _ ne => field101 ne⟩,
    aux_eq_bigSum_eq _ _ _ on field101]
  · exact congrArg _ (bigSum_eq_bigSum4 fun k _ => (smul_eq_move_one _ ⟨_, hx⟩).symm)
  · simp only [Function.update_of_ne hi, VarPath.move_eq]
    rw [VarPath.foldrAdd_ofFn_eq_aux, aux102 ⟨0, c.pos i⟩ fun _ _ => rfl, VarPath.trivObj_varPath_rescaleBy_eq (pos i)]

theorem dimOf_eq_gt_one {σ : Type} [Fintype σ] {I : σ → Finset CoordIdx} (field101 : Pairwise fun α β => Disjoint (I α) (I β))
    {q : σ → ℕ} (pos : ∀ α, 0 < q α) {g : ∀ α, Fin (q α) → Ren} {I' : ∀ α, Fin (q α) → Finset CoordIdx}
    (eq71 : ∀ α k, (ofCoords (I α)).move (g α k).1 = ofCoords (I' α k) ∧ (offPart (I α)).move (g α k).1 = offPart (I' α k))
    (pairwiseFinEq : Pairwise fun a b : Σ α, Fin (q α) => Disjoint (I' a.1 a.2) (I' b.1 b.2))
    {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ K) (z : κ → W.M.F × W.M.F) (a : κ → ℝ)
    (hz : ∀ i, z i = (0, 0) ∨ ∃ α x, VarPath.Tame x (I α) ∧
      z i = (W.F x, (NNReal.sqrt (q α))⁻¹ • bigSum Finset.univ fun k => g α k • W.F x)) :
    dimOfEqISup v (fun i => (z i).1) a = dimOfEqISup v (fun i => (z i).2) a := by
  let e := (Fintype.equivFin σ).symm
  let c : FinImpFinset (Fintype.card σ) := ⟨fun j => I (e j), fun _ _ ne => field101 (e.injective.ne ne), fun j => q (e j),
    fun j => pos _, fun j => g (e j), fun j => I' (e j), fun j k => (eq71 _ k).1, fun j k => (eq71 _ k).2,
    fun _ _ ne => pairwiseFinEq (((Equiv.sigmaCongrLeft (β := fun α => Fin (q α)) e).injective.ne ne))⟩
  have field39 : ∀ i, ∃ x : Fin (Fintype.card σ) → VarPath CoordIdx, (∀ j, (x j).Tame (c.I j)) ∧
      (z i).1 = W.F (VarPath.foldrAddTrivObj (List.ofFn x)) ∧ (z i).2 = W.F (c.pow x) := fun i => by
    rcases hz i with h | ⟨α, x, hx, h⟩ <;> rw [h]
    · exact ⟨fun _ => .trivObj, fun _ => VarPath.trivObj_varPath_tame, by rw [c.pow_eq_gt_trivObj.2, W.zero_eq_zero], by rw [c.pow_eq_gt_trivObj.1, W.zero_eq_zero]⟩
    obtain ⟨j, rfl⟩ := e.surjective α
    refine ⟨Function.update (fun _ => .trivObj) j x, fun j' => ?_, ?_, (pow_update_eq_gt c j hx).symm⟩
    · rcases eq_or_ne j' j with rfl | ne
      · rwa [Function.update_self]
      · rw [Function.update_of_ne ne]; exact VarPath.trivObj_varPath_tame
    · rw [VarPath.foldrAdd_ofFn_eq_aux, aux102 j fun _ ne => Function.update_of_ne ne _ _, Function.update_self]
  choose x on h₁ h₂ using field39
  simp only [dimOfEqISup, h₁, h₂]
  exact (W.power c v x a on).symm
end Power

end CoreLib.ModP.NSExistsVarPath
