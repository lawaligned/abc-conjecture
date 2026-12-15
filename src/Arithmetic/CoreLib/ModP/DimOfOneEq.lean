module

public import Arithmetic.CoreLib.ModP.ClsFintypeSub
public import Arithmetic.CoreLib.ModP.Box
public import Arithmetic.CoreLib.FinSystem.DimOfEqAppEqApp
public import Arithmetic.CoreLib.LatticeSystem.EqOneZeroTheoremCommRing
public import Arithmetic.CoreLib.ModularVal.SpreadLeSpread

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace CoreLib.ModP
open MetricCone Convexity

section Sums
variable {K : Type} [Field K] {M N P : FinSystem.{0} K} {ι κ : Type} [Fintype ι] [Fintype κ]

abbrev iSupAlongEqGtOmit (t : Matrix κ ι K) (A : ι → M.Sub Unit) : M.Sub κ := ⨆ i, LatticeSystem.Sub.along (fun k => t k i) (A i)

omit [Fintype ι] in
theorem dimOf_iSup_eq_gt_unit_le_dimOf (c : FinSystem.FintypeSubImp M N) (t : Matrix κ ι K) (A : ι → M.Sub Unit) :
    FinSystem.dimOf (iSupAlongEqGtOmit t fun i => c.eq53 Unit (A i)) ≤ FinSystem.dimOf (iSupAlongEqGtOmit t A) := by
  rw [← c.dimOfEqDimOf κ]
  exact FinSystem.strictMono_dimOf_sub_imp.monotone (iSup_le fun i => (c.map_le _ _).trans ((c.eq53 κ).mono (le_iSup_of_le i le_rfl)))

omit [Fintype ι] in
theorem dimOf_iSup_submatrix_comp {ι' κ' : Type} [Fintype ι'] [Fintype κ'] (r : κ' ≃ κ) (s : ι' ≃ ι) (t : Matrix κ ι K)
    (A : ι → M.Sub Unit) : FinSystem.dimOf (iSupAlongEqGtOmit (t.submatrix r s) (A ∘ s)) = FinSystem.dimOf (iSupAlongEqGtOmit t A) := by
  classical
  have ker : LatticeSystem.Sub.pullback (eqOneZeroTheoremCommRing K r) (⊥ : M.Sub κ') = ⊥ :=
    LatticeSystem.Sub.pullback_bot_sub_eq2 (s := eqOneZeroTheoremCommRing K r.symm) (by ext i j; simp [eqOne_mul_eq_submatrix, eqOneZeroTheoremCommRing, Matrix.one_apply, eq_comm])
  rw [FinSystem.dimOf_eq_dimOf_map (eqOneZeroTheoremCommRing K r) (iSupAlongEqGtOmit t A), ker, inf_bot_eq, FinSystem.dimOf_bot_sub_eq, add_zero]
  congr 1
  rw [iSupAlongEqGtOmit, iSupAlongEqGtOmit, ← s.iSup_comp, ← Finset.sup_univ_eq_iSup, ← Finset.sup_univ_eq_iSup,
    Finset.apply_sup_eq_sup_comp (LatticeSystem.Sub.map (eqOneZeroTheoremCommRing K r)) (LatticeSystem.Sub.map3 _) (LatticeSystem.Sub.bot_sub_map_eq _)]
  refine congrArg _ (funext fun i => ?_)
  rw [Function.comp_apply, Function.comp_apply, LatticeSystem.Sub.along_map_eq_along]
  congr 1
  funext k
  simp [eqOneZeroTheoremCommRing, Matrix.mulVec, dotProduct]

theorem app_eq5 (c : FinSystem.FintypeSubImp M N) (φ : M.toLatticeSystem.Hom N.toLatticeSystem)
    (hφ : ∀ ι [Fintype ι] (A : M.Sub ι), FinSystem.dimOf (M := N) (φ.app ι A) = FinSystem.dimOf A) {𝒰 : Set (M.Sub Unit)}
    (h : ∀ U ∈ 𝒰, φ.app Unit U = c.eq53 Unit U) {A : M.Sub κ} (hA : LatticeSystem.Struct70 𝒰 κ A) : φ.app κ A = c.eq53 κ A := by
  have of_le : ∀ {ι} [Fintype ι] {A : M.Sub ι}, φ.app ι A ≤ c.eq53 ι A → φ.app ι A = c.eq53 ι A :=
    fun h => ModularVal.eq179 (L := N.Sub _) h ((c.dimOfEqDimOf _ _).trans (hφ _ _).symm).le
  have h6 : ∀ {ι} [Fintype ι] {A : M.Sub ι}, c.eq53 ι A ≤ φ.app ι A → φ.app ι A = c.eq53 ι A :=
    fun h => (ModularVal.eq179 (L := N.Sub _) h ((hφ _ _).trans (c.dimOfEqDimOf _ _).symm).le).symm
  induction hA with
  | gen hU => exact h _ hU
  | bot => exact of_le (by rw [φ.appBotEqBot]; exact bot_le)
  | inf _ _ x y => exact h6 (by rw [φ.app_eq_app, x, y]; exact (c.eq53 _).mono.map_inf_le _ _)
  | sup _ _ x y => exact of_le (by rw [φ.appEqApp2, x, y]; exact (c.eq53 _).mono.le_map_sup _ _)
  | map t _ x => exact of_le (by rw [φ.fintypeMatrix2, x]; exact c.map_le t _)
  | comap t _ x => exact h6 (by rw [φ.fintypeMatrix3, x]; exact c.le_comap t _)

theorem app_eq3 (c : FinSystem.FintypeSubImp M N) {𝒰 : Set (M.Sub Unit)} (top : ⊤ ∈ 𝒰)
    (hgen : ∀ κ [Fintype κ], M.exists2 𝒰 κ = Set.univ)
    (h : ∀ (m n : ℕ) (t : Matrix (Fin m) (Fin n) K) (A : Fin n → M.Sub Unit), (∀ i, A i ∈ 𝒰) →
      FinSystem.dimOf (iSupAlongEqGtOmit t fun i => c.eq53 Unit (A i)) = FinSystem.dimOf (iSupAlongEqGtOmit t A)) :
    ∃ φ : M.toLatticeSystem.Hom N.toLatticeSystem, ∀ κ [Fintype κ] (A : M.Sub κ), φ.app κ A = c.eq53 κ A := by
  let U : Option 𝒰 → M.Sub Unit := fun x => x.elim ⊤ Subtype.val
  have hU : Set.range U = 𝒰 := Set.Subset.antisymm
    (Set.range_subset_iff.2 fun x => by cases x with | none => exact top | some x => exact x.2)
    fun A hA => ⟨some ⟨A, hA⟩, rfl⟩
  obtain ⟨φ, hφ, dimOf⟩ := FinSystem.app_eq9 M N U (fun x => c.eq53 Unit (U x)) rfl (c.top_eq Unit)
    (by rw [hU]; exact hgen) fun {ι κ} _ _ x t => by
      rw [← dimOf_iSup_submatrix_comp (Fintype.equivFin κ).symm (Fintype.equivFin ι).symm t,
        ← dimOf_iSup_submatrix_comp (Fintype.equivFin κ).symm (Fintype.equivFin ι).symm t]
      exact (h _ _ _ _ fun i => hU ▸ Set.mem_range_self _).symm
  refine ⟨φ, fun κ _ => ModularVal.eq194 (L := M.Sub κ) (L' := N.Sub κ) (s := {A | LatticeSystem.Struct70 𝒰 κ A})
    (fun A => (hgen κ).ge (Set.mem_univ A)) (fun A B => (FinSystem.spread_eq_sub_app_eq_spread φ (dimOf κ) A B).le)
    (ModularVal.spread_le_spread5 (c.eq53 κ).mono (c.dimOfEqDimOf κ)) fun A hA => app_eq5 c φ dimOf (fun V hV => ?_) hA⟩
  exact hφ (some ⟨V, hV⟩)

abbrev MatrixFinImpSubUnit (M : FinSystem.{0} K) : Type := Σ m n : ℕ, Matrix (Fin m) (Fin n) K × (Fin n → M.Sub Unit)
def dimOfOneEq (d : FinSystem.FintypeSubImp M N) (q : MatrixFinImpSubUnit M) : ℝ := FinSystem.dimOf (iSupAlongEqGtOmit q.2.2.1 fun i => d.eq53 Unit (q.2.2.2 i))

variable {I : Type} {𝒰 : Ultrafilter I} {N' : I → FinSystem.{0} K} {Ω : FinSystem.{0} K} (U : ClsFintypeSub 𝒰 N' Ω)
theorem ClsFintypeSub.cls_eq_gt_iSup (t : Matrix κ ι K) (A : ι → ∀ i, (N' i).Sub Unit) :
    U.cls κ (fun i => iSupAlongEqGtOmit t fun k => A k i) = iSupAlongEqGtOmit t fun k => U.cls Unit (A k) := by
  have bot : U.cls κ ⊥ = ⊥ := by
    have := U.eqGt25 (0 : Matrix κ κ K) ⊥
    simp only [LatticeSystem.Sub.map_zero_matrix_eq] at this
    exact this
  have := Finset.apply_sup_eq_sup_comp (s := Finset.univ) (f := fun k i => LatticeSystem.Sub.along (fun l => t l k) (A k i))
    (U.cls κ) (U.eq68 κ) bot
  rw [Finset.sup_univ_eq_iSup, Finset.sup_univ_eq_iSup] at this
  refine (congrArg _ (funext fun i => (iSup_apply ..).symm)).trans (this.trans ?_)
  exact iSup_congr fun k => U.eqGt25 _ _
end Sums

variable {K : Type} [Field K] {G : Type} [Group G]

theorem opposite_unit_imp_opposite (O : Struct25 K G) {I : Type} (𝒰 : Ultrafilter I) (O' : I → Struct25 K G)
    (d : ∀ i, FintypeSubApp O.a (O' i).a) : ∃ (Ω : Struct25 K G) (D : FintypeSubApp O.a Ω.a),
      (∀ x x', (∀ i, RFiltration.Opposite ((d i).unit2 x) ((d i).unit2 x')) → RFiltration.Opposite (D.unit2 x) (D.unit2 x')) ∧
      ∀ q, Tendsto (fun i => dimOfOneEq (d i).toFintypeSubImp q) 𝒰 (𝓝 (dimOfOneEq D.toFintypeSubImp q)) := by
  have one := fun i => (O' i).one
  obtain ⟨Ω, ⟨U⟩⟩ := nonempty_clsFintype2 𝒰 (fun i => (O' i).M) one
  obtain ⟨a, ha⟩ := U.app_eq7 one (fun _ => ⊤) (fun _ => .of_forall fun _ => trivial)
    fun i => (O' i).a.comp (Subgroup.subtype ⊤)
  obtain ⟨D, eq53, unit2⟩ := U.eq_and2 one Set.univ univ_mem fun i _ => (d i).toFintypeSubImp
  have h6 : ∀ κ [Fintype κ] S, D.eq53 κ S = U.cls κ fun i => (d i).eq53 κ S := fun κ _ S => eq53 κ S _ fun _ _ => rfl
  refine ⟨⟨Ω, a, U.totalOf one⟩, ⟨D, fun g κ _ S => ?_⟩, fun x x' opposite2 => ?_, fun q => ?_⟩
  · rw [h6, h6]
    exact ha g κ _ _ (.of_forall fun i => ⟨trivial, (d i).field157 g κ S⟩)
  · obtain ⟨h8, ex⟩ := unit2 x (fun i => (d i).unit2 x) fun _ _ => rfl
    obtain ⟨x2, ex'⟩ := unit2 x' (fun i => (d i).unit2 x') fun _ _ => rfl
    have zero := U.eq_gt_smul2 one 0 h8
    simp only [MetricCone.zero_ge_zero_smul] at zero
    change D.unit2 x ⊞₂ D.unit2 x' = 0
    rw [ex, ex', ← U.eq_gt_eq_gt_eq2 one h8 x2, ← zero]
    exact congrArg _ (funext opposite2)
  · have e : dimOfOneEq D q = fn139 𝒰 fun i => dimOfOneEq (d i).toFintypeSubImp q := by
      simp only [dimOfOneEq, h6]
      rw [← U.cls_eq_gt_iSup, U.dimOfEqGt3]
    rw [e]
    refine tendsto5 𝒰 (C := FinSystem.dimOf (iSupAlongEqGtOmit q.2.2.1 q.2.2.2)) (.of_forall fun i => ?_)
    rw [abs_of_nonneg (show 0 ≤ dimOfOneEq (d i).toFintypeSubImp q from ENNReal.toReal_nonneg)]
    exact dimOf_iSup_eq_gt_unit_le_dimOf _ _ _

theorem opposite_unit_imp_opposite_unit_and_dimOf (O : Struct25 K G) {I : Type} [Nonempty I] (O' : I → Struct25 K G) (d : ∀ i, FintypeSubApp O.a (O' i).a)
    (dir : Directed (· ≥ ·) fun i => dimOfOneEq (d i).toFintypeSubImp) : ∃ (Ω : Struct25 K G) (D : FintypeSubApp O.a Ω.a),
      (∀ x x', (∀ i, RFiltration.Opposite ((d i).unit2 x) ((d i).unit2 x')) → RFiltration.Opposite (D.unit2 x) (D.unit2 x')) ∧
      ∀ i, dimOfOneEq D.toFintypeSubImp ≤ dimOfOneEq (d i).toFintypeSubImp := by
  let _ : Preorder I := .lift fun i => dimOfOneEq (d i).toFintypeSubImp
  have : IsCodirectedOrder I := ⟨dir⟩
  obtain ⟨Ω, D, opposite2, lim⟩ := opposite_unit_imp_opposite O (Ultrafilter.of atBot) O' d
  refine ⟨Ω, D, opposite2, fun i q => le_of_tendsto (lim q) ?_⟩
  exact ((eventually_le_atBot i).filter_mono (Ultrafilter.of_le _)).mono fun k hk => hk q

private theorem le122 {α : Type*} [Preorder α] (s : Set α) (ne : s.Nonempty)
    (h : ∀ c ⊆ s, IsChain (· ≥ ·) c → ∀ y ∈ c, ∃ r ∈ s, ∀ z ∈ c, r ≤ z) : ∃ m ∈ s, ∀ y ∈ s, y ≤ m → m ≤ y :=
  let ⟨m, _, hm⟩ := zorn_le_nonempty₀ (α := αᵒᵈ) s h _ ne.some_mem
  ⟨m, hm.1, fun _ hy => hm.2 hy⟩

theorem dimOf_trans_tow976979_eq (O : Struct25 K G) {J : Type} (x x' : J → O.M.F) (h : ∀ j, RFiltration.Opposite (x j) (x' j)) :
    ∃ (O₁ : Struct25 K G) (d : FintypeSubApp O.a O₁.a), (∀ j, RFiltration.Opposite (d.unit2 (x j)) (d.unit2 (x' j))) ∧
      ∀ (O₂ : Struct25 K G) (c : FintypeSubApp O₁.a O₂.a), (∀ j, RFiltration.Opposite (c.unit2 (d.unit2 (x j))) (c.unit2 (d.unit2 (x' j)))) →
        dimOfOneEq (d.trans c).toFintypeSubImp = dimOfOneEq d.toFintypeSubImp := by
  let s : Set (MatrixFinImpSubUnit O.M → ℝ) := {r | ∃ (O₁ : Struct25 K G) (d : FintypeSubApp O.a O₁.a),
    (∀ j, RFiltration.Opposite (d.unit2 (x j)) (d.unit2 (x' j))) ∧ dimOfOneEq d.toFintypeSubImp = r}
  have chain : ∀ c ⊆ s, IsChain (· ≥ ·) c → ∀ y ∈ c, ∃ r ∈ s, ∀ z ∈ c, r ≤ z := fun c hs hc y hy => by
    choose O' d hd e using fun i : c => hs i.2
    have : Nonempty c := ⟨⟨y, hy⟩⟩
    obtain ⟨Ω, D, opposite2, le⟩ := opposite_unit_imp_opposite_unit_and_dimOf O O' d (by simpa only [e] using hc.directedOn.directed_val)
    exact ⟨_, ⟨Ω, D, fun j => opposite2 _ _ fun i => hd i j, rfl⟩, fun z hz => (le ⟨z, hz⟩).trans_eq (e _)⟩
  obtain ⟨_, ⟨O₁, d, hd, rfl⟩, min⟩ := le122 s ⟨_, O, (HomTov747052DimOf.aux37 O.a).eq54, h, rfl⟩ chain
  refine ⟨O₁, d, hd, fun O₂ c hc => ?_⟩
  have le : dimOfOneEq (d.trans c).toFintypeSubImp ≤ dimOfOneEq d.toFintypeSubImp := fun q => dimOf_iSup_eq_gt_unit_le_dimOf c.toFintypeSubImp _ _
  exact le_antisymm le (min _ ⟨O₂, d.trans c, hc, rfl⟩ le)

end CoreLib.ModP
