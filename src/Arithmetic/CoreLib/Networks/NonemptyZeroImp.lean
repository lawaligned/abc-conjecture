module

public import Arithmetic.CoreLib.Networks.AppEqAppUnit

@[expose] public section

open Matrix Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace CoreLib.Networks.NSColNeZero
open LatticeSystem LatticeSystem.Sub

section prod
variable {I : Type} {M : I → LatticeSystem.{0} ℚ} {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ]

def comapEqGt (S : ∀ i, (M i).Sub ι) : (LatticeSystem.piProd M).Sub ι :=
  ⟨Submodule.comap (LinearMap.pi fun i => LinearMap.pi fun k =>
      (LinearMap.proj i : (∀ i, (M i).W) →ₗ[ℚ] (M i).W) ∘ₗ LinearMap.proj k) (Submodule.pi Set.univ fun i => (S i).1),
    S, fun _ => ⟨fun h i => h i trivial, fun h i _ => h i⟩⟩

omit [Fintype ι] in
theorem mem_comapEq_one_iff (S : ∀ i, (M i).Sub ι) (x : ι → ∀ i, (M i).W) :
    x ∈ (comapEqGt S).1 ↔ ∀ i, (fun k => x k i) ∈ (S i).1 := ⟨fun h i => h i trivial, fun h i _ => h i⟩

omit [Fintype κ] in
theorem eq_gt_actOn_eq_actOn_eq_gt (t : Matrix κ ι ℚ) (x : ι → ∀ i, (M i).W) (i : I) :
    (fun k => actOn (∀ i, (M i).W) t x k i) = actOn (M i).W t fun k => x k i := by
  funext k
  simp [actOn_eq_sum_smul]

theorem comapEq_eq_gt_bot : comapEqGt (fun i => (⊥ : (M i).Sub ι)) = ⊥ :=
  le_bot_iff.1 fun x hx => mem_bot_sub_one_iff_eq_zero.2 (funext₂ fun k i => congrFun (mem_bot_sub_one_iff_eq_zero.1 ((mem_comapEq_one_iff _ x).1 hx i)) k)

theorem comapEq_eq_gt_top : comapEqGt (fun i => (⊤ : (M i).Sub ι)) = ⊤ :=
  top_le_iff.1 fun x _ => (mem_comapEq_one_iff _ x).2 fun _ => mem_top_sub_one _

theorem comapEq_eq_gt_eq2 (S T : ∀ i, (M i).Sub ι) : comapEqGt (fun i => S i ⊓ T i) = comapEqGt S ⊓ comapEqGt T :=
  eq213 fun x => (mem_comapEq_one_iff _ x).trans <|
    forall_and.trans (and_congr (mem_comapEq_one_iff S x).symm (mem_comapEq_one_iff T x).symm)

theorem comapEq_eq_gt_eq_comapEq (S T : ∀ i, (M i).Sub ι) : comapEqGt (fun i => S i ⊔ T i) = comapEqGt S ⊔ comapEqGt T := by
  refine eq213 fun x => (mem_comapEq_one_iff _ x).trans (Iff.trans ⟨fun h => ?_, ?_⟩ mem_one_iff_exists_mem_one_exists.symm)
  · choose y hy z hz e using fun i => mem_one_iff_exists_mem_one_exists.1 (h i)
    exact ⟨fun k i => y i k, (mem_comapEq_one_iff _ _).2 hy, fun k i => z i k, (mem_comapEq_one_iff _ _).2 hz,
      funext₂ fun k i => congrFun (e i) k⟩
  · rintro ⟨y, hy, z, hz, rfl⟩ i
    exact mem_one_iff_exists_mem_one_exists.2 ⟨_, (mem_comapEq_one_iff _ _).1 hy i, _, (mem_comapEq_one_iff _ _).1 hz i, rfl⟩

theorem comapEq_eq_gt_map (t : Matrix κ ι ℚ) (S : ∀ i, (M i).Sub ι) :
    comapEqGt (fun i => (S i).map t) = (comapEqGt S).map t := by
  refine eq213 fun x => (mem_comapEq_one_iff _ x).trans ⟨fun h => ?_, ?_⟩
  · choose y hy e using fun i => mem_map_one_iff_exists_mem_one.1 (h i)
    exact ⟨fun k i => y i k, (mem_comapEq_one_iff _ _).2 hy,
      funext₂ fun k i => congrFun ((eq_gt_actOn_eq_actOn_eq_gt t (fun k i => y i k) i).trans (e i)) k⟩
  · rintro ⟨y, hy, rfl⟩ i
    exact ⟨_, (mem_comapEq_one_iff _ _).1 hy i, (eq_gt_actOn_eq_actOn_eq_gt t y i).symm⟩

theorem comapEq_eq_gt_pullback (t : Matrix κ ι ℚ) (S : ∀ i, (M i).Sub κ) :
    comapEqGt (fun i => (S i).pullback t) = (comapEqGt S).pullback t :=
  eq213 fun x => (mem_comapEq_one_iff _ x).trans <| Iff.trans
    (forall_congr' fun i => by rw [eq_gt_actOn_eq_actOn_eq_gt t x i]; exact mem_pullback_one_iff_actOn_mem_one) (mem_comapEq_one_iff S (actOn _ t x)).symm

theorem comapEq_eq_gt_eq (q : Matrix μ ι ℚ) (U : ι → ∀ i, (M i).Sub Unit) :
    comapEqGt (fun i => fn86 q fun j => U j i) = fn86 q fun j => comapEqGt (U j) := by
  classical
  unfold fn86
  induction (Finset.univ : Finset ι) using Finset.induction_on with
  | empty => exact comapEq_eq_gt_bot
  | insert j s _ ih =>
    simp only [Finset.sup_insert]
    rw [comapEq_eq_gt_eq_comapEq, ih]
    exact congrArg (· ⊔ _) (comapEq_eq_gt_map _ _)

theorem comapEq_eq_gt_eqGt (p : Matrix κ μ ℚ) (K : κ → ∀ i, (M i).Sub Unit) :
    comapEqGt (fun i => eqGt15 p fun j => K j i) = eqGt15 p fun j => comapEqGt (K j) := by
  classical
  unfold eqGt15
  induction (Finset.univ : Finset κ) using Finset.induction_on with
  | empty => exact comapEq_eq_gt_top
  | insert j s _ ih =>
    simp only [Finset.inf_insert]
    rw [comapEq_eq_gt_eq2, ih]
    exact congrArg (· ⊓ _) (comapEq_eq_gt_pullback _ _)
end prod

variable {C R : Type} [Preorder C] [Preorder R] (r : FintypeImpMatrix C R)

theorem nonempty_zeroImp3 {I : Type} (𝒰 : Ultrafilter I) (hc : ∃ s : ℕ → Set I, (∀ n, s n ∈ 𝒰) ∧ ⋂ n, s n = ∅)
    (M : I → LatticeSystemRelFintypeSubImp.{0} ℚ) (U : C → ∀ i, (M i).toLatticeSystem.Sub Unit) (K : R → ∀ i, (M i).toLatticeSystem.Sub Unit)
    (hU : ∀ a a', a ≤ a' → ∀ᶠ i in (𝒰 : Filter I), U a i ≤ U a' i)
    (hK : ∀ b b', b ≤ b' → ∀ᶠ i in (𝒰 : Filter I), K b i ≤ K b' i)
    (hN : ∀ {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ] (a : ι → C) (b : κ → R)
      (p : Matrix κ μ ℚ) (q : Matrix μ ι ℚ), ∀ᶠ i in (𝒰 : Filter I),
        (M i).rel (fn86 q fun j => U (a j) i) (eqGt15 p fun k => K (b k) i) = r.N b a (p * q)) :
    Nonempty (ZeroImpSubUnitImp r) := by
  obtain ⟨N, φ, -, hφ⟩ := FinSystem.tendsto_eq_gt_rel_of_exists_latticeSystem 𝒰 M hc
  have key : ∀ (ι : Type) [Fintype ι] (S T : ∀ i, (M i).toLatticeSystem.Sub ι) (c : ℝ≥0∞),
      (∀ᶠ i in (𝒰 : Filter I), (M i).rel (S i) (T i) = c) →
        N.rel (φ.app ι (comapEqGt S)) (φ.app ι (comapEqGt T)) = c := fun ι _ S T c h =>
    tendsto_nhds_unique (hφ ι S T _ _ (mem_comapEq_one_iff S) (mem_comapEq_one_iff T))
      (tendsto_const_nhds.congr' (h.mono fun _ e => e.symm))
  refine ⟨⟨N, fun a => φ.app Unit (comapEqGt (U a)), fun b => φ.app Unit (comapEqGt (K b)),
    fun a a' h => N.strict (key _ _ _ _ ((hU a a' h).mono fun i => (M i).rel2)),
    fun b b' h => N.strict (key _ _ _ _ ((hK b b' h).mono fun i => (M i).rel2)), fun a b p q => ?_⟩⟩
  have := key _ _ _ _ (hN a b p q)
  rwa [comapEq_eq_gt_eq, comapEq_eq_gt_eqGt, app_eq_app_unit, app_eqGt_eq_app_eqGt] at this

def fn120 (s : Finset C) : s →o C := ⟨Subtype.val, fun _ _ h => h⟩

theorem nonempty_zeroImp (h : ∀ (s : Finset C) (t : Finset R), Nonempty (ZeroImpSubUnitImp (r.pull (fn120 s) (fn120 t)))) :
    Nonempty (ZeroImpSubUnitImp r) := by
  classical
  let I := Finset C × Finset R × ℕ
  let 𝒰 : Ultrafilter I := Ultrafilter.of atTop
  have h𝒰 : ∀ i₀ : I, ∀ᶠ i in (𝒰 : Filter I), i₀ ≤ i := fun i₀ => Ultrafilter.of_le atTop (eventually_ge_atTop i₀)
  have hC : ∀ a : C, ∀ᶠ i in (𝒰 : Filter I), a ∈ i.1 := fun a =>
    (h𝒰 ({a}, ∅, 0)).mono fun i hi => hi.1 (Finset.mem_singleton_self a)
  have hR : ∀ b : R, ∀ᶠ i in (𝒰 : Filter I), b ∈ i.2.1 := fun b =>
    (h𝒰 (∅, {b}, 0)).mono fun i hi => hi.2.1 (Finset.mem_singleton_self b)
  let ρ : ∀ i : I, ZeroImpSubUnitImp (r.pull (fn120 i.1) (fn120 i.2.1)) := fun i => (h i.1 i.2.1).some
  refine nonempty_zeroImp3 r 𝒰 ⟨fun n => {i | n ≤ i.2.2}, fun n => ?_, ?_⟩ (fun i => (ρ i).M.toLatticeSystemRelFintypeSubImp)
    (fun a i => if h : a ∈ i.1 then (ρ i).U ⟨a, h⟩ else ⊥) (fun b i => if h : b ∈ i.2.1 then (ρ i).K ⟨b, h⟩ else ⊤)
    (fun a a' e => ?_) (fun b b' e => ?_) fun a b p q => ?_
  · exact (h𝒰 (∅, ∅, n)).mono fun i hi => hi.2.2
  · exact Set.eq_empty_of_forall_notMem fun i hi => Nat.not_succ_le_self _ (Set.mem_iInter.1 hi (i.2.2 + 1))
  · filter_upwards [hC a, hC a'] with i h h'
    rw [dite_eq_left h, dite_eq_left h']
    exact (ρ i).monotone10 e
  · filter_upwards [hR b, hR b'] with i h h'
    rw [dite_eq_left h, dite_eq_left h']
    exact (ρ i).monotone4 e
  · filter_upwards [eventually_all.2 fun j => hC (a j), eventually_all.2 fun k => hR (b k)] with i h h'
    simp only [h, h', dite_eq_left]
    exact (ρ i).rel_eq (fun j => ⟨a j, h j⟩) (fun k => ⟨b k, h' k⟩) p q

end CoreLib.Networks.NSColNeZero
