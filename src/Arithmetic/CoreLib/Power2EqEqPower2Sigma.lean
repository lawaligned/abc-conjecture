module

public import Arithmetic.CoreLib.FintypeDecidableEqFintypeImpImpCoordIdx
import Arithmetic.CoreLib.NSExistsIsRenaming.FinsetImpFin
import Arithmetic.CoreLib.NSExistsIsRenaming.FactorialPowDivisors

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace CoreLib
open MetricCone Convexity NSExistsIsRenaming
set_option warn.classDefReducibility false
universe u

section Sec18
variable (P : CoordIdxImpCoordIdx) {f : ImpImpImpStructure CoordIdx} (hf : FintypeDecidableEqFintype VarPath.IsTame P.J f) {ρ κ : Type} [Fintype ρ] [DecidableEq ρ]
  [Fintype κ] {v : Matrix ρ κ ℤ} (fn94 : ExistsEqOne v) (β : κ → ℝ)
include hf fn94

private theorem aux179 {I I' : Finset CoordIdx} (hd : Disjoint I I') {a b : κ → VarPath CoordIdx}
    (ha : ∀ i, (a i).Tame I) (hb : ∀ i, (b i).Tame I') :
    |f ⟨v, fun i => (a i).add (b i), β⟩ - f ⟨v, a, β⟩| ≤ ∑ i, (b i).norm := by
  have plus : ∀ i, (a i).IsTame := fun i => ⟨I, ha i⟩
  have h6 : ∀ i, ((a i).add (b i)).IsTame := fun i => ⟨_, (ha i).add (hb i) hd⟩
  have dist_eq : ∀ i, dist (P.F (a i)) (P.F ((a i).add (b i))) = (b i).norm := fun i => by
    rw [P.add I I' _ _ (ha i) (hb i) hd, dist_eq_nrm2, (P.rep.average_eq2 plusImp_isTame_varPath_imp P.model ⟨I', hb i⟩).2]
  refine abs_sub_le_iff.2 ⟨?_, ?_⟩
  · refine (hf.le245 plusImp_isTame_varPath_imp P.model ⟨v, fun i => (a i).add (b i), β⟩ a ⟨h6, fn94⟩ plus).trans
      (Finset.sum_le_sum fun i _ => ?_)
    rw [← dist_eq, dist_comm]
    exact P.rep.paired_le2 plusImp_isTame_varPath_imp P.model (h6 i) (plus i)
  · refine (hf.le245 plusImp_isTame_varPath_imp P.model ⟨v, a, β⟩ _ ⟨plus, fn94⟩ h6).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [← dist_eq]
    exact P.rep.paired_le2 plusImp_isTame_varPath_imp P.model (plus i) (h6 i)

private theorem aux287 {m : ℕ} {I : Fin m → Finset CoordIdx} {A A' : Type} [DecidableEq A] [DecidableEq A']
    (𝓕 : FinsetImpFin I A) (𝓖 : FinsetImpFin I A') {t : Finset A} (ht : t ⊆ 𝓕.s) {e : A → A'} (inj : Function.Injective e)
    (mem : t.image e ⊆ 𝓖.s) (hj : ∀ a ∈ t, 𝓖.j (e a) = 𝓕.j a) (hw : ∀ a ∈ t, 𝓖.w (e a) = 𝓕.w a)
    {x : κ → Fin m → VarPath CoordIdx} (hx : ∀ i j, (x i j).Tame (I j))
    (total : ∀ i, (𝓕.eqEq17 𝓕.s (x i)).norm = (𝓖.eqEq17 𝓖.s (x i)).norm) :
    |f ⟨v, fun i => 𝓕.eqEq17 𝓕.s (x i), β⟩ - f ⟨v, fun i => 𝓖.eqEq17 𝓖.s (x i), β⟩| ≤
      2 * ∑ i, (𝓕.eqEq17 (𝓕.s \ t) (x i)).norm := by
  obtain ⟨g, eq_gt_eq_gt2, hg⟩ := 𝓕.eq428 𝓖 ht inj mem hj hw
  have on := fun i => 𝓕.eqEq_tame (hx i) ht
  have field137 := fun i => 𝓖.eqEq_tame (hx i) mem
  have off := fun i => 𝓕.eqEq_tame (hx i) (Finset.sdiff_subset (t := t))
  have x2 := fun i => 𝓖.eqEq_tame (hx i) (Finset.sdiff_subset (t := t.image e))
  have matched : f ⟨v, fun i => 𝓖.eqEq17 (t.image e) (x i), β⟩ = f ⟨v, fun i => 𝓕.eqEq17 t (x i), β⟩ := by
    simpa only [ImpImp4.eqGtDefDefRescaleImpImp, fun i => hg (x i) (hx i)] using
      hf.field133.move ⟨v, fun i => 𝓕.eqEq17 t (x i), β⟩ g ⟨fun i => ⟨_, on i⟩, fn94⟩ eq_gt_eq_gt2
  have Pred41 : ∀ i, (𝓖.eqEq17 (𝓖.s \ t.image e) (x i)).norm = (𝓕.eqEq17 (𝓕.s \ t) (x i)).norm := fun i => by
    have sq := congrArg (· ^ 2) (total i)
    simp only [𝓕.eqEq_eq_eqEq_add_eqEq ht, 𝓖.eqEq_eq_eqEq_add_eqEq mem] at sq
    rw [VarPath.add_norm_pow_eq (on i) (off i) (𝓕.disjoint_biUnion ht),
      VarPath.add_norm_pow_eq (field137 i) (x2 i) (𝓖.disjoint_biUnion mem), ← hg (x i) (hx i),
      VarPath.IsTame.move_norm_eq_norm ⟨_, on i⟩ eq_gt_eq_gt2, add_right_inj] at sq
    exact (sq_eq_sq₀ (VarPath.zero_le_norm _) (VarPath.zero_le_norm _)).1 sq.symm
  have left := aux179 P hf fn94 β (𝓕.disjoint_biUnion ht) on off
  have right := aux179 P hf fn94 β (𝓖.disjoint_biUnion mem) field137 x2
  simp only [← 𝓕.eqEq_eq_eqEq_add_eqEq ht, ← 𝓖.eqEq_eq_eqEq_add_eqEq mem, matched, Pred41] at left right
  rw [abs_sub_comm] at right
  linarith [abs_sub_le (f ⟨v, fun i => 𝓕.eqEq17 𝓕.s (x i), β⟩) (f ⟨v, fun i => 𝓕.eqEq17 t (x i), β⟩)
    (f ⟨v, fun i => 𝓖.eqEq17 𝓖.s (x i), β⟩)]

omit hf fn94 in
private theorem power2_eqEq_power2_sigma {m : ℕ} {W : FinsetImpPos} (c : FinImpFinset m) {δ : ℝ} (hδ : 0 ≤ δ) {T : Fin m → Finset ℕ}
    (hT : ∀ j, ∑ n ∈ W.s \ T j, W.w n ^ 2 ≤ δ ^ 2) {x : Fin m → VarPath CoordIdx} (hx : ∀ j, (x j).Tame (c.I j)) :
    ((power2 W c).eqEq17 ((power2 W c).s \ Finset.univ.sigma fun j => Finset.univ ×ˢ T j) x).norm ≤
      δ * √(∑ j, (x j).norm ^ 2) := by
  have Pred41 : ((power2 W c).s \ Finset.univ.sigma fun j => Finset.univ ×ˢ T j) =
      Finset.univ.sigma fun j => Finset.univ ×ˢ (W.s \ T j) := by
    ext a
    simp [power2]
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [(power2 W c).eqEq_norm_pow_eq hx Finset.sdiff_subset, Pred41, mul_pow,
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _), Finset.mul_sum, Finset.sum_sigma]
  refine Finset.sum_le_sum fun j _ => ?_
  have pos : (0 : ℝ) < c.q j := Nat.cast_pos.2 (c.pos j)
  simp only [power2, Finset.sum_product, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_pow,
    div_pow, Real.sq_sqrt pos.le, ← Finset.sum_mul]
  calc _ = (∑ n ∈ W.s \ T j, W.w n ^ 2) * (x j).norm ^ 2 := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_right (hT j) (sq_nonneg _)

private theorem aux236 {m : ℕ} {W : FinsetImpPos} (c : FinImpFinset m) {δ : ℝ} (hδ : 0 ≤ δ)
    (hW : ∀ j, ∃ T e, SubSubsetMem W (c.q j) (δ ^ 2) T e) {x : κ → Fin m → VarPath CoordIdx}
    (hx : ∀ i j, (x i j).Tame (c.I j)) :
    |f ⟨v, fun i => W.eqEq17 (c.pow (x i)), β⟩ - f ⟨v, fun i => W.eqEq17 (VarPath.foldrAddTrivObj (List.ofFn (x i))), β⟩| ≤
      δ * (2 * ∑ i, √(∑ j, (x i j).norm ^ 2)) := by
  classical
  choose T e h using hW
  have mem : ∀ {a : Σ j, Fin (c.q j) × ℕ}, a ∈ (Finset.univ.sigma fun j => Finset.univ ×ˢ T j) → a.2.2 ∈ T a.1 :=
    fun ha => (Finset.mem_product.1 (Finset.mem_sigma.1 ha).2).2
  have bound := aux287 P hf fn94 β (power2 W c) (eqEq8 W c) (t := Finset.univ.sigma fun j => Finset.univ ×ˢ T j)
    (Finset.sigma_mono Finset.Subset.rfl fun j => Finset.product_subset_product_right (h j).sub)
    (e := fun a => (a.1, e a.1 a.2)) ?_ ?_ (fun _ _ => rfl) (fun a ha => (h a.1).weight _ _ (mem ha)) hx fun i => ?_
  · simp only [eqEq_pow_eq_power2 W c (hx _), eqEq_foldrAdd_ofFn_eq W c (hx _)]
    refine bound.trans ?_
    rw [mul_left_comm, Finset.mul_sum Finset.univ _ δ]
    gcongr with i
    exact power2_eqEq_power2_sigma c hδ (fun j => (h j).Pred41) (hx i)
  · rintro ⟨j, a⟩ ⟨j', a'⟩ eq
    obtain ⟨rfl, eq⟩ := Prod.mk.inj eq
    exact congrArg (Sigma.mk j) ((h j).inj eq)
  · exact Finset.image_subset_iff.2 fun a ha => Finset.mem_product.2 ⟨Finset.mem_univ _, (h a.1).mem _ _ (mem ha)⟩
  · rw [← eqEq_pow_eq_power2 W c (hx i), ← eqEq_foldrAdd_ofFn_eq W c (hx i), W.eqEq_norm_eq_norm (c.pow_isTame_and_foldrAdd (hx i)).1,
      W.eqEq_norm_eq_norm (c.pow_isTame_and_foldrAdd (hx i)).2, c.pow_norm_eq_foldrAdd (hx i)]
end Sec18

private theorem finImp13 (P : CoordIdxImpCoordIdx) {f f' : ImpImpImpStructure CoordIdx} (hf : FintypeDecidableEqFintype VarPath.IsTame P.J f) {l : Filter ℕ} [l.NeBot]
    (hl : l ≤ atTop) (lim : ∀ {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] (s : ImpImp4 CoordIdx ρ κ),
      s.AndAnd VarPath.IsTame → Tendsto (fun i => f (s.eqGtDefDefRescaleImpImp (fn212 i).eqEq17)) l (𝓝 (f' s))) : FinImpFintypeDecidableEq f' := by
  intro m c ρ κ _ _ _ v x β fn94 hx
  have diff := ((lim ⟨v, fun i => c.pow (x i), β⟩ ⟨fun i => (c.pow_isTame_and_foldrAdd (hx i)).1, fn94⟩).sub
    (lim ⟨v, fun i => VarPath.foldrAddTrivObj (List.ofFn (x i)), β⟩ ⟨fun i => (c.pow_isTame_and_foldrAdd (hx i)).2, fn94⟩)).abs
  have small : ∀ δ : ℝ, 0 < δ → _ ≤ δ * (2 * ∑ i, √(∑ j, (x i j).norm ^ 2)) := fun δ hδ =>
    le_of_tendsto diff <| ((eventually_all.2 fun j => subSubset (c.pos j) (pow_pos hδ 2)).filter_mono hl).mono
      fun _ h => aux236 P hf fn94 β c hδ.le h hx
  have h6 : Tendsto (fun δ : ℝ => δ * (2 * ∑ i, √(∑ j, (x i j).norm ^ 2))) (𝓝[>] 0) (𝓝 0) := by
    simpa only [zero_mul, id] using (tendsto_id.mono_left nhdsWithin_le_nhds).mul_const (a := (0 : ℝ)) _
  exact sub_eq_zero.1 (abs_nonpos_iff.1 (ge_of_tendsto h6 (eventually_mem_nhdsWithin.mono small)))

theorem finImp_of_exists : ∃ W : ℕ → FinsetImpPos, FinsetImpPos.Zero6 W ∧ ∀ (P : CoordIdxImpCoordIdx) (𝒰 : Ultrafilter ℕ) J Δ,
    (𝒰 : Filter ℕ) ≤ atTop → P.FintypeDecidableEqFintypeImpImpCoordIdx W 𝒰 J Δ → FinImpFintypeDecidableEq J ∧ ∀ ℓ, ℓ.Prime → FinImpFintypeDecidableEq (Δ ℓ) :=
  ⟨fn212, zero9, fun P _ _ _ h𝒰 lim => ⟨finImp13 P P.model.mul_one_mul h𝒰 fun s hs => (lim s hs).1,
    fun ℓ hℓ => finImp13 P (P.model.fintypeDecidable47 hℓ) h𝒰 fun s hs => (lim s hs).2 ℓ hℓ⟩⟩

end CoreLib
