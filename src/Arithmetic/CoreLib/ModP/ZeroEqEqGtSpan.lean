module

public import Arithmetic.CoreLib.ModP.UnitExistsLeEqField

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace CoreLib.ModP.NSDependsOnRV
open MetricCone Convexity FinSystem Submodule

section Sec27
variable {K : Type} [Field K] {N : FinSystem.{0} K} {ι κ : Type} [Fintype ι] [Fintype κ]

theorem iSup_eq_gt_eq (c : ι → Prop) [DecidablePred c] (t : Matrix κ ι K) (x y : ι → N.F) (α : ι → ℝ) :
    iSupAlongEqGtStep t (fun i => if c i then x i else y i) α =
      iSupAlongEqGtStep (fun k i => if c i then t k i else 0) x α ⊔ iSupAlongEqGtStep (fun k i => if c i then 0 else t k i) y α := by
  have zero : ∀ U : N.Sub Unit, LatticeSystem.Sub.along (fun _ : κ => (0 : K)) U = ⊥ := fun U => LatticeSystem.Sub.map_zero_matrix_eq U
  simp only [iSupAlongEqGtStep, ← iSup_sup_eq]
  refine iSup_congr fun i => ?_
  by_cases hc : c i <;> simp [hc, zero]

theorem dimOf_iSup_eq_gt_eq_dimOf_iSup (ψ : N.toLatticeSystem.Hom N.toLatticeSystem)
    (hψ : ∀ (ι : Type) [Fintype ι] (S : N.Sub ι), dimOf (M := N) (ψ.app ι S) = dimOf S) {a b : N.F} (o : RFiltration.Opposite a b)
    (ha : fn101 ψ (hψ Unit) a = a) {x y x' y' : ι → N.F} (hx : ∀ i, fn101 ψ (hψ Unit) (x i) = x' i)
    (hy : ∀ i, fn101 ψ (hψ Unit) (y i) = y' i) (k : ∀ i, RFiltration.Pred64 a b (x i) ∧ RFiltration.Pred64 a b (y i))
    (k' : ∀ i, RFiltration.Pred64 a b (x' i) ∧ RFiltration.Pred64 a b (y' i)) (c : ι → Prop) [DecidablePred c] (t : Matrix κ ι K)
    (α : ι → ℝ) : dimOf (iSupAlongEqGtStep t (fun i => if c i then x' i else y' i ⊞₂ b) α) =
      dimOf (iSupAlongEqGtStep t (fun i => if c i then x i else y i ⊞₂ b) α) := by
  have o' : RFiltration.Opposite a (fn101 ψ (hψ Unit) b) := by simpa only [ha] using (opposite_iff_opposite ψ (hψ Unit)).2 o
  have one3 : ∀ {z}, RFiltration.Pred64 a b z → RFiltration.Pred64 a (fn101 ψ (hψ Unit) b) (fn101 ψ (hψ Unit) z) := fun hz => by
    simpa only [ha] using FinSystem.pred82 ψ (hψ Unit) o hz
  rw [← hψ κ (iSupAlongEqGtStep t (fun i => if c i then x i else y i ⊞₂ b) α), app_iSup_eq_iSup ψ (hψ Unit)]
  simp only [apply_ite (fn101 ψ (hψ Unit)), FinSystem.eq551, hx, hy, iSup_eq_gt_eq]
  exact dimOf_eq_iSup_along_eq_step o o' x' y' (fun i => ⟨(k' i).1, hx i ▸ one3 (k i).1⟩) (fun i => ⟨(k' i).2, hy i ▸ one3 (k i).2⟩)
    _ _ α α
end Sec27

variable {p : ℕ} [Fact p.Prime] {W : ModPSystem p} {j : ℕ}

theorem within2 {R : Type} [CommRing R] {g : carrierEqAbsAtTopSingle R} {d d' : ℕ} (h : carrierEqAbsAtTopSingle.Within g d) (hd : d ≤ d') : carrierEqAbsAtTopSingle.Within g d' := by
  refine ⟨fun i hi => h.1 i (hd.trans hi), fun i hi => ?_⟩
  rcases lt_or_ge i d with hlt | h6
  · exact (h.2 i hlt).trans (Finset.range_mono hd)
  · rw [h.1 i h6]
    exact Finsupp.support_single_subset.trans (by simpa using hi)
theorem firstCoords_map_one_toLinearMap {g : carrierEqAbsAtTopSingle (ZMod p)} {d : ℕ} (h : carrierEqAbsAtTopSingle.Within g d) : (firstCoords p d).map g.1.toLinearMap ≤ firstCoords p d := by
  nth_rw 1 [firstCoords]
  rw [Finsupp.supported_eq_span_single, map_span_le]
  rintro _ ⟨i, hi, rfl⟩
  exact mem_firstCoords_iff_support.2 (h.2 i (by simpa using hi))
theorem firstCoords_map_one_toLinearMap_eq_firstCoords {g : carrierEqAbsAtTopSingle (ZMod p)} {d : ℕ} (h : carrierEqAbsAtTopSingle.Within g d) (h' : carrierEqAbsAtTopSingle.Within g⁻¹ d) :
    (firstCoords p d).map g.1.toLinearMap = firstCoords p d :=
  le_antisymm (firstCoords_map_one_toLinearMap h) fun v fn94 => ⟨_, firstCoords_map_one_toLinearMap h' (mem_map_of_mem fn94), g.1.apply_symm_apply v⟩

theorem eq93 (d d' : Vec p) :
    span (ZMod p) {d + d'} ⊔ span (ZMod p) {d'} = span (ZMod p) {d} ⊔ span (ZMod p) {d'} := by
  have right : ∀ v : Vec p, d' ∈ span (ZMod p) {v} ⊔ span (ZMod p) {d'} := fun _ =>
    mem_sup_right (mem_span_singleton_self _)
  have left : ∀ v : Vec p, v ∈ span (ZMod p) {v} ⊔ span (ZMod p) {d'} := fun _ =>
    mem_sup_left (mem_span_singleton_self _)
  refine le_antisymm (sup_le ?_ le_sup_right) (sup_le ?_ le_sup_right) <;> rw [span_singleton_le_iff_mem]
  · exact add_mem (left d) (right d)
  · simpa using sub_mem (left (d + d')) (right (d + d'))

def Tag.aux36 (d₀ : ℕ) : Tag p → Submodule (ZMod p) (Vec p)
  | .inl d => span (ZMod p) {d}
  | .inr φ => LinearMap.ker φ.1 ⊓ firstCoords p d₀
def Tag.Pred2 (d₀ : ℕ) : Tag p → Prop
  | .inl d => d ∈ firstCoords p d₀
  | .inr φ => ∀ i, d₀ ≤ i → φ.1 (Finsupp.single i 1) = 0
theorem Tag.pred45 : ∀ τ : Tag p, ∀ᶠ d₀ in atTop, τ.Pred2 d₀
  | .inl d => mem_firstCoords d
  | .inr φ => eventually_forall_ge_atTop.2 φ.2.2
theorem Tag.Pred2.le245 {d₀ : ℕ} : ∀ {τ : Tag p}, τ.Pred2 d₀ → τ.aux36 d₀ ≤ firstCoords p d₀
  | .inl _, h => (span_singleton_le_iff_mem _ _).2 h
  | .inr _, _ => inf_le_right
theorem Tag.move_aux_eq_aux {d₀ : ℕ} {g : GLfin p} (hg : (firstCoords p d₀).map g.1.toLinearMap = firstCoords p d₀) :
    ∀ τ : Tag p, (τ.move g).aux36 d₀ = (τ.aux36 d₀).map g.1.toLinearMap
  | .inl d => by simp [Tag.move, Tag.aux36, map_span]
  | .inr φ => by
    rw [Tag.move, Tag.aux36, Tag.aux36, map_inf _ g.1.injective, hg, LinearMap.ker_comp, map_equiv_eq_comap_symm]

variable {G : OmegaImpZMod W j} (T : FinSystemZeroFbar (theoremUnitEq W j) (one8 G)) [W.IsDense] {D : ImpGeZeroImpOmega W} {η l : ℝ} (h : Struct39 p η l)
  (hG : And3 D η l j G)
include h hG

theorem unit_finOption_eq_and {d₀ : ℕ} {g : fn85 p j} (hg : carrierEqAbsAtTopSingle.Within g d₀) {g' : Vec p ≃ₗ[ZMod p] Vec p}
    (lift : ∀ a, g' (mapRangePDigitZero a) = mapRangePDigitZero (g.1 a)) {finOptionFin arg68 : Submodule (ZMod p) (Vec p)} (hB : finOptionFin ≤ firstCoords p d₀)
    (hB' : arg68 ≤ firstCoords p d₀) (e : arg68 = finOptionFin.map g'.toLinearMap) :
    T.b.unit2 g (fn270 T finOptionFin) = fn270 T arg68 ∧ T.b.unit2 g (field40 T d₀ finOptionFin) = field40 T d₀ arg68 := by
  have move : ∀ d, d₀ ≤ d → (theoremUnitEq W j).unit2 g (one9 G finOptionFin d) = one9 G arg68 d := fun d hd => by
    rw [theoremUnit_unit_eq_evens]
    refine evens_smul_one_finOption h hG (hB.trans (firstCoords_le_firstCoords hd)) (within2 hg hd) fun a => ?_
    rw [← lift, e, mem_map_equiv, g'.symm_apply_apply]
  refine ⟨?_, by rw [field40, T.unit_eq_unit3, move d₀ le_rfl, field40]⟩
  rw [fn270, T.andImpUnit g _ (and_one_finOption h hG hB), fn270,
    T.low_eq_low2 (and_one_finOption h hG hB') ((eventually_ge_atTop d₀).mono fun d hd => (move d hd).symm)]

theorem elim_eq_gt_span {d₀ : ℕ} : ∀ {τ : Tag p}, τ.Pred2 d₀ →
    Sum.elim (fun d => fn270 T (span (ZMod p) {d})) (fun φ => T.eq53.unit2 (existsLeImp D η l G φ.1)) τ =
      if τ.isLeft then fn270 T (τ.aux36 d₀) else field40 T d₀ (τ.aux36 d₀) ⊞₂ oneVariableIsDense T D η l d₀
  | .inl _, _ => rfl
  | .inr φ, hφ => unit_existsLe_eq_field T h hG φ.2 hφ

theorem fintypeMatrix_eq_gt_eq : FintypeMatrixImpDimOfEq (Sum.elim (fun d => fn270 T (span (ZMod p) {d})) fun φ => T.eq53.unit2 (existsLeImp D η l G φ.1))
    (Tag.move (p := p)) := by
  intro g ι κ _ _ t a α
  let g₀ : carrierEqAbsAtTopSingle (ZMod p) := ⟨g.1, g.2⟩
  obtain ⟨d₀, ⟨in₁, in₂⟩, below⟩ := (((carrierEqAbsAtTopSingle.within g₀).and (carrierEqAbsAtTopSingle.within g₀⁻¹)).and
    (eventually_all.2 fun i => (Tag.pred45 (a i)).and (Tag.pred45 (Tag.move g (a i))))).exists
  obtain ⟨inclOf, -, h6, lift⟩ := eq_and_within (p := p) (n := j)
  obtain ⟨g₁, e, hg₁⟩ := lift g₀ d₀ in₁
  have eqGtAddOne2 : ∀ v, g.1 (mapRangePDigitZero v) = mapRangePDigitZero (g₁.1 v) := fun v => by rw [← h6, e]
  have mapA : (firstCoords p d₀).map g.1.toLinearMap = firstCoords p d₀ := firstCoords_map_one_toLinearMap_eq_firstCoords in₁ in₂
  have move := fun i => unit_finOption_eq_and T h hG hg₁ eqGtAddOne2 (below i).1.le245 (below i).2.le245 (Tag.move_aux_eq_aux mapA (a i))
  have left : ∀ τ : Tag p, (τ.move g).isLeft = τ.isLeft := by rintro (_ | _) <;> rfl
  simp only [fun i => elim_eq_gt_span T h hG (below i).1, fun i => elim_eq_gt_span T h hG (below i).2, left]
  exact dimOf_iSup_eq_gt_eq_dimOf_iSup (T.b.hom g₁) (T.b.dimOf g₁) (opposite_field_firstCoords_oneVariable T h hG d₀)
    (unit_finOption_eq_and T h hG hg₁ eqGtAddOne2 le_rfl le_rfl mapA.symm).2 (fun i => (move i).1) (fun i => (move i).2)
    (fun i => ⟨pred_field_firstCoords_oneVariable T h hG (below i).1.le245, pred_field_firstCoords_oneVariable_field T h hG (below i).1.le245⟩)
    (fun i => ⟨pred_field_firstCoords_oneVariable T h hG (below i).2.le245, pred_field_firstCoords_oneVariable_field T h hG (below i).2.le245⟩) _ t α

theorem opposite_span {d : Vec p} {φ : Covec p} (hφ : IsFinCovec p φ) (hd : φ d ≠ 0) :
    RFiltration.Opposite (fn270 T (span (ZMod p) {d})) (T.eq53.unit2 (existsLeImp D η l G φ)) := by
  obtain ⟨d₀, h₁, h₂⟩ := ((mem_firstCoords d).and (eventually_forall_ge_atTop.2 hφ.2)).exists
  have hB := (span_singleton_le_iff_mem _ _).2 h₁
  rw [unit_existsLe_eq_field T h hG hφ h₂]
  refine opposite_finOption_field_oneVariable T h hG hB inf_le_right ?_ (finOption_ker_firstCoords_eq hB (mem_span_singleton_self d) hd)
  refine ((disjoint_span_singleton' (by rintro rfl; simp at hd)).2 fun hm => hd ?_).symm.eq_bot
  exact (mem_inf.1 hm).1

theorem zeroEq_eq_gt_span : ZeroEqZeroInvElim (fun d => fn270 T (span (ZMod p) {d})) fun φ => T.eq53.unit2 (existsLeImp D η l G φ) := by
  have e₀ := isFinCovec_coordFn (p := p) 0
  have e₁ := isFinCovec_coordFn (p := p) 1
  have s₀ : ∀ i, 2 ≤ i → coordFn p 0 (Finsupp.single i 1) = 0 := fun i hi => Finsupp.single_eq_of_ne (by omega)
  have s₁ : ∀ i, 2 ≤ i → coordFn p 1 (Finsupp.single i 1) = 0 := fun i hi => Finsupp.single_eq_of_ne (by omega)
  have m₀ : e p 0 ∈ firstCoords p 2 := mem_firstCoords2 (by omega)
  have m₁ : e p 1 ∈ firstCoords p 2 := mem_firstCoords2 (by omega)
  have line : ∀ {v}, v ∈ firstCoords p 2 → span (ZMod p) {v} ≤ firstCoords p 2 := (span_singleton_le_iff_mem _ _).2
  have h6 : ∀ {v : Vec p}, coordFn p 0 v ≠ 0 → span (ZMod p) {v} ⊓ span (ZMod p) {e p 1} = ⊥ := fun {v} fn94 => by
    refine ((disjoint_span_singleton' (by rintro rfl; simp at fn94)).2 fun hm => fn94 ?_).symm.eq_bot
    obtain ⟨c, rfl⟩ := mem_span_singleton.1 hm
    simp [coordFn, e]
  have x2 := h6 (v := e p 0) (by simp [coordFn, e])
  have sup : ∀ {φ : Covec p}, φ (e p 0) ≠ 0 →
      LinearMap.ker φ ⊓ firstCoords p 2 ⊔ LinearMap.ker (coordFn p 1) ⊓ firstCoords p 2 = firstCoords p 2 := fun hφ => by
    rw [sup_comm]
    exact finOption_ker_firstCoords_eq inf_le_right (v := e p 0) ⟨by simp [coordFn, e], m₀⟩ hφ
  have x3 := sup (φ := coordFn p 0) (by simp [coordFn, e])
  have inner_ZeroOneEqZero := inner__finOption_eq_zero T h hG (line m₀) (line m₁) x2
  refine ⟨by simpa using bot_eq_zero4 T h hG, fintypeMatrix_eq_gt_eq T h hG, fun c d hc => ?_, fun c φ hc hφ => ?_,
    finOption_average_eq_zero T h hG (line m₀), opposite_span T h hG e₀ (by simp [coordFn, e]), inner_ZeroOneEqZero, le_antisymm ?_ ?_, ?_, ?_, ?_⟩
  · rw [span_singleton_smul_eq hc.isUnit]
  · obtain ⟨d₀, hd⟩ := (eventually_forall_ge_atTop.2 hφ.2).exists
    rw [unit_existsLe_eq_field T h hG hφ hd, unit_existsLe_eq_field T h hG ((isFinCovec_smul_iff_isFinCovec2 hc).2 hφ) (d₀ := d₀) fun i hi => by
      rw [LinearMap.smul_apply, show φ (Finsupp.single i 1) = 0 from hd i hi, _root_.smul_zero],
      LinearMap.ker_smul _ _ hc]
  · simpa only [inner_ZeroOneEqZero, zero_add] using
      (opposite_span T h hG e₁ (d := e p 1) (by simp [coordFn, e])).inner__inner__le (fn270 T (span (ZMod p) {e p 0}))
  · rw [unit_existsLe_eq_field T h hG e₁ s₁]
    exact zero_le_inner__finOption T h hG ((span_singleton_le_iff_mem _ _).2 ⟨by simp [coordFn, e], m₀⟩) inf_le_right
  · rw [unit_existsLe_eq_field T h hG e₀ s₀, unit_existsLe_eq_field T h hG e₁ s₁]
    exact inner__field_finOption_oneVariable T h hG inf_le_right inf_le_right x3
  · rw [finOption_eq_finOption T h hG (line (add_mem m₀ m₁)) (line m₁) (h6 (by simp [coordFn, e])),
      finOption_eq_finOption T h hG (line m₀) (line m₁) x2, eq93]
  · rw [unit_existsLe_eq_field T h hG e₀ s₀, unit_existsLe_eq_field T h hG e₁ s₁, unit_existsLe_eq_field T h hG isFinCovec_coordFn_zero_add_coordFn_one (d₀ := 2) fun i hi => by
      rw [LinearMap.add_apply, s₀ i hi, s₁ i hi, add_zero], field_finOption_oneVariable_field T h hG inf_le_right inf_le_right,
      field_finOption_oneVariable_field T h hG inf_le_right inf_le_right, x3, sup (by simp [coordFn, e])]
    congr 5
    ext v
    simp only [mem_inf, LinearMap.mem_ker, LinearMap.add_apply]
    constructor <;> rintro ⟨⟨h₁, h₂⟩, h₃, -⟩ <;> simp_all

end CoreLib.ModP.NSDependsOnRV
