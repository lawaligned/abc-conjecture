module

public import Arithmetic.CoreLib.ModP.NeImpOpposite
public import Arithmetic.CoreLib.ModP.DimOfEqAuxApp
public import Arithmetic.CoreLib.ModP.RealIcoEqStep

@[expose] public section

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace CoreLib.ModP.NSPred6
open MetricCone ProjLine LatticeSystem FinSystem
variable {K : Type} [Field K] {M : FinSystem.{0} K}

theorem dimOf_eq_dimOf_mul {𝒰 𝒰' : Set (M.Sub Unit)} (h : Indep 𝒰 𝒰') {S T : M.Sub Unit} (hS : S ∈ 𝒰) (hT : T ∈ 𝒰') :
    dimOf (S ⊓ T) = dimOf S * dimOf T := by
  have inj : ∀ x, actOn M.W (selMat K fun _ : Unit × Unit => ()) x = 0 → x = 0 := fun x hx =>
    funext fun _ => congrFun ((actOn_selMat_eq_comp _ x).symm.trans hx) ((), ())
  rw [← h S T (.gen hS) (.gen hT), ← dimOf_map_eq_dimOf _ inj]
  refine congrArg _ (Sub.ext fun x => Sub.mem_map_selMat_one.trans (Iff.trans ⟨?_, fun hx => ?_⟩ mem_one_iff_eq_gt_mem_one2.symm))
  · rintro ⟨y, hy, rfl⟩
    exact ⟨fun _ => hy.1, fun _ => hy.2⟩
  · exact ⟨fun _ => x ((), ()), ⟨hx.1 (), hx.2 ()⟩, rfl⟩

theorem integralIn_indic_one (U : M.Sub Unit) : IntegralIn (RFiltration.indic U : M.F) 1 := by
  refine ⟨fun a => ?_, RFiltration.indic_step_eq_top U (by norm_num), RFiltration.indic_step_eq_bot U (by norm_num)⟩
  have h₀ : ((⌈a⌉ : ℤ) : ℝ) ≤ 0 ↔ a ≤ 0 := by rw [← Int.ceil_nonpos (a := a)]; norm_cast
  have h₁ : ((⌈a⌉ : ℤ) : ℝ) ≤ 1 ↔ a ≤ 1 := by rw [← Int.cast_one, Int.cast_le, Int.ceil_le]
  simp only [RFiltration.indic_step_eq_le, h₀, h₁]

theorem actOn_binaryMonomials_pointOf_actOn (v : OnePoint K) : ∃ c : K, c ≠ 0 ∧ ∀ y : Fin 2 → M.W,
    actOn M.W (binaryMonomials (pointOf v) 2) (actOn M.W (linFactorZeroPow (ptMatrix v) 2) y) = fun _ => c • y 0 := by
  refine ⟨v.elim (-1) fun _ => 1, by cases v <;> simp, fun y => funext fun _ => ?_⟩
  rw [actOn_eq_actOn_mul, binaryMonomials_mul_linFactor_eq]
  cases v <;> simp [actOn_eq_sum_smul, binaryMonomials, ptMatrix, pointOf]

theorem le_boxProd_fin_eq {X : M.Sub (Fin 2)} {U : M.Sub Unit} {v : OnePoint K} (h : X.map (binaryMonomials (pointOf v) 2) ≤ U) :
    X ≤ (boxProd fun j : Fin 2 => (RFiltration.indic U).step ((1 : ℕ) - j)).map (linFactorZeroPow (ptMatrix v) 2) := by
  intro x hx
  obtain ⟨c, hc, ev⟩ := actOn_binaryMonomials_pointOf_actOn (M := M) v
  have unit := (linFactor_det_ne_zero (g := ptMatrix v) (by simp [ptMatrix_det_eq_one]) 2).isUnit
  have e : actOn M.W (linFactorZeroPow (ptMatrix v) 2) (actOn M.W (linFactorZeroPow (ptMatrix v) 2)⁻¹ x) = x := by
    rw [actOn_eq_actOn_mul, Matrix.mul_nonsing_inv _ unit, actOn_one_matrix_eq2]
  refine ⟨_, (mem_boxProd_one_iff_eq_gt_mem _ _).2 (Fin.forall_fin_two.2 ⟨?_, ?_⟩), e⟩
  · have := U.1.smul_mem c⁻¹ (h ⟨x, hx, rfl⟩)
    rw [← e, ev] at this
    simpa [RFiltration.indic_step_one_eq, Pi.smul_def, hc] using this
  · simp [RFiltration.indic_step_eq_top]

variable (p : ℕ) [Fact p.Prime] [CharP K p] [Infinite K] [PerfectRing K p]

theorem map_binaryMonomials_pointOf_le (N : Finset (OnePoint K)) (Λ : OnePoint K → M.Sub Unit) {X : M.Sub (Fin 2)}
    (h : ∀ v ∈ N, X.map (binaryMonomials (pointOf v) 2) ≤ Λ v) (s : OnePoint K) :
    X.map (binaryMonomials (pointOf s) 2) ≤ (frobLimit p N (fun v => RFiltration.indic (Λ v)) s).step (N.card - 1) := by
  set D := eqPtMatrixSymm N (fun v => RFiltration.indic (Λ v)) 1
  have idx : D.fn248 (N.card - 1) = 2 := by
    have : D.eq_add = N.card := by simp [D, Data2.eq_add, eqPtMatrixSymm]
    rw [Data2.fn248, this, Int.ceil_sub_one, Int.ceil_natCast]
    omega
  rw [frobLimit_eq_eqPt p N _ s fun v _ => integralIn_indic_one (Λ v), eqPtPointOfDef, Data2.step_eq_theoremPred, idx, D.theoremPred_eq_add_map 2 (ne_zero34 s)]
  refine Sub.map_le_map2 _ (le_trans (le_iInf fun v => ?_) (D.le_add16 le_rfl))
  simpa only [D, eqPtMatrixSymm, (integralIn_indic_one _).fn54] using le_boxProd_fin_eq (h _ (N.equivFin.symm v).2)

omit [Infinite K] [PerfectRing K p] [CharP K p] [Fact p.Prime]

def flatEqTov747052 (M : FinSystem.{0} K) : (aux38 M).Sub (Fin 2) :=
  (flat (M := M.toLatticeSystem)).symm (Sub.along (fun q : Fin 2 × Fin 2 => if q.1 = q.2 then 1 else 0) ⊤)

def fn215 (M : FinSystem.{0} K) (s : OnePoint K) : (aux38 M).Sub Unit := (flatEqTov747052 M).map (binaryMonomials (pointOf s) 2)

def fn118 (s : OnePoint K) : Fin 2 → K := ![(pointOf s).2, (pointOf s).1]

theorem mem_one_iff_exists {s : OnePoint K} {x : Unit → Fin 2 → M.W} :
    x ∈ (fn215 M s).1 ↔ ∃ w : M.W, x = fun _ k => fn118 s k • w := by
  have ev : ∀ (y : Fin 2 → Fin 2 → M.W) (w : M.W), ((fun q : Fin 2 × Fin 2 => y q.1 q.2) =
      fun q => (if q.1 = q.2 then (1 : K) else 0) • w) →
      actOn (Fin 2 → M.W) (binaryMonomials (pointOf s) 2) y = fun _ k => fn118 s k • w := fun y w e => by
    funext _ k
    have := fun i => congrFun e (i, k)
    fin_cases k <;> simp_all [actOn_eq_sum_smul, binaryMonomials, fn118]
  constructor
  · rintro ⟨y, hy, rfl⟩
    obtain ⟨w, -, e⟩ := Sub.mem_along_one_iff_exists_eq.1 (mem_symm_power2_sub.1 hy)
    exact ⟨w, ev y w e⟩
  · rintro ⟨w, rfl⟩
    exact ⟨fun i k => (if i = k then (1 : K) else 0) • w, mem_symm_power2_sub.2 (Sub.mem_along_one_iff_exists_eq.2 ⟨w, trivial, rfl⟩),
      ev _ w rfl⟩

theorem zero_mul_one_sub_one_mul_zero {s s' : OnePoint K} (h : s ≠ s') : fn118 s 0 * fn118 s' 1 - fn118 s 1 * fn118 s' 0 ≠ 0 := by
  cases s <;> cases s' <;> simp_all [fn118, pointOf, sub_eq_zero, eq_comm]

theorem eq_bot8 {s s' : OnePoint K} (h : s ≠ s') : fn215 M s ⊓ fn215 M s' = ⊥ := bot_unique fun x hx => by
  obtain ⟨w, rfl⟩ := mem_one_iff_exists.1 hx.1
  obtain ⟨w', e⟩ := mem_one_iff_exists.1 hx.2
  have : (fn118 s 0 * fn118 s' 1 - fn118 s 1 * fn118 s' 0) • w = 0 := by
    rw [sub_smul, mul_comm, mul_comm (fn118 s 1), mul_smul, mul_smul, congrFun₂ e () 0, congrFun₂ e () 1,
      smul_comm, sub_self]
  obtain rfl := (smul_eq_zero_iff_right (zero_mul_one_sub_one_mul_zero h)).1 this
  exact Sub.mem_bot_sub_one_iff_eq_zero.2 (funext fun _ => funext fun _ => smul_zero _)

theorem dimOf_eq_one_div (hM : M.totalOf = 1) (s : OnePoint K) : dimOf (fn215 M s) = 1 / 2 := by
  have e : flat (M := M.toLatticeSystem) (κ := Fin 2) (fn215 M s) = Sub.along (fun q => fn118 s q.2) ⊤ := Sub.ext fun x => by
    refine mem_flat_one_iff_elim.trans (mem_one_iff_exists.trans (Iff.trans ?_ Sub.mem_along_one_iff_exists_eq.symm))
    exact exists_congr fun w => ⟨fun h => ⟨trivial, funext fun q => congrFun₂ h q.1 q.2⟩, fun h => by rw [h.2]⟩
  refine (dimOf_eq_aux_eq (fn215 M s)).trans ?_
  rw [e, Sub.along, dimOf_map_eq_dimOf, ← FinSystem.totalOf, hM]
  intro x hx
  obtain ⟨k, hk⟩ : ∃ k, fn118 s k ≠ 0 := by cases s <;> simp [fn118, pointOf]
  exact funext fun _ => by simpa [actOn_eq_sum_smul, hk] using congrFun hx ((), k)

theorem aux_totalOf_eq_one (hM : M.totalOf = 1) : (aux38 M).totalOf = 1 := by
  rw [FinSystem.totalOf, ← (fn234 M).app_top_eq_top, dimOf_eq_aux_app, ← FinSystem.totalOf, hM]

theorem pred_compLeft_fin (f : Module.End K M.W) (s : OnePoint K) : (fn215 M s).Pred (f.compLeft (Fin 2)) := by
  intro x hx
  obtain ⟨w, rfl⟩ := mem_one_iff_exists.1 hx
  exact mem_one_iff_exists.2 ⟨f w, funext fun _ => funext fun k => f.map_smul _ _⟩
end CoreLib.ModP.NSPred6
