module

public import Arithmetic.CoreLib.ModP.AdmissibleWt
public import Arithmetic.CoreLib.RFiltration.IndicInvIciStep
public import Arithmetic.CoreLib.MeasurableIntIntegrable
import Arithmetic.CoreLib.FinSystem.DimOfEqAppEqApp
import Arithmetic.CoreLib.LatticeSystem.EqOneZeroTheoremCommRing

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
set_option linter.dupNamespace false
noncomputable section
namespace CoreLib.ModP
open MetricCone Convexity

section IsUniform
variable {Γ σ τ : Type} [Fintype Γ] [Fintype σ] [DecidableEq σ] {E : σ → Omega → Γ}

theorem IsUniform.one_one (hE : IsUniform fun ω α => E α ω) (α : σ) : IsUniform (E α) := (isUniform_eq_gt_iff.1 hE).1 α

theorem IsUniform.aux2 [AddCommGroup Γ] [Fintype τ] [DecidableEq τ] (hE : IsUniform fun ω α => E α ω) {i : τ → σ}
    (hi : Function.Injective i) : IsUniform fun ω t => E (i t) ω :=
  hE.comp (cardDiv2 (AddMonoidHom.pi fun t => Pi.evalAddMonoidHom (fun _ => Γ) (i t)) (hi.surjective_comp_right))

theorem IsUniform.indep_eq_gt (hE : IsUniform fun ω α => E α ω) {a : σ} {i : τ → σ} (hi : ∀ t, i t ≠ a) :
    Indep (E a) fun ω t => E (i t) ω :=
  have split : IsUniform (paired (E a) fun ω (j : {j // j ≠ a}) => E j ω) := hE.comp (cardDiv (Equiv.funSplitAt a Γ))
  (isUniform_paired_iff_isUniform.1 split).2.2.mono (fun _ _ e => e) fun _ _ e => funext fun t => congrFun e ⟨i t, hi t⟩

theorem zMod_isUniform_eq_gt (p : ℕ) [Fact p.Prime] (σ : Type) [Fintype σ] [DecidableEq σ] :
    ∃ E : σ → Omega → ZMod p, IsUniform fun ω α => E α ω :=
  ⟨_, isUniform_eq_gt_coordOf2 (Fact.out : p.Prime).two_le ((Fintype.equivFin σ).toEmbedding.trans Fin.valEmbedding)⟩

theorem IsUniform.permute_eq5 {E' : σ → Omega → Γ} (hE : IsUniform fun ω α => E α ω) (h6 : IsUniform fun ω α => E' α ω) :
    ∃ g : Ren, ∀ α, ModP.permute g (E α) = E' α :=
  (conj' hE.1 h6.1 fun c => (hE.2 c).trans (h6.2 c).symm).imp fun _ hg α =>
    funext fun ω => congrFun (congrFun hg ω) α
end IsUniform

theorem rep_eq_gt_sum_mem_bigSum {L : Type} [ValLattice L] {Ω : Type} [MeasurableSpace Ω] {ν : Measure Ω} {Φ : RFiltration.Flat L ν}
    {σ : Type} (s : Finset σ) {X : σ → Ω → ℝ} {x : σ → RFiltration L} (h : ∀ α, Φ.Rep (X α) (x α)) :
    Φ.Rep (fun ω => ∑ α ∈ s, X α ω) (bigSum s x) := by
  simp only [← Finset.sum_map_toList, bigSum]
  induction s.toList with
  | nil => exact Φ.trivObj
  | cons a l ih => exact Φ.add (h a) ih

section Sec99
variable {K : Type} [Field K] {M N : FinSystem.{0} K} (φ : M.toLatticeSystem.Hom N.toLatticeSystem)
  (hφ : ∀ S : M.Sub Unit, FinSystem.dimOf (M := N) (φ.app Unit S) = FinSystem.dimOf S)

theorem bigSum_eq_bigSum_eq_gt2 {σ : Type} (s : Finset σ) (x : σ → M.F) :
    FinSystem.fn101 φ hφ (bigSum s x) = bigSum s fun α => FinSystem.fn101 φ hφ (x α) := by
  simp only [bigSum]
  induction s.toList with
  | nil => exact FinSystem.zero_eq_zero29 φ hφ
  | cons a l ih => exact (FinSystem.eq551 φ hφ _ _).trans (congrArg _ ih)

theorem lawOn_eq_lawOn7 (x : M.F) : (FinSystem.fn101 φ hφ x).lawOn = x.lawOn := RFiltration.pushforward_lawOn_eq_lawOn _ _ _ x

theorem integralUniv_eq_integralUniv (x y : M.F) (a : ℝ) : RFiltration.integralUnivIci (FinSystem.fn101 φ hφ x) (FinSystem.fn101 φ hφ y) a = RFiltration.integralUnivIci x y a :=
  congrArg (fun m : Measure (ℝ × ℝ) => ∫ q in Set.univ ×ˢ Set.Ici a, q.1 ^ 2 ∂m)
    (RFiltration.joint_pushforward_eq_joint2 _ _ _ (fun A B => φ.app_eq_app A B) x y)

theorem struct_eq_gt_eq {J : Type} {x x' : J → M.F} (h : RFiltration.Struct48 x x') :
    RFiltration.Struct48 (fun j => FinSystem.fn101 φ hφ (x j)) fun j => FinSystem.fn101 φ hφ (x' j) :=
  ⟨fun j => (FinSystem.opposite_iff_opposite φ hφ).2 (h.opposite2 j), fun i j =>
    ⟨FinSystem.pred82 φ hφ (h.opposite2 i) (h.pred5 i j).1, FinSystem.pred82 φ hφ (h.opposite2 i) (h.pred5 i j).2⟩⟩
end Sec99

section Model
variable {K : Type} [Field K] {W : FieldSystem K} {Γ Δ : Type}

theorem integralUniv_smul_eq_integralUniv (g : Ren) (x y : W.M.F) (a : ℝ) : RFiltration.integralUnivIci (g • x) (g • y) a = RFiltration.integralUnivIci x y a :=
  integralUniv_eq_integralUniv (W.act.hom g) (W.fintypeSubDimOf g Unit) x y a

theorem DependsOnRV.dependsOnRV_indic_step_and {Z : Omega → Γ} {y z : W.M.F} (hy : DependsOnRV Z y) (hz : DependsOnRV Z z) (a b : ℝ) :
    DependsOnRV Z (RFiltration.indic (y.step a ⊓ z.step b) : W.M.F) ∧ DependsOnRV Z (RFiltration.indic (y.step a ⊔ z.step b) : W.M.F) := by
  have ind : ∀ (g : Ren) (S : W.M.Sub Unit), g • (RFiltration.indic S : W.M.F) = RFiltration.indic ((W.act.hom g).app Unit S) :=
    fun g S => RFiltration.pushforward_indic_eq_indic _ (W.fintypeSubDimOf g Unit) ((W.act.hom g).app Unit).map_top' S
  refine ⟨fun g hg => ?_, fun g hg => ?_⟩
  · rw [ind, LatticeSystem.Hom.app_eq_app, ← W.eqEq_step_eq_app, ← W.eqEq_step_eq_app, ← W.smul_eq11, ← W.smul_eq11, hy g hg, hz g hg]
  · rw [ind, LatticeSystem.Hom.appEqApp2, ← W.eqEq_step_eq_app, ← W.eqEq_step_eq_app, ← W.smul_eq11, ← W.smul_eq11, hy g hg, hz g hg]

theorem ofRV_step_eq_ofRV [W.IsDense] {E : Omega → Γ} {Z : Omega → Δ} (h : Indep E Z) {y : W.M.F} (hy : DependsOnRV Z y) (a b : ℝ) :
    val ((ofRV W E).step a ⊓ y.step b) = val ((ofRV W E).step a) * val (y.step b) := by
  obtain ⟨B, hB, hB'⟩ := h.aux426
  have on : VarT.Supported (Setoid.ker (permute B.g⁻¹ E)) B.I := fun ω ω' e =>
    hB (x := B.g.1 ω) (y := B.g.1 ω') (by
      change ofCoords B.I (B.g.1.symm (B.g.1 ω)) (B.g.1.symm (B.g.1 ω'))
      simpa only [Equiv.symm_apply_apply] using e)
  have := indic (U := (B.g⁻¹ • ofRV W E).step a)
    ⟨_, a, ker_isTame (h.1.permute _), VarPath.tame4 on, by rw [smul_ofRV_eq_ofRV _ h.1]; rfl⟩ (hy.offPart hB' b)
  rw [LatticeSystem.Sub.pow_unit_eq2, W.smul_eq11, W.smul_eq11, W.eqEq_step_eq_app, W.eqEq_step_eq_app, ← LatticeSystem.Hom.app_eq_app, W.fintypeSubDimOf, W.fintypeSubDimOf,
    W.fintypeSubDimOf] at this
  rw [inf_comm, mul_comm]
  exact this
end Model

variable {p : ℕ} [Fact p.Prime] {W : ModPSystem p} [W.IsDense] (D : ImpGeZeroImpOmega W)
namespace ImpGeZeroImpOmega
variable {σ : Type} [Fintype σ] [DecidableEq σ] {E : σ → Omega → ZMod p} {e : Omega → ZMod p} {γ γ' : ℝ → ℝ≥0}

theorem isFiniteMeasure4 : IsFiniteMeasure D.m := D.isFiniteMeasure_and_ico_one.1
theorem ico_one_eq_zero2 : D.m (Set.Ico 1 (p : ℝ))ᶜ = 0 := D.isFiniteMeasure_and_ico_one.2.1

theorem field_eq_field3 (hγ : AdmissibleWt p γ) (hγ' : AdmissibleWt p γ') (he : IsUniform e) (h : ∀ μ ∈ Set.Ico (1 : ℝ) p, γ μ = γ' μ) :
    D.field118 γ e = D.field118 γ' e :=
  D.congr hγ hγ' he (Filter.mem_of_superset (mem_ae_iff.2 D.ico_one_eq_zero2) h)

theorem field_comp_sqrt_eq (hγ : AdmissibleWt p γ) (he : IsUniform e) {q n : ℕ} (hq : q = p ^ (2 * n)) :
    D.field118 (γ ∘ fn132 p √q) e = D.field118 γ e := by
  have pos : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
  have root : √(q : ℝ) = (p : ℝ) ^ n := by
    rw [hq, Nat.cast_pow, pow_mul', Real.sqrt_sq (pow_pos pos n).le]
  rw [root]
  exact D.field_eq_field3 (hγ.fn132 (pow_pos pos n)) hγ he fun μ hμ => congrArg γ (pow_eq3 n hμ)

theorem dist_pow_eq_integral_pow (hγ : AdmissibleWt p γ) (hγ' : AdmissibleWt p γ') (he : IsUniform e) :
    dist (D.field118 γ e) (D.field118 γ' e) ^ 2 = ∫ μ, (γ μ - γ' μ : ℝ) ^ 2 ∂D.m := by
  have := D.isFiniteMeasure4
  have h := hγ.memLp5 D.ico_one_eq_zero2
  have h' := hγ'.memLp5 D.ico_one_eq_zero2
  have i₀ : Integrable (fun μ => (γ μ * γ μ : ℝ)) D.m := h.integrable_mul h
  have i₀' : Integrable (fun μ => (γ' μ * γ' μ : ℝ)) D.m := h'.integrable_mul h'
  have i₁ : Integrable (fun μ => (γ μ * γ μ + γ' μ * γ' μ : ℝ)) D.m := i₀.add i₀'
  have i₂ : Integrable (fun μ => 2 * (γ μ * γ' μ : ℝ)) D.m := (h.integrable_mul h').const_mul 2
  rw [dist_pow_eq_pow_add, ← inner__eq_nrm_pow2, ← inner__eq_nrm_pow2, D.inner__eq hγ hγ he, D.inner__eq hγ' hγ' he, D.inner__eq hγ hγ' he,
    ← integral_add i₀ i₀', ← integral_const_mul, ← integral_sub i₁ i₂]
  congr 1
  ext μ
  ring

def bigSumUnivEqGtOmit (γ : σ → ℝ → ℝ≥0) (E : σ → Omega → ZMod p) : W.M.F := bigSum Finset.univ fun α => D.field118 (γ α) (E α)

omit [W.IsDense] in
theorem dependsOnRV_field (hγ : AdmissibleWt p γ) (hE : IsUniform fun ω α => E α ω) (α : σ) :
    DependsOnRV (fun ω α => E α ω) (D.field118 γ (E α)) :=
  ((D.eqv γ hγ).dependsOnRV (hE.one_one α)).mono fun _ _ h => congrFun h α

omit [W.IsDense] in
theorem dependsOnRV_eq_gt_bigSum {γ : σ → ℝ → ℝ≥0} (hγ : ∀ α, AdmissibleWt p (γ α)) (hE : IsUniform fun ω α => E α ω) :
    DependsOnRV (fun ω α => E α ω) (D.bigSumUnivEqGtOmit γ E) := (zeroZero_abs_dependsOnRV_and _).1.bigSum fun α _ => D.dependsOnRV_field (hγ α) hE α

omit [W.IsDense] in
theorem smul_bigSum_eq_bigSum_eq_gt_permute (g : Ren) {γ : σ → ℝ → ℝ≥0} (hγ : ∀ α, AdmissibleWt p (γ α)) (hE : IsUniform fun ω α => E α ω) :
    g • D.bigSumUnivEqGtOmit γ E = D.bigSumUnivEqGtOmit γ fun α => permute g (E α) := by
  simp only [bigSumUnivEqGtOmit, smul_bigSum_eq_bigSum, fun α => D.eqv _ (hγ α) g _ (hE.one_one α)]

theorem inner__field_eq_zero3 (hγ : AdmissibleWt p γ) (hE : IsUniform fun ω α => E α ω) {a : σ} {τ : Type} {i : τ → σ} (hi : ∀ t, i t ≠ a)
    {y : W.M.F} (hy : DependsOnRV (fun ω t => E (i t) ω) y) : inner_ (D.field118 γ (E a)) y = 0 :=
  inner__eq_zero8 (hE.indep_eq_gt hi) ((D.eqvIsEqvIsEqvIs hγ).inPolar _ (hE.one_one a)) ((D.eqv γ hγ).dependsOnRV (hE.one_one a)) hy

theorem aux349 (hE : IsUniform fun ω α => E α ω) {J : Type} [Fintype J] (a : J → σ) (γ : J → ℝ → ℝ≥0)
    (hγ : ∀ j, AdmissibleWt p (γ j)) : ∃ (ν : Measure (J → ℝ)) (_ : IsFiniteMeasure ν) (Φ : RFiltration.Flat (W.M.Sub Unit) ν),
      ∀ j, Φ.Rep (fun ω => ω j) (D.field118 (γ j) (E (a j))) := by
  obtain ⟨E', h6⟩ := zMod_isUniform_eq_gt p (Σ _ : σ, Fin 1)
  obtain ⟨M₀, φ, ψ, hφ, hψ, x, x', comm, hx⟩ := D.power2 (fun _ => 1) (fun _ => one_pos) hE h6
  have all := struct_eq_gt_eq φ hφ comm
  have sub : RFiltration.Struct48 (fun j => FinSystem.fn101 φ hφ (x (a j, ⟨γ j, hγ j⟩)))
      fun j => FinSystem.fn101 φ hφ (x' (a j, ⟨γ j, hγ j⟩)) := ⟨fun _ => all.opposite2 _, fun _ _ => all.pred5 _ _⟩
  obtain ⟨ν, fin, Φ, rep⟩ := sub.aux349
  exact ⟨ν, fin, Φ, fun j => (hx (a j) ⟨γ j, hγ j⟩).1 ▸ rep j⟩

variable {Ω : Type} [MeasurableSpace Ω] {ν : Measure Ω} [IsFiniteMeasure ν] {Φ : RFiltration.Flat (W.M.Sub Unit) ν}

theorem integral_mul_eq_zero2 (hγ : AdmissibleWt p γ) (he : IsUniform e) {Δ : Type} {Z : Omega → Δ} (eqGt5 : Loc Z) {y z : W.M.F}
    (h8 : DependsOnRV Z y) (h9 : DependsOnRV Z z) (h10 : inner_ (D.field118 γ e) y = 0) (theoremDecidableEqMem : inner_ (D.field118 γ e) z = 0) {f g h : Ω → ℝ}
    (r3 : Φ.Rep f (D.field118 γ e)) (ry : Φ.Rep g y) (r4 : Φ.Rep h z) {F : ℝ × ℝ → ℝ} (hF : Measurable F)
    (int : Integrable (fun ω => f ω * F (g ω, h ω)) ν) : ∫ ω, f ω * F (g ω, h ω) ∂ν = 0 := by
  have pos : ∀ u : W.M.F, DependsOnRV Z u → 0 ≤ inner_ u (D.field118 γ e) := fun u hu =>
    (zero_le_inner_9 (D.eqvIsEqvIsEqvIs hγ) (D.le hγ hγ fun _ _ => le_rfl) he (hu.existsDepends eqGt5)).trans_eq (inner__eq_inner_ _ _)
  have steps : ∀ u : W.M.F, DependsOnRV Z u → inner_ (D.field118 γ e) u = 0 → ∀ a, inner_ (RFiltration.indic (u.step a)) (D.field118 γ e) = 0 :=
    fun u hu h0 => RFiltration.inner__indic_step_eq ((D.eqvIsEqvIsEqvIs hγ).inPolar e he).average
      (fun a => by simpa using pos _ (hu.dependsOnRV_indic_step_and hu a a).1) ((inner__eq_inner_ _ _).trans h0)
  exact RFiltration.Flat.integral_mul_eq_zero2 r3 ry r4 (fun a b => pos _ (h8.dependsOnRV_indic_step_and h9 a b).1)
    (fun a b => pos _ (h8.dependsOnRV_indic_step_and h9 a b).2) (steps y h8 h10) (steps z h9 theoremDecidableEqMem) hF int

theorem integralUniv_eq_integralUniv_add_integralUniv (hγ : AdmissibleWt p γ) (he : IsUniform e) {Δ : Type} {Z : Omega → Δ} (eqGt5 : Loc Z) {y z : W.M.F}
    (h8 : DependsOnRV Z y) (h9 : DependsOnRV Z z) (h10 : inner_ (D.field118 γ e) y = 0) (theoremDecidableEqMem : inner_ (D.field118 γ e) z = 0) {f g h : Ω → ℝ}
    (r3 : Φ.Rep f (D.field118 γ e)) (ry : Φ.Rep g y) (r4 : Φ.Rep h z) (a : ℝ) :
    RFiltration.integralUnivIci (D.field118 γ e ⊞₂ y) z a = RFiltration.integralUnivIci (D.field118 γ e) z a + RFiltration.integralUnivIci y z a := by
  have hA : MeasurableSet (h ⁻¹' Set.Ici a) := Φ.field91 r4 measurableSet_Ici
  have cut : ∀ ω, f ω * (Set.univ ×ˢ Set.Ici a).indicator Prod.fst (g ω, h ω) =
      (h ⁻¹' Set.Ici a).indicator (fun ω => f ω * g ω) ω := fun ω => by
    by_cases hω : a ≤ h ω <;> simp [hω]
  have := D.integral_mul_eq_zero2 hγ he eqGt5 h8 h9 h10 theoremDecidableEqMem r3 ry r4
    (measurable_fst.indicator (MeasurableSet.univ.prod measurableSet_Ici (t := Set.Ici a)))
    (by simp only [cut]; exact ((Φ.memLp r3).integrable_mul (Φ.memLp ry)).indicator hA)
  simp only [cut] at this
  exact RFiltration.Flat.integralUniv_eq_integralUniv_add_integralUniv r3 ry r4 a ((integral_indicator hA).symm.trans this)

theorem integrable_eq_gt_pow4 (hγ : AdmissibleWt p γ) (he : IsUniform e) (n : ℕ) :
    Integrable (fun t => |t| ^ n) (D.field118 γ e).lawOn := by
  obtain ⟨ϱ, h11⟩ := hγ.le151
  have hc : AdmissibleWt p ((fun _ => ϱ) - γ) := (AdmissibleWt.const ϱ).aux36 hγ.1
  have one : AdmissibleWt p 1 := AdmissibleWt.const 1
  have total : D.field118 γ e ⊞₂ D.field118 ((fun _ => ϱ) - γ) e = ϱ • ofRV W e := by
    rw [← D.add hγ hc he, ← D.one e he, ← D.smul one he]
    exact D.field_eq_field3 (hγ.add hc) (one.smul ϱ) he fun μ hμ => by simp [add_tsub_cancel_of_le (h11 μ hμ)]
  have zeroLtAnd : ∀ x : W.M.F, IsProbabilityMeasure x.lawOn := fun x =>
    ⟨(ENNReal.toReal_eq_one_iff _).1 ((RFiltration.real_univ_eq_totalOf x).trans W.mass)⟩
  have := zeroLtAnd (D.field118 γ e)
  have := zeroLtAnd (ϱ • ofRV W e)
  have fix := (D.eqv γ hγ).dependsOnRV he
  refine integrable_eq_gt_abs (μ' := (ϱ • ofRV W e).lawOn) ((RFiltration.memLp_lawOn _).integrable one_le_two)
    (fun s => ?_) ?_ (fun c => total ▸ RFiltration.integral_max_sub_zero_lawOn_le_integral (fun a => ?_) c) n
  · rw [RFiltration.smul_lawOn_eq_map, ofRV_lawOn_eq_gaussianReal he.1, integrable_map_measure (by fun_prop) (by fun_prop)]
    simpa only [Function.comp_def, ← mul_assoc] using ProbabilityTheory.integrable_exp_mul_gaussianReal (s * ϱ)
  · exact ((D.eqvIsEqvIsEqvIs hγ).inPolar e he).average.trans ((inPolar_ofRV3 he.1).smul ϱ).average.symm
  · rw [inner__eq_inner_]
    simpa using zero_le_inner_9 (D.eqvIsEqvIsEqvIs hc) (D.le hc hc fun _ _ => le_rfl) he ((fix.dependsOnRV_indic_step_and fix a a).1.existsDepends he.1)

omit [IsFiniteMeasure ν] in
theorem measurableInt (hγ : AdmissibleWt p γ) (he : IsUniform e) {f : Ω → ℝ} (r3 : Φ.Rep f (D.field118 γ e)) : MeasurableIntIntegrable ν f :=
  ⟨Φ.field91 r3, fun n => (RFiltration.Flat.integrable_eq_gt_lawOn r3 (by fun_prop)).1 (D.integrable_eq_gt_pow4 hγ he n)⟩
end ImpGeZeroImpOmega

end CoreLib.ModP
