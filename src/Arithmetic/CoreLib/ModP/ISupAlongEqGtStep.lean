module

public import Arithmetic.CoreLib.ModP.Fbar
public import Arithmetic.CoreLib.FinSystem.DimOfEqAppEqApp

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace CoreLib.ModP.NSDependsOnRV
open MetricCone Convexity FinSystem

section SysAction
variable {K : Type} [Field K] {N : FinSystem.{0} K} {Γ T : Type}

def iSupAlongEqGtStep {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι K) (x : ι → N.F) (α : ι → ℝ) : N.Sub κ :=
  ⨆ i, LatticeSystem.Sub.along (fun k => t k i) ((x i).step (α i))

theorem app_iSup_eq_iSup {N' : FinSystem.{0} K} (φ : N.toLatticeSystem.Hom N'.toLatticeSystem)
    (h : ∀ A : N.Sub Unit, dimOf (M := N') (φ.app Unit A) = dimOf A) {ι κ : Type} [Fintype ι] [Fintype κ]
    (t : Matrix κ ι K) (x : ι → N.F) (α : ι → ℝ) :
    φ.app κ (iSupAlongEqGtStep t x α) = iSupAlongEqGtStep t (fun i => fn101 φ h (x i)) α := by
  simp only [iSupAlongEqGtStep, app_iSup_sub_eq, φ.app_along_eq_app, step_eq_app_unit]

def FintypeMatrixImpDimOfEq (x : T → N.F) (σ : Γ → T → T) : Prop :=
  ∀ (g : Γ) {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι K) (a : ι → T) (α : ι → ℝ),
    dimOf (iSupAlongEqGtStep t (fun i => x (σ g (a i))) α) = dimOf (iSupAlongEqGtStep t (fun i => x (a i)) α)

theorem app_unit_step_eq {x : T → N.F} {σ : Γ → T → T} (inv : FintypeMatrixImpDimOfEq x σ) {o : T} (ho : x o = 0)
    (hσ : ∀ g, x (σ g o) = 0)
    (gen : ∀ (ι : Type) [Fintype ι], N.exists2 (Set.range fun q : T × ℝ => (x q.1).step q.2) ι = Set.univ) (g : Γ) :
    ∃ ψ : N.toLatticeSystem.Hom N.toLatticeSystem, (∀ τ α, ψ.app Unit ((x τ).step α) = (x (σ g τ)).step α) ∧
      ∀ (ι : Type) [Fintype ι] (A : N.Sub ι), dimOf (M := N) (ψ.app ι A) = dimOf A := by
  let r : Option (T × ℝ) → T × ℝ := fun q => q.getD (o, 0)
  have range : (Set.range fun q => (x (r q).1).step (r q).2) = Set.range fun q : T × ℝ => (x q.1).step q.2 :=
    Function.Surjective.range_comp (f := r) (fun q => ⟨some q, rfl⟩) fun q : T × ℝ => (x q.1).step q.2
  obtain ⟨ψ, hψ, hlg⟩ := app_eq9 N N (fun q => (x (r q).1).step (r q).2) (fun q => (x (σ g (r q).1)).step (r q).2)
    (by simp [r, ho, RFiltration.zero_rFiltration_step_zero]) (by simp [r, hσ, RFiltration.zero_rFiltration_step_zero]) (fun ι _ => by rw [range, gen])
    fun a t => (inv g t (fun i => (r (a i)).1) fun i => (r (a i)).2).symm
  exact ⟨ψ, fun τ α => hψ (some (τ, α)), hlg⟩

theorem dimOf_eq_app_eq_dimOf_sysAction_imp [Group Γ] {x : T → N.F} {σ : Γ → T → T} (one : ∀ τ, σ 1 τ = τ)
    (mul : ∀ g h τ, σ (g * h) τ = σ g (σ h τ)) (inv : FintypeMatrixImpDimOfEq x σ) {o : T} (ho : ∀ g, x (σ g o) = 0) :
    ∃ (M₀ : FinSystem.{0} K) (φ : M₀.toLatticeSystem.Hom N.toLatticeSystem)
      (hφ : ∀ (ι : Type) [Fintype ι] (S : M₀.Sub ι), dimOf (M := N) (φ.app ι S) = dimOf S) (a : SysAction Γ M₀) (x₀ : T → M₀.F),
      M₀.totalOf = N.totalOf ∧ (∀ τ, fn101 φ (hφ Unit) (x₀ τ) = x τ) ∧ ∀ g τ, a.unit2 g (x₀ τ) = x₀ (σ g τ) := by
  let 𝒰 : Set (N.Sub Unit) := Set.range fun q : T × ℝ => (x q.1).step q.2
  have hφ := fun (ι : Type) [Fintype ι] => N.dimOf_eq_appEq_app 𝒰 (ι := ι)
  choose x₀ hx₀ using fun τ => eq143 (N.appEqOneMap_sup'Eq 𝒰) (hφ Unit) (y := x τ) fun α =>
    (N.mem_range_appEq_app 𝒰).2 (N.mem_exists2 𝒰 (.gen ⟨(τ, α), rfl⟩))
  have gen : ∀ (ι : Type) [Fintype ι],
      (N.gen 𝒰).exists2 (Set.range fun q : T × ℝ => (x₀ q.1).step q.2) ι = Set.univ := fun ι _ => gen_exists_eq_univ <| by
    rintro _ ⟨q, rfl⟩
    exact ⟨_, ⟨q, rfl⟩, by rw [← step_eq_app_unit _ (hφ Unit), hx₀]⟩
  have inv₀ : FintypeMatrixImpDimOfEq x₀ σ := fun g ι κ _ _ t a α => by
    rw [← hφ, ← hφ, app_iSup_eq_iSup _ (hφ Unit), app_iSup_eq_iSup _ (hφ Unit)]
    simpa only [hx₀] using inv g t a α
  have zero : ∀ g, x₀ (σ g o) = 0 := fun g =>
    (isometry4 _ (hφ Unit)).injective (by rw [hx₀, ho, FinSystem.zero_eq_zero29])
  choose ψ hψ hlg using app_unit_step_eq inv₀ (by simpa only [one] using zero 1) zero gen
  refine ⟨N.gen 𝒰, N.appEqOneMap_sup'Eq 𝒰, hφ, ⟨⟨ψ, fun ι _ S => ?_, fun g h ι _ S => ?_⟩, hlg⟩, x₀, rfl, hx₀,
    fun g τ => RFiltration.ext (funext (hψ g τ))⟩
  · refine app_eq_app4 (ψ 1) (ψ := .fn177 _) (gen ι) (hlg 1 ι) (fun _ => rfl) ?_ S
    rintro _ ⟨q, rfl⟩
    rw [hψ, one, LatticeSystem.Hom.app_eq2]
  · refine app_eq_app4 (ψ (g * h)) (ψ := (ψ g).comp (ψ h)) (gen ι) (hlg _ ι)
      (fun A => by rw [LatticeSystem.Hom.comp_app_eq_app, hlg, hlg]) ?_ S
    rintro _ ⟨q, rfl⟩
    rw [LatticeSystem.Hom.comp_app_eq_app, hψ, hψ, hψ, mul]
end SysAction

variable {p : ℕ} [Fact p.Prime]
abbrev Tag (p : ℕ) [Fact p.Prime] : Type := Vec p ⊕ {φ : Covec p // IsFinCovec p φ}

theorem isFinCovec_comp_one_toLinearMap (g : GLfin p) {φ : Covec p} (h : IsFinCovec p φ) : IsFinCovec p (φ ∘ₗ g.1.symm.toLinearMap) := by
  refine ⟨fun e => h.1 (LinearMap.ext fun d => ?_), (h.2.and g.2).mono fun n hn => ?_⟩
  · simpa using LinearMap.congr_fun e (g.1 d)
  · rw [LinearMap.comp_apply, LinearEquiv.coe_coe, g.1.symm_apply_eq.2 hn.2.symm, hn.1]
theorem isFinCovec_smul_iff_isFinCovec2 {c : ZMod p} (hc : c ≠ 0) {φ : Covec p} : IsFinCovec p (c • φ) ↔ IsFinCovec p φ := by
  simp only [IsFinCovec, ne_eq, smul_eq_zero, hc, false_or, LinearMap.smul_apply]
theorem isFinCovec_coordFn (i : ℕ) : IsFinCovec p (coordFn p i) := by
  refine ⟨fun h => ?_, (eventually_gt_atTop i).mono fun n hn => ?_⟩
  · simpa [coordFn, e] using LinearMap.congr_fun h (e p i)
  · simp [coordFn, e, hn.ne]
theorem isFinCovec_coordFn_zero_add_coordFn_one : IsFinCovec p (coordFn p 0 + coordFn p 1) := by
  refine ⟨fun h => ?_, ((isFinCovec_coordFn (p := p) 0).2.and (isFinCovec_coordFn (p := p) 1).2).mono fun n hn => ?_⟩
  · simpa [coordFn, e] using LinearMap.congr_fun h (e p 0)
  · rw [LinearMap.add_apply, hn.1, hn.2, add_zero]

def Tag.move (g : GLfin p) : Tag p → Tag p
  | .inl d => .inl (g.1 d)
  | .inr φ => .inr ⟨φ.1 ∘ₗ g.1.symm.toLinearMap, isFinCovec_comp_one_toLinearMap g φ.2⟩

structure ZeroEqZeroInvElim {N : FinSystem.{0} (Fbar p)} (F : Vec p → N.F) (H : Covec p → N.F) : Prop where
  zero_eq_zero : F 0 = 0
  inv : FintypeMatrixImpDimOfEq (Sum.elim F fun φ => H φ.1) Tag.move
  zModNeZeroImpSmul : ∀ (c : ZMod p) d, c ≠ 0 → F (c • d) = F d
  zModNeZeroImpSmul2 : ∀ (c : ZMod p) φ, c ≠ 0 → IsFinCovec p φ → H (c • φ) = H φ
  mean : (F (e p 0)).average = 0
  opposite2 : RFiltration.Opposite (F (e p 0)) (H (coordFn p 0))
  inner_ZeroOneEqZero : inner_ (F (e p 0)) (F (e p 1)) = 0
  inner_ZeroCoordFnOneEq : inner_ (F (e p 0)) (H (coordFn p 1)) = 0
  inner_CoordFnZeroCoordFnOne : inner_ (H (coordFn p 0)) (H (coordFn p 1)) = 0
  zeroAddOneEqZero : F (e p 0 + e p 1) ⊞₂ F (e p 1) = F (e p 0) ⊞₂ F (e p 1)
  coordFnZeroAddCoordFnOne : H (coordFn p 0 + coordFn p 1) ⊞₂ H (coordFn p 1) = H (coordFn p 0) ⊞₂ H (coordFn p 1)

open Classical in
theorem ZeroEqZeroInvElim.aux204 {N : FinSystem.{0} (Fbar p)} (hN : N.totalOf = 1) {F : Vec p → N.F} {H : Covec p → N.F}
    (h : ZeroEqZeroInvElim F H) : ∃ Z : FinSystemZeroFbarMassTotalOf p N, (∀ d, d ≠ 0 → Z.F 1 d = F d) ∧ ∀ φ, IsFinCovec p φ → Z.H 1 φ = H φ := by
  obtain ⟨M₀, ι, hι, a, x₀, mass, hx, move⟩ := dimOf_eq_app_eq_dimOf_sysAction_imp (σ := Tag.move) (by rintro (d | φ) <;> rfl)
    (by rintro g g' (d | φ) <;> rfl) h.inv (o := .inl 0) fun g => by simpa [Tag.move] using h.zero_eq_zero
  let H₀ : Covec p → M₀.F := fun φ => if hφ : IsFinCovec p φ then x₀ (.inr ⟨φ, hφ⟩) else 0
  have h6 : ∀ {φ} (hφ : IsFinCovec p φ), H₀ φ = x₀ (.inr ⟨φ, hφ⟩) := fun hφ => dite_eq_left hφ
  have hF : ∀ d, fn101 ι (hι Unit) (x₀ (.inl d)) = F d := fun d => hx _
  have hH : ∀ {φ}, IsFinCovec p φ → fn101 ι (hι Unit) (H₀ φ) = H φ := fun hφ => by rw [h6 hφ, hx]; rfl
  have inj := (isometry4 ι (hι Unit)).injective
  have e₀ := isFinCovec_coordFn (p := p) 0
  have e₁ := isFinCovec_coordFn (p := p) 1
  let X : VecImpCovec a :=
    { F := fun d => x₀ (.inl d)
      H := H₀
      gLfinNeZeroImpUnit := fun g d _ => move g _
      gLfinImpUnit := fun g φ hφ => by rw [h6 hφ, h6 (isFinCovec_comp_one_toLinearMap g hφ), move]; rfl
      zModNeZeroImpSmul := fun c d hc => inj (by rw [hF, hF, h.zModNeZeroImpSmul c d hc])
      zModNeZeroImpSmul2 := fun c φ hc => by
        by_cases hφ : IsFinCovec p φ
        · exact inj (by rw [hH hφ, hH ((isFinCovec_smul_iff_isFinCovec2 hc).2 hφ), h.zModNeZeroImpSmul2 c φ hc hφ])
        · simp only [H₀, isFinCovec_smul_iff_isFinCovec2 hc, hφ, dite_false]
      mean := by rw [← FinSystem.average_eq_average4 ι (hι Unit), hF, h.mean]
      opposite2 := by rw [← opposite_iff_opposite ι (hι Unit), hF, hH e₀]; exact h.opposite2
      inner_ZeroOneEqZero := by rw [← FinSystem.inner__eq_inner_15 ι (hι Unit), hF, hF, h.inner_ZeroOneEqZero]
      inner_ZeroCoordFnOneEq := by rw [← FinSystem.inner__eq_inner_15 ι (hι Unit), hF, hH e₁, h.inner_ZeroCoordFnOneEq]
      inner_CoordFnZeroCoordFnOne := by rw [← FinSystem.inner__eq_inner_15 ι (hι Unit), hH e₀, hH e₁, h.inner_CoordFnZeroCoordFnOne]
      zeroAddOneEqZero := inj (by simp only [FinSystem.eq551, hF, h.zeroAddOneEqZero])
      coordFnZeroAddCoordFnOne := inj (by simp only [FinSystem.eq551, hH e₀, hH e₁, hH isFinCovec_coordFn_zero_add_coordFn_one, h.coordFnZeroAddCoordFnOne]) }
  obtain ⟨B⟩ := CoreLib.ModP.aux204 (mass.trans hN) X
  let Z : FinSystemZeroFbarMassTotalOf p N := ⟨M₀, mass.trans hN, a, X, B, ι, hι⟩
  exact ⟨Z, fun d hd => (Z.one_eq16 hd).trans (hF d), fun φ hφ => (Z.one_eq11 hφ).trans (hH hφ)⟩

end CoreLib.ModP.NSDependsOnRV
