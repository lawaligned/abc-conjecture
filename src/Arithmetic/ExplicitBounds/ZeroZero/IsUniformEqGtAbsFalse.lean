import Arithmetic.ExplicitBounds.ZeroZero.ZeroLtDep
import Arithmetic.ExplicitBounds.FintypeImp3

open scoped NNReal
noncomputable section
namespace ExplicitBounds2.ZeroZero2
open CoreLib CoreLib.NSAbsFinEq MetricCone Arithmetic2
open Arithmetic2.G (Struct4 bool)
open CoreLib.JetTheory (Term)

private theorem isUnit_zMod_pow {P q : Nat.Primes} (h : P ≠ q) (n : ℕ) :
    IsUnit ((q : ℕ) : ZMod ((P : ℕ) ^ n)) :=
  (ZMod.isUnit_iff_coprime _ _).2 <| Nat.Coprime.pow_right n <|
    (Nat.coprime_primes q.2 P.2).2 fun e => h (Subtype.ext e.symm)

private theorem permute_mul_inv_permute {Γ : Type} (g h : RenamingGroup) (X : Omega → Γ) :
    permute (g * h * g⁻¹) (permute g X) = permute g (permute h X) := by
  funext ω
  change X (g.1.symm ((g * h * g⁻¹).1.symm ω)) = X (h.1.symm (g.1.symm ω))
  congr 1
  rw [Equiv.symm_apply_eq, Equiv.symm_apply_eq]
  simp [Equiv.Perm.mul_apply, Equiv.Perm.inv_def]

section Sec10
variable {ι : Type} {dep : ι → ℕ} {N q : ℕ}

private def absFalseEqGtFalse (u c : ι → ZMod N) : (bool dep → ZMod N) →+ (bool dep → ZMod N) where
  toFun v
    | (β, false) => v (β, false) + c (G.Struct4.eq38 β) * v (β, true)
    | (β, true) => u (G.Struct4.eq38 β) * v (β, true)
  map_zero' := by funext ⟨β, b⟩; cases b <;> simp
  map_add' v w := by funext ⟨β, b⟩; cases b <;> simp <;> ring

private theorem surjective_absFalse_dep_eq (u c : ι → ZMod N) (hu : ∀ l, IsUnit (u l)) :
    Function.Surjective (absFalseEqGtFalse (dep := dep) u c) := by
  intro w
  let x : Struct4 dep → ZMod N := fun β => ((hu (G.Struct4.eq38 β)).unit⁻¹ : (ZMod N)ˣ) * w (β, true)
  refine ⟨fun
    | (β, false) => w (β, false) - c (G.Struct4.eq38 β) * x β
    | (β, true) => x β, ?_⟩
  funext ⟨β, b⟩; cases b
  · change w (β, false) - c (G.Struct4.eq38 β) * x β + c (G.Struct4.eq38 β) * x β = w (β, false)
    ring
  · change u (G.Struct4.eq38 β) * (_ * w (β, true)) = w (β, true)
    rw [← mul_assoc, (hu _).mul_val_inv, one_mul]

private theorem eq_gt_absFalse_eq (f3 : ι → ℕ) (z : ι → ℤ)
    (E : bool dep → Omega → ZMod N) (ω : Omega) :
    (fun α => absFalseEqGtEq q f3 z E α ω) =
      absFalseEqGtFalse (fun l => (q : ZMod N) ^ f3 l) (fun l => (z l : ZMod N)) (E · ω) := by
  funext ⟨β, b⟩; cases b <;> rfl

end Sec10

theorem eqGt_inv_smul {A : GlobalSystem} {d : DegreeFn A} {n : ℕ} {ι : Type} [Fintype ι]
    [DecidableEq ι] (S : FinsetPrimesMem d n) {dep : ι → ℕ} {F : bool dep → omegaImpVariable} {z : ι → ℤ}
    {g : RenamingGroup} {y : A.M.F} {e p p' m : ℝ} (hF : ∀ α, Loc (F α))
    (hoff : Pred48 (permuteDefUpdateEq g F) (G.absEqGt dep z F) p')
    (hy : NSEqGtImp.EqGtImp S F y e (p + p') m) : NSEqGtImp.EqGtImp S F (g⁻¹ • y) e p m := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, x2, x3, x4, -⟩ :=
      fintypeImp39
  obtain ⟨B, hB, hP⟩ := hy
  refine ⟨B, hB, fun P x5 x6 E hE => ?_⟩
  let N := (P : ℕ) ^ n
  have x7 := x2 _ (permuteDefUpdateEq g F) (G.absEqGt dep z F) _ p p' (x3 _ F E p hE hF g) hoff
  let Φ := absFalseEqGtFalse (dep := dep) (N := N) (fun _ => 1) fun l => ((-z l : ℤ) : ZMod N)
  have hcast : ∀ ω, Φ (fun α => ((G.absEqGt dep z F α ω : ℤ) : ZMod N)) =
      fun α => ((F α ω : ℤ) : ZMod N) := by
    intro ω
    funext ⟨β, b⟩
    cases b
    · change (((F (β, false) + z (G.Struct4.eq38 β) • F (β, true)) ω : ℤ) : ZMod N) +
          ((-z (G.Struct4.eq38 β) : ℤ) : ZMod N) * ((F (β, true) ω : ℤ) : ZMod N) =
        ((F (β, false) ω : ℤ) : ZMod N)
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      push_cast
      ring
    · exact one_mul _
  obtain ⟨w, hw, hd⟩ := hP P x5 x6 _ <|
    x4 _ (G.absEqGt dep z F) (fun α => permute g (E α)) (p + p') F Φ x7
      (surjective_absFalse_dep_eq _ _ fun _ => isUnit_one) hcast
  refine ⟨g⁻¹ • w, fun h hh => ?_, ?_⟩
  · have hk : (g * h * g⁻¹) • w = w := hw _ fun β => funext fun ω =>
      congrArg (fun v => Φ v β) <| funext fun α =>
        congrFun ((permute_mul_inv_permute g h (E α)).trans (congrArg (permute g) (hh α))) ω
    rw [← mul_smul, show h * g⁻¹ = g⁻¹ * (g * h * g⁻¹) by group, mul_smul, hk]
  · rwa [show A.pushforwardEqRes P (g⁻¹ • y) = g⁻¹ • A.pushforwardEqRes P y from GlobalSystem.pushforwardEq_eqEq_eq_res P g⁻¹ y,
      _root_.dist_smul]

section Frame
variable {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ} {N q : ℕ} [NeZero N]

theorem isUniform_eq_gt_absFalse2 (f3 : ι → ℕ) (z : ι → ℤ) (E : bool dep → Omega → ZMod N)
    (hq : IsUnit (q : ZMod N)) (hE : IsUniform fun ω α => E α ω) :
    IsUniform fun ω α => absFalseEqGtEq q f3 z E α ω := by
  have hs := surjective_absFalse_dep_eq (dep := dep) (fun l => (q : ZMod N) ^ f3 l)
    (fun l => (z l : ZMod N)) fun l => hq.pow _
  convert hE.comp (ModP.cardDiv2 _ hs) using 1
  funext ω
  exact eq_gt_absFalse_eq f3 z E ω

omit [DecidableEq ι] [Fintype ι] in
theorem absEq_dep_absFalse_zero (f3 : ι → ℕ) (z : ι → ℤ) (E : bool dep → Omega → ZMod N)
    (hq : IsUnit (q : ZMod N)) (y : ι → ZMod N) (hy : ∀ l, (q : ZMod N) ^ f3 l * y l = z l) :
    G.absEqGt dep y (absFalseEqGtEq q f3 0 E) = absFalseEqGtEq q f3 z E := by
  funext ⟨β, b⟩
  cases b
  · funext ω
    change E (β, false) ω + ((0 : ι → ℤ) (G.Struct4.eq38 β) : ZMod N) * E (β, true) ω +
        y (G.Struct4.eq38 β) * ((q : ZMod N) ^ f3 (G.Struct4.eq38 β) * E (β, true) ω) =
      E (β, false) ω + (z (G.Struct4.eq38 β) : ZMod N) * E (β, true) ω
    rw [← hy]
    simp only [Pi.zero_apply, Int.cast_zero, zero_mul, add_zero]
    ring
  · rfl

end Frame

namespace PrimesFrameDep
variable {A : GlobalSystem} {d : DegreeFn A} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
  {K : LevelDefImp d n} {dep : ι → ℕ} {τ : ι → ℝ≥0} (a : PrimesFrameDep K dep τ)

theorem memNe_absFalse (z : ι → ℤ) (s t : Struct4 dep → ℝ≥0) (b : ℝ) :
    a.MemNeImpIsUniformEq (a.absFalseDepStep z s t b) := by
  intro P hP h6 E hE h hh
  have hF := isUniform_eq_gt_absFalse2 a.imp6 z E (isUnit_zMod_pow h6 n) hE
  obtain ⟨_, _, hz⟩ := (K.level.isExact P hP).zeta
  have hfix : (fun α => permute h (absFalseEqGtEq a.q a.imp6 z E α)) =
      absFalseEqGtEq a.q a.imp6 z E := by
    funext ⟨β, b⟩ ω
    cases b
    · change permute h (E (β, false)) ω + _ * permute h (E (β, true)) ω =
        E (β, false) ω + _ * E (β, true) ω
      rw [hh, hh]
    · change _ * permute h (E (β, true)) ω = _ * E (β, true) ω
      rw [hh]
  change ((A.res P).act.hom h).app Unit
      ((K.level.field128 P (absFalseEqGtEq a.q a.imp6 z E) (G.wt dep s t)).step b) =
    (K.level.field128 P (absFalseEqGtEq a.q a.imp6 z E) (G.wt dep s t)).step b
  rw [← FieldSystem.eqEq_step_eq_app, ← FieldSystem.smul_eq11, hz.field157 _ _ h hF, hfix]

theorem memNe_eq_gt_eval {α : Type} (U : α → primesImpOmega A n (bool dep)) (x : Term α)
    (hU : ∀ i, a.MemNeImpIsUniformEq (U i)) :
    a.MemNeImpIsUniformEq fun P E => x.eval fun i => U i P E := by
  intro P hP h6 E hE h hh
  induction x with
  | atom i => exact hU i P hP h6 E hE h hh
  | sup x y ihx ihy => exact (LatticeSystem.Hom.appEqApp2 _ _ _).trans (congrArg₂ (· ⊔ ·) ihx ihy)
  | inf x y ihx ihy => exact (LatticeSystem.Hom.app_eq_app _ _ _).trans (congrArg₂ (· ⊓ ·) ihx ihy)

end PrimesFrameDep

end ExplicitBounds2.ZeroZero2
