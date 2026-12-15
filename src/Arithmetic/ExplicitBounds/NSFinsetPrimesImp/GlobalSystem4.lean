import Arithmetic.ExplicitBounds.NSFinsetPrimesImp.GlobalSystem2

open scoped NNReal BigOperators

noncomputable section

namespace ExplicitBounds2.NSFinsetPrimesImp
open CoreLib CoreLib.NSAbsFinEq CoreLib.JetTheory MetricCone ModularVal

private theorem red_eq (A : GlobalSystem) (P : Nat.Primes) (U : A.M.Sub Unit) :
    val (A.red P U) = val U :=
  A.fintypeSubDimOfEq P U

private theorem red_sub_red_le_relIncl (A : GlobalSystem) (d : DegreeFn A) (P : Nat.Primes)
    {U U' : A.M.Sub Unit} (h : A.Struct70 U) (h' : A.Struct70 U') :
    val (A.red P (U ⊔ U')) - val (A.red P U ⊔ A.red P U') ≤ A.relInclOfToReal P U U' := by
  have fin := GlobalSystem.relIncl_ne P
    (d.summable (Matrix.fromCols (1 : Matrix Unit Unit ℤ) 1) _ (GlobalSystem.struct_aux2 h h'))
  have cast : ∀ (K : Type) [CommRing K],
      castMat K (Matrix.fromCols (1 : Matrix Unit Unit ℤ) (1 : Matrix Unit Unit ℤ)) =
        Matrix.fromCols 1 1 :=
    fun K _ => by ext i (j | j) <;> simp
  obtain ⟨le, index⟩ := A.field87 P (Matrix.fromCols (1 : Matrix Unit Unit ℤ) 1) (GlobalSystem.aux51 U U')
  have bound := ENNReal.toReal_mono fin index
  rw [FinSystem.rel_toReal_eq_dimOf le, ← GlobalSystem.relIncl_eq_relIncl_toReal, ← GlobalSystem.relIncl_eq_relIncl_fromCols] at bound
  simpa only [GlobalSystem.aux51, cast, A.sub7, LatticeSystem.Sub.oplus_map_fromCols_eq, LatticeSystem.Sub.map_one_matrix_eq,
    FinSystem.eq_dimOf] using bound

theorem globalSystem59 : GlobalSystemDegreeFnPrimesSubUnit := by
  intro A d P U U' h h'
  have bound := red_sub_red_le_relIncl A d P h h'
  rw [spread_eq_spread2, spread_eq_sub ((A.red P).mono.le_map_sup U U'),
    spread_eq_sub ((A.red P).mono.map_inf_le U U')]
  have := modular U U'
  have := modular (A.red P U) (A.red P U')
  simp only [red_eq] at *
  constructor <;> linarith

private theorem spread_le_spread_add_spread {L : Type*} [Lattice L] [ModularVal L] (a a' b b' : L) :
    spread (a ⊔ a') (b ⊔ b') ≤ spread a b + spread a' b' := by
  have := spread_le_spread7 a' b' b
  rw [sup_comm a', sup_comm b'] at this
  linarith [le_add18 (a ⊔ a') (b ⊔ a') (b ⊔ b'), spread_le_spread7 a b a']

private theorem spread_le_spread_add_spread2 {L : Type*} [Lattice L] [ModularVal L] (a a' b b' : L) :
    spread (a ⊓ a') (b ⊓ b') ≤ spread a b + spread a' b' := by
  have := spread_le_spread4 a' b' b
  rw [inf_comm a', inf_comm b'] at this
  linarith [le_add18 (a ⊓ a') (b ⊓ a') (b ⊓ b'), spread_le_spread4 a b a']

private theorem struct_eval (A : GlobalSystem) {α : Type} (f : α → A.M.Sub Unit) (x : Term α)
    (hx : x.AllAtoms fun a => A.Struct70 (f a)) : A.Struct70 (x.eval f) := by
  induction x with
  | atom a => exact hx
  | sup x y ihx ihy => exact GlobalSystem.struct42 (ihx hx.1) (ihy hx.2)
  | inf x y ihx ihy => exact GlobalSystem.struct43 (ihx hx.1) (ihy hx.2)

theorem globalSystem73 : GlobalSystemDegreeFnPrimes := by
  intro A d P α f V x hx
  induction x with
  | atom a => simp [Term.eval, absAtomEqGtAbs, absAtomEq]
  | sup x y ihx ihy =>
    have e := (globalSystem59 A d P _ _ (struct_eval A f x hx.1) (struct_eval A f y hx.2)).1
    simp only [Term.eval, absAtomEqGtAbs, absAtomEq]
    linarith [ihx hx.1, ihy hx.2, spread_le_spread_add_spread (A.red P (x.eval f)) (A.red P (y.eval f))
      (x.eval V) (y.eval V), le_add18 (A.red P (x.eval f ⊔ y.eval f))
      (A.red P (x.eval f) ⊔ A.red P (y.eval f)) (x.eval V ⊔ y.eval V)]
  | inf x y ihx ihy =>
    have e := (globalSystem59 A d P _ _ (struct_eval A f x hx.1) (struct_eval A f y hx.2)).2
    simp only [Term.eval, absAtomEqGtAbs, absAtomEq]
    linarith [ihx hx.1, ihy hx.2, spread_le_spread_add_spread2 (A.red P (x.eval f)) (A.red P (y.eval f))
      (x.eval V) (y.eval V), le_add18 (A.red P (x.eval f ⊓ y.eval f))
      (A.red P (x.eval f) ⊓ A.red P (y.eval f)) (x.eval V ⊓ y.eval V)]

theorem globalSystem30 : GlobalSystemDegreeFnImp := by
  intro A d α f D η x hx hη
  obtain ⟨B, hB, hP⟩ := globalSystem41 A d α f D η x hx hη
  exact ⟨B, hB, fun P h6 V => (globalSystem73 A d P α f V x (hx.mono fun _ h => h.1)).trans
    (add_le_add le_rfl (hP P h6))⟩

end ExplicitBounds2.NSFinsetPrimesImp
