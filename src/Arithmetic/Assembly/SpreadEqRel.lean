import Arithmetic.Assembly.FactPrimeFintype

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.Assembly
open CoreLib CoreLib.FinSystem
open CoreLib.JetTheory (Term)
open CoreLib.JetTheory.TransferProp (numAtoms)
open CoreLib.JetTheory.Jet (VarT)

section Sec91
variable {L : Type} [ValLattice L]

private theorem spread_le_spread_add_spread4 (a a' b b' : L) :
    ModularVal.spread (a ⊔ b) (a' ⊔ b') ≤ ModularVal.spread a a' + ModularVal.spread b b' := by
  have h := ModularVal.spread_le_spread7 b b' a'
  rw [sup_comm b, sup_comm b'] at h
  linarith [ModularVal.le_add18 (a ⊔ b) (a' ⊔ b) (a' ⊔ b'), ModularVal.spread_le_spread7 a a' b]

private theorem spread_le_spread_add_spread3 (a a' b b' : L) :
    ModularVal.spread (a ⊓ b) (a' ⊓ b') ≤ ModularVal.spread a a' + ModularVal.spread b b' := by
  have h := ModularVal.spread_le_spread4 b b' a'
  rw [inf_comm b, inf_comm b'] at h
  linarith [ModularVal.le_add18 (a ⊓ b) (a' ⊓ b) (a' ⊓ b'), ModularVal.spread_le_spread4 a a' b]

private theorem spread_eq_rel {a b : L} (h : b ≤ a) : ModularVal.spread a b = ModularVal.rel a b := by
  rw [ModularVal.spread_eq_rel_add, ModularVal.rel2 h, add_zero]

end Sec91

theorem structImp2 : StructImpImpFactPrimeImpFactPrime := by
  intro _ len field35 imp2 p _ ι _ _ dep n a e σ S K hK
  obtain ⟨hK0, x2, -⟩ := field35 p ι dep n a e σ S
  have hb : (1 : ℝ) ≤ Fintype.card (VarT dep) := by exact_mod_cast S.sizes.blocks
  have hσ : 0 < σ := by
    have hn : (1 : ℝ) ≤ n := by exact_mod_cast S.sizes.order
    have ha : (3 : ℝ) ≤ a := S.sizes.tail.1
    have he : 0 < e := S.sizes.field32.1
    refine lt_of_lt_of_le ?_ S.sizes.field167
    have : (0 : ℝ) < Fintype.card (VarT dep) := by linarith
    have : (0 : ℝ) < n := by linarith
    have : (0 : ℝ) < a := by linarith
    positivity
  set P := fn110 (Fintype.card (VarT dep)) n a e σ
  set b : ℝ := (Fintype.card (VarT dep) : ℝ)
  set η : ℝ := 1 / (4 * σ)
  set e₀ : ℝ := (18 / 5 * b + 3 / 4) / σ
  have hη : 0 ≤ η := by positivity
  have he₀ : 0 ≤ e₀ := by positivity
  have h6 : ∀ x3 arg74, S.X.Alg P ≤ x3 → S.X.Alg P ≤ arg74 → x3 ≤ S.X.M P → arg74 ≤ S.X.M P →
      ModularVal.rel (S.Z.L.lift (x3 ⊔ arg74)) (S.Z.L.lift x3 ⊔ S.Z.L.lift arg74) ≤ 2 * η :=
    fun x3 arg74 hx hy x4 x5 =>
    ((len p (VarT dep) _ S.Ω S.Z.N _ η _ S.X.toStruct20 P S.Z.G (divPowOne p) S.Z.L x3 arg74 x4).1
      (hK0.trans hx) (hK0.trans hy) x5).2
  have key : ∀ x : Term (Constraint ι (ι → ℤ)), x.AllAtoms Pred6 →
      (S.X.Alg P ≤ x.eval (fn158 S.X.toStruct20 P) ∧ x.eval (fn158 S.X.toStruct20 P) ≤ S.X.M P) ∧
      x.eval S.Z.eqEq22 ≤ S.Z.L.lift (x.eval (fn158 S.X.toStruct20 P)) ∧
      ModularVal.spread (S.Z.L.lift (x.eval (fn158 S.X.toStruct20 P))) (x.eval S.Z.eqEq22) + 2 * η ≤
        (e₀ + 2 * η) * numAtoms x := by
    intro x hx
    induction x with
    | atom l =>
      have hl : S.X.Alg P ≤ fn158 S.X.toStruct20 P l ∧ fn158 S.X.toStruct20 P l ≤ S.X.M P := by
        cases l <;> exact ⟨le_sup_right, sup_le inf_le_left x2⟩
      refine ⟨hl, ?_⟩
      cases l with
      | t z T θ =>
        obtain ⟨hle, hrel⟩ := imp2 p ι dep n a e σ S z T θ hx
        refine ⟨hle, ?_⟩
        simp only [Term.eval, numAtoms, Nat.cast_one, mul_one]
        rw [spread_eq_rel hle]
        linarith
      | c ω γ =>
        refine ⟨le_rfl, ?_⟩
        simp only [Term.eval, numAtoms, Nat.cast_one, mul_one]
        rw [show S.Z.eqEq22 (.c ω γ) = S.Z.L.lift (fn158 S.X.toStruct20 P (.c ω γ)) from rfl,
          spread_eq_rel le_rfl, ModularVal.rel2 le_rfl]
        linarith
    | sup x y ihx ihy =>
      obtain ⟨⟨h8, x4⟩, h9, natDegreeLe⟩ := ihx hx.1
      obtain ⟨⟨x6, x5⟩, h10, natDegreeLe2⟩ := ihy hx.2
      have hmono : S.Z.L.lift (x.eval (fn158 S.X.toStruct20 P)) ⊔
          S.Z.L.lift (y.eval (fn158 S.X.toStruct20 P)) ≤
          S.Z.L.lift (x.eval (fn158 S.X.toStruct20 P) ⊔ y.eval (fn158 S.X.toStruct20 P)) :=
        sup_le (S.Z.L.mono le_sup_left) (S.Z.L.mono le_sup_right)
      refine ⟨⟨h8.trans le_sup_left, sup_le x4 x5⟩, (sup_le_sup h9 h10).trans hmono, ?_⟩
      have h₁ := h6 _ _ h8 x6 x4 x5
      rw [← spread_eq_rel hmono] at h₁
      have h₂ := spread_le_spread_add_spread4 (S.Z.L.lift (x.eval (fn158 S.X.toStruct20 P))) (x.eval S.Z.eqEq22)
        (S.Z.L.lift (y.eval (fn158 S.X.toStruct20 P))) (y.eval S.Z.eqEq22)
      have h₃ := ModularVal.le_add18
        (S.Z.L.lift (x.eval (fn158 S.X.toStruct20 P) ⊔ y.eval (fn158 S.X.toStruct20 P)))
        (S.Z.L.lift (x.eval (fn158 S.X.toStruct20 P)) ⊔ S.Z.L.lift (y.eval (fn158 S.X.toStruct20 P)))
        (x.eval S.Z.eqEq22 ⊔ y.eval S.Z.eqEq22)
      simp only [Term.eval, numAtoms, Nat.cast_add]
      linarith
    | inf x y ihx ihy =>
      obtain ⟨⟨h8, x4⟩, h9, natDegreeLe⟩ := ihx hx.1
      obtain ⟨⟨x6, x5⟩, h10, natDegreeLe2⟩ := ihy hx.2
      have hinf := S.Z.L.lift_inf (x.eval (fn158 S.X.toStruct20 P)) (y.eval (fn158 S.X.toStruct20 P))
        (hK0.trans x6)
      refine ⟨⟨le_inf h8 x6, inf_le_left.trans x4⟩, ?_, ?_⟩
      · simp only [Term.eval]
        rw [hinf]
        exact inf_le_inf h9 h10
      · have h₂ := spread_le_spread_add_spread3 (S.Z.L.lift (x.eval (fn158 S.X.toStruct20 P))) (x.eval S.Z.eqEq22)
          (S.Z.L.lift (y.eval (fn158 S.X.toStruct20 P))) (y.eval S.Z.eqEq22)
        simp only [Term.eval, numAtoms, Nat.cast_add]
        rw [hinf]
        linarith
  obtain ⟨hmem, hle, hd⟩ := key K hK
  refine ⟨hmem, hle, ?_⟩
  have hw : (e₀ + 2 * η) * numAtoms K ≤ numAtoms K * (5 * b / σ) := by
    rw [mul_comm]
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    have h : (18 / 5 * b + 3 / 4) / σ + 2 * (1 / (4 * σ)) = (18 / 5 * b + 5 / 4) / σ := by
      field_simp
      ring
    simp only [e₀, η]
    rw [h]
    exact (div_le_div_iff_of_pos_right hσ).2 (by linarith)
  rw [← spread_eq_rel hle]
  linarith

end Arithmetic2.Assembly
