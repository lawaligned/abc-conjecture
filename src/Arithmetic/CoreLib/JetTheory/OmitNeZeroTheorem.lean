module
public import Arithmetic.CoreLib.JetTheory.StructEqGtSpan
public import Arithmetic.CoreLib.ModP.ISupAlongEqGtStep
public import Arithmetic.CoreLib.ModP.Isometry
import Arithmetic.CoreLib.JetTheory.OrAtSpanAbs
import all Arithmetic.CoreLib.ModP.Isometry

@[expose] public section
open scoped NNReal BigOperators
noncomputable section
namespace CoreLib.JetTheory
open MetricCone ModP
variable {p m : ℕ} [Fact p.Prime]

theorem unit_eq_of_exists_finSystem {M : FinSystem.{0} (Fbar p)} {κ : ℝ} {ζ : Struct50 p m → M.F} (h : MassTotal m κ ζ)
    (inv : NSDependsOnRV.FintypeMatrixImpDimOfEq (fun N : {N : Struct50 p m // OrAtTopDef N} => ζ N.1) fun (g : fn85 p m) N => ⟨eqEq9 g N.1, N.2.eqEq9 g⟩)
    (leAddOne : ∀ l j, j ≤ m + 1 → ∃ o, RFiltration.Opposite (ζ (addMul (ModP.absEqGt (1 : fn85 p m) l) j)) o ∧
      ∀ N, (∃ j' ≤ j, N = addMul (ModP.absEqGt (1 : fn85 p m) l) j') ∨ AndLeOr 1 l N →
        RFiltration.Pred64 (ζ (addMul (ModP.absEqGt (1 : fn85 p m) l) j)) o (ζ N)) :
    ∃ (Ω : FinSystem.{0} (Fbar p)) (X : ActSysActionStruct m Ω κ) (φ : Ω.toLatticeSystem.Hom M.toLatticeSystem) (hφ : FinSystem.FintypeSubDimOf φ),
      ∀ N, OrAtTopDef N → FinSystem.fn101 φ (hφ Unit) (X.ζ N) = ζ N := by
  classical
  obtain ⟨Ω, φ, hφ, a, x₀, mass, hx, move⟩ := NSDependsOnRV.dimOf_eq_app_eq_dimOf_sysAction_imp
    (σ := fun (g : fn85 p m) (N : {N : Struct50 p m // OrAtTopDef N}) => ⟨eqEq9 g N.1, N.2.eqEq9 g⟩)
    (fun N => Subtype.ext (eqEq_one_eq N.1)) (fun g g' N => Subtype.ext (eqEq_mul_eq_eqEq g g' N.1)) inv
    (o := ⟨⊥, .inl Submodule.fg_bot⟩) fun g => by simpa only [eqEq_bot_struct_eq] using h.bot
  let f3 : Struct50 p m → Ω.F := fun N => if hN : OrAtTopDef N then x₀ ⟨N, hN⟩ else 0
  have h6 : ∀ {N} (hN : OrAtTopDef N), f3 N = x₀ ⟨N, hN⟩ := fun hN => dite_eq_left hN
  have e : ∀ N, OrAtTopDef N → FinSystem.fn101 φ (hφ Unit) (f3 N) = ζ N := fun N hN => by rw [h6 hN, hx]
  have field157 : ∀ g N, OrAtTopDef N → a.unit2 g (f3 N) = f3 (eqEq9 g N) := fun g N hN => by
    rw [h6 hN, h6 (hN.eqEq9 g), move]
  refine ⟨Ω, ⟨⟨a.toSysAction, a.dimOf⟩, f3, h.pull φ (hφ Unit) e mass, field157, fun g l j hj => ?_⟩, φ, hφ, e⟩
  have dimOf : FinSystem.FintypeSubDimOf (φ.comp (a.hom g⁻¹)) := FinSystem.FintypeSubDimOf.comp (a.dimOf g⁻¹) hφ
  have back : ∀ N, OrAtTopDef N → FinSystem.fn101 (φ.comp (a.hom g⁻¹)) (dimOf Unit) (f3 N) = ζ (eqEq9 g⁻¹ N) := fun N hN => by
    rw [← e _ (hN.eqEq9 g⁻¹), ← field157 g⁻¹ N hN]
    rfl
  have line : ∀ i, eqEq9 g⁻¹ (addMul (ModP.absEqGt g l) i) = addMul (ModP.absEqGt (1 : fn85 p m) l) i := fun i => by
    rw [eqEq_addMul_eq_addMul, ← inv_mul_cancel g]
    rfl
  obtain ⟨o, opposite2, pred5⟩ := leAddOne l j hj
  refine ⟨M, φ.comp (a.hom g⁻¹), dimOf, o, by rwa [back _ (.inl (addMul4 _ _)), line], fun N hN => ?_⟩
  rw [back _ (.inl (addMul4 _ _)), line]
  rcases hN with ⟨i, hi, rfl⟩ | hN
  · rw [back _ (.inl (addMul4 _ _)), line]
    exact pred5 _ (.inl ⟨i, hi, rfl⟩)
  · rw [back _ hN.orAt]
    exact pred5 _ (.inr (by simpa only [inv_mul_cancel] using hN.eqEq9 g⁻¹))

variable [NeZero p] {W : ModPSystem p} (c : Core W) {n : ℕ}

def omitNeZeroTheorem (ζ : NSAbsFinEq.Struct71 c.W' n) : NSAbsFinEq.Struct71 W n := fun E a => c.fn271 (ζ E a)

omit [NeZero p] in
private theorem omitNe_eq (ζ : NSAbsFinEq.Struct71 c.W' n) {σ : Type} [Fintype σ] (E : σ → Omega → ZMod (p ^ n)) (a) :
    omitNeZeroTheorem c ζ E a = c.fn271 (ζ E a) := rfl

omit [NeZero p] in
private theorem comp_dimOf_unit_eq {Ω : FinSystem.{0} (Fbar p)} {φ : Ω.toLatticeSystem.Hom c.W'.M.toLatticeSystem} (h : FinSystem.FintypeSubDimOf φ) (x : Ω.F) :
    FinSystem.fn101 (c.φ.comp φ) (h.comp c.dimOf Unit) x = c.fn271 (FinSystem.fn101 φ (h Unit) x) := RFiltration.ext rfl

omit [NeZero p] in
private theorem eq558 (l : ℝ≥0) {Γ : Type} {Z : Omega → Γ} (h : Loc Z) : c.fn271 (NSAbsFinEq.fn225 c.W' l Z) = NSAbsFinEq.fn225 W l Z :=
  (c.smul_eq_smul43 l (ofRV c.W' Z)).trans (congrArg (l • ·) (c.ofRV_eq_ofRV2 h))

theorem addFintype_omitNe {ζ : NSAbsFinEq.Struct71 c.W' n} {κ κ₁ : ℝ} {l : ℝ≥0} (h : NSAbsFinEq.AddFintypeDecidableEq ζ κ κ₁ l) :
    NSAbsFinEq.AddFintypeDecidableEq (omitNeZeroTheorem c ζ) κ κ₁ l where
  add E a b hE := by rw [omitNe_eq, omitNe_eq, omitNe_eq, h.add E a b hE, c.eq539]
  smul E t a hE := by rw [omitNe_eq, omitNe_eq, h.smul E t a hE, c.smul_eq_smul43]
  gram E a b hE := by rw [omitNe_eq, omitNe_eq, (c.inner__eq_inner__and _ _).1, h.gram E a b hE]
  sub E i a hE h0 := by rw [omitNe_eq, omitNe_eq, h.sub E i a hE h0]
  field157 E a g hE := by rw [omitNe_eq, omitNe_eq, ← c.smulEqSmul3, h.field157 E a g hE]
  eq_gt E a α γ β χ ne hβ hE hl := by rw [omitNe_eq, omitNe_eq, h.eq_gt E a α γ β χ ne hβ hE hl]
  omegaImpZModPowOmega E Z f a hE eqGt5 ha := by
    rw [omitNe_eq, omitNe_eq, ← eq558 c l eqGt5.2.1, ← c.eq539, ← c.eq539, h.omegaImpZModPowOmega E Z f a hE eqGt5 ha]
  mod E E' a hE h6 := by
    rw [omitNe_eq, omitNe_eq, c.isometry3.dist_eq]
    exact h.mod E E' a hE h6
  omegaImpZMod E Z a hE eqGt5 := by
    rw [omitNe_eq, ← eq558 c 1 (hE.1.paired eqGt5.2.1), (c.inner__eq_inner__and _ _).1, h.omegaImpZMod E Z a hE eqGt5]
  fintypeDecidableEqImpOmegaImp2 E a _ := (c.mem_range_iff_stepMem _).1 ⟨_, rfl⟩
  prod E Z a b y y' hE eqGt5 hy hy' := by
    obtain ⟨x, hx, rfl⟩ := c.andDepends_iff_exists_andDepends.1 hy
    obtain ⟨x', hx', rfl⟩ := c.andDepends_iff_exists_andDepends.1 hy'
    rw [omitNe_eq, omitNe_eq, ← c.eq539, ← c.eq539, c.isometry3.dist_eq, c.isometry3.dist_eq,
      c.isometry3.dist_eq, h.prod E Z a b x x' hE eqGt5 hx hx']
  mean E a hE := by rw [omitNe_eq, (c.lawOn_eq_lawOn_and _).2, h.mean E a hE]
  tail E a A hE := by
    rw [omitNe_eq, ← c.aux_eq_aux10, c.isometry3.dist_eq, (c.inner__eq_inner__and _ 0).2]
    exact h.tail E a A hE

private def eqCompDimOf {ζ : NSAbsFinEq.Struct71 c.W' n} {κ : ℝ} {σ : Type} {j : σ → ℕ} {E : σ × Bool → Omega → ZMod (p ^ n)}
    (b : ImpFinSystemZero ζ κ j E) : ImpFinSystemZero (omitNeZeroTheorem c ζ) κ j E where
  Ω := b.Ω
  X := b.X
  φ β := c.φ.comp (b.φ β)
  dimOf β := (b.dimOf β).comp c.dimOf
  neImpImp β β' N N' ne hN hN' := by
    rw [comp_dimOf_unit_eq c (b.dimOf β), comp_dimOf_unit_eq c (b.dimOf β'), (c.inner__eq_inner__and _ _).1, b.neImpImp β β' N N' ne hN hN']
  zModPowFin β y i hi := by rw [comp_dimOf_unit_eq c (b.dimOf β), b.zModPowFin β y i hi, omitNe_eq]
  finLeImp β i hi := by rw [comp_dimOf_unit_eq c (b.dimOf β), b.finLeImp β i hi, omitNe_eq]

theorem Struct18.fn271 {ζ : NSAbsFinEq.Struct71 c.W' n} {κ : ℝ} (h : Struct18 ζ κ) : Struct18 (omitNeZeroTheorem c ζ) κ where
  pos := h.pos
  zeta := let ⟨κ₁, l, z⟩ := h.zeta; ⟨κ₁, l, addFintype_omitNe c z⟩
  normal E a hE := (pred_iff_pred2 c.φ (c.dimOf Unit)).2 (h.normal E a hE)
  blocks j E hj hE := (h.blocks j E hj hE).map (eqCompDimOf c)

end CoreLib.JetTheory
