module

public import Arithmetic.CoreLib.JetTheory.DimOfOneComapProdMem
public import Arithmetic.CoreLib.JetTheory.CardLeProdMul
import Arithmetic.CoreLib.LatticeSystemRelFintypeSubImp.RelToRealEqDimOf

@[expose] public section

open MeasureTheory
open scoped BigOperators
noncomputable section
namespace CoreLib.JetTheory.TransferProp.NSAbsDimOf
open FinSystem LatticeSystem

section Cube
variable {B : Type} [Fintype B]
def eqGt23 (B : Type) (x y : ℝ) : Set (B → ℝ) := Set.pi Set.univ fun _ => Set.Icc x y

omit [Fintype B] in
theorem mem_eqGt {x y : ℝ} {v : B → ℝ} : v ∈ eqGt23 B x y ↔ ∀ β, x ≤ v β ∧ v β ≤ y := by
  simp only [eqGt23, Set.mem_univ_pi, Set.mem_Icc]

theorem measurableSet_eqGt (x y : ℝ) : MeasurableSet (eqGt23 B x y) := .univ_pi fun _ => measurableSet_Icc

theorem real_eqGt_eq_sub {x y : ℝ} (h : x ≤ y) : volume.real (eqGt23 B x y) = (y - x) ^ Fintype.card B := by
  rw [eqGt23, Set.pi_univ_Icc, measureReal_def, Real.volume_Icc_pi_toReal (fun _ => h), Finset.prod_const,
    Finset.card_univ]
end Cube

variable {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ} (S : Struct47 dep)

abbrev fn130 (β : Jet.VarT dep) : ℝ := (S.p : ℝ) ^ β.1.2

theorem one_le22 (β : Jet.VarT dep) : 1 ≤ fn130 S β :=
  one_le_pow₀ (Nat.one_le_cast.2 S.hp.out.pos)

theorem mul_mul2 : 100 * Fintype.card (Jet.VarT dep) * S.P.ε + 100 * S.P.ε ≤ 1 := by linarith [S.ok.one12]

theorem zero_le_card_mul : 0 ≤ Fintype.card (Jet.VarT dep) * S.P.ε := mul_nonneg (Nat.cast_nonneg _) S.ok.ε_pos.le

theorem one12 : S.P.ε ≤ 1 / 100 := by linarith [mul_mul2 S, zero_le_card_mul S]

theorem mul_le16 : 100 * S.P.Δ ≤ S.P.N := by
  have := mul_le_mul_of_nonneg_right (one12 S) S.zero_lt20.le
  linarith [S.ok.eqMul]

theorem div_le_relDim_and {t d : Jet.VarT dep → ℕ} (h : d ∈ S.def6 t) (β : Jet.VarT dep) :
    t β / fn130 S β ≤ S.relDim d β ∧ S.relDim d β < t β / fn130 S β + 1 := by
  obtain ⟨low, high⟩ := S.mem_def_iff_div.1 h β
  refine ⟨low, high.trans_le ?_⟩
  rw [add_div]
  exact add_le_add le_rfl ((div_le_one (one_pos.trans_le (one_le22 S β))).2 (one_le22 S β))

def memVariableTheorem (a : ℝ) : Set (Jet.VarT dep → ℕ) := ⋃ t ∈ eq5 (fn130 S) a S.P.Δ, S.def6 t

variable {S} {a : ℝ}

theorem mem_memVariable_iff_exists {d : Jet.VarT dep → ℕ} : d ∈ memVariableTheorem S a ↔ ∀ β, ∃ t : ℕ, d β / S.p ^ S.field71 = t ∧
    a ≤ t / (S.p : ℝ) ^ β.1.2 ∧ t / (S.p : ℝ) ^ β.1.2 < a + S.P.Δ := by
  simp only [memVariableTheorem, Set.mem_iUnion, mem_iff2 (one_le22 S), exists_prop]
  exact ⟨fun ⟨t, ht, hd⟩ β => ⟨t β, hd β, ht β⟩, fun h => by
    choose t ht using h
    exact ⟨t, fun β => (ht β).2, fun β => (ht β).1⟩⟩

theorem le_relDim_and_relDim {d : Jet.VarT dep → ℕ} (h : d ∈ memVariableTheorem S a) (β : Jet.VarT dep) :
    a ≤ S.relDim d β ∧ S.relDim d β < a + S.P.Δ + 1 := by
  simp only [memVariableTheorem, Set.mem_iUnion, mem_iff2 (one_le22 S), exists_prop] at h
  obtain ⟨t, ht, hd⟩ := h
  have imp2 := div_le_relDim_and S hd β
  constructor <;> linarith [(ht β).1, (ht β).2]

theorem mem_memVariable {d : Jet.VarT dep → ℕ} (h : ∀ β, a + 1 ≤ S.relDim d β ∧ S.relDim d β < a + S.P.Δ) :
    d ∈ memVariableTheorem S a := by
  have own : d ∈ S.def6 fun β => d β / S.p ^ S.field71 := fun _ => rfl
  refine mem_memVariable_iff_exists.2 fun β => ⟨_, rfl, ?_⟩
  have imp2 := div_le_relDim_and S own β
  constructor <;> linarith [(h β).1, (h β).2]

theorem dimOf_aux_memVariable_eq {Z : S.m.N.Sub Unit} (h : S.m.a.G.Pred3 Z) :
    dimOf (Z ⊓ S.m.a.G.aux36 (memVariableTheorem S a)) = ∑ t ∈ eq5 (fn130 S) a S.P.Δ, dimOf (Z ⊓ S.fn237 t) :=
  h.dimOf_aux_mem_eq _ _ fun _ _ _ _ x2 => Set.disjoint_left.2 fun _ hd hd' =>
    x2 (funext fun β => (hd β).symm.trans (hd' β))

theorem dimOf_eq {E : Set (Def2 (Jet.VarT dep))} (hE : MeasurableSet E) :
    dimOf (S.X.C.cell E) = (fn61 (one11 dep) S.κ).real E := by
  rw [← S.X.law, ← S.X.C.measurableSetImpCell E hE, eq_dimOf]

theorem aux_memVariable_le_lift : S.m.a.G.aux36 (memVariableTheorem S a) ≤
    S.m.lift (S.X.C.cell (S.P.interAbsMem (eqGt23 _ (a - 2) (a + S.P.Δ + 3)))) := by
  refine S.m.a.G.le245 fun d hd => (S.m.auxLeLiftCellInterAbs d).trans (S.m.mono ?_)
  refine S.X.C.le174 (S.P.measurableSet_interAbs_set_def.inter ?_) (S.P.measurableSet_interAbs (measurableSet_eqGt _ _))
    (LE.le.eventuallySubset fun ω hω => ⟨hω.1.1, mem_eqGt.2 fun β => ?_⟩)
  · rw [Set.ofPred_forall]
    exact .iInter fun β => measurableSet_le
      (((measurable_pi_apply β).comp S.P.measurable_def_imp).sub_const _).abs measurable_const
  · have imp2 := abs_le.1 (hω.2 β)
    have x2 := le_relDim_and_relDim hd β
    constructor <;> linarith

theorem lift_cell_interAbs_eqGt : S.m.lift (S.X.C.cell (S.P.interAbsMem (eqGt23 _ (a + 3) (a + S.P.Δ - 3)))) ≤
    S.m.a.G.aux36 (memVariableTheorem S a) := by
  refine (S.m.field108 _ (S.P.measurableSet_interAbs (measurableSet_eqGt _ _))).trans (S.m.a.G.aux_le_aux ?_)
  rintro d ⟨ω, hω, hd⟩ -
  refine mem_memVariable fun β => ?_
  have imp2 := abs_le.1 (hd β)
  have h6 := mem_eqGt.1 hω.1.2 β
  constructor <;> linarith

theorem interAbs_eqGt_varT_dep (ha : 2 * S.P.Δ ≤ a) (ha' : a + S.P.Δ ≤ 2 * S.P.N) :
    S.P.interAbsMem (eqGt23 (Jet.VarT dep) (a + 3) (a + S.P.Δ - 3)) ⊆ S.P.interAbsZero := by
  refine fun ω hω => ⟨hω.1, fun β => ?_⟩
  have level := hω.1 β
  have h6 := mem_eqGt.1 hω.2 β
  simp only [Struct39.y, add2] at level h6
  constructor <;> linarith [S.le235, S.ok.mulLe2, S.zero_lt20]

theorem dimOf_le_dimOf_lift {E : Set (Def2 (Jet.VarT dep))} (hE : MeasurableSet E) (h : E ⊆ S.P.interAbsZero) :
    (fn61 (one11 dep) S.κ).real E ≤ dimOf (S.m.lift (S.X.C.cell E)) := by
  have dimOfUnitInclude : E ∩ S.P.absLeAddAndZero = E := Set.inter_eq_left.2 fun ω hω β => ⟨((h hω).1 β).1, ((h hω).2 β).1⟩
  have h8 : E ∩ (S.P.absLeAddAndZero \ S.P.interAbsZero) = ∅ := Set.eq_empty_of_forall_notMem fun ω hω => hω.2.2 (h hω.1)
  have := S.m.dimOfLeDimOf (S.X.C.cell E)
  rwa [Struct20.M, Struct20.fn272, ← S.X.C.measurableSetImpMeasurableSet _ _ hE S.P.measurableSet_absLe_set_def2,
    ← S.X.C.measurableSetImpMeasurableSet _ _ hE (S.P.measurableSet_absLe_set_def2.diff S.P.measurableSet_interAbs_set_def), dimOfUnitInclude, h8, S.X.C.cell_empty_eq_bot, dimOf_bot_sub_eq,
    sub_zero, dimOf_eq hE] at this

theorem dimOf_lift_le_dimOf {E : Set (Def2 (Jet.VarT dep))} (hE : MeasurableSet E) : dimOf (S.m.lift (S.X.C.cell E)) ≤
    (fn61 (one11 dep) S.κ).real E + S.P.ε ^ 2 * (S.P.r * S.P.Δ ^ Fintype.card (Jet.VarT dep)) := by
  have h₁ := S.m.dimOfLe (S.X.C.cell E)
  have h₂ : dimOf (S.X.C.cell E ⊓ S.X.M S.P) ≤ dimOf (S.X.C.cell E) := dimOf_le_dimOf2 inf_le_left
  linarith [zero_le_dimOf (S.X.C.cell E ⊓ S.X.fn272 S.P), dimOf_eq (S := S) hE]

theorem dimOf_aux_memVariable_le (ha : 2 * S.P.Δ ≤ a) (ha' : a + S.P.Δ ≤ 2 * S.P.N) : dimOf (S.m.a.G.aux36 (memVariableTheorem S a)) ≤
    (1 + (13 * Fintype.card (Jet.VarT dep) + 1) * S.P.ε) * (S.P.r * S.P.Δ ^ Fintype.card (Jet.VarT dep)) := by
  have hΔ := S.le235
  have hb := mul_mul2 S
  have hb₀ := zero_le_card_mul S
  have hε := S.ok.ε_pos
  have flat := (abs_le.1 (S.ok.setImpMeasurableSetImpMem (eqGt23 _ (a - 2) (a + S.P.Δ + 3)) (measurableSet_eqGt _ _) fun x hx β => by
    constructor <;> linarith [(mem_eqGt.1 hx β).1, (mem_eqGt.1 hx β).2, mul_le16 S])).2
  have side : (S.P.Δ + 5) ^ Fintype.card (Jet.VarT dep) ≤ _ :=
    add_pow_le_one (ε := S.P.ε) (by linarith) (by norm_num) hε.le (by linarith [S.ok.le24]) (by linarith)
  rw [real_eqGt_eq_sub (by linarith), show a + S.P.Δ + 3 - (a - 2) = S.P.Δ + 5 by ring] at flat
  have len := (dimOf_le_dimOf2 (aux_memVariable_le_lift (a := a))).trans (dimOf_lift_le_dimOf (S.P.measurableSet_interAbs (measurableSet_eqGt _ _)))
  have hX : 0 ≤ S.P.r * S.P.Δ ^ Fintype.card (Jet.VarT dep) := mul_nonneg S.ok.r_pos.le (pow_nonneg (by linarith) _)
  have h₁ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left side S.ok.r_pos.le)
    (show 0 ≤ 1 + 10 * Fintype.card (Jet.VarT dep) * S.P.ε by linarith)
  have h₂ : (1 + 10 * Fintype.card (Jet.VarT dep) * S.P.ε) * (1 + 2 * Fintype.card (Jet.VarT dep) * S.P.ε) + S.P.ε ^ 2 ≤
      1 + (13 * Fintype.card (Jet.VarT dep) + 1) * S.P.ε := by nlinarith
  linarith [mul_le_mul_of_nonneg_right h₂ hX]

theorem one_sub_mul_card (ha : 2 * S.P.Δ ≤ a) (ha' : a + S.P.Δ ≤ 2 * S.P.N) :
    (1 - (13 * Fintype.card (Jet.VarT dep) + 1) * S.P.ε) * (S.P.r * S.P.Δ ^ Fintype.card (Jet.VarT dep)) ≤
      dimOf (S.m.a.G.aux36 (memVariableTheorem S a)) := by
  have hΔ := S.le235
  have hb := mul_mul2 S
  have hb₀ := zero_le_card_mul S
  have hε := S.ok.ε_pos
  have flat := (abs_le.1 (S.ok.setImpMeasurableSetImpMem (eqGt23 _ (a + 3) (a + S.P.Δ - 3)) (measurableSet_eqGt _ _) fun x hx β => by
    constructor <;> linarith [(mem_eqGt.1 hx β).1, (mem_eqGt.1 hx β).2, mul_le16 S])).1
  have side : _ ≤ (S.P.Δ - 6) ^ Fintype.card (Jet.VarT dep) :=
    one_sub_mul_pow (ε := S.P.ε) _ (by linarith) (by linarith) (by linarith [S.ok.le24])
  rw [real_eqGt_eq_sub (by linarith), show a + S.P.Δ - 3 - (a + 3) = S.P.Δ - 6 by ring] at flat
  have len := (dimOf_le_dimOf_lift (S.P.measurableSet_interAbs (measurableSet_eqGt _ _)) (interAbs_eqGt_varT_dep ha ha')).trans
    (dimOf_le_dimOf2 lift_cell_interAbs_eqGt)
  have hX : 0 ≤ S.P.r * S.P.Δ ^ Fintype.card (Jet.VarT dep) := mul_nonneg S.ok.r_pos.le (pow_nonneg (by linarith) _)
  have h₁ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left side S.ok.r_pos.le)
    (show 0 ≤ 1 - 10 * Fintype.card (Jet.VarT dep) * S.P.ε by linarith)
  have h₂ : 1 - (13 * Fintype.card (Jet.VarT dep) + 1) * S.P.ε ≤
      (1 - 10 * Fintype.card (Jet.VarT dep) * S.P.ε) * (1 - Fintype.card (Jet.VarT dep) * S.P.ε) := by nlinarith
  linarith [mul_le_mul_of_nonneg_right h₂ hX]

end CoreLib.JetTheory.TransferProp.NSAbsDimOf
