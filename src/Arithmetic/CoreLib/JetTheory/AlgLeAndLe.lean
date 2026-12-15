module

public import Arithmetic.CoreLib.JetTheory.NumAtoms
public import Arithmetic.CoreLib.JetTheory.SpreadPowOneZeroEqDefImp
public import Arithmetic.CoreLib.JetTheory.AbsDimOfSubDiv
public import Arithmetic.CoreLib.JetTheory.FinrankSubFinrank

@[expose] public section

open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
noncomputable section
namespace CoreLib.JetTheory.TransferProp
open FinSystem LatticeSystem

variable {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ}

def Struct47.Pair (S : Struct47 dep) (Z : S.Ω.Sub Unit) (b : Submodule (Fpbar S.p) (Jet.TruncDual S.p dep (Fpbar S.p) S.P.N)) : Prop :=
  (∃ z T θ, (fn216 dep T).Nonempty ∧ Z = S.eqGtOneDepZero z T θ ∧ b = S.annihDepFpbarVanishAtDep z T θ) ∨
  ∃ (ω : ι → ℝ≥0) (γ : ℝ), (∀ l, ω l ≤ 1) ∧ (∃ β : Jet.VarT dep, 1 / 2 ≤ ω β.1.1) ∧ Z = S.zeroEqGtOneAlg ω γ ∧ b = S.annihDepFpbar ω γ
private theorem eval_eq_gt_eq {L L' α : Type} [Lattice L] [Lattice L'] {g : L → L'} (sup : ∀ a b, g (a ⊔ b) = g a ⊔ g b)
    (inf : ∀ a b, g (a ⊓ b) = g a ⊓ g b) (b : α → L) (x : Term α) : (x.eval fun a => g (b a)) = g (x.eval b) := by
  induction x with
  | atom a => rfl
  | sup x y ih ih' => simp only [Term.eval, ih, ih', sup]
  | inf x y ih ih' => simp only [Term.eval, ih, ih', inf]

namespace Struct47
variable (S : Struct47 dep) (t : Jet.VarT dep → ℕ) (b b' : Submodule (Fpbar S.p) (Jet.TruncDual S.p dep (Fpbar S.p) S.P.N))
private theorem defImp_eq_defImp : S.defImp t (b ⊔ b') = S.defImp t b ⊔ S.defImp t b' := by
  rw [defImp, Submodule.map_sup, eq513, defImp, defImp]
private theorem defImp_eq_defImp2 : S.defImp t (b ⊓ b') = S.defImp t b ⊓ S.defImp t b' := by
  rw [defImp, Submodule.map_inf _ S.h.bas.equivFun.injective, eq409, defImp, defImp]
private theorem dimOf_defImp_eq_finrank_fpbar_mul_dimOf : dimOf (S.defImp t b) = Module.finrank (Fpbar S.p) b * dimOf (S.fn237 t) := by
  rw [defImp, dimOf_eq_mul_dimOf2, LinearEquiv.finrank_map_eq]
private theorem finrank_truncDual_dep_eq_dep :
    Module.finrank (Fpbar S.p) (Jet.TruncDual S.p dep (Fpbar S.p) S.P.N) = Fintype.card (One3 S.p dep S.P.N) :=
  Module.finrank_eq_card_basis S.h.bas
private theorem card2 : 0 < Fintype.card (One3 S.p dep S.P.N) :=
  Fintype.card_pos_iff.2 ⟨⟨0, by simpa [Jet.weightEqGt] using S.zero_lt20⟩⟩
private theorem zero_le_finrankSub_and : 0 ≤ finrankSubFinrank b b' ∧ finrankSubFinrank b b' ≤ Fintype.card (One3 S.p dep S.P.N) := by
  have := S.h.bas.finiteDimensional_of_finite
  have low : (Module.finrank (Fpbar S.p) b' : ℝ) ≤ Module.finrank (Fpbar S.p) ↥(b ⊔ b') :=
    Nat.cast_le.2 (Submodule.finrank_mono le_sup_right)
  have high : (Module.finrank (Fpbar S.p) ↥(b ⊔ b') : ℝ) ≤ Fintype.card (One3 S.p dep S.P.N) :=
    Nat.cast_le.2 ((Submodule.finrank_le _).trans_eq S.finrank_truncDual_dep_eq_dep)
  rw [finrankSubFinrank]
  constructor <;> linarith [Nat.cast_nonneg (α := ℝ) (Module.finrank (Fpbar S.p) b')]
private theorem aux427 {e : ℝ} (total : |Fintype.card (One3 S.p dep S.P.N) * dimOf (S.fn237 t) - S.X.relAlgDef S.P| ≤ e) :
    |finrankSubFinrank b b' * dimOf (S.fn237 t) -
      S.X.relAlgDef S.P * (finrankSubFinrank b b' / Module.finrank (Fpbar S.p) (Jet.TruncDual S.p dep (Fpbar S.p) S.P.N))| ≤ e := by
  have pos : (0 : ℝ) < Fintype.card (One3 S.p dep S.P.N) := Nat.cast_pos.2 S.card2
  obtain ⟨low, high⟩ := S.zero_le_finrankSub_and b b'
  have factor : finrankSubFinrank b b' * dimOf (S.fn237 t) - S.X.relAlgDef S.P * (finrankSubFinrank b b' / Fintype.card (One3 S.p dep S.P.N)) =
      finrankSubFinrank b b' / Fintype.card (One3 S.p dep S.P.N) *
        (Fintype.card (One3 S.p dep S.P.N) * dimOf (S.fn237 t) - S.X.relAlgDef S.P) := by
    field_simp
  rw [S.finrank_truncDual_dep_eq_dep, factor, abs_mul, abs_of_nonneg (div_nonneg low pos.le)]
  exact (mul_le_of_le_one_left (abs_nonneg _) ((div_le_one pos).2 high)).trans total
end Struct47

theorem Struct47.rel_eval_eq_gt (S : Struct47 dep) (t : Jet.VarT dep → ℕ) {α : Type}
    (b : α → Submodule (Fpbar S.p) (Jet.TruncDual S.p dep (Fpbar S.p) S.P.N)) (x y : Term α) :
    ModularVal.rel (x.eval fun a => S.defImp t (b a)) (y.eval fun a => S.defImp t (b a)) =
      finrankSubFinrank (x.eval b) (y.eval b) * dimOf (S.fn237 t) := by
  rw [eval_eq_gt_eq (S.defImp_eq_defImp t) (S.defImp_eq_defImp2 t), eval_eq_gt_eq (S.defImp_eq_defImp t) (S.defImp_eq_defImp2 t), ModularVal.rel_eq_sub, ← S.defImp_eq_defImp,
    eq_dimOf, eq_dimOf, S.dimOf_defImp_eq_finrank_fpbar_mul_dimOf, S.dimOf_defImp_eq_finrank_fpbar_mul_dimOf, finrankSubFinrank, sub_mul]

private theorem ExistsZeroLeAndZero.eq_gt_and {Q Q' : Struct47 dep → ℝ → Prop} (h : ExistsZeroLeAndZero dep Q) (h' : ExistsZeroLeAndZero dep Q')
    (mono : ∀ S C C', C ≤ C' → Q S C → Q S C') (mono' : ∀ S C C', C ≤ C' → Q' S C → Q' S C') :
    ExistsZeroLeAndZero dep fun S C => Q S C ∧ Q' S C := by
  obtain ⟨C, ε₀, hC, hε, h⟩ := h
  obtain ⟨C', h6, -, hε', h'⟩ := h'
  exact ⟨max C C', min ε₀ h6, le_max_of_le_left hC, lt_min hε hε', fun S hS =>
    ⟨mono S _ _ (le_max_left ..) (h S (hS.trans (min_le_left ..))),
      mono' S _ _ (le_max_right ..) (h' S (hS.trans (min_le_right ..)))⟩⟩

private theorem Struct47.mul_relAlg_le_mul (S : Struct47 dep) {C C' : ℝ} (h : C ≤ C') :
    C * S.P.ε * S.X.relAlgDef S.P ≤ C' * S.P.ε * S.X.relAlgDef S.P := by
  gcongr
  exacts [S.zero_lt_relAlg.le, S.ok.ε_pos.le]

private theorem alg_le_and_le (dep : ι → ℕ) (C₀ : ℝ) : ExistsZeroLeAndZero dep fun S C => ∀ t, S.GeneralPosition t C₀ → ∀ Z b, S.Pair Z b →
    (S.X.Alg S.P ≤ Z ∧ Z ≤ S.X.M S.P) ∧ ModularVal.spread (S.powOneComapLift t Z) (S.defImp t b) ≤ C * S.P.ε * S.X.relAlgDef S.P := by
  obtain ⟨C, ε₀, hC, hε, h⟩ := (spread_powOne_eqGt_defImp dep C₀).eq_gt_and (spread_powOne_zeroEq_defImp dep C₀)
    (fun S _ _ le h t ht z T θ hT => (h t ht z T θ hT).trans (S.mul_relAlg_le_mul le))
    (fun S _ _ le h t ht ω γ h₁ h₂ => (h t ht ω γ h₁ h₂).trans (S.mul_relAlg_le_mul le))
  refine ⟨C, ε₀, hC, hε, fun S hS t ht Z b pair => ?_⟩
  rcases pair with ⟨z, T, θ, hT, rfl, rfl⟩ | ⟨ω, γ, h₁, h₂, rfl, rfl⟩
  · exact ⟨S.alg_le_eqGt_and z T θ, (h S hS).1 t ht z T θ hT⟩
  · exact ⟨S.alg_le_zeroEq_and ω γ, (h S hS).2 t ht ω γ h₁ h₂⟩

theorem of_existsZero_eq2 (dep : ι → ℕ) : ExistsZeroLeAndZero dep fun S C => ∀ (α : Type) (Z : α → S.Ω.Sub Unit) b (x y : Term α),
    (x.AllAtoms fun a => S.Pair (Z a) (b a)) → (y.AllAtoms fun a => S.Pair (Z a) (b a)) →
    |ModularVal.rel (x.eval Z) (y.eval Z) - S.X.relAlgDef S.P * (finrankSubFinrank (x.eval b) (y.eval b) /
      Module.finrank (Fpbar S.p) (Jet.TruncDual S.p dep (Fpbar S.p) S.P.N))| ≤ C * (numAtoms x + numAtoms y) * S.P.ε * S.X.relAlgDef S.P := by
  obtain ⟨C₀, ε₀, -, hε₀, gen⟩ := aux228 dep
  obtain ⟨C, ε₁, hC, hε₁, h⟩ := (((alg_le_and_le dep C₀).eq_gt_and (of_existsZero_eq dep C₀)
    (fun S _ _ le h t ht Z b pair => ⟨(h t ht Z b pair).1, (h t ht Z b pair).2.trans (S.mul_relAlg_le_mul le)⟩)
    fun S _ _ le h t ht Z h₁ h₂ => (h t ht Z h₁ h₂).trans (S.mul_relAlg_le_mul le)).eq_gt_and (fn20 dep C₀)
    (fun S _ _ le h => ⟨fun t ht Z b pair => ⟨(h.1 t ht Z b pair).1, (h.1 t ht Z b pair).2.trans (S.mul_relAlg_le_mul le)⟩,
      fun t ht Z h₁ h₂ => (h.2 t ht Z h₁ h₂).trans (S.mul_relAlg_le_mul le)⟩)
    fun S _ _ le h t ht => (h t ht).trans (S.mul_relAlg_le_mul le))
  refine ⟨6 * C, min ε₀ ε₁, by positivity, lt_min hε₀ hε₁, fun S hS α Z b x y hx hy => ?_⟩
  obtain ⟨t, ht⟩ := gen S (hS.trans (min_le_left ..))
  obtain ⟨⟨eqGt7, addMul_mul_add_one⟩, mass⟩ := h S (hS.trans (min_le_right ..))
  have fn129 := aux300 (f := S.powOneComapLift t) (b := fun a => S.defImp t (b a)) (fun Z _ => S.powOne_eq_powOne t Z) (addMul_mul_add_one t ht)
    (hx.mono fun a => eqGt7 t ht _ _) (hy.mono fun a => eqGt7 t ht _ _)
  have h6 := S.aux427 t (x.eval b) (y.eval b) (mass t ht)
  have err : 0 ≤ C * S.P.ε * S.X.relAlgDef S.P := (abs_nonneg _).trans h6
  have size : (1 : ℝ) ≤ numAtoms x + numAtoms y := by exact_mod_cast (one_le_numAtoms x).trans (Nat.le_add_right ..)
  rw [S.rel_eval_eq_gt] at fn129
  calc _ ≤ _ := abs_sub_le _ (finrankSubFinrank (x.eval b) (y.eval b) * dimOf (S.fn237 t)) _
    _ ≤ 5 * (numAtoms x + numAtoms y) * (C * S.P.ε * S.X.relAlgDef S.P) + (numAtoms x + numAtoms y) * (C * S.P.ε * S.X.relAlgDef S.P) :=
      add_le_add fn129 (h6.trans (le_mul_of_one_le_left err size))
    _ = _ := by ring

end CoreLib.JetTheory.TransferProp
