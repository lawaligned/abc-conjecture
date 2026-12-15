module

public import Arithmetic.CoreLib.ImpMonotoneLe.NonemptyZeroImp
public import Arithmetic.CoreLib.ImpSubUnitImpIsom.Tow961244EqFin

@[expose] public section

open Filter Topology
open scoped ENNReal
noncomputable section
namespace CoreLib
universe u
open LatticeSystem LatticeSystem.Sub AbsGenUnit

namespace LatticeSystem.Sub
variable {R : Type} [CommRing R] {M : LatticeSystem.{u} R} {ρ κ κ' : Type} [Fintype ρ] [Fintype κ] [Fintype κ']

theorem fromCols_elim_eq2 (v : Matrix ρ κ R) (v' : Matrix ρ κ' R) (U : κ → M.Sub Unit) (U' : κ' → M.Sub Unit) :
    fn46 (Matrix.fromCols v v') (Sum.elim U U') = fn46 v U ⊔ fn46 v' U' := by
  rw [fn46, ← Finset.univ_disjSum_univ, Finset.sup_disjSum]
  rfl

theorem eq_gt_eq11 (v : Matrix ρ κ R) (U U' : κ → M.Sub Unit) :
    fn46 v (fun i => U i ⊔ U' i) = fn46 v U ⊔ fn46 v U' := by
  rw [eq_piProd_map_unit, eq_piProd_map_unit, eq_piProd_map_unit, piProd_eq_gt_eq]
  exact Sub.map3 _ _ _

theorem eq_gt_eq_pow {v : Matrix ρ κ R} (h : ExistsEq v) (V : M.Sub Unit) : fn46 v (fun _ => V) = V.pow ρ := by
  have hpi : piProd (fun _ : κ => V) = V.pow (Unit × κ) :=
    eq213 fun x => by simp only [mem_piProd_one_iff_eq_gt, mem_one_iff_eq_gt_mem, Prod.forall, Unique.forall_iff]
  obtain ⟨s, hs⟩ := h
  rw [eq_piProd_map_unit, hpi]
  refine pow_map_eq_pow ⟨fun p j => s p.2 j, fun j j' => Eq.trans ?_ (hs j j')⟩ V
  exact (Fintype.sum_prod_type _).trans (Fintype.sum_unique _)
end LatticeSystem.Sub

namespace ImpMonotoneLe
variable {T : Type} [Preorder T] {τ : ImpMonotoneLe T}

def oneSubNamespace (τ : ImpMonotoneLe T) (ϑ : ℝ) (p : T × ℝ) : T × ℝ := (τ.sh ϑ p.1, p.2 - ϑ)

namespace ZeroImpSub
variable (R : τ.ZeroImpSub) {ρ κ : Type} [Fintype ρ] [Fintype κ]

def Alg (φ : ℝ) : R.N.toLatticeSystem.Sub Unit := R.U (τ.sh (-φ) τ.o)
def eq49 (p : T × ℝ) : R.N.toLatticeSystem.Sub Unit := R.U p.1 ⊔ R.Alg p.2

theorem eq_add11 (ϑ h6 : ℝ) (l : T) : R.U (τ.sh h6 (τ.sh ϑ l)) = R.U (τ.sh (ϑ + h6) l) :=
  le_antisymm (R.mono (τ.add_add ϑ h6 l).1) (R.mono (τ.add_add ϑ h6 l).2)

theorem zero_eq9 (l : T) : R.U (τ.sh 0 l) = R.U l :=
  le_antisymm (R.mono (τ.zero8 l)) (R.mono (τ.leLe 0 le_rfl l))

theorem alg_sub_eq_sub (φ ϑ : ℝ) : R.Alg (φ - ϑ) = R.U (τ.sh ϑ (τ.sh (-φ) τ.o)) := by
  rw [eq_add11, Alg, neg_sub, sub_eq_neg_add]

theorem antitone_alg : Antitone R.Alg := fun φ φ' h => by
  have := R.mono (τ.leLe (φ' - φ) (sub_nonneg.2 h) (τ.sh (-φ') τ.o))
  rwa [← alg_sub_eq_sub, sub_sub_cancel] at this

theorem oneSub_eq_one_alg (ϑ : ℝ) (p : T × ℝ) : R.eq49 (τ.oneSubNamespace ϑ p) = R.U (τ.sh ϑ p.1) ⊔ R.Alg (p.2 - ϑ) := rfl

theorem oneSub_zero_eq_alg (ϑ : ℝ) : R.eq49 (τ.oneSubNamespace ϑ (τ.o, 0)) = R.Alg (-ϑ) := by
  rw [oneSub_eq_one_alg, zero_sub, Alg, neg_neg, sup_idem]

theorem zero_eq_alg_zero : R.eq49 (τ.o, 0) = R.Alg 0 := by
  rw [eq49, Alg, neg_zero, zero_eq9, sup_idem]

theorem field63 {φ φ' : ℝ} (h : φ ≤ φ') (v : Matrix ρ κ ℤ) (l : κ → T) :
    R.N.rel (fn46 v (fun i => R.U (l i)) ⊔ (R.Alg φ).pow ρ) ((R.Alg φ').pow ρ) =
      ENNReal.ofReal (τ.r φ v l + Fintype.card ρ * (φ' - φ)) := by
  classical
  rw [← τ.aux64 φ φ' h, ← R.value, ← eq_gt_eq_pow (v := 1) (existsEq_iff_exists_matrix_mul_eq_one.2 ⟨1, one_mul _⟩),
    ← fromCols_elim_eq2]
  congr 2
  funext i
  cases i <;> rfl

theorem rel_alg_pow_alg {φ φ' : ℝ} (h : φ ≤ φ') :
    R.N.rel ((R.Alg φ).pow ρ) ((R.Alg φ').pow ρ) = ENNReal.ofReal (Fintype.card ρ * (φ' - φ)) := by
  simpa [fn46, τ.eq_zero2] using R.field63 h (0 : Matrix ρ Empty ℤ) Empty.elim

theorem rel_alg_eq_ofReal {φ φ' : ℝ} (h : φ ≤ φ') : R.N.rel (R.Alg φ) (R.Alg φ') = ENNReal.ofReal (φ' - φ) := by
  simpa [pow_unit_eq2] using R.rel_alg_pow_alg (ρ := Unit) h

theorem rel_alg_ne (φ φ' : ℝ) : R.N.rel (R.Alg φ) (R.Alg φ') ≠ ∞ := by
  rcases le_total φ φ' with h | h
  · rw [R.rel_alg_eq_ofReal h]; exact ENNReal.ofReal_ne_top
  · rw [R.N.rel2 (R.antitone_alg h)]; exact ENNReal.zero_ne_top

theorem rel_eq_eq (φ : ℝ) (l : T) :
    R.N.rel (R.U l) (R.Alg φ) = ENNReal.ofReal (τ.r φ (fun _ _ : Unit => 1) fun _ => l) := by
  have h : ExistsEq (Matrix.of fun _ _ : Unit => (1 : ℤ)) := ⟨Matrix.of fun _ _ => 1, by simp [Matrix.mul_apply]⟩
  have fn94 := R.value φ (Matrix.of fun _ _ : Unit => (1 : ℤ)) fun _ => l
  rwa [eq_gt_eq_pow h, pow_unit_eq2, pow_unit_eq2] at fn94

theorem rel_eq_gt_oneSub (ϑ φ : ℝ) (v : Matrix ρ κ ℤ) (a : κ → T × ℝ) :
    R.N.rel (fn46 v fun i => R.eq49 (τ.oneSubNamespace ϑ (a i))) ((R.Alg (φ - ϑ)).pow ρ) =
      ENNReal.ofReal (τ.r φ (Matrix.fromCols v v) (Sum.elim (fun i => (a i).1) fun i => τ.sh (-(a i).2) τ.o)) := by
  rw [← τ.aux58 φ ϑ, ← R.value]
  simp only [oneSub_eq_one_alg, eq_gt_eq11, ← fromCols_elim_eq2]
  congr 2
  funext i
  cases i
  exacts [rfl, R.alg_sub_eq_sub _ _]

theorem alg_sub_le_oneSub (ϑ : ℝ) (p : T × ℝ) : ∀ᶠ φ in atTop, R.Alg (φ - ϑ) ≤ R.eq49 (τ.oneSubNamespace ϑ p) :=
  (eventually_ge_atTop p.2).mono fun _ h => (R.antitone_alg (sub_le_sub_right h ϑ)).trans le_sup_right

theorem ge_zero_atTop_ne (e : AbsGenUnit ℤ (T × ℝ) ρ) : ∃ c : ℝ → ℝ≥0∞, ∀ ϑ, ∀ᶠ φ in atTop, c φ ≠ ∞ ∧
    R.N.rel (e.eval (R.eq49 ∘ τ.oneSubNamespace ϑ)) ((R.Alg (φ - ϑ)).pow ρ) = c φ := by
  obtain ⟨n, m, a, k, p, x2, he⟩ := e.eq_eq6.{0}
  have h8 : ∀ {μ : Type} [Fintype μ] (v : Matrix μ (Unit × Fin n) ℤ), ∃ c : ℝ → ℝ, ∀ ϑ φ,
      R.N.rel ((piProd fun j => R.eq49 (τ.oneSubNamespace ϑ (a j))).map v) ((R.Alg (φ - ϑ)).pow μ) = ENNReal.ofReal (c φ) :=
    fun v => ⟨_, fun ϑ φ => (congrArg (R.N.rel · _) (eq_piProd_map_unit (fun j i => v j ((), i)) _).symm).trans
      (R.rel_eq_gt_oneSub ϑ φ _ a)⟩
  obtain ⟨c, hc⟩ := h8 (Matrix.fromRows k p)
  obtain ⟨c', hc'⟩ := h8 k
  refine ⟨fun φ => ENNReal.ofReal (c φ) - ENNReal.ofReal (c' φ), fun ϑ => ?_⟩
  refine (eventually_all.2 fun j => R.alg_sub_le_oneSub ϑ (a j)).mono fun φ hφ =>
    ⟨ENNReal.sub_ne_top ENNReal.ofReal_ne_top, ?_⟩
  have hle : (R.Alg (φ - ϑ)).pow (Unit × Fin n) ≤ piProd fun j => R.eq49 (τ.oneSubNamespace ϑ (a j)) :=
    fun x hx => mem_piProd_one_iff_eq_gt.2 fun j => hφ j (mem_one_iff_eq_gt_mem.1 hx ((), j))
  have h := R.N.rel_map_fromRows_pow x2 hle
  rw [hc, hc'] at h
  rw [he]
  exact ENNReal.eq_sub_of_add_eq' ENNReal.ofReal_ne_top ((add_comm _ _).trans h.symm)

theorem rel_eval_comp_oneSub (ϑ h6 : ℝ) (e e' : AbsGenUnit ℤ (T × ℝ) ρ) :
    R.N.rel (e.eval (R.eq49 ∘ τ.oneSubNamespace ϑ)) (e'.eval (R.eq49 ∘ τ.oneSubNamespace ϑ)) =
      R.N.rel (e.eval (R.eq49 ∘ τ.oneSubNamespace h6)) (e'.eval (R.eq49 ∘ τ.oneSubNamespace h6)) := by
  classical
  obtain ⟨c, hc⟩ := R.ge_zero_atTop_ne e
  obtain ⟨c', hc'⟩ := R.ge_zero_atTop_ne (.fn60 1 e e')
  have key : ∀ ϑ, ∀ᶠ φ in atTop,
      R.N.rel (e.eval (R.eq49 ∘ τ.oneSubNamespace ϑ)) (e'.eval (R.eq49 ∘ τ.oneSubNamespace ϑ)) = c φ - c' φ := fun ϑ => by
    filter_upwards [hc ϑ, hc' ϑ, (AbsGenUnit.fn60 1 e e').pow_le_eval (U := fun _ => R.eq49 ∘ τ.oneSubNamespace ϑ)
      (R.alg_sub_le_oneSub ϑ)] with φ h h' hle
    rw [eval, Sub.pullback_one_matrix_eq] at h' hle
    rw [← h.2, R.N.rel_add hle inf_le_left, h'.2, ENNReal.add_sub_cancel_right h'.1, R.N.fintypeSubRelEqRel]
  obtain ⟨φ, h, h'⟩ := ((key ϑ).and (key h6)).exists
  rw [h, h']

theorem oneSub_zero_eq (p : T × ℝ) : R.eq49 (τ.oneSubNamespace 0 p) = R.eq49 p := by
  rw [oneSub_eq_one_alg, zero_eq9, sub_zero, eq49]

def eqZeroEqOneSubIsom : ImpSubUnitImpIsom R.N (T × ℝ) where
  U := R.eq49
  o := (τ.o, 0)
  σ := τ.oneSubNamespace
  isom s _ _ e e' := by
    rw [R.rel_eval_comp_oneSub s 0, show R.eq49 ∘ τ.oneSubNamespace 0 = R.eq49 from funext R.oneSub_zero_eq]
  addEq s t p := by
    simp only [eq49, oneSubNamespace, eq_add11, sub_sub, add_comm s t]
  zeroEq := R.oneSub_zero_eq
  fin p := by
    rw [zero_eq_alg_zero]
    refine ⟨ne_top_of_le_ne_top ?_ (by simpa [eq49] using R.N.rel_le_rel_add_rel2 (R.U p.1) (R.Alg 0) (R.Alg p.2) (R.Alg 0)),
      ne_top_of_le_ne_top (R.rel_alg_ne 0 p.2) (R.N.rel_le_rel3 _ le_sup_right)⟩
    exact ENNReal.add_ne_top.2 ⟨R.rel_eq_eq 0 p.1 ▸ ENNReal.ofReal_ne_top, R.rel_alg_ne _ _⟩
  chain s hs p := sup_le_sup (R.mono (τ.leLe s hs _)) (R.antitone_alg (sub_le_self _ hs))
  zeroLeImp s hs := by rw [oneSub_zero_eq_alg, zero_eq_alg_zero, R.rel_alg_eq_ofReal (neg_nonpos.2 hs), zero_sub, neg_neg]

theorem atTop_eq_gt_eq_gt_alg_sub (p : T × ℝ) : R.N.Eq7 atTop (fun _ => R.eq49 p) fun φ : ℝ => R.Alg (-φ) := by
  refine LatticeSystemRelFintypeSubImp.Eq7.aux214 ?_ (.aux217 ((eventually_ge_atTop (-p.2)).mono fun φ h => R.antitone_alg (neg_le.1 h)))
  simpa only [LatticeSystemRelFintypeSubImp.Eq7, rel_eq_eq, ENNReal.ofReal_zero, Function.comp_def] using
    ENNReal.tendsto_ofReal ((τ.tendsto_eq_gt_unit_eq_gt p.1).comp tendsto_neg_atTop_atBot)

theorem struct2 : R.eqZeroEqOneSubIsom.tow961244EqFin.Struct8 := by
  refine R.eqZeroEqOneSubIsom.struct2 (fun p => ?_) fun p => .aux217 ((eventually_ge_atTop p.2).mono fun φ h => ?_)
  · simpa only [eqZeroEqOneSubIsom, oneSub_zero_eq_alg] using R.atTop_eq_gt_eq_gt_alg_sub p
  · simp only [eqZeroEqOneSubIsom, oneSub_zero_eq_alg, neg_neg]
    exact (R.antitone_alg h).trans le_sup_right

theorem shiftSub_eq_pow (φ : ℝ) (ρ : Type) [Fintype ρ] : R.eqZeroEqOneSubIsom.tow961244EqFin.shiftSubOne φ ρ = (R.Alg φ).pow ρ := by
  refine (R.eqZeroEqOneSubIsom.shiftSub_eq_pow φ ρ).trans (congrArg (pow ρ) ?_)
  simp only [eqZeroEqOneSubIsom, oneSub_zero_eq_alg, neg_neg]

theorem eq_gt_alg_pow (φ : ℝ) (v : Matrix ρ κ ℤ) (l : κ → T) :
    R.eqZeroEqOneSubIsom.tow961244EqFin.fn269 (fn46 v (fun i => R.U (l i)) ⊔ (R.Alg φ).pow ρ) = τ.r φ v l - Fintype.card ρ * φ := by
  set S := fn46 v (fun i => R.U (l i)) ⊔ (R.Alg φ).pow ρ
  set ψ := max φ 0
  have hφ : φ ≤ ψ := le_max_left _ _
  have h₀ : 0 ≤ ψ := le_max_right _ _
  have hle : (R.Alg ψ).pow ρ ≤ S ⊓ (R.Alg 0).pow ρ :=
    le_inf ((pow_le_pow6 (R.antitone_alg hφ)).trans le_sup_right) (pow_le_pow6 (R.antitone_alg h₀))
  have h₁ := (R.field63 hφ v l).symm.trans (R.N.rel_add hle inf_le_left)
  have h₂ := (R.rel_alg_pow_alg h₀).symm.trans (R.N.rel_add hle inf_le_right)
  rw [R.N.fintypeSubRelEqRel] at h₁
  rw [inf_comm S, R.N.fintypeSubRelEqRel, inf_comm] at h₂
  obtain ⟨f₁, f⟩ := ENNReal.add_ne_top.1 (h₁ ▸ ENNReal.ofReal_ne_top)
  obtain ⟨f₂, -⟩ := ENNReal.add_ne_top.1 (h₂ ▸ ENNReal.ofReal_ne_top)
  have e₁ := congrArg ENNReal.toReal h₁
  have e₂ := congrArg ENNReal.toReal h₂
  rw [ENNReal.toReal_add f₁ f, ENNReal.toReal_ofReal
    (add_nonneg (τ.zero_le43 φ v l) (mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.2 hφ)))] at e₁
  rw [ENNReal.toReal_add f₂ f, ENNReal.toReal_ofReal (mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.2 h₀))] at e₂
  change (R.N.rel S ((R.eq49 (τ.o, 0)).pow ρ)).toReal - (R.N.rel ((R.eq49 (τ.o, 0)).pow ρ) S).toReal = _
  rw [zero_eq_alg_zero]
  linarith
end ZeroImpSub
end ImpMonotoneLe

end CoreLib
