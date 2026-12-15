module

public import Arithmetic.CoreLib.NSFintypeMatrixImp.FintypeMatrixImp
public import Arithmetic.CoreLib.NSFintypeMatrixImp.OneSemilatticeOneMap
public import Arithmetic.CoreLib.EqGtLeAddCardMulAverageImports

@[expose] public section

noncomputable section
namespace CoreLib
namespace NSFintypeMatrixImp
open LatticeSystem LatticeSystem.Sub Matrix Closed2

variable {M : FinSystem.{0} ℚ} {T : Closed2} {A : Type} {U : A → M.Sub Unit} {V : A → T.Sub Unit}
  {ι κ : Type} [Fintype ι] [Fintype κ]

section
variable (pure : ∀ a, T.MemAndLe (V a))
include pure

theorem mem10 {ρ : Type} [Fintype ρ] (v : Matrix ρ κ ℤ) (a : κ → A) :
    (fn46 v fun i => V (a i)) ∈ T.C ρ ∧ (fn46 v fun i => V (a i)) ≤ T.o.pow ρ :=
  ⟨mem60 v fun _ => (pure _).1, le_pow17 v fun _ => (pure _).2.1.trans (LatticeSystem.Sub.pow_unit_eq2 _).le⟩

omit pure in
theorem eval_eq_gt_pullback (d : FintypeMatrixImp A ι) : d.eval V = ((fn46 d.v fun i => V (d.a i)) ⊓ pullback d.k ⊥).map d.p := by
  rw [FintypeMatrixImp.eval, castMat_eq, castMat_eq, castMat_eq]

theorem eval_mem_eval (d : FintypeMatrixImp A ι) : d.eval V ∈ T.C ι ∧ d.eval V ≤ T.o.pow ι := by
  have h := mem10 pure d.v d.a
  rw [eval_eq_gt_pullback]
  exact ⟨T.fintypeMatrixMemMapMem _ _ (T.field52 _ _ h.1 _ (T.bot_mem' _)), map_le_pow _ (inf_le_left.trans h.2)⟩

theorem eval_eq_fromRows_mul (d : FintypeMatrixImp A ι) : T.fn262 (T.eq2 (d.eval V)) =
    T.fn262 (T.eq2 (fn46 (fromRows d.k d.p * d.v) fun i => V (d.a i))) -
      T.fn262 (T.eq2 (fn46 (d.k * d.v) fun i => V (d.a i))) := by
  obtain ⟨hX, ho⟩ := mem10 pure d.v d.a
  have h₁ := eq_map_add_pullback_bot d.k hX ho
  have h₂ := eq_map_add_pullback_bot (fromRows d.k d.p) hX ho
  have h₃ := eq_map_add_pullback_bot d.p (T.field52 d.k _ hX _ (T.bot_mem' _)) (inf_le_left.trans ho)
  rw [inf_assoc, ← pullback_fromRows_bot_sub_eq_pullback_bot] at h₃
  rw [← map_eq_mul, ← map_eq_mul, eval_eq_gt_pullback]
  linarith

def oneSemilatticeEvalPure (d : FintypeMatrixImp A ι) : SubDivMemAnd T ι := oneSemilatticeInfSubDiv (d.eval V) (eval_mem_eval pure d).1 (eval_mem_eval pure d).2

theorem oneSemilattice_pure_gen_one (a : A) : (oneSemilatticeEvalPure pure (FintypeMatrixImp.gen a)).1 = V a := by
  change T.eq2 _ = _
  rw [FintypeMatrixImp.gen_eval_eq, eq331 (pure a)]

theorem oneSemilattice_pure_aux_eq (d d' : FintypeMatrixImp A ι) : oneSemilatticeEvalPure pure (d.aux41 d') = oneSemilatticeEvalPure pure d ⊓ oneSemilatticeEvalPure pure d' := by
  refine Subtype.ext ?_
  change T.eq2 _ = T.eq2 _ ⊓ T.eq2 _
  rw [FintypeMatrixImp.eval_eq_eval, eq431 (eval_mem_eval pure d).1 (eval_mem_eval pure d).2 (eval_mem_eval pure d').1 (eval_mem_eval pure d').2]

theorem oneSemilattice_pure_map_eq (t : Matrix κ ι ℤ) (d : FintypeMatrixImp A ι) : oneSemilatticeEvalPure pure (d.map t) = oneSemilatticeOneMap t (oneSemilatticeEvalPure pure d) := by
  refine Subtype.ext ?_
  change T.eq2 _ = T.eq2 (Sub.map t (T.eq2 _))
  rw [FintypeMatrixImp.map_eval_eq_eval_map, castMat_eq, map_eq_map12 t (eval_mem_eval pure d).1 (eval_mem_eval pure d).2]
end

theorem spread_le_spread5 (t : Matrix κ ι ℚ) (S S' : M.Sub ι) :
    ModularVal.spread (S.map t : M.Sub κ) (S'.map t) ≤ ModularVal.spread S S' :=
  (le_add_of_nonneg_right (ModularVal.zero_le_spread2 _ _)).trans (FinSystem.spread_map_sub_map_add_spread_pullback t S S')

theorem eq425 (gen : ∀ (ι : Type) [Fintype ι], M.exists2 (Set.range U) ι = Set.univ)
    (pure : ∀ a, T.MemAndLe (V a)) (top : ∃ a, U a = ⊤)
    (rk : ∀ {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ ℤ) (a : κ → A),
      T.fn262 (T.eq2 (fn46 v fun i => V (a i))) = FinSystem.dimOf (iSupAlongEq v fun i => U (a i))) :
    ∃ f : ∀ (ι : Type) [Fintype ι], M.Sub ι → SubDivMemAnd T ι, (∀ a, (f Unit (U a)).1 = V a) ∧
      (∀ (ι : Type) [Fintype ι] (S : M.Sub ι), T.fn262 (f ι S).1 = FinSystem.dimOf S) ∧
      (∀ (ι : Type) [Fintype ι] (S S' : M.Sub ι), f ι (S ⊓ S') = f ι S ⊓ f ι S') ∧
      ∀ (ι κ : Type) [Fintype ι] [Fintype κ] (t : Matrix κ ι ℤ) (S : M.Sub ι),
        f κ (S.map (castMat ℚ t)) = oneSemilatticeOneMap t (f ι S) := by
  let P : ∀ (ι : Type) [Fintype ι], M.Sub ι → SubDivMemAnd T ι → Prop := fun ι _ S X =>
    ∃ d : FintypeMatrixImp A ι, d.eval U = S ∧ oneSemilatticeEvalPure pure d = X
  have val_eq : ∀ (ι : Type) [Fintype ι] {S X}, P ι S X → val X = val S := by
    rintro ι _ _ _ ⟨d, rfl, rfl⟩
    change T.fn262 (T.eq2 (d.eval V)) = FinSystem.dimOf (M := M) (d.eval U)
    rw [eval_eq_fromRows_mul pure, FintypeMatrixImp.dimOf_eq_eval_eq_dimOf_eq, rk, rk, iSup_eq_castMat, iSup_eq_castMat]
  have inf : ∀ (ι : Type) [Fintype ι] {S X S' X'}, P ι S X → P ι S' X' → P ι (S ⊓ S') (X ⊓ X') := by
    rintro ι _ _ _ _ _ ⟨d, rfl, rfl⟩ ⟨d', rfl, rfl⟩
    exact ⟨d.aux41 d', FintypeMatrixImp.eval_eq_eval U d d', oneSemilattice_pure_aux_eq pure d d'⟩
  have dense : ∀ (ι : Type) [Fintype ι] (S : M.Sub ι), S ∈ ModularVal.absExistsZero {B | ∃ X, P ι B X} := fun ι _ S ε hε => by
    obtain ⟨B, hB, imp2⟩ := (Set.eq_univ_iff_forall.1 (gen ι) S) ε hε
    obtain ⟨d, rfl⟩ := FintypeMatrixImp.eval_eq3 top hB
    exact ⟨_, ⟨_, d, rfl, rfl⟩, imp2⟩
  choose f ext x2 x3 using fun (ι : Type) [Fintype ι] => ModularVal.aux290 (val_eq ι) (inf ι) (dense ι)
  have subLe : ∀ (ι : Type) [Fintype ι] (S S' : M.Sub ι), ModularVal.spread (f ι S) (f ι S') ≤ ModularVal.spread S S' := fun ι _ =>
    ModularVal.spread_le_spread5 (Monotone.of_map_inf (x3 ι)) (x2 ι)
  refine ⟨f, fun a => ?_, x2, x3, fun ι κ _ _ t => ?_⟩
  · rw [ext Unit _ _ ⟨FintypeMatrixImp.gen a, FintypeMatrixImp.gen_eval_eq U a, rfl⟩, oneSemilattice_pure_gen_one]
  · refine ModularVal.eq194 (dense ι) (fun _ _ => (subLe κ _ _).trans (spread_le_spread5 ..))
      (fun _ _ => (spread_oneSemilattice_le_spread ..).trans (subLe ι _ _)) ?_
    rintro _ ⟨_, d, rfl, rfl⟩
    rw [ext ι _ _ ⟨d, rfl, rfl⟩, ext κ _ _ ⟨d.map t, FintypeMatrixImp.map_eval_eq_eval_map U t d, rfl⟩, oneSemilattice_pure_map_eq]

end NSFintypeMatrixImp
end CoreLib
