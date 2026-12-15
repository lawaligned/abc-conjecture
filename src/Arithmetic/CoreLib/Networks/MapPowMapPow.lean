module

public import Arithmetic.CoreLib.Networks.ZeroImpSubUnitImp
public import Arithmetic.CoreLib.FinSystem.FintypeSubImpImports

@[expose] public section

open Finset Matrix
noncomputable section
namespace CoreLib.Networks.NSRelEqRel
open LatticeSystem LatticeSystem.Sub
variable {M : LatticeSystem.{0} ℚ} {ι ι' κ κ' μ μ' : Type} [Fintype ι] [Fintype ι'] [Fintype κ] [Fintype κ']
  [Fintype μ] [Fintype μ']

theorem mem_eqGt_one_iff_eq_gt {p : Matrix κ μ ℚ} {K : κ → M.Sub Unit} {x} :
    x ∈ (eqGt15 p K).1 ↔ ∀ k, (fun _ => actOn M.W p x k) ∈ (K k).1 := by
  simp only [eqGt15, mem_inf_one_iff, mem_univ, forall_true_left]
  rfl

theorem eqGt_fromRows_elim_eq_eqGt (p : Matrix κ μ ℚ) (p' : Matrix κ' μ ℚ) (K : κ → M.Sub Unit) (K' : κ' → M.Sub Unit) :
    eqGt15 (fromRows p p') (Sum.elim K K') = eqGt15 p K ⊓ eqGt15 p' K' :=
  eq213 fun x => by simp only [mem_eqGt_one_iff_eq_gt, Sub.mem_one_iff_mem_one_and_mem, actOn_fromRows_eq_elim, Sum.forall, Sum.elim_inl, Sum.elim_inr]

theorem eqGt_fromBlocks_zero_elim (p : Matrix κ μ ℚ) (p' : Matrix κ' μ' ℚ) (K : κ → M.Sub Unit) (K' : κ' → M.Sub Unit) :
    eqGt15 (fromBlocks p 0 0 p') (Sum.elim K K') = (eqGt15 p K).oplus (eqGt15 p' K') :=
  eq213 fun x => by
    simp only [mem_eqGt_one_iff_eq_gt, mem_oplus_one_iff_eq_gt_inl, actOn_fromBlocks_eq_elim_actOn_eq, actOn_zero_eq_zero, add_zero, zero_add, Sum.forall, Sum.elim_inl,
      Sum.elim_inr]

theorem eqGt_eq_top2 [IsEmpty κ] (p : Matrix κ μ ℚ) (K : κ → M.Sub Unit) : eqGt15 p K = ⊤ := by simp [eqGt15]

theorem inf_pow_pullback_eq (m : Matrix μ' μ ℚ) (K : κ → M.Sub Unit) :
    ((univ.inf K).pow μ').pullback m = eqGt15 (m.submatrix Prod.fst id) (K ∘ (Prod.snd : μ' × κ → κ)) :=
  eq213 fun x => by
    simp only [mem_eqGt_one_iff_eq_gt, mem_pullback_one_iff_actOn_mem_one, Sub.mem_one_iff_eq_gt_mem, mem_inf_one_iff, mem_univ, forall_true_left, Prod.forall]
    rfl

theorem eqGt_eq_gt_one_eq_inf (K : κ → M.Sub Unit) : eqGt15 (of fun _ (_ : Unit) => 1) K = univ.inf K :=
  inf_congr rfl fun k _ => by
    have : (fun (_ : Unit) (_ : Unit) => (1 : ℚ)) = (1 : Matrix Unit Unit ℚ) := by ext; simp
    exact (congrArg (pullback · (K k)) this).trans (pullback_one_matrix_eq _)

theorem eq_gt_one_eq_sup (U : ι → M.Sub Unit) : fn86 (of fun (_ : Unit) _ => 1) U = univ.sup U :=
  sup_congr rfl fun k _ => by
    have : (of fun (_ : Unit) (_ : Unit) => (1 : ℚ)) = (1 : Matrix Unit Unit ℚ) := by ext; simp
    exact (congrArg (Sub.map · (U k)) this).trans (Sub.map_one_matrix_eq _)

theorem map_eq_mul2 (p : Matrix κ μ ℚ) (q : Matrix μ ι ℚ) (U : ι → M.Sub Unit) : (fn86 q U).map p = fn86 (p * q) U := by
  unfold fn86
  rw [apply_sup_eq_sup_comp (Sub.map p) (Sub.map3 p) (Sub.bot_sub_map_eq p)]
  exact sup_congr rfl fun i _ => Sub.map_eq_map_mul p _ (U i)

theorem fromCols_elim_eq (q : Matrix μ ι ℚ) (q' : Matrix μ ι' ℚ) (U : ι → M.Sub Unit) (U' : ι' → M.Sub Unit) :
    fn86 (fromCols q q') (Sum.elim U U') = fn86 q U ⊔ fn86 q' U' := by
  unfold fn86
  rw [← univ_disjSum_univ, sup_disjSum]
  rfl

theorem fromBlocks_zero_elim_eq_oplus (q : Matrix μ ι ℚ) (q' : Matrix μ' ι' ℚ) (U : ι → M.Sub Unit) (U' : ι' → M.Sub Unit) :
    fn86 (fromBlocks q 0 0 q') (Sum.elim U U') = (fn86 q U).oplus (fn86 q' U') := by
  classical
  have h := oplus_map_fromCols_eq (fromRows 1 0 : Matrix (μ ⊕ μ') μ ℚ) (fromRows 0 1 : Matrix (μ ⊕ μ') μ' ℚ)
    (fn86 q U) (fn86 q' U')
  rw [fromCols_fromRows_eq_fromBlocks, fromBlocks_one, Sub.map_one_matrix_eq, map_eq_mul2, map_eq_mul2] at h
  rw [h, ← fromCols_elim_eq, fromRows_mul, fromRows_mul, fromCols_fromRows_eq_fromBlocks]
  simp

theorem map_pow_map_pow {ν ν' : Type} [Fintype ν] [Fintype ν'] (t : Matrix κ ι ℚ) (X : M.Sub ν) (X' : M.Sub ν')
    (m : Matrix ι ν ℚ) (m' : Matrix κ ν' ℚ) (L : M.Sub Unit) :
    (X.map m ⊔ L.pow ι) ⊓ (X'.map m' ⊔ L.pow κ).pullback t =
      (X.oplus X' ⊓ (L.pow κ).pullback (fromCols (t * m) (-m'))).map (fromCols m 0) ⊔ L.pow ι := by
  have h6 : ∀ {l}, l ∈ (L.pow ι).1 → actOn M.W t l ∈ (L.pow κ).1 := fun hl => pow_map_le_pow t L ⟨_, hl, rfl⟩
  refine eq213 fun x => ⟨fun ⟨h, h'⟩ => ?_, fun h => ?_⟩
  · obtain ⟨_, ⟨y, hy, rfl⟩, l, hl, rfl⟩ := mem_one_iff_exists_mem_one_exists.1 h
    obtain ⟨_, ⟨y', hy', rfl⟩, l', hl', e⟩ := mem_one_iff_exists_mem_one_exists.1 (mem_pullback_one_iff_actOn_mem_one.1 h')
    refine mem_one_iff_exists_mem_one_exists.2 ⟨_, ⟨Sum.elim y y', ⟨⟨hy, hy'⟩, mem_pullback_one_iff_actOn_mem_one.2 ?_⟩, rfl⟩, l, hl, by simp [actOn_fromCols_eq_actOn]⟩
    have : actOn M.W (fromCols (t * m) (-m')) (Sum.elim y y') = l' - actOn M.W t l := by
      rw [map_add] at e
      simp only [actOn_fromCols_eq_actOn, actOn_mul_eq_actOn2, actOn_sub_eq_sub_actOn, Sum.elim_inl, Sum.elim_inr]
      linear_combination (norm := abel) -e
    exact this ▸ (L.pow κ).1.sub_mem hl' (h6 hl)
  · obtain ⟨_, ⟨z, ⟨hz₀, hz⟩, rfl⟩, l, hl, rfl⟩ := mem_one_iff_exists_mem_one_exists.1 h
    obtain ⟨hy, hy'⟩ := mem_oplus_one_iff_eq_gt_inl.1 hz₀
    refine ⟨mem_one_iff_exists_mem_one_exists.2 ⟨_, ⟨_, hy, rfl⟩, l, hl, by simp [actOn_fromCols_eq_actOn]⟩, mem_pullback_one_iff_actOn_mem_one.2 <|
      mem_one_iff_exists_mem_one_exists.2 ⟨_, ⟨_, hy', rfl⟩, _, (L.pow κ).1.add_mem (mem_pullback_one_iff_actOn_mem_one.1 hz) (h6 hl), ?_⟩⟩
    simp only [actOn_fromCols_eq_actOn, actOn_mul_eq_actOn2, actOn_sub_eq_sub_actOn, actOn_zero_eq_zero, map_add, add_zero]
    abel

end CoreLib.Networks.NSRelEqRel
