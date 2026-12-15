module

public import Arithmetic.CoreLib.ISupAlongEq
public import Arithmetic.CoreLib.FinSystem.MemIInfOneIff

@[expose] public section

noncomputable section
namespace CoreLib.Networks.NSPred5
open LatticeSystem LatticeSystem.Sub FinSystem
universe u

variable {R : Type} [CommRing R] {ι ι' κ μ : Type} [Fintype ι] [Fintype ι'] [Fintype κ] [Fintype μ]

section Elements
variable {M : LatticeSystem.{u} R}

theorem mem_one_iff_eq_gt_mem_one2 {S : M.Sub ι} {T : M.Sub κ} {x : ι × κ → M.W} :
    x ∈ (S.fn169 T).1 ↔ (∀ k, (fun i => x (i, k)) ∈ S.1) ∧ ∀ i, (fun k => x (i, k)) ∈ T.1 := by
  refine and_congr mem_piProd_one_iff_eq_gt (mem_pullback_one_iff_actOn_mem_one.trans ?_)
  rw [actOn_eq_gt Prod.swap _ (fun k => by simp) fun k i h => ite_eq_right fun e => h (by simp [e])]
  exact mem_piProd_one_iff_eq_gt

theorem eq_pullback (S : M.Sub ι) (T : M.Sub κ) : T.fn169 S = (S.fn169 T).pullback (selMat R (Equiv.prodComm ι κ)) :=
  eq213 fun _ => mem_one_iff_eq_gt_mem_one2.trans <| and_comm.trans <| Iff.symm <| mem_pullback_selMat_one.trans mem_one_iff_eq_gt_mem_one2

theorem bot_sub_eq_bot3 (T : M.Sub κ) : (⊥ : M.Sub ι).fn169 T = ⊥ :=
  bot_unique fun _ hx => mem_bot_sub_one_iff_eq_zero.2 <| funext fun p => congrFun (mem_bot_sub_one_iff_eq_zero.1 ((mem_one_iff_eq_gt_mem_one2.1 hx).1 p.2)) p.1

open Classical in
def eqOneZeroOmitFintype (κ : Type) (t : Matrix ι' ι R) : Matrix (ι' × κ) (ι × κ) R :=
  fun p q => if p.2 = q.2 then t p.1 q.1 else 0

omit [Fintype ι'] in
theorem actOn_eqOne_eq_actOn (t : Matrix ι' ι R) (x : ι × κ → M.W) (p : ι' × κ) :
    actOn M.W (eqOneZeroOmitFintype κ t) x p = actOn M.W t (fun i => x (i, p.2)) p.1 := by
  rw [actOn_eq_sum_smul, actOn_eq_sum_smul, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_eq_single p.2 (fun k _ hk => by simp [eqOneZeroOmitFintype, hk.symm]) (by simp)]
  simp [eqOneZeroOmitFintype]

theorem map_eqOne_map_eqOne (s : Matrix μ ι' R) (t : Matrix ι' ι R) (X : M.Sub (ι × κ)) :
    (X.map (eqOneZeroOmitFintype κ t)).map (eqOneZeroOmitFintype κ s) = X.map (eqOneZeroOmitFintype κ (s * t)) := by
  have mul : ∀ x : ι × κ → M.W,
      actOn M.W (eqOneZeroOmitFintype κ s) (actOn M.W (eqOneZeroOmitFintype κ t) x) = actOn M.W (eqOneZeroOmitFintype κ (s * t)) x := fun x => by
    funext p
    simp only [actOn_eqOne_eq_actOn, actOn_mul_eq_actOn2]
  refine eq213 fun y => ⟨?_, ?_⟩
  · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    exact ⟨x, hx, (mul x).symm⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨_, ⟨x, hx, rfl⟩, mul x⟩

theorem map_le_map4 (t : Matrix ι' ι R) (S : M.Sub ι) (T : M.Sub κ) :
    (S.fn169 T).map (eqOneZeroOmitFintype κ t) ≤ (S.map t).fn169 T := by
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨col, row⟩ := mem_one_iff_eq_gt_mem_one2.1 hx
  simp only [mem_one_iff_eq_gt_mem_one2, actOn_eqOne_eq_actOn]
  refine ⟨fun k => ⟨_, col k, rfl⟩, fun j => ?_⟩
  rw [show (fun k => actOn M.W t (fun i => x (i, k)) j) = ∑ i, t j i • fun k => x (i, k) from
    funext fun k => by simp [actOn_eq_sum_smul]]
  exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (row i)

theorem pullback_bot_eq_pullback_bot (t : Matrix ι' ι R) (S : M.Sub ι) (T : M.Sub κ) :
    S.fn169 T ⊓ pullback (eqOneZeroOmitFintype κ t) ⊥ = (S ⊓ pullback t ⊥).fn169 T :=
  eq213 fun x => by
    simp only [mem_one_iff_mem_one_and_mem, mem_one_iff_eq_gt_mem_one2, mem_pullback_one_iff_actOn_mem_one, mem_bot_sub_one_iff_eq_zero, funext_iff, actOn_eqOne_eq_actOn, forall_and, Prod.forall,
      Pi.zero_apply]
    rw [forall_comm (α := ι')]
    tauto

theorem map_fromRows_pullback_fromCols [DecidableEq μ] [DecidableEq ι'] (k : Matrix μ ι R) (p : Matrix ι' ι R) (n : M.Sub ι) :
    n.map (Matrix.fromRows k p) ⊓ pullback (Matrix.fromCols (1 : Matrix μ μ R) (0 : Matrix μ ι' R)) ⊥ =
      ((n ⊓ pullback k ⊥).map p).map (Matrix.fromRows (0 : Matrix μ ι' R) (1 : Matrix ι' ι' R)) := by
  rw [← pullback_map_eq_map, pullback_eq_pullback_mul, map_eq_map_mul]
  simp only [Matrix.fromCols_mul_fromRows, Matrix.one_mul, Matrix.zero_mul, add_zero, Matrix.fromRows_mul]
  have statement_eq : ∀ x ∈ (n ⊓ pullback k ⊥).1,
      actOn M.W (Matrix.fromRows k p) x = actOn M.W (Matrix.fromRows (0 : Matrix μ ι R) p) x := fun x hx => by
    rw [actOn_fromRows_eq_elim, actOn_fromRows_eq_elim, actOn_zero_eq_zero, mem_bot_sub_one_iff_eq_zero.1 (mem_pullback_one_iff_actOn_mem_one.1 hx.2)]
  exact eq213 fun y => exists_congr fun x => and_congr_right fun hx => by rw [statement_eq x hx]

theorem pullback_bot_pullback_bot (k : Matrix μ ι R) (p : Matrix ι' ι R) (n : M.Sub ι) :
    n ⊓ pullback k ⊥ ⊓ pullback p ⊥ = n ⊓ pullback (Matrix.fromRows k p) ⊥ :=
  eq213 fun x => by
    simp only [mem_one_iff_mem_one_and_mem, mem_pullback_one_iff_actOn_mem_one, mem_bot_sub_one_iff_eq_zero, actOn_fromRows_eq_elim, funext_iff, Sum.forall, Sum.elim_inl, Sum.elim_inr,
      Pi.zero_apply, and_assoc]

theorem pullback_eq_fromRows_zero [DecidableEq ι'] :
    pullback (M := M) (Matrix.fromRows (0 : Matrix μ ι' R) (1 : Matrix ι' ι' R)) ⊥ = ⊥ :=
  bot_unique fun x hx => mem_bot_sub_one_iff_eq_zero.2 <| funext fun i => by
    simpa [actOn_fromRows_eq_elim] using congrFun (mem_bot_sub_one_iff_eq_zero.1 (mem_pullback_one_iff_actOn_mem_one.1 hx)) (.inr i)

end Elements

section Sec117
variable {M : FinSystem.{u} R}

theorem dimOf_eq_dimOf_eq2 (S : M.Sub ι) (T : M.Sub κ) : dimOf (M := M) (T.fn169 S) = dimOf (M := M) (S.fn169 T) := by
  rw [eq_pullback, dimOf_eq_pullback_eq_dimOf]

def Pred60 (T : M.Sub κ) (S : M.Sub ι) : Prop := dimOf (M := M) (S.fn169 T) = dimOf S * dimOf T

theorem dimOf_eq_dimOf_eq_map_eqOne_add (t : Matrix ι' ι R) (S : M.Sub ι) (T : M.Sub κ) :
    dimOf (M := M) (S.fn169 T) =
      dimOf (M := M) ((S.fn169 T).map (eqOneZeroOmitFintype κ t)) + dimOf (M := M) ((S ⊓ pullback t ⊥).fn169 T) := by
  rw [← pullback_bot_eq_pullback_bot, ← dimOf_eq_dimOf_map]

theorem dimOf_eq_le_dimOf (t : Matrix ι' ι R) (S : M.Sub ι) (T : M.Sub κ) :
    dimOf (M := M) (S.fn169 T) ≤ dimOf (M := M) ((S.map t).fn169 T) + dimOf (M := M) ((S ⊓ pullback t ⊥).fn169 T) := by
  rw [dimOf_eq_dimOf_eq_map_eqOne_add t]
  exact add_le_add_left (strictMono_dimOf_sub_imp.monotone (map_le_map4 t S T)) _

variable {T : M.Sub κ}

theorem dimOf_eq_map_eqOne (t : Matrix ι' ι R) {S : M.Sub ι} (hS : Pred60 T S) (hK : Pred60 T (S ⊓ pullback t ⊥)) :
    dimOf (M := M) ((S.fn169 T).map (eqOneZeroOmitFintype κ t)) = dimOf (M := M) (S.map t) * dimOf T := by
  have e := dimOf_eq_dimOf_eq_map_eqOne_add t S T
  rw [hS, hK, dimOf_eq_dimOf_map t S] at e
  linarith

theorem dimOf_eq_map_mul (t : Matrix ι' ι R) {S : M.Sub ι} (hS : Pred60 T S) (hK : Pred60 T (S ⊓ pullback t ⊥)) :
    dimOf (M := M) (S.map t) * dimOf T ≤ dimOf (M := M) ((S.map t).fn169 T) :=
  (dimOf_eq_map_eqOne t hS hK).ge.trans (strictMono_dimOf_sub_imp.monotone (map_le_map4 t S T))

theorem dimOf_eq_map_pullback (π : Matrix μ ι' R) (q : Matrix ι' ι R) {n : M.Sub ι} (hn : Pred60 T n)
    (hK : Pred60 T (n ⊓ pullback (π * q) ⊥)) (hq : Pred60 T (n.map q)) :
    dimOf (M := M) ((n.map q ⊓ pullback π ⊥).fn169 T) ≤ dimOf (M := M) (n.map q ⊓ pullback π ⊥) * dimOf T := by
  have image : dimOf (M := M) (n.map (π * q)) * dimOf T ≤ dimOf (M := M) (((n.map q).fn169 T).map (eqOneZeroOmitFintype κ π)) := by
    rw [← dimOf_eq_map_eqOne _ hn hK, ← map_eqOne_map_eqOne]
    exact strictMono_dimOf_sub_imp.monotone (LatticeSystem.Sub.map_le_map2 _ (map_le_map4 q n T))
  have e := dimOf_eq_dimOf_eq_map_eqOne_add π (n.map q) T
  rw [hq, dimOf_eq_dimOf_map π (n.map q), LatticeSystem.Sub.map_eq_map_mul] at e
  linarith

theorem pred_pullback_bot_map {n : M.Sub ι}
    (h6 : ∀ {ρ : Type} [Fintype ρ] (t : Matrix ρ ι R), Pred60 T (n.map t))
    (kernels : ∀ {ρ : Type} [Fintype ρ] (t : Matrix ρ ι R), Pred60 T (n ⊓ pullback t ⊥))
    (k : Matrix μ ι R) (p : Matrix ι' ι R) : Pred60 T ((n ⊓ pullback k ⊥).map p) := by
  classical
  refine le_antisymm ?_ (dimOf_eq_map_mul p (kernels k) (by rw [pullback_bot_pullback_bot]; exact kernels _))
  have hn : Pred60 T n := by simpa using h6 (1 : Matrix ι ι R)
  have upper := dimOf_eq_map_pullback (Matrix.fromCols (1 : Matrix μ μ R) (0 : Matrix μ ι' R)) (Matrix.fromRows k p) hn
    (kernels _) (h6 _)
  rw [map_fromRows_pullback_fromCols, dimOf_eq_map_eq_dimOf pullback_eq_fromRows_zero] at upper
  have lower := dimOf_eq_le_dimOf (Matrix.fromRows (0 : Matrix μ ι' R) (1 : Matrix ι' ι' R)) ((n ⊓ pullback k ⊥).map p) T
  rw [pullback_eq_fromRows_zero, inf_bot_eq, bot_sub_eq_bot3, dimOf_bot_sub_eq, add_zero] at lower
  exact lower.trans upper

end Sec117

end CoreLib.Networks.NSPred5
