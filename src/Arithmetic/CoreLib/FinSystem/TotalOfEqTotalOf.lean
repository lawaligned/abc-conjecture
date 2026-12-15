module

public import Arithmetic.CoreLib.FinSystem.FintypeSubImp
public import Arithmetic.CoreLib.LatticeSystemRelFintypeSubImp.RelEqRel

@[expose] public section

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace CoreLib
universe u
open LatticeSystem LatticeSystem.Sub

namespace FinSystem
variable {R : Type} [CommRing R] {M : FinSystem.{u} R} {ι κ : Type} [Fintype ι] [Fintype κ]

theorem dimOf_eq_piProd_eq {J : Type} [Fintype J] (X : J → M.Sub ι) :
    dimOf (M := M) (LatticeSystem.Sub.piProd X) = ∑ j, dimOf (X j) := by
  classical
  have key : ∀ s : Finset J, dimOf (M := M) (LatticeSystem.Sub.piProd fun j => if j ∈ s then X j else ⊥) = ∑ j ∈ s, dimOf (X j) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp [dimOf_bot_sub_eq]
    | insert j s hj ih =>
      rw [Finset.sum_insert hj, ← ih, dimOf_eq_dimOf_map (selMat R fun i => (i, j))]
      congr 2
      · refine eq213 fun y => ?_
        simp only [mem_map_selMat_one, mem_piProd_one_iff_eq_gt]
        constructor
        · rintro ⟨x, hx, rfl⟩
          simpa [Function.comp_def] using hx j
        · refine fun hy => ⟨fun p => if p.2 = j then y p.1 else 0, fun k => ?_, by funext i; simp⟩
          by_cases hk : k = j
          · simpa [hk] using hy
          · simp only [hk, ite_false]
            exact Submodule.zero_mem _
      · refine eq213 fun x => ?_
        simp only [mem_one_iff_mem_one_and_mem, mem_piProd_one_iff_eq_gt, mem_pullback_selMat_one, mem_bot_sub_one_iff_eq_zero]
        constructor
        · rintro ⟨hx, h0⟩ k
          by_cases hk : k = j
          · subst hk
            rw [show (fun i => x (i, k)) = 0 from h0]
            exact Submodule.zero_mem _
          · simpa [hk] using hx k
        · intro hx
          have h0 : (fun i => x (i, j)) = 0 := by simpa [hj, mem_bot_sub_one_iff_eq_zero] using hx j
          refine ⟨fun k => ?_, h0⟩
          by_cases hk : k = j
          · subst hk
            rw [h0]
            exact Submodule.zero_mem _
          · simpa [hk] using hx k
  simpa using key Finset.univ

theorem dimOf_eq_pullback_selMat (e : κ ≃ ι) (X : M.Sub κ) : dimOf (M := M) (X.pullback (selMat R e)) = dimOf X := by
  rw [dimOf_eq_dimOf_map (selMat R e)]
  have h₁ : (X.pullback (selMat R e)).map (selMat R e) = X := eq213 fun y => by
    simp only [mem_map_selMat_one, mem_pullback_selMat_one]
    exact ⟨fun ⟨x, hx, h⟩ => h ▸ hx, fun hy => ⟨y ∘ e.symm, by simpa [Function.comp_assoc] using hy,
      by simp [Function.comp_assoc]⟩⟩
  have h₂ : X.pullback (selMat R e) ⊓ LatticeSystem.Sub.pullback (selMat R e) ⊥ = ⊥ := bot_unique fun x hx => mem_bot_sub_one_iff_eq_zero.2 <| by
    have : x ∘ e = 0 := mem_bot_sub_one_iff_eq_zero.1 (mem_pullback_selMat_one.1 hx.2)
    funext i
    simpa using congrFun this (e.symm i)
  rw [h₁, h₂, dimOf_bot_sub_eq, add_zero]

namespace FinAddOne
variable (C : M.FinAddOne)

abbrev up (ι : Type) [Fintype ι] (j : Fin C.n) : M.Sub ι := LatticeSystem.Sub.pow ι (C.c j.castSucc)
abbrev low (ι : Type) [Fintype ι] (j : Fin C.n) : M.Sub ι := LatticeSystem.Sub.pow ι (C.c j.succ)
theorem low_le (j : Fin C.n) : C.low ι j ≤ C.up ι j := pow_le_pow6 (C.anti j.castSucc_lt_succ.le)

def fn237 (j : Fin C.n) (S : M.Sub ι) : M.Sub ι := S ⊓ C.up ι j ⊔ C.low ι j
theorem low_le2 (j : Fin C.n) (S : M.Sub ι) : C.low ι j ≤ C.fn237 j S := le_sup_right
theorem le179 (j : Fin C.n) (S : M.Sub ι) : C.fn237 j S ≤ C.up ι j := sup_le inf_le_right (C.low_le j)
theorem le174 (j : Fin C.n) {S S' : M.Sub ι} (h : S ≤ S') : C.fn237 j S ≤ C.fn237 j S' :=
  sup_le_sup_right (inf_le_inf_right _ h) _
theorem eq414 {j : Fin C.n} {S : M.Sub ι} (h : C.low ι j ≤ S) (h' : S ≤ C.up ι j) : C.fn237 j S = S := by
  rw [fn237, inf_eq_left.2 h', sup_eq_left.2 h]
theorem eq458 (j : Fin C.n) (S : M.Sub ι) : C.fn237 j (C.fn237 j S) = C.fn237 j S :=
  C.eq414 (C.low_le2 j S) (C.le179 j S)
theorem eq297 {j : Fin C.n} {S : M.Sub ι} (h : C.up ι j ≤ S) : C.fn237 j S = C.up ι j := by
  rw [fn237, inf_eq_right.2 h, sup_eq_left.2 (C.low_le j)]
theorem eq_low {j : Fin C.n} {S : M.Sub ι} (h : S ≤ C.low ι j) : C.fn237 j S = C.low ι j :=
  sup_eq_right.2 (inf_le_left.trans h)
theorem dimOf_eq (j : Fin C.n) (S : M.Sub ι) :
    dimOf (C.fn237 j S) - dimOf (C.low ι j) = dimOf (S ⊓ C.up ι j) - dimOf (S ⊓ C.low ι j) := by
  have := dimOf_add_dimOf_eq_dimOf_add_dimOf (S ⊓ C.up ι j) (C.low ι j)
  rw [inf_assoc, inf_eq_right.2 (C.low_le j)] at this
  rw [fn237]; linarith

abbrev fn149 : Type u := (LatticeSystem.Sub.piProd fun j : Fin C.n => C.c j.castSucc).1
def eqEq6 (ι : Type) : (ι → C.fn149) →ₗ[R] (ι → C.eq53.W) :=
  LinearMap.compLeft ((LatticeSystem.Sub.piProd fun j : Fin C.n => C.c j.succ).1.comap (Submodule.subtype _)).mkQ ι
def fn170 (ι : Type) (j : Fin C.n) : (ι → C.fn149) →ₗ[R] (ι → M.W) where
  toFun x i := (x i).1 ((), j)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

omit [Fintype ι] in
theorem surjective_eqEq : Function.Surjective (C.eqEq6 ι) := fun z => by
  choose x hx using fun i => Submodule.mkQ_surjective _ (z i)
  exact ⟨x, funext hx⟩
theorem mem_one2 (x : ι → C.fn149) (j : Fin C.n) : C.fn170 ι j x ∈ (C.up ι j).1 :=
  mem_one_iff_eq_gt_mem.2 fun i => mem_piProd_one_iff_eq_gt.1 (x i).2 j
theorem aux426 (y : Fin C.n → ι → M.W) (hy : ∀ j, y j ∈ (C.up ι j).1) : ∃ x, ∀ j, C.fn170 ι j x = y j :=
  ⟨fun i => ⟨fun p => y p.2 i, mem_piProd_one_iff_eq_gt.2 fun j => mem_one_iff_eq_gt_mem.1 (hy j) i⟩, fun _ => rfl⟩
theorem eqEq_eq_eqEq_iff (x x' : ι → C.fn149) :
    C.eqEq6 ι x = C.eqEq6 ι x' ↔ ∀ j, C.fn170 ι j x - C.fn170 ι j x' ∈ (C.low ι j).1 := by
  simp only [funext_iff, mem_one_iff_eq_gt_mem]
  rw [forall_comm]
  refine forall_congr' fun i => (Submodule.Quotient.eq _).trans ?_
  exact mem_piProd_one_iff_eq_gt
omit [Fintype κ] in
theorem eqEq_actOn_eq_actOn (t : Matrix κ ι R) (x : ι → C.fn149) : C.eqEq6 κ (actOn C.fn149 t x) = actOn C.eq53.W t (C.eqEq6 ι x) := by
  funext k
  simp only [actOn_eq_sum_smul]
  exact (map_sum (Submodule.mkQ _) _ _).trans (Finset.sum_congr rfl fun i _ => map_smul (Submodule.mkQ _) _ _)
omit [Fintype κ] in
theorem actOn_eq_actOn4 (t : Matrix κ ι R) (j : Fin C.n) (x : ι → C.fn149) :
    C.fn170 κ j (actOn C.fn149 t x) = actOn M.W t (C.fn170 ι j x) := by
  funext k
  simp [fn170, actOn_eq_sum_smul]

def iInfOneComapMapEqEq (S : Fin C.n → M.Sub ι) : Submodule R (ι → C.eq53.W) :=
  (⨅ j, (C.fn237 j (S j)).1.comap (C.fn170 ι j)).map (C.eqEq6 ι)
theorem eqEq_mem_iInf_iff (S : Fin C.n → M.Sub ι) (x : ι → C.fn149) :
    C.eqEq6 ι x ∈ C.iInfOneComapMapEqEq S ↔ ∀ j, C.fn170 ι j x ∈ (C.fn237 j (S j)).1 := by
  simp only [iInfOneComapMapEqEq, Submodule.mem_map, Submodule.mem_iInf, Submodule.mem_comap]
  refine ⟨fun ⟨x', hx', e⟩ j => ?_, fun h => ⟨x, h, rfl⟩⟩
  simpa using Submodule.sub_mem _ (hx' j) (C.low_le2 j (S j) ((C.eqEq_eq_eqEq_iff x' x).1 e j))
def fn248 (ι : Type) : ι × Fin C.n ≃ ι × Unit × Fin C.n where
  toFun p := (p.1, (), p.2)
  invFun p := (p.1, p.2.2)
theorem carrierEq_iInf_eq_piProd (S : Fin C.n → M.Sub ι) : LatticeSystem.carrierEqAbsExists _ _ (C.iInfOneComapMapEqEq S) =
    ((LatticeSystem.Sub.piProd fun j => C.fn237 j (S j)).pullback (selMat R (C.fn248 ι))).1 := by
  ext x
  rw [mem_pullback_selMat_one, mem_piProd_one_iff_eq_gt]
  constructor
  · rintro ⟨h, hx⟩
    exact (C.eqEq_mem_iInf_iff S fun i => ⟨_, h i⟩).1 hx
  · intro hx
    have h : ∀ i, (fun k => x (i, k)) ∈ (LatticeSystem.Sub.piProd fun j : Fin C.n => C.c j.castSucc).1 := fun i =>
      mem_piProd_one_iff_eq_gt.2 fun j => mem_one_iff_eq_gt_mem.1 (C.le179 j _ (hx j)) i
    exact ⟨h, (C.eqEq_mem_iInf_iff S fun i => ⟨_, h i⟩).2 hx⟩
theorem iInf_mem2 (S : Fin C.n → M.Sub ι) : C.iInfOneComapMapEqEq S ∈ C.eq53.D ι := by
  change LatticeSystem.carrierEqAbsExists _ _ (C.iInfOneComapMapEqEq S) ∈ M.D _
  rw [carrierEq_iInf_eq_piProd]
  exact Subtype.property _
def eq5 (S : Fin C.n → M.Sub ι) : C.eq53.Sub ι := ⟨C.iInfOneComapMapEqEq S, C.iInf_mem2 S⟩
theorem mem_iff2 {S : Fin C.n → M.Sub ι} {x : ι → C.fn149} :
    C.eqEq6 ι x ∈ (C.eq5 S).1 ↔ ∀ j, C.fn170 ι j x ∈ (C.fn237 j (S j)).1 := C.eqEq_mem_iInf_iff S x
theorem le184 {A B : C.eq53.Sub ι} (h : ∀ x, C.eqEq6 ι x ∈ A.1 → C.eqEq6 ι x ∈ B.1) : A ≤ B := fun z hz => by
  obtain ⟨x, rfl⟩ := C.surjective_eqEq z
  exact h x hz
theorem eq393 {A B : C.eq53.Sub ι} (h : ∀ x, C.eqEq6 ι x ∈ A.1 ↔ C.eqEq6 ι x ∈ B.1) : A = B :=
  le_antisymm (C.le184 fun x => (h x).1) (C.le184 fun x => (h x).2)

theorem le249 {S S' : Fin C.n → M.Sub ι} (h : ∀ j, C.fn237 j (S j) ≤ C.fn237 j (S' j)) :
    C.eq5 S ≤ C.eq5 S' := C.le184 fun _ hx => C.mem_iff2.2 fun j => h j (C.mem_iff2.1 hx j)
theorem eq438 {S S' : Fin C.n → M.Sub ι} (h : ∀ j, C.fn237 j (S j) = C.fn237 j (S' j)) :
    C.eq5 S = C.eq5 S' := le_antisymm (C.le249 fun j => (h j).le) (C.le249 fun j => (h j).ge)
theorem eq_gt_eq10 (S : Fin C.n → M.Sub ι) : C.eq5 (fun j => C.fn237 j (S j)) = C.eq5 S :=
  C.eq438 fun j => C.eq458 j _
theorem eq_top10 {S : Fin C.n → M.Sub ι} (h : ∀ j, C.up ι j ≤ S j) : C.eq5 S = ⊤ :=
  top_unique (C.le184 fun x _ => C.mem_iff2.2 fun j => C.eq297 (h j) ▸ C.mem_one2 x j)
theorem eq_bot7 {S : Fin C.n → M.Sub ι} (h : ∀ j, S j ≤ C.low ι j) : C.eq5 S = ⊥ :=
  bot_unique (C.le184 fun x hx => mem_bot_sub_one_iff_eq_zero.2 <| by
    rw [← (C.eqEq6 ι).map_zero, eqEq_eq_eqEq_iff]
    intro j
    simpa [C.eq_low (h j)] using C.mem_iff2.1 hx j)

theorem defFin_eq_gt (S : M.Sub ι) : C.defFinAddEq ι S = C.eq5 fun _ => S := C.eq393 fun x => by
  have h := (C.sub_eq_and_top ι).choose_spec.2.2 S fun p => (x p.1).1 p.2
  rw [mem_iff2]
  refine Iff.trans ?_ h
  exact ⟨fun hx => ⟨fun i => (x i).2, hx⟩, fun ⟨_, hx⟩ => hx⟩

theorem dimOf_eq_sum_dimOf2 (S : Fin C.n → M.Sub ι) :
    dimOf (M := C.eq53) (C.eq5 S) = ∑ j, (dimOf (C.fn237 j (S j)) - dimOf (C.low ι j)) := by
  have e : ∀ T : Fin C.n → M.Sub ι, (⟨LatticeSystem.carrierEqAbsExists _ _ (C.eq5 T).1, (C.eq5 T).2⟩ : M.Sub (ι × Unit × Fin C.n)) =
      (LatticeSystem.Sub.piProd fun j => C.fn237 j (T j)).pullback (selMat R (C.fn248 ι)) := fun T => Subtype.ext (C.carrierEq_iInf_eq_piProd T)
  rw [dimOf, ← C.eq_bot7 (S := C.low ι) fun _ => le_rfl]
  change (M.rel ⟨LatticeSystem.carrierEqAbsExists _ _ (C.eq5 S).1, (C.eq5 S).2⟩
    ⟨LatticeSystem.carrierEqAbsExists _ _ (C.eq5 (C.low ι)).1, (C.eq5 (C.low ι)).2⟩).toReal = _
  simp only [e, C.eq_low le_rfl]
  rw [rel_toReal_eq_dimOf (aux293 _ (piProd_le_piProd fun j => C.low_le2 j _)), dimOf_eq_pullback_selMat, dimOf_eq_pullback_selMat,
    dimOf_eq_piProd_eq, dimOf_eq_piProd_eq, Finset.sum_sub_distrib]

theorem eq_gt12 (S S' : Fin C.n → M.Sub ι) :
    C.eq5 S ⊓ C.eq5 S' = C.eq5 fun j => C.fn237 j (S j) ⊓ C.fn237 j (S' j) := C.eq393 fun x => by
  have e : ∀ j, C.fn237 j (C.fn237 j (S j) ⊓ C.fn237 j (S' j)) = C.fn237 j (S j) ⊓ C.fn237 j (S' j) := fun j =>
    C.eq414 (le_inf (C.low_le2 _ _) (C.low_le2 _ _)) (inf_le_left.trans (C.le179 _ _))
  simp only [mem_one_iff_mem_one_and_mem, mem_iff2, e, forall_and]

theorem eq_gt11 (S S' : Fin C.n → M.Sub ι) :
    C.eq5 S ⊔ C.eq5 S' = C.eq5 fun j => C.fn237 j (S j) ⊔ C.fn237 j (S' j) := by
  have e : ∀ j, C.fn237 j (C.fn237 j (S j) ⊔ C.fn237 j (S' j)) = C.fn237 j (S j) ⊔ C.fn237 j (S' j) := fun j =>
    C.eq414 ((C.low_le2 _ _).trans le_sup_left) (sup_le (C.le179 _ _) (C.le179 _ _))
  refine le_antisymm (sup_le (C.le249 fun j => (e j).symm ▸ le_sup_left)
    (C.le249 fun j => (e j).symm ▸ le_sup_right)) (C.le184 fun x hx => ?_)
  simp only [mem_iff2, e, mem_one_iff_exists_mem_one_exists] at hx
  choose y hy z hz h using hx
  obtain ⟨y', hy'⟩ := C.aux426 y fun j => C.le179 j _ (hy j)
  refine mem_one_iff_exists_mem_one_exists.2 ⟨C.eqEq6 ι y', C.mem_iff2.2 fun j => hy' j ▸ hy j, C.eqEq6 ι (x - y'), C.mem_iff2.2 fun j => ?_,
    by rw [← map_add, add_sub_cancel]⟩
  rw [map_sub, hy', ← h, add_sub_cancel_left]
  exact hz j

theorem map_eq_gt_map (t : Matrix κ ι R) (S : Fin C.n → M.Sub ι) :
    (C.eq5 S).map t = C.eq5 fun j => (S j ⊓ C.up ι j).map t := by
  have e : ∀ j, C.fn237 j ((S j ⊓ C.up ι j).map t) = (S j ⊓ C.up ι j).map t ⊔ C.low κ j := fun j => by
    rw [fn237, inf_eq_left.2 ((map_le_map2 t inf_le_right).trans (pow_map_le_pow t _))]
  refine le_antisymm (map_le_iff_le_pullback.2 (C.le184 fun x hx => ?_)) (C.le184 fun x hx => ?_)
  · rw [mem_pullback_one_iff_actOn_mem_one, ← eqEq_actOn_eq_actOn, mem_iff2]
    intro j
    have : (C.fn237 j (S j)).map t ≤ (S j ⊓ C.up ι j).map t ⊔ C.low κ j := by
      rw [fn237, LatticeSystem.Sub.map3]
      exact sup_le_sup_left (pow_map_le_pow t _) _
    rw [actOn_eq_actOn4, e]
    exact this ⟨_, C.mem_iff2.1 hx j, rfl⟩
  · simp only [mem_iff2, e, mem_one_iff_exists_mem_one_exists, mem_map_one_iff_exists_mem_one] at hx
    choose y hy z hz h using hx
    choose w hw hy using hy
    obtain ⟨w', hw'⟩ := C.aux426 w fun j => (hw j).2
    refine ⟨C.eqEq6 ι w', C.mem_iff2.2 fun j => hw' j ▸ (le_sup_left : _ ≤ C.fn237 j (S j)) (hw j), ?_⟩
    rw [← eqEq_actOn_eq_actOn, eq_comm, eqEq_eq_eqEq_iff]
    intro j
    rw [actOn_eq_actOn4, hw', hy, ← h, add_sub_cancel_left]
    exact hz j

theorem pullback_eq_gt_pullback (t : Matrix κ ι R) (S : Fin C.n → M.Sub κ) :
    (C.eq5 S).pullback t = C.eq5 fun j => (C.fn237 j (S j)).pullback t := C.eq393 fun x => by
  rw [mem_pullback_one_iff_actOn_mem_one, ← eqEq_actOn_eq_actOn, mem_iff2, mem_iff2]
  refine forall_congr' fun j => ?_
  have low : C.low ι j ≤ (C.fn237 j (S j)).pullback t := map_le_iff_le_pullback.1 ((pow_map_le_pow t _).trans (C.low_le2 j _))
  have e : C.fn237 j ((C.fn237 j (S j)).pullback t) = (C.fn237 j (S j)).pullback t ⊓ C.up ι j :=
    sup_eq_left.2 (le_inf low (C.low_le j))
  rw [actOn_eq_actOn4, e]
  exact ⟨fun h => ⟨h, C.mem_one2 x j⟩, fun h => h.1⟩

theorem oplus_eq_oplus4 (j : Fin C.n) (S : M.Sub ι) (T : M.Sub κ) :
    C.fn237 j (S.oplus T) = (C.fn237 j S).oplus (C.fn237 j T) := by
  simp only [fn237, up, low, pow_eq_pow_oplus_pow, oplus_eq_oplus2, oplus_eq_oplus]

def eqDefFinEq : FintypeSubImp M C.eq53 where
  eq53 ι _ := C.defFinAddEq ι
  dimOfEqDimOf ι _ := (C.sub_eq_and_top ι).choose_spec.1
  top_eq ι _ := (C.sub_eq_and_top ι).choose_spec.2.1
  map_le t A := by
    rw [defFin_eq_gt, defFin_eq_gt, map_eq_gt_map]
    exact C.le249 fun j => C.le174 j (map_le_map2 t inf_le_left)
  le_comap t B := by
    rw [defFin_eq_gt, defFin_eq_gt, pullback_eq_gt_pullback]
    refine C.le249 fun j => ?_
    refine sup_le (le_sup_of_le_left (le_inf (map_le_iff_le_pullback.1 ?_) inf_le_right)) le_sup_right
    exact le_sup_of_le_left (le_inf ((map_le_map2 t inf_le_left).trans (pullback_map_le t B))
      ((map_le_map2 t inf_le_right).trans (pow_map_le_pow t _)))
  field86 A B := C.eq393 fun x => by
    rw [defFin_eq_gt, defFin_eq_gt, defFin_eq_gt, mem_oplus_one_iff_eq_gt_inl, mem_iff2]
    simp only [oplus_eq_oplus4, mem_oplus_one_iff_eq_gt_inl, forall_and]
    exact and_congr (C.mem_iff2 (x := fun i => x (.inl i))).symm (C.mem_iff2 (x := fun i => x (.inr i))).symm

theorem dimOf_eq_defFin_eq_dimOf (S : M.Sub ι) : dimOf (M := C.eq53) (C.defFinAddEq ι S) = dimOf S := (C.sub_eq_and_top ι).choose_spec.1 S
theorem defFin_top_eq_top : C.defFinAddEq ι ⊤ = ⊤ := (C.sub_eq_and_top ι).choose_spec.2.1
theorem defFin_bot_eq_bot : C.defFinAddEq ι ⊥ = ⊥ := by rw [defFin_eq_gt]; exact C.eq_bot7 fun _ => bot_le
theorem totalOf_eq_totalOf : C.eq53.totalOf = M.totalOf := by rw [totalOf, ← defFin_top_eq_top, dimOf_eq_defFin_eq_dimOf, totalOf]

end FinAddOne
end FinSystem
end CoreLib
