module

public import Arithmetic.CoreLib.ModP.ISupGeDef
public import Arithmetic.CoreLib.ModP.DefFieldMatrix
public import Arithmetic.CoreLib.LatticeSystem.BotSubMapEndEq

@[expose] public section

open scoped BigOperators
noncomputable section
namespace CoreLib.ModP.NSMapEndLe
open FinSystem
variable {K : Type} [Field K] {M : FinSystem.{0} K} (G : ImpIdemMulEqNe M)

theorem one_mem_oneComap3 {f : M.toLatticeSystem.carrierEqAbsExistsMemMul_mem'} {i : ℤ} {S : M.Sub Unit} (h : ∀ l ≥ i, mapEndTopDef (f * G.π l) ≤ S) {w : M.W}
    (hw : w ∈ oneComapEqGt (G.iSupGeDef i)) : f.1 w ∈ oneComapEqGt S :=
  (G.iSup_mapEnd_eq_iSup_ge_mapEnd_mul f i).le.trans (iSup₂_le h) ⟨_, hw, rfl⟩

theorem one_mem_oneComap4 {f : M.toLatticeSystem.carrierEqAbsExistsMemMul_mem'} {i : ℤ} {S : M.Sub Unit} (h : ∀ l < i, mapEndTopDef (f * G.π l) ≤ S) {w : M.W}
    (hw : w ∈ oneComapEqGt (G.ltLt i)) : f.1 w ∈ oneComapEqGt S :=
  (G.ltLt_mapEnd_eq_iSup f i).le.trans (iSup₂_le h) ⟨_, hw, rfl⟩

theorem mapEnd_zero_carrierEq_le (S : M.Sub Unit) : mapEndTopDef (0 : M.toLatticeSystem.carrierEqAbsExistsMemMul_mem') ≤ S := by
  rintro _ ⟨x, -, rfl⟩
  exact S.1.zero_mem

theorem mapEnd_le_iSup {i l : ℤ} (h : i ≤ l) : mapEndTopDef (G.π l) ≤ G.iSupGeDef i := le_iSup₂ (f := fun l (_ : l ≥ i) => mapEndTopDef (G.π l)) l h
theorem mapEnd_le_ltLt {i l : ℤ} (h : l < i) : mapEndTopDef (G.π l) ≤ G.ltLt i := le_iSup₂ (f := fun l (_ : l < i) => mapEndTopDef (G.π l)) l h

theorem one_mem_oneComap_iSup (i : ℤ) (w : M.W) : (G.π i).1 w ∈ oneComapEqGt (G.iSupGeDef i) := mapEnd_le_iSup G le_rfl ⟨fun _ => w, trivial, rfl⟩

theorem one_mem_oneComap2 {i : ℤ} {w : M.W} (hw : w ∈ oneComapEqGt (G.iSupGeDef (i + 1))) (S : M.Sub Unit) : (G.π i).1 w ∈ oneComapEqGt S :=
  one_mem_oneComap3 G (fun l hl => by rw [G.neImpImp i l (by omega)]; exact mapEnd_zero_carrierEq_le S) hw

theorem one_mem_oneComap {i : ℤ} {S : M.Sub Unit} (h₁ : G.ltLt i ≤ S) (h₂ : S ≤ G.ltLt (i + 1)) {w : M.W}
    (hw : w ∈ oneComapEqGt S) : (G.π i).1 w ∈ oneComapEqGt S := by
  have : (1 - G.π i).1 w ∈ oneComapEqGt S := one_mem_oneComap4 G (fun l hl => by
    rcases eq_or_ne i l with rfl | x2
    · rw [sub_mul, one_mul, G.idem, sub_self]; exact mapEnd_zero_carrierEq_le S
    · rw [sub_mul, one_mul, G.neImpImp i l x2, sub_zero]; exact (mapEnd_le_ltLt G (by omega)).trans h₁) (oneComap_le_oneComap h₂ hw)
  simpa using sub_mem hw this

theorem sum_mem_mul_eq_mem_zero (s : Finset ℤ) (l : ℤ) : (∑ i ∈ s, G.π i) * G.π l = if l ∈ s then G.π l else 0 := by
  rw [Finset.sum_mul, ← Finset.sum_ite_eq' s l fun _ => G.π l]
  refine Finset.sum_congr rfl fun i _ => ?_
  split_ifs with h
  · rw [h, G.idem]
  · exact G.neImpImp i l h

theorem one_sub_sum_mem (T : ℤ) (w : M.W) : (1 - ∑ i ∈ Finset.Ico (-T) T, G.π i).1 w ∈ oneComapEqGt (G.iSupGeDef T ⊔ G.ltLt (-T)) := by
  have : (fun _ => w) ∈ (G.iSupGeDef T ⊔ G.ltLt T).1 := by rw [(G.isCompl5 T).sup_eq_top]; trivial
  obtain ⟨u, hu, v, fn94, h⟩ := LatticeSystem.Sub.mem_one_iff_exists_mem_one_exists.1 this
  rw [← show u () + v () = w from congrFun h (), map_add]
  refine add_mem (one_mem_oneComap3 G (fun l hl => ?_) (mem_one_iff_mem_oneComap.1 hu))
    (one_mem_oneComap4 G (fun l hl => ?_) (mem_one_iff_mem_oneComap.1 fn94))
  · rw [sub_mul, one_mul, sum_mem_mul_eq_mem_zero, ite_eq_right (by simp; omega), sub_zero]
    exact (mapEnd_le_iSup G hl).trans le_sup_left
  · rw [sub_mul, one_mul, sum_mem_mul_eq_mem_zero]
    split_ifs with h
    · rw [sub_self]; exact mapEnd_zero_carrierEq_le _
    · rw [sub_zero]
      exact (mapEnd_le_ltLt G (by simp at h; omega)).trans le_sup_right

def iSupLtLtSub (Pred53 : ℤ → M.Sub Unit) (T : ℤ) : M.Sub Unit :=
  G.iSupGeDef T ⊔ G.ltLt (-T) ⊔ (Finset.Ico (-T) T).sup fun i => G.iSupGeDef i ⊓ Pred53 i

variable {Pred53 : ℤ → M.Sub Unit} {T : ℤ}

theorem mem_oneComap_iSup_pred {w : M.W} (h : ∀ i ∈ Finset.Ico (-T) T, (G.π i).1 w ∈ oneComapEqGt (Pred53 i)) : w ∈ oneComapEqGt (iSupLtLtSub G Pred53 T) := by
  have h₁ : (1 - ∑ i ∈ Finset.Ico (-T) T, G.π i).1 w ∈ oneComapEqGt (iSupLtLtSub G Pred53 T) := oneComap_le_oneComap le_sup_left (one_sub_sum_mem G T w)
  have h₂ : ∑ i ∈ Finset.Ico (-T) T, (G.π i).1 w ∈ oneComapEqGt (iSupLtLtSub G Pred53 T) := sum_mem fun i hi =>
    oneComap_le_oneComap ((Finset.le_sup (f := fun i => G.iSupGeDef i ⊓ Pred53 i) hi).trans le_sup_right) ⟨one_mem_oneComap_iSup G i w, h i hi⟩
  simpa using add_mem h₁ h₂

theorem aux_one_sum_sub (h₁ : ∀ i, G.ltLt i ≤ Pred53 i) (h₂ : ∀ i, Pred53 i ≤ G.ltLt (i + 1)) {J : Type} [Fintype J]
    {f : J → M.W} {b : J → K} {c : ℤ → K}
    (h : ∀ i ∈ Finset.Ico (-T) T, ∀ j, f j ∈ oneComapEqGt (G.iSupGeDef (i + 1)) ∨ f j ∈ oneComapEqGt (Pred53 i) ∨ b j = c i) :
    (G.aux43 c).1 (∑ j, f j) - ∑ j, b j • f j ∈ oneComapEqGt (iSupLtLtSub G Pred53 T) := by
  refine mem_oneComap_iSup_pred G fun i hi => ?_
  have e : (G.π i).1 ((G.aux43 c).1 (∑ j, f j)) = c i • (G.π i).1 (∑ j, f j) :=
    LinearMap.congr_fun (congrArg Subtype.val (G.mul_aux_eq_smul c i)) _
  rw [map_sub, e, map_sum, map_sum, Finset.smul_sum, ← Finset.sum_sub_distrib]
  refine sum_mem fun j _ => ?_
  rw [map_smul, ← sub_smul]
  rcases h i hi j with hj | hj | hj
  · exact Submodule.smul_mem _ _ (one_mem_oneComap2 G hj _)
  · exact Submodule.smul_mem _ _ (one_mem_oneComap G (h₁ i) (h₂ i) hj)
  · rw [hj, sub_self, zero_smul]; exact zero_mem _

theorem dimOf_sup_le {J : Type} (s : Finset J) (A : J → M.Sub Unit) : dimOf (s.sup A) ≤ ∑ j ∈ s, dimOf (A j) := by
  induction s using Finset.cons_induction with
  | empty => exact dimOf_bot_sub_eq.le
  | cons j s hj ih => rw [Finset.sup_cons, Finset.sum_cons]; exact (dimOf_le_dimOf_add_dimOf _ _).trans (add_le_add le_rfl ih)

theorem dimOf_iSup_pred_le_dimOf_iSup_add : dimOf (iSupLtLtSub G Pred53 T) ≤ dimOf (G.iSupGeDef T) + dimOf (G.ltLt (-T)) + ∑ i ∈ Finset.Ico (-T) T, dimOf (G.iSupGeDef i ⊓ Pred53 i) :=
  (dimOf_le_dimOf_add_dimOf _ _).trans (add_le_add (dimOf_le_dimOf_add_dimOf _ _) (dimOf_sup_le _ _))

end CoreLib.ModP.NSMapEndLe
