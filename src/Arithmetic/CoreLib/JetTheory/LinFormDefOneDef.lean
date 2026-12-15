module
public import Arithmetic.CoreLib.JetTheory.ReflTransGen
import Arithmetic.CoreLib.JetTheory.LocAndComp
import Arithmetic.CoreLib.JetTheory.BaerZMod

@[expose] public section
open scoped NNReal BigOperators
set_option linter.unusedSectionVars false
noncomputable section
namespace CoreLib.JetTheory
open MetricCone ModP
variable {p m : ℕ} (ι : ℕ ↪ ℕ)

abbrev linFormDefOneDef (a : VecPow p m) : Omega → ZMod (p ^ (m + 1)) := linForm _ ι a
def oneDefEqMap (N : Struct50 p m) : Omega → N → ZMod (p ^ (m + 1)) := fun ω a => linFormDefOneDef ι a.1 ω

private def eqMap_add'EqCongrFunMap_smul' (ω : Omega) : VecPow p m →ₗ[ZMod (p ^ (m + 1))] ZMod (p ^ (m + 1)) where
  toFun a := linFormDefOneDef ι a ω
  map_add' a b := congrFun (linForm_add_eq_linForm_add_linForm ι a b) ω
  map_smul' c a := congrFun (linForm_smul_eq_gt ι c a) ω

private def sumFinSmul {d : ℕ} (x : Fin d → ZMod (p ^ (m + 1))) : VecPow p m →ₗ[ZMod (p ^ (m + 1))] ZMod (p ^ (m + 1)) :=
  ∑ l : Fin d, x l • Finsupp.lapply (l : ℕ)

private def mk'EqGt (N : Struct50 p m) (d : ℕ) : (Fin d → ZMod (p ^ (m + 1))) →+ N → ZMod (p ^ (m + 1)) :=
  .mk' (fun x a => sumFinSmul x a.1) fun x y => funext fun a => by simp [sumFinSmul, add_mul, Finset.sum_add_distrib]

variable {ι} [Fact p.Prime] {N N' : Struct50 p m} {g : fn85 p m} {d : ℕ} {j : Fin d → ℕ}

private theorem le_pow_add_one2 : 2 ≤ p ^ (m + 1) := (Fact.out : p.Prime).two_le.trans (Nat.le_self_pow m.succ_ne_zero p)

private theorem oneDef_eq_oneDef_iff {ω ω' : Omega} : oneDefEqMap ι N ω = oneDefEqMap ι N ω' ↔ N ≤ (eqMap_add'EqCongrFunMap_smul' ι ω).eqLocus (eqMap_add'EqCongrFunMap_smul' ι ω') :=
  ⟨fun h a ha => congrFun h ⟨a, ha⟩, fun h => funext fun a => h a.2⟩

private theorem sumFin_fin_eq_gt (ψ : VecPow p m →ₗ[ZMod (p ^ (m + 1))] ZMod (p ^ (m + 1))) {a : VecPow p m} (ha : a ∈ low p m d) :
    sumFinSmul (fun l : Fin d => ψ (basisVec l)) a = ψ a := by
  rw [low, Finsupp.supported_eq_span_single] at ha
  refine LinearMap.eqOn_span' ?_ ha
  rintro _ ⟨l, hl, rfl⟩
  obtain ⟨l, rfl⟩ : ∃ l' : Fin d, (l' : ℕ) = l := ⟨⟨l, hl⟩, rfl⟩
  simp [sumFinSmul, Finsupp.single_apply, Fin.val_inj]

private theorem mem_mkEq_ker_iff {x : Fin d → ZMod (p ^ (m + 1))} : x ∈ (mk'EqGt N d).ker ↔ ∀ a ∈ N, sumFinSmul x a = 0 :=
  ⟨fun h a ha => congrFun h ⟨a, ha⟩, fun h => funext fun a => h a a.2⟩

private theorem oneDef_eq_mkEq_comp (h : N ≤ low p m d) :
    oneDefEqMap ι N = mk'EqGt N d ∘ fun ω (l : Fin d) => coordOf (p ^ (m + 1)) (ι l) ω := by
  funext ω a
  simp only [← linForm_single_one_eq]
  exact (sumFin_fin_eq_gt (eqMap_add'EqCongrFunMap_smul' ι ω) (h a.2)).symm

private theorem mkEq_ker_eq_mkEq (h : N ≤ low p m d) (h' : N' ≤ low p m d) :
    (mk'EqGt (N ⊓ N') d).ker = (mk'EqGt N d).ker ⊔ (mk'EqGt N' d).ker := by
  refine le_antisymm (fun x hx => ?_) (sup_le (fun x hx => ?_) fun x hx => ?_)
  · obtain ⟨ψ, x2, x3⟩ := NSBaerZMod.eq88 (sumFinSmul x) (mem_mkEq_ker_iff.1 hx)
    refine AddSubgroup.mem_sup.2 ⟨x - fun l : Fin d => ψ (basisVec l), ?_, fun l => ψ (basisVec l), ?_, sub_add_cancel _ _⟩
    · exact (mk'EqGt N d).sub_mem_ker_iff.2 (funext fun a => ((sumFin_fin_eq_gt ψ (h a.2)).trans (x2 a a.2)).symm)
    · exact mem_mkEq_ker_iff.2 fun a ha => (sumFin_fin_eq_gt ψ (h' ha)).trans (x3 a ha)
  · exact mem_mkEq_ker_iff.2 fun a ha => mem_mkEq_ker_iff.1 hx a ha.1
  · exact mem_mkEq_ker_iff.2 fun a ha => mem_mkEq_ker_iff.1 hx a ha.2

private theorem zMod_pow_add_one2 {i : ℕ} (hi : i ≤ m + 1) (x y : ZMod (p ^ (m + 1))) :
    (p : ZMod (p ^ (m + 1))) ^ (m + 1 - i) * x = (p : ZMod (p ^ (m + 1))) ^ (m + 1 - i) * y ↔
      truncMod p i x = truncMod p i y := by
  have split : p ^ (m + 1) = p ^ (m + 1 - i) * p ^ i := by rw [← pow_add, Nat.sub_add_cancel hi]
  have cast : ∀ z : ZMod (p ^ (m + 1)),
      (p : ZMod (p ^ (m + 1))) ^ (m + 1 - i) * z = (p ^ (m + 1 - i) * z.val : ℕ) := fun z => by simp
  rw [cast, cast, truncMod, truncMod, ZMod.natCast_eq_natCast_iff, ZMod.natCast_eq_natCast_iff]
  nth_rw 1 [split]
  exact Nat.ModEq.mul_left_cancel_iff' (pow_ne_zero _ (Fact.out : p.Prime).ne_zero)

private theorem oneDef_eq_oneDef_iff_truncMod_linForm_absEq (hj : ∀ l, j l ≤ m + 1) {ω ω' : Omega} : oneDefEqMap ι (fn264 g j) ω = oneDefEqMap ι (fn264 g j) ω' ↔
    ∀ l, truncMod p (j l) (linFormDefOneDef ι (ModP.absEqGt g l) ω) = truncMod p (j l) (linFormDefOneDef ι (ModP.absEqGt g l) ω') := by
  rw [oneDef_eq_oneDef_iff, fn264, iSup_le_iff]
  refine forall_congr' fun l => ?_
  rw [addMul, Submodule.span_singleton_le_iff_mem, LinearMap.mem_eqLocus, LinearMap.map_smul, LinearMap.map_smul]
  exact zMod_pow_add_one2 (hj l) _ _

theorem isUniform_eq_gt_linForm3 (g : fn85 p m) (d : ℕ) : IsUniform fun ω (l : Fin d) => linFormDefOneDef ι (ModP.absEqGt g l) ω := by
  convert (isUniform_eq_gt_coordOf2 (le_pow_add_one2 (p := p) (m := m)) (Fin.valEmbedding.trans ι)).permute (fn258 _ ι g) using 1
  funext ω l
  rw [linFormDefOneDef, ModP.absEqGt, ← permute_linForm_eq_linForm_one ι le_pow_add_one2, linForm_single_one_eq]
  rfl
theorem isUniform_linForm {a : VecPow p m} (h : ExistsAbsEqZero a) : IsUniform (linFormDefOneDef ι a) := by
  obtain ⟨g, rfl⟩ := h
  exact (isUniform_eq_gt_iff.1 (isUniform_eq_gt_linForm3 g 1)).1 0
theorem dependsOn_oneDef_rangeImage_pow (h : N ≤ low p m d) : DependsOn (oneDefEqMap ι N) (rangeImageEq (p ^ (m + 1)) ι d : Set CoordIdx) :=
  fun _ _ agree => funext fun a => dependsOn_linForm_rangeImage_set ι (fun _ hl => Finset.mem_range.2 (h a.2 hl)) agree
theorem factorsThru_oneDef (h : N ≤ N') : FactorsThru (oneDefEqMap ι N) (oneDefEqMap ι N') :=
  fun _ _ e => oneDef_eq_oneDef_iff.2 (h.trans (oneDef_eq_oneDef_iff.1 e))
theorem factorsThru_oneDef_fin_eq (hj : ∀ l, j l ≤ m + 1) :
    FactorsThru (oneDefEqMap ι (fn264 g j)) (fun ω (l : Fin d) => truncMod p (j l) (linFormDefOneDef ι (ModP.absEqGt g l) ω)) ∧
    FactorsThru (fun ω (l : Fin d) => truncMod p (j l) (linFormDefOneDef ι (ModP.absEqGt g l) ω)) (oneDefEqMap ι (fn264 g j)) :=
  ⟨fun _ _ e => (oneDef_eq_oneDef_iff_truncMod_linForm_absEq hj).2 (congrFun e), fun _ _ e => funext ((oneDef_eq_oneDef_iff_truncMod_linForm_absEq hj).1 e)⟩
theorem permute_linForm_eq_linForm2 (g : fn85 p m) (a : VecPow p m) : permute (fn258 _ ι g) (linFormDefOneDef ι a) = linFormDefOneDef ι (g.1 a) := permute_linForm_eq_linForm_one ι le_pow_add_one2 g a
theorem locAnd_oneDef (h : N.FG) (h' : N'.FG) : LocAndLoc (oneDefEqMap ι N) (oneDefEqMap ι N') (oneDefEqMap ι (N ⊓ N')) := by
  obtain ⟨d, hd⟩ := iff_exists_le_low.1 (h.sup h')
  obtain ⟨h6, h8⟩ := sup_le_iff.1 hd
  rw [oneDef_eq_mkEq_comp h6, oneDef_eq_mkEq_comp h8, oneDef_eq_mkEq_comp (inf_le_left.trans h6)]
  exact NSBaerZMod.locAnd_comp (isUniform_eq_gt_coordOf2 le_pow_add_one2 (Fin.valEmbedding.trans ι)) _ _ _ (mkEq_ker_eq_mkEq h6 h8)

end CoreLib.JetTheory
