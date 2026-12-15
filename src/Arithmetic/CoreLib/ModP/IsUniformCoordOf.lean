module

public import Arithmetic.CoreLib.ModP.LocEqGt
public import Arithmetic.CoreLib.ModP.EqZModInvFun

@[expose] public section

open scoped BigOperators
noncomputable section
namespace CoreLib.ModP.NSAbsPrOf

variable {q q' : ℕ}

theorem dependsOn_coordOf_coordIdx_finset_coordIdx_set (q l : ℕ) : DependsOn (coordOf q l) (({coordIdx q l} : Finset CoordIdx) : Set CoordIdx) :=
  fun ω ω' h => by simp only [coordOf, h (coordIdx q l) (by simp)]

def fn158 [NeZero q] (h : 2 ≤ q) (l : ℕ) : Fin (Alphabet.size (coordIdx q l)) ≃ ZMod q :=
  (finCongr (Nat.sub_add_cancel h)).trans (eqZModInvFun q)
theorem coordOf_eq_coordIdx [NeZero q] (h : 2 ≤ q) (l : ℕ) (ω : Omega) : coordOf q l ω = fn158 h l (ω (coordIdx q l)) := rfl

theorem isUniform_coordOf3 [NeZero q] (h : 2 ≤ q) (l : ℕ) : IsUniform (coordOf q l) :=
  (isUniform_eq_gt_coordOf2 h (σ := Unit) ⟨fun _ => l, fun _ _ _ => rfl⟩).comp (cardDiv (Equiv.funUnique Unit _))

theorem indep_coordOf {l l' : ℕ} (ne : coordIdx q l ≠ coordIdx q' l') : Indep (coordOf q l) (coordOf q' l') :=
  indep11 (dependsOn_coordOf_coordIdx_finset_coordIdx_set q l) (dependsOn_coordOf_coordIdx_finset_coordIdx_set q' l') (by simpa using ne)

section Shift
variable [NeZero q] (h : 2 ≤ q) (field84 : ℕ) (q' field67 : ℕ)

def fn281 (v : ℤ) (ω : Omega) : Omega :=
  Function.update ω (coordIdx q field84) ((fn158 h field84).symm (coordOf q field84 ω - (v * (coordOf q' field67 ω).val : ℤ)))

theorem coordOf_field_eq_coordOf (v : ℤ) (ω : Omega) :
    coordOf q field84 (fn281 h field84 q' field67 v ω) = coordOf q field84 ω - (v * (coordOf q' field67 ω).val : ℤ) := by
  rw [coordOf_eq_coordIdx h, fn281, Function.update_self, Equiv.apply_symm_apply]
theorem field_eq2 (v : ℤ) (ω : Omega) {n : CoordIdx} (hn : n ≠ coordIdx q field84) : fn281 h field84 q' field67 v ω n = ω n :=
  Function.update_of_ne hn _ _
theorem zero_eq16 (ω : Omega) : fn281 h field84 q' field67 0 ω = ω := by
  simp [fn281, coordOf_eq_coordIdx h]

variable {field84 q' field67} (ne : coordIdx q field84 ≠ coordIdx q' field67)
include ne
theorem coordOf_field_eq_coordOf_field (v : ℤ) (ω : Omega) : coordOf q' field67 (fn281 h field84 q' field67 v ω) = coordOf q' field67 ω := by
  rw [coordOf, field_eq2 _ _ _ _ _ _ ne.symm, coordOf]
theorem eq_add14 (v v' : ℤ) (ω : Omega) :
    fn281 h field84 q' field67 v (fn281 h field84 q' field67 v' ω) = fn281 h field84 q' field67 (v + v') ω := by
  rw [fn281, coordOf_field_eq_coordOf, coordOf_field_eq_coordOf_field h ne, fn281, Function.update_idem, fn281]
  congr 2
  push_cast
  ring

def eqInvFunEqSubLeft_inv (v : ℤ) : Equiv.Perm Omega where
  toFun := fn281 h field84 q' field67 v
  invFun := fn281 h field84 q' field67 (-v)
  left_inv ω := by rw [eq_add14 h ne, neg_add_cancel, zero_eq16]
  right_inv ω := by rw [eq_add14 h ne, add_neg_cancel, zero_eq16]

theorem renaming_eqInv_coordIdx_field (v : ℤ) : Renaming (eqInvFunEqSubLeft_inv h ne v) {coordIdx q field84, coordIdx q' field67} := by
  refine ⟨fun ω => funext fun n => field_eq2 _ _ _ _ _ _ fun e => n.2 (by simp [e]),
    fun ω ω' e => funext fun n => ?_⟩
  have linFormAbsEqOne : ω (coordIdx q field84) = ω' (coordIdx q field84) := congrFun e ⟨coordIdx q field84, by simp⟩
  have fn17 : ω (coordIdx q' field67) = ω' (coordIdx q' field67) := congrFun e ⟨coordIdx q' field67, by simp⟩
  change fn281 h field84 q' field67 v ω n = fn281 h field84 q' field67 v ω' n
  by_cases hn : n.1 = coordIdx q field84
  · obtain ⟨n, hI⟩ := n
    subst hn
    simp only [fn281, Function.update_self, coordOf, linFormAbsEqOne, fn17]
  · rw [field_eq2 _ _ _ _ _ _ hn, field_eq2 _ _ _ _ _ _ hn]
    exact congrFun e n

def theoremAddEq (v : ℤ) : Ren := ⟨eqInvFunEqSubLeft_inv h ne v, _, renaming_eqInv_coordIdx_field h ne v⟩
theorem theoremAdd_add_eq_theoremAdd (v v' : ℤ) : theoremAddEq h ne (v + v') = theoremAddEq h ne v * theoremAddEq h ne v' :=
  Subtype.ext (Equiv.ext fun ω => (eq_add14 h ne v v' ω).symm)
theorem permute_theoremAdd_coordOf_field_eq_gt_coordOf (v : ℤ) :
    permute (theoremAddEq h ne v) (coordOf q field84) = fun ω => coordOf q field84 ω + (v * (coordOf q' field67 ω).val : ℤ) :=
  funext fun ω => (coordOf_field_eq_coordOf h field84 q' field67 (-v) ω).trans (by push_cast; ring)
theorem permute_theoremAdd_coordOf_field (v : ℤ) : permute (theoremAddEq h ne v) (coordOf q' field67) = coordOf q' field67 :=
  funext fun ω => coordOf_field_eq_coordOf_field h ne (-v) ω
end Shift

end CoreLib.ModP.NSAbsPrOf
