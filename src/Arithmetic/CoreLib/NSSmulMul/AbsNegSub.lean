module

public import Arithmetic.CoreLib.NSSmulMul.ExistsFintypeImp
public import Arithmetic.CoreLib.NSZeroMemImp.CarrierEqAbsExistsFinset
public import Arithmetic.CoreLib.CarrierEqAbsRenamingMulMem
public import Arithmetic.CoreLib.VarPath.NormPowEqInnerOnImports

@[expose] public section

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace CoreLib.NSSmulMul
open GlobalSystem

variable {A : GlobalSystem}

abbrev twistBy (a : Eq2 A) : Eq2 A →₀ ℤ := Finsupp.single a 1

inductive AbsNegSub (A : GlobalSystem) : (Eq2 A →₀ ℤ) → ℝ → Prop
  | neg (t : Eq2 A) : AbsNegSub A (-twistBy t) 0
  | step {U : A.M.Sub Unit} (hU : U ∈ A.fn143) :
      AbsNegSub A (twistBy (eqEq6 U (struct56 hU))) (-Real.binEntropy (FinSystem.dimOf U))
  | add (a b : Eq2 A) : AbsNegSub A (twistBy (a + b) - (twistBy a + twistBy b)) 0
  | sub (a b : Eq2 A) : AbsNegSub A (twistBy a + twistBy b - twistBy (a + b)) 0
  | aux23 {ι κ : Type} [Fintype ι] [Fintype κ] {g : Matrix κ ι ℤ} (hg : Function.Injective g.mulVec)
      {S : A.M.Sub ι} (h : A.Struct70 S) : AbsNegSub A (twistBy (eqEq6 (aux23 g S) (struct_map_sub _ h)) - twistBy (eqEq6 S h))
        (A.fn119 g S - FinSystem.dimOf S * Real.log (supEqGtOneNatAbs g) - sumLogOne g)
  | cut {ι κ : Type} [Fintype ι] [Fintype κ] {S : A.M.Sub (ι ⊕ κ)} (h : A.Struct70 S) :
      AbsNegSub A (twistBy (eqEq6 (flat S) (struct_pullback_sub _ h)) + twistBy (eqEq6 (aux50 S) (struct_map_sub _ h)) - twistBy (eqEq6 S h))
        (A.fn119 (eqInlOne ι κ) S - Fintype.card (ι ⊕ κ) * Real.log 2)

theorem app_unit_mem (g : RenamingGroup CoordIdx) {U : A.M.Sub Unit} (hU : U ∈ A.fn143) : (A.act.hom g).app Unit U ∈ A.fn143 := by
  obtain ⟨x, a, hx, rfl⟩ := hU
  exact ⟨x.move g.1, a, hx.move g.2, A.aux68 g x a hx⟩

def move (g : RenamingGroup CoordIdx) : (Eq2 A →₀ ℤ) →+ (Eq2 A →₀ ℤ) := Finsupp.mapDomain.addMonoidHom (g • ·)

theorem move_twistBy_eq_twistBy (g : RenamingGroup CoordIdx) (a : Eq2 A) : move g (twistBy a) = twistBy (g • a) := Finsupp.mapDomain_single

theorem AbsNegSub.move (g : RenamingGroup CoordIdx) {c : Eq2 A →₀ ℤ} {γ : ℝ} (h : AbsNegSub A c γ) : AbsNegSub A (move g c) γ := by
  cases h with
  | neg t => simpa only [map_neg, move_twistBy_eq_twistBy] using AbsNegSub.neg (g • t)
  | step hU => simpa only [move_twistBy_eq_twistBy, smul_eqEq_eq_eqEq, A.fintypeSubDimOf] using AbsNegSub.step (app_unit_mem g hU)
  | add a b => simpa only [map_sub, map_add, move_twistBy_eq_twistBy, Eq2.smul_add_eq_smul_add_smul] using AbsNegSub.add (g • a) (g • b)
  | sub a b => simpa only [map_sub, map_add, move_twistBy_eq_twistBy, Eq2.smul_add_eq_smul_add_smul] using AbsNegSub.sub (g • a) (g • b)
  | aux23 hg h =>
    simpa only [map_sub, move_twistBy_eq_twistBy, smul_eqEq_eq_eqEq, LatticeSystem.Hom.fintypeMatrix2, app_eq8, A.fintypeSubDimOf] using AbsNegSub.aux23 hg (struct_app g h)
  | cut h =>
    simpa only [map_sub, map_add, move_twistBy_eq_twistBy, smul_eqEq_eq_eqEq, LatticeSystem.Hom.fintypeMatrix2, LatticeSystem.Hom.fintypeMatrix3, app_eq8]
      using AbsNegSub.cut (struct_app g h)

def Imp8 (A : GlobalSystem) : Type 1 := {r : (Eq2 A →₀ ℤ) × ℝ // AbsNegSub A r.1 r.2}

instance : SMul (RenamingGroup CoordIdx) (Imp8 A) := ⟨fun g r => ⟨(move g r.1.1, r.1.2), r.2.move g⟩⟩

theorem move_one_eq (c : Eq2 A →₀ ℤ) : move 1 c = c := by
  simp only [move, one_smul]
  exact Finsupp.mapDomain_id

theorem move_mul (g h : RenamingGroup CoordIdx) (c : Eq2 A →₀ ℤ) : move (g * h) c = move g (move h c) := by
  simp only [move, mul_smul]
  exact Finsupp.mapDomain_comp (f := (h • ·)) (g := (g • ·))

instance : MulAction (RenamingGroup CoordIdx) (Imp8 A) where
  one_smul _ := Subtype.ext (Prod.ext (move_one_eq _) rfl)
  mul_smul g h _ := Subtype.ext (Prod.ext (move_mul g h _) rfl)

def toImpEq : (Eq2 A →₀ ℤ) →+ ImpEq A := (Finsupp.linearCombination ℤ eq53).toAddMonoidHom

theorem tow265480_twistBy_eq (a : Eq2 A) : toImpEq (twistBy a) = eq53 a := (Finsupp.linearCombination_single ℤ 1 a).trans (one_smul _ _)

theorem AbsNegSub.existsExists_tow265480 {c : Eq2 A →₀ ℤ} {γ : ℝ} (h : AbsNegSub A c γ) : ExistsExistsFinAnd (toImpEq c) γ := by
  cases h with
  | neg t => simpa only [map_neg, tow265480_twistBy_eq] using ExistsExistsFinAnd.sub6 t
  | step hU => simpa only [tow265480_twistBy_eq] using ExistsExistsFinAnd.aux55 (.aux29 hU)
  | add a b => simpa only [map_sub, map_add, tow265480_twistBy_eq, sub_self] using ExistsExistsFinAnd.trivObj
  | sub a b => simpa only [map_sub, map_add, tow265480_twistBy_eq, sub_self] using ExistsExistsFinAnd.trivObj
  | aux23 hg h => simpa only [map_sub, tow265480_twistBy_eq] using ExistsExistsFinAnd.fn76 (.aux23 hg h)
  | cut h => simpa only [map_sub, map_add, tow265480_twistBy_eq] using ExistsExistsFinAnd.fn76 (.zero3 h)

def fn273 (r : Imp8 A) : Eq2 A →₀ ℤ := r.1.1

theorem add_eq_add (n n' : Imp8 A →₀ ℕ) : NSZeroMemImp.eqGt3 fn273 (n + n') = NSZeroMemImp.eqGt3 fn273 n + NSZeroMemImp.eqGt3 fn273 n' :=
  Finsupp.sum_add_index' (fun _ => zero_smul _ _) fun _ _ _ => add_smul _ _ _

theorem eqGt_single_eq_smul (r : Imp8 A) (k : ℕ) : NSZeroMemImp.eqGt3 fn273 (Finsupp.single r k) = k • fn273 r :=
  Finsupp.sum_single_index (zero_smul _ _)

theorem existsExists_tow265480_eqGt_sum (n : Imp8 A →₀ ℕ) : ExistsExistsFinAnd (toImpEq (NSZeroMemImp.eqGt3 fn273 n)) (n.sum fun r k => (k : ℝ) * r.1.2) := by
  induction n using Finsupp.induction_linear with
  | zero => simpa [NSZeroMemImp.eqGt3] using ExistsExistsFinAnd.trivObj
  | add n n' h h' =>
    rw [add_eq_add, map_add, Finsupp.sum_add_index' (by simp) (by simp [add_mul])]
    exact h.add h'
  | single r k =>
    rw [eqGt_single_eq_smul, map_nsmul, Finsupp.sum_single_index (by simp)]
    exact r.2.existsExists_tow265480.smul_mul2 k

def ExistsEqGtEq (c : Eq2 A →₀ ℤ) : Prop := ∃ n, NSZeroMemImp.eqGt3 fn273 n = c

theorem AbsNegSub.existsEq2 {c : Eq2 A →₀ ℤ} {γ : ℝ} (h : AbsNegSub A c γ) : ExistsEqGtEq c :=
  ⟨Finsupp.single ⟨(c, γ), h⟩ 1, (eqGt_single_eq_smul _ _).trans (one_smul _ _)⟩

theorem ExistsEqGtEq.add {c c' : Eq2 A →₀ ℤ} (h : ExistsEqGtEq c) (h' : ExistsEqGtEq c') : ExistsEqGtEq (c + c') := by
  obtain ⟨n, rfl⟩ := h
  obtain ⟨n', rfl⟩ := h'
  exact ⟨n + n', add_eq_add n n'⟩

theorem existsEq_twistBy (a : Eq2 A) : ExistsEqGtEq (twistBy a) := by
  induction a using Eq2.indic with | _ ι S h
  refine aux288 (P := fun ι _ S => ∀ h : A.Struct70 S, ExistsEqGtEq (twistBy (eqEq6 S h))) ?_ ?_ ?_ ?_ ?_ h h
  · exact fun U hU _ => (AbsNegSub.step hU).existsEq2
  · intro ι κ _ _ S S' h h' ih ih' _
    have := (AbsNegSub.add (eqEq6 S h) (eqEq6 S' h')).existsEq2.add ((ih h).add (ih' h'))
    rwa [sub_add_cancel] at this
  · intro ι κ _ _ e S h ih _
    rw [eqEq_aux_eq_eqEq e h]
    exact ih h
  · intro ι κ _ _ g S h hg ih _
    have := (AbsNegSub.aux23 hg h).existsEq2.add (ih h)
    rwa [sub_add_cancel] at this
  · intro ι κ _ _ S h ih
    have := (AbsNegSub.cut h).existsEq2.add (ih h)
    rw [sub_add_cancel] at this
    refine ⟨fun _ => ?_, fun _ => ?_⟩
    · have h₁ := this.add (AbsNegSub.neg (eqEq6 (aux50 S) (struct_map_sub _ h))).existsEq2
      rwa [add_neg_cancel_right] at h₁
    · have h₁ := this.add (AbsNegSub.neg (eqEq6 (flat S) (struct_pullback_sub _ h))).existsEq2
      rwa [add_neg_cancel_comm] at h₁

theorem aux108 (A : GlobalSystem) : ∃ f : Eq2 A → ℝ, (∀ (g : RenamingGroup CoordIdx) a, f (g • a) = f a) ∧
    ∃ φ : (Eq2 A →₀ ℤ) →+ ℝ, (∀ a, φ (twistBy a) = f a) ∧ ∀ c γ, AbsNegSub A c γ → γ ≤ φ c := by
  obtain ⟨f, hf, hg⟩ := NSZeroMemImp.le_sum_eq_gt (G := RenamingGroup CoordIdx) RenamingGroup.finite_closure_set_renamingGroup
    (fn273 (A := A)) (fun r => r.1.2)
    (fun g r b => Finsupp.mapDomain_apply_of_injective (MulAction.injective g) _ _) (fun _ _ => rfl)
    (fun n hn => ExistsExistsFinAnd.le_zero10 (A := A) (by simpa only [hn, map_zero] using existsExists_tow265480_eqGt_sum n))
    existsEq_twistBy (fun b => (AbsNegSub.neg b).existsEq2)
  refine ⟨f, hg, (Finsupp.linearCombination ℤ f).toAddMonoidHom, fun a => by simp, fun c γ h => ?_⟩
  simpa [Finsupp.linearCombination_apply, fn273] using hf ⟨(c, γ), h⟩

end CoreLib.NSSmulMul
