import Arithmetic.ExplicitBounds.NSNumAtomsFoldr.ProblemZero2
import Arithmetic.ExplicitBounds.NSNumAtomsFoldr.FalseAtomEvalLe
import Arithmetic.ExplicitBounds.NSNumAtomsFoldr.ProblemWell
import Arithmetic.ExplicitBounds.NSNumAtomsFoldr.ProblemZero
import Arithmetic.ExplicitBounds.NSNumAtomsFoldr.FieldEvalValueEval

noncomputable section

namespace ExplicitBounds2.NSNumAtomsFoldr
open CoreLib Arithmetic2
open CoreLib.JetTheory (Term ZeroZero2)
open CoreLib.JetTheory.TransferProp (numAtoms)

variable {T : Arithmetic2.Problem} {s : ZeroZero2} {m : ℕ} {dp : T.V → T.ι → ℝ} {w : ℕ} {ε : ℝ}

private theorem rel_eq_zero3 {𝔏 : Type} [Lattice 𝔏] [ModularVal 𝔏] {a b : 𝔏} (hab : a ≤ b) :
    ModularVal.rel a b = 0 := by
  simp [ModularVal.rel, inf_eq_left.mpr hab]

private theorem Imp3.field_le_zero2 (L : Imp3 T s m dp w ε)
    {r : Arithmetic2.Rule T.ι T.V} (hr : r ∈ T.rules) {f : Arithmetic2.Factor T.ι T.V} (hf : f ∈
        r.pl)
    {S S' : L.carrier} (h : S ≤ S') : L.field164 r f S S' ≤ 0 := by
  simpa [rel_eq_zero3 h] using L.memRulesMem3 r hr f hf S S'

private theorem WellFormedLeOne.one_le15 (h : WellFormedLeOne T s m) : 1 ≤ m := by
  refine Nat.one_le_iff_ne_zero.mpr fun h0 => ?_
  have h1 := h.oneLeMul2
  norm_num [h0] at h1

theorem Imp3.field_evalValue_true_atom (L : Imp3 T s m dp w ε) (h : WellFormedLeOne T s m)
    (hε : 0 ≤ ε) (hw : 14 * m ^ 3 ≤ w) (r : Arithmetic2.Rule T.ι T.V) (hr : r ∈ T.rules)
    (f : Arithmetic2.Factor T.ι T.V) (hf : f ∈ r.pl) :
    L.field164 r f (L.evalValueDef T true (.atom (.t r.z {f.ϖ} r.θ)))
      (L.evalValueDef T false (.atom (.t T.o {f.ϖ} (f.g + r.θ)))) ≤ 7 * w *
          ε := by
  have hm := h.one_le15
  have h6 : 7 * m ^ 2 ≤ w := by nlinarith
  have hw1 : (1 : ℝ) ≤ w := by exact_mod_cast (show 1 ≤ w by nlinarith)
  set M : Term (StructImpDepBoolZero T) := G.ZeroZero2.M T.dep s
  set O : Term (StructImpDepBoolZero T) := G.ZeroZero2.Alg T.dep s
  set Y : Term (StructImpDepBoolZero T) := .atom (G.ZeroZero2.imp2 T.dep s ((r.z, true) : BoolZeroEq T) {f.ϖ}
      r.θ)
  set Y' : Term (StructImpDepBoolZero T) := .atom (G.ZeroZero2.imp2 T.dep s (0 : BoolZeroEq T) {f.ϖ} (f.g +
      r.θ))
  have x2 : ((M ⊓ Y) ⊔ O).AllAtoms
      (fun a => StructImpDepBoolZero.Pred6 T m a ∧ StructImpDepBoolZero.AbsSomeEqGtEq T (some r.z) a) :=
    problemZero2 T s m h r.z {f.ϖ} r.θ
      ((problemWell T h.wellFormed T.k le_rfl r hr).2.2.2.2.2.2 f hf).2.2.2.2
  have x3 : ((M ⊓ Y') ⊔ O).AllAtoms
      (fun a => StructImpDepBoolZero.Pred6 T m a ∧ StructImpDepBoolZero.AbsSomeEqGtEq T none a) :=
    problemZero3 T s m h (.atom (.t T.o {f.ϖ} (f.g + r.θ)))
      ⟨((problemWell2 T h.wellFormed r hr).2 f hf).2, h.wellFormed.zero⟩
  have h8 : numAtoms (M ⊓ Y) + numAtoms O ≤ 7 * m ^ 2 * 1 :=
    problemZero T s m h true (.atom (.t r.z {f.ϖ} r.θ))
  have h9 : numAtoms M + numAtoms Y' + numAtoms O ≤ 7 * m ^ 2 * 1 :=
    problemZero T s m h false (.atom (.t T.o {f.ϖ} (f.g + r.θ)))
  have h10 := L.field_eval_value_eval hε (some r.z) (M ⊓ Y) O x2.1 x2.2 (by omega)
  have x4 := L.field_eval_value_eval hε none M Y' x3.1.1 x3.1.2 (by omega)
  have imp2 : L.field164 r f (Y.eval L.value) (Y'.eval L.value) ≤ ε :=
    L.memRulesMem2 r hr f hf
  have split := L.memRulesMem4 r hr f hf (M ⊓ Y) O
    (M.eval L.value ⊓ Y'.eval L.value ⊔ O.eval L.value)
  have meet := L.memRulesMemTermStructImp r hr f hf M Y' (M.eval L.value ⊓ Y.eval L.value)
  have x5 := L.memRulesMem r hr f hf (M.eval L.value ⊓ Y.eval L.value)
    (M.eval L.value ⊓ Y'.eval L.value) (M.eval L.value ⊓ Y'.eval L.value ⊔ O.eval L.value)
  have x6 := L.memRulesMem r hr f hf (M.eval L.value ⊓ Y.eval L.value) (Y.eval L.value)
    (Y'.eval L.value)
  have h1 := L.field_le_zero2 hr hf (le_sup_right (a := M.eval L.value ⊓ Y'.eval L.value)
    (b := O.eval L.value))
  have h2 := L.field_le_zero2 hr hf (le_sup_left (a := M.eval L.value ⊓ Y'.eval L.value)
    (b := O.eval L.value))
  have h3 := L.field_le_zero2 hr hf
    (inf_le_left (a := M.eval L.value) (b := Y.eval L.value))
  have h4 := L.field_le_zero2 hr hf
    (inf_le_right (a := M.eval L.value) (b := Y.eval L.value))
  simp only [Term.eval_eq_eval] at h10 split
  have h11 : ε ≤ w * ε := by nlinarith
  change L.field164 r f (M.eval L.value ⊓ Y.eval L.value ⊔ O.eval L.value)
    (M.eval L.value ⊓ Y'.eval L.value ⊔ O.eval L.value) ≤ 7 * w * ε
  linarith

theorem Imp3.field_evalValue_true_evalValue (L : Imp3 T s m dp w ε) (h : WellFormedLeOne T s m)
    (hε : 0 ≤ ε) (hw : 14 * m ^ 3 ≤ w) (r : Arithmetic2.Rule T.ι T.V) (hr : r ∈ T.rules)
    (f : Arithmetic2.Factor T.ι T.V) (hf : f ∈ r.pl) :
    L.field164 r f (L.evalValueDef T true r.S) (L.evalValueDef T false (r.K T.o)) ≤
      dp r.z f.ϖ * (f.g * s.N) * (ModularVal.rel (L.evalValueDef T true r.S) (L.evalValueDef
          T false f.P) +
        ModularVal.rel (L.evalValueDef T true r.S) (L.evalValueDef T true (.atom (.t r.z
            {f.ϖ} r.θ)))) +
        10 * w * ε := by
  set S := L.evalValueDef T true r.S
  set K := L.evalValueDef T false (r.K T.o)
  set P := L.evalValueDef T false f.P
  set O := L.evalValueDef T false (.atom (.t T.o {f.ϖ} (f.g + r.θ)))
  set t := L.evalValueDef T true (.atom (.t r.z {f.ϖ} r.θ))
  have hm := h.one_le15
  obtain ⟨x2, x3⟩ := (problemWell2 T h.wellFormed r hr).2 f hf
  have h6 : numAtoms f.P ≤ T.k :=
    ((problemWell T h.wellFormed T.k le_rfl r hr).2.2.2.2.2.2 f hf).2.2.2.1
  have hP := problemZero3 T s m h f.P x2
  have hO := problemZero3 T s m h (.atom (.t T.o {f.ϖ} (f.g +
      r.θ)))
    ⟨x3, h.wellFormed.zero⟩
  have n2 : numAtoms (eqGtDepAbsEqEq T s false f.P) +
      numAtoms (eqGtDepAbsEqEq T s false (.atom (.t T.o {f.ϖ} (f.g + r.θ)))) ≤ w :=
              by
    have h1 := problemZero T s m h false f.P
    have h2 := problemZero T s m h false (.atom (.t T.o {f.ϖ} (f.g +
        r.θ)))
    have h3 : 7 * m ^ 2 * numAtoms f.P ≤ 7 * m ^ 2 * m :=
      Nat.mul_le_mul_left _ (h6.trans h.le17)
    have h4 : 7 * m ^ 2 * 1 ≤ 7 * m ^ 2 * m := Nat.mul_le_mul_left _ hm
    simp only [numAtoms] at h2
    nlinarith
  have h8 : P ⊓ O ≤ K := (false_atom_eval_le T s L.value r).2 f hf
  have e1 := L.memRulesMem r hr f hf S (P ⊓ O) K
  have e2 := L.memRulesMem3 r hr f hf (P ⊓ O) K
  rw [rel_eq_zero3 h8, mul_zero] at e2
  have h9 := L.memRulesMemTermStructImp r hr f hf (eqGtDepAbsEqEq T s false f.P)
    (eqGtDepAbsEqEq T s false (.atom (.t T.o {f.ϖ} (f.g + r.θ)))) S
  have x4 := L.memRulesMem r hr f hf S t O
  have x5 := L.memRulesMem3 r hr f hf S P
  have x6 := L.memRulesMem3 r hr f hf S t
  have x7 := L.field_evalValue_true_atom h hε hw r hr f hf
  have h10 := L.field_eval_value_eval hε none _ _ hP hO n2
  change L.field164 r f S (P ⊓ O) ≤ L.field164 r f S P + L.field164 r f S O +
    L.field66 P O at h9
  change L.field66 P O ≤ 3 * w * ε at h10
  rw [mul_add]
  linarith

end ExplicitBounds2.NSNumAtomsFoldr
