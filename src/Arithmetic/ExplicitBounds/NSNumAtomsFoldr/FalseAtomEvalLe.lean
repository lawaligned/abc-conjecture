import Arithmetic.E.NSAbsSomeEq.ValLatticePredImp

noncomputable section

namespace ExplicitBounds2.NSNumAtomsFoldr
open CoreLib Arithmetic2 Arithmetic2.E.NSAbsSomeEq
open CoreLib.JetTheory (Term ZeroZero2)

private theorem dep_eval_le_dep (T : Arithmetic2.Problem) (s : ZeroZero2) {𝔏 : Type} [Lattice 𝔏]
    (val : Pred7 T → 𝔏) (a : Arithmetic2.Constraint T.ι (WittPt T)) :
    (G.ZeroZero2.S T.dep s a).eval val ≤ (G.ZeroZero2.M T.dep s : Term (Pred7 T)).eval val := by
  cases a <;>
  · rw [G.ZeroZero2.S, Term.eval_eq_eval3, Term.eval_eq_eval, G.ZeroZero2.Alg, Term.eval_eq_eval]
    exact sup_le inf_le_left inf_le_left

theorem eval_le_dep_term (T : Arithmetic2.Problem) (s : ZeroZero2) {𝔏 : Type} [Lattice 𝔏]
    (val : Pred7 T → 𝔏) (b : Bool) (x : Term (Arithmetic2.Constraint T.ι T.V)) :
    (up T s b x).eval val ≤ (G.ZeroZero2.M T.dep s : Term (Pred7 T)).eval val := by
  rw [up, Term.aux_eval_eq_eval]
  induction x with
  | atom a => exact dep_eval_le_dep T s val _
  | sup x y ih ih' => exact sup_le ih ih'
  | inf x y ih _ => exact inf_le_left.trans ih

theorem dep_term_pred_eval (T : Arithmetic2.Problem) (s : ZeroZero2) {𝔏 : Type} [Lattice 𝔏]
    (val : Pred7 T → 𝔏) (β : G.Struct4 T.dep) :
    (G.ZeroZero2.M T.dep s : Term (Pred7 T)).eval val ≤ val ⟨0, 0, Pi.single β 1, 0⟩ := by
  have hβ := Finset.mem_toList.2 (Finset.mem_univ β)
  have x2 (β : G.Struct4 T.dep) :
      (G.ZeroZero2.atomDepAtom T.dep s β : Term (Pred7 T)).eval val ≤ val ⟨0, 0, Pi.single β 1, 0⟩ := by
    rw [G.ZeroZero2.atomDepAtom, Term.eval_eq_eval, Term.atom_eval_eq, Term.atom_eval_eq]
    exact inf_le_right
  unfold G.ZeroZero2.M
  split
  · next h => simp [h] at hβ
  · next β₀ l h =>
    rw [h] at hβ
    refine le_trans ?_ (x2 β)
    rcases List.mem_cons.1 hβ with rfl | hm
    · exact ((Term.le_foldrInf_eval_iff val).1 le_rfl).1
    · exact ((Term.le_foldrInf_eval_iff val).1 le_rfl).2 _ (List.mem_map_of_mem hm)

theorem false_atom_eval_le (T : Arithmetic2.Problem) (s : ZeroZero2) {𝔏 : Type} [Lattice 𝔏]
    (val : Pred7 T → 𝔏) (r : Arithmetic2.Rule T.ι T.V) :
    (up T s false (.atom (.c r.ω r.γ))).eval val ≤
        (up T s false (r.K T.o)).eval val ∧
      ∀ f ∈ r.pl, (up T s false f.P).eval val ⊓
          (up T s false (.atom (.t T.o {f.ϖ} (f.g + r.θ)))).eval val
              ≤
        (up T s false (r.K T.o)).eval val := by
  simp only [up, Term.aux_eval_eq_eval]
  refine ⟨((Term.foldrSup_eval_le_iff _).1 le_rfl).1, fun f hf => ?_⟩
  rw [← Term.eval_eq_eval]
  exact ((Term.foldrSup_eval_le_iff _).1 le_rfl).2 _ (List.mem_map_of_mem hf)

end ExplicitBounds2.NSNumAtomsFoldr
