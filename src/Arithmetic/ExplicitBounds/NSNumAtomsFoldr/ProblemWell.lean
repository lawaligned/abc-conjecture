import Arithmetic.ExplicitBounds.NSNumAtomsFoldr.StructImpDepBoolZero

noncomputable section

namespace ExplicitBounds2.NSNumAtomsFoldr
open CoreLib Arithmetic2
open CoreLib.JetTheory (Term)
open CoreLib.JetTheory.TransferProp (numAtoms)

private theorem isValid_of_constraint_isValid {ι V : Type} {k k' : ℕ} (h : k ≤ k') :
    ∀ a : Arithmetic2.Constraint ι V, a.IsValid k → a.IsValid k'
  | .t _ _ _, ⟨hT, h0, hθ⟩ => ⟨hT, h0, hθ.trans (by exact_mod_cast h)⟩
  | .c _ _, ⟨hω, x2, h0, hγ⟩ => ⟨hω, x2, h0, hγ.trans (by exact_mod_cast h)⟩

private theorem numAtoms_eq_numAtoms_add_numAtoms {α : Type} (x y : Term α) : numAtoms (x ⊓ y) = numAtoms x + numAtoms y := rfl

private theorem numAtoms_foldrSup_eq_numAtoms_add_map_numAtoms {α : Type} (x₀ : Term α) (l : List (Term α)) :
    numAtoms (Term.foldrSupDef x₀ l) = (l.map numAtoms).sum + numAtoms x₀ := by
  induction l with
  | nil => simp [Term.foldrSupDef]
  | cons y l ih =>
    change numAtoms y + numAtoms (Term.foldrSupDef x₀ l) = _
    rw [ih, List.map_cons, List.sum_cons, Nat.add_assoc]

private theorem flatMap_map_sum_eq {α β : Type} (g : α → List β) (c : β → ℕ) (l : List α) :
    ((l.flatMap g).map c).sum = (l.map fun a => ((g a).map c).sum).sum := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [List.flatMap_cons, ih]

theorem problemWell : ProblemWellFormedImpLeImp := by
  intro T hT k' hk r hr
  have h6 : (T.k : ℝ) ≤ k' := by exact_mod_cast hk
  obtain ⟨hS, hK, hg⟩ := hT.rule r hr
  have hsize : numAtoms (r.K T.o) ≤ T.k :=
    (List.le_sum_of_mem (List.mem_map_of_mem hr)).trans hT.size
  have x2 : (r.K T.o).AllAtoms (Constraint.IsValid T.k) := hK.mono fun _ ha => ha.1
  rw [Rule.K, Term.foldrSup_allAtoms_allAtoms_allAtoms] at x2
  obtain ⟨⟨-, -, x3, hγ⟩, x4⟩ := x2
  have h8 := hsize
  rw [Rule.K, numAtoms_foldrSup_eq_numAtoms_add_map_numAtoms] at h8
  have hθ : r.T.Nonempty ∧ 0 ≤ r.θ ∧ r.θ ≤ (T.k : ℝ) := hS
  refine ⟨hS.mono (isValid_of_constraint_isValid hk), hK.mono fun a ha => isValid_of_constraint_isValid hk a ha.1, hsize, x3,
    hγ, ?_, fun f hf => ?_⟩
  · have hlen := List.length_le_sum_of_one_le
      ((r.pl.map
          fun f => f.P ⊓ Term.atom (Constraint.t T.o {f.ϖ} (f.g + r.θ))).map numAtoms)
      (by simp [JetTheory.TransferProp.one_le_numAtoms])
    simp only [List.length_map] at hlen
    omega
  · have hmem := List.mem_map_of_mem (f := fun f : Arithmetic2.Factor T.ι T.V =>
      f.P ⊓ Term.atom (Constraint.t T.o {f.ϖ} (f.g + r.θ))) hf
    obtain ⟨hP, -, -, x5⟩ := x4 _ hmem
    have h9 := List.le_sum_of_mem (List.mem_map_of_mem (f := numAtoms) hmem)
    rw [numAtoms_eq_numAtoms_add_numAtoms] at h9
    exact ⟨(hg f hf).2, by linarith, hP.mono (isValid_of_constraint_isValid hk), by omega,
      ⟨Finset.singleton_nonempty _, hθ.2.1, hθ.2.2.trans h6⟩⟩

theorem impProblem : ImpProblemWellImp := by
  intro hW h6 h8 hR hQ T s m h
  have h9 : ∀ x ∈ flatMapEqGt T s, x.AllAtoms (StructImpDepBoolZero.Pred6 T m) := by
    intro x hx
    obtain ⟨r, hr, hx⟩ := List.mem_flatMap.1 hx
    have hS : (eqGtDepAbsEqEq T s true r.S).AllAtoms (StructImpDepBoolZero.Pred6 T m) :=
      (h8 T s m h r.z r.T r.θ (h.wellFormed.rule r hr).1).mono
          fun _ ha => ha.1
    simp only [List.mem_cons, List.mem_flatMap, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | ⟨f, hf, rfl | rfl⟩
    · exact hS
    · exact ⟨hS, (h6 T s m h _ (h.wellFormed.rule r hr).2.1).mono fun _ ha => ha.1⟩
    · exact ⟨hS, (h6 T s m h _ ((hR T h.wellFormed r hr).2 f hf).1).mono fun _ ha => ha.1⟩
    · have ht := ((hQ T h.wellFormed T.k le_rfl r hr).2.2.2.2.2.2 f hf).2.2.2.2
      exact ⟨hS, (h8 T s m h r.z {f.ϖ} r.θ ht).mono fun _ ha => ha.1⟩
  set c := 7 * m ^ 2
  have h10 : ∀ b x, numAtoms (eqGtDepAbsEqEq T s b x) ≤ c * numAtoms x := hW T s m h
  have h11 : ∀ b a, numAtoms (eqGtDepAbsEqEq T s b (.atom a)) ≤ c := fun b a => by
    simpa [numAtoms] using h10 b (.atom a)
  have h14 : ((flatMapEqGt T s).map numAtoms).sum ≤ 35 * m ^ 3 := calc
    ((flatMapEqGt T s).map numAtoms).sum ≤ (T.rules.map fun r => c * 3 * numAtoms (r.K T.o)).sum := by
      rw [flatMapEqGt, flatMap_map_sum_eq]
      refine List.sum_le_sum fun r hr => ?_
      have hS : numAtoms (eqGtDepAbsEqEq T s true r.S) ≤ c := h11 true _
      rw [List.map_cons, List.map_cons, List.sum_cons, List.sum_cons, numAtoms_eq_numAtoms_add_numAtoms, flatMap_map_sum_eq]
      calc _ ≤ c + (c + c * numAtoms (r.K T.o) + (r.pl.map
          fun f => 2 * c * (numAtoms f.P + 1)).sum) := by
            refine add_le_add hS (add_le_add (add_le_add hS (h10 _ _)) (List.sum_le_sum ?_))
            intro f _
            rw [List.map_cons, List.map_cons, List.map_nil, List.sum_cons, List.sum_cons,
              List.sum_nil, numAtoms_eq_numAtoms_add_numAtoms, numAtoms_eq_numAtoms_add_numAtoms]
            have := h10 false f.P
            have := h11 true (.t r.z {f.ϖ} r.θ)
            have := Nat.mul_le_mul_left c (JetTheory.TransferProp.one_le_numAtoms f.P)
            linarith
        _ = c * 3 * numAtoms (r.K T.o) := by
            rw [List.sum_map_mul_left, (hR T h.wellFormed r hr).1]
            ring
    _ = c * 3 * (T.rules.map fun r => numAtoms (r.K T.o)).sum := List.sum_map_mul_left ..
    _ ≤ c * 3 * m := Nat.mul_le_mul_left _ (h.wellFormed.size.trans h.le17)
    _ = 21 * m ^ 3 := by simp only [c]; ring
    _ ≤ 35 * m ^ 3 := Nat.mul_le_mul_right _ (by norm_num)
  refine ⟨fun x hx => ⟨h9 x hx, (List.le_sum_of_mem (List.mem_map_of_mem hx)).trans h14⟩,
    h14, fun r hr => ?_⟩
  have hmem : ∀ x, x ∈ _ → x ∈ flatMapEqGt T s := fun x hx => List.mem_flatMap.2 ⟨r, hr, hx⟩
  refine ⟨hmem _ List.mem_cons_self, hmem _ (List.mem_cons_of_mem _ List.mem_cons_self),
    fun f hf => ⟨hmem _ ?_, hmem _ ?_⟩⟩ <;>
  exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_flatMap.2 ⟨f, hf, by simp⟩))

end ExplicitBounds2.NSNumAtomsFoldr
