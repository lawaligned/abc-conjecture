import Arithmetic.ExplicitBounds.NSNumAtomsFoldr.StructImpDepBoolZero

noncomputable section

namespace ExplicitBounds2.NSNumAtomsFoldr
open CoreLib Arithmetic2
open CoreLib.JetTheory (Term ZeroZero2)
open CoreLib.JetTheory.TransferProp (numAtoms)

private theorem allAtoms_iff_allAtoms_and {α : Type} (q : α → Prop) (a b : Term α) :
    (a ⊓ b).AllAtoms q ↔ a.AllAtoms q ∧ b.AllAtoms q :=
  Iff.rfl

private theorem numAtoms_aux_le_mul {α β : Type} (g : α → Term β) (c : ℕ) (hg : ∀ a, numAtoms (g a) ≤ c)
    (x : Term α) : numAtoms (x.aux35 g) ≤ c * numAtoms x := by
  induction x with
  | atom a => simpa [Term.aux35, numAtoms] using hg a
  | sup x y ih ih' =>
    simp only [Term.aux35, numAtoms, Nat.mul_add]
    exact Nat.add_le_add ih ih'
  | inf x y ih ih' =>
    simp only [Term.aux35, numAtoms, Nat.mul_add]
    exact Nat.add_le_add ih ih'

private theorem numAtoms_foldrSup_eq_numAtoms_add_map_numAtoms {α : Type} (x₀ : Term α) (l : List (Term α)) :
    numAtoms (Term.foldrSupDef x₀ l) = numAtoms x₀ + (l.map numAtoms).sum := by
  induction l with
  | nil => simp [Term.foldrSupDef]
  | cons a l ih =>
    simp only [Term.foldrSupDef] at ih ⊢
    simp only [List.foldr_cons, List.map_cons, List.sum_cons, numAtoms, ih]
    omega

private theorem numAtoms_foldrInf_eq_numAtoms {α : Type} (x₀ : Term α) (l : List (Term α)) :
    numAtoms (Term.foldrInfSection x₀ l) = numAtoms x₀ + (l.map numAtoms).sum := by
  induction l with
  | nil => simp [Term.foldrInfSection]
  | cons a l ih =>
    simp only [Term.foldrInfSection] at ih ⊢
    simp only [List.foldr_cons, List.map_cons, List.sum_cons, numAtoms, ih]
    omega

private theorem map_eq_gt_atom {α β : Type} (f : β → α) (l : List β) :
    ((l.map fun b => Term.atom (f b)).map numAtoms).sum = l.length := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, ih, numAtoms]
    omega

section ZeroZero2
variable {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (s : ZeroZero2) {V : Type} [Zero V]

private theorem numAtoms_dep_term_structImp :
    numAtoms (G.ZeroZero2.M dep s : Term (G.StructImpGeZero dep V)) ≤ 2 * max (Fintype.card (G.Struct4 dep)) 1 := by
  have hlen := Finset.length_toList (Finset.univ : Finset (G.Struct4 dep))
  rw [Finset.card_univ] at hlen
  unfold G.ZeroZero2.M
  split
  · simp only [numAtoms]
    omega
  · next β l h =>
    rw [h, List.length_cons] at hlen
    rw [numAtoms_foldrInf_eq_numAtoms, List.map_map]
    have h6 : (numAtoms ∘ G.ZeroZero2.atomDepAtom dep s (V := V) : G.Struct4 dep → ℕ) = fun _ => 2 :=
      funext fun _ => rfl
    rw [h6, List.map_const', List.sum_replicate, smul_eq_mul, ← hlen]
    have h2 : numAtoms (G.ZeroZero2.atomDepAtom dep s β : Term (G.StructImpGeZero dep V)) = 2 := rfl
    omega

private theorem numAtoms_alg_dep_term : numAtoms (G.ZeroZero2.Alg dep s : Term (G.StructImpGeZero dep V)) =
    numAtoms (G.ZeroZero2.M dep s : Term (G.StructImpGeZero dep V)) + 1 + Fintype.card (G.Struct4 dep) := by
  have h := numAtoms_foldrSup_eq_numAtoms_add_map_numAtoms (Term.atom (G.ZeroZero2.zero3 dep s 1 1 : G.StructImpGeZero dep V))
    ((Finset.univ : Finset (G.Struct4 dep)).toList.map
      fun β => Term.atom (G.ZeroZero2.fn269 dep β (s.A + s.ε * s.N)))
  rw [map_eq_gt_atom, Finset.length_toList, Finset.card_univ] at h
  change numAtoms (G.ZeroZero2.M dep s : Term (G.StructImpGeZero dep V)) + numAtoms (Term.foldrSupDef _ _) = _
  rw [h]
  simp only [numAtoms]
  omega

private theorem numAtoms_dep_eq_numAtoms (a : Arithmetic2.Constraint ι V) : numAtoms (G.ZeroZero2.S dep s a) =
    numAtoms (G.ZeroZero2.M dep s : Term (G.StructImpGeZero dep V)) + 1 + numAtoms (G.ZeroZero2.Alg dep s : Term (G.StructImpGeZero dep V)) := by
  cases a <;> rfl

private theorem numAtoms_dep_le_mul (a : Arithmetic2.Constraint ι V) :
    numAtoms (G.ZeroZero2.S dep s a) ≤ 5 * max (Fintype.card (G.Struct4 dep)) 1 + 2 := by
  have := numAtoms_dep_term_structImp dep s (V := V)
  have := le_max_left (Fintype.card (G.Struct4 dep)) 1
  rw [numAtoms_dep_eq_numAtoms, numAtoms_alg_dep_term]
  omega

end ZeroZero2

theorem card_struct_le_card {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (n : ℕ)
    (h : ∀ l, dep l ≤ n) : Fintype.card (G.Struct4 dep) ≤ Fintype.card ι * n := by
  have hc : Fintype.card (G.Struct4 dep) ≤ Fintype.card (ι × Fin n) :=
    Fintype.card_le_of_injective (fun v => (v.1.1, ⟨v.1.2, v.2.trans_le (h _)⟩)) fun v w hvw => by
      simp only [Prod.mk.injEq, Fin.mk.injEq] at hvw
      exact Subtype.ext (Prod.ext hvw.1 hvw.2)
  simpa using hc

theorem problemZero : ProblemZeroZeroWellFormedImpBool := by
  intro T s m h b x
  have hk := h.wellFormed.card
  have hm : 1 ≤ m ^ 2 := Nat.one_le_pow _ _ (hk.2.2.trans_le h.le17)
  have h6 : Fintype.card (G.Struct4 T.dep) ≤ m ^ 2 :=
    (card_struct_le_card T.dep T.n fun l => (h.wellFormed.dep l).2).trans <| sq m ▸
      Nat.mul_le_mul (hk.1.trans h.le17) (hk.2.1.trans h.le17)
  refine numAtoms_aux_le_mul _ _ (fun a => ?_) x
  have := numAtoms_dep_le_mul (V := BoolZeroEq T) T.dep s (G.absEqGtAbsEq (fun v => ((v, b) : BoolZeroEq T)) a)
  have := max_le h6 hm
  omega

theorem problemWell2 : ProblemWellFormedImp := by
  intro T hT r hr
  have hK := (hT.rule r hr).2.1
  unfold Arithmetic2.Rule.K at hK ⊢
  rw [Term.foldrSup_allAtoms_allAtoms_allAtoms] at hK
  refine ⟨by rw [numAtoms_foldrSup_eq_numAtoms_add_map_numAtoms, List.map_map]; rfl, fun f hf => ?_⟩
  have hf' := (allAtoms_iff_allAtoms_and _ _ _).1 (hK.2 _ (List.mem_map.2 ⟨f, hf, rfl⟩))
  exact ⟨hf'.1, ((Term.atom_allAtoms_iff _ _).1 hf'.2).1⟩

end ExplicitBounds2.NSNumAtomsFoldr
