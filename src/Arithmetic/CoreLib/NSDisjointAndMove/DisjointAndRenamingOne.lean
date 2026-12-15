module

public import Arithmetic.CoreLib.VarPath.FinsetImpPos
import Arithmetic.CoreLib.ImpAbbrevAbbrevAux.PrOfEqGtEqAndEqPrOf
import Arithmetic.CoreLib.NeZeroImp.ToOrderIsoMoveSymm

@[expose] public section

noncomputable section
namespace CoreLib.NSDisjointAndMove

theorem disjoint_and_renaming_one (I : Finset CoordIdx) : ∃ (I' : Finset CoordIdx) (g : RenamingGroup CoordIdx), Disjoint I I' ∧
    Renaming g.1 (I ∪ I') ∧ (ofCoords I).move g.1 = ofCoords I' ∧ (offPart I).move g.1 = offPart I' := by
  obtain ⟨σ, size, -, aux55, fix⟩ := eq_of_exists_perm I ∅
  obtain ⟨g, hg, -, move⟩ := renaming_and_eq_and σ (fun n => congrArg (· + 2) (size n)) _ fix
  exact ⟨_, ⟨g, _, hg⟩, aux55.symm.mono_left Finset.subset_union_right, hg, move I⟩

variable {N : Type} [Alphabet N] [DecidableEq N] {I : Finset N}

private theorem prOf_eq_gt_eq_prOf_eq {g : Equiv.Perm (Sample N)} (hg : Renaming g I) (p : Sample N → Prop) :
    ImpAbbrevAbbrevAux.prOf (fun a => p (g (extend2 I a))) = ImpAbbrevAbbrevAux.prOf fun a => p (extend2 I a) := by
  classical
  let e : ((n : I) → Fin (Alphabet.size (n : N))) → (n : I) → Fin (Alphabet.size (n : N)) :=
    fun a n => g (extend2 I a) n
  have comm : ∀ a, extend2 I (e a) = g (extend2 I a) := fun a => funext fun n => by
    by_cases hn : n ∈ I
    · simp [extend2, hn, e]
    · rw [NeZeroImp.offPart_iff_not_mem_eq.1 (hg.1 _) n hn]
      simp [extend2, hn]
  have inj : Function.Injective e := fun a b h => funext fun n => by
    have := congrFun (g.injective ((comm a).symm.trans (h ▸ comm b))) n
    simpa [extend2] using this
  unfold ImpAbbrevAbbrevAux.prOf
  congr 2
  exact Finset.card_bijective e inj.bijective_of_finite fun a => by simp [comm]

private theorem prOf_eq_gt_extend2 {α β : Type} (f : Sample N → α) (f' : Sample N → β)
    (h : entropy I (Setoid.ker f ⊓ Setoid.ker f') = entropy I (Setoid.ker f) + entropy I (Setoid.ker f')) (a : α) (b : β) :
    ImpAbbrevAbbrevAux.prOf (fun c => (f (extend2 I c), f' (extend2 I c)) = (a, b)) =
      ImpAbbrevAbbrevAux.prOf (fun c => f (extend2 I c) = a) * ImpAbbrevAbbrevAux.prOf fun c => f' (extend2 I c) = b := by
  have ker : ∀ {γ : Type} (k : Sample N → γ), entropy I (Setoid.ker k) = ImpAbbrevAbbrevAux.H fun c => k (extend2 I c) := fun k =>
    (fin_size_eq_gt_of_entropy_eq I _).trans (ImpAbbrevAbbrevAux.eq204 fun _ _ => (Quotient.eq (r := Setoid.ker k)).symm)
  have pair : Setoid.ker f ⊓ Setoid.ker f' = Setoid.ker fun ω => (f ω, f' ω) :=
    Setoid.ext fun _ _ => Prod.mk_inj.symm
  rw [pair, ker, ker, ker] at h
  simpa only [Prod.mk_inj] using ImpAbbrevAbbrevAux.prOf_eq_gt_eq_and_eq_prOf h a b

theorem renaming_and_move_eq {Y Y' : VarT N} (hY : Y.Supported I) (hY' : Y'.Supported I) {g : Equiv.Perm (Sample N)}
    (hg : Renaming g I) (h : entropy I (Y ⊓ Y') = entropy I Y + entropy I Y')
    (h' : entropy I (Y ⊓ Y'.move g) = entropy I Y + entropy I (Y'.move g)) :
    ∃ k, Renaming k I ∧ Y.move k = Y ∧ Y'.move k = Y'.move g := by
  classical
  have ker : Setoid.ker (fun ω => Quotient.mk Y' (g.symm ω)) = Y'.move g := Setoid.ext fun _ _ => Quotient.eq
  have on := (hg.entropy_move_eq_entropy hY').1
  obtain ⟨k, hk, e⟩ := permute_eq5 I (fun ω => (Quotient.mk Y ω, Quotient.mk Y' ω))
    (fun ω => (Quotient.mk Y ω, Quotient.mk Y' (g.symm ω)))
    (fun _ _ e => Prod.ext (Quotient.sound (hY e)) (Quotient.sound (hY' e)))
    (fun _ _ e => Prod.ext (Quotient.sound (hY e)) (Quotient.sound (on e))) fun ⟨a, b⟩ => by
      have law := prOf_eq_gt_extend2 (I := I) (Quotient.mk Y) (Quotient.mk Y') (by simpa only [Setoid.ker_mk_eq] using h) a b
      have h6 := prOf_eq_gt_extend2 (I := I) (Quotient.mk Y) (fun ω => Quotient.mk Y' (g.symm ω))
        (by simpa only [Setoid.ker_mk_eq, ker] using h') a b
      rw [show ImpAbbrevAbbrevAux.prOf (fun c => Quotient.mk Y' (g.symm (extend2 I c)) = b) = _ from
        prOf_eq_gt_eq_prOf_eq hg.inv2 fun ω => Quotient.mk Y' ω = b, ← law, ImpAbbrevAbbrevAux.prOf, ImpAbbrevAbbrevAux.prOf,
        div_left_inj' (Nat.cast_ne_zero.2 Fintype.card_ne_zero), Nat.cast_inj] at h6
      unfold filterImpFin
      convert h6.symm
  have back : ∀ ω, (Quotient.mk Y (k.symm ω), Quotient.mk Y' (k.symm ω)) =
      (Quotient.mk Y ω, Quotient.mk Y' (g.symm ω)) := fun ω => by simpa using (e (k.symm ω)).symm
  refine ⟨k, hk, Setoid.ext fun ω ω' => ?_, Setoid.ext fun ω ω' => ?_⟩
  · rw [NeZeroImp.move_iff_symm, ← Quotient.eq, ← Quotient.eq, (Prod.mk.inj (back ω)).1, (Prod.mk.inj (back ω')).1]
  · rw [NeZeroImp.move_iff_symm, NeZeroImp.move_iff_symm, ← Quotient.eq, ← Quotient.eq, (Prod.mk.inj (back ω)).2,
      (Prod.mk.inj (back ω')).2]

theorem disjoint_and_move_one {I : Finset CoordIdx} {Y Y' : VarT CoordIdx} (hY : Y.Supported I) (hY' : Y'.Supported I)
    (h : entropy I (Y ⊓ Y') = entropy I Y + entropy I Y') :
    ∃ (k : RenamingGroup CoordIdx) (I' : Finset CoordIdx), Disjoint I I' ∧ Y.move k.1 = Y ∧ (Y'.move k.1).Supported I' := by
  obtain ⟨I', g, hd, hg, x2, -⟩ := disjoint_and_renaming_one I
  have left : I ⊆ I ∪ I' := Finset.subset_union_left
  have on : (Y'.move g.1).Supported I' := x2.ge.trans ((VarT.move_le_move_iff _).2 hY')
  obtain ⟨k, hk, keep, move⟩ := renaming_and_move_eq ((NeZeroImp.ofCoords_le_ofCoords2 left).trans hY)
    ((NeZeroImp.ofCoords_le_ofCoords2 left).trans hY') hg
    (by rw [entropy_eq_entropy left (le_inf hY hY'), entropy_eq_entropy left hY, entropy_eq_entropy left hY', h])
    (by rw [entropy_union_eq_entropy_add_entropy hd hY on, entropy_eq_entropy left hY, entropy_eq_entropy Finset.subset_union_right on])
  exact ⟨⟨k, _, hk⟩, I', hd, keep, move ▸ on⟩

end CoreLib.NSDisjointAndMove
