module

public import Arithmetic.CoreLib.CarrierEqAbsRenamingMulMem
public import Arithmetic.CoreLib.NeZeroImp.ToOrderIsoMoveSymm

@[expose] public section

noncomputable section
namespace CoreLib.NSEq6
open NeZeroImp
set_option linter.unusedSectionVars false
variable {N : Type} [Alphabet N] [DecidableEq N] {I I' : Finset N} {Y Y' Z : VarT N}

def fn199 (I : Finset N) (a b : Sample N) : Sample N := fun n => if n ∈ I then b n else a n

theorem ofCoords3 (a b : Sample N) : ofCoords I (fn199 I a b) b := ofCoords_iff_mem_eq.2 fun _ hn => ite_eq_left hn
theorem offPart2 (a b : Sample N) : offPart I a (fn199 I a b) := offPart_iff_not_mem_eq.2 fun _ hn => (ite_eq_right hn).symm

theorem eq361 {a b : Sample N} (h : offPart I a b) : fn199 I a b = b := by
  funext n
  by_cases hn : n ∈ I
  exacts [ite_eq_left hn, (ite_eq_right hn).trans (offPart_iff_not_mem_eq.1 h n hn)]

theorem eq412 (c : Sample N) {a b : Sample N} (h : ofCoords I a b) : fn199 I c a = fn199 I c b := by
  funext n
  by_cases hn : n ∈ I
  · simp only [fn199, hn, ite_true, ofCoords_iff_mem_eq.1 h n hn]
  · simp only [fn199, hn, ite_false]

theorem eq_inter3 (c a : Sample N) : fn199 I' c (fn199 I c a) = fn199 (I ∩ I') c a := by
  funext n
  by_cases hn : n ∈ I <;> by_cases hn' : n ∈ I' <;> simp [fn199, hn, hn']

theorem offPart_le_ofCoords (hd : Disjoint I I') : offPart I ≤ ofCoords I' :=
  fun _ _ e => ofCoords_iff_mem_eq.2 fun n hn => offPart_iff_not_mem_eq.1 e n (Finset.disjoint_right.1 hd hn)

theorem ofCoords_offPart_eq_bot : ofCoords I ⊓ offPart I = ⊥ := by
  refine le_bot_iff.1 fun a b e => funext fun n => ?_
  by_cases hn : n ∈ I
  exacts [ofCoords_iff_mem_eq.1 e.1 n hn, offPart_iff_not_mem_eq.1 e.2 n hn]

theorem offPart_eq_bot (h : Y ≤ ofCoords I) : Y ⊓ offPart I = ⊥ :=
  le_bot_iff.1 ((inf_le_inf_right _ h).trans ofCoords_offPart_eq_bot.le)

theorem supported2 (h : Y.Supported I) (le : I ⊆ I') : Y.Supported I' := (ofCoords_le_ofCoords2 le).trans h

theorem supported_union2 (h : Y.Supported I) (h' : Y'.Supported I') : (Y ⊓ Y').Supported (I ∪ I') :=
  le_inf (supported2 h Finset.subset_union_left) (supported2 h' Finset.subset_union_right)

theorem supported_inter2 (h : Y.Supported I) (h' : Y.Supported I') : Y.Supported (I ∩ I') := fun a b e =>
  Y.trans (h' (ofCoords_iff_mem_eq.2 fun n hn => by
    by_cases hI : n ∈ I
    · rw [fn199, ite_eq_left hI, ofCoords_iff_mem_eq.1 e n (Finset.mem_inter.2 ⟨hI, hn⟩)]
    · rw [fn199, ite_eq_right hI])) (h (ofCoords3 a b))

theorem offPart_ofCoords_eq (h : Y.Supported I) : Y ⊓ offPart I ⊔ ofCoords I = Y := by
  refine le_antisymm (sup_le inf_le_left h) fun a b e => ?_
  have h₁ : (Y ⊓ offPart I) a (fn199 I a b) := ⟨Y.trans e (Y.symm (h (ofCoords3 a b))), offPart2 a b⟩
  exact (Y ⊓ offPart I ⊔ ofCoords I).trans (le_sup_left (a := Y ⊓ offPart I) h₁) (le_sup_right (b := ofCoords I) (ofCoords3 a b))

theorem offPart_eq_offPart_union (h : Y.Supported I) (h' : Y'.Supported I') (hd : Disjoint I I') :
    Y ⊓ offPart I ⊔ Y' ⊓ offPart I' = Y ⊓ Y' ⊓ offPart (I ∪ I') := by
  refine le_antisymm (sup_le (le_inf (le_inf inf_le_left ?_) ?_) (le_inf (le_inf ?_ inf_le_left) ?_))
    fun a b e => ?_
  · exact inf_le_right.trans ((offPart_le_ofCoords hd).trans h')
  · exact inf_le_right.trans (offPart_le_offPart Finset.subset_union_left)
  · exact inf_le_right.trans ((offPart_le_ofCoords hd.symm).trans h)
  · exact inf_le_right.trans (offPart_le_offPart Finset.subset_union_right)
  have h₁ : (Y ⊓ offPart I) a (fn199 I a b) := ⟨Y.trans e.1.1 (Y.symm (h (ofCoords3 a b))), offPart2 a b⟩
  have h₂ : (Y' ⊓ offPart I') (fn199 I a b) b := by
    refine ⟨Y'.trans (Y'.symm (h' (offPart_le_ofCoords hd (offPart2 a b)))) e.1.2, offPart_iff_not_mem_eq.2 fun n hn => ?_⟩
    by_cases hI : n ∈ I
    · exact ite_eq_left hI
    · exact (ite_eq_right hI).trans (offPart_iff_not_mem_eq.1 e.2 n (by simp [hI, hn]))
  exact Setoid.trans' _ (le_sup_left (b := Y' ⊓ offPart I') h₁) (le_sup_right (a := Y ⊓ offPart I) h₂)

def Eq17 (I : Finset N) (Z : VarT N) : Prop := ∀ c a b, Z a b → Z (fn199 I c a) (fn199 I c b)

theorem offPart3 (h : Y.Supported I) : Eq17 I (Y ⊓ offPart I) := fun c a b e =>
  ⟨Y.trans (h (ofCoords3 c a)) (Y.trans e.1 (Y.symm (h (ofCoords3 c b)))),
    (offPart I).trans ((offPart I).symm (offPart2 c a)) (offPart2 c b)⟩

theorem Eq17.inter2 (h : Eq17 I Z) (h' : Eq17 I' Z) : Eq17 (I ∩ I') Z := fun c a b e => by
  simpa only [eq_inter3] using h' c _ _ (h c a b e)

theorem Eq17.eq_ofCoords_offPart (h : Eq17 I Z) (le : Z ≤ offPart I) : Z = (Z ⊔ ofCoords I) ⊓ offPart I := by
  refine le_antisymm (le_inf le_sup_left le) fun a b e => ?_
  have hle : Z ⊔ ofCoords I ≤ Setoid.comap (fn199 I a) Z :=
    sup_le (h a) fun u v huv => by
      change Z (fn199 I a u) (fn199 I a v)
      rw [eq412 a huv]
  have := hle e.1
  change Z (fn199 I a a) (fn199 I a b) at this
  rwa [eq361 ((offPart I).refl' a), eq361 e.2] at this

theorem le_offPart_inter (h : Z ≤ offPart I) (h' : Z ≤ offPart I') : Z ≤ offPart (I ∩ I') := fun a b e =>
  offPart_iff_not_mem_eq.2 fun n hn => by
    by_cases hI : n ∈ I
    exacts [offPart_iff_not_mem_eq.1 (h' e) n fun hI' => hn (Finset.mem_inter.2 ⟨hI, hI'⟩), offPart_iff_not_mem_eq.1 (h e) n hI]

theorem bot_varT_move_eq (g : Equiv.Perm (Sample N)) : (⊥ : VarT N).move g = ⊥ := (toOrderIsoMoveSymm g).map_bot
theorem top_varT_move_eq (g : Equiv.Perm (Sample N)) : (⊤ : VarT N).move g = ⊤ := (toOrderIsoMoveSymm g).map_top

theorem offPart_move_eq_offPart {g : Equiv.Perm (Sample N)} (hg : Renaming g I) (hd : Disjoint I I') :
    (offPart I').move g = offPart I' := by
  have split : offPart I' = ofCoords I ⊓ offPart (I ∪ I') := by
    refine le_antisymm (le_inf (offPart_le_ofCoords hd.symm) (offPart_le_offPart Finset.subset_union_right)) fun a b e => ?_
    refine offPart_iff_not_mem_eq.2 fun n hn => ?_
    by_cases hI : n ∈ I
    exacts [ofCoords_iff_mem_eq.1 e.1 n hI, offPart_iff_not_mem_eq.1 e.2 n (by simp [hI, hn])]
  rw [split, VarT.move_eq_move2, hg.ofCoords_move_eq_ofCoords_move.1, (hg.mono Finset.subset_union_left).ofCoords_move_eq_ofCoords_move.2]

theorem renaming_inv_mul {g r : Equiv.Perm (Sample N)} (hg : Renaming g I) (h₁ : (ofCoords I).move r = ofCoords I')
    (h₂ : (offPart I).move r = offPart I') : Renaming (r * g * r⁻¹) I' := by
  rw [Renaming, ← h₁, ← h₂]
  refine ⟨fun ω => ?_, fun ω ω' e => ?_⟩
  · simpa [move_iff_symm, Equiv.Perm.inv_def] using hg.1 (r.symm ω)
  · simpa [move_iff_symm, Equiv.Perm.inv_def] using hg.2 _ _ (move_iff_symm.1 e)

end CoreLib.NSEq6
