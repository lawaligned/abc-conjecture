module

public import Arithmetic.CoreLib.ISupAlongEq

@[expose] public section

noncomputable section
namespace CoreLib
namespace NeZeroImp
variable {N : Type} [Alphabet N] [DecidableEq N] {I I' : Finset N}

omit [DecidableEq N] in
theorem ofCoords_iff_mem_eq {ω ω' : Sample N} : ofCoords I ω ω' ↔ ∀ n ∈ I, ω n = ω' n :=
  ⟨fun h n hn => congrFun h ⟨n, hn⟩, fun h => funext fun n => h n n.2⟩

omit [DecidableEq N] in
theorem offPart_iff_not_mem_eq {ω ω' : Sample N} : offPart I ω ω' ↔ ∀ n ∉ I, ω n = ω' n :=
  ⟨fun h n hn => congrFun h ⟨n, hn⟩, fun h => funext fun n => h n n.2⟩

omit [DecidableEq N] in
theorem ofCoords_le_ofCoords2 (h : I ⊆ I') : ofCoords I' ≤ ofCoords I :=
  fun _ _ e => ofCoords_iff_mem_eq.2 fun n hn => ofCoords_iff_mem_eq.1 e n (h hn)

omit [DecidableEq N] in
theorem offPart_le_offPart (h : I ⊆ I') : offPart I ≤ offPart I' :=
  fun _ _ e => offPart_iff_not_mem_eq.2 fun n hn => offPart_iff_not_mem_eq.1 e n fun hn' => hn (h hn')

theorem offPart_le_ofCoords2 : offPart I ≤ ofCoords (I' \ I) :=
  fun _ _ e => ofCoords_iff_mem_eq.2 fun n hn => offPart_iff_not_mem_eq.1 e n (Finset.mem_sdiff.1 hn).2

theorem ofCoords_offPart_le_offPart : ofCoords (I' \ I) ⊓ offPart I' ≤ offPart I := by
  intro ω ω' e
  refine offPart_iff_not_mem_eq.2 fun n hn => ?_
  by_cases hn' : n ∈ I'
  · exact ofCoords_iff_mem_eq.1 e.1 n (Finset.mem_sdiff.2 ⟨hn', hn⟩)
  · exact offPart_iff_not_mem_eq.1 e.2 n hn'

theorem tame {x : VarPath N} (hx : x.Tame I) (h : I ⊆ I') : x.Tame I' where
  mono := hx.mono
  finite := hx.finite
  left := hx.left
  low := hx.low
  high := hx.high
  pos t ht := (ofCoords_le_ofCoords2 h).trans (hx.pos t ht)
  neg t ht := by
    have hoff : x t ≤ offPart I := (hx.neg t ht).le.trans inf_le_right
    refine le_antisymm (le_inf le_sup_left (hoff.trans (offPart_le_offPart h))) ?_
    have h₁ : x.fn70 I' t ≤ x.fn70 I t := sup_le_sup_left (ofCoords_le_ofCoords2 h) _
    have h₂ : x.fn70 I' t ≤ ofCoords (I' \ I) :=
      sup_le (hoff.trans offPart_le_ofCoords2) (ofCoords_le_ofCoords2 Finset.sdiff_subset)
    refine le_trans ?_ (hx.neg t ht).ge
    exact le_inf (inf_le_left.trans h₁) ((inf_le_inf_right _ h₂).trans ofCoords_offPart_le_offPart)

omit [DecidableEq N] in
theorem renaming2 {g : Equiv.Perm (Sample N)} (hg : Renaming g I) (h : I ⊆ I') : Renaming g I' := by
  refine ⟨fun ω => offPart_le_offPart h (hg.1 ω), fun ω ω' e => ofCoords_iff_mem_eq.2 fun n hn => ?_⟩
  by_cases hn' : n ∈ I
  · exact ofCoords_iff_mem_eq.1 (hg.2 ω ω' (ofCoords_le_ofCoords2 h e)) n hn'
  · rw [offPart_iff_not_mem_eq.1 (hg.1 ω) n hn', offPart_iff_not_mem_eq.1 (hg.1 ω') n hn', ofCoords_iff_mem_eq.1 e n hn]

omit [DecidableEq N] in
theorem move_iff_symm {g : Equiv.Perm (Sample N)} {Y : VarT N} {a b : Sample N} :
    VarT.move g Y a b ↔ Y (g.symm a) (g.symm b) := Iff.rfl

omit [DecidableEq N] in
theorem move_symm_move_eq (g : Equiv.Perm (Sample N)) (Y : VarT N) : VarT.move g.symm (VarT.move g Y) = Y := by
  ext a b
  rw [move_iff_symm, move_iff_symm, Equiv.symm_symm, g.symm_apply_apply, g.symm_apply_apply]

omit [DecidableEq N] in
theorem monotone_move (g : Equiv.Perm (Sample N)) : Monotone (VarT.move g) := fun _ _ h _ _ e => h e

def toOrderIsoMoveSymm (g : Equiv.Perm (Sample N)) : VarT N ≃o VarT N :=
  Equiv.toOrderIso ⟨VarT.move g, VarT.move g.symm, move_symm_move_eq g, move_symm_move_eq g.symm⟩
    (monotone_move g) (monotone_move g.symm)

omit [DecidableEq N] in
theorem toOrder_ofCoords_eq_ofCoords {g : Equiv.Perm (Sample N)} (hg : Renaming g I) (hg' : Renaming g.symm I) :
    toOrderIsoMoveSymm g (ofCoords I) = ofCoords I := by
  ext a b
  exact ⟨fun e => by simpa using hg.2 _ _ e, fun e => hg'.2 a b e⟩

omit [DecidableEq N] in
theorem toOrder_offPart_eq_offPart {g : Equiv.Perm (Sample N)} (hg' : Renaming g.symm I) : toOrderIsoMoveSymm g (offPart I) = offPart I := by
  ext a b
  exact ⟨fun e => (offPart I).trans ((offPart I).symm (hg'.1 a)) ((offPart I).trans e (hg'.1 b)),
    fun e => (offPart I).trans (hg'.1 a) ((offPart I).trans e ((offPart I).symm (hg'.1 b)))⟩

omit [DecidableEq N] in
theorem move_tame {x : VarPath N} (hx : x.Tame I) {g : Equiv.Perm (Sample N)} (hg : Renaming g I)
    (hg' : Renaming g.symm I) : (x.move g).Tame I where
  mono := (toOrderIsoMoveSymm g).monotone.comp hx.mono
  finite := by
    have := hx.finite.image (toOrderIsoMoveSymm g)
    rwa [← Set.range_comp] at this
  left t := by
    obtain ⟨ε, hε, h⟩ := hx.left t
    exact ⟨ε, hε, fun s hs => congrArg (VarT.move g) (h s hs)⟩
  low := hx.low.imp fun _ h => (congrArg (toOrderIsoMoveSymm g) h).trans (toOrderIsoMoveSymm g).map_bot
  high := hx.high.imp fun _ h => (congrArg (toOrderIsoMoveSymm g) h).trans (toOrderIsoMoveSymm g).map_top
  pos t ht := (toOrder_ofCoords_eq_ofCoords hg hg').ge.trans ((toOrderIsoMoveSymm g).monotone (hx.pos t ht))
  neg t ht := by
    have := congrArg (toOrderIsoMoveSymm g) (hx.neg t ht)
    rwa [VarPath.fn70, map_inf, map_sup, toOrder_ofCoords_eq_ofCoords hg hg', toOrder_offPart_eq_offPart hg'] at this

theorem move_isTame {x : VarPath N} (hx : x.IsTame) {g : Equiv.Perm (Sample N)} (hg : IsRenaming g)
    (hg' : IsRenaming g.symm) : (x.move g).IsTame := by
  obtain ⟨I, hx⟩ := hx
  obtain ⟨J, hg⟩ := hg
  obtain ⟨J', hg'⟩ := hg'
  refine ⟨I ∪ J ∪ J', move_tame (tame hx ?_) (renaming2 hg ?_) (renaming2 hg' ?_)⟩ <;>
    intro n hn <;> simp [hn]

omit [DecidableEq N] in
theorem ofCoords_empty_finset_eq : ofCoords (∅ : Finset N) = ⊤ := top_le_iff.1 fun _ _ _ => ofCoords_iff_mem_eq.2 (by simp)

omit [DecidableEq N] in
theorem offPart_empty_finset_eq : offPart (∅ : Finset N) = ⊥ := le_bot_iff.1 fun _ _ e => funext fun n => offPart_iff_not_mem_eq.1 e n (by simp)

omit [DecidableEq N] in
theorem trivObj_varPath_eq_le_zero_bot_top (t : ℝ) : (VarPath.trivObj : VarPath N) t = if t ≤ 0 then ⊥ else ⊤ := by
  simp [VarPath.trivObj, VarPath.F]

omit [DecidableEq N] in
theorem trivObj_varPath_tame : (VarPath.trivObj : VarPath N).Tame ∅ where
  mono s t h := by
    rw [trivObj_varPath_eq_le_zero_bot_top, trivObj_varPath_eq_le_zero_bot_top]
    split_ifs with hs ht ht
    exacts [le_rfl, bot_le, absurd (h.trans ht) hs, le_rfl]
  finite := (Set.toFinite {⊥, ⊤}).subset (by rintro _ ⟨t, rfl⟩; rw [trivObj_varPath_eq_le_zero_bot_top]; split_ifs <;> simp)
  left t := by
    rcases le_or_gt t 0 with ht | ht
    · exact ⟨1, one_pos, fun s hs => by rw [trivObj_varPath_eq_le_zero_bot_top, trivObj_varPath_eq_le_zero_bot_top, ite_eq_left ht, ite_eq_left (hs.2.trans ht)]⟩
    · exact ⟨t, ht, fun s hs => by
        rw [trivObj_varPath_eq_le_zero_bot_top, trivObj_varPath_eq_le_zero_bot_top, ite_eq_right ht.not_ge, ite_eq_right (by simpa using hs.1)]⟩
  low := ⟨0, by simp [trivObj_varPath_eq_le_zero_bot_top]⟩
  high := ⟨1, by simp [trivObj_varPath_eq_le_zero_bot_top]⟩
  pos t ht := by rw [VarT.Supported, trivObj_varPath_eq_le_zero_bot_top, ite_eq_right ht.not_ge]; exact le_top
  neg t ht := by rw [offPart_empty_finset_eq, trivObj_varPath_eq_le_zero_bot_top, ite_eq_left ht, inf_bot_eq]

end NeZeroImp
end CoreLib
