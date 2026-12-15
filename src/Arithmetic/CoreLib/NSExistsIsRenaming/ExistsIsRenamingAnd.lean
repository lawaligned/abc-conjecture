module

public import Arithmetic.CoreLib.VarPath.NormPowEqInnerOnImports

@[expose] public section

noncomputable section
namespace CoreLib.NSExistsIsRenaming

private theorem ofCoords_iff_mem_eq {I : Finset CoordIdx} {ω ω' : Sample CoordIdx} : ofCoords I ω ω' ↔ ∀ n ∈ I, ω n = ω' n :=
  funext_iff.trans Subtype.forall

private theorem offPart_iff_not_mem_eq {I : Finset CoordIdx} {ω ω' : Sample CoordIdx} : offPart I ω ω' ↔ ∀ n ∉ I, ω n = ω' n :=
  funext_iff.trans Subtype.forall

structure Pred10 (g : Equiv.Perm (Sample CoordIdx)) (I B : Finset CoordIdx) : Prop where
  eq71 : (ofCoords I).move g = ofCoords B
  offPartMoveEqOffPart : (offPart I).move g = offPart B

namespace Pred10
variable {g g' : Equiv.Perm (Sample CoordIdx)} {I B B' : Finset CoordIdx}

theorem mul (h' : Pred10 g' B B') (h : Pred10 g I B) : Pred10 (g' * g) I B' :=
  ⟨by rw [VarT.move_mul, h.eq71, h'.eq71], by rw [VarT.move_mul, h.offPartMoveEqOffPart, h'.offPartMoveEqOffPart]⟩

theorem inv2 (h : Pred10 g I B) : Pred10 g⁻¹ B I :=
  ⟨by rw [← h.eq71, ← VarT.move_mul, inv_mul_cancel, VarT.move_one_eq],
    by rw [← h.offPartMoveEqOffPart, ← VarT.move_mul, inv_mul_cancel, VarT.move_one_eq]⟩

theorem tame3 (h : Pred10 g I B) {x : VarPath CoordIdx} (hx : x.Tame I) : (x.move g).Tame B := hx.move h.eq71 h.offPartMoveEqOffPart

theorem mem_eq_iff_mem (h : Pred10 g I B) {ω ω' : Sample CoordIdx} :
    (∀ n ∈ B, g ω n = g ω' n) ↔ ∀ n ∈ I, ω n = ω' n := by
  rw [← ofCoords_iff_mem_eq, ← ofCoords_iff_mem_eq, ← h.eq71]
  change ofCoords I (g.symm (g ω)) (g.symm (g ω')) ↔ _
  rw [g.symm_apply_apply, g.symm_apply_apply]
end Pred10

section Swap
variable {u : Equiv.Perm (Sample CoordIdx)} {B B' : Finset CoordIdx}

private def memTheoremMem (u : Equiv.Perm (Sample CoordIdx)) (B B' : Finset CoordIdx) (ω : Sample CoordIdx) : Sample CoordIdx :=
  fun n => if n ∈ B' then u ω n else if n ∈ B then u⁻¹ ω n else ω n

private theorem memTheorem_eq5 {n : CoordIdx} (hn : n ∈ B') (ω : Sample CoordIdx) : memTheoremMem u B B' ω n = u ω n :=
  ite_eq_left hn

private theorem memTheorem_eq_inv (hd : Disjoint B B') {n : CoordIdx} (hn : n ∈ B) (ω : Sample CoordIdx) :
    memTheoremMem u B B' ω n = u⁻¹ ω n := by
  rw [memTheoremMem, ite_eq_right (Finset.disjoint_left.1 hd hn), ite_eq_left hn]

private theorem memTheorem_eq3 {n : CoordIdx} (hn : n ∉ B) (hn' : n ∉ B') (ω : Sample CoordIdx) :
    memTheoremMem u B B' ω n = ω n := by
  rw [memTheoremMem, ite_eq_right hn', ite_eq_right hn]

private theorem involutive_memTheorem (hu : Pred10 u B B') (hd : Disjoint B B') :
    Function.Involutive (memTheoremMem u B B') := fun ω => funext fun n => by
  by_cases hn' : n ∈ B'
  · rw [memTheorem_eq5 hn', hu.mem_eq_iff_mem.2 (fun m hm => memTheorem_eq_inv hd hm ω) n hn']
    simp
  by_cases hn : n ∈ B
  · rw [memTheorem_eq_inv hd hn, hu.inv2.mem_eq_iff_mem.2 (fun m hm => memTheorem_eq5 hm ω) n hn]
    simp
  · rw [memTheorem_eq3 hn hn', memTheorem_eq3 hn hn']

theorem Pred10.eq428 (hu : Pred10 u B B') (hd : Disjoint B B') :
    ∃ h, Renaming h (B ∪ B') ∧ ∀ x : VarPath CoordIdx, x.Tame B → x.move h = x.move u := by
  have inv := involutive_memTheorem hu hd
  have on : ∀ Y : VarT CoordIdx, Y.Supported B → Y.move inv.toPerm = Y.move u := fun Y hY => by
    have imp2 : ∀ ω, Y (memTheoremMem u B B' ω) (u⁻¹ ω) := fun ω => hY (ofCoords_iff_mem_eq.2 fun n hn => memTheorem_eq_inv hd hn ω)
    ext ω ω'
    exact ⟨fun e => Y.trans' (Y.symm' (imp2 ω)) (Y.trans' e (imp2 ω')),
      fun e => Y.trans' (imp2 ω) (Y.trans' e (Y.symm' (imp2 ω')))⟩
  have away : (offPart B).move inv.toPerm = offPart B' := by
    ext ω ω'
    change offPart B (memTheoremMem u B B' ω) (memTheoremMem u B B' ω') ↔ _
    rw [offPart_iff_not_mem_eq, offPart_iff_not_mem_eq]
    refine ⟨fun e n hn' => ?_, fun e n hn => ?_⟩
    · by_cases hn : n ∈ B
      · refine hu.mem_eq_iff_mem.1 (fun m hm => ?_) n hn
        simpa only [memTheorem_eq5 hm] using e m (Finset.disjoint_right.1 hd hm)
      · simpa only [memTheorem_eq3 hn hn'] using e n hn
    · by_cases hn' : n ∈ B'
      · rw [memTheorem_eq5 hn', memTheorem_eq5 hn']
        exact hu.mem_eq_iff_mem.2 (fun m hm => e m (Finset.disjoint_left.1 hd hm)) n hn'
      · rw [memTheorem_eq3 hn hn', memTheorem_eq3 hn hn', e n hn']
  refine ⟨inv.toPerm, ⟨fun ω => offPart_iff_not_mem_eq.2 fun n hn => ?_, fun ω ω' e => ofCoords_iff_mem_eq.2 fun n hn => ?_⟩, fun x hx => ?_⟩
  · rw [Finset.notMem_union] at hn
    exact memTheorem_eq3 hn.1 hn.2 ω
  · rw [ofCoords_iff_mem_eq] at e
    change memTheoremMem u B B' ω n = memTheoremMem u B B' ω' n
    rcases Finset.mem_union.1 hn with hn | hn
    · rw [memTheorem_eq_inv hd hn, memTheorem_eq_inv hd hn]
      exact hu.inv2.mem_eq_iff_mem.2 (fun m hm => e m (Finset.mem_union_right _ hm)) n hn
    · rw [memTheorem_eq5 hn, memTheorem_eq5 hn]
      exact hu.mem_eq_iff_mem.2 (fun m hm => e m (Finset.mem_union_left _ hm)) n hn
  · funext t
    rcases le_or_gt t 0 with ht | ht
    · rw [VarPath.move, VarPath.move, hx.neg t ht, VarT.move_eq_move2, VarT.move_eq_move2, away, hu.offPartMoveEqOffPart,
        on (x.fn70 B t) le_sup_right]
    · exact on _ (hx.pos t ht)
end Swap

variable {A : Type} {s : Finset A} {u : A → Equiv.Perm (Sample CoordIdx)} {B B' : A → Finset CoordIdx}

private theorem move_eq_move (hu : ∀ a ∈ s, Pred10 (u a) (B a) (B' a))
    (hd : ∀ a ∈ s, Disjoint (B a) (B' a)) (hs : (s : Set A).PairwiseDisjoint fun a => B a ∪ B' a) :
    ∃ h, Renaming h (s.biUnion fun a => B a ∪ B' a) ∧
      ∀ a ∈ s, ∀ x : VarPath CoordIdx, x.Tame (B a) → x.move h = x.move (u a) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1, Renaming.one_one _, by simp⟩
  | insert a s ha ih =>
    obtain ⟨h, eq_gt_eq_gt2, e⟩ := ih (fun b hb => hu b (Finset.mem_insert_of_mem hb))
      (fun b hb => hd b (Finset.mem_insert_of_mem hb)) (hs.subset (by simp))
    obtain ⟨h₀, x3, e₀⟩ := (hu a (Finset.mem_insert_self _ _)).eq428 (hd a (Finset.mem_insert_self _ _))
    have field16 : ∀ b ∈ s, Disjoint (B a ∪ B' a) (B b ∪ B' b) := fun b hb =>
      hs (by simp) (by simp [hb]) fun eq => ha (eq ▸ hb)
    rw [Finset.biUnion_insert]
    refine ⟨h₀ * h, (x3.mono Finset.subset_union_left).mul (eq_gt_eq_gt2.mono Finset.subset_union_right), fun b hb x hx => ?_⟩
    rw [VarPath.move_mul]
    rcases Finset.mem_insert.1 hb with rfl | hb'
    · rw [hx.move_eq3 eq_gt_eq_gt2, e₀ x hx]
      exact (Finset.disjoint_biUnion_left _ _ _).2 fun c hc => (field16 c hc).symm.mono_right Finset.subset_union_left
    · rw [e b hb' x hx]
      exact ((hu b hb).tame3 hx).move_eq3 x3 ((field16 b hb').mono_right Finset.subset_union_right)

theorem move_eq_move_of_exists_isRenaming (hu : ∀ a ∈ s, Pred10 (u a) (B a) (B' a)) (hB : (s : Set A).PairwiseDisjoint B)
    (hB' : (s : Set A).PairwiseDisjoint B') :
    ∃ h, IsRenaming h ∧ ∀ a ∈ s, ∀ x : VarPath CoordIdx, x.Tame (B a) → x.move h = x.move (u a) := by
  obtain ⟨σ, size, -, aux55, fix⟩ := eq_of_exists_perm (s.biUnion B') (s.biUnion B)
  obtain ⟨τ, eq_gt_eq_gt2, -, carry⟩ := renaming_and_eq_and σ (fun n => congrArg (· + 2) (size n)) _ fix
  have field16 : ∀ a ∈ s, ∀ b ∈ s, Disjoint (B a) ((B' b).image σ) := fun a ha b hb =>
    aux55.symm.mono ((Finset.subset_biUnion_of_mem B ha).trans Finset.subset_union_left)
      (Finset.image_subset_image (Finset.subset_biUnion_of_mem B' hb))
  obtain ⟨h, x3, e⟩ := move_eq_move (u := fun a => τ * u a) (B' := fun a => (B' a).image σ)
    (fun a ha => Pred10.mul ⟨(carry _).1, (carry _).2⟩ (hu a ha)) (fun a ha => field16 a ha a ha)
    fun a ha b hb ne => Finset.disjoint_union_left.2
      ⟨Finset.disjoint_union_right.2 ⟨hB ha hb ne, field16 a ha b hb⟩, Finset.disjoint_union_right.2
        ⟨(field16 b hb a ha).symm, (Finset.disjoint_image σ.injective).2 (hB' ha hb ne)⟩⟩
  refine ⟨τ⁻¹ * h, IsRenaming.mul ⟨_, eq_gt_eq_gt2.inv2⟩ ⟨_, x3⟩, fun a ha x hx => ?_⟩
  rw [VarPath.move_mul, e a ha x hx, ← VarPath.move_mul, inv_mul_cancel_left]

def ExistsIsRenamingAnd (φ : VarPath CoordIdx → VarPath CoordIdx) (I B : Finset CoordIdx) : Prop :=
  ∃ g, IsRenaming g ∧ Pred10 g I B ∧ ∀ x : VarPath CoordIdx, x.Tame I → φ x = x.move g

namespace ExistsIsRenamingAnd
variable {φ φ' : VarPath CoordIdx → VarPath CoordIdx} {I B B' : Finset CoordIdx} {x : VarPath CoordIdx}

theorem tame3 (h : ExistsIsRenamingAnd φ I B) (hx : x.Tame I) : (φ x).Tame B :=
  let ⟨_, _, carry, e⟩ := h
  e x hx ▸ carry.tame3 hx

theorem norm (h : ExistsIsRenamingAnd φ I B) (hx : x.Tame I) : (φ x).norm = x.norm :=
  let ⟨_, eq_gt_eq_gt2, _, e⟩ := h
  e x hx ▸ VarPath.IsTame.move_norm_eq_norm ⟨I, hx⟩ eq_gt_eq_gt2

theorem comp (h' : ExistsIsRenamingAnd φ' B B') (h : ExistsIsRenamingAnd φ I B) : ExistsIsRenamingAnd (fun x => φ' (φ x)) I B' :=
  let ⟨g, eq_gt_eq_gt2, carry, e⟩ := h
  let ⟨g', x3, x2, e'⟩ := h'
  ⟨g' * g, x3.mul eq_gt_eq_gt2, x2.mul carry, fun x hx => by
    rw [VarPath.move_mul, ← e x hx, ← e' _ (h.tame3 hx)]⟩
end ExistsIsRenamingAnd

theorem existsIs_image_eqEq (c : ℕ) (I : Finset CoordIdx) : ExistsIsRenamingAnd (VarPath.fn175 c) I (I.image (CoordIdx.eqEq c)) :=
  let ⟨g, ofCoords, off, e⟩ := eq_move_one c I
  ⟨g.1, g.2, ⟨ofCoords, off⟩, e⟩

theorem existsIs_move_one {m : ℕ} (c : FinImpFinset m) (j : Fin m) (k : Fin (c.q j)) :
    ExistsIsRenamingAnd (VarPath.move (c.g j k).1) (c.I j) (c.I' j k) :=
  ⟨_, (c.g j k).2, ⟨c.eq71 j k, c.offPartMoveEqOffPart j k⟩, fun _ _ => rfl⟩

theorem move_eq_of_exists_isRenaming {I : A → Finset CoordIdx} {φ φ' : A → VarPath CoordIdx → VarPath CoordIdx}
    (h : ∀ a ∈ s, ExistsIsRenamingAnd (φ a) (I a) (B a)) (h' : ∀ a ∈ s, ExistsIsRenamingAnd (φ' a) (I a) (B' a))
    (hB : (s : Set A).PairwiseDisjoint B) (hB' : (s : Set A).PairwiseDisjoint B') :
    ∃ g, IsRenaming g ∧ ∀ a ∈ s, ∀ x : VarPath CoordIdx, x.Tame (I a) → (φ a x).move g = φ' a x := by
  choose! g _ carry e using h
  choose! g' _ x2 e' using h'
  obtain ⟨r, eq_gt_eq_gt2, hr⟩ := move_eq_move_of_exists_isRenaming (u := fun a => g' a * (g a)⁻¹)
    (fun a ha => (x2 a ha).mul (carry a ha).inv2) hB hB'
  refine ⟨r, eq_gt_eq_gt2, fun a ha x hx => ?_⟩
  rw [e a ha x hx, hr a ha _ ((carry a ha).tame3 hx), ← VarPath.move_mul, inv_mul_cancel_right, e' a ha x hx]

end CoreLib.NSExistsIsRenaming
