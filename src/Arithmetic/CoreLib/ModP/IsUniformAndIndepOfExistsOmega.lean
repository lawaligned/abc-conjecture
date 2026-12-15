module

public import Arithmetic.CoreLib.ModP.PermuteEq
import Arithmetic.CoreLib.NeZeroImp.ToOrderIsoMoveSymm

@[expose] public section

open MeasureTheory
open scoped BigOperators
noncomputable section
namespace CoreLib.ModP
variable {Γ Δ Θ : Type}

namespace NSImpFinSize
theorem oneEq_iff_ker_eq {J : Finset CoordIdx} {E : Omega → Γ} : (Struct4.oneEq J).Is E ↔ Setoid.ker E = ofCoords J := Iff.rfl

theorem dependsOn_set_coordIdx {J : Finset CoordIdx} {E : Omega → Γ} (h : (Struct4.oneEq J).Is E) : DependsOn E (J : Set CoordIdx) :=
  dependsOn_set_coordIdx_iff.2 (oneEq_iff_ker_eq.1 h).ge

theorem isUniform11 [Fintype Γ] {J : Finset CoordIdx} {E : Omega → Γ} (h : (Struct4.oneEq J).Is E)
    (card : Fintype.card (ImpFinSizeCoordIdxTheorem J) = Fintype.card Γ) : IsUniform E := by
  have inj : Function.Injective fun x => E (extend2 J x) := fun x y e => by
    have : ofCoords J (extend2 J x) (extend2 J y) := (oneEq_iff_ker_eq.1 h).le e
    exact (coordsOn_extend2_eq J x).symm.trans (Eq.trans this (coordsOn_extend2_eq J y))
  have := isUniform17 (isUniform_coordsOn J) (Equiv.ofBijective _ ((Fintype.bijective_iff_injective_and_card _).2 ⟨inj, card⟩))
  simpa only [Equiv.ofBijective_apply, extend2_coordsOn_eq (dependsOn_set_coordIdx h)] using this

theorem card_impFin_coordIdx_eq {q : ℕ} (hq : 2 ≤ q) (l : ℕ) : Fintype.card (ImpFinSizeCoordIdxTheorem {coordIdx q l}) = q := by
  rw [Fintype.card_pi, Finset.prod_coe_sort {coordIdx q l} fun n => Fintype.card (Fin (Alphabet.size n)),
    Finset.prod_singleton, Fintype.card_fin]
  exact Nat.sub_add_cancel hq

theorem disjoint_and_card_impFin (I : Finset CoordIdx) {q : ℕ} (hq : 0 < q) :
    ∃ J : Finset CoordIdx, Disjoint I J ∧ Fintype.card (ImpFinSizeCoordIdxTheorem J) = q := by
  rcases (Nat.succ_le_of_lt hq).eq_or_lt with rfl | hq
  · exact ⟨∅, Finset.disjoint_empty_right I, by simp⟩
  obtain ⟨l, hl⟩ := Infinite.exists_notMem_finset (I.image Prod.snd)
  exact ⟨{coordIdx q l}, Finset.disjoint_singleton_right.2 fun h => hl (Finset.mem_image_of_mem Prod.snd h),
    card_impFin_coordIdx_eq hq l⟩
end NSImpFinSize

theorem disjoint_and_isUniform_and_oneEq (Γ : Type) [Fintype Γ] [Nonempty Γ] (I : Finset CoordIdx) :
    ∃ (E : Omega → Γ) (J : Finset CoordIdx), Disjoint I J ∧ IsUniform E ∧ (Struct4.oneEq J).Is E := by
  obtain ⟨J, hd, card⟩ := NSImpFinSize.disjoint_and_card_impFin I (Fintype.card_pos (α := Γ))
  let e := Fintype.equivOfCardEq card
  exact ⟨fun ω => e (coordsOn J ω), J, hd, NSImpFinSize.isUniform17 (isUniform_coordsOn J) e, Setoid.ext fun _ _ => e.injective.eq_iff⟩

theorem isUniform_and_indep_of_exists_omega (Γ : Type) [Fintype Γ] [Nonempty Γ] {Z : Omega → Δ} (h : Loc Z) :
    ∃ E : Omega → Γ, IsUniform E ∧ Indep E Z :=
  let ⟨I, hI⟩ := h
  let ⟨E, _, hd, hE, tendstoAtTop⟩ := disjoint_and_isUniform_and_oneEq Γ I
  ⟨E, hE, indep11 (NSImpFinSize.dependsOn_set_coordIdx tendstoAtTop) hI hd.symm⟩

namespace NSImpFinSize
theorem prOf_div_eq_gt {X : Type} [Fintype X] (p q : X → Prop) [Fintype {x // p x}] [Nonempty {x // p x}] :
    ImpAbbrevAbbrevAux.prOf (fun x : {x // p x} => q x) * ImpAbbrevAbbrevAux.prOf p = ImpAbbrevAbbrevAux.prOf fun x => q x ∧ p x := by
  classical
  have pos : (Fintype.card {x // p x} : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  unfold ImpAbbrevAbbrevAux.prOf
  rw [← Fintype.card_subtype p, div_mul_div_cancel₀ pos]
  congr 2
  exact Finset.card_bij (fun x _ => x.1) (fun x hx => by simpa [x.2] using hx) (fun _ _ _ _ => Subtype.ext)
    fun x hx => by simpa [and_comm] using hx

theorem and_and3 {Z' : Omega → Δ} {E : Omega → Θ} (h' : Loc Z') (hE : Loc E) (I : Finset CoordIdx) :
    ∃ (φ : Set.range E → Omega → Δ) (J : Finset CoordIdx), Disjoint I J ∧ (∀ e, DependsOn (φ e) (J : Set CoordIdx)) ∧
      ∀ e z, prOf (fun ω => φ e ω = z) * prOf (fun ω => E ω = e) = prOf fun ω => Z' ω = z ∧ E ω = e := by
  classical
  obtain ⟨K, hK', hK⟩ := dependsOn_set_coordIdx_and h' hE
  have := hE.range_finite2.fintype
  let fib : Set.range E → Type := fun e => {x : ImpFinSizeCoordIdxTheorem K // E (extend2 K x) = e}
  have : ∀ e, Nonempty (fib e) := fun ⟨_, ω, e⟩ => ⟨⟨coordsOn K ω, (extend2_coordsOn_eq hK ω).trans e⟩⟩
  obtain ⟨T, J, hd, hT, tendstoAtTop⟩ := disjoint_and_isUniform_and_oneEq (∀ e, fib e) I
  refine ⟨fun e ω => Z' (extend2 K (T ω e).1), J, hd,
    fun e => dependsOn (dependsOn_set_coordIdx tendstoAtTop) (factorsThru T fun t => Z' (extend2 K (t e).1)), fun e z => ?_⟩
  rw [prOf_eq_gt_eq4 ((isUniform_eq_gt_iff (E := fun e ω => T ω e)).1 hT |>.1 e) fun x => Z' (extend2 K x.1) = z,
    prOf_eq_prOf3 (dependsOn hK (factorsThru E (· = e.1))),
    prOf_eq_prOf3 (I := K) fun ω ω' eq => congrArg₂ (fun a b => a = z ∧ b = e.1) (hK' eq) (hK eq)]
  exact prOf_div_eq_gt (fun x => E (extend2 K x) = e) fun x => Z' (extend2 K x) = z
end NSImpFinSize

theorem LocAndLoc.permute_eq5 {Z : Omega → Γ} {Z' : Omega → Δ} {E : Omega → Θ} (h : LocAndLoc Z Z' E) (hE : FactorsThru E Z)
    {I : Finset CoordIdx} (hI : DependsOn Z (I : Set CoordIdx)) : ∃ (g : Ren) (I₁ : Finset CoordIdx), Disjoint I I₁ ∧
      permute g Z = Z ∧ FactorsThru (permute g Z') (paired E (coordsOn I₁)) := by
  obtain ⟨eqGt5, hZ', x2, cond⟩ := h
  obtain ⟨φ, J, hd, dep, law⟩ := NSImpFinSize.and_and3 hZ' x2 I
  let Y : Omega → Δ := fun ω => φ ⟨E ω, ω, rfl⟩ ω
  have hY : FactorsThru Y (paired E (coordsOn J)) := fun ω ω' e => by
    have e₁ : (⟨E ω, ω, rfl⟩ : Set.range E) = ⟨E ω', ω', rfl⟩ := Subtype.ext (congrArg Prod.fst e)
    simp only [Y, e₁]
    exact dep _ (NeZeroImp.ofCoords_iff_mem_eq.1 (congrArg Prod.snd e))
  have statement_eq : EqGt (paired Z Z') (paired Z Y) := fun ⟨c, z⟩ => by
    simp only [Prod.mk.injEq]
    by_cases hc : ∃ x3, Z x3 = c
    swap
    · rw [NSImpFinSize.prOf_eq_zero fun ω hω => hc ⟨ω, hω.1⟩, NSImpFinSize.prOf_eq_zero fun ω hω => hc ⟨ω, hω.1⟩]
    obtain ⟨x3, rfl⟩ := hc
    have e₁ : prOf (fun ω => Z ω = Z x3 ∧ Z' ω = z) = prOf fun ω => Z ω = Z x3 ∧ Z' ω = z ∧ E ω = E x3 :=
      NSImpFinSize.prOf_eq_prOf2 fun ω => and_congr_right fun e => (and_iff_left (hE _ _ e)).symm
    have e₂ : prOf (fun ω => Z ω = Z x3 ∧ E ω = E x3) = prOf fun ω => Z ω = Z x3 :=
      NSImpFinSize.prOf_eq_prOf2 fun ω => and_iff_left_of_imp (hE _ _)
    have e₃ : prOf (fun ω => Z ω = Z x3 ∧ Y ω = z) = prOf fun ω => Z ω = Z x3 ∧ φ ⟨E x3, x3, rfl⟩ ω = z :=
      NSImpFinSize.prOf_eq_prOf2 fun ω => and_congr_right fun e => by
        have : (⟨E ω, ω, rfl⟩ : Set.range E) = ⟨E x3, x3, rfl⟩ := Subtype.ext (hE _ _ e)
        simp only [Y, this]
    refine mul_right_cancel₀ (NSImpFinSize.zero_lt_prOf (A := fun ω => E ω = E x3) (x2.comp (· = E x3)) rfl).ne' ?_
    rw [e₁, cond, e₂, e₃, (indep11 hI (dep _) hd).2.2, mul_assoc, law]
  obtain ⟨g, hg, hg'⟩ := NSImpFinSize.permute_eq_and_permute_eq (eqGt5.paired hZ') (eqGt5.paired ((x2.paired (NSImpFinSize.loc_coordsOn J)).aux405 hY)) statement_eq
  exact ⟨g, J, hd, hg, hg' ▸ hY⟩

namespace NSImpFinSize
theorem move_permute {B : Struct4} {Z : Omega → Γ} (h : B.Is Z) (g : Ren) : (B.move g).Is (permute g Z) :=
  congrArg (VarT.move g.1) h
theorem move_leKer_permute {B : Struct4} {Z : Omega → Γ} (h : B.LeKerDef Z) (g : Ren) : (B.move g).LeKerDef (permute g Z) :=
  NeZeroImp.monotone_move g.1 h
theorem move_locAnd_permute {B : Struct4} {Z : Omega → Γ} (h : B.LocAndLe Z) (g : Ren) : (B.move g).LocAndLe (permute g Z) :=
  ⟨h.1.permute g, NeZeroImp.monotone_move g.1 h.2⟩
theorem move_inv_eq_oneEq (B : Struct4) : B.move B.g⁻¹ = Struct4.oneEq B.I := by
  rw [Struct4.move, inv_mul_cancel, Struct4.oneEq]

theorem oneEq_locAnd {I J : Finset CoordIdx} (hd : Disjoint I J) {Z : Omega → Γ} (h : DependsOn Z (J : Set CoordIdx)) :
    (Struct4.oneEq I).LocAndLe Z :=
  ⟨⟨J, h⟩, fun _ _ e => h fun n hn => NeZeroImp.offPart_iff_not_mem_eq.1 e n (Finset.disjoint_right.1 hd hn)⟩

theorem offPart_eq_ofCoords_offPart {I J : Finset CoordIdx} (hd : Disjoint I J) : offPart I = ofCoords J ⊓ offPart (I ∪ J) := by
  refine le_antisymm (le_inf ?_ (NeZeroImp.offPart_le_offPart Finset.subset_union_left)) ?_
  · exact fun _ _ e => NeZeroImp.ofCoords_iff_mem_eq.2 fun n hn => NeZeroImp.offPart_iff_not_mem_eq.1 e n (Finset.disjoint_right.1 hd hn)
  · rw [← Finset.union_sdiff_cancel_left hd]
    simpa using NeZeroImp.ofCoords_offPart_le_offPart (I := I) (I' := I ∪ J)

theorem permute_eq_and_offPart [Fintype Γ] {I J : Finset CoordIdx} (hd : Disjoint I J) {X Y : Omega → Γ}
    (hX : (Struct4.oneEq I).Is X) (hY : (Struct4.oneEq J).Is Y) (i1 : IsUniform X) (i2 : IsUniform Y) :
    ∃ g : Ren, permute g Y = X ∧ (offPart J).move g.1 = offPart I := by
  have dX := dependsOn_set_coordIdx hX
  have x2 := dependsOn_set_coordIdx hY
  have ind := indep11 dX x2 hd
  obtain ⟨g, eq_gt_eq_gt2, hg⟩ := conj (Finset.union_comm J I ▸ dependsOn_paired_coordIdx_set_coordIdx x2 dX) (dependsOn_paired_coordIdx_set_coordIdx dX x2)
    (eqGt_paired ind.symm ind (eqGt32 i2 i1) (eqGt32 i1 i2))
  have hXY : permute g X = Y := funext fun ω => congrArg Prod.snd (congrFun hg ω)
  refine ⟨g, funext fun ω => congrArg Prod.fst (congrFun hg ω), ?_⟩
  rw [offPart_eq_ofCoords_offPart hd.symm, VarT.move_eq_move2, Finset.union_comm J I, eq_gt_eq_gt2.ofCoords_move_eq_ofCoords_move.2, ← oneEq_iff_ker_eq.1 hX, ← ker_permute_eq_move, hXY,
    oneEq_iff_ker_eq.1 hY, ← offPart_eq_ofCoords_offPart hd]

theorem permute_eq_and_move [Fintype Γ] {B B' : Struct4} {X Y : Omega → Γ} (hX : B.Is X) (hY : B'.Is Y) (i1 : IsUniform X)
    (i2 : IsUniform Y) : ∃ g : Ren, permute g Y = X ∧ (B'.move g).moveOneOffPart = B.moveOneOffPart := by
  have : Nonempty Γ := ⟨X 0⟩
  obtain ⟨E, J, hd, x2, hE⟩ := disjoint_and_isUniform_and_oneEq Γ (B.I ∪ B'.I)
  rw [Finset.disjoint_union_left] at hd
  obtain ⟨g, hg, cg⟩ := permute_eq_and_offPart hd.1 (move_inv_eq_oneEq B ▸ move_permute hX B.g⁻¹) hE (i1.permute _) x2
  obtain ⟨k, hk, elimCondOne⟩ := permute_eq_and_offPart hd.2.symm hE (move_inv_eq_oneEq B' ▸ move_permute hY B'.g⁻¹) x2 (i2.permute _)
  refine ⟨B.g * (g * (k * B'.g⁻¹)), ?_, ?_⟩
  · rw [permute_mul_eq_permute, permute_mul_eq_permute, permute_mul_eq_permute, hk, hg, permute_inv_eq]
  · change VarT.move B.g.1 (VarT.move g.1 (VarT.move k.1 (B'.move B'.g⁻¹).moveOneOffPart)) = _
    rw [move_inv_eq_oneEq]
    exact congrArg (VarT.move B.g.1) ((congrArg (VarT.move g.1) elimCondOne).trans cg)

theorem ofCoords_union_eq_ofCoords (I J : Finset CoordIdx) : ofCoords (I ∪ J) = ofCoords I ⊓ ofCoords J :=
  Setoid.ext fun _ _ => by
    simp only [Setoid.inf_iff_and, NeZeroImp.ofCoords_iff_mem_eq, Finset.forall_mem_union]
end NSImpFinSize

theorem Indep.aux426 {Z : Omega → Γ} {Z' : Omega → Δ} (h : Indep Z Z') : ∃ B : Struct4, B.LeKerDef Z ∧ B.LocAndLe Z' := by
  obtain ⟨I, hI⟩ := h.1
  obtain ⟨k, J, hd, tendstoAtTop⟩ := NSImpFinSize.disjoint_and_dependsOn_permute h.2.1 I
  have ind := indep11 hI tendstoAtTop hd
  obtain ⟨g, hg, hg'⟩ := NSImpFinSize.permute_eq_and_permute_eq (ind.1.paired ind.2.1) (h.1.paired h.2.1)
    (NSImpFinSize.eqGt_paired ind h (fun _ => rfl) (NSImpFinSize.eqGt_permute h.2.1 k))
  have on : (Struct4.oneEq I).LeKerDef Z := dependsOn_set_coordIdx_iff.1 hI
  exact ⟨(Struct4.oneEq I).move g, hg ▸ NSImpFinSize.move_leKer_permute on g, hg' ▸ NSImpFinSize.move_locAnd_permute (NSImpFinSize.oneEq_locAnd hd tendstoAtTop) g⟩

theorem IsUniform.aux426 [Fintype Γ] {E : Omega → Γ} {Z : Omega → Δ} (hE : IsUniform E) (h : Indep E Z) :
    ∃ B : Struct4, B.Is E ∧ B.LocAndLe Z := by
  have : Nonempty Γ := ⟨E 0⟩
  obtain ⟨I, hI⟩ := h.2.1
  obtain ⟨E₀, J, hd, u₀, tendstoAtTop⟩ := disjoint_and_isUniform_and_oneEq Γ I
  have ind := indep11 (NSImpFinSize.dependsOn_set_coordIdx tendstoAtTop) hI hd.symm
  obtain ⟨g, hg, hg'⟩ := NSImpFinSize.permute_eq_and_permute_eq (ind.1.paired ind.2.1) (h.1.paired h.2.1)
    (NSImpFinSize.eqGt_paired ind h (NSImpFinSize.eqGt32 u₀ hE) fun _ => rfl)
  exact ⟨(Struct4.oneEq J).move g, hg ▸ NSImpFinSize.move_permute tendstoAtTop g, hg' ▸ NSImpFinSize.move_locAnd_permute (NSImpFinSize.oneEq_locAnd hd.symm hI) g⟩

theorem Struct4.aux238 [Fintype Γ] [Fintype Δ] {B : Struct4} {E : Omega → Γ} {E' : Omega → Δ} (h : B.Is (paired E E'))
    (hu : IsUniform (paired E E')) : ∃ B₁ B₂, B.Struct42 B₁ B₂ ∧ B₁.Is E ∧ B₂.Is E' := by
  have : Nonempty Γ := ⟨E 0⟩
  have : Nonempty Δ := ⟨E' 0⟩
  obtain ⟨Y, J, -, i2, hY⟩ := disjoint_and_isUniform_and_oneEq Γ ∅
  obtain ⟨Y', J', hd, x2, hY'⟩ := disjoint_and_isUniform_and_oneEq Δ J
  have x3 : (Struct4.oneEq (J ∪ J')).Is (paired Y Y') := by
    rw [NSImpFinSize.oneEq_iff_ker_eq, NSImpFinSize.ofCoords_union_eq_ofCoords, ← NSImpFinSize.oneEq_iff_ker_eq.1 hY, ← NSImpFinSize.oneEq_iff_ker_eq.1 hY']
    exact Setoid.ext fun _ _ => Prod.ext_iff
  obtain ⟨g, hg, moveOneOffPart⟩ := NSImpFinSize.permute_eq_and_move h x3 hu
    (isUniform_paired_iff_isUniform.2 ⟨i2, x2, indep11 (NSImpFinSize.dependsOn_set_coordIdx hY) (NSImpFinSize.dependsOn_set_coordIdx hY') hd⟩)
  have e : permute g Y = E := funext fun ω => congrArg Prod.fst (congrFun hg ω)
  have e' : permute g Y' = E' := funext fun ω => congrArg Prod.snd (congrFun hg ω)
  exact ⟨⟨g, J⟩, ⟨g, J'⟩, ⟨g, J, J', hd, rfl, rfl, rfl, rfl, h.symm.trans (hg ▸ NSImpFinSize.move_permute x3 g), moveOneOffPart.symm⟩,
    e ▸ NSImpFinSize.move_permute hY g, e' ▸ NSImpFinSize.move_permute hY' g⟩

theorem Struct4.Is.loc2 {B : Struct4} {Z : Omega → Γ} (h : B.Is Z) : Loc Z :=
  ((NSImpFinSize.loc_coordsOn B.I).permute B.g).aux405 fun _ _ e => Eq.ge h e

theorem oneEq_coordIdx_coordOf {q : ℕ} (hq : 2 ≤ q) (l : ℕ) : (Struct4.oneEq {coordIdx q l}).Is (coordOf q l) := by
  have lt : ∀ ω : Omega, (ω (coordIdx q l) : ℕ) < q := fun ω => (ω (coordIdx q l)).2.trans_eq (Nat.sub_add_cancel hq)
  refine NSImpFinSize.oneEq_iff_ker_eq.2 (Setoid.ext fun ω ω' => ?_)
  rw [NeZeroImp.ofCoords_iff_mem_eq, Setoid.ker_def, coordOf, coordOf, ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt (lt ω),
    Nat.mod_eq_of_lt (lt ω'), Fin.val_inj]
  simp

theorem isUniform_eq_gt_coordOf2 {q : ℕ} [NeZero q] (hq : 2 ≤ q) {σ : Type} [Fintype σ] [DecidableEq σ] (i : σ ↪ ℕ) :
    IsUniform fun ω α => coordOf q (i α) ω :=
  isUniform_eq_gt_iff.2 ⟨fun _ => NSImpFinSize.isUniform11 (oneEq_coordIdx_coordOf hq _) ((NSImpFinSize.card_impFin_coordIdx_eq hq _).trans (ZMod.card q).symm),
    NSImpFinSize.locAnd2 (fun α => NSImpFinSize.dependsOn_set_coordIdx (oneEq_coordIdx_coordOf hq (i α))) fun _ _ ne =>
      Finset.disjoint_singleton.2 fun e => ne (i.injective (congrArg Prod.snd e))⟩

theorem Struct4.coordOf_eq_and_eq {q : ℕ} [NeZero q] (hq : 2 ≤ q) {σ : Type} [Fintype σ] [DecidableEq σ] {B : Struct4}
    {E : σ → Omega → ZMod q} (hB : B.Is fun ω α => E α ω) (hE : IsUniform fun ω α => E α ω) (i : σ ↪ ℕ) :
    ∃ g : Ren, (∀ α, permute g (coordOf q (i α)) = E α) ∧
      (Struct4.mk g (Finset.univ.image fun α => coordIdx q (i α))).moveOneOffPart = B.moveOneOffPart := by
  have names : (Struct4.oneEq (Finset.univ.image fun α => coordIdx q (i α))).Is fun ω α => coordOf q (i α) ω := by
    refine NSImpFinSize.oneEq_iff_ker_eq.2 (Setoid.ext fun ω ω' => ?_)
    rw [NeZeroImp.ofCoords_iff_mem_eq, Finset.forall_mem_image, Setoid.ker_def, funext_iff]
    refine forall_congr' fun α => ?_
    have := Setoid.ext_iff.1 (NSImpFinSize.oneEq_iff_ker_eq.1 (oneEq_coordIdx_coordOf hq (i α))) ω ω'
    rw [NeZeroImp.ofCoords_iff_mem_eq] at this
    simpa using this
  obtain ⟨g, hg, moveOneOffPart⟩ := NSImpFinSize.permute_eq_and_move hB names hE (isUniform_eq_gt_coordOf2 hq i)
  exact ⟨g, fun α => funext fun ω => congrFun (congrFun hg ω) α, moveOneOffPart⟩

end CoreLib.ModP
