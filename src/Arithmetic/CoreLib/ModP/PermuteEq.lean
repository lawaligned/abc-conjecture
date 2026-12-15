module

public import Arithmetic.CoreLib.ModP.IsUniformPairedIffIsUniform
import Arithmetic.CoreLib.NeZeroImp.ToOrderIsoMoveSymm

@[expose] public section

open MeasureTheory
open scoped BigOperators
noncomputable section
namespace CoreLib.ModP
variable {Γ Δ Θ : Type}

theorem conj {Z Z' : Omega → Γ} {I : Finset CoordIdx} (h : DependsOn Z (I : Set CoordIdx)) (h' : DependsOn Z' (I : Set CoordIdx))
    (hl : EqGt Z Z') : ∃ g : Ren, Renaming g.1 I ∧ permute g Z = Z' := by
  obtain ⟨g, hg, e⟩ := permute_eq5 I Z Z' (dependsOn_set_coordIdx_iff.1 h) (dependsOn_set_coordIdx_iff.1 h') fun a => by
    have l := hl a
    rw [prOf_eq_prOf3 (NSImpFinSize.dependsOn h (NSImpFinSize.factorsThru Z (· = a))),
      prOf_eq_prOf3 (NSImpFinSize.dependsOn h' (NSImpFinSize.factorsThru Z' (· = a))), prOfImpFinSize, prOfImpFinSize, ImpAbbrevAbbrevAux.prOf, ImpAbbrevAbbrevAux.prOf,
      div_left_inj' (Nat.cast_ne_zero.2 Fintype.card_ne_zero), Nat.cast_inj] at l
    unfold filterImpFin
    convert l
  exact ⟨⟨g, I, hg⟩, hg, funext fun ω => by simpa using (e (g.symm ω)).symm⟩

theorem conj' {Z Z' : Omega → Γ} (h : Loc Z) (h' : Loc Z') (hl : EqGt Z Z') : ∃ g : Ren, permute g Z = Z' :=
  let ⟨_, hI, hI'⟩ := NSImpFinSize.dependsOn_set_coordIdx_and h h'
  (conj hI hI' hl).imp fun _ => And.right

namespace NSImpFinSize
theorem permute_eq_and_permute_eq {Z Y : Omega → Γ} {Z' Y' : Omega → Δ} (h : Loc (paired Z Z')) (h' : Loc (paired Y Y'))
    (hl : EqGt (paired Z Z') (paired Y Y')) : ∃ g : Ren, permute g Z = Y ∧ permute g Z' = Y' :=
  (conj' h h' hl).imp fun _ e =>
    ⟨funext fun ω => congrArg Prod.fst (congrFun e ω), funext fun ω => congrArg Prod.snd (congrFun e ω)⟩

open Classical in
theorem prOf_eq_gt_ne_eq_prOf_eq {X : Type} [Fintype X] (f f' : X → Γ) : ∃ (e : Equiv.Perm X) (A : Set Γ),
    ImpAbbrevAbbrevAux.prOf (fun x => f x ≠ f' (e x)) = ImpAbbrevAbbrevAux.prOf (fun x => f x ∈ A) - ImpAbbrevAbbrevAux.prOf fun x => f' x ∈ A := by
  let D : Equiv.Perm X → Finset X := fun e => Finset.univ.filter fun x => f x ≠ f' (e x)
  have mem : ∀ e x, x ∈ D e ↔ f x ≠ f' (e x) := fun e x => by simp [D]
  obtain ⟨e, he⟩ := Finite.exists_min fun e => (D e).card
  have key : ∀ x ∈ D e, ∀ y ∈ D e, f' (e x) ≠ f y := fun x hx y hy eq => by
    refine (he (e * Equiv.swap x y)).not_gt (Finset.card_lt_card ⟨fun z hz => ?_, fun sub => ?_⟩)
    · by_cases hzx : z = x
      · exact hzx ▸ hx
      by_cases hzy : z = y
      · exact hzy ▸ hy
      rwa [mem, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hzx hzy, ← mem] at hz
    · have := sub hy
      rw [mem, Equiv.Perm.mul_apply, Equiv.swap_apply_right] at this
      exact this eq.symm
  refine ⟨e, f '' D e, ?_⟩
  have split : (Finset.univ.filter fun x => f x ∈ f '' D e) =
      D e ∪ Finset.univ.filter fun x => f' (e x) ∈ f '' D e := by
    ext x
    simp only [Finset.mem_union, Finset.mem_filter_univ]
    by_cases hx : x ∈ D e
    · exact iff_of_true ⟨x, hx, rfl⟩ (Or.inl hx)
    · rw [or_iff_right hx, not_not.1 ((mem e x).not.1 hx)]
  have field101 : Disjoint (D e) (Finset.univ.filter fun x => f' (e x) ∈ f '' D e) :=
    Finset.disjoint_left.2 fun x hx hx' =>
      let ⟨y, hy, eq⟩ := (Finset.mem_filter.1 hx').2
      key x hx y hy eq.symm
  rw [← prOf_eq_gt_eq5 e fun x => f' x ∈ f '' D e, eq_sub_iff_add_eq]
  unfold ImpAbbrevAbbrevAux.prOf
  rw [← add_div, ← Nat.cast_add]
  congr 2
  convert (Finset.card_union_of_disjoint field101).symm.trans (congrArg Finset.card split.symm)
end NSImpFinSize

theorem renaming_one_and_prOf {Z Z' : Omega → Γ} {I : Finset CoordIdx} (h : DependsOn Z (I : Set CoordIdx))
    (h' : DependsOn Z' (I : Set CoordIdx)) {ε : ℝ}
    (hl : ∀ A : Set Γ, prOf (fun ω => Z ω ∈ A) - prOf (fun ω => Z' ω ∈ A) ≤ ε) :
    ∃ g : Ren, Renaming g.1 I ∧ prOf (fun ω => permute g Z ω ≠ Z' ω) ≤ ε := by
  obtain ⟨e, A, he⟩ := NSImpFinSize.prOf_eq_gt_ne_eq_prOf_eq (fun x => Z (extend2 I x)) fun x => Z' (extend2 I x)
  obtain ⟨g, hg, act⟩ := eq428 I e
  let g' : Ren := ⟨g, I, hg⟩
  have dep : DependsOn (fun ω => Z ω ≠ Z' (g ω)) (I : Set CoordIdx) := fun ω ω' eq =>
    congrArg₂ (· ≠ ·) (h eq) (h' (NeZeroImp.ofCoords_iff_mem_eq.1 (hg.2 _ _ (NeZeroImp.ofCoords_iff_mem_eq.2 eq))))
  have move : (fun ω => permute g' Z ω ≠ Z' ω) = permute g' fun ω => Z ω ≠ Z' (g ω) := funext fun ω => by simp [g']
  refine ⟨g', hg, le_trans (le_of_eq ?_) (hl A)⟩
  rw [move, prOf_permute_eq_prOf g' ⟨I, dep⟩, prOf_eq_prOf3 dep, prOf_eq_prOf3 (NSImpFinSize.dependsOn h (NSImpFinSize.factorsThru Z (· ∈ A))),
    prOf_eq_prOf3 (NSImpFinSize.dependsOn h' (NSImpFinSize.factorsThru Z' (· ∈ A))), prOfImpFinSize, prOfImpFinSize, prOfImpFinSize, ← he]
  refine congrArg ImpAbbrevAbbrevAux.prOf (funext fun x => ?_)
  have : coordsOn I (g (extend2 I x)) = e x := (funext (act _)).trans (congrArg e (NSImpFinSize.coordsOn_extend2_eq I x))
  rw [← NSImpFinSize.extend2_coordsOn_eq h' (g _), this]

theorem eq_and_eq13 [Fintype Γ] {E : Omega → Γ} {Z : Omega → Δ} (hE : IsUniform E) (h : Indep E Z) (e : Δ → Γ ≃ Γ) :
    ∃ g : Ren, permute g E = (fun ω => e (Z ω) (E ω)) ∧ permute g Z = Z :=
  let ⟨hu, hi⟩ := h.eq_gt hE e
  NSImpFinSize.permute_eq_and_permute_eq (h.1.paired h.2.1) (hi.1.paired hi.2.1) (NSImpFinSize.eqGt_paired h hi (NSImpFinSize.eqGt32 hE hu) fun _ => rfl)

theorem Renaming.permute_eq4 {g : Ren} {I J : Finset CoordIdx} (h : Renaming g.1 I) (hd : Disjoint I J) {Z : Omega → Γ}
    (eqGt5 : DependsOn Z (J : Set CoordIdx)) : permute g Z = Z :=
  funext fun ω => eqGt5 fun n hn => NeZeroImp.offPart_iff_not_mem_eq.1 (h.inv2.1 ω) n (Finset.disjoint_right.1 hd hn)

namespace NSImpFinSize
theorem eqOne_symm_eq_oneDef (τ : ℕ → Equiv.Perm ℕ) (ω : Omega) (n : CoordIdx) : (eqOneSymm τ).symm ω n = ω (oneDefEqOne τ n) := rfl

theorem eqOne_symm_eq_eqOne {τ : ℕ → Equiv.Perm ℕ} (inv : ∀ n, oneDefEqOne τ (oneDefEqOne τ n) = n) : (eqOneSymm τ).symm = eqOneSymm τ := by
  have : ∀ k m, (τ k).symm m = τ k m := fun k m =>
    (τ k).symm_apply_eq.2 (congrArg Prod.snd (inv (k, m))).symm
  exact Equiv.ext fun ω => funext fun n =>
    congrArg (fun m : ℕ => (show Fin (n.1 + 2) from ω (n.1, m))) (this n.1 n.2).symm

theorem renaming_eqOne {τ : ℕ → Equiv.Perm ℕ} (inv : ∀ n, oneDefEqOne τ (oneDefEqOne τ n) = n) {S : Finset CoordIdx}
    (fix : ∀ n ∉ S, oneDefEqOne τ n = n) : Renaming (eqOneSymm τ) S := by
  rw [← eqOne_symm_eq_eqOne inv]
  refine ⟨fun ω => NeZeroImp.offPart_iff_not_mem_eq.2 fun n hn => ?_, fun ω ω' e => NeZeroImp.ofCoords_iff_mem_eq.2 fun n hn => ?_⟩
  · exact congrArg (fun m : ℕ => (show Fin (n.1 + 2) from ω (n.1, m))) (congrArg Prod.snd (fix n hn))
  · refine NeZeroImp.ofCoords_iff_mem_eq.1 e (oneDefEqOne τ n) (by_contra fun hn' => hn' ?_)
    rwa [← fix _ hn', inv]
end NSImpFinSize

theorem ExistsImpPerm.renaming {g : Ren} {I I' : Finset CoordIdx} (h : ExistsImpPerm g I I') : Renaming g.1 (I ∪ I') ∧ g * g = 1 := by
  obtain ⟨τ, hg, inv, -, fix⟩ := h
  refine ⟨hg ▸ NSImpFinSize.renaming_eqOne inv fun n hn => ?_, Subtype.ext (Equiv.ext fun ω => ?_)⟩
  · rw [Finset.mem_union, not_or] at hn
    exact fix n hn.1 hn.2
  · change g.1 (g.1 ω) = ω
    rw [hg]
    nth_rw 1 [← NSImpFinSize.eqOne_symm_eq_eqOne inv]
    exact (eqOneSymm τ).symm_apply_apply ω

theorem disjoint_union_and_existsImp (I J : Finset CoordIdx) : ∃ (g : Ren) (I' : Finset CoordIdx), Disjoint I' (I ∪ J) ∧ ExistsImpPerm g I I' := by
  obtain ⟨σ, size, sq, field101, fix⟩ := eq_of_exists_perm I J
  have inv : ∀ n, σ (σ n) = n := fun n => congrArg (fun p : Equiv.Perm CoordIdx => p n) sq
  have pair : ∀ n : CoordIdx, ((n.1, (σ n).2) : CoordIdx) = σ n := fun n => Prod.ext (size n).symm rfl
  let τ : ℕ → Equiv.Perm ℕ := fun k => Function.Involutive.toPerm (fun m => (σ (k, m)).2) fun m =>
    (congrArg (fun n => (σ n).2) (pair (k, m))).trans (congrArg Prod.snd (inv (k, m)))
  have hτ : oneDefEqOne τ = σ := funext pair
  have inv' : ∀ n, oneDefEqOne τ (oneDefEqOne τ n) = n := hτ ▸ inv
  refine ⟨⟨eqOneSymm τ, _, NSImpFinSize.renaming_eqOne inv' (hτ ▸ fix)⟩, I.image σ, Finset.union_comm J I ▸ field101,
    τ, rfl, inv', by rw [hτ], fun n hn hn' => ?_⟩
  rw [hτ]
  exact fix n fun h => (Finset.mem_union.1 h).elim hn hn'

theorem ExistsImpPerm.dependsOn_permute_union_finset {g : Ren} {I I' J : Finset CoordIdx} (h : ExistsImpPerm g I I') (tendstoAtTop : Disjoint J (I ∪ I')) {Z : Omega → Γ}
    (eqGt5 : DependsOn Z ((J ∪ I : Finset CoordIdx) : Set CoordIdx)) :
    DependsOn (permute g Z) ((J ∪ I' : Finset CoordIdx) : Set CoordIdx) := by
  obtain ⟨τ, hg, -, image, fix⟩ := h
  intro ω ω' e
  refine eqGt5 fun n hn => ?_
  rw [hg, NSImpFinSize.eqOne_symm_eq_oneDef, NSImpFinSize.eqOne_symm_eq_oneDef]
  refine e (oneDefEqOne τ n) (Finset.mem_union.2 ((Finset.mem_union.1 hn).imp (fun hn => ?_) fun hn => ?_))
  · have := Finset.disjoint_left.1 tendstoAtTop hn
    rw [Finset.mem_union, not_or] at this
    rwa [fix n this.1 this.2]
  · exact image ▸ Finset.mem_image_of_mem _ hn

namespace NSImpFinSize
theorem disjoint_and_dependsOn_permute {Z : Omega → Γ} (h : Loc Z) (J : Finset CoordIdx) :
    ∃ (g : Ren) (I' : Finset CoordIdx), Disjoint J I' ∧ DependsOn (permute g Z) (I' : Set CoordIdx) := by
  obtain ⟨I, hI⟩ := h
  obtain ⟨g, I', hd, hg⟩ := disjoint_union_and_existsImp I J
  refine ⟨g, I', (hd.mono_right Finset.subset_union_right).symm, ?_⟩
  simpa using hg.dependsOn_permute_union_finset (J := ∅) (Finset.disjoint_empty_left _) (Z := Z) (by simpa using hI)
end NSImpFinSize

theorem LocAndPrOf.and_permute {σ : Type} [Fintype σ] {Γ : σ → Type} {Z : ∀ α, Omega → Γ α} (h : LocAndPrOf Z) :
    ∃ (g : Ren) (I : σ → Finset CoordIdx), Pairwise (fun α β => Disjoint (I α) (I β)) ∧
      ∀ α, DependsOn (permute g (Z α)) (I α : Set CoordIdx) := by
  obtain ⟨I, hI⟩ := Loc.piProd h.1
  let c : σ → ℕ := fun α => Fintype.equivFin σ α
  have inj : Function.Injective c := Fin.val_injective.comp (Fintype.equivFin σ).injective
  choose k ofCoords _ _ using fun α => eq_move_one (c α) I
  have field101 : Pairwise fun α β => Disjoint (I.image (CoordIdx.eqEq (c α))) (I.image (CoordIdx.eqEq (c β))) := fun α β ne =>
    Finset.disjoint_left.2 fun n hn hn' => by
      obtain ⟨m, -, rfl⟩ := Finset.mem_image.1 hn
      obtain ⟨m', -, e⟩ := Finset.mem_image.1 hn'
      exact ne (inj (CoordIdx.eq_and_eq6 e).1).symm
  have dep : ∀ α, DependsOn (permute (k α) (Z α)) (I.image (CoordIdx.eqEq (c α)) : Finset CoordIdx) := fun α => by
    rw [dependsOn_set_coordIdx_iff, VarT.Supported, ← ofCoords α, ker_permute_eq_move, VarT.move_le_move_iff]
    exact dependsOn_set_coordIdx_iff.1 fun _ _ e => congrFun (hI e) α
  have ind := NSImpFinSize.locAnd2 dep field101
  obtain ⟨g, hg⟩ := conj' (Loc.piProd h.1) (Loc.piProd ind.1) fun a => by
    simp only [funext_iff]
    rw [h.2, ind.2]
    exact Finset.prod_congr rfl fun α _ => (NSImpFinSize.eqGt_permute (h.1 α) (k α) (a α)).symm
  refine ⟨g, _, field101, fun α => ?_⟩
  have : permute g (Z α) = permute (k α) (Z α) := funext fun ω => congrFun (congrFun hg ω) α
  exact this ▸ dep α

end CoreLib.ModP
