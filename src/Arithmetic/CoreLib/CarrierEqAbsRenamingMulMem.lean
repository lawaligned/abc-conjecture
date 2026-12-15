module

public import Arithmetic.CoreLib.Sample
import Arithmetic.CoreLib.NSImpFinSize.EqInvFunEqSymmLeftInv
import Arithmetic.CoreLib.NSImpFinSize.EqSymmCast

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace CoreLib
set_option warn.classDefReducibility false
universe u

set_option linter.unusedSectionVars false

section Sec49
variable {N : Type} [Alphabet N] [DecidableEq N]

theorem Renaming.mono {g : Equiv.Perm (Sample N)} {I I' : Finset N} (h : Renaming g I) (le : I ⊆ I') :
    Renaming g I' := NeZeroImp.renaming2 h le
theorem Renaming.mul {g h : Equiv.Perm (Sample N)} {I : Finset N} (hg : Renaming g I) (hh : Renaming h I) :
    Renaming (g * h) I :=
  ⟨fun ω => (offPart I).trans (hg.1 (h ω)) (hh.1 ω), fun _ _ e => hg.2 _ _ (hh.2 _ _ e)⟩
theorem Renaming.inv2 {g : Equiv.Perm (Sample N)} {I : Finset N} (hg : Renaming g I) : Renaming g⁻¹ I :=
  NSImpFinSize2.renaming_symm hg
theorem Renaming.one_one (I : Finset N) : Renaming (1 : Equiv.Perm (Sample N)) I :=
  ⟨fun _ => (offPart I).refl' _, fun _ _ h => h⟩
theorem IsRenaming.mul {g h : Equiv.Perm (Sample N)} (hg : IsRenaming g) (hh : IsRenaming h) :
    IsRenaming (g * h) :=
  let ⟨I, hI⟩ := hg
  let ⟨J, tendstoAtTop⟩ := hh
  ⟨I ∪ J, (hI.mono Finset.subset_union_left).mul (tendstoAtTop.mono Finset.subset_union_right)⟩

def carrierEqAbsRenamingMul_mem' (I : Finset N) : Subgroup (Equiv.Perm (Sample N)) where
  carrier := {g | Renaming g I}
  mul_mem' := Renaming.mul
  one_mem' := Renaming.one_one I
  inv_mem' := Renaming.inv2

def RenamingGroup (N : Type) [Alphabet N] [DecidableEq N] : Subgroup (Equiv.Perm (Sample N)) where
  carrier := {g | IsRenaming g}
  mul_mem' := IsRenaming.mul
  one_mem' := ⟨∅, Renaming.one_one ∅⟩
  inv_mem' := fun ⟨I, h⟩ => ⟨I, h.inv2⟩

theorem finite_carrierEq (I : Finset N) : Finite (carrierEqAbsRenamingMul_mem' I) :=
  Finite.of_injective (fun g : carrierEqAbsRenamingMul_mem' I => NSImpFinSize2.extend2TheoremRenaming I g.1) fun g g' e =>
    Subtype.ext (NSImpFinSize2.eq370 g.2 g'.2 e)
theorem RenamingGroup.finite_closure_set_renamingGroup (s : Finset (RenamingGroup N)) : Finite (Subgroup.closure (s : Set (RenamingGroup N))) := by
  choose I hI using fun g : RenamingGroup N => (g.2 : IsRenaming g.1)
  have le : Subgroup.closure (s : Set (RenamingGroup N)) ≤ (carrierEqAbsRenamingMul_mem' (s.sup I)).subgroupOf (RenamingGroup N) :=
    (Subgroup.closure_le _).2 fun g hg => (hI g).mono (Finset.le_sup (f := I) hg)
  have := finite_carrierEq (s.sup I)
  exact Finite.of_injective (fun g : Subgroup.closure (s : Set (RenamingGroup N)) => (⟨g.1.1, le g.2⟩ : carrierEqAbsRenamingMul_mem' (s.sup I)))
    fun g g' e => Subtype.ext (Subtype.ext (congrArg Subtype.val e :))
theorem eq428 (I : Finset N) (e : Equiv.Perm ((n : I) → Fin (Alphabet.size (n : N)))) :
    ∃ g, Renaming g I ∧ ∀ ω (n : I), g ω n = e (fun m => ω m) n :=
  ⟨NSImpFinSize2.eqInvFunEqSymmLeft_inv I e, NSImpFinSize2.renaming_eqInv e, fun ω n => congrFun (NSImpFinSize2.eqInv_eq e ω) n⟩

theorem VarT.move_one_eq (Y : VarT N) : Y.move 1 = Y := rfl
theorem VarT.move_mul (g h : Equiv.Perm (Sample N)) (Y : VarT N) : Y.move (g * h) = (Y.move h).move g := rfl
theorem VarT.move_eq_move2 (g : Equiv.Perm (Sample N)) (Y Y' : VarT N) : (Y ⊓ Y').move g = Y.move g ⊓ Y'.move g := rfl
theorem VarT.move_eq_move3 (g : Equiv.Perm (Sample N)) (Y Y' : VarT N) : (Y ⊔ Y').move g = Y.move g ⊔ Y'.move g :=
  (NeZeroImp.toOrderIsoMoveSymm g).map_sup Y Y'
theorem VarT.move_le_move_iff (g : Equiv.Perm (Sample N)) {Y Y' : VarT N} : Y.move g ≤ Y'.move g ↔ Y ≤ Y' :=
  (NeZeroImp.toOrderIsoMoveSymm g).le_iff_le
theorem Renaming.ofCoords_move_eq_ofCoords_move {g : Equiv.Perm (Sample N)} {I : Finset N} (h : Renaming g I) :
    (ofCoords I).move g = ofCoords I ∧ (offPart I).move g = offPart I :=
  ⟨NeZeroImp.toOrder_ofCoords_eq_ofCoords h h.inv2, NeZeroImp.toOrder_offPart_eq_offPart h.inv2⟩
theorem Renaming.move_eq3 {g : Equiv.Perm (Sample N)} {I I' : Finset N} (h : Renaming g I)
    (hd : Disjoint I I') {Y : VarT N} (hY : Y.Supported I') : Y.move g = Y := by
  ext a b
  exact NSImpFinSize2.iff2 hY (NSImpFinSize2.offPart_le_ofCoords hd (h.inv2.1 a)) (NSImpFinSize2.offPart_le_ofCoords hd (h.inv2.1 b))
theorem Renaming.entropy_move_eq_entropy {g : Equiv.Perm (Sample N)} {I : Finset N} (h : Renaming g I) {Y : VarT N}
    (hY : Y.Supported I) : (Y.move g).Supported I ∧ entropy I (Y.move g) = entropy I Y :=
  ⟨h.ofCoords_move_eq_ofCoords_move.1.ge.trans ((VarT.move_le_move_iff g).2 hY), NSImpFinSize2.entropy_move_eq_entropy h hY⟩
theorem VarPath.move_one_eq (x : VarPath N) : x.move 1 = x := rfl
theorem VarPath.move_mul (g h : Equiv.Perm (Sample N)) (x : VarPath N) : x.move (g * h) = (x.move h).move g := rfl

open Classical in
def filterImpFin {α : Type} (I : Finset N) (f : Sample N → α) (a : α) : ℕ :=
  (Finset.univ.filter fun b : (n : I) → Fin (Alphabet.size (n : N)) => f (extend2 I b) = a).card
theorem permute_eq5 {α : Type} (I : Finset N) (f f' : Sample N → α) (hf : VarT.Supported (Setoid.ker f) I)
    (hf' : VarT.Supported (Setoid.ker f') I) (h : ∀ a, filterImpFin I f a = filterImpFin I f' a) :
    ∃ g, Renaming g I ∧ ∀ ω, f' (g ω) = f ω := by
  classical
  obtain ⟨e, he⟩ := NSImpFinSize2.eq96 (fun b => f (extend2 I b)) (fun b => f' (extend2 I b)) h
  refine ⟨NSImpFinSize2.eqInvFunEqSymmLeft_inv I e, NSImpFinSize2.renaming_eqInv e, fun ω => ?_⟩
  have h₁ : f' (extend2 I (NSImpFinSize2.fn40 I (NSImpFinSize2.eqInvFunEqSymmLeft_inv I e ω))) = f' (NSImpFinSize2.eqInvFunEqSymmLeft_inv I e ω) :=
    hf' (NSImpFinSize2.ofCoords_extend2 _)
  have h₂ : f (extend2 I (NSImpFinSize2.fn40 I ω)) = f ω := hf (NSImpFinSize2.ofCoords_extend2 _)
  rw [← h₁, NSImpFinSize2.eqInv_eq, he, h₂]
theorem renaming_and_eq_and (σ : Equiv.Perm N) (hσ : ∀ n, Alphabet.size (σ n) = Alphabet.size n)
    (S : Finset N) (hS : ∀ n ∉ S, σ n = n) : ∃ g, Renaming g S ∧ (∀ ω n, (g ω (σ n) : ℕ) = ω n) ∧
      ∀ I : Finset N, (ofCoords I).move g = ofCoords (I.image σ) ∧ (offPart I).move g = offPart (I.image σ) :=
  ⟨NSImpFinSize2.eqSymmCast σ hσ, NSImpFinSize2.renaming_eqSymm hσ hS, NSImpFinSize2.eqSymm_eq hσ,
    fun I => ⟨NSImpFinSize2.ofCoords_move_eqSymm_eq hσ I, NSImpFinSize2.offPart_move_eqSymm_eq hσ I⟩⟩
end Sec49

theorem mul_one4 (Z : VarT CoordIdx) {g h : RenamingGroup CoordIdx} (hg : ∀ ω, Z (g.1 ω) ω) (hh : ∀ ω, Z (h.1 ω) ω) (ω) :
    Z ((g * h).1 ω) ω := Z.trans' (hg _) (hh ω)
theorem inv_one2 (Z : VarT CoordIdx) {g : RenamingGroup CoordIdx} (hg : ∀ ω, Z (g.1 ω) ω) (ω) : Z ((g⁻¹).1 ω) ω := by
  simpa using Z.symm' (hg (g.1⁻¹ ω))
def fn26 (Z : VarT CoordIdx) : Subgroup (RenamingGroup CoordIdx) where
  carrier := {g | ∀ ω, Z (g.1 ω) ω}
  mul_mem' := fun hg hh => mul_one4 Z hg hh
  one_mem' := fun _ => Z.refl' _
  inv_mem' := fun hg => inv_one2 Z hg

theorem eq_of_exists_perm (J A : Finset CoordIdx) : ∃ σ : Equiv.Perm CoordIdx, (∀ n, (σ n).1 = n.1) ∧ σ * σ = 1 ∧
    Disjoint (J.image σ) (A ∪ J) ∧ ∀ n, n ∉ J ∪ J.image σ → σ n = n := NSImpFinSize2.eq_of_exists_perm J A

def CoordIdx.eqEq (c : ℕ) (n : CoordIdx) : CoordIdx := (n.1, Nat.pair c n.2)
theorem CoordIdx.eq_and_eq6 {c c' : ℕ} {n n' : CoordIdx} (h : CoordIdx.eqEq c n = CoordIdx.eqEq c' n') : c = c' ∧ n = n' := by
  obtain ⟨hc, h₂⟩ := Nat.pair_eq_pair.1 (congrArg Prod.snd h :)
  exact ⟨hc, Prod.ext (congrArg Prod.fst h :) h₂⟩
def CoordIdx.eq52 (c : ℕ) (ω : Sample CoordIdx) : Sample CoordIdx := fun n => ω (CoordIdx.eqEq c n)
def CoordIdx.kerSampleCoordIdx (c : ℕ) : VarT CoordIdx := Setoid.ker fun (ω : Sample CoordIdx) (n : {n // ∀ m, CoordIdx.eqEq c m ≠ n}) => ω n
def VarPath.fn175 (c : ℕ) (x : VarPath CoordIdx) : VarPath CoordIdx := fun t =>
  if t ≤ 0 then Setoid.comap (CoordIdx.eq52 c) (x t) ⊓ CoordIdx.kerSampleCoordIdx c else Setoid.comap (CoordIdx.eq52 c) (x t)
private theorem comap_offPart_kerSample_eq (c : ℕ) (I : Finset CoordIdx) :
    Setoid.comap (CoordIdx.eq52 c) (offPart I) ⊓ CoordIdx.kerSampleCoordIdx c = offPart (I.image (CoordIdx.eqEq c)) := by
  ext a b
  constructor
  · rintro ⟨h₁, h₂⟩
    refine NeZeroImp.offPart_iff_not_mem_eq.2 fun n hn => ?_
    by_cases copy : ∃ m, CoordIdx.eqEq c m = n
    · obtain ⟨m, rfl⟩ := copy
      exact NeZeroImp.offPart_iff_not_mem_eq.1 h₁ m fun hm => hn (Finset.mem_image_of_mem _ hm)
    · exact congrFun h₂ ⟨n, fun m hm => copy ⟨m, hm⟩⟩
  · intro h
    refine ⟨NeZeroImp.offPart_iff_not_mem_eq.2 fun m hm => NeZeroImp.offPart_iff_not_mem_eq.1 h (CoordIdx.eqEq c m) fun mem => ?_,
      funext fun n => NeZeroImp.offPart_iff_not_mem_eq.1 h n fun mem => ?_⟩
    · obtain ⟨m', hm', e⟩ := Finset.mem_image.1 mem
      exact hm ((CoordIdx.eq_and_eq6 e).2 ▸ hm')
    · obtain ⟨m, -, e⟩ := Finset.mem_image.1 mem
      exact n.2 m e

theorem eq_move_one (c : ℕ) (I : Finset CoordIdx) : ∃ g : RenamingGroup CoordIdx,
    (ofCoords I).move g.1 = ofCoords (I.image (CoordIdx.eqEq c)) ∧ (offPart I).move g.1 = offPart (I.image (CoordIdx.eqEq c)) ∧
      ∀ x : VarPath CoordIdx, x.Tame I → x.fn175 c = x.move g.1 := by
  obtain ⟨σ, S, keep, h6, fix⟩ :=
    NSImpFinSize2.one_eq_one_and_mem_eq_and I (CoordIdx.eqEq c) (fun _ _ _ _ e => (CoordIdx.eq_and_eq6 e).2) fun _ _ => rfl
  obtain ⟨g, hg, eqGt7, eq71⟩ := renaming_and_eq_and σ (fun n => congrArg (· + 2) (keep n)) S fix
  have image : I.image σ = I.image (CoordIdx.eqEq c) := Finset.image_congr h6
  have agree (ω : Sample CoordIdx) : ofCoords I (CoordIdx.eq52 c ω) (g.symm ω) :=
    NeZeroImp.ofCoords_iff_mem_eq.2 fun n hn => Fin.ext <| by
      rw [← eqGt7 (g.symm ω) n, g.apply_symm_apply]
      exact NSImpFinSize2.eq273 ω (h6 n hn).symm
  have comap_eq {Y : VarT CoordIdx} (hY : Y.Supported I) : Setoid.comap (CoordIdx.eq52 c) Y = Y.move g := by
    ext a b
    exact NSImpFinSize2.iff2 hY (agree a) (agree b)
  refine ⟨⟨g, S, hg⟩, image ▸ (eq71 I).1, image ▸ (eq71 I).2, fun x hx => funext fun t => ?_⟩
  change VarPath.fn175 c x t = VarT.move g (x t)
  rcases le_or_gt t 0 with ht | ht
  · rw [VarPath.fn175, ite_eq_left ht, hx.neg t ht, VarT.move_eq_move2, (eq71 I).2, image, ← comap_offPart_kerSample_eq,
      ← comap_eq (Y := x.fn70 I t) le_sup_right, ← inf_assoc]
    rfl
  · rw [VarPath.fn175, ite_eq_right ht.not_ge, comap_eq (hx.pos t ht)]

end CoreLib
