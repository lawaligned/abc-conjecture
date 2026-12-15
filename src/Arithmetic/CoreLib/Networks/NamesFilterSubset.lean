module

public import Arithmetic.CoreLib.Networks.ImpImpFintypeZero
import Arithmetic.CoreLib.Networks.EpsilonZeroEq
import Arithmetic.CoreLib.Networks.Local2Add

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace CoreLib.Networks.NSNamesFilterSubset
open NSAux6

variable {ι ρ κ ρ' κ' : Type} {U : Ultrafilter ι} {I : ι → Finset BitIdx} {E : ι → Finset ℝ}

variable (U I E) in
structure NamesFilterSubset : Prop where
  names : ∀ I₀, ∀ᶠ a in (U : Filter ι), I₀ ⊆ I a
  levels : ∀ E₀ : Finset ℝ, (∀ e ∈ E₀, 0 < e) → ∀ᶠ a in (U : Filter ι), E₀ ⊆ E a
  pos : ∀ a, ∀ e ∈ E a, 0 < e

namespace NamesFilterSubset
variable (ex : NamesFilterSubset U I E)
include ex

theorem field39 {x : VarPath BitIdx} (hx : x.PosPath) : ∀ᶠ a in (U : Filter ι), Local2 (I a) (E a) x := by
  obtain ⟨I₀, hI⟩ := hx.1
  obtain ⟨E₀, hE⟩ := memZero hx.1
  filter_upwards [ex.names I₀, ex.levels E₀ hE.1] with a h₁ h₂
  exact ⟨hx, NeZeroImp.tame hI h₁, hE.mono h₂ (ex.pos a)⟩

theorem valid [DecidableEq ρ] [Finite κ] {s : ImpImp4 BitIdx ρ κ} (hs : s.AndAnd VarPath.PosPath) :
    ∀ᶠ a in (U : Filter ι), s.AndAnd (Local2 (I a) (E a)) :=
  (eventually_all.2 fun i => ex.field39 (hs.1 i)).mono fun _ h => ⟨h, hs.2⟩

theorem rename {g : Equiv.Perm (Sample BitIdx)} (hg : IsRenaming g) : ∀ᶠ a in (U : Filter ι), Renaming g (I a) :=
  hg.elim fun I₀ h => (ex.names I₀).mono fun _ => NeZeroImp.renaming2 h

end NamesFilterSubset

def Struct62 (I : Finset BitIdx) (E : Finset ℝ) (f J : ImpImpImpStructure BitIdx) (ℓ : ℕ) : Prop :=
  MonoPrimeMove I E f J ℓ ∧ FintypeDecidableEqFintype18 I E f ∧ FintypeDecidableEqImpVarPathBitIdx I E f

variable [Fintype ρ] [DecidableEq ρ] [Fintype κ] [Fintype ρ'] [DecidableEq ρ'] [Fintype κ'] {J : ImpImpImpStructure BitIdx} {ℓ : ℕ}

namespace Struct62
variable {I : Finset BitIdx} {E : Finset ℝ} {f : ImpImpImpStructure BitIdx} (h : Struct62 I E f J ℓ) {s : ImpImp4 BitIdx ρ κ}
  (hs : s.AndAnd (Local2 I E))
include h hs

theorem sum_le7 {c : ρ → κ} (hc : ∀ j j', s.v j' (c j) = if j' = j then 1 else 0) : ∑ j, s.β (c j) ≤ f s := by
  have fn164 : Eq8 (ImpImp4.fn264 (fun j => s.x (c j)) fun j => s.β (c j)) s (Equiv.refl ρ) c :=
    ⟨fun j i => (Matrix.one_apply (α := ℤ)).trans (hc i j).symm, fun _ => rfl, fun _ => rfl⟩
  exact (h.2.2 _ _ fun j => hs.1 (c j)).ge.trans (fn164.le h.1.mono (andAnd (fun _ => hs.1 _) _) hs)

theorem aux340 {t : ImpImp4 BitIdx ρ' κ'} (ht : t.AndAnd (Local2 I E)) {c : ℝ} (e : f (t.aux16 s) = f (s.aux16 s) + c) :
    f t = f s + c := by
  have e₁ : f (t.aux16 s) = f t + f s := h.2.1 t s ht hs
  have e₂ : f (s.aux16 s) = f s + f s := h.2.1 s s hs hs
  linarith

end Struct62

def eqGtVariable (U : Ultrafilter ι) (f : ι → ImpImpImpStructure BitIdx) : ImpImpImpStructure BitIdx := fun s => fn139 U fun a => f a s

variable {f : ι → ImpImpImpStructure BitIdx} (h : ∀ᶠ a in (U : Filter ι), Struct62 (I a) (E a) (f a) J ℓ)
include h

theorem tendsto_eq_gt_eqGt {s : ImpImp4 BitIdx ρ κ} (hs : ∀ᶠ a in (U : Filter ι), s.AndAnd (Local2 (I a) (E a))) :
    Tendsto (fun a => f a s) U (𝓝 (eqGtVariable U f s)) := by
  obtain ⟨_, h₀⟩ := hs.exists
  choose c hc using h₀.2
  refine tendsto5 U (C := max |∑ j, s.β (c j)| |J s|) ?_
  filter_upwards [h, hs] with a ha fn94
  exact abs_le_max_abs_abs (ha.sum_le7 fn94 hc) (ha.1.le s fn94)

omit [Fintype ρ'] [DecidableEq ρ'] [Fintype κ'] in
theorem eqGt_eq_eqGt_add {s : ImpImp4 BitIdx ρ κ} {t : ImpImp4 BitIdx ρ' κ'} (hs : ∀ᶠ a in (U : Filter ι), s.AndAnd (Local2 (I a) (E a)))
    {c : ℝ} (e : ∀ᶠ a in (U : Filter ι), f a t = f a s + c) : eqGtVariable U f t = eqGtVariable U f s + c :=
  eq_eq5 (((tendsto_eq_gt_eqGt h hs).add_const c).congr' (e.mono fun _ => Eq.symm))

theorem eqGt_le_eqGt7 {s : ImpImp4 BitIdx ρ κ} {t : ImpImp4 BitIdx ρ' κ'} (hs : ∀ᶠ a in (U : Filter ι), s.AndAnd (Local2 (I a) (E a)))
    (ht : ∀ᶠ a in (U : Filter ι), t.AndAnd (Local2 (I a) (E a))) (e : ∀ᶠ a in (U : Filter ι), f a s ≤ f a t) :
    eqGtVariable U f s ≤ eqGtVariable U f t :=
  le_of_tendsto_of_tendsto (tendsto_eq_gt_eqGt h hs) (tendsto_eq_gt_eqGt h ht) e

variable (ex : NamesFilterSubset U I E)
include ex

theorem struct_posPath_eqGt : Struct52 VarPath.PosPath (eqGtVariable U f) where
  add s s' hs hs' := by
    refine eq_eq5 (((tendsto_eq_gt_eqGt h (ex.valid hs)).add (tendsto_eq_gt_eqGt h (ex.valid hs'))).congr' ?_)
    filter_upwards [h, ex.valid hs, ex.valid hs'] with a ha fn94 hv'
    exact (ha.2.1 s s' fn94 hv').symm
  diag x β hx := by
    refine eq_eq5 (tendsto_const_nhds.congr' ?_)
    filter_upwards [h, ex.valid (andAnd hx β)] with a ha fn94
    exact (ha.2.2 x β fn94.1).symm
  mono s s' p p' q hs hs' e e' fn94 hq := by
    refine eqGt_le_eqGt7 h (ex.valid hs') (ex.valid hs) ?_
    filter_upwards [h, ex.valid hs, ex.valid hs'] with a ha h₁ h₂
    exact ha.1.mono s s' p p' q h₁ h₂ e e' fn94 hq
  fn103 s u s' hs hs' hu := by
    refine eqGt_le_eqGt7 h (ex.valid (aux_andAnd hs hs')) (ex.valid hu) ?_
    filter_upwards [h, ex.valid hs, ex.valid hs', ex.valid hu] with a ha h₁ h₂ h₃
    exact ha.1.fn103 s u s' h₁ h₂ h₃
  move s g hs hg := by
    refine (eqGt_eq_eqGt_add h (ex.valid hs) ?_).trans (add_zero _)
    filter_upwards [h, ex.valid hs, ex.rename hg] with a ha fn94 eq_gt_eq_gt2
    exact ha.aux340 (t := s.eqGtDefDefRescaleImpImp (VarPath.move g)) fn94 ⟨fun i => local2_move (fn94.1 i) eq_gt_eq_gt2, fn94.2⟩
      ((ha.1.move s s g fn94 fn94 eq_gt_eq_gt2).trans (add_zero _).symm)
  context s I₁ I₂ x' hs on hx' field137 hd := by
    refine (eqGt_eq_eqGt_add h (ex.valid hs) ?_).trans (add_zero _)
    filter_upwards [h, ex.valid hs, ex.field39 hx', ex.names I₁, ex.names I₂] with a ha fn94 loc h₁ h₂
    exact ha.aux340 (t := s.eqGtDefDefRescaleImpImp fun x => x.add x') fn94 ⟨fun i => local2_add (fn94.1 i) loc, fn94.2⟩
      ((ha.1.context s s I₁ I₂ x' fn94 fn94 on loc field137 hd h₁ h₂).trans (add_zero _).symm)
  raise s c hs := by
    refine eqGt_eq_eqGt_add h (ex.valid hs) ?_
    filter_upwards [h, ex.valid hs] with a ha fn94
    exact ha.aux340 (t := s.defRescaleByImpImp fun i => s.β i + c) fn94 fn94 (ha.1.raise s s c fn94 fn94)

theorem eqGt_eqEq_one_eq [DecidableEq κ] {s : ImpImp4 BitIdx ρ κ} {i : κ} (hs : s.AndAnd VarPath.PosPath)
    (hi : (s.eqEqEq2 i ℓ 1).AndAnd VarPath.PosPath) : eqGtVariable U f (s.eqEqEq2 i ℓ 1) = eqGtVariable U f s := by
  refine (eqGt_eq_eqGt_add h (ex.valid hs) ?_).trans (add_zero _)
  filter_upwards [h, ex.valid hs, ex.valid hi] with a ha h₁ h₂
  exact (ha.1.prime s i h₁ h₂).trans (add_zero _).symm

theorem eqGt_le4 {s : ImpImp4 BitIdx ρ κ} (hs : s.AndAnd VarPath.PosPath) : eqGtVariable U f s ≤ J s := by
  refine le_of_tendsto (tendsto_eq_gt_eqGt h (ex.valid hs)) ?_
  filter_upwards [h, ex.valid hs] with a ha fn94
  exact ha.1.le s fn94

omit h in
theorem struct_posPath_eq_gt {P : ι → Finset ℕ} (fn268 : ∀ ℓ : ℕ, ℓ.Prime → ∀ᶠ a in (U : Filter ι), ℓ ∈ P a)
    {Δ : ι → ℕ → ImpImpImpStructure BitIdx} (eq9 : ∀ a, ∀ ℓ ∈ P a, Struct62 (I a) (E a) (Δ a ℓ) J ℓ)
    (star : ∀ a, FintypeDecidableEqFintype15 (I a) (E a) J (P a) (Δ a)) :
    Struct16 VarPath.PosPath J fun ℓ => eqGtVariable U fun a => Δ a ℓ :=
  have h : ∀ {ℓ : ℕ}, ℓ.Prime → ∀ᶠ a in (U : Filter ι), Struct62 (I a) (E a) (Δ a ℓ) J ℓ :=
    fun hℓ => (fn268 _ hℓ).mono fun a => eq9 a _
  { field133 := fun _ hℓ => struct_posPath_eqGt (h hℓ) ex
    prime := fun _ hℓ _ _ _ _ _ _ _ _ hs hi => eqGt_eqEq_one_eq (h hℓ) ex hs hi
    le := fun _ hℓ _ _ _ _ _ _ hs => eqGt_le4 (h hℓ) ex hs
    star := fun s hs P₀ hP ε hε => by
      have lim : Tendsto (fun a => ∑ ℓ ∈ P₀, Real.log ℓ * (J s - Δ a ℓ s)) U
          (𝓝 (∑ ℓ ∈ P₀, Real.log ℓ * (J s - eqGtVariable U (fun a => Δ a ℓ) s))) :=
        tendsto_finsetSum _ fun ℓ hℓ => ((tendsto_eq_gt_eqGt (h (hP ℓ hℓ)) (ex.valid hs)).const_sub _).const_mul _
      have sub : ∀ᶠ a in (U : Filter ι), ∀ ℓ ∈ P₀, ℓ ∈ P a :=
        (eventually_all_finset P₀).2 fun ℓ hℓ => fn268 ℓ (hP ℓ hℓ)
      obtain ⟨a, imp2, fn94, hsub⟩ :=
        ((lim.eventually (lt_mem_nhds (sub_lt_self _ (half_pos hε)))).and ((ex.valid hs).and sub)).exists
      obtain ⟨sh, w, share, impImp, fn224⟩ := star a s fn94 (ε / 2) (half_pos hε)
      have more : ∑ ℓ ∈ P₀, Real.log ℓ * (J s - Δ a ℓ s) ≤ ∑ ℓ ∈ P a, Real.log ℓ * (J s - Δ a ℓ s) :=
        sum_le_sum_of_subset_of_nonneg hsub fun ℓ hℓ _ =>
          mul_nonneg (Real.log_natCast_nonneg ℓ) (sub_nonneg.2 ((eq9 a ℓ hℓ).1.le s fn94))
      exact ⟨sh, w, share, impImp, by linarith⟩ }

end CoreLib.Networks.NSNamesFilterSubset
