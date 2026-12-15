module

public import Arithmetic.CoreLib.ModP.GLfin

@[expose] public section

open Filter
namespace CoreLib.ModP.NSStruct9

section Plane2
variable {k V X : Type*} [Field k] [AddCommGroup V] [Module k V] {P : Submodule k V} {B : V → V → X}
  (symm : ∀ u v, B u v = B v u) (scale : ∀ (c : k) u v, c ≠ 0 → B (c • u) v = B u v)
  (eq_gt : ∀ u ∈ P, ∀ v ∈ P, LinearIndependent k ![u, v] → B (u + v) v = B u v)
include symm scale eq_gt

theorem smul_add_smul_eq {u v : V} (hu : u ∈ P) (fn94 : v ∈ P) (h : LinearIndependent k ![u, v]) {a : k} (ha : a ≠ 0)
    (b : k) : B (a • u + b • v) v = B u v := by
  obtain rfl | hb := eq_or_ne b 0
  · rw [zero_smul, add_zero, scale a u v ha]
  have h' : LinearIndependent k ![a • u, b • v] := (LinearIndependent.pair_smul_smul_iff ha.isUnit hb.isUnit).2 h
  have := eq_gt _ (P.smul_mem a hu) _ (P.smul_mem b fn94) h'
  rwa [symm _ (b • v), scale b v _ hb, symm _ (b • v), scale b v _ hb, symm v, symm v, scale a u v ha] at this

theorem smul_add_smul_add {u v : V} (hu : u ∈ P) (fn94 : v ∈ P) (h : LinearIndependent k ![u, v]) {a b c d : k}
    (ha : a ≠ 0) (det : a * d ≠ b * c) : B (a • u + b • v) (c • u + d • v) = B u v := by
  have h' : LinearIndependent k ![v, a • u + b • v] := by
    have := LinearIndependent.pair_add_smul_add_smul_iff (a := 0) (b := 1) (c := a) (d := b) |>.2
      ⟨h, by simpa using ha.symm⟩
    simpa using this
  have e : c • u + d • v = ((a * d - b * c) / a) • v + (c / a) • (a • u + b • v) := by
    match_scalars <;> (field_simp; try ring)
  rw [← smul_add_smul_eq symm scale eq_gt hu fn94 h ha b, symm _ v, symm, e]
  exact smul_add_smul_eq symm scale eq_gt fn94 (P.add_mem (P.smul_mem a hu) (P.smul_mem b fn94)) h'
    (div_ne_zero (sub_ne_zero.2 det) ha) _

theorem eq93 {u v u' v' : V} (hu : u ∈ P) (fn94 : v ∈ P) (h : LinearIndependent k ![u, v])
    (hs : Submodule.span k {u, v} = Submodule.span k {u', v'}) : B u v = B u' v' := by
  obtain ⟨a, b, rfl⟩ := Submodule.mem_span_pair.1 (hs.ge (Submodule.subset_span (Set.mem_insert u' _)))
  obtain ⟨c, d, rfl⟩ := Submodule.mem_span_pair.1 (hs.ge (Submodule.subset_span (Set.mem_insert_of_mem _ rfl)))
  obtain ⟨a', b', e₁⟩ := Submodule.mem_span_pair.1 (hs.le (Submodule.subset_span (Set.mem_insert u _)))
  obtain ⟨c', d', e₂⟩ := Submodule.mem_span_pair.1 (hs.le (Submodule.subset_span (Set.mem_insert_of_mem _ rfl)))
  obtain ⟨h₁, h₂⟩ := h.eq_of_pair (s := a' * a + b' * c) (t := a' * b + b' * d) (s' := 1) (t' := 0)
    (by rw [one_smul, zero_smul, add_zero]; refine Eq.trans ?_ e₁; module)
  obtain ⟨h₃, h₄⟩ := h.eq_of_pair (s := c' * a + d' * c) (t := c' * b + d' * d) (s' := 0) (t' := 1)
    (by rw [one_smul, zero_smul, zero_add]; refine Eq.trans ?_ e₂; module)
  have det : a * d ≠ b * c := fun e => one_ne_zero (α := k) (by
    linear_combination (a' * d' - b' * c') * e - (c' * b + d' * d) * h₁ - h₄ + (c' * a + d' * c) * h₂)
  obtain rfl | ha := eq_or_ne a 0
  · have hb : b ≠ 0 := fun e => det (by simp [e])
    rw [add_comm _ (b • v), add_comm _ (d • v), symm u v,
      smul_add_smul_add symm scale eq_gt fn94 hu (LinearIndependent.pair_symm_iff.1 h) hb det.symm]
  · rw [smul_add_smul_add symm scale eq_gt hu fn94 h ha det]
end Plane2

variable {p : ℕ} [Fact p.Prime] {u v : Vec p} {φ ψ : Covec p}

structure Struct60 (u v : Vec p) (φ ψ : Covec p) : Prop where
  field160 : IsFinCovec p φ
  field158 : IsFinCovec p ψ
  neZero4 : φ u ≠ 0
  neZero3 : ψ v ≠ 0
  eq₁ : φ v = 0
  eq₂ : ψ u = 0

theorem Struct60.symm (h : Struct60 u v φ ψ) : Struct60 v u ψ φ := ⟨h.field158, h.field160, h.neZero3, h.neZero4, h.eq₂, h.eq₁⟩

theorem struct_coordFn {i j : ℕ} (h : i ≠ j) : Struct60 (e p i) (e p j) (coordFn p i) (coordFn p j) :=
  ⟨isFinCovec_coordFn i, isFinCovec_coordFn j, by simp, by simp, by simp [h], by simp [h.symm]⟩

theorem struct_absInfty {s t : OnePoint (ZMod p)} (h : s ≠ t) : Struct60 (absInftyEqGtOne s) (absInftyEqGtOne t) (absInftyEqGtCoordFn t) (absInftyEqGtCoordFn s) :=
  ⟨isFinCovec_absInfty t, isFinCovec_absInfty s, mt absInfty_eq_zero_iff_eq.1 h.symm, mt absInfty_eq_zero_iff_eq.1 h, absInfty_eq_zero_iff_eq.2 rfl,
    absInfty_eq_zero_iff_eq.2 rfl⟩

theorem span_eq_span_add {k V : Type*} [Field k] [AddCommGroup V] [Module k V] (x y : V) (c : k) :
    Submodule.span k {x, y} = Submodule.span k {x + c • y, y} := by
  refine le_antisymm (Submodule.span_le.2 ?_) (Submodule.span_le.2 ?_) <;>
    rintro _ (rfl | rfl) <;> refine Submodule.mem_span_pair.2 ?_
  exacts [⟨1, -c, by module⟩, ⟨0, 1, by module⟩, ⟨1, c, by module⟩, ⟨0, 1, by module⟩]

theorem span_zMod_zero_one_eq_span_zMod (c : ZMod p) :
    Submodule.span (ZMod p) {e p 0, e p 1} = Submodule.span (ZMod p) {absInftyEqGtOne c, absInftyEqGtOne OnePoint.infty} :=
  span_eq_span_add _ _ c

theorem span_zMod_coordFn_zero (c : ZMod p) :
    Submodule.span (ZMod p) {coordFn p 0, coordFn p 1} = Submodule.span (ZMod p) {absInftyEqGtCoordFn OnePoint.infty, absInftyEqGtCoordFn c} := by
  have e : absInftyEqGtCoordFn c = -(coordFn p 1 + -c • coordFn p 0) := by
    change c • coordFn p 0 - coordFn p 1 = _
    module
  rw [Set.pair_comm, span_eq_span_add _ _ (-c), Set.pair_comm, e, Submodule.span_insert, Submodule.span_insert,
    ← Set.neg_singleton, Submodule.span_neg]
  rfl

theorem Struct60.one_zero_eq_and2 (h : Struct60 u v φ ψ) (h₁ : φ u = 1) (h₂ : ψ v = 1) : ∃ g : GLfin p, g.1 (e p 0) = u ∧
    g.1 (e p 1) = v ∧ aux49 g (coordFn p 0) = φ ∧ aux49 g (coordFn p 1) = ψ := by
  obtain ⟨g, hg⟩ := GLfin.eq339 ![u, v] ![φ, ψ] (Fin.forall_fin_two.2 ⟨h.field160, h.field158⟩)
    (by simp [Fin.forall_fin_two, h₁, h₂, h.eq₁, h.eq₂])
  exact ⟨g, (hg 0).1, (hg 1).1, (hg 0).2, (hg 1).2⟩

theorem struct_and_eq_one_and_eq_one (h : LinearIndependent (ZMod p) ![u, v]) : ∃ φ ψ, Struct60 u v φ ψ ∧ φ u = 1 ∧ ψ v = 1 := by
  obtain ⟨φ, fin, dual⟩ := covec_isFinCovec_and_eq _ h
  have h₁ : φ 0 u = 1 := dual 0 0
  have h₂ : φ 1 v = 1 := dual 1 1
  exact ⟨φ 0, φ 1, ⟨fin 0, fin 1, h₁ ▸ one_ne_zero, h₂ ▸ one_ne_zero, dual 0 1, dual 1 0⟩, h₁, h₂⟩

theorem struct_and_eq_one (hφ : IsFinCovec p φ) (hψ : IsFinCovec p ψ) (h : LinearIndependent (ZMod p) ![φ, ψ]) :
    ∃ u v, Struct60 u v φ ψ ∧ φ u = 1 ∧ ψ v = 1 := by
  obtain ⟨v, dual⟩ := vec_eq_one_zero _ h
  have h₁ : φ (v 0) = 1 := dual 0 0
  have h₂ : ψ (v 1) = 1 := dual 1 1
  exact ⟨v 0, v 1, ⟨hφ, hψ, h₁ ▸ one_ne_zero, h₂ ▸ one_ne_zero, dual 0 1, dual 1 0⟩, h₁, h₂⟩

theorem linearIndependent4 {k V : Type*} [Field k] [AddCommGroup V] [Module k V] (l : V →ₗ[k] k) {x y : V}
    (hx : l x ≠ 0) (hy : y ≠ 0) (h : l y = 0) : LinearIndependent k ![x, y] := by
  refine LinearIndependent.pair_iff.2 fun s t e => ?_
  have hs : s = 0 := by simpa [h, hx] using congrArg l e
  exact ⟨hs, by simpa [hs, hy] using e⟩

theorem Struct60.aux451 (h : Struct60 u v φ ψ) : LinearIndependent (ZMod p) ![u, v] :=
  linearIndependent4 φ h.neZero4 (fun e => h.neZero3 (by simp [e])) h.eq₁

theorem Struct60.indep' (h : Struct60 u v φ ψ) : LinearIndependent (ZMod p) ![φ, ψ] :=
  linearIndependent4 (LinearMap.applyₗ u) h.neZero4 h.field158.1 h.eq₂

theorem struct36 (hφ : IsFinCovec p φ) (hu : φ u ≠ 0) (fn94 : v ≠ 0) (h : φ v = 0) : ∃ ψ, Struct60 u v φ ψ := by
  obtain ⟨_, ψ, fr, -⟩ := struct_and_eq_one_and_eq_one (linearIndependent4 φ hu fn94 h)
  exact ⟨ψ, hφ, fr.field158, hu, fr.neZero3, h, fr.eq₂⟩

theorem struct28 (hφ : IsFinCovec p φ) (hu : φ u ≠ 0) (hψ : IsFinCovec p ψ) (h : ψ u = 0) :
    ∃ v, Struct60 u v φ ψ := by
  obtain ⟨_, v, fr, -⟩ := struct_and_eq_one hφ hψ (linearIndependent4 (LinearMap.applyₗ u) hu hψ.1 h)
  exact ⟨v, hφ, hψ, hu, fr.neZero3, fr.eq₁, h⟩

theorem struct20 (hφ : IsFinCovec p φ) (hu : φ u ≠ 0) : ∃ v ψ, Struct60 u v φ ψ := by
  obtain ⟨n, hn⟩ := hφ.2.exists
  exact ⟨e p n, struct36 hφ hu (ne_zero12 n) hn⟩

theorem ne_zero15 (hφ : IsFinCovec p φ) : ∃ u, φ u ≠ 0 := DFunLike.ne_iff.1 hφ.1

theorem struct29 (hu : u ≠ 0) : ∃ v φ ψ, Struct60 u v φ ψ := by
  obtain ⟨n, hn⟩ := DFunLike.ne_iff.1 hu
  obtain ⟨v, ψ, h⟩ := struct20 (u := u) (isFinCovec_coordFn n) hn
  exact ⟨v, _, ψ, h⟩

theorem struct49 (hφ : IsFinCovec p φ) : ∃ u v ψ, Struct60 u v φ ψ :=
  (ne_zero15 hφ).imp fun _ hu => struct20 hφ hu

theorem struct22 (hφ : IsFinCovec p φ) (fn94 : v ≠ 0) (h : φ v = 0) : ∃ u ψ, Struct60 u v φ ψ :=
  (ne_zero15 hφ).imp fun _ hu => struct36 hφ hu fn94 h

def carrierEqAbsAtTopEq (p : ℕ) [Fact p.Prime] : Submodule (ZMod p) (Covec p) where
  carrier := {φ | ∀ᶠ n in atTop, φ (e p n) = 0}
  add_mem' hφ hψ := (hφ.and hψ).mono fun n h => by rw [LinearMap.add_apply, h.1, h.2, add_zero]
  zero_mem' := .of_forall fun _ => rfl
  smul_mem' c _ hφ := hφ.mono fun n h => by rw [LinearMap.smul_apply, h, smul_zero]

theorem zero_eq7 {χ : Covec p} (hχ : χ = 0 ∨ IsFinCovec p χ) (hψ : IsFinCovec p ψ) (h : ψ v ≠ 0) :
    ∃ N, ∀ n ≥ N, χ (e p n) = 0 ∧ ∃ ψ', IsFinCovec p ψ' ∧ ψ' v ≠ 0 ∧ ψ' (e p n) ≠ 0 := by
  have h₁ : ∀ᶠ n in atTop, χ (e p n) = 0 := hχ.elim (fun e => e ▸ .of_forall fun _ => rfl) And.right
  have h₂ : ∀ᶠ n in atTop, v n = 0 := by
    simpa only [Nat.cofinite_eq_atTop, Finsupp.mem_support_iff, not_not, Finset.mem_coe] using
      v.support.finite_toSet.eventually_cofinite_notMem
  refine eventually_atTop.1 ?_
  filter_upwards [h₁, h₂, hψ.2] with n hn fn94 h6
  have ne : (ψ + coordFn p n) v ≠ 0 := by rwa [LinearMap.add_apply, coordFn, Finsupp.lapply_apply, fn94, add_zero]
  exact ⟨hn, ψ + coordFn p n, ⟨fun e => ne (by simp [e]), (carrierEqAbsAtTopEq p).add_mem hψ.2 (isFinCovec_coordFn n).2⟩, ne,
    by simp [h6]⟩

end CoreLib.ModP.NSStruct9
