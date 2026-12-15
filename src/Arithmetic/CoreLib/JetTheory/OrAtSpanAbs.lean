module
public import Arithmetic.CoreLib.JetTheory.StructEqGtSpan
public import Arithmetic.CoreLib.FinSystem.DimOfEqAppEqApp

@[expose] public section
open scoped NNReal BigOperators
noncomputable section
namespace CoreLib.JetTheory
open MetricCone ModP FinSystem
variable {p m : ℕ} [Fact p.Prime] {Ω M : FinSystem.{0} (Fbar p)} (φ : Ω.toLatticeSystem.Hom M.toLatticeSystem)
  (h : ∀ A : Ω.Sub Unit, dimOf (M := M) (φ.app Unit A) = dimOf A)

theorem nrm_eq_nrm15 (x : Ω.F) : nrm (fn101 φ h x) = nrm x := by
  rw [nrm, ← FinSystem.zero_eq_zero29 φ h, (isometry4 φ h).dist_eq, nrm]

theorem pred_iff_pred2 {x : Ω.F} : Pred14 (fn101 φ h x) ↔ Pred14 x := by
  rw [Pred14, Pred14, FinSystem.lawOn_eq_lawOn7, nrm_eq_nrm15]

theorem Cone.fn101 {gen : Set Ω.F} {S2 : Set M.F} (e : ∀ y ∈ gen, fn101 φ h y ∈ S2) {y : Ω.F} (hy : Cone gen y) :
    Cone S2 (fn101 φ h y) := by
  induction hy with
  | gen hy => exact .gen (e _ hy)
  | zero => rw [FinSystem.zero_eq_zero29]; exact .zero
  | box _ _ a b => rw [FinSystem.eq551]; exact .box a b
  | smul c _ a => rw [FinSystem.smul_eq_smul42]; exact .smul c a

theorem eq_gt_eqZero_eq (a b c : Ω.F) :
    (fun v => fn101 φ h (eqZeroFbar a b c v)) = eqZeroFbar (fn101 φ h a) (fn101 φ h b) (fn101 φ h c) := by
  funext v
  simp only [eqZeroFbar, apply_ite (fn101 φ h)]

theorem zero_eq_zero28 {N : Finset (OnePoint (Fbar p))} {z z' : OnePoint (Fbar p) → Ω.F}
    (e : zero7 p N (fun v => fn101 φ h (z v)) = zero7 p N fun v => fn101 φ h (z' v)) : zero7 p N z = zero7 p N z' :=
  ProjLine.DefEqEq.eq454 _ _ fun s => (isometry4 φ h).injective <| by
    rw [zero_eq_frobLimit, zero_eq_frobLimit, ← frobLimit_eq_gt_eq2, ← frobLimit_eq_gt_eq2, ← zero_eq_frobLimit, ← zero_eq_frobLimit, e]

omit [Fact p.Prime] in
theorem orAt_span_struct2 {s : Set (VecPow p m)} (hs : s.Finite) : OrAtTopDef (Submodule.span _ s : Struct50 p m) :=
  .inl (Submodule.fg_span hs)

omit [Fact p.Prime] in
theorem orAt_spanAbs (g : fn85 p m) (s : ZMod (p ^ (m + 1))) : OrAtTopDef (spanAbsEqZero g s) := orAt_span_struct2 (Set.toFinite _)

variable {κ : ℝ} {h6 : Struct50 p m → Ω.F} {ζ : Struct50 p m → M.F} (e : ∀ N, OrAtTopDef N → fn101 φ h (h6 N) = ζ N)
include e

theorem MassTotalOfEq.pull (mass : Ω.totalOf = M.totalOf) (z : MassTotalOfEq m κ ζ) : MassTotalOfEq m κ h6 where
  mass := mass.trans z.mass
  pos := z.pos
  bot := (isometry4 φ h).injective (by rw [e _ (.inl Submodule.fg_bot), z.bot, FinSystem.zero_eq_zero29])
  top := (isometry4 φ h).injective (by rw [e _ (.inr atTop_top_struct), z.top, FinSystem.zero_eq_zero29])
  mod N N' a b := (isometry4 φ h).injective <| by
    rw [FinSystem.eq551, FinSystem.eq551, e _ a, e _ b, e _ (a.aux20 b), e _ (a.aux41 b), z.mod N N' a b]
  structImpInner_ N N' a b := by rw [← FinSystem.inner__eq_inner_15 φ h, e _ (.inl a), e _ (.inl b), z.structImpInner_ N N' a b]
  inner_2 N N' a b := by rw [← FinSystem.inner__eq_inner_15 φ h, e _ (.inl a), e _ (.inr b), z.inner_2 N N' a b]
  field168 N N' a b := by rw [← FinSystem.inner__eq_inner_15 φ h, e _ (.inr a), e _ (.inr b), z.field168 N N' a b]

theorem aux371 (g : fn85 p m) {y : Ω.F} (hy : Cone (h6 '' {N | Struct42 g N}) y) :
    Cone (ζ '' {N | Struct42 g N}) (fn101 φ h y) :=
  hy.fn101 φ h (by rintro _ ⟨N, hN, rfl⟩; exact ⟨N, hN, (e N hN.orAt).symm⟩)

theorem MassTotal.pull (mass : Ω.totalOf = M.totalOf) (z : MassTotal m κ ζ) : MassTotal m κ h6 where
  toMassTotalOfEq := z.toMassTotalOfEq.pull φ h e mass
  flat g :=
    { zero := .zero
      smul := fun a _ hx => .smul a hx
      box := fun _ hx _ hy => .box hx hy
      add := fun x hx y hy w hw => by
        rw [← FinSystem.inner__eq_inner_15 φ h, ← FinSystem.inner__eq_inner_15 φ h w x, ← FinSystem.inner__eq_inner_15 φ h w y, FinSystem.eq551]
        exact (z.flat g).add _ (aux371 φ h e g hx) _ (aux371 φ h e g hy) _ (aux371 φ h e g hw) }
  normal g y hy := (pred_iff_pred2 φ h).1 (z.normal g _ (aux371 φ h e g hy))
  base g := by
    refine zero_eq_zero28 φ h ?_
    rw [eq_gt_eqZero_eq, eq_gt_eqZero_eq, e _ (orAt_spanAbs g 0), e _ (orAt_spanAbs g 1), e _ (orAt_span_struct2 (Set.finite_singleton _)),
      e _ (orAt_span_struct2 (Set.finite_singleton _)), e _ (orAt_span_struct2 (Set.finite_singleton _))]
    exact z.base g
  zMod2 g s := by
    refine (isometry4 φ h).injective ?_
    rw [← frobLimit_eq_gt_eq2, eq_gt_eqZero_eq, FinSystem.eq551, e _ (orAt_spanAbs g _), e _ (orAt_spanAbs g _),
      e _ (orAt_span_struct2 (Set.finite_singleton _)), e _ (orAt_span_struct2 (Set.finite_singleton _)),
      e _ (orAt_span_struct2 (Set.toFinite _))]
    exact z.zMod2 g s

end CoreLib.JetTheory
