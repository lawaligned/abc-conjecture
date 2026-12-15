module

public import Arithmetic.CoreLib.NSAbsFinEq.DefEqGtPushforwardEq
public import Arithmetic.CoreLib.NSAbsFinEq.IsUniform2
import Arithmetic.CoreLib.NSAbsFinEq.TendstoEqGtInner

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
noncomputable section

namespace CoreLib.NSAbsFinEq

open MetricCone NSAux19
namespace ImpImp5
variable {R : UltrafilterFilterLeAtTopImp} (S : ImpImp5 R)
variable {σ τ : Type} [Fintype σ] [Fintype τ]
theorem eq_gt_eq_gt7 [DecidableEq σ] {Z : σ → impOmegaImp} {E E'} (h : R.IsUniformEqGtAnd Z E) (h' : R.IsUniformEqGtAnd Z E') (a) :
    S.Eq7 (fun p => S.ζ p (E p) a) fun p => S.ζ p (E' p) a := by
  have both := S.addFintype.and (h.1.and h'.1)
  induction a using Pi.single_induction with
  | zero =>
    exact aux351 (both.mono fun p hp => (zero_eq_zero6 hp.1 hp.2.1).trans (zero_eq_zero6 hp.1 hp.2.2).symm)
  | add a b ha hb =>
    exact ((aux351 (both.mono fun p hp => hp.1.add _ a b hp.2.1)).trans (aux493 ha hb)).trans
      (aux351 (both.mono fun p hp => (hp.1.add _ a b hp.2.2).symm))
  | single q t =>
    exact ((aux351 (both.mono fun p hp => single_eq_comp_only hp.1 hp.2.1 q t)).trans
      (eq_gt_eq_gt4 (h.comp (only q.1)) (h'.comp (only q.1)) _)).trans
      (aux351 (both.mono fun p hp => (single_eq_comp_only hp.1 hp.2.2 q t).symm))

private theorem def_smul_eq_gt [DecidableEq σ] {Z : σ → impOmegaImp} {E} (hE : R.IsUniformEqGtAnd Z E) {x : S.X} {a}
    (h : S.Def3 x fun p => S.ζ p (E p) a) (g : ProjectiveVarieties) :
    S.Def3 (g • x) fun p => S.ζ p (fun α => permute (g p.1) (E p α)) a :=
  (h.eqEq9 g).congr (aux351 ((S.addFintype.and hE.1).mono fun p hp => hp.1.field157 _ a (g p.1) hp.2))

theorem def_eq_gt_single {Z : impOmegaImp} {z} (h : R.Pred45 Z z) (j : Fin R.n) : ∃ x : S.X, S.D x ≤ (j + 1) * S.κ * R.fn65 z ∧
    ∀ E, R.IsUniformEqGtAnd (fun _ : Unit => Z) E → S.Def3 x fun p => S.ζ p (E p) (Pi.single ((), j) 1) := by
  obtain ⟨L, y, E₀, hL, adm, height, hat, imp2⟩ := S.lift z (h.2.1 ()) j
  obtain ⟨x, rep⟩ := one_one4 adm hat.1 imp2
  obtain ⟨g, hg⟩ := UltrafilterFilterLeAtTopImp.eqFilter_smul hL.1 h.1 (UltrafilterFilterLeAtTopImp.LocAndFilterLe.eqGt34 hL h)
  refine ⟨g • x, (S.smulEq3 g x).trans_le ((S.le167 rep).trans height), fun E hE => ?_⟩
  exact (S.def_smul_eq_gt hat ⟨y, rep, imp2⟩ g).congr (S.eq_gt_eq_gt7 ((hat.smul hL.1 g).isUniform5 hg) hE _)

private theorem le_sum_mul_add [DecidableEq σ] {Z : σ → impOmegaImp} {z : σ → ℕ → ℝ}
    (h : ∀ α, R.Pred45 (Z α) (z α)) {E} (hE : R.IsUniformEqGtAnd Z E) (a : σ × Fin R.n → ℝ≥0) :
    ∃ x : S.X, S.D x ≤ ∑ q, a q * ((q.2 + 1) * S.κ * R.fn65 (z q.1)) ∧ S.Def3 x fun p => S.ζ p (E p) a := by
  have both := S.addFintype.and hE.1
  induction a using Pi.single_induction with
  | zero =>
    refine ⟨0, ?_, def_zero_eq_gt.congr (aux351 (both.mono fun p hp => (zero_eq_zero6 hp.1 hp.2).symm))⟩
    simpa using (S.smul_eq_mul2 0 0).le
  | add a b ha hb =>
    obtain ⟨x, hx, x2⟩ := ha
    obtain ⟨y, hy, ry⟩ := hb
    refine ⟨x ⊞ y, (S.add12 x y).trans ((add_le_add hx hy).trans_eq ?_),
      (x2.box ry).congr (aux351 (both.mono fun p hp => (hp.1.add _ a b hp.2).symm))⟩
    simp only [Pi.add_apply, NNReal.coe_add, add_mul (a _ : ℝ), Finset.sum_add_distrib]
  | single q t =>
    obtain ⟨x, hx, x2⟩ := S.def_eq_gt_single (h q.1) q.2
    refine ⟨t • x, ?_, ((x2 _ (hE.comp (only q.1))).smul t).congr (aux351 (both.mono fun p hp => ?_))⟩
    · rw [S.smul_eq_mul2, Finset.sum_eq_single q (fun r _ hr => by simp [hr]) (by simp), Pi.single_eq_same]
      exact mul_le_mul_of_nonneg_left hx t.coe_nonneg
    · rw [← single_eq_comp_only hp.1 hp.2 q 1, ← hp.1.smul _ t _ hp.2, ← Pi.single_smul, smul_eq_mul, mul_one]

omit [Fintype σ] in
private theorem loc12 {Z : σ → impOmegaImp} (h : ∀ α, ∃ z, R.Pred45 (Z α) z) (α : σ) (i : ℕ) : Loc (Z α i) :=
  (h α).choose_spec.1 () i

theorem def_eq_gt [DecidableEq σ] {Z : σ → impOmegaImp} (h : ∀ α, ∃ z, R.Pred45 (Z α) z) {E} (hE : R.IsUniformEqGtAnd Z E) (a) :
    S.Def3 (S.K Z a) fun p => S.ζ p (E p) a := by
  obtain ⟨x, -, hx⟩ := S.le_sum_mul_add (fun α => (h α).choose_spec) hE a
  unfold K
  split_ifs with good
  · obtain ⟨E', x2, red⟩ := good.2.choose_spec
    exact red.congr (S.eq_gt_eq_gt7 (isUniform13 _ _ x2) hE a)
  · exact absurd ⟨loc12 h, x, E, isUniform13 _ _ hE, hx⟩ good

private theorem eq_zero57 {Z : σ → impOmegaImp} (hi : ¬ R.EqGtISup Z) (a) : S.K Z a = 0 :=
  dite_eq_right fun ⟨l, _, _, hE, _⟩ => hi (@UltrafilterFilterLeAtTopImp.IsUniformEqGtAnd.eqGt35 _ _ _ (_) _ _ hE l)

theorem field156 [DecidableEq σ] (Z : σ → impOmegaImp) (h : ∀ α, ∃ z, R.Pred45 (Z α) z) (hi : R.EqGtISup Z) :
    ∃ c : CombImpGe S.X (σ × Fin R.n) (eqMin σ R.n S.κ), c.comb = S.K Z := by
  obtain ⟨E, hE⟩ := UltrafilterFilterLeAtTopImp.isUniform6 (loc12 h) hi
  have both := S.addFintype.and hE.1
  have red := S.def_eq_gt h hE
  refine ⟨⟨S.K Z, fun a b => ?_, fun t a => ?_, fun a b => ?_⟩, rfl⟩
  · exact ((red _).congr (aux351 (both.mono fun p hp => hp.1.add _ a b hp.2))).eq301
      ((red a).box (red b))
  · exact ((red _).congr (aux351 (both.mono fun p hp => hp.1.smul _ t a hp.2))).eq301 ((red a).smul t)
  · exact tendsto_nhds_unique ((red a).tendsto_eq_gt_inner__inner_ (red b)) (tendsto_eq_gt_inner_ hE.1 a b)
theorem field122 (Z : σ → impOmegaImp) (e : τ ↪ σ) (a : σ × Fin R.n → ℝ≥0) (h : ∀ α, ∃ z, R.Pred45 (Z α) z)
    (hi : R.EqGtISup Z) (ha : ∀ p, p.1 ∉ Set.range e → a p = 0) :
    S.K Z a = S.K (Z ∘ e) fun p => a (e p.1, p.2) := by
  classical
  obtain ⟨E, hE⟩ := UltrafilterFilterLeAtTopImp.isUniform6 (loc12 h) hi
  exact ((S.def_eq_gt h hE a).congr (aux351 ((S.addFintype.and hE.1).mono fun p hp =>
    hp.1.sub _ e a hp.2 ha))).eq301 (S.def_eq_gt (fun β => h (e β)) (hE.comp e) _)
theorem field162 (Z : σ → impOmegaImp) (g : ProjectiveVarieties) (a) (h : ∀ α, ∃ z, R.Pred45 (Z α) z) :
    g • S.K Z a = S.K (fun α => g • Z α) a := by
  classical
  have h' : ∀ α, ∃ z, R.Pred45 (g • Z α) z := fun α => (h α).imp fun z hz => UltrafilterFilterLeAtTopImp.LocAndFilterLe.smul hz g
  by_cases hi : R.EqGtISup Z
  · obtain ⟨E, hE⟩ := UltrafilterFilterLeAtTopImp.isUniform6 (loc12 h) hi
    exact (S.def_smul_eq_gt hE (S.def_eq_gt h hE a) g).eq301 (S.def_eq_gt h' (hE.smul (loc12 h) g) a)
  · rw [S.eq_zero57 hi, S.eq_zero57 fun hi' => hi
      (hi'.aux445 (loc12 h') (loc12 h) (UltrafilterFilterLeAtTopImp.eqGt_eq_gt_smul2 (loc12 h) g))]
    have zero : S.eqGtSmulOneTheorem g 0 = 0 := by simpa only [MetricCone.zero_smul'] using S.eqGt_smul_eq_smul_eqGt g 0 0
    exact Subtype.ext zero
theorem field139 (Z Z' : σ → impOmegaImp) (a) (h : ∀ α, ∃ z, R.Pred45 (Z α) z) (l : ∀ α i, Loc (Z' α i))
    (e : ∀ α, R.EqFilterEqGtRealAbs (Z α) (Z' α)) : S.K Z a = S.K Z' a := by
  classical
  have h' : ∀ α, ∃ z, R.Pred45 (Z' α) z := fun α => (h α).imp fun z hz =>
    UltrafilterFilterLeAtTopImp.LocAndFilterLe.aux445 hz (fun _ => l α) (UltrafilterFilterLeAtTopImp.eqGt37 hz.1 (fun _ => l α) fun _ => e α)
  by_cases hi : R.EqGtISup Z
  · obtain ⟨E, hE⟩ := UltrafilterFilterLeAtTopImp.isUniform6 (loc12 h) hi
    exact (S.def_eq_gt h hE a).eq301 (S.def_eq_gt h' (hE.isUniform5 e) a)
  · rw [S.eq_zero57 hi, S.eq_zero57 fun hi' => hi
      (hi'.aux445 l (loc12 h) (UltrafilterFilterLeAtTopImp.eqGt37 (loc12 h) l e).symm)]
theorem field153 [DecidableEq σ] (Z : σ → impOmegaImp) (α γ : σ) (β χ : impTheoremOmega) (a) (h6 : α ≠ γ)
    (h : ∀ α, ∃ z, R.Pred45 (Z α) z) (hi : R.EqGtISup Z) (hβ : R.Exists2 β) (e3 : R.Exists2 χ)
    (h0 : ∀ᶠ i in (R.U : Filter ℕ), β i ≠ 0) (hs : ∃ z, R.Pred45 (β • Z α + χ • Z γ) z)
    (hl : ∀ l, fn162 (fun j => a (α, j)) l ≤ fn162 (fun j => a (γ, j)) l) :
    S.K (Function.update Z α (β • Z α + χ • Z γ)) a = S.K Z a := by
  obtain ⟨E, hE⟩ := UltrafilterFilterLeAtTopImp.isUniform6 (loc12 h) hi
  have h' : ∀ δ, ∃ z, R.Pred45 (Function.update Z α (β • Z α + χ • Z γ) δ) z := fun δ => by
    by_cases hδ : δ = α
    · rwa [hδ, Function.update_self]
    · rw [Function.update_of_ne hδ]
      exact h δ
  refine ((S.def_eq_gt h' (hE.eq_gt h6 hβ h0) a).congr (aux351 ?_)).eq301 (S.def_eq_gt h hE a)
  filter_upwards [S.addFintype, hE.1, NSPred7.isUnit_one_zMod_pow hβ h0] with p hζ hu unit using hζ.eq_gt _ a α γ _ _ h6 unit hu hl
theorem field143 (Z : impOmegaImp) (z) (a : Fin R.n → ℝ≥0) (h : R.Pred45 Z z) :
    S.D (S.K (fun _ : Unit => Z) fun p => a p.2) ≤ totalOf R.n S.κ a * R.fn65 z := by
  obtain ⟨E, hE⟩ := UltrafilterFilterLeAtTopImp.isUniform6 h.1 (UltrafilterFilterLeAtTopImp.LocAndFilterLe.eqGt33 h)
  obtain ⟨x, hx, red⟩ := S.le_sum_mul_add (z := fun _ => z) (fun _ => h) hE fun p => a p.2
  rw [(S.def_eq_gt (fun _ => ⟨z, h⟩) hE _).eq301 red]
  refine hx.trans_eq ?_
  simp only [Fintype.sum_prod_type, Fintype.sum_unique, totalOf, Finset.sum_mul, mul_assoc]
end ImpImp5

end CoreLib.NSAbsFinEq
