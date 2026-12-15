module

public import Arithmetic.CoreLib.AbsGenUnit.AbsGenEq
public import Arithmetic.CoreLib.NSAbsZeroEq.TendstoEqGtOplus

@[expose] public section

open Filter Topology
open scoped ENNReal CoreLib.NSAbsZeroEq2
noncomputable section
namespace CoreLib
universe u
open LatticeSystem LatticeSystem.Sub

namespace AbsGenUnit
variable {R : Type} [CommRing R] {A : Type} {M : LatticeSystemStrictFintypeSubRel.{u} R} {ι κ : Type} [Fintype ι] [Fintype κ]

def fn106 (U V : A → M.toLatticeSystem.Sub Unit) (ι : Type) [Fintype ι] : Set (M.toLatticeSystem.Sub ι × M.toLatticeSystem.Sub ι) :=
  closure (Set.range fun e : AbsGenUnit R A ι => (e.eval U, e.eval V))

def absExistsZero (U : A → M.toLatticeSystem.Sub Unit) (ι : Type) [Fintype ι] : Set (M.toLatticeSystem.Sub ι) := {S | (S, S) ∈ fn106 U U ι}

def FintypeAbsGenRel (U V : A → M.toLatticeSystem.Sub Unit) : Prop :=
  ∀ (ι : Type) [Fintype ι] (e e' : AbsGenUnit R A ι), M.rel (e.eval V) (e'.eval V) = M.rel (e.eval U) (e'.eval U)

variable {U V : A → M.toLatticeSystem.Sub Unit} {S S' T T' : M.toLatticeSystem.Sub ι} {B B' : M.toLatticeSystem.Sub κ}

theorem eval_mem2 (e : AbsGenUnit R A ι) : (e.eval U, e.eval V) ∈ fn106 U V ι := subset_closure ⟨e, rfl⟩

theorem pow_mem4 (a : A) : ((U a).pow ι, (V a).pow ι) ∈ fn106 U V ι := by
  obtain ⟨e, he⟩ := aux416.{u} (R := R) a ι
  simpa only [he] using e.eval_mem2 (U := U) (V := V)

theorem absGen_tendsto_eq_gt : (S, S') ∈ fn106 U V ι ↔ ∃ e : ℕ → AbsGenUnit R A ι,
    Tendsto (fun n => (e n).eval U) atTop (𝓝 S) ∧ Tendsto (fun n => (e n).eval V) atTop (𝓝 S') := by
  rw [fn106, mem_closure_iff_seq_limit]
  constructor
  · rintro ⟨x, hx, h⟩
    choose e he using hx
    obtain rfl : x = fun n => ((e n).eval U, (e n).eval V) := funext fun n => (he n).symm
    exact ⟨e, h.fst_nhds, h.snd_nhds⟩
  · rintro ⟨e, h, h'⟩
    exact ⟨_, fun n => ⟨e n, rfl⟩, h.prodMk_nhds h'⟩

theorem oplus_mem2 (h : (S, S') ∈ fn106 U V ι) (h' : (B, B') ∈ fn106 U V κ) :
    (S.oplus B, S'.oplus B') ∈ fn106 U V (ι ⊕ κ) := by
  obtain ⟨e, h₁, h₂⟩ := absGen_tendsto_eq_gt.1 h
  obtain ⟨e', h₁', h₂'⟩ := absGen_tendsto_eq_gt.1 h'
  exact absGen_tendsto_eq_gt.2 ⟨fun n => (e n).oplus (e' n), NSAbsZeroEq2.tendsto_eq_gt_oplus h₁ h₁', NSAbsZeroEq2.tendsto_eq_gt_oplus h₂ h₂'⟩

theorem map_mem4 {t : Matrix κ ι R} (ht : ExistsEq t) (h : (S, S') ∈ fn106 U V ι) :
    (S.map t, S'.map t) ∈ fn106 U V κ := by
  obtain ⟨e, h₁, h₂⟩ := absGen_tendsto_eq_gt.1 h
  exact absGen_tendsto_eq_gt.2 ⟨fun n => (e n).map t ht, NSAbsZeroEq2.tendsto_eq_gt_map t h₁, NSAbsZeroEq2.tendsto_eq_gt_map t h₂⟩

theorem pullback_mem2 (t : Matrix κ ι R) (h : (S, S') ∈ fn106 U V ι) (h' : (B, B') ∈ fn106 U V κ) :
    (S ⊓ B.pullback t, S' ⊓ B'.pullback t) ∈ fn106 U V ι := by
  obtain ⟨e, h₁, h₂⟩ := absGen_tendsto_eq_gt.1 h
  obtain ⟨e', h₁', h₂'⟩ := absGen_tendsto_eq_gt.1 h'
  exact absGen_tendsto_eq_gt.2 ⟨fun n => .fn60 t (e n) (e' n),
    NSAbsZeroEq2.tendsto_eq_gt5 h₁ (NSAbsZeroEq2.tendsto_eq_gt_pullback t h₁'), NSAbsZeroEq2.tendsto_eq_gt5 h₂ (NSAbsZeroEq2.tendsto_eq_gt_pullback t h₂')⟩

theorem map_mem3 (t : Matrix κ ι R) (h : (S, S') ∈ fn106 U V ι) (h' : (B, B') ∈ fn106 U V κ) :
    (S.map t ⊔ B, S'.map t ⊔ B') ∈ fn106 U V κ := by
  classical
  simpa only [oplus_map_fromCols_eq, Sub.map_one_matrix_eq] using map_mem4 (existsEq_fromCols_one_matrix2 t) (oplus_mem2 h h')

theorem pullback_mem [DecidableEq κ] {t : Matrix κ ι R} {s : Matrix ι κ R} (h6 : t * s = 1)
    (h : (S, S') ∈ fn106 U V ι) : (S.pullback s, S'.pullback s) ∈ fn106 U V κ := by
  have hle : ∀ X : M.toLatticeSystem.Sub ι, X.map t ⊓ X.pullback s = X.pullback s := fun X => inf_eq_right.2 <| by
    rw [← Sub.map_one_matrix_eq (X.pullback s), ← h6, ← Sub.map_eq_map_mul]
    exact map_le_map2 t (pullback_map_le s X)
  simpa only [hle] using pullback_mem2 s (map_mem4 (existsEq_iff_exists_matrix_mul_eq_one.2 ⟨s, h6⟩) h) h

theorem mem46 (h : (S, S') ∈ fn106 U V ι) (h' : (T, T') ∈ fn106 U V ι) :
    (S ⊔ T, S' ⊔ T') ∈ fn106 U V ι := by
  classical
  simpa only [Sub.map_one_matrix_eq] using map_mem3 1 h h'

theorem mem41 (h : (S, S') ∈ fn106 U V ι) (h' : (T, T') ∈ fn106 U V ι) :
    (S ⊓ T, S' ⊓ T') ∈ fn106 U V ι := by
  classical
  simpa only [Sub.pullback_one_matrix_eq] using pullback_mem2 1 h h'

theorem le186 (hUV : ∀ a, U a ≤ V a) (h : (S, S') ∈ fn106 U V ι) : S ≤ S' :=
  closure_minimal (by rintro _ ⟨e, rfl⟩; exact e.eval_le_eval hUV) NSAbsZeroEq2.isClosed_abs_one_le h

theorem absGen_tendsto_eq_gt_of_mem_absExists : S ∈ absExistsZero U ι ↔ ∃ e : ℕ → AbsGenUnit R A ι, Tendsto (fun n => (e n).eval U) atTop (𝓝 S) := by
  simp only [absExistsZero, Set.mem_ofPred_eq, absGen_tendsto_eq_gt, and_self]

theorem isClosed_absExists : IsClosed (absExistsZero U ι) := isClosed_closure.preimage (continuous_id.prodMk continuous_id)

theorem mem_absExists4 {f : A → A} (h : (S, S') ∈ fn106 V (U ∘ f) ι) : S' ∈ absExistsZero U ι :=
  let ⟨e, _, h₂⟩ := absGen_tendsto_eq_gt.1 h
  absGen_tendsto_eq_gt_of_mem_absExists.2 ⟨fun n => (e n).absGenEq f, by simpa only [absGen_eval_eq_eval] using h₂⟩

theorem edist_eval_lt (h : S ∈ absExistsZero U ι) {ε : ℝ≥0∞} (hε : 0 < ε) : ∃ e : AbsGenUnit R A ι, edist S (e.eval U) < ε := by
  obtain ⟨e, he⟩ := absGen_tendsto_eq_gt_of_mem_absExists.1 h
  obtain ⟨n, hn⟩ := (EMetric.tendsto_nhds.1 he ε hε).exists
  exact ⟨e n, by rwa [edist_comm]⟩

namespace FintypeAbsGenRel

theorem rel_eq_rel12 (hI : FintypeAbsGenRel U V) (h : (S, S') ∈ fn106 U V ι) (h' : (T, T') ∈ fn106 U V ι) :
    M.rel S' T' = M.rel S T := by
  obtain ⟨e, h₁, h₂⟩ := absGen_tendsto_eq_gt.1 h
  obtain ⟨e', h₁', h₂'⟩ := absGen_tendsto_eq_gt.1 h'
  exact tendsto_nhds_unique (NSAbsZeroEq2.tendsto_eq_gt_rel_rel h₂ h₂')
    ((NSAbsZeroEq2.tendsto_eq_gt_rel_rel h₁ h₁').congr fun n => (hI ι _ _).symm)

theorem edist_eq_edist (hI : FintypeAbsGenRel U V) (h : (S, S') ∈ fn106 U V ι) (h' : (T, T') ∈ fn106 U V ι) :
    edist S' T' = edist S T := by
  rw [NSAbsZeroEq2.edist_eq_rel_add_rel, NSAbsZeroEq2.edist_eq_rel_add_rel, hI.rel_eq_rel12 h h', hI.rel_eq_rel12 h' h]

theorem le_iff_le3 (hI : FintypeAbsGenRel U V) (h : (S, S') ∈ fn106 U V ι) (h' : (T, T') ∈ fn106 U V ι) : S' ≤ T' ↔ S ≤ T :=
  ⟨fun hle => M.strict (hI.rel_eq_rel12 h h' ▸ M.rel2 hle), fun hle => M.strict (hI.rel_eq_rel12 h h' ▸ M.rel2 hle)⟩

theorem eq301 (hI : FintypeAbsGenRel U V) (h : (S, S') ∈ fn106 U V ι) (h' : (S, T') ∈ fn106 U V ι) : S' = T' :=
  le_antisymm ((hI.le_iff_le3 h h').2 le_rfl) ((hI.le_iff_le3 h' h).2 le_rfl)

theorem mem57 (hI : FintypeAbsGenRel U V) (h : S ∈ absExistsZero U ι) : ∃ S', (S, S') ∈ fn106 U V ι := by
  obtain ⟨e, he⟩ := absGen_tendsto_eq_gt_of_mem_absExists.1 h
  have hc : CauchySeq fun n => (e n).eval V := by
    simpa only [EMetric.cauchySeq_iff, hI.edist_eq_edist (eval_mem2 _) (eval_mem2 _)] using he.cauchySeq
  obtain ⟨S', hS'⟩ := cauchySeq_tendsto_of_complete hc
  exact ⟨S', absGen_tendsto_eq_gt.2 ⟨e, he, hS'⟩⟩

theorem mem_comp (hI : FintypeAbsGenRel U V) {f : A → A} {S'' : M.toLatticeSystem.Sub ι} (h : (S, S') ∈ fn106 U (U ∘ f) ι)
    (h' : (S', S'') ∈ fn106 U V ι) : (S, S'') ∈ fn106 U (V ∘ f) ι := by
  obtain ⟨e, h₁, h₂⟩ := absGen_tendsto_eq_gt.1 h
  refine absGen_tendsto_eq_gt.2 ⟨e, h₁, ?_⟩
  simp only [← absGen_eval_eq_eval] at h₂ ⊢
  simpa only [EMetric.tendsto_nhds, hI.edist_eq_edist (eval_mem2 _) h'] using h₂
end FintypeAbsGenRel
end AbsGenUnit

end CoreLib
