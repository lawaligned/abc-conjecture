module

public import Arithmetic.CoreLib.ModP.IInfGeZero
public import Arithmetic.CoreLib.MetricCone.BigSumMem

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace CoreLib
open MetricCone Convexity ModP
variable {X : Type} [MetricSpace X] [MetricCone X] [Convexity X] {σ τ : Type}

namespace MetricCone.ZeroMemSmulGeZero
variable {𝒦 : Set X} (h : ZeroMemSmulGeZero 𝒦)
include h
theorem bigSum_eq_bigSum5 {s : Finset σ} {t : Finset τ} {u : σ → X} {v : τ → X} (hu : ∀ i ∈ s, u i ∈ 𝒦)
    (fn94 : ∀ i ∈ t, v i ∈ 𝒦) (e : ∀ z ∈ 𝒦, ∑ i ∈ s, inner_ z (u i) = ∑ i ∈ t, inner_ z (v i)) : bigSum s u = bigSum t v :=
  h.ext (h.bigSum_mem hu) (h.bigSum_mem fn94) fun z hz => by rw [h.sum_mem_inner__inner__bigSum hz hu, h.sum_mem_inner__inner__bigSum hz fn94, e z hz]
theorem bigSum_eq_gt_bigSum_eq_gt_eq {s : Finset σ} {t : Finset τ} {u : σ → τ → X} (hu : ∀ i ∈ s, ∀ k ∈ t, u i k ∈ 𝒦) :
    (bigSum s fun i => bigSum t fun k => u i k) = bigSum t fun k => bigSum s fun i => u i k := by
  refine h.bigSum_eq_bigSum5 (fun i hi => h.bigSum_mem (hu i hi)) (fun k hk => h.bigSum_mem fun i hi => hu i hi k hk) fun z hz => ?_
  rw [Finset.sum_congr rfl fun i hi => h.sum_mem_inner__inner__bigSum hz (hu i hi),
    Finset.sum_congr rfl fun k hk => h.sum_mem_inner__inner__bigSum hz fun i hi => hu i hi k hk, Finset.sum_comm]
theorem bigSum_union_eq_bigSum [DecidableEq σ] {s t : Finset σ} (hd : Disjoint s t) {u : σ → X} (hu : ∀ i ∈ s ∪ t, u i ∈ 𝒦) :
    bigSum (s ∪ t) u = bigSum s u ⊞₂ bigSum t u := by
  have hs : ∀ i ∈ s, u i ∈ 𝒦 := fun i hi => hu i (Finset.mem_union_left t hi)
  have ht : ∀ i ∈ t, u i ∈ 𝒦 := fun i hi => hu i (Finset.mem_union_right s hi)
  refine h.ext (h.bigSum_mem hu) (h.box _ (h.bigSum_mem hs) _ (h.bigSum_mem ht)) fun z hz => ?_
  rw [h.add _ (h.bigSum_mem hs) _ (h.bigSum_mem ht) _ hz, h.sum_mem_inner__inner__bigSum hz hu, h.sum_mem_inner__inner__bigSum hz hs, h.sum_mem_inner__inner__bigSum hz ht,
    Finset.sum_union hd]
theorem bigSum_map_eq_bigSum_eq_gt (f : τ ↪ σ) {t : Finset τ} {u : σ → X} (hu : ∀ i ∈ t, u (f i) ∈ 𝒦) :
    bigSum (t.map f) u = bigSum t fun i => u (f i) :=
  h.bigSum_eq_bigSum5 (by simpa using hu) hu fun z _ => Finset.sum_map t f fun i => inner_ z (u i)
theorem inner__bigSum_eq_sum_mem_sum_mem {s : Finset σ} {t : Finset τ} {u : σ → X} {v : τ → X} (hu : ∀ i ∈ s, u i ∈ 𝒦)
    (fn94 : ∀ i ∈ t, v i ∈ 𝒦) : inner_ (bigSum s u) (bigSum t v) = ∑ i ∈ s, ∑ k ∈ t, inner_ (u i) (v k) := by
  rw [inner__eq_inner_, h.sum_mem_inner__inner__bigSum (h.bigSum_mem fn94) hu]
  exact Finset.sum_congr rfl fun i hi => by rw [inner__eq_inner_, h.sum_mem_inner__inner__bigSum (hu i hi) fn94]
end MetricCone.ZeroMemSmulGeZero

namespace ModP
variable {K : Type} [Field K] {M : FinSystem.{0} K}
theorem bigSum_eq_gt_eq_card_ge_zero (s : Finset σ) (x : M.F) : (bigSum s fun _ => x) = (s.card : ℝ≥0) • x := by
  have flat := zeroMem_abs_exists_ge x x
  have mem : x ∈ {y | ∃ a b : ℝ≥0, y = a • x ⊞₂ b • x} := ⟨1, 0, by simp⟩
  refine flat.ext (flat.bigSum_mem fun _ _ => mem) (flat.smul _ _ mem) fun z hz => ?_
  rw [flat.sum_mem_inner__inner__bigSum hz fun _ _ => mem, inner__smul_eq_mul_inner_2]
  simp
theorem bigSum_univ_eq_zero (u : Fin 2 → M.F) : bigSum Finset.univ u = u 0 ⊞₂ u 1 := by
  have flat := zeroMem_abs_exists_ge (u 0) (u 1)
  have m₀ : u 0 ∈ {y | ∃ a b : ℝ≥0, y = a • u 0 ⊞₂ b • u 1} := ⟨1, 0, by simp⟩
  have m₁ : u 1 ∈ {y | ∃ a b : ℝ≥0, y = a • u 0 ⊞₂ b • u 1} := ⟨0, 1, by simp⟩
  have mem := fun (i : Fin 2) (_ : i ∈ Finset.univ) => (Fin.forall_fin_two (p := fun i => u i ∈ _)).2 ⟨m₀, m₁⟩ i
  refine flat.ext (flat.bigSum_mem mem) (flat.box _ m₀ _ m₁) fun z hz => ?_
  rw [flat.sum_mem_inner__inner__bigSum hz mem, flat.add _ m₀ _ m₁ _ hz, Fin.sum_univ_two]
end ModP

end CoreLib
