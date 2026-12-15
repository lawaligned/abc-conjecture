module

public import Arithmetic.CoreLib.ModP.DependsOnRV

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace CoreLib.ModP
open MetricCone
variable {X : Type} [MetricSpace X] [MetricCone X] [Convexity X] {σ : Type} {s : Finset σ} {u v : σ → X}

@[simp] theorem bigSum_empty_eq_zero (u : σ → X) : bigSum ∅ u = 0 := by simp [bigSum]
@[simp] theorem bigSum_eq4 (a : σ) (u : σ → X) : bigSum {a} u = u a := by simp [bigSum]
theorem bigSum_eq_bigSum4 (h : ∀ i ∈ s, u i = v i) : bigSum s u = bigSum s v := by
  rw [bigSum, bigSum, List.map_congr_left fun i hi => h i (Finset.mem_toList.1 hi)]
theorem smul_bigSum_eq_bigSum_eq_gt_smul (c : ℝ≥0) (s : Finset σ) (u : σ → X) : c • bigSum s u = bigSum s fun i => c • u i := by
  unfold bigSum
  induction s.toList with
  | nil => exact MetricCone.smul_zero_eq_zero c
  | cons a l ih => rw [List.map_cons, List.foldr_cons, smul_eq_smul, ih, List.map_cons, List.foldr_cons]
theorem bigSum_eq_zero2 (h : ∀ i ∈ s, u i = 0) : bigSum s u = 0 := by
  rw [bigSum_eq_bigSum4 (v := fun i => (0 : ℝ≥0) • u i) fun i hi => by rw [h i hi, MetricCone.smul_zero_eq_zero], ← smul_bigSum_eq_bigSum_eq_gt_smul,
    MetricCone.zero_ge_zero_smul]

end CoreLib.ModP

namespace CoreLib.MetricCone.ZeroMemSmulGeZero
open ModP
variable {X : Type} [MetricSpace X] [MetricCone X] [Convexity X] {σ : Type} {s : Finset σ} {u v : σ → X} {𝒦 : Set X}
  (h : ZeroMemSmulGeZero 𝒦)
include h

theorem zeroZero2 : ZeroZero 𝒦 := ⟨h.zero, h.smul, h.box⟩
theorem bigSum_mem (hu : ∀ i ∈ s, u i ∈ 𝒦) : bigSum s u ∈ 𝒦 := h.zeroZero2.bigSum hu
theorem zeroMem {S2 : Set X} (h' : ZeroZero S2) (sub : S2 ⊆ 𝒦) : ZeroMemSmulGeZero S2 :=
  ⟨h'.zero, h'.smul, h'.box, fun x hx y hy z hz => h.add x (sub hx) y (sub hy) z (sub hz)⟩
set_option linter.unusedSectionVars false in
theorem ext {x y : X} (hx : x ∈ 𝒦) (hy : y ∈ 𝒦) (e : ∀ z ∈ 𝒦, inner_ z x = inner_ z y) : x = y := by
  refine dist_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 ?_)
  rw [dist_pow_eq_pow_add, ← inner__eq_nrm_pow2, ← inner__eq_nrm_pow2, ← e y hy, e x hx, inner__eq_inner_ y x]
  ring
theorem sum_mem_inner__inner__bigSum {z : X} (hz : z ∈ 𝒦) (hu : ∀ i ∈ s, u i ∈ 𝒦) : inner_ z (bigSum s u) = ∑ i ∈ s, inner_ z (u i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hs : ∀ i ∈ s, u i ∈ 𝒦 := fun i hi => hu i (Finset.mem_insert_of_mem hi)
    rw [bigSum_insert_eq_bigSum h ha hu, h.add _ (hu a (Finset.mem_insert_self a s)) _ (h.bigSum_mem hs) z hz, ih hs,
      Finset.sum_insert ha]
theorem bigSum_eq_bigSum_eq_gt (hu : ∀ i ∈ s, u i ∈ 𝒦) (fn94 : ∀ i ∈ s, v i ∈ 𝒦) :
    bigSum s (fun i => u i ⊞₂ v i) = bigSum s u ⊞₂ bigSum s v := by
  have huv : ∀ i ∈ s, u i ⊞₂ v i ∈ 𝒦 := fun i hi => h.box _ (hu i hi) _ (fn94 i hi)
  refine h.ext (h.bigSum_mem huv) (h.box _ (h.bigSum_mem hu) _ (h.bigSum_mem fn94)) fun z hz => ?_
  rw [h.add _ (h.bigSum_mem hu) _ (h.bigSum_mem fn94) z hz, h.sum_mem_inner__inner__bigSum hz huv, h.sum_mem_inner__inner__bigSum hz hu, h.sum_mem_inner__inner__bigSum hz fn94,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i hi => h.add _ (hu i hi) _ (fn94 i hi) z hz
theorem bigSum_eq3 {a : σ} (ha : a ∈ s) (hu : u a ∈ 𝒦) (h0 : ∀ i ∈ s, i ≠ a → u i = 0) : bigSum s u = u a := by
  have mem : ∀ i ∈ s, u i ∈ 𝒦 := fun i hi => (eq_or_ne i a).elim (· ▸ hu) fun e => h0 i hi e ▸ h.zero
  refine h.ext (h.bigSum_mem mem) hu fun z hz => ?_
  rw [h.sum_mem_inner__inner__bigSum hz mem, Finset.sum_eq_single_of_mem a ha fun i hi e => by rw [h0 i hi e, inner__zero_eq_zero3]]
theorem bigSum_univ_eq_bigSum_univ_eq_gt {τ : Type} [Fintype σ] [Fintype τ] {w : σ × τ → X} (hw : ∀ q, w q ∈ 𝒦) :
    bigSum Finset.univ w = bigSum Finset.univ fun a => bigSum Finset.univ fun b => w (a, b) := by
  have inner : ∀ a, (bigSum Finset.univ fun b => w (a, b)) ∈ 𝒦 := fun a => h.bigSum_mem fun b _ => hw _
  refine h.ext (h.bigSum_mem fun q _ => hw q) (h.bigSum_mem fun a _ => inner a) fun z hz => ?_
  rw [h.sum_mem_inner__inner__bigSum hz fun q _ => hw q, h.sum_mem_inner__inner__bigSum hz fun a _ => inner a, Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun a _ => (h.sum_mem_inner__inner__bigSum hz fun b _ => hw _).symm
theorem bigSum_range_eq_bigSum2 {n : ℕ} {w : ℕ → X} (hw : ∀ i < n, w i ∈ 𝒦) :
    bigSum (Finset.range n) w = bigSum Finset.univ fun i : Fin n => w i := by
  have hr : ∀ i ∈ Finset.range n, w i ∈ 𝒦 := fun i hi => hw i (Finset.mem_range.1 hi)
  refine h.ext (h.bigSum_mem hr) (h.bigSum_mem fun i _ => hw i i.2) fun z hz => ?_
  rw [h.sum_mem_inner__inner__bigSum hz hr, h.sum_mem_inner__inner__bigSum hz fun (i : Fin n) _ => hw i i.2, Finset.sum_range]
theorem bigSum_univ_eq_bigSum {τ : Type} [Fintype σ] [Fintype τ] (i : τ ↪ σ) (hu : ∀ a, u a ∈ 𝒦)
    (h0 : ∀ a ∉ Set.range i, u a = 0) : bigSum Finset.univ u = bigSum Finset.univ (u ∘ i) := by
  refine h.ext (h.bigSum_mem fun a _ => hu a) (h.bigSum_mem fun b _ => hu _) fun z hz => ?_
  rw [h.sum_mem_inner__inner__bigSum hz fun a _ => hu a, h.sum_mem_inner__inner__bigSum (u := u ∘ i) hz fun b _ => hu _]
  exact (Fintype.sum_of_injective i i.injective _ _ (fun a ha => by rw [h0 a ha, inner__zero_eq_zero3]) fun _ => rfl).symm
theorem eq368 {a b c d : X} (ha : a ∈ 𝒦) (hb : b ∈ 𝒦) (hc : c ∈ 𝒦) (hd : d ∈ 𝒦) :
    (a ⊞₂ b) ⊞₂ (c ⊞₂ d) = (a ⊞₂ c) ⊞₂ (b ⊞₂ d) := by
  have hab := h.box a ha b hb
  have hcd := h.box c hc d hd
  have hac := h.box a ha c hc
  have x2 := h.box b hb d hd
  refine h.ext (h.box _ hab _ hcd) (h.box _ hac _ x2) fun z hz => ?_
  rw [h.add _ hab _ hcd z hz, h.add _ hac _ x2 z hz, h.add a ha b hb z hz, h.add c hc d hd z hz,
    h.add a ha c hc z hz, h.add b hb d hd z hz]
  ring
theorem bigSum_univ_eq [Fintype σ] [DecidableEq σ] {a b : σ} (hab : a ≠ b) (hu : ∀ i, u i ∈ 𝒦) :
    bigSum Finset.univ u = (u a ⊞₂ u b) ⊞₂ bigSum ((Finset.univ.erase a).erase b) u := by
  have hb : b ∈ Finset.univ.erase a := by simp [hab.symm]
  rw [h.eq520 (hu a) (hu b) (h.bigSum_mem fun i _ => hu i),
    ← bigSum_insert_eq_bigSum h (Finset.notMem_erase b _) fun i _ => hu i, Finset.insert_erase hb,
    ← bigSum_insert_eq_bigSum h (Finset.notMem_erase a _) fun i _ => hu i, Finset.insert_erase (Finset.mem_univ a)]

end CoreLib.MetricCone.ZeroMemSmulGeZero
