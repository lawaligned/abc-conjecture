module

public import Arithmetic.CoreLib.ModP.NrmEqGtPowLeMulCardMul

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace CoreLib.ModP.NSFintypeDecidableEq
open MetricCone Convexity

section Cone
variable {X : Type} [MetricSpace X] [MetricCone X] [Convexity X] {σ : Type}

theorem bigSum_empty_eq_zero (u : σ → X) : bigSum ∅ u = 0 := by simp [bigSum]
theorem bigSum_eq_bigSum4 {s : Finset σ} {u v : σ → X} (h : ∀ i ∈ s, u i = v i) : bigSum s u = bigSum s v := by
  rw [bigSum, bigSum, List.map_congr_left fun i hi => h i (Finset.mem_toList.1 hi)]
theorem zeroZero {𝒦 : Set X} (h : ZeroMemSmulGeZero 𝒦) : ZeroZero 𝒦 := ⟨h.zero, h.smul, h.box⟩
theorem eq368 {𝒦 : Set X} (h : ZeroMemSmulGeZero 𝒦) {a b c d : X} (ha : a ∈ 𝒦) (hb : b ∈ 𝒦) (hc : c ∈ 𝒦)
    (hd : d ∈ 𝒦) : (a ⊞₂ b) ⊞₂ (c ⊞₂ d) = (a ⊞₂ c) ⊞₂ (b ⊞₂ d) := by
  rw [h.eq520 ha hb (h.box _ hc _ hd), h.eq520 ha hc (h.box _ hb _ hd), ← h.eq520 hb hc hd, ← h.eq520 hc hb hd,
    eq70 b c]
theorem bigSum_eq_bigSum_eq_gt {𝒦 : Set X} (h : ZeroMemSmulGeZero 𝒦) {s : Finset σ} {u v : σ → X} (hu : ∀ i ∈ s, u i ∈ 𝒦)
    (fn94 : ∀ i ∈ s, v i ∈ 𝒦) : bigSum s u ⊞₂ bigSum s v = bigSum s fun i => u i ⊞₂ v i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [bigSum_empty_eq_zero]
  | insert a s ha ih =>
    have hu' : ∀ i ∈ s, u i ∈ 𝒦 := fun i hi => hu i (Finset.mem_insert_of_mem hi)
    have hv' : ∀ i ∈ s, v i ∈ 𝒦 := fun i hi => fn94 i (Finset.mem_insert_of_mem hi)
    rw [bigSum_insert_eq_bigSum h ha hu, bigSum_insert_eq_bigSum h ha fn94, bigSum_insert_eq_bigSum h ha fun i hi => h.box _ (hu i hi) _ (fn94 i hi),
      ← ih hu' hv']
    exact eq368 h (hu a (Finset.mem_insert_self a s)) ((zeroZero h).bigSum hu')
      (fn94 a (Finset.mem_insert_self a s)) ((zeroZero h).bigSum hv')
theorem inclOf_eq_inclOf {u v : ℕ → X} {N : ℕ} (h : ∀ i ≤ N, u i = v i) : inclOf u N = inclOf v N := by
  refine dist_le_zero.1 (((inclOf_mem u N).2.2.1 v).trans_eq ?_)
  rw [Finset.sum_eq_zero fun i hi => by rw [h i (Finset.mem_range_succ_iff.1 hi), dist_self], zero_div]
theorem eq201 {x y : X} (h : nrm x ≤ nrm y) (h' : nrm y ^ 2 ≤ inner_ x y) : x = y := by
  simpa using eq298 (w := x) (x := y) (y := 0) (by simpa using h) (by simpa using h')
end Cone

section RFiltration
variable {K : Type} [Field K] {M : FinSystem.{0} K}
theorem bigSum_eq2 {σ : Type} [DecidableEq σ] {a b : σ} (h : a ≠ b) (u : σ → M.F) :
    bigSum {a, b} u = u a ⊞₂ u b := by
  have flat := zeroMem_abs_exists_ge (u a) (u b)
  have ha : u a ∈ {y | ∃ s t : ℝ≥0, y = s • u a ⊞₂ t • u b} := ⟨1, 0, by simp⟩
  have hb : u b ∈ {y | ∃ s t : ℝ≥0, y = s • u a ⊞₂ t • u b} := ⟨0, 1, by simp⟩
  rw [bigSum_insert_eq_bigSum flat (by simpa using h) (by simpa only [Finset.forall_mem_insert, Finset.mem_singleton, forall_eq]
    using ⟨ha, hb⟩)]
  simp [bigSum]
theorem bigSum_univ_eq (u : Fin 2 → M.F) : bigSum Finset.univ u = u 0 ⊞₂ u 1 :=
  bigSum_eq2 (a := 0) (b := 1) (by decide) u
theorem inner__smul_eq_mul_nrm_pow_add (x y : M.F) (c : ℝ≥0) : inner_ x (c • x ⊞₂ y) = c * nrm x ^ 2 + inner_ x y := by
  rw [(zeroMem_abs_exists_ge x y).add _ ⟨c, 0, by simp⟩ _ ⟨0, 1, by simp⟩ _ ⟨1, 0, by simp⟩, inner__smul_eq_mul_inner_2, inner__eq_nrm_pow2]

theorem nrm_pow_add_iInf {Ξ : M.F} {x y : ℕ → M.F} {x₀ y₀ : M.F} (hx : Tendsto (inclOf x) atTop (𝓝 x₀))
    (hy : Tendsto (inclOf y) atTop (𝓝 y₀))
    (h : ∀ N, ∃ x2 x3, RFiltration.Opposite x2 x3 ∧ (∀ i ≤ N, RFiltration.Pred64 x2 x3 (y i) ∧ Eq7 x2 (x i) (y i)) ∧
      iInfGeZero Ξ x₀ y₀ ≤ iInfGeZero x2 x₀ y₀) : nrm x₀ ^ 2 + iInfGeZero Ξ x₀ y₀ ^ 2 ≤ nrm y₀ ^ 2 := by
  have h6 : Continuous (nrm : M.F → ℝ) := by unfold nrm; fun_prop
  have step : ∀ N, nrm (inclOf x N) ^ 2 + (max (iInfGeZero Ξ x₀ y₀ - dist x₀ (inclOf x N) - dist (inclOf y N) y₀) 0) ^ 2 ≤
      nrm (inclOf y N) ^ 2 := fun N => by
    obtain ⟨x2, x3, opposite2, imp2, le⟩ := h N
    have d3 := nrm_inclOf_pow_add opposite2 (x := fun i => x (min i N)) (y := fun i => y (min i N))
      (fun i => (imp2 _ (min_le_right i N)).1) (fun i => (imp2 _ (min_le_right i N)).2) N
    have cut : ∀ z : ℕ → M.F, inclOf (fun i => z (min i N)) N = inclOf z N := fun z =>
      inclOf_eq_inclOf fun i hi => by rw [min_eq_left hi]
    rw [cut, cut] at d3
    have t₁ := iInf_le_iInf_add_iInf x2 x₀ (inclOf x N) y₀
    have t₂ := iInf_le_iInf_add_iInf x2 (inclOf x N) (inclOf y N) y₀
    have l₁ := iInf_le_dist3 x2 x₀ (inclOf x N)
    have l₂ := iInf_le_dist3 x2 (inclOf y N) y₀
    refine le_trans (add_le_add le_rfl (pow_le_pow_left₀ (le_max_right _ _) (max_le ?_ ?_) 2)) d3
    · linarith
    · exact zero_le_iInf _ _ _
  have lim := le_of_tendsto_of_tendsto' ((((h6.tendsto _).comp hx).pow 2).add
    ((((tendsto_const_nhds.sub (tendsto_const_nhds.dist hx)).sub (hy.dist tendsto_const_nhds)).max
      tendsto_const_nhds).pow 2)) (((h6.tendsto _).comp hy).pow 2) step
  rwa [dist_self, dist_self, sub_zero, sub_zero, max_eq_left (zero_le_iInf _ _ _)] at lim
end RFiltration

section Vars
variable {Γ Δ : Type} [Fintype Γ] [Fintype Δ]
theorem permute_eq5 {E E' : Omega → Γ} (h : IsUniform E) (h' : IsUniform E') : ∃ g : Ren, permute g E = E' :=
  conj' h.1 h'.1 fun c => (h.2 c).trans (h'.2 c).symm
theorem isUniform17 {E : Omega → Γ} (h : IsUniform E) (e : Γ ≃ Δ) : IsUniform (e ∘ E) := h.comp (cardDiv e)
theorem indep12 {E : Omega → Γ} {E' : Omega → Δ} (h : IsUniform (paired E E')) : Indep E E' := (isUniform_paired_iff_isUniform.1 h).2.2
theorem isUniform19 {E : Omega → Γ} {E' : Omega → Δ} (h : IsUniform (paired E E')) : IsUniform E := (isUniform_paired_iff_isUniform.1 h).1
theorem isUniform18 {E : Omega → Γ} {E' : Omega → Δ} (h : IsUniform (paired E E')) : IsUniform E' := (isUniform_paired_iff_isUniform.1 h).2.1
theorem isUniform_paired4 {E : Omega → Γ} {E' : Omega → Δ} (h : IsUniform (paired E E')) : IsUniform (paired E' E) :=
  isUniform17 h (Equiv.prodComm _ _)
theorem isUniform_paired_eq_gt_add2 [AddCommGroup Γ] {E E' : Omega → Γ} (h : IsUniform (paired E E')) :
    IsUniform (paired E fun ω => E ω + E' ω) := isUniform17 h (Equiv.prodShear (Equiv.refl Γ) Equiv.addLeft)
theorem isUniform_paired_eq_gt_add [AddCommGroup Γ] {E E' : Omega → Γ} (h : IsUniform (paired E E')) :
    IsUniform (paired E' fun ω => E ω + E' ω) := by
  simpa only [add_comm] using isUniform_paired_eq_gt_add2 (isUniform_paired4 h)
theorem indep6 {σ : Type} [Fintype σ] [DecidableEq σ] {E : σ → Omega → Γ} (h : IsUniform fun ω α => E α ω) (a : σ) :
    Indep (E a) fun ω (β : {β // β ≠ a}) => E β ω :=
  indep12 (isUniform17 h (Equiv.funSplitAt a Γ))
end Vars

section Model
variable {K : Type} [Field K] {W : FieldSystem K}
theorem iInf_smul_eq_iInf (g : Ren) (Ξ x y : W.M.F) : iInfGeZero (g • Ξ) (g • x) (g • y) = iInfGeZero Ξ x y := by
  simp only [iInfGeZero, ← smul_comm g, ← smulEqSmul, _root_.dist_smul]
variable [W.IsDense] {Γ Δ : Type}
theorem inner__eq_inner_3 {Z : Omega → Γ} {Z' : Omega → Δ} (h : Indep Z Z') {x y u : W.M.F} (hN : InPolar x) (hx : DependsOnRV Z x)
    (hy : DependsOnRV Z' y) (hu : DependsOnRV Z' u) : inner_ (x ⊞₂ y) u = inner_ y u := by
  simpa using (dist_pow_eq_dist4 h hN (x' := 0) (fun p _ => (inner__zero_eq_zero4 p).le) (by simpa using hN) hx
    (zeroZero_abs_dependsOnRV_and Z).1.zero hy hu).2.1
theorem iInf_eq_iInf7 {Z : Omega → Γ} {Z' : Omega → Δ} (h : Indep Z' Z) {Ξ f3 x y : W.M.F} (hN : InPolar f3) (d4 : DependsOnRV Z' f3)
    (h6 : DependsOnRV Z Ξ) (hx : DependsOnRV Z x) (hy : DependsOnRV Z y) : iInfGeZero (Ξ ⊞₂ f3) x y = iInfGeZero Ξ x y := by
  refine iInf_congr fun t => ?_
  have cone := (zeroZero_abs_dependsOnRV_and (X := W.M.F) Z).1
  have hN' := hN.smul t
  have fix' := (zeroZero_abs_dependsOnRV_and (X := W.M.F) Z').1.smul t _ d4
  have assoc : ∀ z, DependsOnRV Z z → z ⊞₂ t • (Ξ ⊞₂ f3) = t • f3 ⊞₂ (z ⊞₂ t • Ξ) := fun z hz => by
    rw [smul_eq_smul, eq70 z (t • Ξ), (dist_eq_dist_and_eq h hN' fix' (cone.smul t _ h6) hz).2, eq70 z,
      eq70 (t • Ξ)]
  rw [assoc x hx, assoc y hy]
  exact (dist_eq_dist_and_eq h hN' fix' (cone.box _ hx _ (cone.smul t _ h6)) (cone.box _ hy _ (cone.smul t _ h6))).1
end Model

end CoreLib.ModP.NSFintypeDecidableEq
