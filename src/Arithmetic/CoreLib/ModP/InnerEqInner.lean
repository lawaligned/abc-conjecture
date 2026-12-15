module

public import Arithmetic.CoreLib.ModP.EqvIsUniformImp

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace CoreLib.ModP.NSFn2
open MetricCone Convexity

section Cone
variable {X : Type} [MetricSpace X] [MetricCone X] [Convexity X] {σ : Type}

theorem bigSum_eq_bigSum4 {s : Finset σ} {u v : σ → X} (h : ∀ i ∈ s, u i = v i) : bigSum s u = bigSum s v := by
  rw [bigSum, bigSum, List.map_congr_left fun i hi => h i (Finset.mem_toList.1 hi)]

theorem bigSum_eq2 [DecidableEq σ] {a b : σ} (h : a ≠ b) (u : σ → X) : bigSum {a, b} u = u a ⊞₂ u b := by
  have perm : ({a, b} : Finset σ).toList.Perm [a, b] := by
    simpa using Finset.toList_insert (s := {b}) (a := a) (by simpa using h)
  rcases List.perm_pair.1 perm with e | e <;> simp [bigSum, e, eq70 (u b)]

theorem bigSum_univ_eq (u : Fin 2 → X) : bigSum Finset.univ u = u 0 ⊞₂ u 1 :=
  bigSum_eq2 (a := (0 : Fin 2)) (b := 1) (by simp) u

theorem bigSum_eq_zero {s : Finset σ} {u : σ → X} (h : ∀ i ∈ s, u i = 0) : bigSum s u = 0 :=
  ZeroZero.bigSum (𝒦 := {0}) ⟨rfl, by simp, by simp⟩ h

theorem bigSum_eq3 {s : Finset σ} {a : σ} (ha : a ∈ s) {u : σ → X} (hu : ∀ i ∈ s, i ≠ a → u i = 0) :
    bigSum s u = u a := by
  classical
  have flat : ZeroMemSmulGeZero (Set.range fun c : ℝ≥0 => c • u a) := by
    refine ⟨⟨0, MetricCone.zero_ge_zero_smul _⟩, ?_, ?_, ?_⟩
    · rintro c _ ⟨b, rfl⟩; exact ⟨c * b, mul_smul _ _ _⟩
    · rintro _ ⟨b, rfl⟩ _ ⟨c, rfl⟩; exact ⟨b + c, (smul_eq_add_smul5 _ _ _).symm⟩
    · rintro _ ⟨b, rfl⟩ _ ⟨c, rfl⟩ z -
      rw [smul_eq_add_smul5, inner__smul_eq_mul_inner_2, inner__smul_eq_mul_inner_2, inner__smul_eq_mul_inner_2, NNReal.coe_add, add_mul]
  rw [← Finset.insert_erase ha, bigSum_insert_eq_bigSum flat (Finset.notMem_erase a s),
    bigSum_eq_zero fun i hi => hu i (Finset.mem_of_mem_erase hi) (Finset.ne_of_mem_erase hi), zero_eq]
  intro i hi
  rcases eq_or_ne i a with rfl | h6
  · exact ⟨1, one_smul _ _⟩
  · rw [hu i (by rwa [Finset.insert_erase ha] at hi) h6]; exact flat.zero

theorem ZeroMemSmulGeZero.eq365 {𝒦 : Set X} (h : ZeroMemSmulGeZero 𝒦) {a b c d : X} (ha : a ∈ 𝒦) (hb : b ∈ 𝒦) (hc : c ∈ 𝒦)
    (hd : d ∈ 𝒦) : (a ⊞₂ b) ⊞₂ (c ⊞₂ d) = (a ⊞₂ c) ⊞₂ (b ⊞₂ d) := by
  rw [h.eq520 ha hb (h.box _ hc _ hd), ← h.eq520 hb hc hd, eq70 b c, h.eq520 hc hb hd,
    ← h.eq520 ha hc (h.box _ hb _ hd)]

theorem bigSum_eq_bigSum_eq_gt {𝒦 : Set X} (h : ZeroMemSmulGeZero 𝒦) {s : Finset σ} {u v : σ → X} (hu : ∀ i ∈ s, u i ∈ 𝒦)
    (fn94 : ∀ i ∈ s, v i ∈ 𝒦) : bigSum s u ⊞₂ bigSum s v = bigSum s fun i => u i ⊞₂ v i := by
  classical
  have cone : ZeroZero 𝒦 := ⟨h.zero, h.smul, h.box⟩
  induction s using Finset.induction_on with
  | empty => simp [bigSum]
  | insert a s ha ih =>
    have hu' := fun i hi => hu i (Finset.mem_insert_of_mem hi)
    have hv' := fun i hi => fn94 i (Finset.mem_insert_of_mem hi)
    rw [bigSum_insert_eq_bigSum h ha hu, bigSum_insert_eq_bigSum h ha fn94, bigSum_insert_eq_bigSum h ha fun i hi => h.box _ (hu i hi) _ (fn94 i hi),
      ← ih hu' hv', ZeroMemSmulGeZero.eq365 h (hu a (by simp)) (cone.bigSum hu') (fn94 a (by simp)) (cone.bigSum hv')]

theorem inner__eq_inner__add_inner_ (ξ x : X) : inner_ ξ (x ⊞₂ ξ) = inner_ ξ x + nrm ξ ^ 2 := by
  have h₁ := dist_eq_nrm2 x ξ
  have h₂ := dist_eq_nrm2 ξ x
  rw [eq70 ξ x] at h₂
  rw [inner_, h₂, nrm_pow_eq_nrm_pow_add_nrm, inner__eq_inner_ x]
  ring

theorem inner__eq_zero_and {n n' x y : X} (h : n ⊞₂ n' = 0) (hx : inner_ x n = 0 ∧ inner_ x n' = 0) (hy : inner_ y n = 0 ∧ inner_ y n' = 0) :
    inner_ (x ⊞₂ y) n = 0 ∧ inner_ (x ⊞₂ y) n' = 0 := by
  have h₁ := inner__add_inner__inner_ n x y
  have h₂ := inner__add_inner__inner_ n' x y
  have h₃ := inner__add_inner__le h (x ⊞₂ y)
  simp only [inner__eq_inner_ n, inner__eq_inner_ n', hx.1, hx.2, hy.1, hy.2] at h₁ h₂
  constructor <;> linarith

theorem add_one_mul_nrm (u : ℕ → X) (N : ℕ) : (N + 1) * nrm (inclOf u N) ≤ nrm (aux14 u (N + 1)) := by
  have pos : (0 : ℝ) < N + 1 := by positivity
  have h₁ := (sum_mem_mul_inner__le_inner__structureEq (Finset.range (N + 1)) (fun _ => 1 / (N + 1 : ℝ)) u (fun _ _ => by positivity)
    (by simp; field_simp)).2
  rw [← Finset.mul_sum] at h₁
  change _ * ∑ i ∈ _, inner_ (u i) (inclOf u N) = nrm (inclOf u N) ^ 2 at h₁
  simp only [inner__eq_inner_ _ (inclOf u N)] at h₁
  have h₂ := (sum_mem_range_inner__le_inner__aux (inclOf u N) u (N + 1)).trans (le_abs_self _ |>.trans (abs_inner__abs_le_nrm_mul_nrm _ _))
  rcases (zero_le_nrm (inclOf u N)).eq_or_lt with e | lt
  · rw [← e, mul_zero]; exact zero_le_nrm _
  · refine le_of_mul_le_mul_left ?_ lt
    have : ∑ i ∈ Finset.range (N + 1), inner_ (inclOf u N) (u i) = (N + 1) * nrm (inclOf u N) ^ 2 := by
      rw [← h₁]; field_simp
    nlinarith

theorem nrm_inclOf_eq_gt {ξ : X} {P N : ℕ → X} (opposite2 : ∀ i, N i ⊞₂ P i = 0) (hξ : ∀ i, inner_ ξ (N i) = 0 ∧ inner_ ξ (P i) = 0)
    (hN : ∀ i i', i' ≠ i → inner_ (N i') (N i) = 0 ∧ inner_ (N i') (P i) = 0) {C : ℝ} (hC : ∀ i, nrm (N i) ^ 2 = C)
    (n : ℕ) : nrm (inclOf (fun i => ξ ⊞₂ N i) n) ^ 2 ≤ nrm ξ ^ 2 + C / (n + 1) ∧
      dist (inclOf (fun i => ξ ⊞₂ N i) n) ξ ^ 2 ≤ C / (n + 1) := by
  have par : ∀ {i x}, inner_ x (N i) = 0 ∧ inner_ x (P i) = 0 → MetricCone.Struct39 (N i) (P i) x := fun hx => by
    rw [MetricCone.Struct39, hx.1, hx.2, add_zero]
  have sum : ∀ m, (∀ i ≥ m, inner_ (aux14 (fun i => ξ ⊞₂ N i) m) (N i) = 0 ∧
      inner_ (aux14 (fun i => ξ ⊞₂ N i) m) (P i) = 0) ∧ inner_ ξ (aux14 (fun i => ξ ⊞₂ N i) m) = m * nrm ξ ^ 2 ∧
      nrm (aux14 (fun i => ξ ⊞₂ N i) m) ^ 2 = m ^ 2 * nrm ξ ^ 2 + m * C := by
    intro m
    induction m with
    | zero => simp [aux14]
    | succ m ih =>
      obtain ⟨i₁, i₂, i₃⟩ := ih
      have p₁ := inner__eq_zero_and (opposite2 m) (i₁ m le_rfl) (hξ m)
      refine ⟨fun i hi => inner__eq_zero_and (opposite2 i) (i₁ i (by omega)) (inner__eq_zero_and (opposite2 i) (hξ i) (hN i m (by omega))), ?_⟩
      rw [aux14, ← MetricCone.Struct39.eq520 (opposite2 m) (par (i₁ m le_rfl)) (par (hξ m)),
        MetricCone.Struct39.inner__add_inner__inner_ (opposite2 m) (par p₁) (par (hξ m)), inner__eq_inner__add_inner_, nrm_pow_eq_nrm_pow_add_nrm, nrm_pow_eq_nrm_pow_add_nrm, p₁.1, (hξ m).1,
        inner__eq_inner_ _ ξ, i₂, i₃, hC]
      push_cast
      constructor <;> ring
  have pos : (0 : ℝ) < n + 1 := by positivity
  have h₁ : nrm (inclOf (fun i => ξ ⊞₂ N i) n) ^ 2 ≤ nrm ξ ^ 2 + C / (n + 1) := by
    have := pow_le_pow_left₀ (mul_nonneg pos.le (zero_le_nrm _)) (add_one_mul_nrm (fun i => ξ ⊞₂ N i) n) 2
    rw [(sum _).2.2, mul_pow] at this
    push_cast at this
    refine le_of_mul_le_mul_left (this.trans_eq ?_) (pow_pos pos 2)
    field_simp
  have h₂ := (inclOf_mem (fun i => ξ ⊞₂ N i) n).1 ξ
  simp only [inner__eq_inner_ _ ξ, eq70 ξ, inner__eq_inner__add_inner_, (hξ _).1, zero_add, Finset.sum_const, Finset.card_range,
    nsmul_eq_mul] at h₂
  simp only [eq70 _ ξ] at h₂
  push_cast at h₂
  rw [mul_div_cancel_left₀ _ pos.ne'] at h₂
  exact ⟨h₁, by rw [dist_pow_eq_pow_add, inner__eq_inner_]; linarith⟩

theorem inclOf_eq_inclOf {u v : ℕ → X} {N : ℕ} (h : ∀ i ≤ N, u i = v i) : inclOf u N = inclOf v N := by
  refine dist_le_zero.1 (((inclOf_mem u N).2.2.1 v).trans_eq ?_)
  rw [Finset.sum_eq_zero fun i hi => by rw [h i (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)), dist_self], zero_div]
end Cone

section Ray
variable {K : Type} [Field K] {M M' : FinSystem.{0} K}

theorem struct57 {a a' x : M.F} (h : RFiltration.Opposite a a') (hx : RFiltration.Pred64 a a' x) : MetricCone.Struct39 a a' x :=
  (h.eq_pred_iff x).1 hx
theorem opposite8 {a a' : M.F} (h : RFiltration.Opposite a a') : RFiltration.Opposite a' a := (eq70 a' a).trans h
theorem zeroZero_abs_pred {a a' : M.F} (h : RFiltration.Opposite a a') : ZeroZero {x | RFiltration.Pred64 a a' x} where
  zero := (h.eq_pred_iff _).2 (struct_zero3 a a')
  smul c _ hx := (h.eq_pred_iff _).2 ((struct57 h hx).smul c)
  box _ hx _ hy := (h.eq_pred_iff _).2 (MetricCone.Struct39.box h (struct57 h hx) (struct57 h hy))

theorem aux441 (Ξ x : M.F) : Eq7 Ξ x x := aux449 (t := 0) rfl
theorem aux400 {Ξ x y : M.F} (h : Eq7 Ξ x y) : Eq7 Ξ y x := (iInf_eq_iInf9 Ξ y x).trans h
theorem aux359 {Ξ x y z : M.F} (h : Eq7 Ξ x y) (h' : Eq7 Ξ y z) : Eq7 Ξ x z :=
  le_antisymm ((iInf_le_iInf_add_iInf Ξ x y z).trans_eq (by rw [h, h', add_zero])) (zero_le_iInf Ξ x z)
theorem smul9 {Ξ x y : M.F} (h : Eq7 Ξ x y) (c : ℝ≥0) : Eq7 Ξ (c • x) (c • y) := by
  rw [Eq7, iInf_smul_eq_mul, h, mul_zero]
theorem iInf_le_iInf2 {Ξ x y : M.F} {f3 x' y' : M'.F}
    (h : ∀ t : ℝ≥0, dist (x ⊞₂ t • Ξ) (y ⊞₂ t • Ξ) ≤ dist (x' ⊞₂ t • f3) (y' ⊞₂ t • f3)) :
    iInfGeZero Ξ x y ≤ iInfGeZero f3 x' y' := ciInf_mono ⟨0, by rintro _ ⟨t, rfl⟩; exact dist_nonneg⟩ h
end Ray

section Model
variable {K : Type} [Field K] {W : FieldSystem K} {Γ Δ Θ : Type}

theorem oneEq_supported_iff_supportedIn2 {I : Finset CoordIdx} {y : W.M.F} : (Struct4.oneEq I).Supported y ↔ SupportedIn I y := by
  rw [Struct4.Supported, Struct4.oneEq, inv_one, one_smul]
theorem oneEq_pred_iff_stepDef {I : Finset CoordIdx} {y : W.M.F} : (Struct4.oneEq I).Pred49 W y ↔ StepDefPred W I y := by
  rw [Struct4.Pred49, Struct4.oneEq, inv_one, one_smul]
theorem oneEq_sub_eq_leSub (I : Finset CoordIdx) : (Struct4.oneEq I).sub6 W = leSubTopDef W I := one_smul _ _
theorem union_struct (g : Ren) {I J : Finset CoordIdx} (h : Disjoint I J) :
    (Struct4.mk g (I ∪ J)).Struct42 ⟨g, I⟩ ⟨g, J⟩ := ⟨g, I, J, h, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem smul_eq {X : Type} [MulAction Ren X] {B : Struct4} {y : X} (hy : B.Supported y) {γ : Ren}
    (h₁ : ∀ ω, B.aux45 (γ.1 ω) ω) (h₂ : ∀ a b, B.moveOneOffPart a b → B.moveOneOffPart (γ.1 a) (γ.1 b)) : γ • y = y := by
  obtain ⟨J, tendstoAtTop⟩ := (B.g⁻¹ * γ * B.g).2
  have eq_gt_eq_gt2 : Renaming (B.g⁻¹ * γ * B.g).1 (J \ B.I) := by
    refine ⟨fun ω => funext fun n => ?_, fun ω ω' e => funext fun n => ?_⟩
    · by_cases hn : n.1 ∈ B.I
      · simpa using congrFun (h₁ (B.g.1 ω)) ⟨n.1, hn⟩
      · exact congrFun (tendstoAtTop.1 ω) ⟨n.1, fun tendstoAtTop => n.2 (Finset.mem_sdiff.2 ⟨tendstoAtTop, hn⟩)⟩
    · obtain ⟨x2, hnI⟩ := Finset.mem_sdiff.1 n.2
      let ω₁ : Omega := fun m => if m ∈ B.I then ω' m else ω m
      have e₁ := congrFun (h₂ (B.g.1 ω) (B.g.1 ω₁) (funext fun m => by simp [ω₁, m.2])) ⟨n.1, hnI⟩
      have e₂ := congrFun (tendstoAtTop.2 ω₁ ω' (funext fun m => by
        by_cases hm : m.1 ∈ B.I
        · simp [ω₁, hm]
        · simpa [ω₁, hm] using congrFun e ⟨m.1, Finset.mem_sdiff.2 ⟨m.2, hm⟩⟩)) ⟨n.1, x2⟩
      exact e₁.trans e₂
  have := hy _ _ eq_gt_eq_gt2 Finset.disjoint_sdiff
  rw [mul_smul, mul_smul, smul_inv_smul] at this
  exact smul_left_cancel _ this

variable [W.IsDense]
theorem struct_top_sub2 {B : Struct4} {y : W.M.F} (h : B.Supported y) : MetricCone.Struct39 (B.top W) (B.sub6 W) y :=
  struct57 B.opposite2 (Struct4.pred_top_sub2 h)
omit [W.IsDense] in
theorem sub_top_eq_zero (B : Struct4) : B.sub6 W ⊞₂ B.top W = 0 := opposite8 B.opposite2

theorem inner__eq_inner_4 {Z : Omega → Γ} {Z' : Omega → Δ} (h : Indep Z Z') {x y u : W.M.F} (hN : InPolar x) (hx : DependsOnRV Z x)
    (hy : DependsOnRV Z' y) (hu : DependsOnRV Z' u) : inner_ (x ⊞₂ y) u = inner_ y u := by
  simpa using (dist_pow_eq_dist4 h hN (x' := 0) (fun p _ => (inner__zero_eq_zero4 p).le) (by simpa using hN) hx
    (zeroZero_abs_dependsOnRV_and Z).1.zero hy hu).2.1

theorem iInf_eq_iInf12 {I J : Finset CoordIdx} (hd : Disjoint J I) {Ξ f3 x y : W.M.F} (hN : InPolar f3) (h₂ : SupportedIn J f3)
    (h6 : SupportedIn I Ξ) (hx : SupportedIn I x) (hy : SupportedIn I y) : iInfGeZero (Ξ ⊞₂ f3) x y = iInfGeZero Ξ x y := by
  refine iInf_congr fun t => ?_
  have on : (Struct4.oneEq J).Supported (t • f3) := oneEq_supported_iff_supportedIn2.2 ((zeroZero_abs_supportedIn_and J).1.smul t _ h₂)
  have off : ∀ {z : W.M.F}, SupportedIn I z → (Struct4.oneEq J).Pred49 W z := fun hz => oneEq_pred_iff_stepDef.2 (hz.offPart hd)
  have x2 := (zeroZero_abs_supportedIn_and I).1.smul t _ h6
  have e : ∀ {z : W.M.F}, SupportedIn I z → z ⊞₂ t • (Ξ ⊞₂ f3) = t • f3 ⊞₂ (z ⊞₂ t • Ξ) := fun {z} hz => by
    rw [eq70 z (t • Ξ), (dist_eq_dist_and (hN.smul t) on (off x2) (off hz)).2, smul_eq_smul, eq70 (t • Ξ), eq70 z]
  rw [e hx, e hy]
  exact (dist_eq_dist_and (hN.smul t) on (off ((zeroZero_abs_supportedIn_and I).1.box _ hx _ x2))
    (off ((zeroZero_abs_supportedIn_and I).1.box _ hy _ x2))).1
end Model

end CoreLib.ModP.NSFn2
